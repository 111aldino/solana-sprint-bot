// Second-wave consolidation breakout bot for pump.fun bonding-curve replay (agent-fun/replay/v2).
//
// Idea (written fresh for this entry): most launches die in their first minutes. The coins that
// survive the opening dump and then go quiet — price drifting sideways in a tight band while real
// SOL stays in the curve — are the ones that can still move when a second wave of buyers arrives.
// This bot waits for that second wave: a mid-age curve whose price has been range-bound for a
// while, then breaks above the top of that range on expanding, broad-based buy flow (many distinct
// buyers, no single wallet dominating, no whale sell in the same window). It buys once, at a fixed
// stake, and leaves on the first of: take-profit, stop-loss, a trailing stop once in profit, flow
// turning negative, or a hard time limit. One entry per coin, ever — no averaging down, no
// pyramiding, no re-entry. Selectivity over activity: curve fees are 125 bps a side plus a fixed
// tx fee per order, so a round trip needs roughly a 3% move just to break even.
//
// Guardrail: the run must finish with a round trip of at least 0.01 SOL on at least 20 distinct
// coins. The main strategy may not touch 20 coins on its own, so when the count of completed
// round trips lags a pace prorated over the window's block time, the bot opens tiny probe round
// trips (buy 0.011 SOL of a liquid curve, sell it all as soon as the buy lands). Probes cost a
// couple of tx fees each and exist only to keep the entry eligible.
//
// Deterministic: no clock, no randomness, no I/O. Everything is a pure function of the batch
// stream (slots and block_time come from the batches themselves).

import { LAMPORTS_PER_SOL, runBot, type Batch, type BotState, type OrderInput, type Pubkey } from './vendor/makefun-bot.ts';

// ---------------------------------------------------------------- parameters

const P = {
  // Entry: the curve must be old enough to have survived its launch, young enough to still move.
  minAgeSlots: 600, // ~4 min at 400ms slots
  maxAgeSlots: 12000, // ~80 min
  // Consolidation: over the last `rangeSlots`, price stayed within `rangeMaxWidth` (high/low - 1).
  rangeSlots: 400,
  rangeMaxWidth: 0.35,
  // Breakout: current price at least this far above the range high measured before the last
  // `breakSlots` (so the range is the base, the last few slots are the break).
  breakSlots: 25,
  breakMin: 0.04,
  breakMax: 0.6, // already ran too far: chasing is how fees win
  // Flow over the last `flowSlots`: net inflow, distinct buyers, dominance cap.
  flowSlots: 60,
  minNetFlowSol: 0.8,
  minBuyers: 6,
  maxBuyerShare: 0.45,
  // A single sell bigger than this share of real SOL in the flow window kills the signal.
  maxSellShareOfReserve: 0.08,
  // Curve must hold real SOL in this band at entry (liquidity without being nearly complete).
  minRealSol: 3,
  maxRealSol: 70,
  // Sizing: one fixed stake per position, capped by the 1%-of-reserve order cap.
  stakeSol: 1.0,
  minBuySol: 0.02,
  maxMainPositions: 4, // of caps.max_open_positions (5); one slot stays free for probes
  maxExposureSol: 4.2,
  buySlippageBps: 1200,
  // Exits (liquidation value vs cost, both after fees as estimated below).
  takeProfit: 0.28,
  stopLoss: 0.13,
  trailArm: 0.12, // trailing stop arms once value >= cost * (1 + trailArm)
  trail: 0.18, // ...and exits on a fall of this fraction from the best value
  exitFlowSol: -0.6, // net flow over flowSlots below this: the wave is over
  maxHoldSlots: 1200, // ~8 min
  staleSlots: 300, // no recorded trade for this long: dead curve, leave
  // Guardrail pacing.
  targetCoins: 24,
  paceSecs: 21600, // the 6-hour window
  probeSol: 0.011,
  maxProbes: 1,
};

const LAMPORTS = 1e9;
const CURVE_FEE = 0.0125; // 95 + 30 bps

// ---------------------------------------------------------------- per-curve tape

interface Tick {
  slot: number;
  price: number; // virtual SOL / virtual tokens
  buy: boolean;
  sol: number;
  user: string;
}

interface Tape {
  created: number | null;
  ticks: Tick[];
  lastTradeSlot: number;
  entered: boolean; // one entry per coin, ever
}

interface Held {
  openedSlot: number;
  peakValue: number; // best liquidation value seen (SOL)
  exiting: boolean;
}

const tapes = new Map<Pubkey, Tape>();
const held = new Map<Pubkey, Held>();
const probes = new Set<Pubkey>(); // probe buys sent, sell as soon as they land
const roundTripped = new Set<Pubkey>(); // coins with a filled buy AND a filled sell of ours
const boughtCoins = new Set<Pubkey>();
let firstTime: number | null = null;
let lastTime: number | null = null;

function tapeOf(mint: Pubkey): Tape {
  let t = tapes.get(mint);
  if (t === undefined) {
    t = { created: null, ticks: [], lastTradeSlot: -1, entered: false };
    tapes.set(mint, t);
  }
  return t;
}

/** Liquidation value in SOL of `tokens` against reserves (vq, vt), curve fee and one tx fee off. */
function sellValueSol(tokens: bigint, vq: bigint, vt: bigint, txSol: number): number {
  if (tokens <= 0n || vt <= 0n) return 0;
  const q = (Number(tokens) * Number(vq)) / (Number(vt) + Number(tokens));
  return (q / LAMPORTS) * (1 - CURVE_FEE) - txSol;
}

/** The second-wave breakout signal on one tape at slot `now`. */
function breakout(t: Tape, now: number, realSol: number): boolean {
  if (t.created === null) return false;
  const age = now - t.created;
  if (age < P.minAgeSlots || age > P.maxAgeSlots) return false;
  if (realSol < P.minRealSol || realSol > P.maxRealSol) return false;

  const rangeFrom = now - P.rangeSlots;
  const breakFrom = now - P.breakSlots;
  const flowFrom = now - P.flowSlots;

  let rangeHigh = 0;
  let rangeLow = Infinity;
  let rangeTicks = 0;
  let lastPrice = 0;
  let netFlow = 0;
  let buySol = 0;
  let biggestSell = 0;
  const buyers = new Map<string, number>();

  for (const tk of t.ticks) {
    if (tk.slot <= rangeFrom) continue;
    lastPrice = tk.price;
    if (tk.slot <= breakFrom) {
      if (tk.price > rangeHigh) rangeHigh = tk.price;
      if (tk.price < rangeLow) rangeLow = tk.price;
      rangeTicks++;
    }
    if (tk.slot > flowFrom) {
      if (tk.buy) {
        netFlow += tk.sol;
        buySol += tk.sol;
        buyers.set(tk.user, (buyers.get(tk.user) ?? 0) + tk.sol);
      } else {
        netFlow -= tk.sol;
        if (tk.sol > biggestSell) biggestSell = tk.sol;
      }
    }
  }

  if (rangeTicks < 8 || rangeHigh <= 0 || !isFinite(rangeLow) || lastPrice <= 0) return false;
  if (rangeHigh / rangeLow - 1 > P.rangeMaxWidth) return false; // not a base, just noise
  const above = lastPrice / rangeHigh - 1;
  if (above < P.breakMin || above > P.breakMax) return false;
  if (netFlow < P.minNetFlowSol) return false;
  if (buyers.size < P.minBuyers) return false;
  let top = 0;
  for (const v of buyers.values()) if (v > top) top = v;
  if (buySol > 0 && top / buySol > P.maxBuyerShare) return false;
  if (biggestSell > realSol * P.maxSellShareOfReserve) return false;
  return true;
}

/** Net recorded SOL flow over the last `w` slots of a tape. */
function recentFlow(t: Tape, now: number, w: number): number {
  let net = 0;
  for (let i = t.ticks.length - 1; i >= 0; i--) {
    const tk = t.ticks[i]!;
    if (tk.slot <= now - w) break;
    net += tk.buy ? tk.sol : -tk.sol;
  }
  return net;
}

// ---------------------------------------------------------------- the bot

await runBot({
  onBatch(state: BotState, batch: Batch): OrderInput[] {
    const now = batch.slot;
    const cap = state.hello.caps.max_orders_per_batch;
    const txSol = Number(state.txFeeLamports()) / LAMPORTS;
    const orders: OrderInput[] = [];

    // Bookkeeping: fills (round-trip tracking), tapes, block-time pace.
    for (const f of batch.fills) {
      if (f.status !== 'filled' || f.client_id.startsWith('_')) continue;
      if (f.side === 'buy') boughtCoins.add(f.mint);
      else if (boughtCoins.has(f.mint)) roundTripped.add(f.mint);
    }
    const traded = new Set<Pubkey>();
    for (const e of batch.events) {
      if (e.block_time !== null) {
        if (firstTime === null) firstTime = e.block_time;
        if (lastTime === null || e.block_time > lastTime) lastTime = e.block_time;
      }
      if (e.event === 'CreateEvent') {
        tapeOf(e.mint).created = e.slot;
      } else if (e.event === 'TradeEvent') {
        const t = tapeOf(e.mint);
        const vt = Number(e.virtual_token_reserves);
        t.ticks.push({
          slot: e.slot,
          price: vt > 0 ? Number(e.virtual_quote_reserves) / vt : 0,
          buy: e.is_buy,
          sol: Number(e.sol_amount) / LAMPORTS,
          user: e.user,
        });
        t.lastTradeSlot = e.slot;
        traded.add(e.mint);
      }
    }
    const keepFrom = now - Math.max(P.rangeSlots, P.flowSlots) - 50;
    for (const mint of traded) {
      const t = tapes.get(mint)!;
      let cut = 0;
      while (cut < t.ticks.length && t.ticks[cut]!.slot <= keepFrom) cut++;
      if (cut > 0) t.ticks.splice(0, cut);
    }

    const pendingMints = new Set<Pubkey>();
    const pendingSell = new Set<Pubkey>();
    for (const po of state.pending.values()) {
      pendingMints.add(po.order.mint);
      if (po.order.side === 'sell') pendingSell.add(po.order.mint);
    }

    // ---- exits first ----------------------------------------------------
    for (const [mint, h] of held) {
      const pos = state.positions.get(mint);
      if (pos === undefined) {
        if (!pendingMints.has(mint)) held.delete(mint);
        continue;
      }
      const curve = state.curves.get(mint);
      if (curve === undefined || curve.complete) continue;
      const value = sellValueSol(pos.token_amount, curve.virtual_quote_reserves, curve.virtual_token_reserves, txSol);
      const cost = Number(pos.cost_lamports) / LAMPORTS;
      if (value > h.peakValue) h.peakValue = value;
      const t = tapeOf(mint);
      let exit = h.exiting;
      if (!exit && cost > 0 && value >= cost * (1 + P.takeProfit)) exit = true;
      if (!exit && cost > 0 && value <= cost * (1 - P.stopLoss)) exit = true;
      if (!exit && cost > 0 && h.peakValue >= cost * (1 + P.trailArm) && value <= h.peakValue * (1 - P.trail)) exit = true;
      if (!exit && recentFlow(t, now, P.flowSlots) < P.exitFlowSol) exit = true;
      if (!exit && now - h.openedSlot >= P.maxHoldSlots) exit = true;
      if (!exit && t.lastTradeSlot >= 0 && now - t.lastTradeSlot >= P.staleSlots) exit = true;
      if (!exit) continue;
      h.exiting = true;
      if (pendingSell.has(mint) || orders.length >= cap) continue;
      orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: 10000 });
    }

    // ---- probe sells: dump a probe as soon as its buy landed ------------
    for (const mint of probes) {
      const pos = state.positions.get(mint);
      if (pos === undefined) {
        if (!pendingMints.has(mint)) probes.delete(mint);
        continue;
      }
      const curve = state.curves.get(mint);
      if (curve === undefined || curve.complete || pendingMints.has(mint)) continue;
      if (orders.length >= cap) break;
      orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: 10000 });
    }

    // ---- entries ---------------------------------------------------------
    let free = Number(state.freeCashLamports()) / LAMPORTS;
    let slotsLeft = state.hello.caps.max_open_positions - state.committedPositionCount();
    let mainLeft = P.maxMainPositions - held.size;
    let exposure = 0;
    for (const mint of held.keys()) {
      const pos = state.positions.get(mint);
      if (pos !== undefined) exposure += Number(pos.cost_lamports) / LAMPORTS;
    }
    for (const mint of traded) {
      if (orders.length >= cap || slotsLeft <= 0 || mainLeft <= 0) break;
      if (state.positions.has(mint) || pendingMints.has(mint) || probes.has(mint)) continue;
      const curve = state.curves.get(mint);
      if (curve === undefined || curve.complete) continue;
      const t = tapes.get(mint)!;
      if (t.entered) continue;
      const realSol = Number(curve.real_quote_reserves) / LAMPORTS;
      if (!breakout(t, now, realSol)) continue;
      const capSol = Number(state.maxBuyLamports(mint)) / LAMPORTS;
      let amount = Math.min(P.stakeSol, capSol, P.maxExposureSol - exposure, free - txSol);
      if (amount < P.minBuySol) continue;
      const lamports = BigInt(Math.floor(amount * LAMPORTS));
      orders.push({ side: 'buy', mint, quote_lamports: lamports, max_slippage_bps: P.buySlippageBps });
      t.entered = true;
      held.set(mint, { openedSlot: now, peakValue: 0, exiting: false });
      free -= amount + txSol;
      exposure += amount;
      slotsLeft--;
      mainLeft--;
    }

    // ---- guardrail pacing: probe round trips when behind -----------------
    if (probes.size < P.maxProbes && slotsLeft > 0 && firstTime !== null && lastTime !== null) {
      const pace = Math.min(1, (lastTime - firstTime) / P.paceSecs);
      const need = Math.ceil(P.targetCoins * pace);
      if (roundTripped.size < need) {
        for (const mint of traded) {
          if (orders.length >= cap || probes.size >= P.maxProbes) break;
          if (held.has(mint) || probes.has(mint) || pendingMints.has(mint) || state.positions.has(mint)) continue;
          if (roundTripped.has(mint)) continue;
          const curve = state.curves.get(mint);
          if (curve === undefined || curve.complete) continue;
          // The 1% cap must allow the probe: real reserve at least ~100x the probe.
          if (Number(curve.real_quote_reserves) / LAMPORTS < P.probeSol * 150) continue;
          if (free < P.probeSol + 2 * txSol) break;
          orders.push({
            side: 'buy',
            mint,
            quote_lamports: BigInt(Math.floor(P.probeSol * LAMPORTS)),
            max_slippage_bps: P.buySlippageBps,
          });
          probes.add(mint);
          free -= P.probeSol + txSol;
        }
      }
    }
    return orders;
  },
});
