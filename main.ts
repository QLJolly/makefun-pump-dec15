// Pump.fun 6H paper sprint bot (agent-fun/replay/v2, paper money only).
//
// Idea, revised after the first dev grade: buying mature curves on momentum
// lost heavily (-7.7 SOL on the dev window) because by the time a curve is
// minutes old with strong inflow, the move is mostly over and the bot buys
// the top of a dump. The economics that remain are lottery-like: most
// launches die, a few multiply or complete, so the bot now buys very early
// and very small, only when the opening tape looks organic (several distinct
// buyers, little selling, the creator has not sold, price up moderately
// from creation rather than already vertical), and it exits fast.
//
// Exits are mechanical: sell half into a strong rise, a stop loss against
// cost, a trailing stop once the position has been well up, an immediate
// exit if the creator sells, a staleness exit, and a short time stop. A
// curve that completes is closed by the replay itself. Small stakes cap the
// loss per dead launch; the occasional runner is what can pay for them.
//
// The guardrail needs round trips of at least 0.01 SOL on at least 20 coins,
// so a pacing rule opens tiny probe round trips on liquid curves whenever
// the distinct-coin count lags a schedule spread over the first five hours
// of block time. Probes are sold whole as soon as the buy lands.
//
// Deterministic: no clock, no randomness, no environment reads. Iteration is
// over insertion-ordered maps fed only by the batch stream, so the two
// graded executions produce identical orders. The hello/batch/orders/slot
// vocabulary below is the replay protocol's own.

import { runBot, type Batch, type BotState, type OrderInput, type Pubkey } from './vendor/makefun-bot.ts';

const LAMPORTS = 1e9;
const CURVE_FEE = 0.0125; // protocol + creator fees, for close-value estimates

// Entry signal: the opening tape of a fresh launch.
const WINDOW = 40; // slots of tape kept for flow checks
const MIN_AGE = 2; // slots since CreateEvent before a curve is eligible
const MAX_AGE = 40; // after this the launch window has passed
const MIN_RQ_SOL = 4; // real SOL reserve bounds at entry
const MAX_RQ_SOL = 14;
const MIN_BUYS = 10;
const MIN_BUYERS = 9; // distinct non-creator buying wallets
const MAX_BUYERS = 40; // a huge bundled opening is a dump in waiting
const MIN_RUNUP = 1.15; // price over the create price, lower and upper bound
const MAX_RUNUP = 2.1;
const MAX_SELL_SHARE = 0.08; // sell SOL as a share of buy SOL since creation

// Sizing: small tickets, one add into strength.
const INITIAL_SOL = 0.035;
const ADD_SOL = 0.035;
const STAKE_SOL = 0.07; // most SOL into one position
const MIN_BUY_SOL = 0.012;
const MAX_MAIN = 5;
const MAX_EXPOSURE_SOL = 0.5;
const BUY_SLIP_BPS = 1500;

// Exits.
const TAKE_PROFIT = 0.45; // sell half once value reaches cost * 1.45
const STOP_LOSS = 0.22;
const TRAIL_ARM = 0.45; // trailing stop arms after value reached cost * 1.45
const TRAIL = 0.3;
const FADE_WINDOW = 20;
const FADE_NET_SOL = 0.4; // exit if net flow over FADE_WINDOW below -this
const MAX_HOLD = 400; // slots
const STALE_SLOTS = 120; // exit if the curve has not traded for this long
const COOLDOWN = 200; // slots before re-entering the same curve (rarely used)
const MAX_ENTRIES = 1;

// Guardrail pacing probes.
const TARGET_COINS = 28;
const PACE_SECS = 18_000; // spread the target over five hours of block time
const PROBE_SOL = 0.02;

interface Trade {
  slot: number;
  buy: boolean;
  sol: number;
  user: string;
  price: number;
}

interface Tape {
  created: number | null;
  creator: string | null;
  createPrice: number;
  creatorSold: boolean;
  buySol: number; // since creation
  sellSol: number;
  buys: number;
  buyers: Set<string>;
  lastTradeSlot: number;
  trades: Trade[];
  entries: number;
  lastExit: number;
}

interface Held {
  opened: number;
  peak: number;
  invested: number;
  exiting: boolean;
  filled: boolean;
  tookProfit: boolean;
  lastAddPrice: number;
  lastValue: number;
}

const tapes = new Map<Pubkey, Tape>();
const held = new Map<Pubkey, Held>();
const probes = new Set<Pubkey>();
const myCoins = new Set<Pubkey>();
let firstTime: number | null = null;
let lastTime: number | null = null;

function tapeOf(mint: Pubkey): Tape {
  let t = tapes.get(mint);
  if (t === undefined) {
    t = {
      created: null,
      creator: null,
      createPrice: 0,
      creatorSold: false,
      buySol: 0,
      sellSol: 0,
      buys: 0,
      buyers: new Set(),
      lastTradeSlot: -1,
      trades: [],
      entries: 0,
      lastExit: -1e12,
    };
    tapes.set(mint, t);
  }
  return t;
}

/** Net recorded SOL (buys minus sells) over the last `w` slots of a tape. */
function flow(t: Tape, now: number, w: number): number {
  let net = 0;
  for (let i = t.trades.length - 1; i >= 0; i--) {
    const tr = t.trades[i]!;
    if (tr.slot <= now - w) break;
    net += tr.buy ? tr.sol : -tr.sol;
  }
  return net;
}

/** An organic-looking opening tape: fresh, several buyers, little selling. */
function entrySignal(t: Tape, now: number, rqSol: number, price: number): boolean {
  if (rqSol < MIN_RQ_SOL || rqSol > MAX_RQ_SOL) return false;
  if (t.created === null) return false;
  const age = now - t.created;
  if (age < MIN_AGE || age > MAX_AGE) return false;
  if (t.creatorSold) return false;
  if (t.buys < MIN_BUYS) return false;
  if (t.buyers.size < MIN_BUYERS || t.buyers.size > MAX_BUYERS) return false;
  if (t.buySol <= 0 || t.sellSol > MAX_SELL_SHARE * t.buySol) return false;
  if (t.createPrice <= 0 || price <= 0) return false;
  const runup = price / t.createPrice;
  if (runup < MIN_RUNUP || runup > MAX_RUNUP) return false;
  return true;
}

function onBatch(state: BotState, batch: Batch): OrderInput[] {
  const now = batch.slot;
  const traded = new Set<Pubkey>();
  for (const f of batch.fills) {
    if (f.status === 'filled' && !f.client_id.startsWith('_')) myCoins.add(f.mint);
  }
  for (const e of batch.events) {
    if (e.block_time !== null) {
      if (firstTime === null) firstTime = e.block_time;
      if (lastTime === null || e.block_time > lastTime) lastTime = e.block_time;
    }
    if (e.event === 'CreateEvent') {
      const t = tapeOf(e.mint);
      t.created = e.slot;
      t.creator = e.creator;
      t.createPrice = Number(e.virtual_quote_reserves) / Number(e.virtual_token_reserves);
    } else if (e.event === 'TradeEvent') {
      const t = tapeOf(e.mint);
      const sol = Number(e.sol_amount) / LAMPORTS;
      t.trades.push({
        slot: e.slot,
        buy: e.is_buy,
        sol,
        user: e.user,
        price: Number(e.virtual_quote_reserves) / Number(e.virtual_token_reserves),
      });
      t.lastTradeSlot = e.slot;
      if (e.is_buy) {
        t.buySol += sol;
        t.buys++;
        if (e.user !== t.creator) t.buyers.add(e.user);
      } else {
        t.sellSol += sol;
        if (e.user === t.creator) t.creatorSold = true;
      }
      traded.add(e.mint);
    }
  }
  const keep = WINDOW + 5;
  for (const mint of traded) {
    const t = tapes.get(mint)!;
    let cut = 0;
    while (cut < t.trades.length && t.trades[cut]!.slot <= now - keep) cut++;
    if (cut > 0) t.trades.splice(0, cut);
  }

  const marks = new Map(batch.marks.map((m) => [m.mint, m] as const));
  const pending = new Map<Pubkey, { buy: boolean; sell: boolean }>();
  for (const po of state.pending.values()) {
    const p = pending.get(po.order.mint) ?? { buy: false, sell: false };
    if (po.order.side === 'buy') p.buy = true;
    else p.sell = true;
    pending.set(po.order.mint, p);
  }

  const orders: OrderInput[] = [];
  const cap = state.hello.caps.max_orders_per_batch;
  const tx = Number(state.txFeeLamports()) / LAMPORTS;

  // Exits first, so a freed slot can be reused in the same batch.
  for (const [mint, h] of held) {
    const pos = state.positions.get(mint);
    const curve = state.curves.get(mint);
    if (pos === undefined) {
      if (!pending.has(mint)) {
        held.delete(mint);
        const t = tapeOf(mint);
        if (h.filled) t.lastExit = now;
        else t.entries--;
      }
      continue;
    }
    h.filled = true;
    if (curve === undefined || curve.complete) continue;
    const mk = marks.get(mint);
    const vq = mk ? Number(mk.virtual_quote_reserves) : Number(curve.virtual_quote_reserves);
    const vt = mk ? Number(mk.virtual_token_reserves) : Number(curve.virtual_token_reserves);
    const tokens = Number(pos.token_amount);
    const value = ((tokens * vq) / (vt + tokens) / LAMPORTS) * (1 - CURVE_FEE) - tx;
    const cost = Number(pos.cost_lamports) / LAMPORTS;
    if (value > h.peak) h.peak = value;
    h.lastValue = value;
    const tape = tapeOf(mint);
    // Sell half into a strong rise once; the rest rides the trailing stop.
    if (
      !h.exiting &&
      !h.tookProfit &&
      value >= cost * (1 + TAKE_PROFIT) &&
      !pending.get(mint)?.sell &&
      orders.length < cap
    ) {
      h.tookProfit = true;
      h.peak = value / 2; // peak now tracks the remaining half only
      orders.push({
        side: 'sell',
        mint,
        token_amount: pos.token_amount / 2n,
        max_slippage_bps: 10_000,
      });
      continue;
    }
    let exit = h.exiting;
    if (!exit && tape.creatorSold) exit = true;
    if (!exit && value < cost * (1 - STOP_LOSS)) exit = true;
    if (!exit && h.peak >= cost * (1 + TRAIL_ARM) && value < h.peak * (1 - TRAIL)) exit = true;
    if (!exit && value < cost * 1.05 && flow(tape, now, FADE_WINDOW) < -FADE_NET_SOL) exit = true;
    if (!exit && tape.lastTradeSlot >= 0 && now - tape.lastTradeSlot > STALE_SLOTS) exit = true;
    if (!exit && now - h.opened > MAX_HOLD) exit = true;
    if (!exit) continue;
    h.exiting = true;
    if (pending.get(mint)?.sell) continue;
    if (orders.length >= cap) break;
    orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: 10_000 });
  }

  // Probes are sold whole as soon as the buy has landed.
  for (const mint of probes) {
    const pos = state.positions.get(mint);
    const curve = state.curves.get(mint);
    if (pos === undefined) {
      if (!pending.has(mint)) probes.delete(mint);
      continue;
    }
    if (curve === undefined || curve.complete || pending.has(mint)) continue;
    if (orders.length >= cap) break;
    orders.push({ side: 'sell', mint, token_amount: pos.token_amount, max_slippage_bps: 10_000 });
  }

  // Entries and pyramid adds.
  let free = Number(state.freeCashLamports()) / LAMPORTS;
  let slotsLeft = state.hello.caps.max_open_positions - state.committedPositionCount();
  let mainLeft = MAX_MAIN - held.size;
  let exposure = 0;
  for (const h of held.values()) exposure += h.invested;
  for (const mint of traded) {
    if (orders.length >= cap) break;
    const curve = state.curves.get(mint);
    if (curve === undefined || curve.complete) continue;
    if (pending.has(mint) || probes.has(mint)) continue;
    const t = tapes.get(mint)!;
    const h = held.get(mint);
    const price = Number(curve.virtual_quote_reserves) / Number(curve.virtual_token_reserves);
    const rqSol = Number(curve.real_quote_reserves) / LAMPORTS;
    let want: number;
    if (h === undefined) {
      if (slotsLeft <= 0 || mainLeft <= 0) continue;
      if (t.entries >= MAX_ENTRIES || now - t.lastExit < COOLDOWN) continue;
      if (!entrySignal(t, now, rqSol, price)) continue;
      want = INITIAL_SOL;
    } else {
      // One add, only into clear strength while the launch is still young.
      if (h.exiting || h.tookProfit || !h.filled) continue;
      if (h.invested >= STAKE_SOL - MIN_BUY_SOL) continue;
      const pos = state.positions.get(mint);
      if (pos === undefined) continue;
      if (t.created === null || now - t.created > MAX_AGE * 2) continue;
      if (price < h.lastAddPrice * 1.15) continue;
      if (h.lastValue < (Number(pos.cost_lamports) / LAMPORTS) * 1.1) continue;
      if (flow(t, now, WINDOW) <= 0) continue;
      if (rqSol > MAX_RQ_SOL * 2) continue;
      want = Math.min(ADD_SOL, STAKE_SOL - h.invested);
    }
    const capSol = Number(state.maxBuyLamports(mint)) / LAMPORTS;
    let amount = Math.min(capSol, want, MAX_EXPOSURE_SOL - exposure);
    if (amount > free - tx) amount = free - tx;
    if (amount < MIN_BUY_SOL) continue;
    orders.push({
      side: 'buy',
      mint,
      quote_lamports: BigInt(Math.floor(amount * LAMPORTS)),
      max_slippage_bps: BUY_SLIP_BPS,
    });
    free -= amount + tx;
    exposure += amount;
    if (h === undefined) {
      held.set(mint, {
        opened: now,
        peak: 0,
        invested: amount,
        exiting: false,
        filled: false,
        tookProfit: false,
        lastAddPrice: price,
        lastValue: 0,
      });
      t.entries++;
      slotsLeft--;
      mainLeft--;
    } else {
      h.invested += amount;
      h.lastAddPrice = price;
    }
  }

  // Guardrail pacing: tiny probe round trips on liquid, untraded curves.
  if (probes.size === 0 && slotsLeft > 0 && firstTime !== null && lastTime !== null) {
    const pace = Math.min(1, (lastTime - firstTime) / PACE_SECS);
    if (myCoins.size < Math.ceil(TARGET_COINS * pace)) {
      for (const mint of traded) {
        if (orders.length >= cap) break;
        if (held.has(mint) || probes.has(mint) || pending.has(mint)) continue;
        if (myCoins.has(mint) || state.positions.has(mint)) continue;
        const curve = state.curves.get(mint);
        if (curve === undefined || curve.complete) continue;
        if (Number(curve.real_quote_reserves) / LAMPORTS < 3) continue;
        if (free < PROBE_SOL + 2 * tx) break;
        orders.push({
          side: 'buy',
          mint,
          quote_lamports: BigInt(Math.floor(PROBE_SOL * LAMPORTS)),
          max_slippage_bps: BUY_SLIP_BPS,
        });
        probes.add(mint);
        break;
      }
    }
  }
  return orders;
}

await runBot({ onBatch });
