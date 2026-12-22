# Missed primes that are hit must be hit together

23 December 2026 · [Handover](handoff_2026-12-22.md) · [Return sum](return_sum_2026-12-22.md) · [CompanionPrimes.lean](../../EM/Population/CompanionPrimes.lean) · [SharedHits.lean](../../EM/Population/SharedHits.lean)

**From any family of primes one can discard a subfamily of bounded reciprocal sum so that every hit of a remaining prime is shared with many other remaining primes of the same size.** The bound is $D+128$ for a free parameter $D\ge0$. The result is unconditional for the orbit from 2. It restricts primes that are hit and never selected. It says nothing about primes that are never hit, and both Mullin conjectures remain open.

The two modules were written by the previous session and left uncommitted without their final statements. I added `removed_bound`, `removed_summable`, `summable_iff`, `core_complete` and `weak_iff_core`, and split `CompanionPrimes.realize` so that it can be applied to the core.

## Statement

Write $P_0=2$, $E_i=P_i+1$, $q_i=\operatorname{minFac}(E_i)$, and $L(q)=1+\sum_{r\le q}1/r$ over primes. A hit of $p$ at $i$ means $p\mid E_i$. Put
$$
 k=\lfloor\log_{16}p\rfloor,\qquad c_i=q_iL(q_i)^2,\qquad
 j=k-\lfloor\log_{16}q_i\rfloor,\qquad \sigma_j=\frac1{(j+1)(j+2)} .
$$
For a set $A$ of primes, the **companions** of $p$ at $i$ are the primes $r\ne p$ in $A$ with $r\mid E_i$ and $\lfloor\log_{16}r\rfloor=k$. Two tests are applied at a hit.

* **Mass.** $p$ and its companions have reciprocal sum at least $D\sigma_j/c_i$.
* **Escape**, required only when $c_i\le2^k$. For every $0<d<p-1$, more than $8^k$ companions $r$ satisfy $r^d\not\equiv1\pmod p$.

Start from any family $\mathcal P$ of primes. In each round discard every prime with a hit failing either test, the companions being taken in the current family. The **core** is what is never discarded.

1. The discarded primes have reciprocal sum at most $D+128$ (`removed_bound`).
2. Every hit of a core prime passes both tests with companions in the core (`stable`).
3. At a hit with $c_i\le2^k$ and $k\ge40$, after deleting any set $S$ of companions with $4|S|\le8^k$, some set of at most `SquareChoices.budget k` remaining core companions realizes every unit modulo $p^2$ by products without repetition (`core_complete`).
4. $\sum_{p\in\mathcal P}1/p$ converges if and only if the sum over the core does (`summable_iff`). With $\mathcal P$ the crowded primes of [GapCharges](greedy_2026-12-22.md), Weak Mullin is equivalent to convergence on their core, for every $D\ge0$ (`weak_iff_core`).

## Why the discarded primes are few

* **Mass.** At one stage and one size interval, order the failing primes by a priority and charge the whole interval to the one of highest priority. It fails the test, so the interval weighs less than $D\sigma_j/c_i$. The $\sigma_j$ sum to at most 1 over intervals, giving $D/c_i$ per stage (`sparse_stage`).
* **Escape.** In one interval at one stage, at most $64\cdot8^k$ primes can fail (`CompanionPrimes.count`). This is the earlier counting of [power kernels](square_choices_2026-12-21.md) applied to prime factors of one candidate instead of earlier choices. Each such prime weighs at most $16^{-k}$, and $c_i\le2^k$ makes the sum over $k$ at most $128/c_i$ (`stage`).
* **Stages.** The $q_i$ are distinct, so $\sum_i1/c_i\le1$ by the discounted sum of `GapCharges`.
* **Rounds.** Take the priority of a prime to be minus the round in which it is discarded. At its first failure, every prime discarded in the same or a later round still counts as a companion. So the single-round bounds apply to all rounds at once (`charge`).

## What it does not give

* **Primes never hit pass every test vacuously.** They all lie in the core. The statement concerns only part (b) of the handover's split.
* **No prime with a hit is shown to be discarded.** A core prime needs, at each hit, companion mass growing with $D$. For a fixed prime this fails once $D$ is large, but the bound $D+128$ grows too.
* **A sufficient condition for part (b).** If for some $D$ every hit of a missed prime had total missed weight in its interval below $D\sigma_j/c_i$, the missed primes with a hit would have reciprocal sum at most $D+128$. I have no bound of this kind. Many missed primes dividing one candidate contradict nothing known.

## Combination with the bound on shared primes

**The combination gives a statement about two hits and no bound on the core.** Let $p$ be a core prime with $k\ge1$, hit at stages $u<v$ with $c_u,c_v\le2^k$, and let the product of the choices on $[u,v)$ be at most $2^m$. Then there are sets $B_u,B_v$ of core primes of the size of $p$, dividing $E_u$ and $E_v$ respectively, with
$$
 |B_u|>8^k,\qquad |B_v|>8^k,\qquad (k+1)\,|B_u\cap B_v|\le m .
$$
This is `SharedHits.fresh`. It uses the escape test at $d=1$ and `ShortReturns.shared_count`. If $m<(k+1)8^k$, each hit has a core companion that does not divide the other candidate.

No counting of this kind can show that a core prime has no hit. The tests ask for the following weight at a stage $i$ and a size interval $k$ in which a core prime is hit.

* Mass: at least $D\sigma_j/c_i$. Over all intervals this is at most $D/c_i$.
* Escape, only when $c_i\le2^k$: more than $8^k$ primes, each of weight at least $16^{-k-1}$. Over the intervals concerned this is at most $1/(8c_i)$.

Since $\sum_i1/c_i\le1$, the total weight asked for at all stages is at most $D+1/8$, even if no companion is ever used twice. The reciprocals of the primes in the intervals diverge. So a limit on how often companions are shared cannot conflict with the tests. The thresholds are summable by design, which is what makes the discarded part bounded.

A stronger test would have to ask for a total weight that diverges, and then the discarded primes would no longer have bounded reciprocal sum by this argument. I see no way around this within the scheme.

## Verification

`lake build EM EMRegistry` passed. The axiom audit covered 8,086 EM declarations and 473 registry declarations with no nonstandard axioms. `CompanionPrimes.bound`, `realize`, `SharedHits.removed_bound`, `stable`, `core_complete`, `fresh` and `weak_iff_core` depend only on `propext`, `Classical.choice` and `Quot.sound`. The forbidden-term, placeholder and Lean-reference checks passed.
