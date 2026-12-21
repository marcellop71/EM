# What a repeated least factor forces in the recent selection history

20 December 2026 · [Research plan](mullin_research_plan_2026-12-20.md) · [WindowEscape](../../EM/Population/WindowEscape.lean) · [MultiplierPowers](../../EM/Population/MultiplierPowers.lean) · [PredecessorSieve](../../EM/Population/PredecessorSieve.lean)

**A repeat with few suitable earlier windows has finite reciprocal cost.** The bound allows arbitrarily late selections. Under Weak Mullin, a permanent miss would still force one fixed repeat class to have positive upper harmonic density even after removing all those exceptional selections. Bounding the remaining mass from above is open.

## Statement on the orbit of 2

Let $P_0=2$, $E_i=P_i+1$, $p_i=\min\{p\text{ prime}:p\mid E_i\}$, $P_{i+1}=P_i p_i$. Write $L_i(b)$ for the least prime factor of $bP_i+1$. Fix a positive integer $b$ and a prime $r$. A repeat at $i$ means $L_i(b)=L_{i+1}(b)=r$. Both products are on the original orbit.

At a repeat write $p=p_i$, $16^k\le p<16^{k+1}$, $D=8^k(k+1)^2$ and $W(h,i)=\prod_{h\le t<i}p_t$. With exceptions whose **unnormalized** sum of $1/p$ converges, there are more than $8^k/2>p^{3/4}/16$ distinct indices $h<i$ satisfying all of the following.

* $L_h(b)=r$ and $W(h,i)\equiv1\pmod r$.
* $W(h,i)$ is outside the $r$-th powers modulo $p$. In particular $p$ does not divide $E_h$.
* Fewer than $D$ stages $t\in[h,i)$ have $p_t<16^{k+1}$. These include every earlier hit of $p$ in that interval.

The starts are distinct indices. The values of $W(h,i)$ modulo $p$ may repeat. The estimate implies $p^3<(16i)^4$ outside the same exceptional set. There is no upper bound on $i$ in terms of $p$. See `opportunities`, `pairs`, `many`, `size`, `thin` and `loss` in WindowEscape.

## Why the time restriction matters

At the selection of $p$, $P_i=-1\bmod p$ and $P_h W(h,i)=P_i$. Therefore
$$
p\mid E_h\quad\Longleftrightarrow\quad W(h,i)=1\pmod p.
$$
For $h<i$ such a hit requires $p_h<p$ by minimality and distinctness. This is the use of the greedy rule in `smaller`. It lets us measure time by counting choices below $16^{k+1}$, retaining **every** stage that could have shielded $p$ with a smaller factor. A window can be very long in ordinary time while short in this count. Every multiplier still appears in the product $W$.

## A count allowing different exceptions at each prime

Fix **any** family of stages $A$. At stage $i\in A$ ask, simultaneously for every $0<d<p_i-1$, for more than $8^k$ earlier $j\in A$ in the same size block with $p_j^d\ne1\bmod p_i$. First ignore the restriction on how recent $j$ is.

At most $64\cdot8^k$ stages in the block fail this test (`WindowEscape.count`). Suppose there are at least $2m$ failures with $m=32\cdot8^k$. Use the first $m$ in time as a set $B$ of multipliers and the last $m$ as a set $C$ of moduli. All are below $X=16^{k+1}$. For each $p\in C$ there is an exponent $d_p$ and a subset $G_p\subseteq B$ of size at least $m-m/32$ satisfying the power equation. The discarded subset can be different at every $p$.

As in the [earlier generation proof](multiplier_powers_2026-12-19.md), choose a generator $g_p$ and set
$$
f_p(a)=\mathbf1_{a^{d_p}=1}-\mathbf1_{(g_pa)^{d_p}=1}\quad\text{in residue tests modulo }p.
$$
These functions have mean zero, absolute value at most one, and value one on products of elements of $G_p$. Complete periods cancel for distinct moduli by the Chinese remainder theorem. With $F=\sum_{p\in C} f_p$ the second moment is at most $m(X^3+m X^2)$ on $0\le a<X^3$.

The new step uses the $\binom m3$ distinct integer products of triples from $B$. For each $p$ at least three quarters of those triples lie entirely in $G_p$. Even scoring every other triple at $-1$, the mean of $f_p$ on the triples is at least $1/2$. Consequently
$$
\binom m3 m^2 \le 4\sum_{0\le a<X^3}F(a)^2
\quad\Longrightarrow\quad m^4\le192 X^3.
$$
Our choice of $m$ gives $m^4=256 X^3$, a contradiction. The more general `MultiplierPowers.dense_count` allows a mean lower bound $1/K$ and gives $48 K^2 X^3$ on the right. At $K=1$ it recovers the original bound.

## Localizing the estimate

Let $s_k(i)$ count the $t<i$ with $p_t<X$. Distinctness gives $s_k(i)\le X$. Partition $A$ by $\lfloor s_k(i)/D\rfloor$ at the current block. The preceding proof applies separately in each group. Thus the reciprocal sum of the failures in this block is at most
$$
\frac{64\cdot8^k}{16^k}\left(\left\lfloor\frac{16^{k+1}}{D}\right\rfloor+1\right)
\le \frac{1024}{(k+1)^2}+\frac{64}{2^k}.
$$
Summing gives `local_exceptions`. The square on $k+1$ pays for partitioning the ordered history. Any preassigned condition such as $i\ge 2p_i$ may be included in the family before applying the estimate.

## From multipliers to actual windows

Take $A$ to be the repeats at $b,r$. A repeat gives $p\equiv1\bmod r$. Apply the localized estimate with $d=(p-1)/r$. For each of the resulting $j$,
$$
W(j,i)=p_j W(j+1,i),\qquad p_j^d\ne1\pmod p.
$$
At least one of those two window products has $d$-th power different from 1. Both products are units modulo $p$. By Fermat the chosen one cannot be an $r$-th power. It cannot be the empty product either. At both starts $bP_h=-1\bmod r$, just as at $i$, forcing the return modulo $r$. Since $s_k(i)-s_k(j)<D$, the same inequality holds at the chosen start. Each start arises from at most two values of $j$, accounting for the factor two.

## How much still needs to be excluded?

Assume that the missed primes have finite reciprocal sum and Mullin fails. Let $r$ be the eventual least missing prime. There is a **single** $2\le b<r$ such that, writing $A_{b,r}$ for the repeats satisfying the window count and delay bound,
$$
\limsup_{X\to\infty}
\frac{1}{\log\log X}\sum_{\substack{i\in A_{b,r}\\p_i\le X}}\frac1{p_i}
\ \ge\ \frac{1}{(r-1)(r-2)}.
$$
Lean states this as `concentration` using arbitrarily large cutoffs above every strictly smaller threshold. By `PredecessorSieve.repeat_lower`, the total mass in $r-2$ classes eventually exceeds every constant below $1/(r-1)$. Choose the maximizing $b$ along an unbounded subsequence. The mass lost by keeping only these windows tends to zero by `loss`.

The argument cannot yet bound the left side from above. Its second moment works for any ordered list of distinct primes. The specific connection to greediness is the control of the stages that could have hidden earlier hits. The result gives no independence between the value $P_i\bmod r$ and the selection of $p_i$.

**Next calculation.** At fixed $X=16^{k+1}$ write $u<v$ for consecutive stages with multipliers below $X$ and set $G=\prod_{u<t<v}p_t$. Then $P_v=P_u p_u G$. For every intermediate $t$, both $p_t$ and $E_t$ are free of prime divisors below $X$. In particular, for every prime $s<X$, every proper prefix $H$ of that gap product satisfies $P_u p_u H\ne-1\bmod s$. These simultaneous constraints retain the large intervening choices that the time count leaves unrestricted. The next question is whether they limit the concentration of the **final** gap products modulo a fixed missed $r$. The empty gap gives $G=1$ and has to be allowed. This is a proposed direction, with no bound for $G$ claimed.

## Verification

The local Lean 4.35.0 build of EM and EMRegistry passed. The axiom gate checked 7,616 EM declarations and all 473 registry declarations. Direct axiom checks for 25 results, including the new counting theorem, the localized bound and the conditional concentration theorem, reported only `propext`, `Classical.choice` and `Quot.sound`. The argument needs no additional PF1 input.
