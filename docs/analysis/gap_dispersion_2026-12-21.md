# What can happen between two small choices?

21 December 2026 · [Research plan](mullin_research_plan_2026-12-20.md) · [Earlier window bound](window_escape_2026-12-20.md) · [GapDispersion.lean](../../EM/Population/GapDispersion.lean)

**For almost every prime in the sense of reciprocal sums, a stretch of larger choices with enough reciprocal weight forces changes in every proper power projection of the product.** One exceptional set works for all stretches and all exponents. The prime being tested can be a future selection or a permanent miss. This gives a new restriction on the intervening steps omitted by the earlier time count. The bound still allows a walk to keep avoiding one prescribed residue.

## The estimate

As before, $P_0=2$, $p_j$ is the least prime factor of $P_j+1$ and $P_{j+1}=P_j p_j$. Fix a family $A$ of stages. For example, take all stages or take exactly the repeats at one pair $b,r$. The choice of $A$ must precede the choice of the test prime $p$. For an interval $I=[u,v)$ write
$$
M(I)=\sum_{j\in A\cap I}\frac1{p_j},\qquad
C_{p,d}(I)=\sum_{\substack{j\in A\cap I\\p_j^d\not\equiv1\pmod p}}\frac1{p_j}.
$$

There is a set $B_A$ with $\sum_{p\in B_A}1/p<\infty$. For every prime $p\notin B_A$, put
$$
k=\lfloor\log_{1024}p\rfloor,\qquad H=2^{2^k}.
$$
For **every** $0<d<p-1$ and every interval with $p_j>p$ for all $j\in I$, [gap_weight](../../EM/Population/GapDispersion.lean) gives
$$
M(I)\le \frac4{2^k}+\frac{v-u}{2\cdot4^k H}+128 C_{p,d}(I).
$$
For $v-u\le H$ the two error terms sum to at most $5/2^k$ (`short_gap`). There is no upper cutoff on the multipliers. If $M(I)>10/2^k$ in such an interval then more than $1/256$ of the weight comes from changes.

When $p\nmid P_v$, cancellation gives
$$
p_j^d\ne1\pmod p\quad\Longleftrightarrow\quad P_{j+1}^d\ne P_j^d\pmod p .
$$
Also $P_j\ne-1\bmod p$ for every $j\in I$ by minimality. The endpoint $P_v$ may equal $-1$ and $p$ may be taken there. If both endpoints of every tested step in $A\cap I$ lie in a single coset of the kernel of $x\mapsto x^d$, then $C_{p,d}=0$. A short enough interval of this kind has $M(I)\le5/2^k$ (`safe`, `change_iff`, `constant_gap`).

## How to get one exception bound for arbitrary intervals

Fix $m\ge4$ and $Y$. Read just the stages of $A$ with $Y/2\le p_j<Y$ in their actual order. A bad modulus is a prime $p<Y$ for which **some** interval contains at least $2m$ entries of this list and at most $m/32$ changes for **some** $0<d_p<p-1$.

1. Choose one such interval per bad modulus. Group them by the number of list entries before their left endpoint, divided by $m$ and rounded down. There are at most $\lfloor Y/m\rfloor+1$ groups by distinctness.
2. Within a group the latest left endpoint and earliest right endpoint still enclose at least $m$ common entries. The counts before the left endpoints differ by less than $m$. Retain exactly $m$ common entries. Each modulus can have its own exceptional entries.
3. For $a$ moduli in a group, the [unequal second moment](../../EM/Population/MultiplierPowers.lean) gives $a m^3\le192Y^3$. Indeed at least three quarters of the distinct triple products of the common entries score $+1$ at each modulus in the [previous argument](window_escape_2026-12-20.md). Thus $\binom m3 a^2\le4 a(Y^3+aY^2)$. Use $a\le Y$ and $m^3\le24\binom m3$.

This proves `count`. For a good modulus, cut any interval after each $2m$ list entries. Each complete piece gives more than $m/32$ changes. Thus the entry count satisfies $N\le 2m+64N_{\rm change}$. At $Y=Rm$, weighting the entries gives $M_{\rm band}\le 4/R+128C_{\rm band}$ (`proportion`, `band_weight`).

## Summing scales

For $1024^k\le p<1024^{k+1}$ take $R=4^k$ and $m=4\cdot 2^t$ for $0\le t<2^k$. Each band excludes at most $192(R+1)R^3\le384R^4$ primes. Together they cost at most $384\cdot512^k$ primes and hence at most $384/2^k$ in reciprocal sum in this block (`excluded_card`, `summable`).

The bands cover $[2R,2RH)$. Those with $Y\le p$ are empty in a gap. The lower cutoff is at most $p$, and beyond the upper cutoff the total weight is at most $(v-u)/(2RH)$. Summing the band errors costs $4/2^k$. Restricting to gaps was needed here to omit the low bands. The interval count itself holds without the gap assumption.

## Effect on the single-miss case

Fix $b,r$ with $r$ prime and let $A$ be the stages where $bP_j+1$ and $bP_{j+1}+1$ both have least prime factor $r$. Suppose $i\in A$, $p=p_i$ and $p\notin B_A$. Set $d=(p-1)/r$, possible since $p\equiv1\bmod r$. Consider any gap before the selection, $u\le v\le i$ and $v-u\le H$.

For each change at $j\in A\cap I$, at least one of $h=j,j+1$ satisfies
$$
W(h,i)\equiv1\pmod r,\qquad W(h,i)\notin(\mathbf F_p^\times)^r,\qquad p\nmid P_h+1.
$$
This follows by dividing the two windows to get $p_j$. Write $D(I)$ for the sum of $1/p_j$ over earlier repeats with at least one such endpoint. Count a pair once. Then $M(I)\le5/2^k+128D(I)$ by `repeat_gaps`.

Assuming Weak Mullin and a permanent miss, `GapDispersion.concentration` still gives one fixed $b$ at the eventual least miss $r$ with upper harmonic density at least $1/((r-1)(r-2))$ **even requiring both the previous local window count and this inequality for all earlier gaps**. The weight measuring that density is $1/p_i$, distinct from the $1/p_j$ used inside the gaps.

## What remains

The estimate can be vacuous on a gap of tiny reciprocal weight. A single enormous choice can alter the product modulo the fixed $r$ at arbitrarily small cost. Even on a gap with many changes, successive ratios can cancel. The second moment controls the separate multipliers, and the product at the end of the gap is still undetermined.

The next test should explicitly keep the products $G$ of the steps between successive choices at or below a fixed cutoff. For every prime $p$ at or below that cutoff, a gap starting at $u$ forbids $P_u G'\equiv-1\pmod p$ for every proper prefix product $G'$ of $G$. The endpoint is allowed to be a hit. A useful bound would distinguish gaps by their **final** $G\bmod r$ even when $M(I)$ is tiny. The challenge is to use these simultaneous restrictions from the greedy rule.

The [follow-up on final products](gap_endpoints_2026-12-21.md) carries this out across varying cutoffs. The problem at one specified cutoff remains open.

## Verification

The full build of EM and EMRegistry passed. The axiom audit checked 7,649 library declarations and all 473 registry declarations. None depended on nonstandard axioms. Direct checks of 20 results, including the combined concentration theorem, reported only propositional extensionality, classical choice and quotient soundness.
