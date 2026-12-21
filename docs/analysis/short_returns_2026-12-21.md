# How often can one prime divide two actual Euclid numbers?

21 December 2026 · [Research plan](mullin_research_plan_2026-12-20.md) · [Deletion argument](retained_hits_2026-12-21.md) · [ShortReturns.lean](../../EM/Population/ShortReturns.lean)

**For a typical prime, many repeated hits require very large products of choices above that prime.** The estimates are unconditional for the original greedy sequence from 2. They apply to every prime outside one set $\mathcal E$ with $\sum_{p\in\mathcal E}1/p<\infty$, including primes never selected. There is no time cutoff. The same exceptional set works for all the thresholds and intervals below.

Write $P_0=2$, $E_i=P_i+1$, $q_i=\operatorname{minFac}(E_i)$, $P_{i+1}=P_iq_i$. A hit of $p$ means $p\mid E_i$. Put $k=\lfloor\log_{16}p\rfloor$ and define
$$
 W(u,v)=\prod_{u\le j<v}q_j,\qquad
 W_{>p}(u,v)=\prod_{\substack{u\le j<v\\q_j>p}}q_j .
$$

## The contribution from larger choices

For every integer $m\ge1$, the number of **starting hits** $u$ for which some later hit $v$ satisfies $W_{>p}(u,v)\le p^m$ is at most
$$
 \left\lfloor\frac{p}{m}\right\rfloor+256(k+1)^4m^2.
$$
This is [light_count](../../EM/Population/ShortReturns.lean#L482). It allows arbitrarily many intervening smaller choices.

In particular, take $m=32\cdot 2^k$. For $k\ge64$ the count is strictly less than $8^k$ by [few_light](../../EM/Population/ShortReturns.lean#L511). For a selected prime $p=q_i$, every earlier hit has a later hit by time $i$. Therefore, with fewer than $8^k$ exceptions among these earlier hits, the product of choices **strictly above** $p$ before the very next hit exceeds $p^{32\cdot 2^k}$. The intervals up to the next hit are disjoint. A single large choice can account for only one of them.

For the proof take the first later hit after each qualifying start. Passing to the first later hit can only decrease the product. Split the disjoint intervals $[u,v)$ into two types.

* More than $m$ choices are at most $p$. There are at most $p/m$ such intervals because the chosen primes are distinct.
* At most $m$ choices are at most $p$. Then $W(u,v)\le p^{2m}\le 2^{8(k+1)m}$. Apply the following pair bound at bit length $8(k+1)m$.

See [disjoint_count](../../EM/Population/ShortReturns.lean#L449). The numerical specialization uses $p<16^{k+1}$ and $524288(k+1)^4<2^k$ for $k\ge64$.

## Counting all pairs at every bit length

For every integer $a\ge0$, the number of **pairs** $u<v$ with $p\mid E_u$, $p\mid E_v$ and $W(u,v)\le 2^a$ is at most
$$
 4(k+1)^2a^2.
$$
The hits may have other hits between them. The proof of [bound](../../EM/Population/ShortReturns.lean#L220) counts in two directions.

1. For a fixed pair, $E_u W(u,v)-E_v=W(u,v)-1$. All the primes in $[16^k,16^{k+1})$ hitting both endpoints divide this same positive integer. Each such prime is at least $2^{k+1}$, so at most $a/(k+1)$ can share the pair. This is [shared_count](../../EM/Population/ShortReturns.lean#L48).
2. For any prime $p<X$ hitting at $u$, greediness gives $q_u\le p<X$. Distinctness recovers $u$ from $q_u$. The lag $v-u$ lies between 1 and $a$ since each multiplier is at least two. Thus at most $Xa$ pairs occur, even if the last hit occurs very late. See [positions](../../EM/Population/ShortReturns.lean#L76).
3. For $X=16^{k+1}$ the [total number of incidences](../../EM/Population/ShortReturns.lean#L95) is at most $Xa^2/(k+1)$. For fixed $a>0$, at most $X/(k+1)^3$ primes have more than $(k+1)^2a^2$ pairs.
4. Exclude these primes at $a=2,4,\dots,2^{4(k+1)}$. This costs at most $4X/(k+1)^2$ primes in the block and at most $64/(k+1)^2$ in reciprocal sum. For $1\le a<p$ round up to one of the tested lengths, at most $2a$. For $a\ge p$ use the trivial $p^2$ bound from the two selected primes. No pair occurs for $a=0$. See [excluded_count](../../EM/Population/ShortReturns.lean#L150) and [summable](../../EM/Population/ShortReturns.lean#L163).

## How many hits fit in an interval?

Let $H$ count the hits after the first in $[u,v]$, taking $H=0$ if there are no hits. Set $L=\lfloor\log_2 W(u,v)\rfloor$. Then
$$
 \boxed{H^3\le72(k+1)^2 L^2.}
$$

For any positive integer $a$ group the hits $j$ by $\lfloor\log_2 W(u,j)/a\rfloor$. There are at most $\lfloor L/a\rfloor+1$ groups. Each hit except the last in a group starts a distinct pair of bit length at most $a$. Consequently $H\le \lfloor L/a\rfloor+4(k+1)^2a^2$ by [packing](../../EM/Population/ShortReturns.lean#L287). If $H>0$, take $a=\lfloor2L/H\rfloor+1$. Then $2L<aH\le3L$ since $H\le L$. Thus $H\le8(k+1)^2a^2$, which proves [cubic](../../EM/Population/ShortReturns.lean#L323).

At selection $p=q_i$, the endpoint $i$ is a hit. For any $u\le i$, $H$ in $[u,i]$ is exactly the number of earlier starts $j\in[u,i)$ with $W(j,i)\equiv1\bmod p$. The stages where this bound fails for even one start $u$ have finite reciprocal sum by [selected_sum](../../EM/Population/ShortReturns.lean#L386).

## What is still missing

These estimates bound visits to the actual residue $-1\bmod p$. A permanently missed prime can have no visits at all. The exceptional set can also contain any particular proposed miss. The [repeat obstruction](mullin_research_plan_2026-12-20.md) instead concerns a different residue at a fixed missed prime $r$. Its repeat stages need not give a single earlier hit of the selected $p$.

The outstanding question is whether the chronological restrictions at the moving $p$ can bound concentration at fixed $r$. One concrete test is to separate repeats by whether $p$ divides any earlier $E_j$ within the same [slot group](window_escape_2026-12-20.md). A count based on pairs alone will lose the entire class of first hits. For the other class the size of the choices above $p$ between successive hits now has a quantitative role.

## Verification

EM and EMRegistry built successfully. All 16 direct axiom checks passed, together with the audit of 7,907 library and 473 registry declarations. Only standard axioms were found.
