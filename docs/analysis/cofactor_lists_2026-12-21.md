# How often can the same discarded factors be reused?

21 December 2026 · [Research plan](mullin_research_plan_2026-12-20.md) · [Larger factors and lifts](repeat_factors_2026-12-21.md) · [CofactorLists.lean](../../EM/Population/CofactorLists.lean)

**For a fixed prime $r$, even a growing list of possible cofactors up to $r$-th powers can cover only a family of finite reciprocal sum.** This is unconditional. There is no upper bound on the size of the integers on the list, and the list can be chosen after examining the entire orbit.

Write $P_0=2$, $E_j=P_j+1=q_jc_j$, $q_j=\operatorname{minFac}(E_j)$ and $P_{j+1}=P_jq_j$. Group the choices by $16^k\le q_j<16^{k+1}$. For each $k$ choose any list $D_k$ of at most $2^k$ natural numbers. The [list theorem](../../EM/Population/CofactorLists.lean#L232) gives
$$
\sum_{\substack{j:\ q_j\equiv1\bmod r\\
 E_j=q_j^a d x^r\ \text{for some }a,x,\ d\in D_{k(j)},\ r\nmid a}}
 \frac1{q_j}<\infty .
$$
Taking $a=1$ allows every representation $c_j=d x^r$, regardless of the actual multiplicity of $q_j$ in $E_j$. Taking $a=v_{q_j}(E_j)$ removes the entire selected prime from the residual factor $d$ whenever this valuation is nonzero modulo $r$.

## Consequence for individual primes

For each block name a set $T_k$ of primes such that $r^{|T_k|}\le2^k$. Outside a family of finite reciprocal sum, every stage with $q_j\equiv1\bmod r$ and $r\nmid v_{q_j}(E_j)$ has some prime
$$
s>q_j,\qquad s\notin T_k,\qquad s\mid E_j,\qquad r\nmid v_s(E_j).
$$
Indeed, if all such larger factors belong to $T_k$, reduce their exponents modulo $r$. The resulting product belongs to the list of at most $r^{|T_k|}$ possible products. All remaining powers go into $x^r$. See [outside](../../EM/Population/CofactorLists.lean#L287) and [outside_sum](../../EM/Population/CofactorLists.lean#L332).

For example, at $r=2$ all selected $q_j$ are odd. Even the $k$ most frequently reused larger primes in each block cannot account for the odd exponents at more than a summable family of stages with **odd selected multiplicity**. The qualification on the selected multiplicity matters.

## Counting common test values

At an earlier $q_i\equiv1\bmod r$, set $\pi_i(x)=x^{(q_i-1)/r}\bmod q_i$. A profile prescribes one value for each such $i$. To match it at $j$, the cofactor $c_j$ need only have the specified projections at earlier choices in the same size block.

1. For $i<j$, $q_jc_j=E_j\equiv1\bmod q_i$. Thus identical cofactor projections imply identical nonzero selected-prime projections. In the representation above take $av\equiv1\bmod r$. Then $\pi_i(q_j)^a\pi_i(d)=1$ and $\pi_i(c_j)=\pi_i(d)^v$ by [matching](../../EM/Population/CofactorLists.lean#L190). For a fixed $v$ and $d$ these values prescribe a single profile.
2. Let $A$ be a set of earlier primes in the progression and $B$ a set of later choices matching a single profile, all below $X$, with $|B|\ge4$. For each $p\in A$ let $z_p$ be the common nonzero projection of the primes in $B$. Each triple of distinct primes in $B$ has product with projection $z_p^3$. Subtract the indicator of a generator translate of this level set from its indicator. The difference has mean zero on a complete period and equals 1 on every triple product. The [second moment](multiplier_powers_2026-12-19.md) therefore gives
$$
 |A|\,|B|^3\le48X^3.
$$
This extension to arbitrary common values is [cosets](../../EM/Population/MultiplierPowers.lean#L263), applied to the orbit in [rectangle](../../EM/Population/CofactorLists.lean#L32).
3. From any finite collection of matches in a block, reserve the first $m$ in chronological order. Each later profile class has at most $n$ members if $n\ge4$ and $48X^3<mn^3$. With $L$ profiles the total count is at most $m+Ln$ by [list_bound](../../EM/Population/CofactorLists.lean#L94). This argument uses the same $m$ early tests for every later class.
4. Take $X=16^{k+1}$, $m=12^k$, $n=64\cdot7^k$ and $L\le2^k$. The inequality holds since $12\cdot7^3=4116>4096=16^3$ and $64^3>48\cdot16^3$. The [count](../../EM/Population/CofactorLists.lean#L118) is at most $65\cdot14^k$, so the block costs at most $65(14/16)^k$. This bound is per list of profiles. For the integer lists in the theorem, sum over the finitely many $v\bmod r$.

[Summability for profiles](../../EM/Population/CofactorLists.lean#L141) even allows a different exponent greater than 1 in every block. The application to representations with varying $a$ uses a fixed prime $r$.

## Consequence for a permanent miss under Weak Mullin

Assume the missed primes have finite reciprocal sum and at least one prime is missed. At the least miss $r$ there is **one fixed** $2\le b<r$ for which the preceding [repeat lower bound](repeat_factors_2026-12-21.md) survives removal of every listed representation. For every choice of lists $D_k$ as above the remaining upper harmonic density is at least $1/(r(r-2))$. See [concentration](../../EM/Population/CofactorLists.lean#L257). The successful cutoffs can depend on the lists.

This rules out concentration supported by a small number of recurring residual factors. It leaves two substantial possibilities. The selected multiplicity may be divisible by $r$, in which case $a$ has no inverse for the argument removing the selected prime. Or the larger factors can keep changing. A useful next test would bound the weight of repeats with $q_j^2\mid E_j$, which includes the first possibility and all the perfect powers from the preceding proof. Even that bound would leave the changing larger factors to handle.

## Verification

EM and EMRegistry built successfully. All 14 direct axiom checks passed, together with the library audit of 7,799 declarations and the registry audit of 473 declarations. Only standard axioms were found.
