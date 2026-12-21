# Final products of maximal gaps on the orbit of 2

21 December 2026 · [Research plan](mullin_research_plan_2026-12-20.md) · [Earlier estimates](gap_dispersion_2026-12-21.md) · [GapEndpoints.lean](../../EM/Population/GapEndpoints.lean) · [GapRepeats.lean](../../EM/Population/GapRepeats.lean)

**Changing the cutoff lets us count final products even when the primes inside a gap are enormous.** Outside a set of selected primes with convergent reciprocal sum, the recent history before selecting $p$ contains at least a constant times $p^{1/4}$ distinct final residues modulo $p$, counting 1 for the empty product. At a fixed hypothetical missed prime $r$, Weak Mullin forces either a large total weight of gaps whose endpoints differ or frequent repeats with four equal states. We do not know how to exclude both possibilities.

## Which gaps are counted?

Write $P_0=2$, $q_j=\operatorname{minFac}(P_j+1)$ and $P_{j+1}=P_j q_j$. Fix a finite observation interval $[u,v)$. At cutoff $y$ retain the maximal nonempty intervals $g=[a,b)$ of choices strictly above $y$. The ends can be clipped at $u$ or $v$. Count each interval just once as $y$ varies. Set
$$
m(g)=\min_{a\le j<b}q_j,\qquad
h(g)=\max\big(\{0\}\cup\{q_{a-1}:u<a\}\cup\{q_b:b<v\}\big).
$$
A gap occurs precisely for $h(g)\le y<m(g)$. Its product $G(g)=\prod_{a\le j<b}q_j$ includes every choice, of any size. The state at the end is $P_b=P_aG(g)$.

The greedy rule gives two simultaneous restrictions.

* For **every** prime $s<m(g)$ and every proper prefix product $G'$ of the gap, $P_aG'\not\equiv-1\pmod s$. Otherwise the selected factor at that position would be at most $s$.
* If $b<v$, **every** nonempty suffix of the gap has product different from 1 modulo $q_b$. A return would give an earlier hit of $q_b$ at a choice larger than $q_b$.

See [prefixes and no_suffix](../../EM/Population/GapEndpoints.lean#L62). The second assertion uses the actual prime selected at the right edge.

## Recovering a multiplier from three final products

Raise $y$ past $q_j$. Immediately before removal, the gap containing $j$ extends from $a$ to $b$, bounded on each available side by a smaller choice. Removing $q_j$ leaves $[a,j)$ and $[j+1,b)$. Denote their products by $L,R$, with empty product 1, and the original product by $G$. Then
$$
G=Lq_jR.
$$

Fix a modulus $p$ and exponent $d$. Count a gap when $P_a^d\ne P_b^d\bmod p$. If $P_j^d\ne P_{j+1}^d$, at least one of the three gaps must count. Otherwise the three equalities link $P_j^d$ to $P_{j+1}^d$. For a given counted gap the responsible prime can only be $m(g)$ if the gap is the parent or $h(g)$ if it is a child. Distinctness of the choices gives **at most two charges per gap**. Thus $N$ changes force at least $N/2$ distinct gaps with $G^d\ne1\bmod p$.

This part is an argument about any list of distinct primes with multiplicative updates. The prefix and suffix restrictions are where greedy minimality enters. The [weighted version](../../EM/Population/GapEndpoints.lean#L373) allows any nonnegative weight on the two labels. It converts the earlier estimate on short intervals of larger choices into an estimate on final products of maximal gaps within those intervals.

## How many different residues?

Suppose $p$ is prime and $p\nmid P_v$. Let $D$ be the number of distinct residues of all gap products modulo $p$, including 1. Every $q_j$ is a ratio $G/(LR)$ of these residues. For $q_j<Bp$ the residue and the integer quotient $\lfloor q_j/p\rfloor$ determine $q_j$. Consequently
$$
\#\{j\in[u,v):q_j<Bp\}\le B D^3.
$$
This is [diversity](../../EM/Population/GapEndpoints.lean#L266). The integer quotient is essential for choices larger than the modulus.

Take $p=q_i$, $k=\lfloor\log_{16}p\rfloor$. Use the longest history ending just before $i$ with fewer than $8^k(k+1)^2$ choices below $16^{k+1}$. In any fixed family of stages, apart from a set with convergent sum of $1/p$, the [local multiplier estimate](window_escape_2026-12-20.md) supplies more than $8^k$ earlier choices in the same block escaping each exponent $0<d<p-1$. They are below $16p$. In this one history,
$$
16 D^3 > 8^k > p^{3/4}/8,\qquad
2\,\#\{g:P_a^d\ne P_b^d\bmod p\}>8^k.
$$
The first inequality counts **residues**. The second counts **intervals**, which can give equal residues. These are separate conclusions. At a repeat with least factor $r$ one can take $d=(p-1)/r$. Every gap counted for that exponent has product outside the $r$-th powers modulo $p$.

[GapEndpoints.concentration](../../EM/Population/GapEndpoints.lean#L557) retains the previous lower bound $1/((r-1)(r-2))$ for the upper harmonic density of one fixed repeat class at a least permanent miss under Weak Mullin. The bound survives imposing all these restrictions and both earlier tests together.

## A fixed missed prime

For $X$ large set $w_X(t)=1/t$ for $0<t\le X$ and zero otherwise. Divide each sum below by $\log\log X$. Let $S$ measure the choices $q_j$ in $[u,v)$ by $w_X(q_j)$. Use the endpoint weight
$$
C=\frac{1}{\log\log X}
\sum_{\substack{g=[a,b)\\ P_a\not\equiv P_b\pmod r}}
  \big(w_X(m(g))+w_X(h(g))\big).
$$

While $r$ is absent through $v$, every choice outside $1\bmod r$ changes the state. Thus $S-C$ is at most the normalized weight of *all* primes $1\bmod r$, which tends to $1/(r-1)$ for fixed prime $r$. Under Weak Mullin, for a permanent miss this gives $C>c$ for every $c<1-1/(r-1)$ at all sufficiently large $X$ and then all sufficiently large $v$, for any fixed start $u$. The end can depend on $X$. Weak Mullin means that the reciprocals of the primes never selected have finite sum.

One consequence is a [finite observation criterion](../../EM/Population/GapEndpoints.lean#L524). Mullin is equivalent to finding, for each odd prime $r$, a constant $c>1/(r-1)$ and arbitrarily large $X$ with **one** interval satisfying $S-C>c$. Sufficiency needs no Weak Mullin assumption. Conversely, after capture $C=0$, and Mullin gives enough selected primes. The required lower bound is open.

## A repeat can cost twice

Suppose $r$ is permanently missed. For an observed $q_j\equiv1\bmod r$ the two middle states in the split coincide. Write $F$ for the normalized weight of such choices with
$$
P_a=P_j=P_{j+1}=P_b\pmod r.
$$

If these four states do not all agree, at least two of the three gaps have different endpoints. When $P_a=P_b$ both children change. When $P_a\ne P_b$ the parent and at least one child change. Empty children never change.

Let $S_\infty$ measure the primes ever selected after the seed and $D_r$ the failures of the [cofactor test](mullin_strategy_2026-12-20.md). At a permanent miss the latter are exactly the selected primes $1\bmod r$. Counting by the prime at the split gives
$$
2S+D_r \le C+S_\infty+2F.
$$
Under Weak Mullin $S_\infty\to1$, $D_r\to1/(r-1)$ and $S$ can be made arbitrarily close to 1 by the same ordered choice of cutoffs and observation ends as above. Hence for every $c<1/(2(r-1))$ we eventually have
$$
\boxed{C>1 \quad\text{or}\quad F>c.}
$$
This is [GapRepeats.alternative](../../EM/Population/GapRepeats.lean#L156). The alternative can vary with the observation. The weight $C$ can exceed 1 because both thresholds of a gap contribute.

Once $r$ is the stalled least miss, [GapRepeats.four](../../EM/Population/GapRepeats.lean#L204) gives a common $2\le k<r$ for each such split. All four integers $kP_s+1$ at $s=a,j,j+1,b$ have least factor $r$. Both children return to 1 modulo $r$, yet every nonempty child ending at a smaller selection inside the observation fails to return modulo that selection.

## Where the argument stops

The count uses several cutoffs. It gives no distribution law for the final product at one specified cutoff. In the equal-state case a child can be empty, and even both children can be empty at a local maximum. In the high-weight case many contributions can come from short gaps. Neither alternative alone contradicts greediness.

The next useful separation is by the number of nonempty children. The case with two nonempty children gives two genuine returns at the missed prime and simultaneous exclusions at the smaller primes on their right. A bound on that case would need a separate estimate for isolated maxima and one-sided splits. Any argument using only the factorization $G=Lq_jR$ would also apply to arbitrary orders of distinct primes.

## Verification

EM and EMRegistry built successfully. Direct axiom checks covered all 33 public theorems of the two modules and two supporting lemmas. The full audit found no nonstandard axioms in 7,715 EM declarations and all 473 registry declarations. The proofs use the local library and Mathlib. No additional PF1 hypothesis was needed.
