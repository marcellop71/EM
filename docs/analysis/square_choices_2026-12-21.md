# Changing a square hit while keeping the first digit

21 December 2026 · [Research plan](mullin_research_plan_2026-12-20.md) · [Earlier cofactor bound](cofactor_lists_2026-12-21.md) · [Group argument](../../EM/Population/DistinctProducts.lean) · [Square choices](../../EM/Population/SquareChoices.lean) · [Alternative head](../../EM/Population/AlternativeHead.lean)

**For almost every square hit in reciprocal weight, one can delete a small set of earlier square-hit selections so that the same prime still divides the new candidate, now exactly once.** This statement is unconditional. The original square hits themselves could still carry divergent reciprocal weight.

Write $P_0=2$, $E_i=P_i+1$, $q_i=\operatorname{minFac}(E_i)$ and $P_{i+1}=P_iq_i$. A square hit means $q_i^2\mid E_i$. Throughout, an exceptional family of stages has $\sum_i 1/q_i<\infty$ over that family. The cutoff is by prime size, with no bound on selection time.

## A single small set for every residue

Fix any family $F$ of stages and any prefix ending at $N$. Put $p=q_i$, $k=\lfloor\log_{16} p\rfloor$ and
$$
B_k=160\cdot 2^{20}(k+1)4^k.
$$
Outside an exceptional family, each $i\in F$ admits a set $T\subseteq [N,i)$ of at most $B_k$ earlier stages with the following properties.

* Every $j\in T$ belongs to $F$, with $16^k\le q_j<16^{k+1}$. These choices lie in the same [group of slots](window_escape_2026-12-20.md) as $i$. There are fewer than $8^k(k+1)^2$ intervening choices below $16^{k+1}$, however large the other choices are.
* **Every** unit modulo $p^2$ is the product of $q_j$ over a subset of $T$. A choice may be used at most once. The set $T$ works simultaneously for every unit.
* More generally one can forbid any set of at most $8^k/4$ indices before choosing $T$. Protecting $[0,N)$ uses part of that allowance. The exceptional set can be chosen independently of the forbidden set for $k\ge40$.

See [realize](../../EM/Population/SquareChoices.lean#L261), [thin](../../EM/Population/SquareChoices.lean#L297) and [basis](../../EM/Population/SquareChoices.lean#L312). The constants are chosen for the proof and are large. The cost $B_k$ is $O(\sqrt p\log p)$ and its ratio to $8^k$ tends to zero.

For $U\subseteq[N,i)$ let $R_N(U)=P_N\prod_{j\in U} q_j$. Retain **any** subset of $[N,i)\setminus T$. Its product times $P_N$ is a unit modulo $p^2$ because $p$ has yet to be selected. A subset of $T$ can therefore bring the result to any prescribed unit. In particular we may require
$$
R_N(U)+1\equiv p a\pmod {p^2}
$$
for any $a$. Taking every choice outside $T$ gives [deletion by at most $B_k$ indices](../../EM/Population/SquareChoices.lean#L381). Taking $F$ to be the square hits and $a=1$ gives [resistant_sum](../../EM/Population/SquareChoices.lean#L411). At least one deletion is necessary in this case. A smaller prime may now divide the modified candidate.

## Why ordinary generation can be strengthened

The [earlier window estimate](../../EM/Population/WindowEscape.lean#L229) supplies, for every $0<d<p-1$, more than $8^k$ eligible earlier indices with $q_j^d\ne1\bmod p$. This holds outside an exceptional family for each fixed $F$. It survives exclusion of up to $8^k/2$ indices with more than $8^k/2$ witnesses remaining for every $d$. For $k\ge40$ the initial forbidden set and $B_k$ more choices together fit inside this allowance.

Let $S$ be the remaining indices, $G=(\mathbb Z/p^2\mathbb Z)^\times$ and $C$ the set of residues of products of two distinct choices from $S$. Since $q_j<16p$, such a product is less than $256p^2$. The residue and the quotient by $p^2$ recover the integer. Unique factorization recovers the pair. Thus
$$
\binom{|S|}{2}\le256|C|,\qquad
64^k<4096|C|,\qquad
|G|<t|C|,\quad t=2^{20}4^k.
$$
In particular $|C|>p-1$. If $H$ is a subgroup of $G$ containing all remaining choices, its order $m$ is a multiple of $p-1$. Otherwise $d=m\bmod (p-1)$ contradicts the earlier witnesses after reduction modulo $p$. As $m\mid p(p-1)$ and $m\ge|C|>p-1$, necessarily $H=G$. See [pair_count](../../EM/Population/SquareChoices.lean#L40) and [generates](../../EM/Population/SquareChoices.lean#L78).

## Growing products without repetition

Here is the finite group argument in [DistinctProducts](../../EM/Population/DistinctProducts.lean). It uses the two properties above after every deletion up to the prescribed budget.

For the set $A$ of products of subsets of the choices used so far define
$$
d_A(x)=\#\{a\in A:xa\notin A\}.
$$
This is the gain from making a new choice $x$ available. It is invariant under inversion and subadditive under multiplication. When $2|A|\le |G|$, averaging over $x$ gives some $d_A(x)\ge |A|/2$.

Let $m$ be the largest gain among unused choices. As these generate $G$, the gains along a path from 1 to any element change by at most $m$ per step. If some gain exceeds $5tm$, for each $0\le j<t$ choose a center $g_j$ at the first crossing of $(5j+2)m$. The gain at $g_j$ is at most $(5j+3)m$. A product of two unused choices has gain at most $2m$. Consequently all gains on $g_jC$ lie in
$$
(5jm,\ 5(j+1)m].
$$
The $t$ translates are disjoint, contradicting $|G|<t|C|$. The formal proof counts the translates by induction. Hence $|A|\le10tm$, so within $10t$ new choices the number of products doubles or passes half the group.

Starting with the empty product and using $b=8(k+1)$, we have $|G|<2^b$. Two disjoint sets of at most $10tb$ choices each give product sets larger than half the group. For every $g$ the first product set meets $g$ times the inverse of the second, giving the desired representation. Their union has size at most $20tb=B_k$. This is [cover](../../EM/Population/DistinctProducts.lean#L261).

## A conditional test at a missed prime

Assume Weak Mullin, meaning that the missed primes have finite reciprocal sum. Suppose there is a least permanent miss $r$. Fix a prefix ending at $N$ after the head has stabilized at $r$. Consider a family with $q_i\equiv1\bmod r$, for example the repeats of a fixed dilation $b$.

From the progression estimate under Weak Mullin choose one actual multiplier after $N$ in each nonzero class modulo $r$. These at most $r-1$ representatives form a fixed finite set $A$. Protect the prefix through all of them when choosing $T$ above. The products from $T$ are all 1 modulo $r$.

For each eligible $i$ outside an exceptional family, fix any retention decisions outside $A\cup T$. One representative now adjusts the residue modulo $r$ to any nonzero value. A subset of $T$ adjusts the residue modulo $p^2$ to any unit while preserving the choice modulo $r$. The set $A\cup T$ works for all these requests by [joint](../../EM/Population/AlternativeHead.lean#L63).

Keep everything outside $A\cup T$, ask for $-1\bmod r$ and preserve $P_i\bmod p^2$. This gives a **proper divisor** $R$ of $P_i$ obtained by deleting at most $r-1+B_k$ choices after the prefix, with
$$
 P_N\mid R,\qquad R\equiv P_i\pmod{p^2},\qquad \operatorname{minFac}(R+1)=r.
$$
Every prime below $r$ divides the protected $P_N$, so none can outrank $r$. At the actual product the least factor is $p\ne r$. See [change_head](../../EM/Population/AlternativeHead.lean#L107).

[Concentration](../../EM/Population/AlternativeHead.lean#L161) keeps the upper harmonic density lower bound $1/(r(r-2))$ for **one fixed repeat class** after imposing these conclusions and excluding the [listed cofactor representations](cofactor_lists_2026-12-21.md). The class works for every sufficiently late fixed prefix and every admissible sequence of lists. The successful cutoffs can depend on both.

## What this leaves open

The modified product preserves the original selected prime's divisibility through the second digit, yet the least factor changes. Only the last least-factor computation has been checked for the modified product. Deleting a choice from a deterministic greedy sequence need not preserve any subsequent choice. The argument gives no upper bound for the reciprocal sum of all square hits.

The [follow-up proof](retained_hits_2026-12-21.md) bounds how many **retained** steps after a deletion can still satisfy the true greedy rule. At a retained step with original multiplier $q_j$, if $D_j$ is the product deleted before $j$, the original divisibility survives exactly when $D_j\equiv1\bmod q_j$. Minimality then imposes additional tests at the smaller primes. These are simultaneous constraints at the times of the retained choices.

## Verification

EM and EMRegistry built successfully. All 25 direct axiom checks passed, together with the audit of 7,839 library and 473 registry declarations. Only standard axioms were found.
