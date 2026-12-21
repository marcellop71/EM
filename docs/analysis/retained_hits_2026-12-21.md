# Which choices survive deletion?

21 December 2026 · [Research plan](mullin_research_plan_2026-12-20.md) · [Earlier square result](square_choices_2026-12-21.md) · [Lean proofs](../../EM/Population/RetainedHits.lean)

**Prescribing the final residue modulo a prime square can destroy nearly all the intervening divisibilities on a large set of tests.** This limits the use of subset products to study the greedy order. The first two results below are unconditional.

Write $P_0=2$, $q_j=\operatorname{minFac}(P_j+1)$ and $P_{j+1}=P_jq_j$. Protect the prefix through $P_N$. Given a finite set $D$ of deleted indices at least $N$, put
$$
 d=\prod_{\ell\in D}q_\ell,\qquad
 R_j=P_N\prod_{\substack{N\le \ell<j\\ \ell\notin D}}q_\ell \quad(j\ge N).
$$
All tests use the original multipliers in the original order, with the specified omissions. We never iterate a new greedy sequence from an altered state.

## A bound on all surviving divisibilities

For $D\subseteq [N,j)$, $R_jd=P_j$. Since $q_j\mid P_j+1$, multiplication by $d$ gives
$$
 q_j\mid R_j+1\quad\Longleftrightarrow\quad q_j\mid d-1.
$$
This works even after an earlier test failed. The primes are distinct. Their product over any set $S$ of surviving tests after the last deletion divides $d-1$. For fixed nonempty $D$, only finitely many survive anywhere in the remaining sequence. See [survives_iff](../../EM/Population/RetainedHits.lean#L39), [product_dvd](../../EM/Population/RetainedHits.lean#L54) and [eventually_fails](../../EM/Population/RetainedHits.lean#L227).

Suppose all deleted choices are below $16^{k+1}$ and $16^k\le q_j<16^{k+1}$ for $j\in S$. Then
$$
 16^{k|S|}\le \prod_{j\in S} q_j\le d-1<16^{(k+1)|D|}.
$$
Thus [the bound](../../EM/Population/RetainedHits.lean#L76) is $k|S|<(k+1)|D|$. There is no restriction on the time between tests.

## A common set of later tests for every change

Fix a family $F$ of stages and $N$. An exceptional set means one with finite sum of $1/q_i$. For every $i\in F$ outside an exceptional set, put $p=q_i$ and $k=\lfloor\log_{16}p\rfloor$. We may take $k\ge40$. There are two sets $B,T$ in $F\cap[N,i)$, all in the same prime size block and slot group as $i$. Every member of $B$ precedes every member of $T$, and
$$
 |B|\le B_k=160\cdot 2^{20}(k+1)4^k,\qquad |T|=8^k/8.
$$

* For every $a$, some $D\subseteq B$ gives $R_i+1\equiv pa\bmod p^2$.
* For **every** nonempty $D\subseteq B$, the number of $j\in T$ with $q_j\mid R_j+1$ is strictly less than $|T|/8$. The fraction is actually $O((k+1)2^{-k})$ by the bound above. This concerns the chosen tests, which need not be consecutive.

Reserve the last $8^k/8$ eligible earlier stages for $T$. The prefix and these tests together fit in the forbidden set of the [subset product theorem](../../EM/Population/SquareChoices.lean#L261). Choose $B$ from the remainder. The explicit estimate $128B_k\le 8^k$ leaves room for one more deletion below $16^{k+1}$ in the application below. See [arrange](../../EM/Population/RetainedHits.lean#L125), [edit](../../EM/Population/RetainedHits.lean#L151), [scarce](../../EM/Population/RetainedHits.lean#L186) and [thin](../../EM/Population/RetainedHits.lean#L197).

For the family of square hits $q_i^2\mid P_i+1$, take $a=1$. The deletion is necessarily nonempty. The final hit becomes simple, while over seven eighths of the retained square-hit tests in $T$ lose even divisibility by their original prime. See [simplify](../../EM/Population/RetainedHits.lean#L209). This gives no upper bound for the sum over all square hits.

## A fixed earlier prime at a permanent miss

Suppose $r$ is the least permanent miss and $N$ is late enough that every smaller prime divides $P_N$. A repeat of class $b$ means both $bP_j+1$ and $bP_{j+1}+1$ have least factor $r$. Then $q_j\equiv1\bmod r$.

Fix a single choice $t\ge N$ with $bq_t\equiv1\bmod r$. Assume for now that it exists. For all repeats $i$ of class $b$ outside an exceptional set, use the construction above for that class, starting sufficiently far past $t$ that $q_t\le 16^k$ at the eligible endpoints. Choose $V\subseteq B$ whose product is $q_t^{-1}\bmod p^2$. Deleting $D=\{t\}\cup V$ gives
$$
 d\equiv1\bmod p^2,\qquad bd\equiv1\bmod r.
$$

* At $i$ the altered product is congruent to $P_i$ modulo $p^2$, yet its next least factor is $r$.
* For every $j$ after the deletions, $R_j\equiv bP_j\bmod r$. Every smaller prime divides both products. Consequently the least factor of $R_j+1$ is $r$ exactly when the least factor of $bP_j+1$ is $r$. The equivalence applies to the two consecutive tests at any later repeat, including every member of $T$.
* Fewer than one eighth of the original divisibilities in $T$ survive. Eventually none survive, even outside the repeat class, for this fixed $D$.

See [switch_iff](../../EM/Population/RetainedHits.lean#L255), [switch](../../EM/Population/RetainedHits.lean#L330) and [switch_sum](../../EM/Population/RetainedHits.lean#L361). Moreover, one cannot restore the original least factors at these repeats by deleting further choices congruent to $1\bmod r$. Even if such deletions are interspersed with the tests, their product up to each test is still $1\bmod r$. Demanding the original least factor just at retained repeats after $t$ forces omission of every tested repeat. This is [forced_deletions](../../EM/Population/RetainedHits.lean#L450).

Under Weak Mullin, the missing primes have finite reciprocal sum. If there is a permanent miss, [concentration](../../EM/Population/RetainedHits.lean#L398) supplies one $b$ and for each sufficiently late $N$ a fixed $t$ as above. The upper harmonic density of endpoints with the stated properties is at least $1/(r(r-2))$ even after the [cofactor list exclusions](cofactor_lists_2026-12-21.md). The choice $t$ precedes the lists and the endpoint. The additional set $V$ can depend on the endpoint.

## What to count on the actual orbit

These tests preclude inferring a greedy path from an altered endpoint. The same divisibility by a product minus one has a direct use without altering the orbit. If a prime $p$ divides both $P_u+1$ and $P_v+1$ with $u<v$, it divides $\prod_{u\le j<v}q_j-1$. A small intervening product limits how many primes can share that pair. Greediness also bounds the number of possible starts $u$ for primes below a given cutoff. This suggests counting pairs with bounded product over the entire orbit.

## Verification

EM and EMRegistry built successfully. All 24 direct axiom checks passed, together with the audit of 7,882 library and 473 registry declarations. Only standard axioms were found.
