# Testing a repeat at both selected primes

21 December 2026 · [Research plan](mullin_research_plan_2026-12-20.md) · [Earlier gaps](gap_endpoints_2026-12-21.md) · [MutualWindows.lean](../../EM/Population/MutualWindows.lean)

**Both large children are rare in reciprocal weight. Even an isolated maximum has many earlier and later repeats of its own shape, with simultaneous arithmetic restrictions at the two primes.** The first result concerns maximal gaps. The second uses longer windows that may go beyond those gaps.

Write $P_0=2$, $q_i=\operatorname{minFac}(P_i+1)$ and $P_{i+1}=P_iq_i$. A repeat at $b,r$ means that $bP_i+1$ and $bP_{i+1}+1$ both have least prime factor $r$. In particular $q_i\equiv1\bmod r$. A shape specifies which immediate neighbors exceed $q_i$. In an observation containing both neighbors, the four possibilities correspond to neither child nonempty, only the left, only the right, or both. This is [shape_split](../../EM/Population/MutualWindows.lean#L173).

## The shorter child

Take $16^k\le q_i<16^{k+1}$. Number the choices below $16^{k+1}$ in their actual order. Call these positions slots. Divide the slots into groups of $8^k(k+1)^2$, then subdivide each group into $8^k$ parts of $(k+1)^2$ slots each.

Fix any family of stages. In a given part at most one member of the family in the block has no smaller such member in that part. There are at most $16^{k+1}/(k+1)^2+1$ exceptions in the block, so the sum of their reciprocals converges. The smaller member must be outside every maximal gap that splits at $q_i$. Consequently one child contains fewer than $(k+1)^2$ slots, **simultaneously for all observation intervals containing $i$**. See [isolated](../../EM/Population/MutualWindows.lean#L220) and [wide_summable](../../EM/Population/MutualWindows.lean#L269). A short child can still contain arbitrarily many choices above the cutoff.

## Two tests on a pair

For a fixed prime $r\ge11$ use the projection $\pi_p(x)=x^{(p-1)/r}\bmod p$ for primes $p\equiv1\bmod r$. Every possible permanent miss satisfies $r\ge11$, using the known choices $2,3,5,7$. A pair $p,q$ is linked if both $\pi_p(q)\ne1$ and $\pi_q(p)\ne1$. In particular neither prime is an $r$-th power modulo the other.

The previous [triple product argument](multiplier_powers_2026-12-19.md) worked when most of a common list passed the test at each modulus. We now need a threshold strictly below half, since failure to be linked may arise in either direction.

* Let $B$ contain $N\ge200$ distinct primes below $X$. Suppose at each prime $p\in A$ below $X$, at least $12N/25$ primes in $B$ satisfy $x^{d_p}=1\bmod p$ with $0<10d_p<p-1$. At least one tenth of the unordered triples have product in this kernel.
* For a generator $g_p$, any integer $x$ passes at most one of the eleven tests $(g_p^a x)^{d_p}=1$ for $0\le a\le10$. Choose a translate passing at most one eleventh of the triples. The difference of the original and translated indicators has mean zero on a full period and mean at least $1/110$ on the triples.
* The same second moment now gives $|A|N^3\le48\cdot110^2 X^3$ by [minority](../../EM/Population/MultiplierPowers.lean#L380). The translate can vary with $p$.

Consider $N$ stages from the same size block and slot group with few earlier linked partners, at most $8^k$ each. If $N>1024\cdot8^k$, counting ordered pairs forces at least $N/100$ moduli to pass the $12N/25$ threshold. This contradicts the preceding bound at $X=16^{k+1}$. The identical proof applies to later partners or smaller primes. [Summing over groups](../../EM/Population/WindowEscape.lean#L202) costs a convergent reciprocal sum.

## Actual products and the remaining obstruction

Apply the count within each fixed repeat class and shape. Outside a set of finite reciprocal sum, there are more than $8^k/2$ linked stages **on each side**, each separated from the center by at least $8^k/2$ slots and fewer than $8^k(k+1)^2$. More than $8^k$ smaller linked choices also lie outside the maximal interval splitting at the center. For at least one side all the distant partners are beyond that interval. See [both_sides](../../EM/Population/MutualWindows.lean#L560), [exterior](../../EM/Population/MutualWindows.lean#L357) and [beyond](../../EM/Population/MutualWindows.lean#L519).

For a linked pair $i<j$, let $H=\prod_{i<t<j}q_t$. All three products $H,q_iH,Hq_j$ return to 1 modulo $r$, and
$$
\pi_{q_j}(H)\ne\pi_{q_j}(q_iH),\qquad
\pi_{q_i}(H)\ne\pi_{q_i}(Hq_j).
$$
The same interior $H$ occurs in both comparisons. It could itself be an $r$-th power at both primes. The later cofactor $c_j=(P_j+1)/q_j$ is outside the $r$-th powers modulo $q_i$ because $q_jc_j\equiv1\bmod q_i$.

[Concentration](../../EM/Population/MutualWindows.lean#L571) shows that under Weak Mullin a permanent miss still forces one fixed repeat class with upper harmonic density at least $1/((r-1)(r-2))$ after all these tests. The density combines the four shapes. The proof gives no upper bound for it.

## Verification

EM and EMRegistry built successfully. All 25 direct axiom checks passed, together with the library audit of 7,755 declarations and the registry audit of 473 declarations. Only standard axioms were found.
