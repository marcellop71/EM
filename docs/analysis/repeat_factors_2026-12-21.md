# Larger prime factors and returns modulo a prime square

21 December 2026 · [Research plan](mullin_research_plan_2026-12-20.md) · [Two-way tests](mutual_windows_2026-12-21.md) · [RepeatFactors.lean](../../EM/Population/RepeatFactors.lean)

Write $P_0=2$, $E_i=P_i+1$, $q_i=\operatorname{minFac}(E_i)$ and $P_{i+1}=P_iq_i$. Fix a prime $r\ge11$. All statements before the last section are unconditional.

## A factor with multiplicity nonzero modulo $r$

Among stages with $q_j\equiv1\bmod r$, apart from a family with $\sum_j1/q_j<\infty$, at least one of the following holds.

* Some prime $s>q_j$ divides $E_j$ with $r\nmid v_s(E_j)$.
* The whole integer $E_j$ is an $r$-th power.

These alternatives exclude each other by unique factorization. If $r$ is ever selected, the first holds outside a family of finite reciprocal sum. See [exceptional](../../EM/Population/RepeatFactors.lean#L100) and [captured](../../EM/Population/RepeatFactors.lean#L121).

For the proof take an earlier selected prime $q_i\equiv1\bmod r$ with $\pi_i(q_j)\ne1$, where $\pi_i(x)=x^{(q_i-1)/r}\bmod q_i$. The two-way tests supply such an $i$ outside the stated exception. We have
$$
1=\pi_i(E_j)=\pi_i(q_j)^{v_{q_j}(E_j)}
  \prod_{s>q_j,\ s\mid E_j}\pi_i(s)^{v_s(E_j)}
$$
with the product over primes. Every nonidentity value has order $r$. If $r\nmid v_{q_j}(E_j)$, some larger prime with multiplicity nonzero modulo $r$ must also have $\pi_i(s)\ne1$. [Witness](../../EM/Population/RepeatFactors.lean#L50) applies separately at each earlier linked prime. The witness may vary with that prime. If no larger factor has the requisite multiplicity, all exponents in the factorization are multiples of $r$. An $r$-th power is impossible once $r\mid P_j$ by [squarefreeness](../../EM/Population/PowerPredecessor.lean#L20).

## What a power costs

If $E_i=x^r$ and $E_j=y^r$ with $P_i\equiv P_j\bmod r$, then Fermat gives $x\equiv y\bmod r$. Factoring $x^r-y^r$ gives $P_i\equiv P_j\bmod r^2$. The geometric sum has $r$ equal terms modulo $r$, hence is divisible by $r$. See [same_lift](../../EM/Population/RepeatFactors.lean#L149).

For $i<j$ put $H=\prod_{i<t<j}q_t$. Cancellation of $P_i$ gives $q_iH\equiv1\bmod r^2$. In particular if $q_i\equiv1\bmod r$ and $q_i\not\equiv1\bmod r^2$, the next candidate $E_{i+1}$ cannot be an $r$-th power.

A repeat at $b,r$ means that $bP_i+1$ and $bP_{i+1}+1$ both have least prime factor $r$. Two repeats at fixed $b,r$ agree in their initial product modulo $r$. Group them by $q_i\bmod r^2$, whether $E_i$ is an $r$-th power, and the two comparisons of $q_i$ with its neighbors. This is a finite partition for fixed $r$.

For $16^k\le q_i<16^{k+1}$, outside a family of finite reciprocal sum, there are more than $8^k/2$ linked partners on **each** side in the same part and block. The separation is measured in [slots](mutual_windows_2026-12-21.md). For a pair of power candidates in this group with $q_i\not\equiv1\bmod r^2$, writing the earlier index first, we get
$$
H\equiv1\bmod r,\qquad H\not\equiv1\bmod r^2,\qquad
q_iH\equiv Hq_j\equiv1\bmod r^2.
$$
Thus the interior must cancel exactly the nontrivial residue of the endpoint. The two projection inequalities at $q_i$ and $q_j$ continue to hold for this same interior. See [corrected_pair](../../EM/Population/RepeatFactors.lean#L186), [thin](../../EM/Population/RepeatFactors.lean#L211) and [both_sides](../../EM/Population/RepeatFactors.lean#L240).

## How much weight remains under Weak Mullin

Assume the missed primes have finite reciprocal sum and at least one prime is missed. Let $r$ be the least permanent miss. Every sufficiently late choice $q_i\equiv1\bmod r$ belongs to a repeat class $2\le b<r$. Normalize reciprocal weight up to prime size $X$ by $\log\log X$. Before choosing $b$, subtract the entire progression $1\bmod r^2$. The remaining lower bound across all $b$ is
$$
\frac1{r-1}-\frac1{r(r-1)}=\frac1r.
$$
[First_layer](../../EM/Population/RepeatFactors.lean#L266) proves this bound up to any positive error for all sufficiently large $X$. Taking a maximizing class on a cofinal set of cutoffs and then removing its summable exceptions gives **one fixed $b$ with upper harmonic density at least $1/(r(r-2))$** by [concentration](../../EM/Population/RepeatFactors.lean#L294).

The bound counts both alternatives together. Two separate issues remain. Many stages could have larger factors that meet the projection tests. Also a product over a long interval can cancel its endpoint modulo $r^2$. The lift alone gives no upper bound for either contribution.

## Verification

EM and EMRegistry built successfully. All 17 direct axiom checks passed, as did the audit of 7,780 library declarations and 473 registry declarations. Only standard axioms were found.
