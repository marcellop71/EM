# A strategy for Mullin through the primes dividing \(p_i-1\)

20 December 2026 · [Lean proofs](../../EM/Population/PredecessorSieve.lean) · [Auxiliary polynomials](excluded_primes_2026-12-20.md) · [Earlier obstacles](breakthrough_2026-12-20.md) · [Missed transitions](recap_2026-12-19.md)

**Mullin remains open.** I would pursue two estimates on the actual orbit. The first is a lower bound for the reciprocal sum of selected primes passing a finite list of divisibility tests. The second is an upper bound for repeats of the same least factor in two consecutive linear forms. Together these suffice for the full conjecture. The equivalences and thresholds below are proved in `PredecessorSieve`. The two estimates themselves remain open.

## Where the previous work leaves us

Use \(P_0=2\), \(E_i=P_i+1\), \(p_i=\operatorname{minFac}(E_i)\), \(c_i=E_i/p_i\), and \(P_{i+1}=P_i p_i\). Lean calls \(p_i\) `Mullin.seq (i+1)`. Count the seed 2 as selected. Let \(M\) be the set of primes never selected. Weak Mullin (WM) means \(\sum_{r\in M}1/r<\infty\).

| Result in the repository | What still has to happen |
|---|---|
| [HeadDynamics](../../EM/Population/HeadDynamics.lean) proves that a failure of Mullin leaves a fixed least missing prime \(r\) forever. | A single subsequent \(P_i=-1\bmod r\) would capture it. |
| [PeriodicSigns](../../EM/Population/PeriodicSigns.lean) reconstructs any fixed suffix at a sufficiently deep prime endpoint. [IncompatiblePrimes](../../EM/Population/IncompatiblePrimes.lean) constructs infinitely many primes with two-step hits but no branch passing the tests. | The actual product must encounter an obstructed residue. |
| [AuxiliaryOverlap](../../EM/Population/AuxiliaryOverlap.lean) gives a sufficient common-factor condition for infinitely many composite \(E_i\). Its whole-run gcd bound combines with the PF1 abc input to control factors at a composite exit. | Even infinitely many composites is open. An exit theorem assumes that the run ends. |
| [MissedTransitions](../../EM/Population/MissedTransitions.lean) forces persistent branching at a missed prime under WM. [SparseInsertions](../../EM/Population/SparseInsertions.lean) can keep one prime missing despite arbitrarily long genuine greedy blocks and eventual return of skipped factors. | The insertion steps violate the selection rule. A proof needs to use a feature that those steps violate. |

Mullin implies WM, then divergence of the selected reciprocal sum, then infinitely many composites. None of the reverse implications is available. The [PF1 review](breakthrough_2026-12-20.md) also explains the rank and reciprocity arguments. I would keep the tower problem as a separate test of new ideas. The sieve below needs only the local EM library and Mathlib.

## The local test

For a fixed prime \(r\) examine stages where \(p_i=1\bmod r\). At these stages,
\[
c_i\equiv1\pmod r\quad\Longleftrightarrow\quad r\mid P_i,
\]
by \(p_ic_i=P_i+1\) (`test`). Call \(p_i\) a failure at \(r\) if \(p_i\equiv1\) and \(c_i\not\equiv1\bmod r\). Primes selected outside the progression pass this test automatically. A selected \(r\) has at most finitely many failures, all before selection. A permanently missing \(r\) fails at every selected prime in the progression.

For a set \(A\) of primes let
\[
\mu_X(A)=\frac{1}{\log\log X}\sum_{\substack{p\le X\\p\in A}}\frac1p.
\]
We use large \(X\) throughout. Let \(S(X)\) be the mass of all \(p_i\), \(D_r(X)\) the mass of failures at \(r\), and \(H_F(X)\) the mass of selected primes passing every test in a finite prime set \(F\). These are sums by **prime size**. The tests use the cofactor at the actual selection time. No selection is counted twice.

## First estimate, reaching Weak Mullin

The target is
\[
\exists\delta>0\quad\forall F\text{ finite primes},\qquad
H_F(X)\ge\delta\quad\text{for arbitrarily large }X.
\tag{A}
\]
The lower bound must be independent of \(F\). The cutoffs can depend on \(F\). By `weak_iff_samples` it suffices to find **one finite prefix** for each successful cutoff. Its length is free. The empty list already demands a positive upper relative harmonic density, a substantial open problem.

**This is equivalent to WM** (`weak_iff_pass`). In fact under WM, `pass_limit` gives the exact answer
\[
\lim_{X\to\infty}H_F(X)=
\prod_{r\in F\cap M}\left(1-\frac1{r-1}\right).
\]
To see this, require odd primes \(p\) to avoid \(1\bmod r\) for all \(r\in F\cap M\). Inclusion and exclusion on fixed arithmetic progressions gives the product by [IK.Karamata](../../EM/IK/Karamata.lean). Removing the missed primes costs \(o(1)\) after normalization by WM, and the tests at captured primes discard only finitely many terms. The product is at least \(\exp(-3\sum_{r\in M}1/r)>0\). Conversely if WM fails, choose a finite set of missed primes with arbitrarily small product. The primes passing those tests form a subset of the sifted primes, even without WM. This contradicts (A).

**A useful warning.** If the sole miss were \(r\), the worst limiting pass rate would still be \(1-1/(r-1)\). A pass rate very close to one could leave a single large prime missing.

## Second estimate, excluding a single permanent miss

With WM established, `missed_limit` and `zero_of_selected` give
\[
\lim_{X\to\infty}D_r(X)=
\begin{cases}
0 & r\text{ selected},\\
1/(r-1)&r\text{ missed}.
\end{cases}
\]
Thus any strict deficit from the second value along a subsequence suffices at each \(r\) (`mullin_iff_pass`). An upper bound on a finite sample must hold for **every** prefix at the chosen \(X\), by `gap_iff_samples`. A delayed selection can otherwise be hidden beyond the end of the sample.

Here is a proposed way to seek the deficit using the order of the products. For a fixed integer \(b\ge1\) write
\[
L_i(b)=\operatorname{minFac}(bP_i+1),\qquad
R_{b,r}(X)=\mu_X\{p_i:L_i(b)=L_{i+1}(b)=r\}.
\]
Both products come from the original orbit of 2. There is no iteration from a new seed \(2b\). The proposed estimate is
\[
\forall r\ge3\text{ prime},\quad
\max_{2\le b<r} R_{b,r}(X)\le \frac{1}{(r-1)^2}
\quad\text{for arbitrarily large common }X.
\tag{B}
\]

Here is why the constant works.

1. A repeat implies \(bP_i\equiv bP_i p_i\equiv-1\bmod r\), hence \(p_i\equiv1\) and \(r\nmid P_i\). It is a failure at \(r\) (`failure_of_repeat`).
2. At the current least missing prime, a failure determines a unique nonzero \(b\bmod r\) by \(b=-P_i^{-1}\). Every smaller prime already divides both products, so \(r\) really is the least factor in both forms. The value \(b=1\) would force immediate selection of \(r\), contrary to \(p_i\equiv1\bmod r\) (`short_repeat`). Without the least-missing assumption one can force all smaller primes into the multiplier by using \(b=(r-1)!\,k\) with \(1\le k<r\) (`mismatch_iff_repeat`).
3. If Mullin fails, fix the eventual least missing prime \(r\). Under WM the failures have limiting mass \(1/(r-1)\). A finite initial segment has vanishing mass. The remaining failures fit into just \(r-2\) bins. On the cutoffs in (B) their total is at most \((r-2)/(r-1)^2\), leaving a strict gap \(1/(r-1)^2\).

This proves **Mullin if and only if (A) and (B)** (`mullin_iff_repeats`). Necessity follows since after selection no forms \(bP_i+1\) are divisible by \(r\). For example, at a hypothetical least miss \(r=5\), three bins would carry total mass \(1/4\). The proposed cap \(1/16\) per bin leaves capacity \(3/16\). The actual sequence captures 5, so this example only illustrates the inequalities.

## What I would try next

**Start with (B) under WM.** This isolates the single-miss case from the difficulty of getting enough primes at all. The following is a research plan. The estimates it calls for have not been proved.

* **Keep the selection index as data.** For \(p=p_i\) and \(j<i\), write \(W(j,i)=\prod_{t=j}^{i-1}p_t\). The identity
  \[
  E_j W(j,i)\equiv W(j,i)-1\pmod p
  \]
  follows from \(P_i\equiv-1\bmod p\). Since \(p\) is new, \(W(j,i)\) is a unit modulo \(p\). Whenever \(p_j>p\), minimality forces \(W(j,i)\not\equiv1\bmod p\). At the other indices a return to 1 is exactly an earlier hit. The [seed exposure lemma](../../EM/Population/SeedTypes.lean) and [second-chance analysis](../../EM/Population/SecondChance.lean) give the underlying constraints. Work with the indices at which a prime in \(1\bmod r\) can be selected subject to these restrictions. Keep \(bP_i=-1\bmod r\) in the same count.
* **Separate early selections from delayed ones.** The range \(p_i>i^2\) for \(i\ge1\) contributes at most \(\sum i^{-2}\) before normalization. The previous [square and cubic estimates](multiplier_powers_2026-12-19.md) also remove finite reciprocal mass. The real problem is the remaining selections, including those with \(i\gg p_i\). For \(Y<p_i\le2Y\) there are at most \(\pi(2Y)\) earlier stages with \(p_j\le p_i\). All the other earlier stages impose the exclusion above. A first target is a saving for the delayed range \(i\ge 4Y\) in one fixed bin. The complementary range would still need control. The threshold in (B) concerns the combined logarithmic sum across sizes.
* **Measure the saving against the right baseline.** Under WM the entire progression has mass \(1/(r-1)\). A bin bound must beat the fraction \(1/(r-2)\) of that progression. The gap between \(1/(r-1)\) and \(1/(r-2)\) is small. A bound with an unspecified multiplicative constant, or an average over the different seeds \(2b\), will not suffice. The restrictions on \(W(j,i)\) depend on the unknown selection time. Treating them as independent congruences would beg the question.
* **Attack (A) with a lower bound.** Let \(D_F=\prod_{r\in F}r\). A passing step is characterized by \(\gcd(D_F,p_i-1)\mid c_i-1\). Look for actual finite prefixes contributing \(\delta\log\log X\) from such steps. Begin with \(F=\varnothing\) to expose the size hurdle. Then try to control the mass lost as primes are inserted into the list. Losing a factor \(1-1/(r-1)\) at every new odd prime is too expensive. The product tends to zero. A proof has to use that after an actual selection that test never costs another step.

There is also a different split in `mullin_iff`. Positive upper harmonic density of the selected primes plus \(D_r(X)\to0\) for each fixed prime \(r\) is equivalent to Mullin. The weaker simultaneous formulation `mullin_iff_joint` requires the positive bound and arbitrarily small total failures for each fixed finite list on common subsequences. In the case of divergent missed reciprocal sum, `obstruction` gives a finite list whose failures account for all but an arbitrarily small absolute amount of the normalized selected mass.

**What would count as progress.** The analytic sieve above uses the identity \(p_ic_i=P_i+1\) and distinctness. Much of it survives arbitrary reorderings of selected primes once one fixes which primes are missing. It supplies no estimate of the actual order. The new ingredient to seek is an upper bound that uses *which earlier stages were legally available* to \(p_i\) and that saves mass in one fixed repeated-factor bin. How to turn the exclusions into that bound remains unclear. The PF1 results on prime sets are plausible tools after isolating a family with fixed congruence data. They cannot directly be applied to a different unknown history for every prime.

## Checks

The local Lean 4.35.0 build of `EM` and `EMRegistry` passed. The axiom gate checked 7,583 library declarations and 473 registry declarations with no nonstandard dependencies. Direct `#print axioms` checks included `sift_limit`, `pass_limit`, `weak_iff_samples`, `gap_iff_samples`, `short_repeat`, `mismatch_iff_repeat` and `mullin_iff_repeats`. The new module uses the repository's proved prime progression estimate and requires no additional PF1 input.
