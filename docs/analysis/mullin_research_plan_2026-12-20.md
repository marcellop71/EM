# Mullin from the seed 2 — status and research plan

20 December 2026 · Baseline at commit `a5a28dd` · [Technical derivations of the two targets](mullin_strategy_2026-12-20.md) · [Lean](../../EM/Population/PredecessorSieve.lean)

**The unsolved step is to control the order in which the greedy rule selects primes.** We can now say exactly how much concentration a single missed prime would force if the missed primes had finite reciprocal sum. I would try to rule out that concentration first. A separate lower bound on the number of small primes ever chosen would still be needed.

## Where we are

Write \(P_0=2\), \(E_i=P_i+1=p_i c_i\), \(p_i\) the least prime factor of \(E_i\), and \(P_{i+1}=P_i p_i\). In Lean, \(p_i\) is `Mullin.seq (i+1)`. The seed counts as selected. Let \(M\) be the primes never selected. Each implication in the following chain is proved in the repository. The four assertions themselves remain open here.

\[
 M=\varnothing
 \ \Longrightarrow\ \sum_{r\in M}1/r<\infty\quad(\mathrm{WM})
 \ \Longrightarrow\ \sum_i1/p_i=\infty
 \ \Longrightarrow\ E_i\text{ is composite infinitely often}.
\]

The [head theorem](../../EM/Population/HeadDynamics.lean) gives a precise contradiction to aim for. If \(M\ne\varnothing\), eventually the smallest prime absent from the product is the same \(r=\min M\). Then \(P_i\) is never \(0\) or \(-1\) modulo \(r\). At \(-1\) all smaller primes would already divide the product, so the next choice would be \(r\).

| Evidence | What it leaves open |
|---|---|
| [Tower obstructions and auxiliary factors](excluded_primes_2026-12-20.md) exclude infinitely many potential prime endpoints. The PF1 inputs also constrain the discarded factors when a run ends. | An actual prime run could avoid every excluded endpoint. Its termination needs a separate proof. |
| [Generation and cofactor estimates](multiplier_powers_2026-12-19.md) discard exceptional stages of finite reciprocal sum even inside a chosen family. | Generators allow arbitrary products. The chronological product is prescribed. |
| [Transitions under WM](recap_2026-12-19.md) give all reduced multiplier classes and force two recurrent departures from one state at a missed prime. | The departures can both stay in the allowed states. |
| [Sparse changes of the rule](../../EM/Population/SparseInsertions.lean) allow a permanent miss with arbitrarily long genuine greedy blocks. | A proof that ignores rare steps risks applying to this altered orbit. |
| [PF1 review](breakthrough_2026-12-20.md) traces the rank, reciprocity and prime-set inputs available there. | No transfer from these inputs to a bound on the actual order has been established. |

## Two quantitative targets

Measure any family of stages \(T\) by
\[
 \mu_X(T)=\frac{1}{\log\log X}\sum_{i\in T,\ p_i\le X}\frac1{p_i}.
\]
Order matters in defining \(T\). The cutoff is by prime size, with **no deadline** on the selection time. Distinctness makes this a finite sum.

**A. Get to WM.** A test at \(r\) fails when \(p_i\equiv1\pmod r\) but \(c_i\not\equiv1\pmod r\). Seek one \(\delta>0\) such that for every finite list of prime tests, the steps passing them all have mass at least \(\delta\) for arbitrarily large \(X\). This is equivalent to WM. Already the empty list requires positive upper harmonic density. Under WM the limiting mass equals the product of \(1-1/(r-1)\) over the missed primes in the list. A single large miss would cost very little.

**B. Exclude one miss under WM.** For a prime \(r\ge3\) and \(2\le b<r\) count stages at which the two integers
\[
 bP_i+1,\qquad bP_{i+1}+1
\]
both have least prime factor \(r\). Call their mass \(R_{b,r}(X)\). Seek arbitrarily large common \(X\) for each \(r\) at which every such mass is at most \(1/(r-1)^2\).

At the least permanent miss, every late selection in \(1\bmod r\) has exactly one such \(b\), namely \(-P_i^{-1}\bmod r\). The missing value \(b=1\) would force capture. Under WM the progression has mass tending to \(1/(r-1)\). Hence the \(r-2\) permitted values would have to carry more than their combined allowance by \(1/(r-1)^2\) in the limit. The [Lean equivalence](../../EM/Population/PredecessorSieve.lean) is `mullin_iff_repeats`. Neither estimate has been proved.

## First experiment on paper

Fix \(r,b\) and keep both the selection time \(i\) and the prime \(p=p_i\). For \(j<i\), write \(W(j,i)=\prod_{j\le t<i}p_t\). Then
\[
 E_j W(j,i)\equiv W(j,i)-1\pmod p.
\]
Thus \(W(j,i)=1\bmod p\) exactly at earlier hits of \(p\). Greediness excludes every such return with \(p_j>p\). For \(Y<p\le2Y\), at most \(\pi(2Y)\) earlier stages escape that exclusion, even if \(i\) is enormous. At earlier stages in the same \(b\) class we simultaneously know \(W(j,i)=1\bmod r\).

1. Remove stages with \(p_i>i^2\) at finite reciprocal cost. Separate \(i\ge4Y\) from the complementary range. A bound for either range alone must be combined with a bound for the other.
2. Seek a restriction on many actual windows at once. The endpoint \(i\) is special because \(P_i=-1\bmod p\). Two earlier exposed stages can share a residue. The bound on distinct residues in [SeedTypes](../../EM/Population/SeedTypes.lean) gives no upper bound on the number of visits.
3. Test any proposed saving against the required fraction. The mean share of the progression at a hypothetical least miss is \(1/(r-2)\). The target share is \(1/(r-1)\). A saving in one class is useful only with control of the others. Averaging over seeds, assuming independent returns or checking only a fixed prefix cannot supply that control.
4. For A, try to produce a finite prefix with the lower bound for each successful \(X\). For B, an upper bound from prefixes has to work for **all** prefix lengths at that \(X\). This asymmetry makes delayed selections the first place to look for an obstruction.

A useful intermediate result would bound a specified part of the reciprocal sum by exploiting a restriction on earlier legal selections. A new reformulation of the two open estimates alone would leave the central difficulty in place.

## First result from this plan

The [localized window proof](window_escape_2026-12-20.md) now gives a quantitative restriction on earlier choices. For fixed \(b,r\), outside a set of repeats with finite reciprocal sum, a selected prime \(p\) has more than \(p^{3/4}/16\) distinct earlier starts with \(W=1\bmod r\) and \(W\) outside the \(r\)-th powers modulo \(p\). Between any such start and the selection there are fewer than \(8^k(k+1)^2\) choices smaller than \(p\), where \(k=\lfloor\log_{16} p\rfloor\). Larger choices can be arbitrarily numerous. The argument removes one class of exceptional histories while leaving the total possible mass of repeats open.

## Update on 21 December

The [gap estimate](gap_dispersion_2026-12-21.md) applies to every interval in which all choices exceed a test prime \(p\), outside a set of test primes with convergent reciprocal sum. It also covers primes never selected. If \(p\) is still absent at the end of the interval, the estimate bounds how much reciprocal weight can accumulate without changing a given power of the running product modulo \(p\). The residue of the final product of a gap remains uncontrolled, especially when a few very large choices carry very little reciprocal weight.

## Final products across cutoffs

The [endpoint proof and repeat alternative](gap_endpoints_2026-12-21.md) now count complete maximal gaps over all cutoffs. Splitting at one choice gives a bound on distinct final residues at a typical future selected prime. At a fixed permanent miss under Weak Mullin, either the normalized endpoint weight exceeds 1 or at least half the progression mass up to arbitrary error lies on splits with four equal states. The unresolved cases include short gaps and empty children. We still have no upper bound that rules out a permanent miss.

## Individual gap shapes

The [two-way tests](mutual_windows_2026-12-21.md) give a convergent reciprocal sum for splits whose two children each have at least $(k+1)^2$ slots. Even a repeat at a local maximum must typically have many earlier and later repeats of the same shape that are non-powers at one another. In particular its cofactor is a non-power at many earlier repeat primes. The next question is which larger prime factors can account for those failures.

## Discarded factors and prime squares

The [factor and lift proof](repeat_factors_2026-12-21.md) shows that a typical repeat has a larger prime factor of multiplicity nonzero modulo $r$, or its entire candidate is an $r$-th power. In the power case two extended products must return modulo $r^2$ even when the shared interior does not. Under WM a permanent miss forces upper harmonic density at least $1/(r(r-2))$ at one fixed $b$ after restricting to $q_i\equiv1\bmod r$ with $q_i\not\equiv1\bmod r^2$ and retaining these tests.

## Reusing larger factors

The [cofactor list bound](cofactor_lists_2026-12-21.md) excludes any $2^k$ choices of $d$ per block in $P_i+1=q_i^a d x^r$ with $r\nmid a$, up to a convergent reciprocal sum for $q_i\equiv1\bmod r$. The same fixed $b$ works for every such sequence of lists in the conditional lower bound. If $r$ does not divide the selected multiplicity, at least one larger factor of multiplicity nonzero modulo $r$ must typically escape any prescribed $T_k$ with $r^{|T_k|}\le2^k$. The unresolved cases are high selected multiplicity and larger factors that keep changing.

## Square hits and the effect of deleting earlier choices

The [distinct-product proof](square_choices_2026-12-21.md) gives a single set of $O(\sqrt p\log p)$ earlier choices whose subsets realize every unit modulo $p^2$, even inside a fixed family, up to finite reciprocal loss. Almost every square hit can be made simple by deleting earlier square-hit selections. Under WM, a permanent miss forces many stages at which deleting few factors after an arbitrarily long fixed prefix would make the least missed prime the next choice while preserving the original residue modulo $p^2$. The greedy validity of the intervening steps is the missing condition.

## The cost of preserving the endpoint

The [retained-step proof](retained_hits_2026-12-21.md) shows that the square simplification can preserve the last hit while destroying over seven eighths of the divisibilities on a common set of intervening tests. At a permanent miss under WM one fixed earlier choice and a few earlier repeats suffice to preserve the endpoint modulo $p^2$ and force the missed prime to be least at every test in this set. Further deletions of choices congruent to one cannot restore the original least factors there. A promising use of the product bound on the actual sequence is to count pairs of hits of one prime with a small intervening product.

## Pairs on the actual orbit

The [short-return estimate](short_returns_2026-12-21.md) bounds all pairs of hits of $p$ with intervening product at most $2^a$ by $4(k+1)^2a^2$, where $k=\lfloor\log_{16}p\rfloor$. One set of primes of finite reciprocal sum suffices for all $a$. For $k\ge64$, fewer than $8^k$ starting hits can return with product of choices above $p$ at most $p^{32\cdot2^k}$. This includes hits at primes never selected. The estimate does not control first hits or the distribution at a fixed missed modulus.

## First appearances

The [first-appearance criterion](first_sight_2026-12-21.md) admits every prime divisor of an actual candidate, counted once. For each sufficiently heavy finite prime list of reciprocal weight \(W\), it suffices to find upper harmonic mass at least \(e^{-W/8}\) at primes with at most \(W/4\) failures at their first appearance. This is equivalent to WM. The uniform upper bound for a list of misses uses only fixed progressions. A lower bound for the actual candidate divisors is open.

## Shifted primes and a bounded number of missing factors

The [subset product and factor count results](shifted_primes_2026-12-22.md) allow \(p\) to be any prime. Positive upper harmonic density for \(p-1\mid P_N\) implies WM. Even allowing repeated factors, ignoring every factor above a fixed \(Y\), and leaving \(B\) additional distinct factors uncovered suffices if the same \(B\) and positive mass work for every \(Y\). If the same \(B\) works at every mass below one, at most \(B\) primes are missed. An exact product formula for the first sample uses a uniform harmonic estimate checked against OpenAI's Brun–Titchmarsh theorem on PF1.

## Gaps inside actual candidates

The [reciprocal gap bound](greedy_2026-12-22.md) limits the total reciprocal weight of misses with sufficient isolation from smaller competitors to one. In the shifted-prime criterion we can credit these hits, including repeated losses, in place of exhibiting actual wins. For the weaker reciprocal divergence goal it suffices to prove divergence on primes that occur at least once without a competing prime divisor in \((p/2,p)\). The upper estimates alone say nothing about primes never hit.
