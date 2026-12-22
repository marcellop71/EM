# Primes one more than a subset product

22 December 2026 · [Research plan](mullin_research_plan_2026-12-20.md) · [ShiftedPrimes](../../EM/Population/ShiftedPrimes.lean) · [Uncovered](../../EM/Population/Uncovered.lean)

Write \(P_0=2\), \(q_i=\min\{q\text{ prime}:q\mid P_i+1\}\), \(P_{i+1}=P_iq_i\). Let \(M\) be the primes never selected. Weak Mullin (WM) asserts convergence of their reciprocal sum. Throughout use
\[
  \mu_X(S)=\frac{1}{\log\log X}\sum_{\substack{p\le X\ \mathrm{prime}\\p\in S}}\frac1p.
\]
Every statement below about arbitrarily large \(X\) allows a different finite prefix \(N\) at each cutoff.

## A target requiring no hit of the sampled prime

Take the primes \(p\) with \(p-1\mid P_N\). This allows **any subset** of the selected primes, including nonconsecutive selections. It puts no condition on the time of a hit of \(p\), or even on its existence. For example \(P_2=42\) gives \(p=2,3,7,43\) from the divisors \(1,2,6,42\).

Let \(A=\prod_{r\ {\rm prime}}(1-1/(r(r-1)))\), Artin's constant. The following implications use only estimates proved in EM.

* If the sample reaches mass \(\delta>0\) at arbitrarily large \(X\), then **WM**. More precisely, for every finite \(F\subseteq M\),
  \[
    \sum_{r\in F}\frac1r\ \le\ \log(A/\delta).
  \]
* If this happens for every \(\delta<A\), then **full Mullin**.

See `weak_of_positiveMass`, `missing_bound`, `mullin_of_fullMass`. The lower bound on this sample is open. The product computation does not supply it.

### Why the comparison constant is exact

Since every \(P_N\) is squarefree, \(p-1\mid P_N\) for some \(N\) precisely when \(p-1\) is squarefree and has no prime divisor in \(M\). Every such prime below a given cutoff fits in one common prefix. For each prime \(r\) set \(d_r=r\) if \(r\in M\) and \(d_r=r^2\) otherwise. Then the only forbidden progressions are \(p\equiv1\bmod d_r\).

The finite sieve multiplies out exactly by the Chinese remainder theorem and the local harmonic prime progression theorem. Taking the infimum of finite products gives an upper bound
\[
 A_M=\prod_{r\in M}\left(1-\frac1{r-1}\right)
     \prod_{\substack{r\ {\rm prime}\\r\notin M}}
       \left(1-\frac1{r(r-1)}\right).
\]
The seed ensures \(2\notin M\). Each missed prime changes its factor by the ratio \(r(r-2)/(r^2-r-1)\le e^{-1/r}\). This proves the quantitative bound above. The product is positive exactly under WM, by comparison of the local losses with \(1/r\) on \(M\) and \(1/r^2\) elsewhere.

The **exact limit** is \(A_M\). The Lean proof of this equality uses the additional uniform harmonic bound described below. If \(A_M=0\) the upper estimate already suffices. Otherwise the local losses \(1/\varphi(d_r)\) are summable. After imposing a sufficiently large finite set of conditions, the omitted progressions up to \(X\) have uniformly small total mass by the harmonic bound. Hence the lower limit is also at least \(A_M\). In particular both implications above have converses. These are `formula`, `weak_iff` and `mullin_iff` in ShiftedPrimes.

## A more permissive target with an exact distinction between the conjectures

For odd primes \(p\), count distinct uncovered factors
\[
 D_{Y,N}(p)=\#\{r\le Y:r\ \mathrm{prime},\ r\mid p-1,\ r\nmid P_N\}.
\]
Ignore every multiplicity. For example \(p=181\) has \(p-1=2^2\cdot3^2\cdot5\). At \(P_2=42\) the count is one for \(Y\ge5\), with 5 the only uncovered prime.

Write \(H(B,\delta)\) if for every fixed \(Y\), for arbitrarily large \(X\) there exists \(N\) such that
\[
 \mu_X(\{p\ \mathrm{odd}:D_{Y,N}(p)\le B\})\ge\delta .
\]

| Target | Equivalent conclusion |
|---|---|
| Some fixed \(B\) and some \(\delta>0\) satisfy \(H(B,\delta)\) | WM |
| For every \(\delta<1\) some \(B\) satisfies \(H(B,\delta)\) | WM |
| The same \(B\) works for every \(\delta<1\) | At most \(B\) primes are missed |
| \(B=0\) works for every \(\delta<1\) | Full Mullin |

**All four rows are local Lean results without a PF1 assumption.** See `Uncovered.weak_iff`, `full`, `fixed_iff`, `finite_iff`, `mullin_iff`.

For a finite set \(F\subseteq M\) choose \(Y\ge\max F\). Every \(r\in F\) dividing \(p-1\) costs a failure, regardless of \(N\). Use the [fractional penalty](first_sight_2026-12-21.md) with \(t=1/2\) on all odd primes. This gives
\[
 2^{-B}\delta\ \le\ \prod_{r\in F}\left(1-\frac{1}{2(r-1)}\right)
 \ \le\ \exp\left(-\tfrac12\sum_{r\in F}1/r\right).
\]
Thus WM follows. Conversely, under WM put a finite initial set of misses entirely inside the allowance \(B\). The remaining misses have arbitrarily small total \(1/(r-1)\). For fixed \(Y\) choose one \(N\) large enough to capture every eventually selected prime up to \(Y\). The finite union bound gives the second row, even for **every** sufficiently large \(X\). If \(B+1\) primes are permanently missing, the progression \(1\bmod 2\prod_{r\in F}r\) for those primes excludes a fixed positive mass at every \(N\). This proves the sharper last two rows.

## The PF1 input and the version boundary

[HarmonicBrun](../../EM/Population/HarmonicBrun.lean) proves from the Brun–Titchmarsh statement in QuadraticPattern that for a single \(K>0\) and all sufficiently large \(X\), simultaneously for every \(d>1\),
\[
 \mu_X(\{p:p\equiv1\bmod d\})\le K/\varphi(d).
\]
Group by \(2^j\le p/d<2^{j+1}\) and enlarge the counting interval by the fixed Brun–Titchmarsh threshold. Each group costs at most a constant times \(1/((j+1)\varphi(d))\) before normalization. The harmonic number estimate supplies the factor \(\log\log X\).

This input is explicit in the exact limit theorem. It also lets `Uncovered.full_uniform` take \(Y\) arbitrarily large **after** \(X\), so that the sample can count all prime factors of \(p-1\). The local project uses Lean 4.35.0. The [source join](join_pf1_harmonic.py) was checked separately against the OpenAI project on PF1 at revision `25d68c071`. From the EM root run

    python3 docs/analysis/join_pf1_harmonic.py | ssh 10.20.0.167 'cd /data/lean/openai-math/lean && ~/.elan/bin/lake env lean --stdin'

The joined theorem `Joint.harmonic` used only propext, Classical.choice and Quot.sound. No compiled Lean artifacts were exchanged. This check covers the analytic input. The local implications that use it keep an explicit hypothesis.

## What must come from the orbit

One would need a reason that for a fixed positive mass of primes \(p\), the actual greedy sequence eventually captures all but a bounded number of the distinct small factors of \(p-1\), uniformly in the test cutoff. Merely producing many different divisors of \(P_N\) gives no lower bound for primes one more than those divisors. The product calculation quantifies exactly how a missing set affects this approach.
