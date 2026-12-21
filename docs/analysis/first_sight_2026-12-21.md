# Testing primes at their first appearance

[Lean proofs](../../EM/Population/FirstSight.lean) · [Research plan](mullin_research_plan_2026-12-20.md)

Write \(P_i\) for the actual prefix product, \(E_i=P_i+1\), and \(M\) for the primes never selected. Weak Mullin (WM) means \(\sum_{r\in M}1/r<\infty\).

## A target with a variable allowance

Take a finite set \(F\) of primes of weight \(W=\sum_{r\in F}1/r\). For each odd prime \(p\) dividing some \(E_i\), take the **first** such \(i\). Count one failure at each \(r\in F\) with
\[
  p\equiv1\pmod r,\qquad E_i/p\not\equiv1\pmod r .
\]
Call the count \(D_F(p)\). The prime \(p\) can be a discarded factor, including one that never wins. Repeated appearances earn no additional credit.

**Theorem** (\(\texttt{weak_iff_tolerance}\)). WM holds if and only if there is a constant \(C\) such that for every finite prime set of weight \(W>C\), for arbitrarily large \(X\) there is a finite \(N\) with
\[
 \frac{1}{\log\log X}
 \sum_{\substack{p\le X\ \mathrm{odd\ prime}\\
         p\mid E_i\ \mathrm{for\ some}\ i<N\\D_F(p)\le W/4}}
 \frac1p \ \ge\ e^{-W/8}.
\]
There is no deadline on \(N\). The right side goes to zero and the allowed number of failures goes to infinity. These constants come from a convenient exponential estimate. The theorem does not prove the lower bound.

## Why this test works

Since \(p(E_i/p)=P_i+1\), a test at \(r\mid p-1\) succeeds precisely when \(r\mid P_i\). If \(r\in M\), every eligible prime fails. If \(r\) is selected, failures are confined to prime factors of finitely many early \(E_i\).

Weight each observed prime by \(t^{D_F(p)}\), where \(0\le t\le1\), in the same reciprocal average. For every subsample of observed primes, the result is bounded above by the average over **all** odd primes of
\[
 \prod_{r\in F\cap M} \big(1-(1-t)\mathbf 1_{p\equiv1\bmod r}\big).
\]
For fixed \(F\) this comparison average tends to
\[
 L_t(F\cap M),\qquad L_t(G)=\prod_{r\in G}\left(1-\frac{1-t}{r-1}\right).
\]
Expand one factor at a time and use harmonic density in a fixed progression. No independence of the greedy choices is assumed. The actual score for all observations has this same limit if unseen odd primes have zero harmonic density. WM implies this hypothesis because every selected odd prime appears.

For \(F\subseteq M\), the comparison limit is at most \(e^{-(1-t)W}\). At \(t=1/2\), primes with \(D_F(p)\le W/4\) retain weight at least \(e^{-W/4}\). If \(W>0\), the proposed lower bound would give a score at least \(e^{-3W/8}>e^{-W/2}\). Thus every sufficiently heavy list in the criterion contains a selected prime. This bounds all finite subsums on \(M\), proving WM. Conversely WM already gives a uniform positive lower bound at zero failures via the [selected-prime sieve](../../EM/Population/PredecessorSieve.lean) and equality of the two limiting products. A finite prefix realizes the full score at any fixed cutoff.

## An exact bound, including full Mullin

Fix \(0<t<1\). Say a list wins if, for arbitrarily large \(X\), some finite prefix has score greater than \(L_t(F)\) by a positive margin fixed for that list. Then every prime list of weight \(>C\) wins if and only if every finite subset of \(M\) has weight \(\le C\) (Lean theorem `ceiling_iff`). One direction follows from the comparison bound. In the converse direction the bound implies WM, so the actual limit is \(L_t(F\cap M)\). Every removed factor lies strictly between zero and one. Taking \(C=0\) gives the full Mullin conjecture.

The remaining issue is a lower bound for distinct prime divisors of the actual \(E_i\) with many factors of \(p-1\) already selected by their first hit. The [short-return bound](short_returns_2026-12-21.md) controls some multiplicities but gives no such distribution by itself.
