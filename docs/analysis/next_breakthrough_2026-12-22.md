# Where a breakthrough on Weak Mullin might come from

22 December 2026 · [Handover](handoff_2026-12-22.md) · [Research plan](mullin_research_plan_2026-12-20.md) · Proof baseline `34b7d84`

**I would work on correlations between two different primes during a short run of large choices.** The aim is to explain why the actual prefix product cannot keep missing a collection of moving targets. A single prime is hard to force. A large set of missed primes in one band would force a positive correlation across many blocks unless short products return to one unusually often.

The main result of this note is a finite inequality. At scale \(x=2^k\), two bounds of orders \(k^3\) and \(k^2\) would give missed reciprocal weight \(O(k^{-3/2})\) in the band \((x,2x]\), enough for Weak Mullin. The inequality, a benchmark over translated targets, and a counterexample for variable seeds are proved **on paper** below. **Both required estimates on the orbit from 2 are open.** No new Lean code or external arithmetic hypotheses are used.

## 1. Change what is counted

Write \(P_0=2,\ E_i=P_i+1,\ q_i=\operatorname{minFac}(E_i)\) and \(P_{i+1}=P_iq_i\). A prime is hit if it divides an \(E_i\), and selected if it is a \(q_i\) or the seed 2. Let \(M\) be the primes never selected. Weak Mullin (WM) asks for \(\sum_{p\in M}1/p<\infty\).

The [handover](handoff_2026-12-22.md) proposes counting hits prime by prime. A second moment can underestimate coverage badly. With equal weights, if half the primes have one hit and half have three, Cauchy–Schwarz certifies only \(4/5\) coverage although every prime is hit. Repeating this pattern in each band gives a divergent sum of artificial deficits. There is also the problem of a hit that never becomes a selection.

There is an exact count in the other direction. Make the zero-one matrix
\[
 A_{ip}=\mathbf1_{p\mid E_i},\qquad 0\le i<N,\qquad 2<p\le X\quad(p\text{ prime}).
\]
Every nonempty row has a smallest column \(q_i\). These columns are distinct, since a selected prime divides every subsequent product. Sorting nonempty rows by their smallest column gives a triangular minor with diagonal ones. Consequently, over **any** field,
\[
 \operatorname{rank} A
 =\#\{\text{nonempty rows}\}
 =\#\{i<N:q_i\le X\}.
\]
Thus nullity counts the odd primes up to \(X\) still absent from \(P_N\). Zero columns count primes never hit through this horizon. The remaining nullity counts primes hit but still unselected. The earlier [reciprocal gap bound](greedy_2026-12-22.md) handles some of the latter. The rank identity handles both at once, provided we can produce enough nonempty rows.

A useful variant removes primality testing from the detector. For \(2\le Y<X\), count a row if **some integer** \(d\in(Y,X]\) divides \(E_i\). Write \(D_N(Y,X)\) for this count and \(R_N(X)\) for the rank above. Then
\[
 0\le R_N(X)-D_N(Y,X)\le\pi(Y).
\]
Indeed \(d\mid E_i\) forces \(q_i\le d\), while \(Y<q_i\le X\) supplies \(d=q_i\). For \(Y=X/\log X\) the error is \(O(X/\log^2 X)\), uniformly in \(N\). Such errors cost a finite reciprocal sum over dyadic bands. This is worth remembering if an argument produces divisors without identifying primes. Replacing the indicator by the **number** of divisors would lose the bound.

The main point for what follows is even simpler. In any collection of disjoint time intervals, at most \(\pi(2x)\) intervals contain a choice \(\le2x\). If many primes in \((x,2x]\) remain available, how can almost all the other intervals avoid *all* of them?

## 2. Freeze the choices above a cutoff

Take
\[
 x=2^k,\qquad B=\{p\text{ prime}:x<p\le2x\},\qquad
 H=k^4,\qquad K=4\pi(2x).
\]
Use any starting index \(a\ge0\). Divide the next \(KH\) actual stages into \(K\) successive blocks of length \(H\), starting at \(n_j=a+jH\). Call a block **quiet** when every actual choice in it exceeds \(2x\). At least \(3K/4\) blocks are quiet, unconditionally.

At the start of each block take its actual product \(P=P_{n_j}\). Form a separate finite continuation
\[
 W_0=1,\quad
 \ell_t=\min\{\ell\text{ prime}:\ell>2x,\ \ell\mid PW_t+1\},\quad
 W_{t+1}=W_t\ell_t\quad(0\le t<H).
\]
If there is no such factor, stop and call this block incomplete. All statistics below are set to zero on incomplete blocks. **Restart from the actual product at the next block.**

Until the first occurrence of a small factor the two rules agree by induction. An incomplete block must contain a real choice \(\le2x\), either before they separated or at the stopping step. In a quiet block all \(H\) choices agree exactly. In particular all \(W_t\) are units at the tested primes. See the [earlier single-prime coupling and its limitations](sure_layer_missed_primes.md).

Why use the extra continuation? It keeps the potential targets defined through all \(H\) trials even when a small prime wins early. This avoids measuring a second moment after the first success has already ended the experiment. The large factors still depend arithmetically on \(P\). Nothing here makes them independent of its residues.

## 3. Two quantities to estimate

For a complete block write \(B_j=\{p\in B:p\nmid P_{n_j}\}\). At a live prime \(p\in B_j\) let
\[
 D_{jp}=\{W_t\bmod p:0\le t<H\},\quad
 \nu_{jp}=|D_{jp}|,\quad \theta_{jp}=\frac{\nu_{jp}}{p-1},\quad
 \mu_j=\sum_{p\in B_j}\theta_{jp}.
\]
Count each different residue once. For an integer \(b\) define the centered test
\[
 Z_{jp}(b)=
 \mathbf1_{\{\exists t<H:\ bP_{n_j}W_t=-1\bmod p\}}
 -\theta_{jp}\mathbf1_{p\nmid b}.
\]
Here \(b\) changes only the test, leaving the continuation fixed. The real target is \(b=1\). The subtraction is exact because precisely \(\nu_{jp}\) of the \(p-1\) units qualify.

**Returns at one prime.** Define
\[
 \mathcal E_j=\sum_{p\in B_j}\frac1{p-1}
 \#\{(s,t):0\le s,t<H,\ W_s\equiv W_t\bmod p\}.
\]
This measures repetition of *any* residue, without asking whether the target was reached.

**Correlation between distinct primes.** Use ordered pairs and put
\[
 C_j(b)=\frac{1}{1+\mu_j}
      \sum_{\substack{p,r\in B_j\\p\ne r}} Z_{jp}(b)Z_{jr}(b).
\]
Use bars for averages over the \(K\) blocks, including the zeros. The proposed estimates, with constants independent of \(k\), are
\[
 \boxed{\quad\overline{\mathcal E}\ll k^3,\qquad
                    \overline C(1)\le C_0 k^2.\quad} \tag{A}
\]
Only an upper bound on the **signed sum** is needed. Absolute values on the individual terms would discard the cancellation we want. One batch for each sufficiently large \(k\) suffices. Choosing \(a=0\) gives a stronger finite-time goal. Allowing \(a=a(k)\) avoids imposing a deadline on the conjecture.

## 4. Why these estimates suffice

Let \(F\) be the band primes still absent at the **end** of the batch and \(w=\sum_{p\in F}1/(p-1)\). The finite inequality is
\[
 \boxed{\displaystyle
 w\ \le\ \frac{4}{3H}\sqrt{\overline{\mathcal E}\,
                                      (2+\overline C(1))}.} \tag{1}
\]
It includes primes with no hit at any stage. Here is the full argument.

**The cost of a quiet block.** Write \(d_j\) for the number of live primes passing the actual test in the extra continuation, and \(V_j=\sum_p Z_{jp}(1)^2\). Then
\[
 (1+\mu_j) C_j(1)=(d_j-\mu_j)^2-V_j,\qquad
 V_j\le d_j+\mu_j.
\]
The right hand side is at least \(-2\mu_j-1/4\) by completing the square in \(d_j-\mu_j\). Hence \(C_j(1)\ge-2\) in every block. In a quiet block \(d_j=0\), so
\[
 C_j(1)=\frac{\mu_j^2-\sum_p\theta_{jp}^2}{1+\mu_j}
          \ge\mu_j-2.
\]
Thus, writing \(J\) for the quiet blocks,
\[
 \sum_{j\in J}\mu_j\le K(2+\overline C(1)).
\]
This is why there is no separate variance hypothesis at a single prime. Even very atypical successful blocks cannot supply arbitrarily large negative compensation.

**The cost of low diversity.** In a quiet block every \(p\in F\) was live at the start. If \(e_{jp}\) is its number of ordered collisions in \(\mathcal E_j\), Cauchy–Schwarz on the residue multiplicities gives \(H^2\le\nu_{jp}e_{jp}\). A second application, across \(p\in F\), gives
\[
 H w\le\sum_{p\in F}\frac{\sqrt{\nu_{jp}e_{jp}}}{p-1}
       \le\sqrt{\mu_j\mathcal E_j}.
\]
Sum over \(J\), use Cauchy–Schwarz across blocks and \(|J|\ge3K/4\). This proves (1).

Under (A), \(w\ll k^{(3+2)/2-4}=k^{-3/2}\). All permanent misses in the band belong to \(F\), and \(1/p\le1/(p-1)\). Summing over \(k\) proves WM. The numbers are flexible. It suffices that
\[
 \sum_k H_k^{-1}
       \sqrt{\overline{\mathcal E}_k(2+\overline C_k(1))}<\infty .
\]
For \(H=k^4\), any fixed power saving below \(k^6\) in the product suffices. A bound of order \(k^6\) alone leaves a harmonic series.

**Robust form.** One can discard up to \(K/4\) blocks for any reason, put zero in their places for both statistics, and replace \(4/3\) in (1) by 2. At least \(K/2\) quiet blocks remain. This allows removal of unusually large products or unusually concentrated blocks, with a single common deletion allowance. As a result, a divergent missed sum forces an obstruction spread over many blocks.

## 5. The part that looks most accessible

The diagonal of \(\mathcal E_j\) costs at most \(H\sum_{p\in B}1/(p-1)\ll H/k=k^3\). For \(s<t\) put \(U_{st}=\prod_{s\le u<t}\ell_u\). Cancellation gives the exact remaining term
\[
 2\sum_{0\le s<t<H}\ \sum_{\substack{p\in B_j\\p\mid U_{st}-1}}
                                      \frac1{p-1}. \tag{2}
\]
The allowance is of the order of the diagonal for the full band. It permits repeated residues. If few primes remain live, the allowance can greatly exceed the actual diagonal.

There is an immediate sufficient condition to test. The inner sum is at most \(\log U_{st}/(x\log x)\) by multiplying its distinct prime divisors. Thus
\[
 \mathcal E_j\ll \frac Hk+
     \frac{H^2\log W_H}{x\log x}.
\]
In particular \(\log W_H\ll x/k^4\) gives the desired order. No such height bound is known for a sufficient fraction of the blocks. An individual enormous multiplier can spoil this argument. The earlier [short-return proof](short_returns_2026-12-21.md) used the small first choice at a hit to count possible positions. Here every \(\ell_t\) is large, so its positional estimate cannot be imported unchanged.

**First specific research problem.** Work with the ordinary sequence in quiet blocks only. The proof of (1) needs \(\mathcal E_j\) only there. Try to show that in at least \(K/2\) quiet blocks the sum
\[
 \sum_{s<t}\#\{p\in(x,2x]:p\mid U_{st}-1\}
\]
is \(O(x k^{3+\eta})\) for some fixed \(0\le\eta<1\). This suffices with the proposed correlation bound, using just those blocks for the Cauchy–Schwarz step. Equivalently a random pair of endpoints in a retained block must return at only \(O(k^{-4+\eta})\) of the band primes on average, as a fraction of the band. The trivial bound counts every prime at every pair.

A possible first split is by lag \(t-s\). Lags up to \(k^\eta\) already fit the relaxed bound by counting pairs. For larger lags an excessive number of collisions over many endpoint pairs forces repeated residue visits. Look for intersections of such returns at several primes **sharing the same endpoints**, and work with the product of those primes. The step that needs an idea is to exploit divisibility of \(U_{st}-1\) at large height. A bound obtained only by taking its logarithm runs into exactly the obstacle above.

## 6. The harder estimate and a benchmark that can be proved

The critical issue is the value at \(b=1\). There is considerable room in (A) compared with a random translation. There is also a rigorous reason to mistrust that comparison.

**Benchmark for frozen blocks.** For any fixed collection of the continuations, take the *same* uniform integer \(b\) from \(1,\ldots,A\) in all blocks. Then
\[
 \frac1A\sum_{b=1}^A |\overline C(b)|^2
       \le 2+\frac{256 x^4 H^2}{A}. \tag{3}
\]
In particular a polynomial length \(A\ge x^4H^2\) suffices to make the fraction violating \(|\overline C(b)|\le k^2\) at most \(258/k^4\). No independence between blocks is needed.

To prove this, fix a block and temporarily average over a full period. Each \(Z_p\) has mean zero and second moment at most \(\theta_p\). Distinct primes give independent coordinates by the Chinese remainder theorem. In the square of the ordered-pair sum, a term containing an index just once vanishes. The two pairings that survive give at most \(2\mu^2/(1+\mu)^2\le2\).

For the short average treat the four-index terms individually. Each has period the product of its distinct prime indices. Since \(|Z_p|\le1\) and \(\sum_{b\bmod p}|Z_p(b)|\le2\nu_p\), its absolute sum over a period is at most the product of the \(2\nu_p\) over distinct indices. The same bound with repeated indices included is larger. The difference between the partial-period sum and the corresponding fraction of the full sum is bounded by the absolute sum over one period, by subtracting that fraction from each indicator of the partial period. Summing errors and dividing by \(A\) gives
\[
 \frac{(2\sum_p\nu_p)^4}{A(1+\mu)^2}
 \le\frac{256 x^4\mu^2}{A}
 \le\frac{256 x^4 H^2}{A}.
\]
Here \(\sum\nu_p\le2x\mu\) and \(\sum_{x<p\le2x}1/(p-1)\le1\). Average the block estimates and apply Jensen's inequality. This proves (3).

**Where an analytic attack would have to enter.** On a live prime the exact multiplicative character expansion at the true target is
\[
 Z_{jp}(1)=\frac{1}{p-1}\sum_{\chi\bmod p,\ \chi\ne\chi_0}
       \chi(-P_{n_j})\sum_{w\in D_{jp}}\chi(w).
\]
The inner sum is over *distinct* residues. The problem is a signed sum of products of two such expressions at different primes. Both principal characters have already been removed. There is no need to estimate each character separately. Taking absolute values before summing over primes loses the useful signs. Likewise an estimate averaged over \(b\), however strong, can miss the single value 1 for every \(k\).

A quantitative intermediate target is to save **any** power of \(k\) below \(k^3\) in the upper bound for \(\overline C(1)\), with \(\overline{\mathcal E}=O(k^3)\). On quiet blocks \(C_j(1)\le\mu_j\ll k^3\) trivially. For the other blocks one may replace \(C_j(1)\) by \(\min(C_j(1),\mu_j)\) in (1). This leaves quiet blocks unchanged and preserves the lower bound \(-2\). Such clipping makes the baseline \(O(k^3)\) valid everywhere, but one must justify any use of character cancellation after clipping.

## 7. A stress test that rules out a tempting proof

**At each large \(k\) one can construct a squarefree seed with a completely genuine greedy batch for which every block is quiet, the return estimate is excellent, and the correlation estimate fails by a factor of order \(k\).** Even generation of the full unit group by the multipliers at each band prime does not fix this.

Here are the details. Fix \(k\) and \(L=KH\). For each \(p\in B\) prescribe the successive product residues
\[
 v_{p,t}=1+(t\bmod (p-2)),\qquad 0\le t\le L.
\]
These cycle through every unit except \(-1\). Choose strictly increasing primes \(s_0,\dots,s_{L-1}>2x\) with
\[
 s_t\equiv v_{p,t+1}/v_{p,t}\pmod p\qquad(p\in B).
\]
The Chinese remainder theorem and Dirichlet's theorem in reduced progressions give these choices. The repository uses the latter in [RecordSteering](../../EM/Population/RecordSteering.lean).

Let \(R\) be the product of all primes at most \(s_{L-1}\) outside \(B\) and outside the chosen list. Choose a prime \(z>s_{L-1}\) so that \(m=Rz\) satisfies
\[
 m\equiv1\pmod p\ (p\in B),\qquad
 m\equiv-\left(\prod_{u<t}s_u\right)^{-1}\pmod {s_t}\quad(0\le t<L).
\]
All prescribed residues for \(z\) are units, so the same two theorems apply. Start the greedy rule at this \(m\).

At stage \(t\), the candidate is divisible by \(s_t\). A smaller prime either divides \(R\), is an earlier choice, or lies in \(B\). The first two types already divide the product. The last type sees the product \(v_{p,t}\ne-1\). Thus the greedy minimum is exactly \(s_t\), with no insertions or skipped steps.

For large \(k\), \(H<p-2\). Each block visits \(H\) distinct residues at each band prime, so \(\mathcal E_j=\mu_j=H\sum_{p\in B}1/(p-1)\asymp k^3\) by the usual dyadic estimate for primes. All real tests miss and \(C_j(1)\ge\mu_j-2\). Over the batch the partial products visit \(p-2\) units, more than the size of any proper subgroup. This explains the claim about generation.

The seed depends on \(k\). This example refutes a uniform finite-scale proof for unrestricted starting products. It says nothing against an asymptotic estimate for one fixed seed. In particular it is **not** a counterexample to either Mullin conjecture.

## 8. What I would try next

The example exploits freedom to prescribe the initial product independently at all the *future* choices. The actual orbit has the opposite boundary condition. For any actual start \(n\), any finite set of later stages \(T\), and \(V_t=\prod_{n\le u<t}q_u\), one has
\[
 P_n\equiv -V_t^{-1}\pmod {q_t}\quad(t\in T).
\]
The residues determine \(P_n\) uniquely once \(\prod_{t\in T}q_t>P_n\), since \(P_n>0\). At the initial boundary \(P_0=2\), they must reproduce the **same small integer** for every length. Uniqueness alone is cheap. The open problem is to exploit smallness while retaining the phases at the band primes.

Here is a concrete version of that boundary condition. Take a nonempty finite set \(T\) of actual later stages with \(q_t>2x\). Put \(Q=\prod_{t\in T}q_t\), \(Q_t=Q/q_t\), and let \(c_t\in[1,q_t-1]\) be the representative of \(-(V_t Q_t)^{-1}\) modulo \(q_t\). The inverse exists by distinctness. If \(Q>P_n\), the Chinese remainder theorem gives
\[
 \sum_{t\in T}\frac{c_t}{q_t}
   = h_T+\frac{P_n}{Q},\qquad
 0\le h_T<|T|,\quad h_T\in\mathbb Z .
\]
Indeed \(\sum c_t Q_t\) agrees with \(P_n\) modulo every \(q_t\). At \(n=0\) the fractional part is exactly \(2/Q\) for **every** such choice of \(T\). For a band prime, \(Q\) is invertible, giving the simultaneous identities
\[
 -P_n\equiv Q\left(h_T-\sum_{t\in T}c_t q_t^{-1}\right)\pmod p.
\]
The inverses inside the last parentheses are modulo \(p\). The same small integer \(h_T\) enters every band prime. The identities say nothing yet about the distribution of that integer. Averaging over \(h_T\) as if it were free would repeat the mistake with the translation \(b\).

I would try inserting this expression with \(n=0\) in the two-prime expansion in Section 6, using many choices of \(T\) from the **actual** large selections. At a later block multiply by \(V_{n_j}\) to obtain the starting phase there. A useful first test is to separate the dependence on two disjoint sets of selected primes in \(Q\) while keeping the integer-part constraint. Evaluating the formula for the initial product immediately just gives 2 again. A successful estimate would need to gain from a restricted factorization or a count of the possible sequences of choices with that boundary. The first aim would be a saving for a family that includes the true sequence and excludes the freely prescribed seeds in Section 7.

There is a way to make the common start cover many blocks. Increase \(K\) to \(4D\pi(2x)\) with an integer \(D\ge1\) and group the \(H\)-blocks into runs of \(D\). At most \(\pi(2x)\) runs contain a small choice. At least three quarters of the runs are entirely quiet, and the proof of (1) is unchanged with the new averages. On such a run the extra continuation is the actual one throughout. Increasing \(D\) gives more terms for cancellation, at the price of larger intervening products. The subblocks must still use the same fixed initial orbit.

**A circularity check.** On a quiet block every \(Z_{jp}(1)=-\theta_{jp}\). There is no sign cancellation between the prime pairs on those blocks. Under good dispersion, an upper bound on \(C_j(1)\) there is essentially a bound on the number of primes still live. The second estimate in (A) carries the core difficulty. Neither (3) nor the triangular minor gives evidence that the actual point satisfies it. A phase argument must be applied before conditioning on avoidance, or must prove that a large live set is incompatible with the fixed initial boundary.

**Decision point.** If the phase estimate loses the initial condition, stop and work on the homogeneous return sum (2), where a genuine partial result can be stated independently. If it retains the initial condition, the first useful saving is a power of \(\log x\), even a small one. The distinction between one fixed initial product and an arbitrarily prescribed seed is where I would look for the next new argument.
