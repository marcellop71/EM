# Cubic reciprocity along a Sylvester tower

19 December 2026 · [CubicDescent.lean](../../EM/Population/CubicDescent.lean) · [TowerHits.lean](../../EM/Population/TowerHits.lean) · [Eisenstein proof](PF1Cubic.lean) · [PF1 check](join_pf1_cubic.py)

Write $P_n=\mathrm{prod}(n)$ and $E_n=P_n+1$. Start the autonomous recurrence at an integer $a$ with $3\mid a$ and $9\nmid a$. Set
$$
 A_0=a,\quad A_{j+1}=A_j(A_j+1),\quad T_j=A_j+1.
$$
Every $a=P_N$ with $N\ge1$ qualifies by squarefreeness. Starting at $P_N$, the actual sequence agrees with this recurrence up to and including the first composite candidate. After that the two sequences may differ.

**At positive depth $k$, if $T_k=q^b$ is a prime power, then every $A_i$ for $0\le i<k$ has the same nontrivial cubic character as 3 modulo $q$.** This holds even when earlier terms of the autonomous tower are composite. It is `prime_power_passes`. A failure at a prime divisor of $T_k$ therefore forces at least two distinct prime divisors (`Rejects.two_primes`).

**For each prime $q$ and positive depth $k$, at most one starting residue reaching $-1$ at depth $k$ passes this test.** At least half the residues reaching $-1$ at that depth fail it. The denominators here count the residues that reach $-1$, which may be very few. This says nothing by itself about the distribution of $P_N$ among those residues.

**For the actual orbit**, if $n\ge1$ and both $E_n$ and $q=E_{n+1}$ are prime, then for every positive divisor $d$ of $P_n$,
$$
 d\text{ is a cube modulo }q \quad\Longleftrightarrow\quad 3\nmid d.
$$
In particular 3 is the only noncube among the primes already in $P_n$. This excludes the most recent multiplier $E_n$ from the list under discussion. The statement is `cubes_at_pair`. The cubic restriction uses the special norm representation of $q$ in addition to its ordinary residue modulo $d$.

## Where PF1 enters

The earlier [PF1 survey](pf1_survey_2026-12-19.md) located [cubic reciprocity](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/CubicGram/Reciprocity.lean). Here it applies to a single term. There is no need to count primes in Eisenstein progressions.

In $\mathbb Z[\omega]$, with $\omega^2+\omega+1=0$, put $m=A_{k-1}$. The element
$$
 \pi=1-m\omega,\qquad \pi\bar\pi=m^2+m+1=T_k
$$
is primary in PF1's convention, congruent to 1 modulo 3. For each divisor $d\mid m$ prime to 3, choose the sign making $v=\pm d$ primary. Then $\pi\equiv1\pmod v$. Cubic reciprocity gives
$$
 (v/\pi)_3=(\pi/v)_3=1.
$$

For a prime power norm $q^b$ there are two points to check before drawing a conclusion modulo $q$.

1. **Only one Eisenstein prime occurs.** Choose a primary prime $\rho\mid\pi$. It cannot divide $\bar\pi$, since $\bar\pi-\omega\pi=1-\omega$ and $\rho\nmid3$. As $\rho\mid q$, the whole power $\rho^b$ divides $\pi$. Taking norms gives $N\rho\mid q$, hence $N\rho=q$. The remaining primary unit is 1. This proves $\pi=\rho^b$ (`pure_power`).
2. **The exponent cannot erase a nontrivial cubic symbol.** Each $A_i$ has a single factor of 3, so $3\parallel q^b-1$. Modulo $q$, $m$ has order 3 by $m^2+m+1=0$ and $q\ne3$. Thus $3\mid q-1$, $9\nmid q-1$ and $3\nmid b$. Otherwise $9\mid q^3-1\mid q^b-1$ in the last case. The $b$-th power of a cube root of unity is 1 only if the root is 1. This gives $(v/\rho)_3=1$ (`descend`).

The sign is a cube. The Euler criterion in the residue field and the norm of a rational integer give $d^{(q-1)/3}=1\pmod q$. This is the external input `CubicInput`, proved by `PF1Cubic.criterion` with $3\nmid b$ explicit.

Write $\chi_q(x)=x^{(q-1)/3}$ in $\mathbf F_q$ for these primes. Every $A_i/3$ for $i<k$ divides $m$ and is prime to 3. Consequently $\chi_q(A_i)=\chi_q(3)$. Since $m$ has order three and $3\nmid(q-1)/3$, the common value $c$ is nontrivial. The same calculation gives the claim about all divisors of $P_n$ for two consecutive prime candidates. On the kernel of $\chi_q$, an inverse of 3 modulo $(q-1)/3$ gives a cube root.

## Why only one branch can pass

Let $f(x)=x(x+1)$. A hit means $f^k(x)=-1$ in $\mathbf F_q$. The test `Passes` requires this hit, an even character exponent, $c^3=1$, $c\ne1$, and $\chi_q(f^i(x))=c$ at every $i<k$. The Lean definition uses integer division for the exponent so it is defined at every modulus. A hit failing any requirement is called `Rejects`.

Two preimages $x,y=-1-x$ of $z$ satisfy $xy=-z$. If both pass then $\chi_q(xy)=c^2$. But $\chi_q(-z)$ is either $c$, or 1 at the final step. Both are impossible. This also handles a double root. Inducting back from $-1$ proves uniqueness (`Passes.unique`). Reflection takes a passing residue to a rejected one, giving `level_count`.

A useful special case is `reject_of_modulus`. Every positive-depth hit is rejected if $9\mid q-1$ or $3^{\lfloor(q-1)/3\rfloor}=1\bmod q$. In the first case the exponent kills the last preimage, a cube root of unity. In the second the required character value is already 1.

## Counting primes for a fixed seed

Define
$$
 H_a(X)=\#\{q\le X:q\text{ prime and }q\mid T_j\text{ for some }j\ge0\}.
$$
The index is unrestricted. A small prime in a term far above $X$ is counted. A prime hits at most once since $-1$ maps to the fixed point 0. If $T_i\le X$ for all $i<K$, write $B_a(K)$ for the number of positive levels $i<K$ with at least one rejected hit. Then
$$
 H_a(X)\ \ge\ K+B_a(K).
$$
This is `TowerHits.count`. There is a disjoint contribution of at least one prime per term, and at least two per rejected level. The ordinary baseline $H_a(X)\ge K$ needs no reciprocity.

The exact criterion in `composite_iff_excess` needs no external input.
$$
 \text{Infinitely many composite Euclid numbers}
 \quad\Longleftrightarrow\quad
 \forall N\ \exists k\quad H_{P_N}(T_k-1)>k,
 \qquad T_0=P_N+1.
$$
Indeed, the first $k$ terms supply $k$ distinct primes. A proper prime factor of $T_k$ supplies one more below $T_k$. If the whole tower is prime, those first $k$ primes exhaust the count below $T_k$. The equivalence then uses [SylvesterTower.lean](../../EM/Population/SylvesterTower.lean).

A rejected hit from an actual $P_N$ at depth $k>0$ forces an actual composite somewhere in $[N,N+k]$ (`composite_in_window`). The two prime factors are guaranteed for the autonomous term. If the greedy orbit diverges earlier, that earlier exit is the composite guaranteed on the actual orbit.

## What the height estimates miss

I revisited the simultaneous adelic comparison (Theorem 1.3 of the [tensor paper](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf)) and the two-layer estimate (Section 1.1 of the [spectral paper](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)). The scalar comparison is the product formula. Simple unramified zeros give no gain in the two-layer estimate. I found no way to extract a loss from the absence of a second prime divisor using these estimates.

For the [joint radical estimate](joint_radical_2026-12-19.md) there is a specific limitation even away from the exceptional locus. Along $K>0$ consecutive prime steps, a positive integer $R$ covering all primes of $P_{N+i}(P_{N+i}+1)$ for $i<K$ is divisible by the squarefree final product $P_{N+K}$. Thus
$$
 P_N \prod_{i<K}P_{N+i}<P_N\prod_{i<K}(P_{N+i}+1)=P_{N+K}\le R.
$$
This is formalized as `radical_slack`. The joint lower bound on $\log R$ with coefficient $1-\eta$ is already satisfied on those consecutive inputs. Removing only its exceptional polynomial would leave this issue intact.

## Remaining question

Can one prove that for arbitrarily large $N$ some prime $q$ and depth $k>0$ give a rejected hit starting at $P_N$? The residue test uses no comparison of $q$ with the size of the tower term. The condition is sufficient for infinitely many composites. Its necessity has not been proved. A count of rejected residues over all starting points cannot be substituted for an existence proof about the orbit of 2. Neither infinitely many composites nor Mullin's conjecture follows yet.

## Verification

EM uses Lean 4.35.0. The external proof uses Lean 4.34.1 on PF1 in the OpenAI checkout at `d8a83e95f`. Run from the EM root, with the first command needed only to build the PF1 module if missing.

```sh
ssh 10.20.0.167 'cd /data/lean/openai-math/lean && ~/.elan/bin/lake build OAI.NumberTheory.CubicGram.Reciprocity'
lake build EM
python3 tools/check_axioms.py
python3 docs/analysis/join_pf1_cubic.py | ssh 10.20.0.167 \
  'cd /data/lean/openai-math/lean && ~/.elan/bin/lake env lean --stdin'
```

The joint check discharges `CubicInput` and reports only standard axioms for the endpoint, the distinct-prime certificate, the divisor count, the assertion about consecutive primes and the conditional implication to infinitely many composites. The last implication still takes the occurrence of rejected hits as a hypothesis. PF1's Lake reported modified dependency checkouts. I used the installed dependencies and built the cubic reciprocity module without editing remote sources.
