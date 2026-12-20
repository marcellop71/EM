# Where the proof still needs new information

20 December 2026 · [Previous recap](recap_2026-12-19.md) · [Critical signs](../../EM/Population/CriticalSigns.lean) · [Elliptic curves](../../EM/Population/TowerTwist.lean) · [Greedy blocks](../../EM/Population/SparseInsertions.lean)

**Mullin's conjecture remains open.** The strongest new elementary test reconstructs the last two residues of a putative prime-power tower term from its prime divisor alone. A separate calculation connects the tower to the rank theorem in family 386. There is also an obstruction to arguments that discard a sparse set of steps, even if they recover every skipped factor afterwards.

Write $P_0=2$, $E_n=P_n+1$, $p_n=\operatorname{minFac}(E_n)$, $c_n=E_n/p_n$ and $P_{n+1}=P_n p_n$. The Lean sequence index for $p_n$ is $n+1$.

## What we have to force

* The least missing prime $h_n$ is nondecreasing. By [HeadDynamics](../../EM/Population/HeadDynamics.lean), Mullin is equivalent to $p_n=h_n$ infinitely often. In a counterexample $h_n$ eventually equals a fixed $q$. From then on one $P_n=-1\pmod q$ would suffice to capture it.
* Even infinitely many composite $E_n$, written $C_\infty$, is open. An eventual prime run follows $A_0=P_N$, $A_{j+1}=A_j(A_j+1)$, $T_j=A_j+1$. The first $k$ terms supply $k$ distinct primes below $T_k$. [TowerHits](../../EM/Population/TowerHits.lean) shows that $C_\infty$ is equivalent to finding **one more** below $T_k$ somewhere in the entire tower, for some $k$ at each start $P_N$. A prime term has maximal radical. Bounds on the radical and upper bounds on [how much can return](return_delays_2026-12-19.md) allow an all-prime tail.
* Weak Mullin means that permanently omitted primes have summable reciprocals. Even assuming this, a single permanent miss remains to be excluded. [MissedTransitions](../../EM/Population/MissedTransitions.lean) forces two distinct outgoing transitions at the same state modulo $q$, each with divergent reciprocal weight even after imposing $p_i=1$ modulo any fixed earlier $P_N$. Generation is already available at the least missed prime. The order of the actual products matters.

These are two tests for a strategy. Excluding an all-prime tail alone does not establish Weak Mullin. The quadratic and elliptic-curve arguments address the first test. The sparse insertion construction addresses the second.

## Recovering the last two residues from the prime alone

[CriticalSigns](../../EM/Population/CriticalSigns.lean) gives an elementary companion to [cubic descent](cubic_descent_2026-12-19.md). The quadratic part uses only EM and Mathlib. The starting condition is $a\equiv2\pmod4$, satisfied by every $P_N$. Earlier tower terms may be composite.

For $f(x)=x(x+1)$, the two preimages of any value are $x$ and $-1-x$ when they exist. Their derivatives are $2x+1$ and $-(2x+1)$. For a prime $q\equiv3\pmod4$ these have opposite quadratic characters unless the two preimages coincide. Thus the sign of the derivative tells us **which preimage**.

Write $C_j/D_j$ for the $j$-th iterate of $t\mapsto t^2-t+1$ starting at $1/2$. This is the map on candidates. We have
$$
(C_0,D_0)=(1,2),\qquad (C_{j+1},D_{j+1})=(C_j^2+D_j(D_j-C_j),D_j^2).
$$
The first positive-depth numerators are $3,13,217$. For $u=2a+1$, every $j>0$ satisfies
$$
D_j T_j\equiv C_j\pmod u,\qquad
\left(\frac{u}{T_j}\right)=\left(\frac{u}{C_j}\right).
$$
The first congruence follows by iteration from $2T_0\equiv1\pmod u$. For the second, interchange the arguments of the Jacobi symbol, use that $D_j$ is a square prime to $u$, then interchange back. Both signs in reciprocity are positive since $u\equiv1\pmod4$. There is no need to divide by a possibly zero symbol.

Suppose $T_j=q^b$ for a prime $q$. Every $A_i$ is 2 modulo 4, so $q\equiv3\pmod4$ and $b$ is odd. Applying the same argument to each suffix gives
$$
\left(\frac{2A_i+1}{q}\right)=\left(\frac{2A_i+1}{C_{j-i}}\right)\quad(0\le i<j).
$$
For a prescribed list of these right sides and $q$, at most one starting residue can reach $-1$ with these signs. This includes zero signs. The theorems are `symbol`, `prime_power_path` and `Path.unique`. The list generally depends on the integer seed. At a fixed depth it can be computed modulo the indicated fixed integers.

**For $a=P_N$ with $N\ge4$, the last two signs are always $+1$** under the prime-power hypothesis. Indeed $3,13\mid A_i$ throughout. For a finite field of order $q\equiv3\pmod4$ put
$$
B_q(z)=\frac{(4z+1)^{(q+1)/4}-1}{2}.
$$
If $f(x)=z$ and the derivative is a nonzero square, Euler's criterion gives $B_q(z)=x$. Consequently, for every $j\ge2$,
$$
A_{j-1}=B_q(-1),\qquad A_{j-2}=B_q(B_q(-1))\quad\text{in }\mathbf F_q
$$
by `recover`. The formula requires no root search. For arbitrary $q$ we must still check that the displayed values map forward correctly.

The old cubic test says that both residues must have the same nontrivial cubic character as 3. Thus there is now a **necessary test on $q$ alone**, independent of the depth and the late starting product. In `Compatible` we form $z=B_q(-1)$ and $x=B_q(z)$, check $q\equiv3\pmod4$, $f(x)=z$, and require that $x$ passes the cubic test at depth two. That includes $f(z)=-1$. Failure at a prime divisor of any such term forces at least two distinct prime divisors. See `incompatible_hit` and the PF1 discharge `PF1Cubic.excluded`. The test only uses two positions. A passing prime can still fail one of the longer tests.

### Where I would look next

The character tests predict a path starting from the endpoint. The original process fixes the starting point. The missing information is a meeting of the two, specifically a prime divisor at which the predictions fail. One useful target would be to prove that for arbitrarily large $N$ some $q$ failing `Compatible` divides $T_j(P_N)$ for some $j\ge2$. Then a prime run from that $N$ must end by $N+j$. This implication is `PF1Cubic.incompatible_floor`. No implication in the other direction is known.

I would first try to find a constraint on the **joint** signs at moving primes. For a fixed suffix length the critical signs are controlled by finitely many moduli, whereas the cubic requirement is uniform in the length. The next sign to study is $(\frac{2A_{j-3}+1}{217})$, where $217=7\cdot31$. Whether or not 31 has been selected, the 7 part is fixed for late starts. Any proposed argument should explain how it forces a disagreement at a prime actually dividing the tower. Counting incompatible primes in the ambient set or varying the starting seed leaves this step unproved.

## A positive rank theorem at every pair of greedy steps

[**TowerTwist**](../../EM/Population/TowerTwist.lean) uses EM and Mathlib only. Start with two take-all steps from $a$, put $u=2a+1$, and let $T$ be the resulting candidate. Then

$$
16 T = u^4+2u^2+13,\qquad T=(a^2+a)^2+(a^2+a)+1.
$$

If $T=d e^2$ with $d,e>0$, the elliptic curve
$$
\mathcal E_d:\quad y^2=x^3+2d x^2+13d^2x
$$
has **positive rational rank**. This applies at every tower depth $k+2$ with $a=A_k$, even after the autonomous tower has ceased to agree with the greedy orbit. See `tower_rank`.

For the actual orbit put $a=P_n$, $c=c_n$, $b=c_{n+1}$, $u=2a+1$. The exact cofactor equations give
$$
16 c^2 b E_{n+2}=u^4+\alpha u^2+\beta,\quad
\alpha=4c-2,\quad \beta=16c^2 b-4c+1.
$$
Since $c$ is odd, $\beta\equiv5\pmod8$, and $4\beta-\alpha^2=16c^2(4b-1)>0$. If $E_{n+2}=d e^2$, put $D=bd$, $v=ce$. Then `family_rank` proves positive rank of
$$
y^2=x^3+\alpha D x^2+\beta D^2 x.
$$
Here the coefficients $\alpha,\beta$ and the scale $b$ are already fixed before the choice at stage $n+2$.

### Why there is an infinite-order point

For either quartic $u^4+\alpha u^2+\beta=16D v^2$, take $x=D u^2$, $y=4D^2 v u$. The discriminant is $16\beta^2(\alpha^2-4\beta)D^6\ne0$. The first double has
$$
x(2R)=\frac{(u^4-\beta)^2}{64 v^2 u^2}
     =\frac{((u^4-\beta)/4)^2}{4 v^2 u^2}.
$$
The numerator on the right is odd. At a subsequent point with $x=m/l$, $m$ odd and $l$ even, doubling gives
$$
\frac{(m^2-\beta D^2l^2)^2}
     {4ml(m^2+\alpha Dml+\beta D^2l^2)}.
$$
The quadratic factor cannot vanish. The numerator stays odd, so each doubling increases the power of 2 dividing the reduced denominator. The denominators of the multiples of a torsion point would be bounded. The proof uses Mathlib's actual point addition and obtains $1\le\operatorname{rank}_{\mathbb Z}$ with cardinal-valued rank, without a finite-generation assumption.

### Two ways to use the result

1. **On an autonomous tower.** Suppose $p\mid T_{k+2}$, $A_0>0$ and $\mathcal E_p$ has rank zero. Then $T_{k+2}$ has at least two distinct prime factors by `two_primes`. Indeed, a prime power would be $p^j$, and $j$ would be odd since $m^2+m+1$ lies strictly between successive squares for $m>0$. This gives the forbidden square class $p$. With $A_0=P_N$, `composite_in_window` forces an actual composite no later than $N+k+2$. Finding such hits at arbitrarily late starts would prove $C_\infty$.
2. **At a genuine selection.** Set $d=p_{n+2}$ in the general family. If the rank is zero, $c_{n+2}$ cannot be a square. By [SquareCofactor.exists_passed](../../EM/Population/SquareCofactor.lean) some prime strictly larger than $p_{n+2}$ occurs to odd multiplicity. The combined result is `passed_of_rank_zero`. No intervening primality is assumed.

**The quantifier matters.** Using $d=T$ always gives positive rank, even when $T$ is composite. A rank or central-value calculation for the whole candidate cannot detect its primality this way. The interesting parameter is an individual prime divisor of the term.

## What family 386 contributes

I read the [third survey](pf1_survey3_2026-12-19.md), the [Axiom Math survey](pf1_axiom_2026-12-19.md), the introductions and selected proof discussions in the four new PDFs, and the statement and proof entry points in PF1's [19 December checkout](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean). The earlier surveys predate this revision. This is a source review and a check of the application below. I did not audit the four complete proofs.

The [family's scope note](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) distinguishes the papers from their Lean statements. The comparator challenges are statement templates. The implementations are under `lean/OAI`.

| Component | Source examined under OAI | Bearing on this calculation |
|---|---|---|
| BSD over the rationals | [WeakBSD](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/WeakBSD.lean), `BSD/RADCOM.lean`, [EllipticRank](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/EllipticRank.lean) | Rank equality over $\mathbb Q$. Only the upper bound on the rational rank by the analytic order is needed here. |
| Finiteness of the Tate–Shafarevich group | [ShaAV/Comparator](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Comparator.lean) | Finiteness for each abelian variety over a number field does not say whether a particular locally soluble covering has a rational point. The paper's packing argument compares many multiples of a single class. Here the twist changes with the prime. |
| Elliptic RH | [RankCircuits/Arithmetic](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/RankCircuits/Arithmetic.lean), `EllipticRank/Main.lean` | Lean treats the completed elliptic function, $m=1$. The paper goes on to higher symmetric powers. Cancellation in weighted Frobenius traces locating zeros on the central line still allows a zero at its center. |
| Tate and function-field BSD | [FunctionFieldBSD/Comparator](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/Comparator.lean) | The Lean surface statements are for smooth projective schemes of dimension at most two over finite fields. The full function-field BSD formula is also represented. The paper covers more general Tate statements. Neither gives rank zero at a prescribed rational specialization. |

With the [exact Upper statement](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/EllipticRank/Statement.lean), the bridge proves $L(\mathcal E_d,1)=0$ for the square classes above. In the reverse direction $L(\mathcal E_p,1)\ne0$ suffices for the rank-zero test. This uses the order of the entire continuation at 1, with Euler factors from the minimal local models. The same implication is checked for the general greedy family.

### A further test for the elliptic approach

I would study the specific quartic
$$
p Z^2=U^4+2U^2V^2+13V^4
$$
for prime divisors $p$ of tower terms that **pass** both the cubic and quadratic tests. If a term is $p e^2$, it supplies $(U,V,Z)=(2A_k+1,1,4e)$. A hit only gives the congruence with $Z=0$ modulo $p$. The gap between these two assertions is a concrete place to try descent.

For $V\ne0$ the substitution $x=p(U/V)^2$, $y=p^2 U Z/V^3$ maps this equation to $\mathcal E_p$. First ask whether an explicit obstruction to this square class can survive all the forced local conditions. In particular late **prime** tower terms from the orbit are 1 modulo each already selected prime, including 13, and 3 modulo 4. A test rejecting only classes already excluded by these congruences or by the two character tests gives no new leverage. I have not proved the existence of an additional obstruction. Even an additional class would still have to occur at an actual tower hit. A count over all twists would leave that question open.

## What can be lost by ignoring rare steps

[**SparseInsertions**](../../EM/Population/SparseInsertions.lean) gives a separate test for the full conjecture. Fix any genuine prefix from 2 and a prime $q\ge5$ absent from it. Prescribe any sequence of positive block lengths $L(n)+1$. There is an infinite **modified continuation** with the following properties.

* Before each block, at product $P$, insert a prime $s>P+1$ with $s\equiv1\pmod P$. Each insertion violates even the requirement that the multiplier divide the candidate. It is an artificial intervention. Every step inside the block takes the genuine least prime divisor. It is smaller than $s$ and its candidate is composite.
* The only prime never selected is $q$ (`after_prefix`). After the first insertion $q$ never divides another candidate, including block boundaries. Every other prime $r$ divides the product by boundary $r+1$ (`Schedule.cover`).
* Inserted primes have summable reciprocals (`Schedule.summable`). Even ignoring them, the primes absent from the ordinary selections have summable reciprocals (`Schedule.weak`). Taking $L(n)\to\infty$ makes the proportion of exceptional steps tend to zero by counting block lengths.
* Every prime factor larger than the least factor of any candidate after the first insertion is eventually selected by an ordinary greedy step (`Schedule.returned`). It cannot be an insertion later, because each future insertion exceeds that entire earlier candidate.

The construction takes the least absent prime $r\ne q$ at the first greedy step of every block. Choose $y\ge\max(P+1,q,r)$. Impose $s=1$ modulo each prime of $P$ and $Ps=-1$ modulo $r$. At each other prime up to $y$ avoid the three conditions $s=0$, $Ps=-1$, $Psr=-1$. There is room since 2 divides $P$ and either 3 divides $P$ or $r=3$. The Chinese remainder theorem and Dirichlet give a trial prime $s>y$. The next candidate $Psr+1$ has no prime divisor through $y$. To extend the block, [RecordSteering.move_base](../../EM/Population/RecordSteering.lean) replaces the trial prime while preserving all old congruences, sets the next greedy multiplier above the old bound and keeps the product fixed modulo $q$ at that step. Only the final trial prime is inserted. Iterating over blocks gives the schedule.

This construction does not refute Mullin. It identifies exactly where a proof based on the ordinary steps and return of skipped factors alone can fail. The exceptional steps can change the product modulo the very prime one is trying to capture.

### Two legal prime divisors cannot agree for too long

Suppose two multipliers $r<s$ at $P$ lead to the same next $k$ greedy choices, with product $W$. Every shared choice divides the difference of the candidates and is coprime to $P$ and all earlier choices. Thus $W\mid s-r$ and $\gcd(W,P)=1$ (`shared_word`).

* If $r=P+1$ and $s\equiv1\pmod P$, then $s\ge P+1+PW$ (`insertion_bound`).
* If both are prime divisors of $P+1$ for even $P$, then $2W\mid s-r$ and $rs\mid P+1$. Hence $r(r+2W)\le P+1$ (`divisor_bound`).
* If $s$ divides the next candidate $PrW+1$, then $s\mid rW-1$ as well. Write $s=r+Wt$ with $t>0$ even. Since $2s<rW$, we have $2t<r$. Multiplying the equation for $s$ by $r$ gives $s\mid r^2+t$ (`shared_return`).

In particular, when a skipped prime $s$ with $2s\ge 2p_n^2+p_n$ returns on the actual orbit, the alternative branch taking $s$ at stage $n$ and then following the greedy rule must already have disagreed at an intervening choice (`split_before_return`). This gives a restriction on returns, without asserting that any given skipped prime must return.

## Verification

EM uses Lean 4.35.0. All three new files are imported by `EM.lean`. The build, axiom checks and repository checks passed. The axiom check covered 7,472 EM declarations and all 473 registry declarations. The direct checks of the new endpoints reported only `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake build EM EMRegistry
python3 tools/check_axioms.py
python3 tools/check_forbidden.py
python3 tools/check_placeholders.py
python3 tools/check_lean_refs.py
```

On PF1, Lean 4.34.1 checked the [joint cubic proof](join_pf1_cubic.py) against the compiled reciprocity theorem. The results `PF1Cubic.excluded` and `PF1Cubic.incompatible_floor` use only the same three standard axioms. The latter still assumes the occurrence of incompatible hits.

```sh
python3 docs/analysis/join_pf1_cubic.py | ssh 10.20.0.167 \
  'cd /data/lean/openai-math/lean && ~/.elan/bin/lake env lean --stdin'
```

For the [elliptic application](join_pf1_twist.py), I checked the actual definitions of `EllipticRank/Statement.lean` with `H : Upper` explicit. The three conditional theorems `PF1Twist.greedy_zero`, `PF1Twist.central_zero` and `PF1Twist.conditional_floor` also reported only the standard axioms. This command supplies the statement definitions through stdin, replacing the module header with a Mathlib import and closing the noncomputable section.

```sh
python3 docs/analysis/join_pf1_twist.py --statement | ssh 10.20.0.167 \
  'cd /data/lean/openai-math/lean && { echo "import Mathlib"; sed -n "/^set_option autoImplicit/,$ p" OAI/NumberTheory/EllipticRank/Statement.lean; echo "end"; cat; } | ~/.elan/bin/lake env lean --stdin'
```

The compiled `OAI.NumberTheory.EllipticRank` module was unavailable. I did not rebuild the full rank proof or run the following full-import version. It would also require the occurrence hypothesis `Hits` to conclude $C_\infty$. Lake reported modified dependency checkouts on PF1. I used the installed dependencies and changed no remote sources.

```sh
python3 docs/analysis/join_pf1_twist.py | ssh 10.20.0.167 \
  'cd /data/lean/openai-math/lean && ~/.elan/bin/lake env lean --stdin'
```
