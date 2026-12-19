# Returning and new prime divisors after a prime run

19 December 2026 · [CubicReturns](../../EM/Population/CubicReturns.lean) · [TowerOverlap](../../EM/Population/TowerOverlap.lean) · [PF1 proof](PF1Cubic.lean) · [Research recap](recap_2026-12-19.md)

**The prime tail remains open.** We can now count every distinct return from one earlier Euclid number as a full extra prime, even if several return together. We also have a bound in the opposite direction. After a sufficiently long prime run ending in a composite, the greedy rule must leave behind a prime appearing for the first time, with exponent exactly one.

Write $P_i=\mathrm{prod}(i)$, $E_i=P_i+1$, $p_i=\mathrm{seq}(i+1)$. Fix $n$ and form the autonomous tower
$$
A_0=P_n,\qquad A_{j+1}=A_j(A_j+1),\qquad T_j=A_j+1.
$$
If $E_n,\ldots,E_{n+k-1}$ are prime then $T_j=E_{n+j}$ for $0\le j\le k$. The tower itself continues after any composite. In particular a prime divisor of a later tower term need not occur on the actual orbit.

## An elementary bound on all returning factors from one stage

Fix $i<n$, $k>0$, $d=2^k$ and $g=\gcd(E_i,T_k)$. Then
$$
\boxed{g^{d+1}<T_k.}
$$
This is **TowerOverlap.gcd_bound**. It uses no PF1 input and needs no prime run.

Let $w=P_n/P_i\ge2$. Modulo $g$, the accumulator starts at $-w$. The map $x\mapsto x(x+1)$ agrees at $-w$ and $w-1$. Thus at every positive depth the tower agrees modulo $g$ with the one starting at candidate $w$. In particular $g\le w^d$ by the degree bound on that smaller tower. For $i=n-1$ the smaller candidate is precisely the selected prime $p_i$.

Also $p_i$ divides $E_i$ and $P_n$, so it cannot divide $T_k$. This gives $g<E_i$ and hence $g\le P_i$. Multiplying the two bounds gives
$$
g^{d+1}\le P_i^d w^d=P_n^d<T_k.
$$

## What survives after removing cubes

Let $C(T)$ consist of primes $q\mid T$ with $3\nmid v_q(T)$ and $3\mid q-1$. Set $\chi_q(x)=x^{(q-1)/3}\bmod q$. For $n\ge1$ and $k>0$ the new composite norm calculation gives
$$
\forall u\mid P_n^j,\quad 3\nmid u
\quad\Longrightarrow\quad
\exists q\in C(T_k),\quad \chi_q(3u)\ne1
\qquad (j\ge0).
$$
The prime $q$ may depend on the test. In particular use $u=P_i/3$ for any $1\le i\le n$. Every prime of $C(T_k)$ dividing $E_i$ sees $P_i=-1$, a cube. **At least one member of $C(T_k)$ lies outside $E_i$**, even when other factors of $T_k$ have exponents divisible by three. See **CubicReturns.detects** and **outside_source**.

### Proof for composite norms

Take $m=A_{k-1}$. Then $3\parallel m$, $T_k=m^2+m+1$ and $\pi=1-m\omega$ has norm $T_k$ in the Eisenstein integers. The following steps are formalized in **PF1Cubic.witness**.

1. If $v$ is prime to 3 and divides a power of $m$, choose the primary sign of $v$. Every prime of $v$ divides $\pi-1$. Cubic reciprocity therefore gives $(v/\pi)_3=1$. Apply this to $u$ and $m/3$ to obtain $(3u/\pi)_3=(m/\pi)_3$.
2. Since $m\omega\equiv1\bmod\pi$, this last symbol is the inverse of $(\omega/\pi)_3=\omega^{(T_k-1)/3}$. The formula follows by induction on primary factors from Euler's criterion. It is nontrivial because $3\parallel T_k-1$.
3. No prime of $\pi$ divides its conjugate, as their appropriate linear combination is $1-\omega$. Consequently a primary prime $\rho$ of $\pi$ has rational prime norm $q$. If $3\mid v_q(T_k)$, then $\rho^3\mid\pi$. Removing three copies preserves the symbol and decreases the norm, leaving all multiplicities unchanged modulo three. Induction gives a contributing $\rho$ with $3\nmid v_q(T_k)$. Euler's criterion gives the claimed rational test.

### When several sources are involved

Take a smallest subset $S\subseteq C(T_k)$ still detecting every $3u$. Join two distinct members when the same prime $p\mid P_n$, $p\ne3$, is a noncube modulo both. **The graph on $S$ is connected** by **CubicReturns.connected**.

Indeed, if a cut had no such edge, each earlier prime other than 3 would affect at most one side. By minimality each side admits a test invisible there. From each test retain only the prime factors affecting its own side, keeping their multiplicities. Multiply the two retained products and put back a single factor of 3. This test is invisible everywhere on $S$, a contradiction.

If every member of $C(T_k)$ has appeared earlier, choose a source $E_i$ for one member of $S$. The cut by divisibility of $E_i$ has two nonempty sides by the escape result. There are two returning primes on opposite sides seeing a common earlier prime as a noncube. This is **shared_of_returns**. A singleton remains possible when its prime is new.

## Exact contribution to the count

Let $H(X)$ count the distinct primes at most $X$ dividing any tower term. Fix $1\le i\le n$. Let $B$ be the set of primes of $E_i$ dividing some $T_j$ at **any positive depth**. Suppose $X\ge E_i$ and $T_j\le X$ for $j<K$. Let $J$ count the positive levels $j<K$ with a [rejected cubic hit](cubic_descent_2026-12-19.md) and no factor from $B$. Then **CubicReturns.count** gives
$$
H(X)\ge K+|B|+J.
$$
Each positive level has a prime outside $B$ by the norm argument. Level zero avoids $B$ by pairwise coprimality. Each level counted by $J$ supplies at least two primes outside $B$. This counts every member of $B$ separately, even at a depth beyond the prefix or when many arrive together. For $K\ge1$ the choice $X=T_K-1$ works. Finding either kind of bonus for arbitrarily late starts would rule out a prime tail by [TowerHits](../../EM/Population/TowerHits.lean).

## How many earlier stages can cover a term?

For **fixed** $k>0$ and all sufficiently large $n$, any list of fewer than $2^k$ stages before $n$ misses some prime factor of $T_k$ of multiplicity nonzero modulo three. For $k=1$ the cubic calculation suffices, with $E_0=3$ handled separately. For $k\ge2$ the proof uses the PF1 abc estimate. See **TowerOverlap.fixed_escape**.

The uniform form **uniform_escape** fixes $\ell\ge2$, puts $D=2^\ell$, and allows **all** $k\ge\ell$ at once. A list $I$ of earlier stages may be chosen after $n,k$ as long as
$$
|I|(D+1)\le(D-1)(2^k+1).
$$
To see this, apply [the polynomial estimate](prime_runs_2026-12-19.md) to the last $\ell$ levels. The input $A_{k-\ell}\ge P_n$ is large uniformly in $k$. With $T=T_k$ and $t=(3D-1)/(3(D+1))<1-1/D$, we have $\operatorname{rad}(T)>T^t$. If all the relevant primes occurred in the list, then for $R=\prod_{i\in I}\gcd(E_i,T)$,
$$
\operatorname{rad}(T)^3\le T R^2,\qquad
(D-1)\log T<(D+1)\log R,\qquad
(2^k+1)\log R\le |I|\log T.
$$
The first inequality holds prime by prime, since every factor outside $R$ would occur at least three times. The last uses the elementary gcd bound. The inequalities contradict the list size. Taking $\ell=k$ proves the fixed-depth result for $k\ge2$.

## A new prime skipped by the greedy rule

Suppose the run from $n$ has $k\ge3$ prime steps followed by a composite $T=E_{n+k}$. Write $V$ for the product of primes $q>p_{n+k}$ dividing $T$ exactly once and dividing **none** of $E_0,\ldots,E_{n+k-1}$. For all sufficiently large $n$, uniformly in $k$, **TowerOverlap.skipped_mass** gives
$$
\log V\ \ge\ \left(\frac12-\frac{n}{2^k+1}\right)\log T.
$$
The [earlier bound after three prime steps](prime_runs_2026-12-19.md) gives at least $\sqrt T$ for the product including old factors. None can come from the intervening prime stages. The product removed is at most the product of the $n$ gcds above. In particular **fresh_skipped** gives an actual new skipped prime whenever $2^k\ge 2n$. If Mullin's conjecture holds, that prime must later have a second chance.

## Remaining gap and verification

The [subsequent study of return delays](return_delays_2026-12-19.md) rules out the first positive depth for a semiprime source following a prime step. It also bounds overlaps at distances two and three on the actual orbit.

An all-prime tail satisfies the size and character restrictions with one new prime at every level. The skipped-factor conclusion requires a composite. The missing step is to force an actual return or another extra prime at arbitrarily late starts.

Suppose $i$ is the last composite stage. If $E_i$ has at least two distinct prime factors, test whether a prime $r>p_i$ of $E_i$ must divide a positive term of the smaller tower starting at $p_i$. Reflection identifies the required divisibility exactly. Merely choosing the smaller seed does not force it. If $E_i$ is a prime power, it has no such $r$. In that case the same calculation allows an earlier source $E_j$ and the seed $P_{i+1}/P_j$.

EM uses Lean 4.35.0. The reciprocity and abc inputs are explicit hypotheses locally. The [joint script](join_pf1_cubic.py) discharges them using the compiled OpenAI math checkout on PF1 at revision `d8a83e95f2784780115951f4e26343f0de305676` with Lean 4.34.1. Lake reported modified dependency checkouts there. The check used those libraries in place and changed no remote source files.

```sh
lake build EM
python3 tools/check_axioms.py
python3 docs/analysis/join_pf1_cubic.py | ssh 10.20.0.167 \
  'cd /data/lean/openai-math/lean && ~/.elan/bin/lake env lean --stdin'
```

The joint axiom checks for the new inputs and applications reported only `propext`, `Classical.choice` and `Quot.sound`.
