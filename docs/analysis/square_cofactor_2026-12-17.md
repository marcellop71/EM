# Which steps can capture the least missing prime?

17 December 2026 · [Lean proofs](../../EM/Population/SquareCofactor.lean) · namespace `SquareCofactor`

Write $P_n=\mathrm{prod}(n)$, $E_n=P_n+1$, $p_n=\mathrm{seq}(n+1)$, $c_n=E_n/p_n$ and $h_n=\mathrm{head}(n)$. A prime is **missing at stage $n$** if it does not divide $P_n$. It could appear later.

[HeadDynamics](../../EM/Population/HeadDynamics.lean) proves that Mullin's conjecture is equivalent to $p_n=h_n$ infinitely often. It also proves that each such capture after stage zero makes $E_n$ composite. The new results strengthen that necessary condition. They do not prove that the captures recur.

## A local obstruction

For $n\ge1$, if $c_n$ is a square then

$$2h_n\le p_n+3,\qquad p_n\equiv7\pmod{12}.$$

In particular, $p_n>h_n$. Thus **every head capture after stage zero passes over a larger prime occurring to odd multiplicity**. This excludes every prime power at a head capture, including at the first possible exceptional stage. No abc or other external input is needed.

For the proof put $p=p_n$, $c_n=s^2$. The residues of $E_n$ are $3\bmod 4$ and $1\bmod 3$, forcing the indicated residues of $p$. At every earlier odd prime $r$ in the bag, $ps^2\equiv1\bmod r$, so $(p/r)=1$. Now put $d=(p+3)/2$. It is odd and $2\bmod 3$. By quadratic reciprocity the Jacobi symbol satisfies

$$\left(\frac{p}{d}\right)=\left(\frac{-3}{d}\right)
=\left(\frac{d}{3}\right)=-1.$$

Some prime divisor of $d$ is therefore missing. This gives the inequality. The exclusion of $p=h_n$ follows since $p>3$.

If the cofactor is nonsquare, write it as $a^2b$ with $b$ squarefree. Then $b>1$ and $b\ne p$ since $E_n$ cannot be a square modulo 4. Some prime $r\mid b$ differs from $p$, hence $r>p$ by minimality. Under MC that $r$ must be selected at some later stage $m>n$, with

$$p_n p_{n+1}\cdots p_{m-1}\equiv1\pmod r.$$

This last claim uses both hits, $r\mid E_n$ and $r\mid E_m$. The Lean theorem `capture_return` keeps MC explicit. There is no proof here that the return exists unconditionally.

## Many smaller missing primes

For any positive odd $t$ with $3t^2<p$ take $d_t=(p+3t^2)/2$. Again $d_t$ is odd and $2\bmod 3$. Choose a prime $r\mid d_t$ with $(-3/r)=-1$. Then $r<p$ and $r\nmid t$, since otherwise $r\mid p$. As $p\equiv -3t^2\bmod r$, this $r$ is missing. In fact $r\equiv2\bmod 3$ by reciprocity.

Let $K_n$ count the missing primes below $p_n$ with $(-3/r)=-1$. The Lean results give two bounds.

* If $4k\le h_n$ and $12k^2\le p_n$, then $K_n\ge k$. Use $t=1,3,\ldots,2k-1$. A common witness for $s<t$ would divide $3(t-s)(t+s)$, impossible since $r\ge4k$ and $r\ne 3$.
* For every fixed $k$, **all sufficiently late square-cofactor stages** have $K_n\ge k$, even if the head stabilizes. Multiply the test values by one fixed odd $L$ containing every odd prime below $4k$. No witness can divide $L$. The same difference-of-squares argument applies once $12(Lk)^2\le p_n$. This eventually holds since the multipliers are distinct primes.

### A quantitative refinement on paper

The following inclusion-exclusion estimate is separate from the Lean proofs. Set $K=K_n$ and let $T$ count the positive odd $t$ with $3t^2<p$. Each of the $K$ candidates $r$ is at least 5, and excludes at most two classes of $i\bmod r$ through $p+3(2i+1)^2\equiv0\bmod r$. Write $\nu_r$ for the number of these classes. Every $0\le i<T$ is excluded. Inclusion-exclusion and the Chinese remainder theorem give

$$0=T\prod_r(1-\nu_r/r)+R,\qquad |R|\le\prod_r(1+\nu_r)\le3^K.$$

Indeed, each choice of a residue class at each prime in a subset gives one progression, whose count differs from its expected length by at most one. Since the main product is at least $(3/5)^K$, we get $T\le5^K$ and $p\le3(2\cdot5^K+1)^2$. Thus the number of smaller missing primes at these stages grows at least logarithmically in $p$.

## How much reciprocal mass can these steps carry?

For any finite set of square-cofactor stages with $p_n<X$, if there are at least $2m$ stages and $m\ge4$, then

$$m^4\le 48X^3.$$

The ordering is by time, with no bound on the indices. Use the first $m$ multipliers as $A$ and the next $m$ as $B$. Each prime in $B$ is a nonzero square at every prime in $A$. For $F(z)=\sum_{r\in A}(z/r)$, unique factorization gives $\binom m3$ distinct products of three distinct members of $B$ at which $F=m$. Hence

$$\binom m3 m^2\le \sum_{0\le z<X^3} F(z)^2
 \le mX^3+m^2X^2\le2mX^3.$$

On the diagonal use $|(z/r)|\le1$. Off the diagonal each complete period of length $rr'$ sums to zero by the Chinese remainder theorem. The remaining interval contributes at most $X^2$. Now $\binom m3\ge m^3/24$.

Grouping the multipliers by $16^k\le p_n<16^{k+1}$ gives a summable geometric majorant. In particular

$$\sum_{n:\ c_n\ \mathrm{square}}1/p_n<\infty.$$

All prime powers $E_n$ are included, since the exponent must be odd. Thus the original reciprocal sum diverges **if and only if** its restriction to stages with two distinct prime factors diverges. One can further restrict to stages with a larger prime of odd multiplicity. This is a weighted statement. The [unweighted infinitude equivalence](power_predecessor_2026-12-18.md) now also has an unconditional proof.

## Chronological chains

The counting argument used only the positive signs on pairs within the chosen family. Draw an edge from $i$ to $j$ if $i<j$ and $(p_j/p_i)=-1$. Every set without internal edges has convergent reciprocal sum. Let $C_k$ be the stages ending a path of $k$ edges. Then $C_0$ contains every stage and $C_k\setminus C_{k+1}$ has no internal edges. If the full sum diverges, the sum on $C_k$ diverges for every fixed $k$. Each noninitial vertex passes over a larger prime of odd multiplicity. The edges record quadratic signs, not divisibility of a later Euclid number by that larger prime.

## The gap

The local argument extracts smaller primes absent **at that time**. It has no mechanism to put a specified one back into the bag. The global estimate controls the primes selected on square-cofactor stages by their size, so even an all-prime Sylvester tail could satisfy it. The arguments prove neither reciprocal divergence nor infinitely many composite stages. Even with divergence, the nonresidue chains vary their moduli. To deduce MC one still needs to rule out a fixed head $q$ with $P_n\not\equiv -1\bmod q$ for every subsequent $n$.
