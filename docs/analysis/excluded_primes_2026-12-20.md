# Excluded primes and common factors along a prime run

20 December 2026 · [Previous recap](breakthrough_2026-12-20.md) · [PeriodicSigns](../../EM/Population/PeriodicSigns.lean) · [IncompatiblePrimes](../../EM/Population/IncompatiblePrimes.lean) · [AuxiliaryOverlap](../../EM/Population/AuxiliaryOverlap.lean)

**The open step is to force a common factor on the original sequence.** We can now construct a prime with a two-step path to $-1$ that fails the necessary character conditions on *every* such path. We can do this after any genuine prefix, with a prime that has never divided a candidate in that prefix. An independent resultant argument shows that **any** prime factor of the auxiliary number would suffice if it divided a candidate for arbitrarily late prefixes. Neither this occurrence statement nor infinitely many composites nor Mullin's conjecture has been proved.

Write $P_0=2$, $E_i=P_i+1$, $p_i=\operatorname{minFac}(E_i)$, $P_{i+1}=P_i p_i$. Let $C_\infty$ mean infinitely many composite $E_i$. The autonomous tower from $a$ is $A_0=a$, $A_{j+1}=f(A_j)$ with $f(x)=x(x+1)$ and $T_j(a)=A_j+1$. If $E_n,\ldots,E_{n+k-1}$ are prime then $E_{n+k}=T_k(P_n)$, including when that endpoint is composite.

## Two auxiliary numbers and the quantifiers

Define
$$
V(t)=t^{12}+3t^9+5t^6+3t^3+1,\qquad
t_n=2\prod_{i=1}^{n}E_i,\qquad W_n=V(t_n),\qquad U_n=V(P_n/3)\quad(n\ge1).
$$
In Lean the polynomial value is `IncompatiblePrimes.value (t^3)`. The two inputs serve different purposes.

* $W_n$ uses **all** the candidates through $n$ except $E_0=3$. It is coprime to every $E_i$ with $i\le n$. Indeed $V(0)=1$ and $V(t_n)\equiv1\bmod 3$. By `floor_of_overlap`,
  $$
  \big(\forall B\ \exists n\ge B\ \exists i,\quad \gcd(W_n,E_i)>1\big)
  \ \Longrightarrow\ C_\infty.
  $$
  No character condition and no selection of the common factor are required. Mullin would imply the premise since every prime divisor of $W_n$ would eventually be selected. There is no proof of the premise from $C_\infty$.
* $U_n$ uses the **selected** primes with the factor 3 removed. Earlier skipped factors need not be excluded. By `selected_window`, for every sufficiently large $n$ and **every** $i\ge n$, if $\gcd(U_n,E_i)>1$ then some $E_j$ with $n\le j\le i$ is composite. This localizes the obstruction without any assumption about the earlier history.

These two implications use EM and Mathlib alone.

## A uniform estimate for a whole finite run

The main estimate is `AuxiliaryOverlap.run_bound`. Fix an integral polynomial $F$ with $3\nmid\operatorname{lc}(F)$, positive integers $b,c$ with $3\mid b$, $3\nmid c$, and an exponent $e\ge1$. There is a threshold depending only on those data. For every start $n$ beyond that threshold, take **any** $k\ge0$ such that $E_n,\ldots,E_{n+k-1}$ are prime. If $b u_j=cP_{n+j}$ and $F(u_j)\ne0$ for $0\le j\le k$, then
$$
\left(\prod_{j=0}^{k}\gcd\bigl(|F(u_j)|,E_{n+k}\bigr)\right)^e<E_{n+k}.
$$
The endpoint has no primality assumption. A common prime is counted again each time it occurs. There is no factor depending on the length of the run in the threshold.

**Fixed distances.** Put $G_0=bX$, $G_{h+1}=G_h(G_h+c^{2^h})$, $H_h=G_h+c^{2^h}$. Then $H_h(u)=c^{2^h}T_h(a)$ whenever $bu=ca$. Modulo 3 the polynomial $H_h$ is a nonzero constant. The leading coefficient of $F$ survives, so the integer resultant of $F$ and $H_h$ is nonzero modulo 3. Lean allows an extra degree in the second argument, contributing a unit modulo 3. Evaluating the resultant identity gives a positive integer $R_h$ divisible by every common divisor of $|F(u)|$ and $T_h(a)$, uniformly in $a,u$. See `fixed`.

**Large distances.** Bound $|F(u)|^e$ by $A u^d$ for $u\ge1$. Once $a$ is large, $u\le ca$ implies $A u^d\le a^{d+1}\le a^{2^d}<T_d(a)$. With the finitely many $R_h$ this proves the single-value estimate `small_gcd` for all distances. For the product estimate, assign each index $j$ with $j+d<k$ to the distinct prime candidate $E_{n+j+d}$. This bounds the product of those gcds raised to $e$ by $P_{n+k}/P_n$. At most $d+1$ indices remain. Their contribution is bounded by a fixed constant from $R_0,\ldots,R_d$, which is at most $P_n$ for large $n$.

**Application to the actual prefix.** If the candidates strictly after $N$ through $n$ are prime, then
$$
P_{N+1}\,t_n=t_N P_{n+1}.
$$
The two products grow by the same factors on that interval. Taking $b=P_{N+1}$ and $c=t_N$, `finite_bound` gives $\gcd(|F(t_n)|,E_i)^e<E_i$ for all sufficiently large $n$ and any $i>n$ with every $E_j$ for $N<j<i$ prime, provided $F(t_n)\ne0$. In particular, on an eventual prime tail all sufficiently late $W_n$ are coprime to **every** candidate, including the earlier ones. This proves `floor_of_overlap` by contraposition. For $U_n$ take $b=3,c=1$ directly.

**Application using abc on PF1.** At a composite endpoint following at least two prime candidates, [PrimeRun.after_two](../../EM/Population/PrimeRun.lean) gives $S^5>E_{n+k}$ for all sufficiently late starts, where $S$ is the product of the primes larger than $p_{n+k}$ occurring exactly once in $E_{n+k}$. With $e=5,b=3,c=1$ the product of gcds above is smaller than $S$. Thus **some prime in $S$ divides none of the values $F(P_{n+j}/3)$ for $0\le j\le k$**. Otherwise their gcds would account for all of $S$. This is `skipped_outside` and its specialization `after_run` to $U$. The statement assumes a composite endpoint. It supplies no reason for such an endpoint to occur.

## Where the polynomial comes from

For a prime $q$, call a residue $x$ a two-step hit if $f(f(x))=-1$ in $\mathbf F_q$. The [cubic test](cubic_descent_2026-12-19.md) requires in particular
$$
\chi(x)=\chi(f(x))=\chi(3)\ne1,\qquad \chi(3)^3=1,\qquad \chi(z)=z^{(q-1)/3}
$$
when $3\mid q-1$. The last derivative must also be a square, $2f(x)+1\in(\mathbf F_q)^2$, at a prime-power endpoint of the relevant tower. `Good` asks for *some* hit satisfying the full cubic test and this last square condition. `Excluded` means prime with no such hit. Every prime satisfying the earlier `CriticalSigns.Compatible` test is good.

Put $y=t^3$ and $x=-y/(1+y)$. Clearing the denominator in $f(f(x))+1$ gives $y^4+3y^3+5y^2+3y+1=V(t)$. At every prime divisor $q$ of $V(t)$ the denominator is a unit and $x/(x+1)=(-t)^3$. Hence $\chi(x)=\chi(x+1)$. Passing would give $\chi(3)=\chi(3)^2$, impossible. The reflection $-1-x$ fails too. This proves `rejected` for one hit at every factor. Ruling out **all** hits needs another argument.

The other possible intermediate residue is $-1-f(x)$ and its derivative is $-(1+y^2)/(1+y)^2$. For even $t$ prime to 3, quadratic reciprocity gives
$$
\left(\frac{-(1+y^2)}{V(t)}\right)
=\left(\frac{V(t)}{1+y^2}\right)
=\left(\frac{-3}{1+y^2}\right)=-1.
$$
Both positive arguments are 1 modulo 4, $V(t)\equiv-3\bmod (1+y^2)$ and $1+y^2\equiv2\bmod3$. Some prime factor therefore makes the opposite derivative nonsquare. At that prime neither branch works. Taking $t$ to be twice the product of all primes up to a prescribed bound except 3 gives `supply`. Taking $t=t_n$ gives `fresh`. The proof does not prescribe $q\bmod4$, and it does not show that every prime factor is excluded.

With PF1 cubic reciprocity, `occurrence` says that if an excluded prime divides $E_i$ with $i\ge6$ and both preceding candidates prime, then $E_i$ has at least two distinct prime factors. The Jacobi sign
$$
J_{n,m}=\left(\frac{-(1+t_n^6)}{\gcd(W_n,P_m^{W_n})}\right)
$$
retains the multiplicities in $W_n$ of the prime factors already selected. Mullin implies $J_{n,m}=-1$ eventually in $m$ for each fixed $n$, by `eventually_negative`. A negative sign at some $m$ for arbitrarily late $n$ suffices for $C_\infty$ by `floor_of_negative`. The resultant criterion now permits any shared factor, including one skipped by the greedy rule.

There is also a construction using the Chinese remainder theorem and Dirichlet's theorem. For arbitrary $N,k$ and a lower bound, `after_prefix` gives a large prime $s$ such that the seed $2s$ makes the first $N$ greedy choices of the original seed 2 and its depth-two tower after those choices has $k$ distinct excluded prime factors above the bound. The seed has changed. The following two tower steps are not asserted to be greedy steps.

## What an all-prime tail would imply

Assume every $E_i$ from $N$ onward is prime, with $N\ge3$. Then for each $h>0$ there is $R_h'>0$ with
$$
\gcd(W_n,W_{n+h})\mid R_h'\quad(n\ge N).
$$
For `lag`, reduce $b=P_{N+1},c=t_N$ by their gcd. We have $c>b$ since the first discarded cofactor 139 at $E_3=1807$ more than compensates for omitting 3. Fix a prime dividing $c$ and prime to $b$. The shift $t\mapsto t(1+bt/c)$ has iterates $Y_h/S_h$ where
$$
Y_0=X,\quad S_0=1,\quad Y_{h+1}=Y_h(bY_h+cS_h),\quad S_{h+1}=cS_h^2 .
$$
For $h>0$ the polynomial $S_h^{12}V(Y_h/S_h)$ reduces to a nonzero monomial at that prime. Its resultant with $V$ is nonzero because $V$ is monic with constant term 1.

Consequently, for each fixed $L$ **every sufficiently late block of $L$ consecutive $W_n$ has distinct prime representatives**, one for each value. Take $R$ larger than the bounds for the relevant positive lags. Every integer larger than $R^{R+1}$ contains a prime power exceeding $R$, since otherwise at most $R+1$ different primes could occur, each contributing at most $R$. Two such powers in a block cannot have the same base. By `all_coprime` none of those primes ever divides any $E_i$, and each admits a rejected hit. The `block` theorem does not assert that these particular representatives are excluded on every branch.

## Recovering longer suffixes

[PeriodicSigns](../../EM/Population/PeriodicSigns.lean) extends [the two-sign argument](breakthrough_2026-12-20.md). For $a\equiv2\bmod4$ and $T_k(a)=q^b$ with $q$ prime, $q\equiv3\bmod4$ and $b$ is odd. The sign of $2A_{k-j}+1$ at $q$ equals its Jacobi symbol at the $j$-th critical numerator $C_j$ of the candidate map iterated from $1/2$. The first three are $3,13,217$.

Modulo $m$, reflected residues $x,m-1-x$ have the same image, so after $\lceil m/2\rceil$ steps every orbit is on a cycle. On the cycle we can go back $j$ steps from $T_k(a)-1$ by iterating $f$ forward $j(m!-1)$ times. The factorial serves only as a common multiple of the periods. This recovers $A_{k-j}$ modulo $C_j$ and hence the sign $s_j$. The sufficient depth bound for the last $d$ signs is $C_d+2d\le2k$. Splitting $217=7\cdot31$ gives $k\ge19$ for $d=3$.

Starting from $z_0=-1$, compute in $\mathbf F_q$
$$
z_j=\frac{s_j(4z_{j-1}+1)^{(q+1)/4}-1}{2}.
$$
By `recover_suffix` this gives $z_j=A_{k-j}\bmod q$. For a prime endpoint all inputs come from $q$ and the requested suffix length. For prime powers one needs the residues of $q^b$ at the critical moduli. With cubic reciprocity, failure of `Test` at a prime divisor of a sufficiently deep autonomous term forces a composite somewhere in the corresponding finite interval of genuine candidates (`window`).

## Verification and next target

The local EM build uses Lean 4.35.0. [The join script](join_pf1_cubic.py) was also run through stdin in the PF1 OpenAI Math checkout under Lean 4.34.1. It instantiates the cubic and abc inputs there. The joined declarations include `PF1Cubic.suffix_test`, `occurrence_of_hit`, `negative_floor`, `skipped_outside` and `after_run`. The changed-seed `after_prefix` and the second resultant and block proofs were checked locally. The printed dependencies of the checked results are `propext`, `Classical.choice` and `Quot.sound`.

The most direct target is now to find arbitrarily late $n$ with some $i\ge n$ for which $P_i\equiv-1$ modulo a prime dividing $U_n$. One may use the common divisor alone. A two-step hit elsewhere in the residue graph says nothing yet about whether the actual starting residue reaches it. Even solving this occurrence problem would give $C_\infty$. Capturing an arbitrary fixed least missing prime would still require an additional argument.
