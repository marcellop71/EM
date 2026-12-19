# How soon can a skipped prime return?

19 December 2026 · [FirstReturn](../../EM/Population/FirstReturn.lean) · [ReflectedDepth](../../EM/Population/ReflectedDepth.lean) · [TwoStepOverlap](../../EM/Population/TwoStepOverlap.lean) · [ThreeStepOverlap](../../EM/Population/ThreeStepOverlap.lean)

**A semiprime between two prime steps is coprime to the candidate two stages later.** Suppose $E_{i-1}$ is prime, $E_i=pr$ for primes $p<r$ and $E_{i+1}$ is prime. Then $\gcd(E_i,E_{i+2})=1$ by **ReflectedDepth.semiprime_coprime**. The proof uses Fibonacci descent and the presence of 53 in the original sequence. There are also bounds across two or three actual greedy steps with no primality pattern assumed. All results in this note are unconditional in EM and Mathlib.

Use $P_0=2$, $E_i=P_i+1$, $p_i=\operatorname{minFac}(E_i)$, $P_{i+1}=P_i p_i$. A return means divisibility of a later candidate. Capture at that stage would additionally require minimality. The adjacent candidate $E_{i+1}$ is coprime to $E_i$.

## What holds on the actual orbit

For any $i$ and any common divisor $D$ write $E_i=AD$. The following bounds hold even with composite intervening candidates.

| Return | Restriction | In particular for $E_i=pr$, $p=p_i$, $D=r$ |
|---|---|---|
| $D\mid E_{i+2}$ | $D^2<p_i^2 E_i$, $D^4<E_i^3$, $D^7<E_{i+2}^3$ | $r<p^3$ |
| $D\mid E_{i+3}$ | $D\le16A^{14}$, hence $D^{15}\le16E_i^{14}$ | $r\le16p^{14}$ |

### Two steps

Put $a=P_i$, $p=p_i$, $s=p_{i+1}$ and $st=E_{i+1}=ap+1$. Then $a=-1$ and $ps=1$ modulo $D$. Multiplying the cofactor identity by $p$ gives the second of the constraints
$$
D\mid ps-1,\qquad D\mid t+p(p-1).
$$
Since $p,s,D$ are odd, $2D<ps$. Also $pD\mid E_i$ because $p$ cannot return. Hence $2D\le E_i$. We get
$$
2D^2\le 2Dt+2Dp(p-1)<2p^2E_i
$$
using $2Dt<pst=p(ap+1)<p^2E_i$. Multiply $D^2<p^2E_i$ by $D^2$ and use $pD\le E_i$. Finally $DE_i\le E_{i+2}$ by $2D<ps$, giving the seventh-power bound. See **TwoStepOverlap.bounds**.

### Three steps

In this paragraph $t=p_{i+2}$ is the third multiplier. Write $a=P_i$, $p=p_i$, $s=p_{i+1}$. A return gives
$$
pst=1+DL,\qquad s\mid pA+(p-1)L.
$$
Indeed $pAD=p(a+1)\equiv p-1\bmod s$ and $DL\equiv-1\bmod s$. Again $pD\mid E_i$, so $p\le A$. Each multiplier takes the entire candidate or is at most its square root. **ThreeStepOverlap.quotient** handles the following four cases.

1. If both intervening candidates are composite, $s^2\le A^2D$ and $t^2\le A^2Ds$. For $s\le2A^2$ use $D<pst$ to get $D\le A^4s^3\le8A^{10}$. Otherwise the divisibility by $s$ gives $s\le2AL$, so $D\le2A^2t$. Squaring and cancelling gives $D\le4A^6s$. Repeat with $s^2\le A^2D$ to obtain $D\le16A^{14}$.
2. If only the last intervening candidate is prime, $t=aps+1$. Then $DV=(ps)^2-ps+1$ for an integer $V\le A^4$. Reducing modulo $s$ gives $pA\equiv(p-1)V$. If $s>A^5$, the two representatives are equal as integers, impossible since the first is odd and the second even. Hence $D\le(ps)^2\le A^{12}$.
3. If only the first intervening candidate is prime, $s=ap+1$ and $DH=p(p-1)t+1$ with $H\le A^4$. Here $t\mid s^2-s+1$ and $Hs\equiv z=pA-(p-1)H\bmod t$. Thus $t$ divides the positive integer $z^2-zH+H^2\le3A^{10}$, giving $D\le3A^{12}$.
4. If both are prime, $D$ divides $B(B+1)+1$ where $B=p(p-1)$. This is at most $A^4$.

## Reflection at a source following a prime step

Let $T_0(x)=x$, $T_{j+1}(x)=T_j(x)^2-T_j(x)+1$ and $T=T_k(E_{i+1})$ at depth $k>0$. By [reflection](tower_returns_2026-12-19.md), for $p=p_i$,
$$
\gcd(E_i,T)=\gcd(E_i,T_k(p)).
$$
The actual orbit agrees through $T$ if $E_{i+1},\ldots,E_{i+k}$ are prime. The terminal candidate may be composite. We also prove statements about $T$ independently of this agreement.

### Why the semiprime case fails at depth one

The common divisor at depth one divides $B=p^2-p+1<p^2$. Every prime factor of $E_i$ is at least $p$, so the gcd is 1 or a single prime $r>p$ to the first power (**FirstReturn.overlap_cases**).

Now let $E_{i-1}$ be prime and put $m=P_{i-1}$. Then $E_i=m^2+m+1$. Subtraction of the two quadratics shows that any returning prime satisfies
$$
r\mid (m+p)(m+1-p).
$$
If $E_i=pr$, we have $p\le m<r$. Thus $0<m+1-p<r$ and $0<m+p<2r$, forcing $r=m+p$. Write $m=2v$, $p=2u+1$. The equation $p(m+p)=m^2+m+1$ becomes
$$
u(u+v+1)=v^2.
$$
For $uw=v^2$ and $w=u+v\pm1$, the descent
$$
(u,v,w)\longmapsto(w+u-2v,\ v-u,\ u)
$$
preserves the geometric progression and switches the sign. For $v>0$ the entries remain nonnegative, the third stays positive and the middle decreases. The base is $(0,0,1)$. Reversing gives $(F_j^2,F_jF_{j+1},F_{j+1}^2)$ for consecutive Fibonacci numbers (**fib_triple**).

Since $m\equiv2\bmod4$, both Fibonacci numbers are odd. Their indices are prime to 3 because $F_3=2$. Strong divisibility of the Fibonacci sequence gives
$$
\gcd(m/2,F_{3^e})=1\quad\text{for all }e\ge0.
$$
But $53\mid F_{27}$ and $53=\mathrm{seq}(5)$ divides $m/2$ once $i-1\ge5$. The shorter prefix uses the existing identities for its first selections. Thus a depth-one return requires $E_i=prc$ with $c\ge p$ (**third_factor**). Repetitions are allowed in $c$.

### Size at depth one

In the first root case take $U=m+p$ and the form $U^2+UB+B^2$. In the second take $U=m+1-p$ and $U^2-UB+B^2$. Each applicable form is positive and divisible by $r^2$. It also vanishes modulo $p$ because $B\equiv1$ and $m^2+m+1\equiv0$. Consequently
$$
pr^2\le(m+p)^2+(m+p)B+B^2.
$$
Since $B\ge4$, this gives $pr^2+4p\le(m+p^2+1)^2$. If $p^2\le m$, use $r<p^2$ to get $r^3\le4p(m^2+m)$. Otherwise $r^2+4\le4p^3$ and $p^2r\le E_i$ by the third factor, giving the same conclusion. Thus $r^3\le4P_{i+1}$ and $r^6<16T$.

### Delay and size at later depths

For $E_i=pr$ following a prime step, **ReflectedDepth.semiprime_delay** proves that any return must satisfy
$$
\boxed{k\ge2,\qquad r<(p^2-1)^{2^{k-2}}.}
$$
In particular depth two requires $r<p^2-1$. The direct divisibility test at that depth alone would allow $r$ almost as large as $p^4$.

To see the gain, put $b=2^{k-2}$, $X=p^2-1$, $y=T_{k-1}(p)\le B^b$. Assume $r\ge X^b$. Both $y$ and $m$ are smaller than $r$. The two roots now give either $y=m+1$ or $r=m+y$. The former is impossible since $p\mid y-1$ and $p\nmid m$. For $b=1$ the latter would give $v^2=u(v+2u^2+2u+1)$ with $v$ odd, impossible modulo 2. For $b\ge2$, $Xy\le Br$ implies $Xm\ge(p-2)r$. With $p\ge5$ and $r\ge X^2$ this gives $m^2\ge pr$, impossible.

Two general bounds follow, with $G=\gcd(E_i,T)$.

* **whole_gcd** gives $G^{2^k+2}<T$ for any source. If $G>1$ then $G\ge p$, $pG\le E_i$ and $G\le B^{2^{k-1}}$. Hence $GB\le P_{i+1}$.
* **later** gives $r^{2^k+4}<T$ for each common prime $r$ at $k\ge2$ if $E_{i-1}$ is prime. It suffices to prove $r^{b+1}\le P_{i+1}^b$. When $r\le2m$, use $r^2\le P_{i+1}$. In the semiprime case use $r<X^b$ and $rX\le P_{i+1}$. Otherwise $p^2r\le E_i$. For $r>2m$ the root alternatives imply $r\le2y\le(2X)^b$, and $2rX\le P_{i+1}$. The theorem **on_run** transfers this and the depth-one bound to actual returns.

## Consequence for strategy

These are upper bounds on overlap. They allow every gcd to equal 1 on a prime tail. A proof based on the last hypothetical composite must allow delayed returns and must also address the possibility that its skipped factors never return. A separate source of new proper factors could still give the [one extra prime needed for the count](tower_returns_2026-12-19.md).

The part of the proof that also works outside prime runs is the simultaneous use of a return quotient and the intervening cofactor. At distance four there are three intervening choices. The three-step proof uses two square-root bounds to control the return quotient. Simply inserting a third such bound can leave a positive power of $D$ on the wrong side of the estimate. A useful next test is to use the extra divisibility at the middle selection before bounding the sizes.
