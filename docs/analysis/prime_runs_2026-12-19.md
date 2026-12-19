# The first composite after a prime run

19 December 2026 · [Joint radical estimates](joint_radical_2026-12-19.md) · [Lean proof](../../EM/Population/PrimeRun.lean) · [PF1 check](join_pf1_tower.py)

Write $P_i=\mathrm{prod}(i)$, $E_i=P_i+1$ and $p_i=\mathrm{seq}(i+1)$.
A run of length $k$ at $n$ means that $E_n,\ldots,E_{n+k-1}$ are prime.
Put $m=E_{n+k}$, $p=p_{n+k}$ and
$$
 S(m)=\prod_{r\parallel m}r,\qquad U(m)=\prod_{r\parallel m,\ r>p}r
$$
with products over primes. Thus $U$ measures simple prime factors skipped at that step. They could still be selected later.

**For every fixed $0\le t<1/4$, every sufficiently late composite following two prime steps has $U(m)>m^t$. After three prime steps it has $U(m)\ge\sqrt m$.** In particular, after two prime steps the discarded cofactor $m/p$ of a sufficiently late composite cannot be a perfect power of any exponent $\ge2$. This works at arbitrary selections, including those above the head.

More generally, for fixed $k\ge1$, $d=2^k$ and fixed $\epsilon>0$, all sufficiently late such runs satisfy
$$
 \operatorname{rad}(m)>m^{1-1/d-\epsilon},\qquad
 S(m)>m^{1-2/d-\epsilon},\qquad
 r^2\mid m\ \Longrightarrow\ r<m^{1/d+\epsilon}\quad(r\text{ prime}).
$$
Here the target $m$ may itself be prime. The Lean statements use logs, with nonnegative exponents for the lower bounds. Negative exponents give trivial lower bounds. No threshold uniform in $k$ is claimed. In particular any prime selected above the last bound has valuation exactly one. This leaves the parity at small selections open.

## Why reduce to two values?

The [joint inequality](joint_radical_2026-12-19.md) allows an exceptional polynomial. During a prime step $z_i=-P_i$ satisfies $z_{i+1}=z_i-z_i^2$. The full set of consecutive tuples on prime runs could lie in that exception. The argument here uses the ordinary [abc inequality on PF1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/ABC/Main.lean) and a polynomial in a single variable. It gives individual bounds for every sufficiently late run.

### Integral marks

[TowerMarks.lean](../../EM/Population/TowerMarks.lean) constructs monic polynomials $f_0=X$ and $f_{j+1}=H_{c_j}\circ f_j$, where
$$
 c_0=1,\qquad c_{j+1}=2c_j^2,\qquad H_c=(X-c)^2+3c^2.
$$
Since $E_{i+1}=E_i^2-E_i+1$ on a prime step, $f_k(2E_n)=2c_k E_{n+k}$ under the run hypothesis. This scaling makes each critical point and its image integral.

For a fixed target polynomial $f$, track a monic $g$, a finite set $T$ of integer marks, and a monic auxiliary polynomial $q$. Require
$$
 \deg f+\deg q+\deg g\le |T|\deg g+1,
 \qquad \ell\mid g(x)-s,\ s\in T\ \Longrightarrow\ \ell\mid f(x)q(x)
$$
for primes $\ell$ and integers $x$. To add a mark $s$ multiply $q$ by $g-s$ if necessary.

For postcomposition by a monic $H$ take $T'=H(T)$. Suppose $(X-s)^{w_s}$ divides $H-H(s)$ and $\sum_{s\in T}w_s\ge |T|+\deg H-1$. Form
$$
 Q=\frac{\prod_{y\in T'}(H-y)}{\prod_{s\in T}(X-s)^{w_s}}.
$$
The denominator divides the numerator over the rationals by coprimality, then over the integers by monicity. Replacing $g$ by $H\circ g$ and $q$ by $q\,(Q\circ g)$ preserves both conditions. This is the degree calculation in `Tracks.lift`.

Start with $f=1$, $g=X$, no marks, $q=1$. At step $j$ insert $c_j$ and postcompose by $H_{c_j}$, giving the mark $c_j$ multiplicity two. The image marks are all positive. At the end insert zero and charge this mark to the new target $f=f_k=g$, leaving $q$ unchanged.

Whenever three marks $a<b<c$ remain, use
$$
 H=(X-a)^{b-a}(X-c)^{c-b}.
$$
The endpoints map to zero and the middle mark maps to a nonzero value with $H'(b)=0$. Use multiplicities $b-a,2,c-b$ there and one elsewhere. Each reduction leaves at least two marks and decreases their number. At two marks $a<b$ we have $\deg f+\deg q\le\deg g+1$.

### Applying abc

[TowerRadical.lean](../../EM/Population/TowerRadical.lean) first gives a fixed-gap form. For $X=Y+A$ with $A>0$ fixed and $Y>0$, divide by $\gcd(Y,A)$ and apply abc. If $R>0$ contains all prime factors of $XY$ then for $\eta>0$
$$
 (1-\eta)\log X \le \log R+O_{A,\eta}(1).
$$
Apply it to $X=g(x)-a$, $Y=g(x)-b$, $R=\operatorname{rad}(f(x))q(x)$ at large positive integers. Since all three polynomials are monic, this gives a lower bound for $\log\operatorname{rad}(f(x))$ with coefficient $(1-\eta)\deg g-\deg q\ge\deg f-1-\eta\deg g$ on $\log x$. For each fixed polynomial choose $\eta$ small enough and absorb any fixed additive loss. This also pays for removing $2c_k$ in the scaled evaluation.

### Removing the selected prime

Use $\operatorname{rad}(m)^2\le m S(m)$. For any repeated prime $r$, $r^2 S(m)\le m$, proving the bound on $r$. Also $S(m)\le p U(m)$. If $m$ is squarefree composite then $U(m)=m/p\ge\sqrt m$. Otherwise $p\le r$ gives $S(m)^3\le m U(m)^2$. Substituting the simple-part bound for $k=2,3$ gives the claims.

## Remaining gap

If the prime steps eventually continue forever, then $S(m)=m$ and the composite conclusions have no instances. In the other direction, the estimates do not force prime steps to occur, let alone consecutive ones. Even a large product of skipped simple primes gives no reason for a prescribed missing prime $q$ to divide $P_i+1$. The argument establishes neither infinitely many composites nor Mullin's conjecture.

## Verification

EM uses Lean 4.35.0 and states `TowerMarks.ABC` as a hypothesis. The script concatenates the relevant declarations and discharges that hypothesis with `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` in the OpenAI checkout on PF1 (Lean 4.34.1). From the repository root run

```sh
lake build EM
python3 tools/check_axioms.py
python3 docs/analysis/join_pf1_tower.py | ssh 10.20.0.167 \
  'cd /data/lean/openai-math/lean && ~/.elan/bin/lake env lean --stdin'
```

The joint check reported only `propext`, `Classical.choice` and `Quot.sound` for `PF1Tower.input`, `simple_part`, `after_two`, `after_three`, `repeated_small` and `no_power_cofactor`. Lake warned of local modifications to dependency checkouts on PF1. This used its existing compiled library without editing sources or doing a clean rebuild.
