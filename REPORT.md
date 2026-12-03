# The support of the twenty-sixth power of Dedekind’s eta function

Write
$$
\prod_{m\ge1}(1-q^m)^{26}=\sum_{n\ge0} a(n)q^n,
\qquad H(X)=\#\{0\le n\le X:a(n)\ne0\}.
$$
The leading term in $H(X)$ comes from two quadratic norm sets. Their intersection supplies the second term. The essential point is to show that cancellation between the two CM coefficients has density zero *within the intersection*.

**Theorem.** As $X\to\infty$,
$$
H(X)=\left(\frac83K_G+3K_E\right)\frac{X}{\sqrt{\log X}}
      -12K_B\frac{X}{(\log X)^{3/4}}
      +o\!\left(\frac{X}{(\log X)^{3/4}}\right),
$$
where, with $p$ prime and $\chi_D$ the primitive quadratic character of discriminant $D$,
$$
K_G=\frac1{\sqrt2}\prod_{p\equiv3\ (4)}(1-p^{-2})^{-1/2},\qquad
K_E=\frac1{\sqrt2\,3^{1/4}}\prod_{p\equiv2\ (3)}(1-p^{-2})^{-1/2},
$$
$$
K_B=\frac1{\Gamma(1/4)}
\left[\frac23 L(1,\chi_{-3})L(1,\chi_{-4})L(1,\chi_{12})
\prod_{p\equiv5,7,11\ (12)}(1-p^{-2})^{-2}\right]^{1/4}.
$$

## The two norm sets

Put $u=12n+13$. In Serre’s CM expansion of $\eta(12z)^{26}$ let $T_E=t_{1,+}$ and $T_G=t_{2,+}$ denote the normalized eigenform coefficients from $E=\mathbb Q(\sqrt{-3})$ and $G=\mathbb Q(i)$. The two signs of the Eisenstein character differ by $\chi_{-4}$ of the ideal norm. Indeed their quotient on $(x+y\sqrt{-3})$ is $(-1)^y$, with $x+y$ odd. The Gaussian quotient is $(-1)^v=\chi_{-3}(u)$ for a generator congruent to $(1-i)^v$ modulo $3$, since $N(1-i)=2$. On $u\equiv1\pmod{12}$ both twists are trivial. The expansion gives
$$
16\,308\,864\,a(n)=T_E(u)-T_G(u).
$$
Both $T$ are multiplicative on coprime arguments. [Serre, §2.7](https://doi.org/10.1017/S0017089500006194) · [Krishnamoorthy and Dalal, §§2–3](https://arxiv.org/pdf/2411.14990)

At an inert prime $p\ge5$ the coefficient at $p^{2k+1}$ vanishes and that at $p^{2k}$ equals $(-\chi_{-4}(p)p^{12})^k$. At a split prime, let $A,C$ be the two Hecke character values above $p$. The coefficient at $p^k$ is $\sum_{j=0}^k A^j C^{k-j}$. Each value is the twelfth power of a generator times a root of unity. At the prime ideal dividing $A$, reduction leaves the single nonzero term $C^k$. Thus the Gaussian support $\mathcal G$ on $u\equiv1\pmod{12}$ requires even exponents at $p\equiv7,11\pmod{12}$, and the Eisenstein support $\mathcal E$ requires even exponents at $p\equiv5,11\pmod{12}$. These conditions are sufficient as well as necessary.

Their intersection $\mathcal B$ consists of positive integers prime to $6$ with even exponents at all $p\equiv5,7,11\pmod{12}$. Such integers already lie in $1\pmod{12}$. Write $G(Y),E(Y),B(Y)$ for the counts up to $Y$ in these three sets. If $C(Y)$ counts $u\in\mathcal B$ with $u\le Y$ and $T_G(u)=T_E(u)$, then for $Y=12X+13$,
$$
H(X)=G(Y)+E(Y)-B(Y)-C(Y).
$$
The lower endpoint $u=1$ contributes zero to this identity since both normalized coefficients equal $1$.

## A valuation at 17

Fix a prime above $17$ in $EG$. It is unramified, so its valuation $v$, normalized by $v(17)=1$, takes integer values on $(EG)^\times$. On $\mathcal B$ put $V(u)=v(T_G(u))-v(T_E(u))$. It is additive on coprime arguments. Cancellation implies $V(u)=0$.

Let $p\equiv1\pmod{12}$ be prime. In each field the trace has the form $\pm(\alpha^{12}+\bar\alpha^{12})$ with $\alpha\bar\alpha=p$. For $E$ one can choose $\alpha=x+y\sqrt{-3}$ with $y$ even, so both character signs agree. In $G$, the unit factors modulo $2$ agree under conjugation and the Gaussian exponents $v$ modulo $8$ at $3$ are even and opposite under conjugation. The factors $i^{3v}$ therefore agree as well. [Krishnamoorthy and Dalal, §3](https://arxiv.org/pdf/2411.14990)

The prime $17$ is inert in $E$. In $\mathbb F_{17^2}$ the ratio $r=\alpha/\bar\alpha$ has norm one, hence $r^{18}=1$. Its twelfth power has order dividing three. Consequently $T_E(p)$ is a unit at $17$ and $V(p)\ge0$.

In $G$ the prime $17$ splits. Write $(A,C)$ for the two coordinates of $\alpha$ in $\mathcal O_G/17^a\cong(\mathbb Z/17^a)^2$, where $a\ge1$. Both coordinates are units, and conjugation interchanges them. Thus
$$
V(p)\ge a \quad\Longleftrightarrow\quad (A/C)^{12}\equiv-1\pmod{17^a}.
$$
Modulo $17$ the roots are $2,8,9,15$. At each root $12r^{11}$ is a unit, so Hensel lifting gives exactly four roots at every level.

The Gaussian ray class group of modulus $3\cdot17^a$ is the group of invertible residues modulo this modulus divided by the Gaussian units, since $G$ has class number one. The ray class prime ideal theorem gives equidistribution among these classes. The condition $N\alpha\equiv1\pmod3$ involves only the component at $3$. On the independent component at $17$, the map $(A,C)\mapsto A/C$ has equal fibers. A Gaussian unit changes this ratio by a sign at most, and conjugation inverts it, preserving the condition on its twelfth power. It therefore descends to ray classes and to conjugate pairs of degree-one prime ideals. Degree-two prime ideals of norm at most $Y$ contribute $O(\sqrt Y)$. Pairing the degree-one primes gives the relative density
$$
\frac4{\varphi(17^a)}=\frac1{4\cdot17^{a-1}}
$$
among rational primes $p\equiv1\pmod{12}$. In particular $\mathcal P=\{p\equiv1\pmod{12}:V(p)>0\}$ has prime density $1/16$, and partial summation gives $\sum_{p\in\mathcal P}1/p=\infty$. [Serre, Chebotarev density theorem](https://www.numdam.org/articles/10.1007/BF02698692/)

## The cancellation estimate

Each $u\in\mathcal B$ factors uniquely as $u=sr$, where $s$ contains the full power of each prime of exponent at least two, and $r$ is squarefree with primes $1\pmod{12}$. For fixed $s$, cancellation forces
$$
\#\{p\mid r:p\in\mathcal P\}
\;\le\;\sum_{p\mid r}V(p)=-V(s).
$$
For an upper bound we may drop $(r,s)=1$.

Let $F\subset\mathcal P$ be finite and $D\subset F$. For the pattern in which exactly the primes of $D$ divide $r$, remove their product $d=\prod_{p\in D}p$. The remaining squarefree factor is counted up to $Z/d$ with all primes in $F$ excluded. Selberg–Delange applies to its multiplicative indicator, since the deletion changes only finitely many local factors. Relative to the unrestricted squarefree split count the limiting pattern mass is
$$
\prod_{p\in D} p^{-1}\prod_{p\in F}(1+p^{-1})^{-1}.
$$
Equivalently the limiting pattern has independent inclusion probabilities $q_p=1/(p+1)$.

If $Q_F(r)=\#\{p\in F:p\mid r\}$, the indicator of at most $M$ distinguished factors is bounded by $2^M2^{-Q_F(r)}$. The limiting mean of the latter weight is
$$
2^M\prod_{p\in F}(1-q_p/2)
\le 2^M\exp\!\left(-\tfrac12\sum_{p\in F}q_p\right).
$$
The reciprocal prime sum diverges and $q_p\ge 1/(2p)$, so for each fixed $M$ the upper relative density is zero. This applies with $M=\max(0,-V(s))$ for each fixed powerful part $s$.

For the uniform summation put $\rho(Y)=Y/(1+\log Y)^{3/4}$ for $Y\ge1$. The unrestricted squarefree split count is $O(\rho(Y))$, by the positive leading constant in its Selberg–Delange estimate. For $1\le s\le Y$,
$$
\frac{\rho(Y/s)}{\rho(Y)}
=\frac1s\left(1+\frac{\log s}{1+\log(Y/s)}\right)^{3/4}
\le 3s^{-3/4}.
$$
Here $1+\log s\le3s^{1/3}$ by $\log t\le t-1$. There is no contribution for $s>Y$. Every powerful $s$ has a unique expression $d^2e^3$ with $e$ squarefree, so the sum of $s^{-3/4}$ over powerful $s$ converges by the product of the series of $d^{-3/2}$ and $e^{-9/4}$. The normalized slice for each fixed $s$ tends to zero by the finite-pattern estimate. Dominated convergence over the powerful parts now gives
$$
C(Y)=o(\rho(Y))=o\!\left(Y/(\log Y)^{3/4}\right).
$$

## The three Euler products

For either quadratic field with discriminant $D$, the unrestricted norm indicator has Dirichlet series $F_D(z)$ with local factors $(1-p^{-z})^{-1}$ at split and ramified primes, and $(1-p^{-2z})^{-1}$ at inert primes. If $p_D$ is the ramified prime, then
$$
\frac{F_D(z)^2}{\zeta(z)L(z,\chi_D)}
=(1-p_D^{-z})^{-1}\prod_{p\ \mathrm{inert}}(1-p^{-2z})^{-1}.
$$
The values $L(1,\chi_{-4})=\pi/4$, $L(1,\chi_{-3})=\pi/(3\sqrt3)$ and $\Gamma(1/2)=\sqrt\pi$ give $K_G,K_E$. Removing $2,3$ multiplies these constants by $4/9$ and $1/2$, respectively. Gaussian norms prime to $6$ lie in $1,5\pmod{12}$, Eisenstein norms in $1,7\pmod{12}$. Projection onto $1\pmod{12}$ uses $(1+\chi_{-3})/2$ in the first case and $(1+\chi_{-4})/2$ in the second. Each twist has mean-zero first prime coefficient on the four reduced residue classes. Its Selberg–Delange exponent is zero and the twisted sum is $O(Y/\log Y)$. Consequently
$$
G(Y)=\tfrac29 K_G\,Y/\sqrt{\log Y}+O(Y/\log Y),\qquad
E(Y)=\tfrac14 K_E\,Y/\sqrt{\log Y}+O(Y/\log Y).
$$

For $\mathcal B$, the local factors at $p\nmid6$ are $(1-p^{-z})^{-1}$ for $p\equiv1\pmod{12}$ and $(1-p^{-2z})^{-1}$ otherwise. Comparing the fourth power of the series $F_B$ with the four Dirichlet $L$-functions modulo $12$ gives
$$
\frac{F_B(z)^4}{\zeta(z)}
=L(z,\chi_{-3})L(z,\chi_{-4})L(z,\chi_{12})
 (1-2^{-2z})(1-3^{-2z})
 \prod_{p\equiv5,7,11\ (12)}(1-p^{-2z})^{-2}.
$$
The finite correction at $z=1$ is $2/3$. Selberg–Delange yields
$$
B(Y)=K_B\,Y/(\log Y)^{3/4}+O\!\left(Y/(\log Y)^{7/4}\right).
$$
For the analytic estimate one can use Theorem 1.2 of de la Bretèche and Tenenbaum with $r=1$, $\sigma=3/4$, and $A=4$. Every multiplicative indicator, finite deletion, and twist used here has absolute value at most one. The prime reciprocal sums are bounded by those of all primes, and the prime-power convergence in (1.11) follows from $2\sigma>1$. Away from finitely many deleted primes the first prime coefficient depends only on the residue class modulo $12$. The prime number theorem in these fixed progressions gives the mean-prime estimate in (1.2) for each such function and every fixed power of the logarithm. The principal exponents are $1/2$ for the unrestricted norm indicators, $1/4$ for the intersection and squarefree split indicators, and $0$ for the two twists. Formula (1.10) gives the leading Euler-product value divided by $\Gamma(\rho)$ for positive exponent $\rho$. When $\rho=0$ the coefficients in that expansion vanish. The remainder in (1.12) is smaller than the errors displayed above. [De la Bretèche and Tenenbaum, Theorem 1.2 and (1.10)](https://arxiv.org/pdf/2010.12929#page=3)

Substitution in the exact support count gives the theorem. Replacing $Y=12X+13$ by $12X$ and $\log Y$ by $\log X$ costs $O(X/(\log X)^{3/2})$.

## Lean verification

[The main theorem](Eta26Support.lean) uses the actual integer coefficient of the eta product, with cutoff stability. It proves the support count and derives the cancellation error through the valuation identity, finite-pattern sieve, and summable bound over powerful factors. Lean also verifies the Gaussian root count and residue frequencies at every power of $17$, the relative prime count implication for reciprocal divergence, the norm support intersection and local Euler factors, and the change of index from $Y$ to $12X+13$.

The CM coefficient and support identities, their local valuation comparison, ray-class prime equidistribution, and the Selberg–Delange estimates for the specified norm and deletion counts are explicit inputs to the Lean theorem. The preceding proof gives the applications of these classical results.
