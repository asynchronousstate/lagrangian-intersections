# How many Lagrangian intersections can a small Hamiltonian perturbation create?

**@asynchronousstate · 15 December 2026 · Research note prepared with OpenAI Codex**  
[Question on MathOverflow](https://mathoverflow.net/questions/279991/excessive-lagrangian-intersection) · Left to Solve mo-279991

**The subgroup question has a negative answer in general.** On the equator of the two-sphere, two Hamiltonian diffeomorphisms can each give four transverse intersections while their product gives two. In this example two is the Floer rank. All three counts are transverse, so no choice of multiplicity at degenerate intersections can repair closure.

There is a more general phenomenon. Fix any finite lower bound on the number of crossings. Every Hamiltonian diffeomorphism is a product of two maps meeting the bound transversely. In fact one can perturb the factors of **any prescribed factorization** by arbitrarily little in Hofer distance and leave the product unchanged. The proof gives exact criteria for approximation in three topologies, simultaneously for any finite list of pairs.

## 1. The approximation theorem

Let $(X^{2m},\omega)$ be a connected smooth symplectic manifold without boundary, with $m\ge1$. Write $G=\operatorname{Ham}_c(X,\omega)$ for compactly supported Hamiltonian diffeomorphisms, with products composed from right to left. All Lagrangians below are smooth, compact, embedded, nonempty and without boundary. No Floer or monotonicity hypothesis is needed for the geometric results.

Fix finitely many pairs $(A_i,B_i)$ of Lagrangians and positive integers $N_i$. Define three subsets of $G$ for each pair.

- $U_i$ consists of $g$ such that $gA_i$ is transverse to $B_i$ and their intersection has at least $N_i$ points.
- $I_i$ consists of $g$ such that $gA_i\cap B_i\ne\varnothing$.
- $D_i$ consists of $g$ for which there is at least one nontransverse intersection of $gA_i$ and $B_i$.

Write $U=\bigcap_i U_i$. Use a fixed smooth Riemannian metric to measure uniform displacement. The $C^0$ and $C^1$ assertions hold with control of both maps and inverses. The perturbations for any fixed $g$ can be supported in one compact set.

**Theorem 1.** The relative closures in $G$ are

$$
\begin{aligned}
\overline U^{\,\mathrm{Hofer}} &= G,\\
\overline U^{\,C^0} &= \bigcap_i I_i,\\
\overline U^{\,C^1} &= \bigcap_i (U_i\cup D_i).
\end{aligned}
$$

Both the second and third conclusions still hold if Hofer convergence is required at the same time.

For a single pair, a tangency of any order suffices in the last line. Even if a transverse pair has too few intersections, it can be approximated in the uniform topology provided there is at least one intersection. For disjoint compact pairs, only the first conclusion applies.

### Small Hamiltonian moves

Use the convention $\iota_{X_H}\omega=dH$. A flow of a compactly supported time-dependent Hamiltonian has Hofer norm at most $\int_0^1(\max H_t-\min H_t)\,dt$. We use subadditivity and bi-invariance of Hofer distance.

**Lemma 1.** Given a finite set $S\subset X$, two points $x,y\notin S$ and $\eta>0$, some $h\in G$ fixes $S$ pointwise, carries $x$ to $y$ and has Hofer norm less than $\eta$. If $x,y$ belong to a connected open set $V$, the support can lie in $V$.

Choose a smooth path $\gamma$ from $x$ to $y$ inside $V\setminus S$, taking $V=X$ when unrestricted. Removing a finite set leaves this open manifold path connected since its dimension is at least two. Take a path constant near the ends. For a smooth cutoff $\chi$ equal to one near zero and zero for arguments at least one, set

$$
H_t(\exp_{\gamma(t)} v)
=\chi(|v|^2/r^2)\,\omega_{\gamma(t)}(\dot\gamma(t),v).
$$

Compactness of the path supplies a uniform radius for these time-dependent normal coordinate balls, with compact closure in $V\setminus S$. Extend by zero. At the center the differential is $\omega(\dot\gamma(t),\cdot)$, so the trajectory of $x$ is exactly $\gamma(t)$. The oscillation is bounded by $C r$ with $C$ independent of small $r$. Shrink $r$ to obtain the asserted norm. This also proves the assertion for arbitrarily close but distinct prescribed points.

**Lemma 2.** Let $(K_i,B_i)$ be finitely many pairs as above and let $S$ be finite. There is an arbitrarily $C^\infty$-small and Hofer-small $k\in G$ fixing $S$ pointwise such that all $kK_i$ are transverse to their corresponding $B_i$.

First handle every $p\in S$ using disjoint Darboux balls. Consider **all** pairs incident at $p$. A small common scalar unitary rotation $e^{\mathrm i\theta}$ can make every incoming plane transverse to its corresponding target. To see this, for each pair use a unitary change of coordinates carrying the target to the horizontal plane. This commutes with the rotation. Write a real basis of the incoming plane as columns of $\binom{A}{B}$. The vertical determinant after rotation is
$\cos^m\theta\det(B+\tan(\theta)A)$. The polynomial $\det(B+tA)$ is nonzero at $t=\mathrm i$, since
$(B+\mathrm iA)^*(B+\mathrm iA)=B^TB+A^TA$ is positive definite by the Lagrangian condition and the basis property. There are only finitely many bad slopes. A cutoff quadratic Hamiltonian gives the chosen rotation at the center, fixes the center, and tends smoothly to zero with the angle. A pair missing the point still misses it because the map is injective and fixes the point.

Relabel the rotated sources $K_i$. Choose relatively open neighborhoods $W_i$ of $K_i\cap S$ in $K_i$ whose compact closures lie in the locus where the inclusion is transverse to $B_i$. Points outside $B_i$ are included in this locus. On the compact union of the $K_i\setminus W_i$ choose finitely many smooth compactly supported Hamiltonians $H_j$ away from $S$ whose vector fields span each ambient tangent space there. Cutoff linear functions in local coordinates and a finite subcover suffice.

Let $\Phi_t$ be the time-one map of $\sum_j t_jH_j$. At $t=0$ the parameter derivative of $(t,z)\mapsto\Phi_t(z)$ includes all $X_{H_j}(z)$, so this evaluation on each $K_i$ is a submersion on the indicated remainder for small $t$. On $\overline W_i$ transversality to $B_i$ persists by the derivative in $z$ and compactness. Thus the evaluation is transverse everywhere after shrinking the parameter ball. Apply Sard's theorem to the projection of each inverse image of $B_i$ to the parameter ball. A common regular value exists arbitrarily close to zero because the list is finite. Its time-one map fixes $S$ and gives global transversality, with arbitrarily small smooth displacement and Hofer cost. Composing with the rotations proves the lemma.

### Hofer and uniform approximation

Fix $g\in G$ and put $K_i=gA_i$. For each $i$ choose $N_i$ source points on $K_i$ and $N_i$ targets on $B_i$. All these points can be chosen mutually distinct, even when some of the Lagrangians coincide, by positive dimension. Pair each source with one target. Apply Lemma 1 successively while fixing the other source and target points. Split the norm budget among the moves. A common multiplier $h$ now gives at least $N_i$ distinct marked intersections for each $hK_i,B_i$. Lemma 2 fixes their union and ensures all intersections are transverse. This proves the Hofer assertion, with no incidence assumption.

For uniform approximation assume $g\in\bigcap_i I_i$. Choose a point of incidence per pair and disjoint arbitrarily small open balls about the distinct chosen centers, sharing a ball when centers agree. Place all marks for each pair inside its ball. Make each move in its own ball by Lemma 1. The composite and its inverse displace points by at most the maximum ball diameter. Lemma 2 costs arbitrarily little additional uniform displacement. Composition with the fixed $g$ preserves convergence on the common compact region. Conversely, disjoint compact sets have positive separation, so any pair missing an intersection remains disjoint under sufficiently small uniform perturbations. This gives the second equality.

### Approximation with first derivatives controlled

A transverse pair of compact Lagrangians has locally constant intersection count in the $C^1$ topology. Indeed the implicit function theorem gives one nearby crossing at each old crossing, and compactness excludes any others. This proves the necessary inclusion and lets us protect every pair already in $U_i$ by taking all remaining changes sufficiently small.

For every remaining pair choose a nontransverse point. Keep track of the finite set of chosen centers, which need not be distinct across pairs. We describe a local operation for one current pair $(K,B)$ at its chosen point $p$. The support may avoid every other distinct center and every previously created marked point. It can even avoid $p$ itself.

Choose local cotangent coordinates centered at $p$ in which $B$ is the zero section and $K$ is the graph of $dS$ for a smooth function on a base ball. One can take a Lagrangian complement transverse to both tangent planes and apply the local graph construction of [Offen, Lemma 2.9](https://arxiv.org/pdf/1811.10165#page=14). The local section is exact on a ball. Then $dS(0)=0$ and $D^2S(0)$ has a unit kernel vector $v$ because the intersection is nontransverse.

Take $N$ distinct points $q_j=t_jv$ on this ray tending to zero, for example $t_j=2^{-j}r$, $1\le j\le N$, with $r$ small. Then $|dS(q_j)|=o(t_j)$. In disjoint balls of radius $\rho_j=t_j/8$ add to $S$ the functions

$$
P_j(q)=\psi((q-q_j)/\rho_j)
\left[-dS(q_j)(q-q_j)+\tfrac{\lambda_j}{2}|q-q_j|^2\right],
$$

where $\psi$ is supported in the unit ball and one near zero. Choose $\lambda_j$ as small as desired avoiding the finitely many negatives of eigenvalues of $D^2S(q_j)$. Now $q_j$ is a nondegenerate critical point of $S+\sum_j P_j$. The $C^2$ norm of each bump is bounded by $C(|dS(q_j)|/\rho_j+|\lambda_j|)$ for $\rho_j\le1$, so the sum can be made arbitrarily $C^2$-small.

For $\omega=\sum dq_k\wedge dp_k$, the Hamiltonian $-\sum_j P_j(q)$ with a fixed fiber cutoff equal to one near the relevant graphs realizes this change of graph by vertical translation. Take the base small enough that the full short trajectories stay in that region. Its $C^2$ norm tends to zero, so its time-one map and inverse tend to the identity in $C^1$ by the flow variational equation. The Hofer cost tends to zero as well. Its support misses the center, even for a shared center.

Repeat for the finite list, avoiding all previously produced marked points by shrinking the next chart. Thus later operations preserve earlier crossings, and a shared tangency remains available until used. Finally apply Lemma 2 with all created marks fixed. This gives a single arbitrarily $C^1$-small, Hofer-small correction and proves Theorem 1. $\square$

## 2. Fixed products with two large intersection counts

Fix $L$ as above and let $E_N$ be the transverse locus with $\#(L\cap gL)\ge N$.

**Theorem 2.** Given $a,b\in G$, $N\ge1$ and $\varepsilon>0$, there is $\delta$ of Hofer norm less than $\varepsilon$ for which

$$
u=a\delta^{-1}\in E_N,\qquad v=\delta b\in E_N,\qquad uv=ab.
$$

In particular $E_NE_N=G$. Both factors can be chosen within Hofer distance $\varepsilon$ of the prescribed factors. They can also be chosen arbitrarily $C^0$-close precisely when $aL$ and $bL$ each meet $L$. They can be chosen arbitrarily $C^1$-close precisely when each initial factor belongs to $E_N$ or has a nontransverse intersection.

**Proof.** Apply Theorem 1 at the identity with the two pairs $(a^{-1}L,L)$ and $(bL,L)$. The resulting maps $\delta a^{-1}$ and $\delta b$ lie in $E_N$. Inversion preserves transversality and the count because $f^{-1}$ identifies $fL\cap L$ with $L\cap f^{-1}L$. Invert the first map and multiply. Bi-invariance of Hofer distance gives both distance estimates. The other sufficient conditions follow from the corresponding closures, using continuity of multiplication by fixed maps and inversion. Necessity follows from the single-pair closures applied to each factor. $\square$

**Why finiteness matters.** On the round two-sphere take $L$ the equator and $N=3$. Take a countable $C^1$-dense subset $F$ of $G$ on the sphere. Such a subset exists since $C^1(S^2,S^2)$ is second countable, as one sees by recording maps and first derivatives in finitely many charts in spaces of continuous functions on compact metric sets. A quarter turn $\rho$ about a horizontal axis takes $L$ to a meridian. This is a Hamiltonian rotation, generated up to sign and speed by a coordinate function. It has a $C^1$ neighborhood with exactly two transverse crossings. Every $\delta F$ meets that neighborhood. Thus no common left multiplier sends the countable list into $E_3$.

**Subgroup consequence.** Fix a finite threshold $b_0$ and any subset $E\subset G$ agreeing, on transverse maps, with the condition $\#(L\cap gL)>b_0$. Since $E_{b_0+1}\subset E$, Theorem 2 gives $EE=G$. Thus $E$ is closed under multiplication if and only if $E=G$, and this is also equivalent to being a subgroup. One transverse map at or below the threshold rules out closure under every extension to nontransverse maps. We do not assume a Floer lower bound is always attained.

## 3. A direct counterexample on the equator

Use the standard sphere model of $\mathbb{C}P^1$, scaled to unit spherical area density, with equator $L$. The two hemispheres have equal area and Maslov index two, giving the standard monotone equator. Its self-Floer cohomology over $\mathbb F_2$ has dimension two, as recorded in [Jack Smith, p. 38](https://arxiv.org/pdf/1510.08031#page=38). The quarter turn above attains this threshold, so Theorem 2 already implies failure of closure.

Here is a direct proof on the round sphere, using rotations with latitude-dependent speed. Write a point as $(x,y,z)$ with $x^2+y^2+z^2=1$ and take $L=\{z=0\}$ on that sphere. With the outward area form $\omega_p(u,w)=p\cdot(u\times w)$, put

$$
H_{a,b}(x,y,z)=a x^2/2+b x,\qquad k(x)=ax+b.
$$

The smooth vector field $X=(0,-k(x)z,k(x)y)$ is tangent to the sphere, and the triple product gives $\omega_p(X,w)=k(x)w_x=dH_{a,b}(w)$ for every tangent vector $w$. Thus the flow fixes $x$ and rotates the $(y,z)$ plane by $t\,k(x)$. These maps preserve the sphere, have inverse given by time $-t$ and are globally smooth even at $x=\pm1$. Write $F_{a,b}$ for the time-one map. Their composition adds the two parameters because the rotation axis is fixed and each trajectory preserves $x$.

On the equator, the output height of $(x,y,0)$ is $y\sin(k(x))$. Choose $f=F_{1,0}$ and $g=F_{-1,1/4}$. The three arguments of the sine have absolute value at most $5/4<\pi$, so the height vanishes exactly where $y\,k(x)=0$.

| Map | Rotation angle $k(x)$ | Zeros on $x^2+y^2=1$ | Count |
|---|---|---|---:|
| $f$ | $x$ | $y=0$ or $x=0$ | 4 |
| $g$ | $1/4-x$ | $y=0$ or $x=1/4$ | 4 |
| $gf$ | $1/4$ | $y=0$ | 2 |

Parametrize the equator with velocity $(-y,x,0)$. The height derivative is $x\sin(k(x))-a y^2\cos(k(x))$. At the endpoints $y=0$ the first term is nonzero and at an interior root of $k$ the second is nonzero. This verifies transversality directly. Each preimage gives a different intersection point by invertibility. These counts prove failure of closure. Scaling both Hamiltonians by the same factor in $(0,1]$ preserves every count, so both excessive maps can be arbitrarily smoothly close to the identity.

## 4. What the Floer criterion characterizes

Fix a coefficient field and auxiliary data for which the full transverse intersection complex $C_g$ has one generator per geometric point, differential $d_g$ squaring to zero, and homology of fixed finite total dimension $b_0=\dim HF(L,L)$. These are hypotheses. For background on a setting where such a complex is available see [Cornea, §2.2](https://dms.umontreal.ca/~cornea/CobSurv.pdf#page=4).

By rank-nullity, $\dim C_g=\dim\ker d_g+\dim\operatorname{im}d_g$. The homology is $\ker d_g/\operatorname{im}d_g$. Hence

$$
\#(L\cap gL)=b_0+2\operatorname{rank}d_g.
$$

Thus excess for a transverse map is equivalent to a nonzero differential on this particular geometric complex. This test uses the differential after cancellations in the strip counts. A single strip or an arbitrary quasi-isomorphic complex does not suffice. The theorem also implies that the differential ranks are unbounded on every Hofer ball under these assumptions.

The original question does not specify a nontransverse multiplicity rule. Even at the identity, arbitrarily small smooth perturbations of this equator give different transverse counts. The characterization here concerns transverse maps, and the subgroup obstruction holds for every extension preserving that test. It does not select unique multiplicities for singular intersections.

## 5. Relation to earlier work and verification

[Dimitroglou Rizell and Evans, Definition 1.1 and Questions 1.2](https://sigma-journal.com/2024/109/sigma24-109.pdf#page=1) study surplus relative to a geometric minimum and discuss using a Floer lower bound. Their questions include simultaneous *removal* of surplus. The present results concern producing arbitrarily many crossings for finite lists and controlling the product of the factors.

Finite transitivity of Hamiltonian diffeomorphisms appears in [Michor and Vizman, case (3)](https://arxiv.org/pdf/dg-ga/9406005#page=1). [Usher, Theorem 1.6](https://arxiv.org/pdf/1201.2926#page=3) covers the Hofer weightlessness of finite sets. [Çineli, Ginzburg and Gürel, §5.2](https://arxiv.org/pdf/2111.03983#page=25) use families of nearby Lagrangians with submersive evaluation. [Catalan and Tahzibi, pp. 15–16](https://arxiv.org/pdf/1011.2441#page=15) create many homoclinic crossings near a tangency in a dynamical setting. These are relevant precedents for the methods. No priority claim is made for those ingredients or for the rank identity.

The accompanying [Excess.lean](Excess.lean) proves a finite simultaneous group-action result from point motion and relative regularization, the factorization and obstruction under those hypotheses, and the rank calculation for an actual quotient vector space. [Shears.lean](Shears.lean) proves the cylinder velocity, angular derivative, composition, exact real-circle counts and resulting failure of closure for the two-parameter shear model. Its Sphere section also proves the global Hamiltonian flow conditions and the exact transverse counts on the round sphere in §3, using explicit Cartesian definitions. The general smooth perturbation arguments in §1 and the imported self-Floer computation remain outside Lean. This note is a research draft. It has not undergone independent journal or Left to Solve review.
