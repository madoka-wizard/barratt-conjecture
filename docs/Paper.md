# The argument in the draft

For the Lean proof and its cohomological obstruction, see the [proof map](Proof.md).

The [draft](../paper/barratt-conjecture.pdf) constructs a class
$x \in \pi_{102}(X)$ and proves that $16x = 0$ but $8x \ne 0$.
The key contradiction is on the Adams $E_2$-page. If $8x = 0$, a
class with a prescribed coefficient must survive to $E_3$. Proposition 4
shows that both candidates support a nonzero differential.

The draft cites the [calculations](../paper/barratt-calculations.pdf)
as [C]. The calculations cite the draft as [P]. Both figure numbers
refer to the draft.

## A class in dimension 102

Section 1 of the draft sets $A = \Sigma^{19}\mathbb{H}\mathrm{P}^2$
and takes $Y$ to be the cofiber of multiplication by $4$ on $A$.
Then $\Sigma Y = X$. The Moore factor gives $`4\mathrm{id}_X = 0`$,
and $`H_{24}(X;\mathbb{Z}) \cong \mathbb{Z}/4`$ shows that the order
is exactly $4$.

Grbić and Wu's power map theorem makes the sixteenth power on
$JY \simeq \Omega X$ null on the fourth James stage. The first cells
outside that stage have dimension $115$, so $16\pi_{102}(X) = 0$.

A fourfold Samelson product gives a class $\widetilde{x} \in \pi_{101}(JY)$
whose image under $J(q)$ is null, where $q\colon Y \to \Sigma A$ is the
pinch map. Its adjoint is the class $x$.

## Two James projections

Suppose $8x = 0$. Then $\widetilde{x}$ extends to
$f\colon P^{102}(8) \to JY$. Section 2 applies the James–Hopf map and
pinches the second factor of each pair. With $W = Y \wedge \Sigma A$,
the first two stable James projections of the resulting map are

$$
\alpha\colon P^{102}(8) \to W,
\qquad w\colon P^{102}(8) \to W \wedge W.
$$

- **Lemma 1.** The coefficient $w_{12}$ in the image of the top cell
  is $1$ modulo $2$. Section 1 of [C] relates it to the coefficient
  of the word $\mathsf{ccab}$ on the bottom cell by the shuffle
  relation, a cellular edge relation and the Bockstein. In the
  commutator expansion, only the reverse permutation sends
  $\mathsf{bacc}$ to $\mathsf{ccab}$.
- **Lemma 2.** The map $\alpha$ has Adams filtration at least $4$.
  The nullity of $J(q)\widetilde{x}$ gives a lift to the
  $56$-skeleton of $(S/8)\wedge W$. Its cells reduce the calculation
  to sphere stems $46$ through $55$ in filtrations $0$ through $3$.
  Section 2 of [C] proves the vanishing marked in Figure 1.

## The transfer

Write $`\mathcal{D}_2 V = (V \wedge V)_{hC_2}`$ for the extended square
and $p_W$ for the inclusion of the fiber into $\mathcal{D}_2 W$.
In Section 3, Lemma 3 uses the James and Snaith splittings to pass
from filtration at least $4$ for $\alpha$ to filtration at least $3$
for $p_W w$.

Truncating the Adams tower at filtration $3$ now kills $p_W w$ while
retaining the coefficient $w_{12} = 1$. Exactness gives a transfer
preimage. Reducing the Moore factor modulo $2$ gives a class in the
extended square of

$$
U = \Sigma^{48}((S/2) \wedge C \wedge C),
\qquad C = S \cup_{\nu} e^4,
$$

where $S$ denotes the sphere spectrum. The mod-two image of the transfer
preimage must survive to $E_3$ after reduction. Lemma 1 forces its
coefficient on $ut$ to be $1$.

## The Adams differential

Section 3 of [C] computes the filtration-zero group in degree $104$.
In the notation of Section 4 of the draft,

$$
E_2^{0,104}(\mathcal{D}_2 U) = \mathbb{F}_2\{\xi,\zeta\},
\qquad \xi = ut + \ell r,
\qquad \zeta = \ell^2 + r^2.
$$

Only $\xi$ and $\xi+\zeta$ have the required coefficient. The smash
square construction realizes $\zeta$, so $d_2(\zeta)=0$. Proposition 4
uses a map from $S^{97}\cup_{\nu^2}e^{104}$ and naturality to obtain

$$
d_2(\xi) = d_2(\xi+\zeta) = (Q^{49}u)h_2^2 \ne 0.
$$

Section 4 of [C] detects the target with a normalized bar cycle.
Section 5 gives a second test with three lambda coefficients. Section 6
accounts for the six dots at stem $103$ and filtration $2$ in Figure 2.
The [algebraic checks](Development.md) cover the target and the chart data.
The attaching map $\nu^2$ supplies the geometric input for the arrow.

Neither candidate survives to $E_3$. Thus $8x \ne 0$, and the upper
bound from Section 1 gives $\mathrm{ord}(x)=16$.

## Cohen's obstruction

Section 5 of the draft applies the theorem to the fourth configuration
quotient. Proposition 5 evaluates Cohen's obstruction on a sphere and
obtains $8\widetilde{x} \ne 0$. The obstruction has order $2$, and the
inclusion $\mathcal{F}_4 \to \Omega^2 X$ has order $16$.
