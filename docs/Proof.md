# Proof map

The [draft](../paper/barratt-conjecture.pdf) and the Lean proof construct
a class $`x \in \pi_{102}(X)`$ from a fourfold Samelson product. They use
different obstructions to rule out $8x=0$. The draft uses an Adams
differential in the extended square. Lean shows that a cup product on a
mapping cone would have to be both zero and nonzero.

For the transfer and the two Adams charts, see the [argument in the
draft](Paper.md). All Lean names below are in the `Barratt` namespace.

## The space and the statement

[`Space.lean`](../Barratt/Space.lean#L89-L130) defines the quaternionic
projective plane by right lines in quaternionic three-space and the mod-four
Moore space by the reduced cone of the fourth power map on the circle.
The construction uses the suspension model

$$
Z = \Sigma^{17}(P^2(4) \wedge \mathbb{H}\mathrm{P}^2),
\qquad Y = \Sigma Z,
\qquad X = \Sigma Y.
$$

[`IdentityOrder`](../Barratt/Conjecture.lean#L63-L71) expresses exact order
by based nullhomotopies of multiples of the identity. For a locally compact
space and a positive order, [`identityOrder_iff`](../Barratt/Conjecture.lean#L67-L70)
identifies this with the order of the identity class in the mapping space.
[`Conjecture`](../Barratt/Conjecture.lean#L74-L78) quantifies over
all primes and all positive homotopy degrees.

[`Paper.P21`](../Barratt/Paper/Space.lean#L12-L25) uses a cone on the
$20$-sphere. The attaching map represents four times the identity.
[`Paper.homeo`](../Barratt/Paper/Homeo.lean#L80-L88) moves the suspension
coordinates into this Moore factor. It preserves the basepoint and induces
[`Paper.iso`](../Barratt/Paper/Homotopy.lean#L18-L25) on the homotopy
groups. The [identity class](../Barratt/Paper/Theorem.lean#L12-L33)
on the smash product uses this suspension presentation.

## Constructing the class

1. [The Hopf cone](../Barratt/Projective/HopfCell.lean#L346)
   models the projective plane. The [two-cone map](../Barratt/Geometry/DeltaCell.lean#L280-L291)
   and the [paired blocks](../Barratt/Geometry/Phi.lean#L280-L323)
   give a sphere of dimension $100$ and its Moore extension.
2. The [loop construction](../Barratt/Loops/Samelson.lean) realizes
   the commutator on ordinary loop families. The two fillings agree along
   their common boundary. [Gluing them](../Barratt/Sphere/Glue.lean#L49)
   gives [`Actual.x`](../Barratt/Sphere/ActualSphere.lean#L62-L70).
3. [`Actual.in_kernel`](../Barratt/Sphere/ActualFiber.lean#L88-L91)
   proves that pinching the lower Moore cell kills this class for
   every choice of the first filling.

## Why the eighth multiple survives

Suppose $8x=0$. To fix the orientation, [`Hit.extend`](../Barratt/Hit/Strips.lean#L30-L43)
extends a representative of the adjoint of $-x$ over $P^{102}(8)$.
The following steps all concern that hypothetical extension.

| Step | Lean source | Conclusion |
| --- | --- | --- |
| Read the word | [`Hit.word_formula`](../Barratt/Hit/Word.lean#L254) | The actual loop word reduces to an ordered word with reversed orientation. |
| Detect parity | [`Hit.Extension.odd`](../Barratt/Hit/Odd.lean#L31) | The mod-four edge relation and the Bockstein force an odd coefficient of `dcab`. |
| Form the cone | [`Pairing.forced_square`](../Barratt/Pairing/Self.lean#L48-L58) | A class $u$ in degree $48$ has trivial first three positive squares and a nonzero product with its eighth square. |
| Check the cone | [`Pairing.cone_test`](../Barratt/Eight.lean#L30) | The cone satisfies the finiteness, gap and top-degree hypotheses of the secondary operation. |
| Apply the obstruction | [`Sym.Zone.Test.product`](../Barratt/Stable/Product.lean#L71) | The same product is a coboundary. |

The contradiction proves [`Actual.eight_nonzero`](../Barratt/Eight.lean#L50-L51).
Neither the exponent bound nor the exact order of the identity is a
hypothesis of this result.

### The secondary operation

The lower squares vanish in degrees $49$ through $51$. The contradiction
concerns the cup product in degree $104$.

$$
\mathrm{Sq}^i u = 0 \quad (1 \le i \le 3),
\qquad u \smile \mathrm{Sq}^8 u \ne 0.
$$

The [Alexander–Spanier cochains](../Barratt/AS/Basic.lean) provide the
geometric input. The [secondary calculation](../Barratt/Sym/Theta/Product.lean#L23)
reduces the correction term to this cup product. Its vanishing depends on
controlling the indeterminacy.

- [`Steen.Cert.exact0`, `exact1` and `exact2`](../Barratt/Steenrod/Verified.lean#L40-L55)
  prove exactness of the relevant part of a free Steenrod resolution
  through internal degree $58$. The [tables and checks](../Barratt/Steenrod/Certificates/)
  are Lean terms. Kernel reduction verifies the finite data.
- [`Resolution/Module.lean`](../Barratt/Resolution/Module.lean#L326-L329)
  passes from one cell to finite modules. [`Stable/Finish.lean`](../Barratt/Stable/Finish.lean#L397-L411)
  realizes the two required stages of the resolution.
- [`Stable/Compare.lean`](../Barratt/Stable/Compare.lean#L424-L440)
  eliminates the four error terms. [`Stable/Product.lean`](../Barratt/Stable/Product.lean)
  returns the conclusion to the original cochains.

## The two exact orders

[`Fold.four`](../Barratt/Fold/Four.lean#L30-L38) constructs a nullhomotopy
of four times the identity. The [height argument](../Barratt/Height/Reach.lean#L359)
represents every class under consideration by a loop family and
[reduces the word length to five](../Barratt/Height/Five.lean#L421).
The [power bounds](../Barratt/Height/Upper.lean#L24-L37)
give two implications.

- Four times the identity is zero, so $16$ kills the homotopy group.
  Together with $8x \ne 0$, this gives order $16$ for the class and
  exponent $16$ for the group.
- If twice the identity were zero, $8$ would kill the group.
  The same class rules this out. The identity therefore has order $4$.

[`four_cell`](../Barratt/FourCell.lean#L42-L46) combines the conclusions
on the suspension model. [`Paper.main`](../Barratt/Paper/Theorem.lean#L77-L81)
states the exact orders and exponent on the smash product.
[`MainResults.lean`](../Barratt/MainResults.lean) checks the additive form
and the full quantifiers of the conjecture.

## Further results and scope

[`Paper.smash_refutation`](../Barratt/Paper/Family.lean#L24-L34)
refutes the conjecture even for smash products of this Moore space with
a connected space.
The [double-loop power map](../Barratt/DoubleLoop/Strong.lean#L62-L75)
and the [two versions for maps](../Barratt/DoubleLoop/Maps.lean#L50-L61)
also fail. The question for the Moore space alone remains open in the draft.

[`Cohen.earliest`](../Barratt/Cohen/Stage.lean#L38-L44) identifies the
fourth James stage as the first on which the eighth power survives.
[`Cohen.Shuffle.looped_min`](../Barratt/Cohen/Looped.lean#L33-L36)
gives the corresponding result for loops in finite James stages.
This filtration counts letters in a James word. Section 5 of the draft
uses the number of points in a labelled configuration. The Lean results
here do not identify these two filtrations.

The [comparison lemmas](../Barratt/Comparison/Conditional.lean) follow
the stable argument in the draft under explicit geometric hypotheses.
In particular, [`Actual.eight_ne_one`](../Barratt/Comparison/Fundamental.lean#L86)
takes comparison data. The unconditional proof uses
[`Actual.eight_nonzero`](../Barratt/Eight.lean#L50) instead.
