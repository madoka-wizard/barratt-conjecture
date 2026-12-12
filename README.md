# A counterexample to Barratt's conjecture in Lean 4

Let $X$ be the double suspension of a connected space. Barratt's conjecture
predicts that if the identity has order $p^r$ under suspension addition
for a prime $p$, then $p^{r+1}$ annihilates every homotopy group of $X$.
This project formalizes a counterexample at $p=2$.

$$
X = P^{21}(4) \wedge \mathbb{H}\mathrm{P}^2,
\qquad \mathrm{ord}(\mathrm{id}_X) = 4,
\qquad \exp \pi_{102}(X) = 16.
$$

Here $P^k(q) = S^{k-1} \cup_q e^k$. The conjectured bound is $8$.
The proof constructs a [class](Barratt/Paper/Homotopy.lean#L25-L28)
$`x \in \pi_{102}(X)`$ of order $16$ and proves that $16$ annihilates
the entire group.

The [draft paper](paper/barratt-conjecture.pdf) is by Vasily Ionin,
Artem Kuzminskiy, Roman Mikhailov and Artem Semidetnov.
The [calculations](paper/barratt-calculations.pdf) accompany the paper.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from the project root.

```sh
lake exe cache get
lake --wfail build
```

The project uses [Lean 4.31.0-rc2](lean-toolchain) and
[Mathlib at `6923f2f`](https://github.com/leanprover-community/mathlib4/tree/6923f2f17585e9f2ef76e10ad91efe1b9cb8500d).
The default build checks the proofs, the finite certificates and the
[axiom audit](Barratt/Audit.lean). The audit permits only `propext`,
`Classical.choice` and `Quot.sound`. The proofs use no `sorry`,
`admit` or `native_decide`.

## Main proven results

[`Barratt.Paper.main`](Barratt/Paper/Theorem.lean#L77-L81) proves the
theorem on the smash product in the paper.
[`Barratt.four_cell`](Barratt/FourCell.lean#L42-L46) proves the two
equalities on the suspension model.
A [based homeomorphism](Barratt/Paper/Homeo.lean#L80-L88) identifies
the two spaces. [`Barratt/MainResults.lean`](Barratt/MainResults.lean)
restates the theorem and the refutation with the quantifiers expanded.

| Result | Lean declaration |
| --- | --- |
| Barratt's conjecture is false | [`Barratt.refutation`](Barratt/FourCell.lean#L39) |
| The eighth multiple of the constructed class is nonzero | [`Barratt.Paper.eight_nonzero`](Barratt/Paper/Homotopy.lean#L27-L29) |
| The identity has order $4$ | [`Barratt.Paper.identity_order`](Barratt/Paper/Theorem.lean#L66-L73) |
| The class has order $16$ | [`Barratt.Paper.order`](Barratt/Paper/Homotopy.lean#L41-L42) |
| The group has exponent $16$ | [`Barratt.Paper.exponent`](Barratt/Paper/Homotopy.lean#L44-L48) |
| The eighth power map on $`\Omega^2 X`$ is not nullhomotopic | [`Barratt.Double.power_not_null`](Barratt/DoubleLoop/Strong.lean#L62-L65) |

## Definitions and usage

| Mathematical object | Lean declaration | Source |
| --- | --- | --- |
| Barratt's conjecture | `Barratt.Conjecture` | [`Conjecture.lean`](Barratt/Conjecture.lean#L74-L78) |
| Moore space $P^{21}(4)$ | `Barratt.Paper.P21` | [`Paper/Space.lean`](Barratt/Paper/Space.lean#L15-L25) |
| Quaternionic projective plane $\mathbb{H}\mathrm{P}^2$ | `Barratt.HP2` | [`Space.lean`](Barratt/Space.lean#L89-L102) |
| Smash product $X$ | `Barratt.Paper.space` | [`Paper/Space.lean`](Barratt/Paper/Space.lean#L17) |
| Identity class of $X$ | `Barratt.Paper.identityClass` | [`Paper/Theorem.lean`](Barratt/Paper/Theorem.lean#L24-L33) |
| Homotopy group $\pi_{102}(X)$ | `Barratt.Paper.Group102` | [`Paper/Homotopy.lean`](Barratt/Paper/Homotopy.lean#L9) |
| Class $x$ of order $16$ | `Barratt.Paper.x` | [`Paper/Homotopy.lean`](Barratt/Paper/Homotopy.lean#L18-L25) |

Mathlib writes the homotopy group multiplicatively, so $8x \ne 0$
appears as `x ^ 8 ≠ 1`. [`Barratt.sharp_bound`](Barratt/MainResults.lean#L15-L21)
gives the additive formulation.

```lean
import Barratt.MainResults

example : orderOf Barratt.Paper.x = 16 := Barratt.Paper.order

example : ¬ Barratt.Conjecture := Barratt.refutation
```

Use `import Barratt` for the full library. The [proof map](docs/Proof.md)
explains how [`Barratt.Actual.eight_nonzero`](Barratt/Eight.lean#L50-L51)
uses a secondary cohomology operation where the draft uses an Adams
differential.

## Reproduce the calculations

The [Python scripts](scripts/) reproduce the two Adams charts and check
the algebra in the appendix. They run offline with Python 3.9 or later
and are independent of the Lean build.

```sh
python scripts/charts.py
python scripts/verify.py
```

See the [development notes](docs/Development.md) for focused Lean checks,
the recorded calculations and instructions for rebuilding the PDFs.
