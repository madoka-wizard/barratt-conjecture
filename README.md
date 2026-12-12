# A counterexample to Barratt's conjecture

Let $X = \Sigma^2 Z$ with $Z$ connected. If the identity map of $X$ has
order $4$ under suspension addition, Barratt's conjecture predicts that
multiplication by $8$ kills every homotopy group of $X$. The [draft paper](paper/barratt-conjecture.pdf)
constructs a class of order $16$ in dimension $102$.

The example is the smash product of the mod-four Moore space and the
quaternionic projective plane. The main theorem states that

$$
X = P^{21}(4) \wedge \mathbb{H}\mathrm{P}^2,
\qquad \operatorname{ord}(\mathrm{id}_X) = 4,
\qquad \exp \pi_{102}(X) = 16.
$$

Here $P^k(q) = S^{k-1} \cup_q e^k$. The paper leaves open the case of
$P^{21}(4)$ alone and the existence of a uniform exponent for all the
homotopy groups of $X$.

The paper is by Vasily Ionin, Artem Kuzminskiy, Roman Mikhailov and
Artem Semidetnov.

The formalization is in progress. This repository currently contains the
draft, the calculations and the scripts that check their algebraic steps.

## Paper and calculations

| Document | PDF | Source |
| --- | --- | --- |
| A counterexample to Barratt's conjecture | [Draft](paper/barratt-conjecture.pdf) | [TeX](paper/barratt-conjecture.tex) |
| Calculations for a counterexample to Barratt's conjecture | [Appendix](paper/barratt-calculations.pdf) | [TeX](paper/barratt-calculations.tex) |

Both Adams charts appear in the draft. The appendix gives the calculations
for Lemmas 1 and 2 and Proposition 4. The [proof map](docs/Proof.md)
explains where each calculation enters the argument.

## Reproduce the calculations

Run these commands from the repository root with Python 3.9 or later.
Both scripts use only the standard library and run offline.

```sh
python scripts/charts.py
python scripts/verify.py
```

[`charts.py`](scripts/charts.py) regenerates both figures and checks the
sphere vanishing range and the target of the Adams differential.
[`verify.py`](scripts/verify.py) checks the James word calculation and
compares the lambda and normalized bar complexes. The two computations
agree on all $44$ dimensions and $87$ multiplication ranks in Figure 2.

The scripts check that the target is nonzero on the Adams $E_2$-page.
Proposition 4 of the draft identifies the differential by a geometric
argument.

See the [development notes](docs/Development.md) for the recorded output,
the sphere data, optional checks and instructions for rebuilding the PDFs.
