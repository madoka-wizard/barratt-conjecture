# Development

## Lean build

Install [Elan](https://github.com/leanprover/elan). Run the following
commands at the repository root.

```sh
lake exe cache get
lake --wfail build
```

[`lean-toolchain`](../lean-toolchain) selects Lean 4.31.0-rc2.
[`lakefile.toml`](../lakefile.toml) pins the only direct dependency,
[Mathlib at `6923f2f`](https://github.com/leanprover-community/mathlib4/commit/6923f2f17585e9f2ef76e10ad91efe1b9cb8500d).
[`lake-manifest.json`](../lake-manifest.json) records the transitive
dependencies. Keep all three files together.

The cache command fetches dependency artifacts. The initial local build
also checks the [finite certificates](../Barratt/Steenrod/Certificates/).
On a machine with limited memory, set `LEAN_NUM_THREADS=2` before the
build. Lake reuses unchanged modules on subsequent builds.

### Focused targets

| Target | What it checks |
| --- | --- |
| `lake build Barratt.Eight` | The lower bound, including the cochain argument and resolution certificates |
| `lake build Barratt.FourCell` | Both exact orders and the refutation on the suspension model |
| `lake build Barratt.Paper.Theorem` | The statement on the smash product in the paper |
| `lake build Barratt.MainResults` | The additive bound and the conjecture with quantifiers expanded |
| `lake build Barratt.Cohen.Looped` | The looped James filtration |
| `lake build Barratt.Audit` | The full public library and its transitive axiom check |

`import Barratt.MainResults` suffices for the main theorem.
[`Barratt.lean`](../Barratt.lean) also exposes the additional results and
conditional comparisons. Neither import runs the audit.

### Axioms and hypotheses

The default build includes [`Barratt/Audit.lean`](../Barratt/Audit.lean).
It enumerates the declarations in the imported `Barratt` modules and uses
`Lean.collectAxioms` to check their transitive dependencies. An axiom
outside `propext`, `Classical.choice` and `Quot.sound` fails the build.

To inspect the statements and individual axiom lists after building, run

```sh
lake env lean Audit.lean
```

The [detailed report script](../Audit.lean) queries the types of key
declarations and prints axiom dependencies for $507$ selected names.
A theorem may take hypotheses even when it uses no additional axioms.
Compare [the conditional reduction](../Barratt/Comparison/Fundamental.lean#L86)
with [the unconditional proof](../Barratt/Eight.lean#L50-L51).

### Source layout

| Directory | Contents |
| --- | --- |
| [Paper](../Barratt/Paper/) | The Moore cone on the $20$-sphere, the based homeomorphism and the theorem on the smash product |
| [Topology](../Barratt/Topology/), [Projective](../Barratt/Projective/), [Geometry](../Barratt/Geometry/) | Cubes, suspensions, the Hopf cone and the paired sphere construction |
| [Samelson](../Barratt/Samelson/), [Loops](../Barratt/Loops/), [Sphere](../Barratt/Sphere/) | Commutators, ordinary loop families, the witness and its projection |
| [AS](../Barratt/AS/), [Hit](../Barratt/Hit/), [Pairing](../Barratt/Pairing/) | Alexander–Spanier cochains, word coefficients and the nonzero cup product |
| [Sym](../Barratt/Sym/), [Stable](../Barratt/Stable/) | Cohomology operations and the secondary obstruction |
| [Steenrod](../Barratt/Steenrod/), [Resolution](../Barratt/Resolution/) | Finite resolution certificates and the passage to larger modules |
| [Height](../Barratt/Height/), [Fold](../Barratt/Fold/) | The exponent bound and the nullhomotopy of the fourth multiple |
| [James](../Barratt/James/), [Cellular](../Barratt/Cellular/), [Cohen](../Barratt/Cohen/), [DoubleLoop](../Barratt/DoubleLoop/) | James constructions, cell dimensions, stage orders and double-loop power maps |
| [Comparison](../Barratt/Comparison/) | The stable diagrams and their explicit hypotheses |

## Python calculations

The Lean build reads neither the Python scripts nor the chart output.
The following commands reproduce the numerical results and illustrations
in the [draft](../paper/barratt-conjecture.pdf) and
[appendix](../paper/barratt-calculations.pdf).

The calculations require Python 3.9 or later and use only the standard
library. The two PDFs and the TeX files for both charts are tracked, so
reading the paper requires no build. The commands below start at the
repository root.

```sh
python scripts/charts.py
python scripts/verify.py
git diff --exit-code -- paper/sphere-chart.tex paper/square-chart.tex
```

The first command reads [`sphere.json`](../scripts/sphere.json) and writes
[Figure 1](../paper/sphere-chart.tex) and [Figure 2](../paper/square-chart.tex).
The second prints the word check and a table of dimensions and product
ranks. The last command checks that the figures match the committed versions.

### Focused checks

| Calculation | Implementation | Expected result |
| --- | --- | --- |
| James words, appendix §1 | [`verify.py`](../scripts/verify.py), `check_words` | $36$ words in degree $102$. The residue pairs are $(1,3)$ and $(3,1)$ modulo $4$. |
| Sphere, appendix §2 | [`charts.py`](../scripts/charts.py), `sphere_data` | The lowest four rows agree in $64$ bidegrees. The boxed region in Figure 1 is empty. |
| Extended square, appendix §§3–5 | [`charts.py`](../scripts/charts.py), `square_data` | Two generators in filtration zero and degree $104$. The three-coefficient test gives $1$ on the target and $0$ on the boundary of each of the $29$ incoming monomials. |
| Cellular filtration, appendix §6 | [`verify.py`](../scripts/verify.py), `check_cellular` | The ranks by source cell reproduce the count of six classes in the target bidegree. |
| Figure 2, appendix §7 | [`verify.py`](../scripts/verify.py), `check_bar` | All $44$ dimensions and $87$ multiplication ranks agree, including zero ranks. |

The two complexes share the same Steenrod module. The lambda calculation
uses admissible monomials. The normalized bar calculation uses Steenrod
words, Adem reduction and a separate binary elimination algorithm.
At internal degree $105$ the dimension in filtration $2$ is

$$
\underbrace{59 - 19 - 34}_{\text{lambda complex}}
= 6 =
\underbrace{220 - 161 - 53}_{\text{normalized bar complex}}.
$$

[`verification.txt`](../scripts/verification.txt) records the full output of
`verify.py`. A dash means that the target lies outside the chart. Each
rank refers to multiplication on the entire source group. Figure 2 draws
only selected products. In the cellular calculation, $(r,j)$ records a
differential from cell degree $j$ to $j-r$ after removing the shift of $96$.

### Chart conventions

The axes are stem $t-s$ and Adams filtration $s$. In `sphere.json`
each rank entry gives the stem, filtration and dimension. A product entry
concatenates two triples giving the stem, filtration and zero-based basis
index of each endpoint. The basis at $(48,7)$ is $e_0,e_0+e_1$.

For Figure 2 the letters `o`, `l`, `r` and `t` in the scripts denote
$u,\ell,r,t$ in the paper. A final `0` or `1` selects the lower or
upper Moore cell. The scripts subtract $48$ from the indices of the
$Q$-operations. The arrow in Figure 2 records Proposition 4 of the
[draft](../paper/barratt-conjecture.pdf). See the [argument in the draft](Paper.md)
for the role of the geometric argument.

### Optional comparisons

#### Sphere data

The bundled extract comes from J. F. Baer's tables for $S^{64}$,
[Data 2.3 and 2.4](https://arxiv.org/abs/2609.23984). To compare it
with the full tables, take `rank.csv` and `compositions.csv` from the
[upstream data directory](https://github.com/jfbaer/adams-ehp/tree/main/data)
and pass both paths together.

```sh
python scripts/charts.py --rank path/to/rank.csv --products path/to/compositions.csv --shifts
```

The script prints the SHA-256 digests and compares the extracted window
with `sphere.json`. The first two lines of [`checks.txt`](../scripts/checks.txt)
record the original digests under the names `baer_rank.csv` and
`baer_compositions.csv`. The remaining lines can be reproduced offline.

#### Smaller Moore spaces

```sh
python scripts/charts.py --shifts
```

For $P^k(4) \wedge \mathbb{H}\mathrm{P}^2$ the script sets $n=2k+5$,
$m=n+1$ and $N=2n+8$. It checks the low filtrations of the skeleton
in Lemma 2 in stem $N$ and the class $(Q^{m+1}u)h_2^2$ after Moore
reduction. Among $2 \le k \le 21$, only $k=21$ passes both tests.
These sufficient conditions leave open whether smaller examples exist.

## Rebuild the PDFs

Use XeLaTeX and `latexmk` from TeX Live. The sources include the
bibliographies and use the checked-in TikZ figures. With TeX installed,
the build runs offline without Python.

```sh
cd paper
latexmk -xelatex -outdir=build barratt-conjecture.tex
latexmk -xelatex -outdir=build barratt-calculations.tex
```

The rebuilt files go to `paper/build/`. This directory is ignored by Git,
so the commands leave the distributed PDFs unchanged.
