# On an almost all version of the Balog–Szemerédi–Gowers theorem

Lean 4 formalisation of the main results of Xuancheng Shao,
[*On an almost all version of the Balog–Szemerédi–Gowers theorem*](https://arxiv.org/abs/1811.10707),
Discrete Analysis 2019:12: Theorem 1.1 in abelian groups and in $\mathbb{F}\_p^n$, and Theorem 1.4.
Theorem 1.4 is proved in a stronger form, with a bound of the shape of Behrend's bound
$\exp(-c \log^2 D)$ in place of $\exp(-c \log^2 D / (\log \log D)^2)$. The counterexample maps the
lattice points of a thin shell to $\mathbb{Z}$ by a linear form $z \mapsto c \cdot z$ with a dense
image, in place of the digit map of the paper. The argument is written up in
[notes/behrend-shape.tex](notes/behrend-shape.tex).

## Results

**Theorem 1** (`AlmostAllBSG.exists_subset_card_add_le_card_restrictedSumset_add`, Theorem 1.1 of
the paper). Let $A$ and $B$ be finite subsets of an abelian group with
$\left\lvert A\right\rvert = \left\lvert B\right\rvert = N$, let $K \ge 1$ and
$0 < \varepsilon \le 1$, and let $\Gamma \subseteq A \times B$. If
$\left\lvert \Gamma\right\rvert \ge (1 - \Delta(K, \varepsilon)) N^2$ and
$\left\lvert A +\_\Gamma B\right\rvert \le KN$, then there are $A' \subseteq A$ and $B' \subseteq B$
with $\left\lvert A'\right\rvert, \left\lvert B'\right\rvert \ge (1 - \varepsilon) N$ and

$$\left\lvert A' + B'\right\rvert \le \left\lvert A +\_\Gamma B\right\rvert + \varepsilon N,$$

where $A +\_\Gamma B = \lbrace a + b : (a, b) \in \Gamma\rbrace$ is the restricted sumset
(`AlmostAllBSG.restrictedSumset`),

$$\Delta(L, \eta) = \min\left\lbrace \frac{\eta}{16},\ \frac{1}{4}\thinspace
R\left(16 (4L^3)^7, \frac{\eta}{8L^3}\right)\right\rbrace, \qquad
R(K, \varepsilon) = \frac{1}{2}\thinspace \tau\left(\frac{\varepsilon}{36 (1 + K)^2}\right),$$

and $\tau$ is the bound `SimpleGraph.triangleRemovalBound` of the triangle removal lemma in
Mathlib.

**Theorem 2**
(`AlmostAllBSG.VectorSpace.exists_subset_card_add_le_card_restrictedSumset_add_of_rpow`, Theorem 1.1
of the paper in $\mathbb{F}\_p^n$). Let $p$ be a prime, let $A$ and $B$ be subsets of
$\mathbb{F}\_p^n$ with $\left\lvert A\right\rvert = \left\lvert B\right\rvert = N$, let $K \ge 1$
and $0 < \varepsilon \le 1/2$, and let $\Gamma \subseteq A \times B$. If

$$\left\lvert \Gamma\right\rvert \ge
\left(1 - (\varepsilon / K)^{C_p (66 + \log_2 p) + 5}\right) N^2$$

and $\left\lvert A +\_\Gamma B\right\rvert \le KN$, then there are $A' \subseteq A$ and
$B' \subseteq B$ with
$\left\lvert A'\right\rvert, \left\lvert B'\right\rvert \ge (1 - \varepsilon) N$ and
$\left\lvert A' + B'\right\rvert \le \left\lvert A +\_\Gamma B\right\rvert + \varepsilon N$, where
$C_p = 1 + 1/c_p$ is the exponent of the arithmetic removal lemma of Fox and Lovász and

$$p^{1 - c_p} = \inf_{0 < x < 1} x^{-(p-1)/3} \left(1 + x + \cdots + x^{p-1}\right).$$

**Theorem 3**
(`AlmostAllBSG.exists_forall_le_exp_of_forall_exists_subset_card_add_le_card_restrictedSumset_add`,
Theorem 1.4 of the paper). There are $c > 0$ and $D_0$ such that the following holds. Let
$K > 2$, $\varepsilon > 0$ and $\delta$ be real numbers with
$D = \min(K - 2, 1)/\varepsilon \ge D_0$. If for all finite $A, B \subseteq \mathbb{Z}$ with
$\left\lvert A\right\rvert = \left\lvert B\right\rvert = N$ and every
$\Gamma \subseteq A \times B$ with $\left\lvert \Gamma\right\rvert \ge (1 - \delta) N^2$ and
$\left\lvert A +\_\Gamma B\right\rvert \le KN$ there are $A' \subseteq A$ and $B' \subseteq B$ with
$\left\lvert A'\right\rvert, \left\lvert B'\right\rvert \ge (1 - \varepsilon) N$ and
$\left\lvert A' + B'\right\rvert \le \left\lvert A +\_\Gamma B\right\rvert + \varepsilon N$, then

$$\delta \le \exp\left(-c \log^2 D\right).$$

So in $\mathbb{Z}$ the modulus $\delta$ of Theorem 1.1 cannot be polynomial in $\varepsilon$ and
$K - 2$. The paper proves the weaker bound
$\delta \le \exp\left(-c \log^2 D / (\log \log D)^2\right)$.

[Solution.lean](AlmostAllBSGPalomar/Solution.lean) proves the statements of
[Challenge.lean](AlmostAllBSGPalomar/Challenge.lean) by the library theorems.

## Files

| Files in `AlmostAllBSG/` | Contents |
| --- | --- |
| `ArithmeticRemoval/TripartiteGraph.lean` | The tripartite graph of Král, Serra and Vena attached to $a + b = c$ |
| `ArithmeticRemoval.lean` | $R(K, \varepsilon)$, removable sets and the arithmetic removal lemma in a set of small doubling |
| `Cleanup.lean` | The cleanup lemma and an elementary covering bound |
| `AbelianGroup.lean` | $\Delta(L, \eta)$, the restricted sumset and Theorem 1 |
| `FreimanModel.lean` | Linear Freiman models of sets of small doubling in $\mathbb{F}\_p^n$ |
| `VectorSpace.lean` | The arithmetic removal lemma of Fox and Lovász in $\mathbb{F}\_p^n$ and Theorem 2 |
| `EuclideanSpace/Volume.lean` | Volumes of balls and of slabs of annuli in Euclidean space |
| `EuclideanSpace/LatticePoint.lean` | Counting lattice points by volume |
| `EuclideanSpace/LinearForm.lean` | A linear form that is injective on the lattice points of a large ball |
| `Shell/Basic.lean` | The lattice points of a thin shell, and its version trimmed in a direction $u$ |
| `Shell/Progression.lean` | Few three-term progressions in the shell |
| `Shell/Lens.lean` | The lower bound on the intersection of two shells |
| `Shell/Size.lean` | The sizes of the shell, of its caps and of its outer layer |
| `Shell/Sumset.lean` | The sumset of almost all of the shell |
| `Padding.lean` | Padding a set of integers by an interval to bring its doubling close to 2 |
| `Counterexample.lean` | The counterexample in $\mathbb{Z}$ with explicit conditions on its parameters |
| `NonPolynomial.lean` | The choice of the parameters of the counterexample and Theorem 3 |

[formalization.yaml](formalization.yaml) records the sources, the differences from them, the scope,
and the use of AI coding agents.

## Verification

`Challenge.lean` imports only the Mathlib modules `Mathlib.Analysis.SpecialFunctions.Log.Base` and
`Mathlib.Combinatorics.SimpleGraph.Triangle.Removal`. It repeats the library definitions of
`ArithmeticRemoval.removalConst`, `delta` and `restrictedSumset`, and the definitions
`ArithmeticTriangleRemovalInVectorSpaces.c` and `ArithmeticTriangleRemovalInVectorSpaces.C` of the
formalization of Fox and Lovász. It states Theorems 1 to 3 as
`exists_subset_card_add_le_card_restrictedSumset_add'`,
`VectorSpace.exists_subset_card_add_le_card_restrictedSumset_add_of_rpow'` and
`exists_forall_le_exp_of_forall_exists_subset_card_add_le_card_restrictedSumset_add'` with
`sorry`. `comparator.json` names these theorems, `AlmostAllBSGPalomar.Challenge` and
`AlmostAllBSGPalomar.Solution` as the modules to compare, and `propext`, `Classical.choice` and
`Quot.sound` as the permitted axioms.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`. `lake-manifest.json` also pins the commit of the
`ArithmeticTriangleRemovalInVectorSpaces` dependency, which Lake fetches from GitHub.

```sh
lake exe cache get
lake build
```

The default build includes the library and the solution. `lake build Challenge` builds the
statements, with the expected `sorry` warnings.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
