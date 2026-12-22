# On an almost all version of the Balog–Szemerédi–Gowers theorem

Lean 4 formalization of the main results of Xuancheng Shao,
[*On an almost all version of the Balog–Szemerédi–Gowers theorem*](https://arxiv.org/abs/1811.10707),
Discrete Analysis 2019:12. Theorems 1 and 2 below are Theorem 1.1 of the paper in abelian groups and
in $\mathbb{F}\_p^n$, and Theorem 3 is its Theorem 1.4.

## Results

**Theorem 1** (`AlmostAllBSG.exists_subset_card_add_le_card_restrictedSumset_add`). For all
$K \ge 1$ and $0 < \varepsilon \le 1$ there is $\delta > 0$ such that the following holds. Let $A$
and $B$ be finite subsets of an abelian group with
$\left\lvert A\right\rvert = \left\lvert B\right\rvert = N$, and let $\Gamma \subseteq A \times B$. If
$\left\lvert \Gamma\right\rvert \ge (1 - \delta) N^2$ and
$\left\lvert A +\_\Gamma B\right\rvert \le KN$, then there are $A' \subseteq A$ and
$B' \subseteq B$ with $\left\lvert A'\right\rvert, \left\lvert B'\right\rvert \ge (1 - \varepsilon) N$
and

$$\left\lvert A' + B'\right\rvert \le \left\lvert A +\_\Gamma B\right\rvert + \varepsilon N,$$

where $A +\_\Gamma B = \lbrace a + b : (a, b) \in \Gamma\rbrace$ is the restricted sumset
(`AlmostAllBSG.restrictedSumset`). The formal statement gives $\delta$ explicitly in terms of the
bound `SimpleGraph.triangleRemovalBound` of the triangle removal lemma in Mathlib.

**Theorem 2**
(`AlmostAllBSG.VectorSpace.exists_subset_card_add_le_card_restrictedSumset_add_of_rpow`) is
Theorem 1 in $\mathbb{F}\_p^n$, where the arithmetic removal lemma of Fox and Lovász makes the
dependence of $\delta$ on $\varepsilon$ optimal: $\delta$ is polynomial in $\varepsilon / K$.

**Theorem 3**
(`AlmostAllBSG.exists_forall_le_exp_of_forall_exists_subset_card_add_le_card_restrictedSumset_add`).
Let $K > 2$, $\varepsilon > 0$ and $\delta$ be real numbers, and let
$D = \min(K - 2, 1)/\varepsilon$. If $D \ge D_0$ and for all finite $A, B \subseteq \mathbb{Z}$ with
$\left\lvert A\right\rvert = \left\lvert B\right\rvert = N$ and every
$\Gamma \subseteq A \times B$ with $\left\lvert \Gamma\right\rvert \ge (1 - \delta) N^2$ and
$\left\lvert A +\_\Gamma B\right\rvert \le KN$ there are $A' \subseteq A$ and $B' \subseteq B$ with
$\left\lvert A'\right\rvert, \left\lvert B'\right\rvert \ge (1 - \varepsilon) N$ and
$\left\lvert A' + B'\right\rvert \le \left\lvert A +\_\Gamma B\right\rvert + \varepsilon N$, then

$$\delta \le \exp\left(-c\thinspace \frac{\log^2 D}{(\log \log D)^2}\right),$$

where $c > 0$ and $D_0$ are absolute constants.

So in $\mathbb{Z}$ the $\delta$ of Theorem 1 cannot be polynomial in $\varepsilon$ and $K - 2$.

[Solution.lean](AlmostAllBSGPalomar/Solution.lean) proves the statements of
[Challenge.lean](AlmostAllBSGPalomar/Challenge.lean) by the library theorems.

## Files

| Files in `AlmostAllBSG/` | Contents |
| --- | --- |
| `ArithmeticRemoval/TripartiteGraph.lean` | The tripartite graph of Král, Serra and Vena attached to $a + b = c$ |
| `ArithmeticRemoval.lean` | The constant $R(K, \varepsilon)$ of the removal lemma, removable sets and the arithmetic removal lemma in a set of small doubling |
| `Cleanup.lean` | The cleanup lemma and an elementary covering bound |
| `AbelianGroup.lean` | The explicit $\delta$ of Theorem 1, the restricted sumset and Theorem 1 |
| `FreimanModel.lean` | Linear maps for models of sets of small doubling in $\mathbb{F}\_p^n$ |
| `VectorSpace.lean` | The arithmetic removal lemma of Fox and Lovász in $\mathbb{F}\_p^n$ and Theorem 2 |
| `EuclideanSpace/Volume.lean` | Volumes of balls and of slabs of annuli in Euclidean space |
| `EuclideanSpace/LatticePoint.lean` | Counting lattice points by volume |
| `Shell/Basic.lean` | The lattice points of a thin shell, and its trimmed version |
| `Shell/Progression.lean` | Few three-term progressions in the shell |
| `Shell/Lens.lean` | The lower bound on the intersection of two shells |
| `Shell/Size.lean` | The sizes of the shell, of its caps and of its outer layer |
| `Shell/Sumset.lean` | The sumset of almost all of the shell |
| `Digits.lean` | Reading lattice points as integers in base $10M$ |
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
