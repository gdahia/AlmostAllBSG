# On an almost all version of the Balog–Szemerédi–Gowers theorem

Lean 4 formalization of the results of Xuancheng Shao,
[*On an almost all version of the Balog–Szemerédi–Gowers theorem*](https://arxiv.org/abs/1811.10707),
Discrete Analysis 2019:12, except Corollary 1.2 on sets with $|A + A| \le 3|A| - 4$.

The arithmetic removal lemma in a set of small doubling, the cleanup lemma and the almost-all
Balog–Szemerédi–Gowers theorem with an explicit modulus come from the maintainer's formalization
of Bollobás, Leader and Tiba, *Large sumsets from small subsets*. The arithmetic removal lemma in
$\mathbb{F}_p^n$ with a polynomial threshold, due to Fox and Lovász (Theorem 2.4 of the paper),
comes from the maintainer's formalization of Fox and Lovász,
[*A tight bound for Green's arithmetic triangle removal lemma in vector
spaces*](https://arxiv.org/abs/1606.01230), in the sibling repository
`ArithmeticTriangleRemovalInVectorSpaces`.

## Results

For $\Gamma \subseteq A \times B$, the restricted sumset is
$A +_\Gamma B = \{a + b : (a, b) \in \Gamma\}$ (`AlmostAllBSG.restrictedSumset`).

**Theorem 1** (`AlmostAllBSG.exists_subset_card_add_le_card_restrictedSumset_add`, Theorem 1.1 of
the paper). Let $A$ and $B$ be finite subsets of an abelian group with $|A| = |B| = N$, let
$K \ge 1$ and $0 < \varepsilon \le 1$, and let $\Gamma \subseteq A \times B$ with
$|\Gamma| \ge (1 - \Delta(K, \varepsilon)) N^2$ and $|A +_\Gamma B| \le KN$. Then there are
$A' \subseteq A$ and $B' \subseteq B$ with $|A'|, |B'| \ge (1 - \varepsilon) N$ and

$$|A' + B'| \le |A +_\Gamma B| + \varepsilon N,$$

where

$$\Delta(L, \eta) = \min\left\{\frac{\eta}{16},\ \frac{1}{4}\,
R\left(16 (4L^3)^7, \frac{\eta}{8L^3}\right)\right\}, \qquad
R(K, \varepsilon) = \frac{1}{2}\, \tau\left(\frac{\varepsilon}{36 (1 + K)^2}\right),$$

and $\tau$ is the bound `SimpleGraph.triangleRemovalBound` of the triangle removal lemma in
Mathlib. In Lean these are `delta` and `ArithmeticRemoval.removalConst`.

**Theorem 2**
(`AlmostAllBSG.exists_forall_exists_subset_card_add_le_card_restrictedSumset_add`). For all
$K \ge 1$ and $\varepsilon > 0$ there is $\delta > 0$ such that the conclusion of Theorem 1 holds
for every $\Gamma$ with $|\Gamma| \ge (1 - \delta) N^2$ and $|A +_\Gamma B| \le KN$. This is
Theorem 1.1 as stated in the paper.

**Theorem 3** (`AlmostAllBSG.exists_subset_card_sdiff_le_card_add_le_of_card_le`). Let $X$ and
$Y$ be finite nonempty subsets of an abelian group, $L \ge 1$, $0 < \eta \le 1$, and let $P$ be a
finite set with $|P| \le L \min(|X|, |Y|)$. If

$$|\{(x, y) \in X \times Y : x + y \notin P\}| \le \Delta(L, \eta) |X| |Y|,$$

then there are $X' \subseteq X$ and $Y' \subseteq Y$ with $|X \setminus X'| \le \eta |X|$,
$|Y \setminus Y'| \le \eta |Y|$ and $|X' + Y'| \le |P| + \eta \min(|X|, |Y|)$. This is the form
of Theorem 1 for sets of unequal sizes, and $\Delta(L, \eta) > 0$ for $L \ge 1$ and $\eta > 0$
(`AlmostAllBSG.delta_pos`).

**Theorem 4** (`AlmostAllBSG.ArithmeticRemoval.exists_subset_card_sdiff_le_forall_add_ne`,
Corollary 2.5 of the paper). Let $X$ be a finite subset of an abelian group with
$|X + X| \le K|X|$, where $K \ge 0$, let $A, B, C \subseteq X$, $\varepsilon > 0$ and
$0 \le \delta \le R(K, \varepsilon)$. If $a + b = c$ has at most $\delta |X|^2$ solutions with
$a \in A$, $b \in B$ and $c \in C$, then one can remove at most $\varepsilon |X|$ elements from
each of $A$, $B$ and $C$ so that no solution remains. Moreover $R(K, \varepsilon) > 0$
(`AlmostAllBSG.ArithmeticRemoval.removalConst_pos`).

**Theorem 5** (`AlmostAllBSG.Cleanup.exists_subset_card_sdiff_le_card_add_le`, the cleanup
lemma). Let $X$ and $Y$ be finite nonempty subsets of an abelian group with
$|X + Y| \le D \min(|X|, |Y|)$, where $D \ge 1$, let $P$ be a finite set, $\rho > 0$ and
$\delta \le R(16 D^7, \rho / D)$. If at most $\delta |X| |Y|$ pairs of $X \times Y$ have their sum
outside $P$, then there are $X_0 \subseteq X$ and $Y_0 \subseteq Y$, each missing at most
$\rho \min(|X|, |Y|)$ elements, with $|X_0 + Y_0| \le |P| + \rho \min(|X|, |Y|)$.

**Theorem 6** (`AlmostAllBSG.exists_subset_card_add_le_pow_three_mul_div`, Lemma 2.7 of the
paper). Let $|A| = |B| = N$, $0 < \delta < 1/4$, and let $\Gamma \subseteq A \times B$ with
$|\Gamma| \ge (1 - \delta) N^2$ and $|A +_\Gamma B| \le KN$. Then there are $A' \subseteq A$ and
$B' \subseteq B$ with $|A'|, |B'| \ge (1 - \sqrt\delta) N$ and
$|A' + B'| \le K^3 N / (1 - 2\sqrt\delta)^2$.

**Theorem 7** (`AlmostAllBSG.almostAllBSG_iff_removal`, Proposition 3.1 of the paper). Let
$|A| = |B| = N$. The following are equivalent: every $\Gamma \subseteq A \times B$ with
$|\Gamma| \ge (1 - \delta) N^2$ admits $A' \subseteq A$, $B' \subseteq B$ and
$S \subseteq A + B$ with $|A'|, |B'| \ge (1 - \varepsilon) N$, $|S| \le \varepsilon N$ and
$A' + B' \subseteq (A +_\Gamma B) \cup S$; and for every $C$, if $a + b = c$ has at most
$\delta N^2$ solutions in $A \times B \times C$, then one can remove at most $\varepsilon N$
elements from each of $A$, $B$ and $C$ so that no solution remains.

In the rest of this section, $p$ is a prime, and `ArithmeticRemoval.HasPolynomialRemoval p C`
says that for every $m$ and $0 < \varepsilon \le 1$, the whole space $\mathbb{F}_p^m$ is
$(\varepsilon, (\varepsilon/3)^C)$-removable, in the sense of Theorem 4 with $X = \mathbb{F}_p^m$
and the threshold $(\varepsilon/3)^C$. The exponent of Fox and Lovász is $C_p = 1 + 1/c_p$, where

$$p^{1 - c_p} = \inf_{0 < x < 1} x^{-(p-1)/3} \left(1 + x + \cdots + x^{p-1}\right);$$

in Lean, `ArithmeticTriangleRemovalInVectorSpaces.c p` and
`ArithmeticTriangleRemovalInVectorSpaces.C p`.

**Theorem 8** (`AlmostAllBSG.exists_isAddFreimanIso_card_le`, Proposition 2.2 of the paper). Let
$X \subseteq \mathbb{F}_p^n$ be nonempty with $|X + X| \le K|X|$. Then for some $m$ there is a
linear map $\mathbb{F}_p^n \to \mathbb{F}_p^m$ that is a Freiman isomorphism of order 2 from $X$
onto its image, with $p^m \le pK^4|X|$.

**Theorem 9** (`AlmostAllBSG.ArithmeticRemoval.hasPolynomialRemoval_C`, Theorem 2.4 of the paper,
due to Fox and Lovász). `HasPolynomialRemoval p (C p)` holds. The proof applies Theorem 1 of
Fox and Lovász, from `ArithmeticTriangleRemovalInVectorSpaces`, to $A$, $B$ and $-C$.

**Theorem 10** (`AlmostAllBSG.ArithmeticRemoval.isRemovable_rpow_C`, Corollary 2.6 of the paper).
Every $X \subseteq \mathbb{F}_p^n$ with $|X + X| \le K|X|$, where $K \ge 1$, is
$(\varepsilon, (\varepsilon / (6pK^3))^{C_p})$-removable for $0 < \varepsilon \le 1$. More
generally, `HasPolynomialRemoval p C` gives the threshold $(\varepsilon / (6pK^3))^C$
(`AlmostAllBSG.ArithmeticRemoval.isRemovable_of_hasPolynomialRemoval`).

**Theorem 11**
(`AlmostAllBSG.VectorSpace.exists_subset_card_add_le_card_restrictedSumset_add_of_rpow`,
Theorem 1.1 of the paper in $\mathbb{F}_p^n$). The conclusion of Theorem 1 holds for subsets of
$\mathbb{F}_p^n$, $K \ge 1$ and $0 < \varepsilon \le 1/2$, with
$\delta = (\varepsilon / K)^{C_p (66 + \log_2 p) + 5}$ in place of $\Delta(K, \varepsilon)$. The
same holds with an explicit modulus `VectorSpace.delta p (C p) K ε` and $0 < \varepsilon \le 1$
(`AlmostAllBSG.VectorSpace.exists_subset_card_add_le_card_restrictedSumset_add`).

In the rest of this section, `IsAlmostAllBSGModulus ℤ K ε δ` says that the conclusion of
Theorem 1 holds in $\mathbb{Z}$ for every $\Gamma$ with $|\Gamma| \ge (1 - \delta) N^2$ and
$|A +_\Gamma B| \le KN$.

**Theorem 12** (`AlmostAllBSG.exists_counterexample`, Propositions 5.5 and 5.6 of the paper).
There is $d_0$ such that for every $d \ge d_0$ and $0 < \nu \le 1$ there are a finite
$A \subseteq \mathbb{Z}$ and $\Gamma \subseteq A \times A$ with
$|\Gamma| \ge (1 - 2^{-d^2/4}) |A|^2$ and $|A +_\Gamma A| \le (2 + \nu)|A|$ such that, with
$\varepsilon = \nu / d^{10d}$, every $A', B' \subseteq A$ with
$|A'|, |B'| \ge (1 - \varepsilon)|A|$ have $|A' + B'| > |A +_\Gamma A| + \varepsilon |A|$.

**Theorem 13** (`AlmostAllBSG.exists_forall_le_exp_of_isAlmostAllBSGModulus`, Theorem 1.4 of the
paper). There are an absolute $c > 0$ and $D_0$ such that if $K > 2$, $\varepsilon > 0$,
$D = \min(K - 2, 1)/\varepsilon \ge D_0$ and `IsAlmostAllBSGModulus ℤ K ε δ`, then

$$\delta \le \exp\left(-c\, \frac{\log^2 D}{(\log \log D)^2}\right).$$

So in $\mathbb{Z}$ the modulus of Theorem 2 cannot be polynomial in $\varepsilon$ and $K - 2$.

[Solution.lean](AlmostAllBSGPalomar/Solution.lean) proves the statements of
[Challenge.lean](AlmostAllBSGPalomar/Challenge.lean), which use the library names with a prime,
by the library theorems.

## The counterexample

The paper builds the counterexample from a discretized thin spherical shell. The Lean proof works
with the lattice points `latticeShell d M η` of the shell $(1 - \eta) M < |z| \le M$ in
$\mathbb{Z}^d$, with the caps in the direction of the first coordinate cut off. The three-term
progressions of the shell are few, because the midpoint of two shell points at distance $r$ lies
at depth about $r^2 / M$. Lemma 5.4 of the paper, that the sumset of almost all of the shell is
almost all of its sumset, is proved for the lattice points by counting lens-shaped intersections
of two shells against volumes, at a number of dyadic scales that depends only on $d$. The lattice
points are read as integers through their digits in base $10M$, which is a Freiman isomorphism of
order 2 on the shell, and the resulting set is padded by a long interval to bring its doubling
down to $2 + \nu$.

## Files

| Files in `AlmostAllBSG/` | Contents |
| --- | --- |
| `ArithmeticRemoval/TripartiteGraph.lean` | The tripartite graph of Král, Serra and Vena attached to $a + b = c$ |
| `ArithmeticRemoval.lean` | $R(K, \varepsilon)$, removability and Theorem 4 |
| `Cleanup.lean` | Theorem 5 and an elementary covering bound |
| `AbelianGroup.lean` | $\Delta(L, \eta)$, the restricted sumset and Theorems 1, 2, 3, 6 and 7 |
| `FreimanModel.lean` | Theorem 8 |
| `VectorSpace.lean` | `HasPolynomialRemoval`, the polynomial modulus and Theorems 9, 10 and 11 |
| `EuclideanSpace/Volume.lean` | Volumes of balls and of slabs of annuli in Euclidean space |
| `EuclideanSpace/LatticePoint.lean` | Counting lattice points by volume |
| `Shell/Basic.lean` | The lattice points of a thin shell, and its trimmed version |
| `Shell/Progression.lean` | Few three-term progressions in the shell |
| `Shell/Lens.lean` | The lower bound on the intersection of two shells |
| `Shell/Size.lean` | The sizes of the shell, of its caps and of its outer layer |
| `Shell/Sumset.lean` | Lemma 5.4 of the paper for the lattice points of the shell |
| `Digits.lean` | Reading lattice points as integers in base $10M$ |
| `Padding.lean` | Padding a set of integers by an interval to bring its doubling close to 2 |
| `Counterexample.lean` | The counterexample with explicit conditions on its parameters |
| `NonPolynomial.lean` | `IsAlmostAllBSGModulus` and Theorems 12 and 13 |

[formalization.yaml](formalization.yaml) records the sources, the differences from them, the scope,
and the use of AI coding agents.

## Verification

`Challenge.lean` imports only the Mathlib modules `Mathlib.Analysis.SpecialFunctions.Log.Base`,
`Mathlib.Combinatorics.Additive.FreimanHom` and
`Mathlib.Combinatorics.SimpleGraph.Triangle.Removal`. It repeats the library definitions of
`ArithmeticRemoval.removalConst`, `ArithmeticRemoval.IsRemovable`,
`ArithmeticRemoval.HasPolynomialRemoval`, `delta`, `restrictedSumset`, `VectorSpace.delta` and
`IsAlmostAllBSGModulus`, and the definitions `ArithmeticTriangleRemovalInVectorSpaces.c` and
`ArithmeticTriangleRemovalInVectorSpaces.C` of the formalization of Fox and Lovász. It states
Theorems 1 to 13 and the positivity statements as
`exists_subset_card_add_le_card_restrictedSumset_add'`,
`exists_forall_exists_subset_card_add_le_card_restrictedSumset_add'`,
`exists_subset_card_sdiff_le_card_add_le_of_card_le'`, `delta_pos'`,
`ArithmeticRemoval.exists_subset_card_sdiff_le_forall_add_ne'`,
`ArithmeticRemoval.removalConst_pos'`, `Cleanup.exists_subset_card_sdiff_le_card_add_le'`,
`exists_subset_card_add_le_pow_three_mul_div'`, `almostAllBSG_iff_removal'`,
`exists_isAddFreimanIso_card_le'`, `ArithmeticRemoval.hasPolynomialRemoval_C'`,
`ArithmeticRemoval.isRemovable_rpow_C'`, `ArithmeticRemoval.isRemovable_of_hasPolynomialRemoval'`,
`VectorSpace.exists_subset_card_add_le_card_restrictedSumset_add'`,
`VectorSpace.exists_subset_card_add_le_card_restrictedSumset_add_of_rpow'`,
`exists_counterexample'` and `exists_forall_le_exp_of_isAlmostAllBSGModulus'` with `sorry`.
`comparator.json` names these theorems, `AlmostAllBSGPalomar.Challenge` and
`AlmostAllBSGPalomar.Solution` as the modules to compare, and `propext`, `Classical.choice` and
`Quot.sound` as the permitted axioms. The two modules sit in `AlmostAllBSGPalomar/` rather than at
the root, so that they do not clash with the `Challenge` and `Solution` modules of other Palomar
submissions.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`. The project depends on `ArithmeticTriangleRemovalInVectorSpaces` through a
path dependency, so that repository must be checked out next to this one.

```sh
lake exe cache get
lake build
```

The default build includes the library and the solution. `lake build Challenge` builds the
statements, with the expected `sorry` warnings.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
