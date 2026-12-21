/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module -- shake: keep-all

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import AlmostAllBSG.AbelianGroup
public import ArithmeticTriangleRemovalInVectorSpaces.MulticoloredSumFree.Exponent
import AlmostAllBSG.NonPolynomial
import AlmostAllBSG.VectorSpace

/-!
# On an almost all version of the Balog–Szemerédi–Gowers theorem

The statements of `Challenge.lean`, which are the results of the library with the same names
without the primes. The definitions `ArithmeticRemoval.removalConst`, `delta` and
`restrictedSumset` are those of the library, and `ArithmeticTriangleRemovalInVectorSpaces.c` and
`ArithmeticTriangleRemovalInVectorSpaces.C` are those of the formalization of Fox and Lovász.
-/

public section

open Finset Real
open scoped Pointwise

namespace AlmostAllBSG

/-- **Theorem 1.1** of Shao, the almost-all Balog–Szemerédi–Gowers theorem. Let `A` and `B` be
subsets of an abelian group with `#A = #B = N`, let `K ≥ 1` and `0 < ε ≤ 1`, and let
`Γ ⊆ A ×ˢ B` have at least `(1 - delta K ε) * N ^ 2` pairs. If
`#(restrictedSumset Γ) ≤ K * N`, then there are `A' ⊆ A` and `B' ⊆ B` with at least
`(1 - ε) * N` elements each such that `#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`. -/
theorem exists_subset_card_add_le_card_restrictedSumset_add' {G : Type*} [AddCommGroup G]
    [DecidableEq G] {A B : Finset G} {Γ : Finset (G × G)} {N : ℕ} {K ε : ℝ} (hA : #A = N)
    (hB : #B = N) (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hΓ : Γ ⊆ A ×ˢ B)
    (hΓcard : (1 - delta K ε) * N ^ 2 ≤ #Γ) (hS : #(restrictedSumset Γ) ≤ K * N) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧
      #(A' + B') ≤ #(restrictedSumset Γ) + ε * N :=
  exists_subset_card_add_le_card_restrictedSumset_add hA hB hK hε hε₁ hΓ hΓcard hS

/-- **Theorem 1.1** of Shao in `Fin n → ZMod p` with `δ = (ε / K) ^ O_p(1)`. Let `A` and `B` be
subsets of `Fin n → ZMod p` with `#A = #B = N`, let `K ≥ 1` and `0 < ε ≤ 1 / 2`, and let
`Γ ⊆ A ×ˢ B` have at least `(1 - (ε / K) ^ (C p * (66 + logb 2 p) + 5)) * N ^ 2` pairs. If
`#(restrictedSumset Γ) ≤ K * N`, then there are `A' ⊆ A` and `B' ⊆ B` with at least
`(1 - ε) * N` elements each such that `#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`. -/
theorem VectorSpace.exists_subset_card_add_le_card_restrictedSumset_add_of_rpow' {p : ℕ}
    [Fact p.Prime] {n : ℕ} {A B : Finset (Fin n → ZMod p)}
    {Γ : Finset ((Fin n → ZMod p) × (Fin n → ZMod p))} {N : ℕ} {K ε : ℝ} (hA : #A = N)
    (hB : #B = N) (hK : 1 ≤ K) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hΓ : Γ ⊆ A ×ˢ B)
    (hΓcard : (1 - (ε / K) ^ (ArithmeticTriangleRemovalInVectorSpaces.C p *
      (66 + Real.logb 2 p) + 5)) * N ^ 2 ≤ #Γ)
    (hS : #(restrictedSumset Γ) ≤ K * N) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧
      #(A' + B') ≤ #(restrictedSumset Γ) + ε * N :=
  VectorSpace.exists_subset_card_add_le_card_restrictedSumset_add_of_rpow hA hB hK hε hε₁ hΓ
    hΓcard hS

/-- **Theorem 1.4** of Shao. In Theorem 1.1 for `G = ℤ`, the modulus `δ` cannot depend
polynomially on `ε` and `K - 2`: there is an absolute `c > 0` such that if `K > 2`, `ε > 0`,
`D = min (K - 2) 1 / ε` is large enough, and for all `A` and `B` with `#A = #B = N` and all
`Γ ⊆ A ×ˢ B` with at least `(1 - δ) * N ^ 2` pairs and `#(restrictedSumset Γ) ≤ K * N` there are
`A' ⊆ A` and `B' ⊆ B` with at least `(1 - ε) * N` elements each such that
`#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`, then `δ ≤ exp (-c * log D ^ 2 / log (log D) ^ 2)`. -/
theorem exists_forall_le_exp_of_forall_exists_subset_card_add_le_card_restrictedSumset_add' :
    ∃ c > (0 : ℝ), ∃ D₀ : ℝ, ∀ K ε δ : ℝ, 2 < K → 0 < ε → D₀ ≤ min (K - 2) 1 / ε →
      (∀ (A B : Finset ℤ) (Γ : Finset (ℤ × ℤ)) (N : ℕ), #A = N → #B = N → Γ ⊆ A ×ˢ B →
        (1 - δ) * N ^ 2 ≤ #Γ → #(restrictedSumset Γ) ≤ K * N →
          ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧
            #(A' + B') ≤ #(restrictedSumset Γ) + ε * N) →
        δ ≤ exp (-c * log (min (K - 2) 1 / ε) ^ 2 / log (log (min (K - 2) 1 / ε)) ^ 2) :=
  exists_forall_le_exp_of_forall_exists_subset_card_add_le_card_restrictedSumset_add

end AlmostAllBSG
