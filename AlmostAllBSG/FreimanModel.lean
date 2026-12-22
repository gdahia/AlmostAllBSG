/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Linear maps for models of sets of small doubling in `Fin n → ZMod p`

A uniformly random linear map `(Fin n → ZMod p) → (Fin m → ZMod p)` sends a fixed nonzero vector to
`0` with probability `1 / p ^ m`. Hence a set `S` of fewer than `p ^ m` nonzero vectors avoids the
kernel of some linear map to `Fin m → ZMod p`. With the Plünnecke–Ruzsa inequality, which bounds the
sizes of the sum and difference sets of a set of small doubling, this gives the dense models of
`AlmostAllBSG.VectorSpace`.

## Main statements

* `AlmostAllBSG.card_nsmul_sub_nsmul_le`: the Plünnecke–Ruzsa inequality with a real doubling
  constant.
* `AlmostAllBSG.exists_linearMap_forall_ne_zero`: a set of fewer than `p ^ m` nonzero vectors avoids
  the kernel of some linear map to `Fin m → ZMod p`.
-/

@[expose] public section

open Finset Matrix
open scoped Pointwise

namespace AlmostAllBSG

section AddCommGroup

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {X : Finset G} {K : ℝ}

/-- A nonempty set with `#(X + X) ≤ K * #X` has `K ≥ 1`. -/
lemma one_le_of_card_add_le (hX : X.Nonempty) (hXX : #(X + X) ≤ K * #X) : 1 ≤ K := by
  nlinarith [(by exact_mod_cast hX.card_pos : (0 : ℝ) < #X),
    (by exact_mod_cast card_le_card_add_left hX : (#X : ℝ) ≤ #(X + X))]

/-- The **Plünnecke–Ruzsa inequality** with a real doubling constant: a nonempty set with
`#(X + X) ≤ K * #X` has `#(m • X - n • X) ≤ K ^ (m + n) * #X`. -/
lemma card_nsmul_sub_nsmul_le (hX : X.Nonempty) (hXX : #(X + X) ≤ K * #X) (m n : ℕ) :
    #(m • X - n • X) ≤ K ^ (m + n) * #X := by
  have h := (NNRat.cast_le (K := ℝ)).2 (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hX X m n)
  push_cast at h
  grw [h, div_le_iff₀ (by exact_mod_cast hX.card_pos) |>.2 hXX]

end AddCommGroup

variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

/-- Multiplication by a nonzero vector `v` is a surjective additive map from matrices to vectors:
the matrix `vecMulVec w (Pi.single j (v j)⁻¹)` sends `v` to `w` when `v j ≠ 0`. -/
private lemma mulVec_addMonoidHomLeft_surjective {v : Fin n → ZMod p} (hv : v ≠ 0) :
    Function.Surjective (mulVec.addMonoidHomLeft (m := Fin m) v) := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by simpa [funext_iff] using hv
  intro w
  refine ⟨vecMulVec w (Pi.single j (v j)⁻¹), ?_⟩
  ext i
  simp [vecMulVec_mulVec, single_dotProduct, hj]

/-- The matrices that vanish at a fixed nonzero vector are a proportion `1 / p ^ m` of all
matrices. -/
private lemma card_filter_mulVec_eq_zero_mul {v : Fin n → ZMod p} (hv : v ≠ 0) :
    #{M : Matrix (Fin m) (Fin n) (ZMod p) | M *ᵥ v = 0} * p ^ m =
      Fintype.card (Matrix (Fin m) (Fin n) (ZMod p)) := by
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype, funext_iff] using
    AddSubgroup.card_ker_mul_card_of_surjective (mulVec_addMonoidHomLeft_surjective (m := m) hv)

/-- A set `S` of fewer than `p ^ m` nonzero vectors of `Fin n → ZMod p` avoids the kernel of some
linear map `(Fin n → ZMod p) → (Fin m → ZMod p)`. The proof counts the linear maps that vanish at a
fixed nonzero vector: they are a proportion `1 / p ^ m` of all of them. -/
lemma exists_linearMap_forall_ne_zero {S : Finset (Fin n → ZMod p)} (h0 : 0 ∉ S)
    (hS : #S < p ^ m) :
    ∃ f : (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p), ∀ s ∈ S, f s ≠ 0 := by
  suffices ∃ M : Matrix (Fin m) (Fin n) (ZMod p), ∀ s ∈ S, M *ᵥ s ≠ 0 by
    obtain ⟨M, hM⟩ := this
    exact ⟨M.toLin', by simpa using hM⟩
  by_contra! h
  have hsub : (univ : Finset (Matrix (Fin m) (Fin n) (ZMod p))) ⊆
      S.biUnion fun s ↦ {M | M *ᵥ s = 0} := by
    intro M _
    simpa using h M
  have hcard := Nat.mul_le_mul_right (p ^ m) (card_le_card hsub)
  grw [card_biUnion_le, sum_mul,
    sum_const_nat fun s hs ↦ card_filter_mulVec_eq_zero_mul (ne_of_mem_of_not_mem hs h0),
    card_univ] at hcard
  grind [Nat.mul_lt_mul_of_pos_right hS (Fintype.card_pos (α := Matrix (Fin m) (Fin n) (ZMod p)))]

end AlmostAllBSG
