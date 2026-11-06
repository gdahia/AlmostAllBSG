/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AlmostAllBSG.EuclideanSpace.LatticePoint

/-!
# Lattice points in a thin spherical shell

Shao's proof of Theorem 1.4 discretizes the shell `{x | 1 - η ≤ ‖x‖ ∧ ‖x‖ ≤ 1}` of
`EuclideanSpace ℝ (Fin d)`, with its two caps in the direction of the first coordinate cut off. We
work directly with the lattice points of the dilated shell: `latticeShell d M η` is the set of
`z : Fin d → ℤ` with `(1 - η) * M ≤ ‖toE z‖ ≤ M`, and `trimmedShell d M η κ` keeps those with
`|z 0| ≤ (1 - κ) * M`.

## Main definitions

* `AlmostAllBSG.Shell.latticeShell d M η`: the lattice points of the shell of radii `(1 - η) * M`
  and `M`.
* `AlmostAllBSG.Shell.trimmedShell d M η κ`: the lattice points of the shell with
  `|z 0| ≤ (1 - κ) * M`.

## Main statements

* `AlmostAllBSG.Shell.mem_latticeShell`: a lattice point lies in the shell when its norm lies
  between `(1 - η) * M` and `M`.
* `AlmostAllBSG.Shell.neg_mem_latticeShell`, `AlmostAllBSG.Shell.neg_mem_trimmedShell`: both shells
  are symmetric.
-/

@[expose] public section

open Finset

namespace AlmostAllBSG.Shell

variable {d M : ℕ} {η κ : ℝ} {z : Fin d → ℤ}

/-- A coordinate of a lattice point is at most its norm in absolute value. -/
lemma abs_le_norm_toE (z : Fin d → ℤ) (i : Fin d) : |(z i : ℝ)| ≤ ‖toE z‖ := by
  simpa using PiLp.norm_apply_le (toE z) i

/-- The lattice points `z : Fin d → ℤ` with `(1 - η) * M ≤ ‖toE z‖ ≤ M`. -/
noncomputable def latticeShell (d M : ℕ) (η : ℝ) : Finset (Fin d → ℤ) :=
  {z ∈ Fintype.piFinset fun _ ↦ Icc (-(M : ℤ)) M | (1 - η) * M ≤ ‖toE z‖ ∧ ‖toE z‖ ≤ M}

/-- A lattice point lies in the shell when its norm lies between `(1 - η) * M` and `M`. -/
lemma mem_latticeShell : z ∈ latticeShell d M η ↔ (1 - η) * M ≤ ‖toE z‖ ∧ ‖toE z‖ ≤ M := by
  rw [latticeShell, mem_filter, and_iff_right_iff_imp, Fintype.mem_piFinset]
  rintro ⟨-, h⟩ i
  rw [mem_Icc, ← abs_le, ← Int.cast_le (R := ℝ)]
  push_cast
  grw [abs_le_norm_toE z i, h]

/-- The shell is symmetric. -/
lemma neg_mem_latticeShell (hz : z ∈ latticeShell d M η) : -z ∈ latticeShell d M η := by
  simpa [mem_latticeShell] using hz

/-- The lattice points `z` of `latticeShell d M η` with `|z 0| ≤ (1 - κ) * M`: the shell with its
two caps in the direction of the first coordinate cut off. -/
noncomputable def trimmedShell (d M : ℕ) [NeZero d] (η κ : ℝ) : Finset (Fin d → ℤ) :=
  {z ∈ latticeShell d M η | |(z 0 : ℝ)| ≤ (1 - κ) * M}

variable [NeZero d]

/-- A lattice point lies in the trimmed shell when it lies in the shell and its first coordinate is
at most `(1 - κ) * M` in absolute value. -/
lemma mem_trimmedShell :
    z ∈ trimmedShell d M η κ ↔ z ∈ latticeShell d M η ∧ |(z 0 : ℝ)| ≤ (1 - κ) * M :=
  mem_filter

/-- The trimmed shell lies in the shell. -/
lemma trimmedShell_subset : trimmedShell d M η κ ⊆ latticeShell d M η :=
  filter_subset _ _

/-- The trimmed shell is symmetric. -/
lemma neg_mem_trimmedShell (hz : z ∈ trimmedShell d M η κ) : -z ∈ trimmedShell d M η κ := by
  rw [mem_trimmedShell] at hz ⊢
  obtain ⟨hz, h0⟩ := hz
  exact ⟨neg_mem_latticeShell hz, by simpa using h0⟩

end AlmostAllBSG.Shell
