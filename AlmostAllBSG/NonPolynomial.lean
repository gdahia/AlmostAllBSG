/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AlmostAllBSG.AbelianGroup
import AlmostAllBSG.Counterexample

/-!
# The almost-all Balog–Szemerédi–Gowers theorem in `ℤ` has no polynomial bounds

Theorem 1.4 of Shao: in `ℤ`, the modulus `δ` of Theorem 1.1 cannot depend polynomially on `ε` and
`K - 2`. More precisely, there is an absolute `c > 0` such that if `δ` works in Theorem 1.1 for
`K > 2` and `ε > 0`, and `D = min (K - 2) 1 / ε` is large, then `δ ≤ exp (-c * log D ^ 2)`.

We choose the parameters of `AlmostAllBSG.exists_counterexample_of_le` as functions of the dimension
`d`: the shell has relative thickness `η = 1 / 2 ^ (4 * d)`, its caps have constant height
`κ = 1 / 2 ^ 50`, and `K = 6 * d` dyadic scales suffice. The other parameters are
`ε₀ = 1 / 2 ^ (15 * d)`, `θ = 1 / 2 ^ (9 * d)`, `μ = 1 / 2 ^ (35 * d)` and `Λ = 2 ^ (9 * d)`. We
bound the volumes of the unit balls by `(2 / d) ^ d ≤ unitBallVolume d ≤ 2 * unitBallVolume (d - 1)`
and `unitBallVolume (d - 1) ≤ 2 ^ (d - 1) * unitBallVolume d`, and every polynomial factor in `d`
by `2 ^ d` for large `d`. The resulting counterexample has `δ = 1 / 2 ^ (d ^ 2)` and
`ε = ν / 2 ^ (45 * d)`. Since `45 * log 2 < 32`, taking `d = ⌊log D / 32⌋₊` gives Theorem 1.4 with
`c = log 2 / 4096`.

## Main definitions

* `AlmostAllBSG.IsAlmostAllBSGModulus G K ε δ`: the conclusion of Theorem 1.1 of Shao holds in `G`
  with the constants `K`, `ε` and `δ`.

## Main statements

* `AlmostAllBSG.exists_counterexample`: for every large `d` and `0 < ν ≤ 1`, a counterexample in `ℤ`
  to Theorem 1.1 with `K = 2 + ν`, `δ = 1 / 2 ^ (d ^ 2)` and `ε = ν / 2 ^ (45 * d)`.
* `AlmostAllBSG.lt_of_isAlmostAllBSGModulus`: a counterexample to Theorem 1.1 bounds every modulus.
* `AlmostAllBSG.exists_forall_le_exp_of_isAlmostAllBSGModulus`: Theorem 1.4 of Shao, stated through
  `AlmostAllBSG.IsAlmostAllBSGModulus`.
* `AlmostAllBSG.exists_forall_le_exp_of_forall_exists_subset_card_add_le_card_restrictedSumset_add`:
  Theorem 1.4 of Shao.
-/

@[expose] public section

open Filter Finset Real
open scoped Pointwise

namespace AlmostAllBSG

/-- The conclusion of **Theorem 1.1** of Shao holds in `G` with the constants `K`, `ε` and `δ`: for
all `A` and `B` with `#A = #B = N` and all `Γ ⊆ A ×ˢ B` with at least `(1 - δ) * N ^ 2` pairs and
`#(restrictedSumset Γ) ≤ K * N`, there are `A' ⊆ A` and `B' ⊆ B` with at least `(1 - ε) * N`
elements each such that `#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`. -/
def IsAlmostAllBSGModulus (G : Type*) [AddCommGroup G] [DecidableEq G] (K ε δ : ℝ) : Prop :=
  ∀ ⦃A B : Finset G⦄ ⦃Γ : Finset (G × G)⦄ ⦃N : ℕ⦄, #A = N → #B = N → Γ ⊆ A ×ˢ B →
    (1 - δ) * N ^ 2 ≤ #Γ → #(restrictedSumset Γ) ≤ K * N →
      ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧
        #(A' + B') ≤ #(restrictedSumset Γ) + ε * N

/-! ### Inequalities in the dimension -/

/-- For `r > 1`, eventually `c * d ^ i < r ^ d`. -/
private lemma eventually_mul_pow_lt_pow (c : ℝ) (i : ℕ) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ d : ℕ in atTop, c * d ^ i < r ^ d := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt i hr).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (|c| + 1)))] with d hd
  rw [div_lt_div_iff₀ (pow_pos (by linarith) d) (by positivity)] at hd
  nlinarith [le_abs_self c, (by positivity : (0 : ℝ) ≤ d ^ i)]

/-- `16 ^ d = (2 ^ d) ^ 4`. -/
private lemma sixteen_pow_eq (d : ℕ) : (16 : ℝ) ^ d = (2 ^ d) ^ 4 := by
  rw [← pow_mul, pow_mul']
  norm_num

/-- For `1 ≤ d`, the volume of the unit ball in dimension `d` is at least `(2 / d) ^ d`. -/
private lemma two_div_pow_le_unitBallVolume {d : ℕ} (hd : 1 ≤ d) :
    (2 / d) ^ d ≤ unitBallVolume d := by
  grw [← two_div_sqrt_pow_le_unitBallVolume hd, sqrt_le_self_iff.2 (.inr (by exact_mod_cast hd))]

/-! ### The parameters of the counterexample -/

/-- The relative thickness `η = 1 / 2 ^ (4 * d)` of the shell in dimension `d`. -/
private noncomputable def thickness (d : ℕ) : ℝ := 1 / 2 ^ (4 * d)

/-- The height `κ = 1 / 2 ^ 50` of the caps cut off from the shell. -/
private noncomputable def capHeight : ℝ := 1 / 2 ^ 50

/-- The robust sumset threshold `ε₀ = 1 / 2 ^ (15 * d)` in dimension `d`. -/
private noncomputable def sumsetThreshold (d : ℕ) : ℝ := 1 / 2 ^ (15 * d)

/-- The endpoint window `θ = 1 / 2 ^ (9 * d)` in dimension `d`. -/
private noncomputable def endpointWindow (d : ℕ) : ℝ := 1 / 2 ^ (9 * d)

/-- The proportion `μ = 1 / 2 ^ (35 * d)` of the set near its left end in dimension `d`. -/
private noncomputable def leftProportion (d : ℕ) : ℝ := 1 / 2 ^ (35 * d)

/-- The interval length ratio `Λ = 2 ^ (9 * d)` in dimension `d`. -/
private noncomputable def lengthRatio (d : ℕ) : ℝ := 2 ^ (9 * d)

/-- The thickness of the shell is positive. -/
private lemma thickness_pos (d : ℕ) : 0 < thickness d := by
  rw [thickness]
  positivity

/-- The thickness of the shell is at most `1 / 4`. -/
private lemma thickness_le {d : ℕ} (hd : 1 ≤ d) : thickness d ≤ 1 / 4 := by
  rw [thickness]
  grw [← pow_le_pow_right₀ one_le_two (by grind : 4 ≤ 4 * d)]
  norm_num

/-- The height of the caps is positive. -/
private lemma capHeight_pos : 0 < capHeight := by
  rw [capHeight]
  positivity

/-- The height of the caps is at most `1 / 2`. -/
private lemma capHeight_le : capHeight ≤ 1 / 2 := by
  rw [capHeight]
  norm_num

/-- The robust sumset threshold is at most `1 / 5`. -/
private lemma sumsetThreshold_le {d : ℕ} (hd : 1 ≤ d) : sumsetThreshold d ≤ 1 / 5 := by
  rw [sumsetThreshold]
  grw [← pow_le_pow_right₀ one_le_two (by grind : 15 ≤ 15 * d)]
  norm_num

/-- The `6 * d` dyadic scales suffice: eventually `800 * d * 2 ^ d < η * 2 ^ (6 * d)`. -/
private lemma eventually_lt_thickness_mul_two_pow :
    ∀ᶠ d : ℕ in atTop, 800 * d * 2 ^ d < thickness d * 2 ^ (6 * d) := by
  filter_upwards [eventually_mul_pow_lt_pow 800 1 one_lt_two] with d hd
  rw [pow_one] at hd
  rw [thickness, pow_mul', pow_mul']
  field_simp
  nlinarith [mul_lt_mul_of_pos_right hd (by positivity : (0 : ℝ) < (2 ^ d) ^ 5)]

/-- The robust sumset threshold `ε₀` is small enough for the `6 * d` dyadic scales. -/
private lemma eventually_mul_le_thickness_sq :
    ∀ᶠ d : ℕ in atTop,
      sumsetThreshold d * (2880 * (6 * d : ℕ) * 12 ^ d * (400 * d * 2 ^ d) ^ 2) ≤
        thickness d ^ 2 := by
  filter_upwards [eventually_mul_pow_lt_pow (2880 * 6 * 400 ^ 2) 3 one_lt_two] with d hd
  have h₁₂ : (12 : ℝ) ^ d ≤ (2 ^ d) ^ 4 := by
    grw [← sixteen_pow_eq, (by norm_num : (12 : ℝ) ≤ 16)]
  rw [sumsetThreshold, thickness, pow_mul', pow_mul']
  push_cast
  field_simp
  nlinarith [mul_le_mul hd.le h₁₂ (by positivity) (by positivity),
    (by positivity : (0 : ℝ) ≤ (2 ^ d) ^ 2)]

/-- The caps are small compared to the robust sumset threshold `ε₀`. -/
private lemma mul_sqrt_pow_le {d : ℕ} (hd : 3 ≤ d) :
    16 * capHeight * unitBallVolume (d - 1) * √(2 * capHeight) ^ (d - 1) ≤
      sumsetThreshold d * thickness d * unitBallVolume d := by
  have hV := unitBallVolume_le_two_pow_mul (by grind : 2 ≤ d - 1)
  rw [Nat.sub_add_cancel (by grind)] at hV
  rw [capHeight]
  have hκ : √(2 * (1 / 2 ^ 50)) ≤ 1 / 2 ^ 24 := by
    rw [sqrt_le_left (by positivity)]
    norm_num
  have := unitBallVolume_pos d
  grw [hV, hκ, pow_le_pow_right₀ one_le_two (Nat.sub_le d 1)]
  rw [pow_sub₀ _ (by positivity) (by grind : 1 ≤ d), sumsetThreshold, thickness, pow_mul',
    pow_mul', one_div_pow, pow_right_comm _ 24 d]
  field_simp
  nlinarith [one_le_pow₀ (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ d) (n := 4)]

/-- The endpoint window `θ` is narrow enough. -/
private lemma eventually_mul_endpointWindow_le :
    ∀ᶠ d : ℕ in atTop, 40 * 16 ^ (d + 1) * d * endpointWindow d ≤ thickness d := by
  filter_upwards [eventually_mul_pow_lt_pow 640 1 one_lt_two] with d hd
  rw [pow_one] at hd
  rw [pow_succ, sixteen_pow_eq, endpointWindow, thickness, pow_mul', pow_mul']
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hd.le (by positivity : (0 : ℝ) ≤ (2 ^ d) ^ 8)]

/-- The interval length ratio `Λ` is large enough. -/
private lemma eventually_le_lengthRatio_mul :
    ∀ᶠ d : ℕ in atTop, 4 * 16 ^ (d + 1) * d ≤ lengthRatio d * thickness d := by
  filter_upwards [eventually_mul_pow_lt_pow 64 1 one_lt_two] with d hd
  rw [pow_one] at hd
  rw [pow_succ, sixteen_pow_eq, lengthRatio, thickness, pow_mul', pow_mul']
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hd.le (by positivity : (0 : ℝ) ≤ (2 ^ d) ^ 8)]

/-- The shell has few three-term progressions: eventually
`4 * (3 * √(2 * η)) ^ d ≤ 1 / 2 ^ (d ^ 2) * η * unitBallVolume d`. -/
private lemma eventually_four_mul_pow_le :
    ∀ᶠ d : ℕ in atTop,
      4 * (3 * √(2 * thickness d)) ^ d ≤ 1 / 2 ^ (d ^ 2) * thickness d * unitBallVolume d := by
  filter_upwards [eventually_mul_pow_lt_pow 96 1 one_lt_two, eventually_ge_atTop 2] with d hd h₂
  rw [pow_one] at hd
  have h₉₆ : (96 * d : ℝ) ^ d ≤ (2 ^ d) ^ d := pow_le_pow_left₀ (by positivity) hd.le d
  rw [mul_pow, (by norm_num : (96 : ℝ) = 16 * 6), mul_pow, sixteen_pow_eq] at h₉₆
  rw [thickness, pow_mul']
  have hη : 3 * √(2 * (1 / (2 ^ d) ^ 4)) ≤ 6 / (2 ^ d) ^ 2 := by
    rw [← le_div_iff₀' three_pos, sqrt_le_left (by positivity)]
    field_simp
    norm_num
  grw [hη, ← two_div_pow_le_unitBallVolume (by grind)]
  rw [sq d, pow_mul (2 : ℝ) d d, div_pow, div_pow, pow_right_comm _ 2 d]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h₂ : (2 : ℝ) ^ 2 ≤ 2 ^ d)
    (by positivity : (0 : ℝ) ≤ 6 ^ d * (2 ^ d) ^ 3 * d ^ d)]

/-- A proportion `μ` of the set lies near its left end. -/
private lemma eventually_mul_le_min :
    ∀ᶠ d : ℕ in atTop, 8 * d * thickness d * unitBallVolume d * leftProportion d ≤
      endpointWindow d * unitBallVolume (d - 1) * √capHeight ^ (d - 3) *
        min capHeight (thickness d) := by
  filter_upwards [eventually_mul_pow_lt_pow (2 ^ 54) 1 one_lt_two, eventually_ge_atTop 3]
    with d hd h₃
  rw [pow_one] at hd
  have hV := unitBallVolume_succ_le (d - 1)
  rw [Nat.sub_add_cancel (by grind)] at hV
  have hmin : capHeight * thickness d ≤ min capHeight (thickness d) :=
    le_min (mul_le_of_le_one_right capHeight_pos.le (by linarith [thickness_le (by grind : 1 ≤ d)]))
      (mul_le_of_le_one_left (thickness_pos d).le (by linarith [capHeight_le]))
  have := unitBallVolume_pos (d - 1)
  simp only [capHeight, thickness, leftProportion, endpointWindow] at hmin ⊢
  grw [hV, ← hmin]
  rw [(by norm_num : (1 : ℝ) / 2 ^ 50 = (1 / 2 ^ 25) ^ 2), sqrt_sq (by positivity)]
  grw [← pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.sub_le d 3)]
  rw [pow_mul', pow_mul', pow_mul', one_div_pow, pow_right_comm _ 25 d]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hd.le (by positivity : (0 : ℝ) ≤ (2 ^ d) ^ 25)]

/-- The threshold `ε = ν / 2 ^ (45 * d)` is small compared to `ε₀` and `μ`. -/
private lemma eventually_mul_le_mul_min :
    ∀ᶠ d : ℕ in atTop, ∀ ν : ℝ, 0 < ν →
      240 * (lengthRatio d + 1) * (ν / 2 ^ (45 * d)) ≤
        ν * min (sumsetThreshold d / 2) (leftProportion d) := by
  filter_upwards [eventually_mul_pow_lt_pow 480 0 one_lt_two] with d hd ν hν
  rw [pow_zero, mul_one] at hd
  rw [lengthRatio, sumsetThreshold, leftProportion, pow_mul', pow_mul', pow_mul', pow_mul',
    min_eq_right ?_]
  · field_simp
    nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ 2 ^ d) (n := 9)]
  · field_simp
    nlinarith [le_self_pow₀ (by linarith : (1 : ℝ) ≤ 2 ^ d) (by norm_num : 20 ≠ 0)]

/-- **The counterexample** for large `d`. For every large `d` and `0 < ν ≤ 1` there are `A ⊆ ℤ` and
`Γ ⊆ A ×ˢ A` with at least `(1 - 1 / 2 ^ (d ^ 2)) * #A ^ 2` pairs and
`#(restrictedSumset Γ) ≤ (2 + ν) * #A`, such that every `A', B' ⊆ A` with at least `(1 - ε) * #A`
elements each, where `ε = ν / 2 ^ (45 * d)`, have `#(restrictedSumset Γ) + ε * #A < #(A' + B')`. -/
lemma exists_counterexample :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ ν : ℝ, 0 < ν → ν ≤ 1 →
      ∃ A : Finset ℤ, ∃ Γ ⊆ A ×ˢ A, (1 - 1 / (2 : ℝ) ^ (d ^ 2)) * #A ^ 2 ≤ #Γ ∧
        #(restrictedSumset Γ) ≤ (2 + ν) * #A ∧
          ∀ A' ⊆ A, ∀ B' ⊆ A, (1 - ν / 2 ^ (45 * d)) * #A ≤ #A' →
            (1 - ν / 2 ^ (45 * d)) * #A ≤ #B' →
              #(restrictedSumset Γ) + ν / 2 ^ (45 * d) * #A < #(A' + B') := by
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop 3, eventually_lt_thickness_mul_two_pow,
    eventually_mul_le_thickness_sq, eventually_mul_endpointWindow_le,
    eventually_le_lengthRatio_mul, eventually_four_mul_pow_le, eventually_mul_le_min,
    eventually_mul_le_mul_min] with d h₃ hK hε₀ hθ hΛ hδ hμ hεΛ
  intro ν hν hν₁
  exact exists_counterexample_of_le h₃ (thickness_pos d) (thickness_le (by grind)) hK hε₀
    (sumsetThreshold_le (by grind)) capHeight_pos capHeight_le (mul_sqrt_pow_le h₃)
    (by rw [endpointWindow]; positivity) hθ hΛ hδ hμ hν hν₁ (by positivity) (hεΛ ν hν)

/-! ### Theorem 1.4 -/

/-- A counterexample to Theorem 1.1 with constants `2 + ν ≤ K`, `ε'` and `δ'` bounds every modulus:
if `IsAlmostAllBSGModulus ℤ K ε δ` with `ε ≤ ε'`, then `δ < δ'`. -/
lemma lt_of_isAlmostAllBSGModulus {K ε δ ε' δ' ν : ℝ} {A : Finset ℤ} {Γ : Finset (ℤ × ℤ)}
    (hΓA : Γ ⊆ A ×ˢ A) (hΓ : (1 - δ') * #A ^ 2 ≤ #Γ)
    (hΓν : #(restrictedSumset Γ) ≤ (2 + ν) * #A)
    (hA : ∀ A' ⊆ A, ∀ B' ⊆ A, (1 - ε') * #A ≤ #A' → (1 - ε') * #A ≤ #B' →
      #(restrictedSumset Γ) + ε' * #A < #(A' + B'))
    (hνK : 2 + ν ≤ K) (hεε' : ε ≤ ε') (h : IsAlmostAllBSGModulus ℤ K ε δ) : δ < δ' := by
  by_contra! hδ
  obtain ⟨A', hA', B', hB', h₁, h₂, h₃⟩ :=
    h rfl rfl hΓA (by grw [← hδ]; exact hΓ) (by grw [hΓν, hνK])
  have := hA A' hA' B' hB' (by grw [← hεε']; exact h₁) (by grw [← hεε']; exact h₂)
  grw [h₃, hεε'] at this
  exact lt_irrefl _ this

/-- The dimension `⌊log D / 32⌋₊` of the counterexample used against the ratio
`D = min (K - 2) 1 / ε`. -/
private noncomputable def dimension (D : ℝ) : ℕ := ⌊log D / 32⌋₊

/-- For `64 ≤ log D`, the dimension is at least `log D / 64`. -/
private lemma div_le_dimension {D : ℝ} (h : 64 ≤ log D) : log D / 64 ≤ dimension D := by
  rw [dimension]
  linarith [Nat.lt_floor_add_one (log D / 32)]

/-- `log 2 ≤ 32 / 45`, since `2 ≤ exp (16 / 45) ^ 2`. -/
private lemma log_two_le : log 2 ≤ 32 / 45 := by
  rw [log_le_iff_le_exp two_pos, (by norm_num : (32 / 45 : ℝ) = 16 / 45 + 16 / 45), exp_add]
  nlinarith [quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 45)]

/-- For `0 ≤ log D`, the dimension `d` satisfies `2 ^ (45 * d) ≤ D`, since `45 * log 2 ≤ 32`. -/
private lemma two_pow_dimension_le {D : ℝ} (hD : 0 < D) (h : 0 ≤ log D) :
    (2 : ℝ) ^ (45 * dimension D) ≤ D := by
  have hd : (dimension D : ℝ) ≤ log D / 32 := Nat.floor_le (by positivity)
  rw [← log_le_log_iff (by positivity) hD, log_pow]
  push_cast
  nlinarith [log_two_le, log_pos one_lt_two]

/-- The counterexample in the dimension of `D = ν / ε` has threshold at least `ε`. -/
private lemma le_div_two_pow_dimension {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) (h : 0 ≤ log (ν / ε)) :
    ε ≤ ν / 2 ^ (45 * dimension (ν / ε)) := by
  grw [two_pow_dimension_le (by positivity) h, div_div_cancel₀ hν.ne']

/-- If `L / 64 ≤ d`, then `1 / 2 ^ (d ^ 2) ≤ exp (-(log 2 / 4096) * L ^ 2)`. -/
private lemma one_div_two_pow_sq_le_exp {L : ℝ} {d : ℕ} (hd : L / 64 ≤ d) (hL : 0 ≤ L) :
    1 / (2 : ℝ) ^ (d ^ 2) ≤ exp (-(log 2 / 4096) * L ^ 2) := by
  rw [← rpow_natCast, rpow_def_of_pos two_pos, one_div, ← exp_neg, exp_le_exp]
  push_cast
  nlinarith [log_pos one_lt_two, pow_le_pow_left₀ (by positivity) hd 2]

/-- Theorem 1.4 of Shao, stated through `IsAlmostAllBSGModulus`: there is an absolute `c > 0` such
that if `IsAlmostAllBSGModulus ℤ K ε δ` for `K > 2` and `ε > 0`, and `D = min (K - 2) 1 / ε` is
large enough, then `δ ≤ exp (-c * log D ^ 2)`. -/
lemma exists_forall_le_exp_of_isAlmostAllBSGModulus :
    ∃ c > (0 : ℝ), ∃ D₀ : ℝ, ∀ K ε δ : ℝ, 2 < K → 0 < ε → D₀ ≤ min (K - 2) 1 / ε →
      IsAlmostAllBSGModulus ℤ K ε δ → δ ≤ exp (-c * log (min (K - 2) 1 / ε) ^ 2) := by
  obtain ⟨d₀, hd₀⟩ := exists_counterexample
  refine ⟨log 2 / 4096, by positivity, exp (64 * (d₀ + 1)), ?_⟩
  intro K ε δ hK hε hD h
  have hν : 0 < min (K - 2) 1 := lt_min (by linarith) one_pos
  have hL := (le_log_iff_exp_le (div_pos hν hε)).2 hD
  have hd := div_le_dimension (by linarith [(Nat.cast_nonneg d₀ : (0 : ℝ) ≤ d₀)] :
    64 ≤ log (min (K - 2) 1 / ε))
  obtain ⟨A, Γ, hΓA, hΓ, hΓν, hA⟩ := hd₀ (dimension (min (K - 2) 1 / ε))
    (Nat.cast_le.1 (by linarith : (d₀ : ℝ) ≤ dimension (min (K - 2) 1 / ε)))
    (min (K - 2) 1) hν (min_le_right _ _)
  grw [← one_div_two_pow_sq_le_exp hd (by linarith)]
  exact (lt_of_isAlmostAllBSGModulus hΓA hΓ hΓν hA (by linarith [min_le_left (K - 2) 1])
    (le_div_two_pow_dimension hν hε (by linarith)) h).le

/-- **Theorem 1.4** of Shao. In Theorem 1.1 for `G = ℤ`, the modulus `δ` cannot depend polynomially
on `ε` and `K - 2`: there is an absolute `c > 0` such that if `K > 2`, `ε > 0`,
`D = min (K - 2) 1 / ε` is large enough, and for all `A` and `B` with `#A = #B = N` and all
`Γ ⊆ A ×ˢ B` with at least `(1 - δ) * N ^ 2` pairs and `#(restrictedSumset Γ) ≤ K * N` there are
`A' ⊆ A` and `B' ⊆ B` with at least `(1 - ε) * N` elements each such that
`#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`, then `δ ≤ exp (-c * log D ^ 2)`. -/
theorem exists_forall_le_exp_of_forall_exists_subset_card_add_le_card_restrictedSumset_add :
    ∃ c > (0 : ℝ), ∃ D₀ : ℝ, ∀ K ε δ : ℝ, 2 < K → 0 < ε → D₀ ≤ min (K - 2) 1 / ε →
      (∀ (A B : Finset ℤ) (Γ : Finset (ℤ × ℤ)) (N : ℕ), #A = N → #B = N → Γ ⊆ A ×ˢ B →
        (1 - δ) * N ^ 2 ≤ #Γ → #(restrictedSumset Γ) ≤ K * N →
          ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧
            #(A' + B') ≤ #(restrictedSumset Γ) + ε * N) →
        δ ≤ exp (-c * log (min (K - 2) 1 / ε) ^ 2) :=
  exists_forall_le_exp_of_isAlmostAllBSGModulus

end AlmostAllBSG
