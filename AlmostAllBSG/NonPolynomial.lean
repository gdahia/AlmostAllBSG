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
`K > 2` and `ε > 0`, and `D = min (K - 2) 1 / ε` is large, then
`δ ≤ exp (-c * log D ^ 2 / log (log D) ^ 2)`.

We choose the parameters of `AlmostAllBSG.exists_counterexample_of_le` as functions of the dimension
`d`: the shell has relative thickness `η = 1 / (2 * 4 ^ d)`, its caps have height `κ = 2 / d ^ 8`,
and `K = d * d` dyadic scales suffice. The other parameters are simple powers of `d ^ d`. We bound
the volumes of the unit balls by `1 / d ^ d ≤ unitBallVolume n ≤ 2 ^ n` for `1 ≤ n ≤ d`, and every
factor `c * r ^ d * d ^ i` by `d ^ d` for large `d`. The resulting counterexample has
`δ = 2 ^ (-d ^ 2 / 4)` and `ε = ν / d ^ (10 * d)`. Taking `d` of order `log D / log (log D)` gives
Theorem 1.4 with `c = log 2 / 6400`.

## Main definitions

* `AlmostAllBSG.IsAlmostAllBSGModulus G K ε δ`: the conclusion of Theorem 1.1 of Shao holds in `G`
  with the constants `K`, `ε` and `δ`.

## Main statements

* `AlmostAllBSG.exists_counterexample`: for every large `d` and `0 < ν ≤ 1`, a counterexample in `ℤ`
  to Theorem 1.1 with `K = 2 + ν`, `δ = 2 ^ (-d ^ 2 / 4)` and `ε = ν / d ^ (10 * d)`.
* `exists_forall_le_exp_of_forall_exists_subset_card_add_le_card_restrictedSumset_add`: Theorem 1.4
  of Shao.
-/

@[expose] public section

open Filter Finset Real
open scoped Pointwise

namespace AlmostAllBSG

/-- The conclusion of **Theorem 1.1** of Shao holds in `G` with the constants `K`, `ε` and `δ`: for
all `A` and `B` with `#A = #B = N` and all `Γ ⊆ A ×ˢ B` with at least `(1 - δ) * N ^ 2` pairs and
`#(restrictedSumset Γ) ≤ K * N`, there are `A' ⊆ A` and `B' ⊆ B` with at least `(1 - ε) * N`
elements each such that `#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`. -/
private def IsAlmostAllBSGModulus (G : Type*) [AddCommGroup G] [DecidableEq G] (K ε δ : ℝ) : Prop :=
  ∀ ⦃A B : Finset G⦄ ⦃Γ : Finset (G × G)⦄ ⦃N : ℕ⦄, #A = N → #B = N → Γ ⊆ A ×ˢ B →
    (1 - δ) * N ^ 2 ≤ #Γ → #(restrictedSumset Γ) ≤ K * N →
      ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧
        #(A' + B') ≤ #(restrictedSumset Γ) + ε * N

/-! ### Asymptotic inequalities in the dimension -/

/-- For `r > 1`, eventually `c * d ^ i < r ^ d`. -/
private lemma eventually_mul_pow_lt_pow (c : ℝ) (i : ℕ) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ d : ℕ in atTop, c * d ^ i < r ^ d := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt i hr).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (|c| + 1)))] with d hd
  rw [div_lt_div_iff₀ (pow_pos (by linarith) d) (by positivity)] at hd
  nlinarith [le_abs_self c, (by positivity : (0 : ℝ) ≤ d ^ i)]

/-- For `r ≥ 0`, eventually `c * r ^ d * d ^ i ≤ d ^ d`. -/
private lemma eventually_mul_pow_mul_pow_le (c : ℝ) {r : ℝ} (hr : 0 ≤ r) (i : ℕ) :
    ∀ᶠ d : ℕ in atTop, c * r ^ d * d ^ i ≤ (d : ℝ) ^ d := by
  filter_upwards [eventually_mul_pow_lt_pow c i one_lt_two,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * r)] with d h₁ h₂
  rw [mul_right_comm]
  grw [h₁.le, ← mul_pow, h₂]

/-- The volume of the unit ball in dimension `1 ≤ n ≤ d` is at least `1 / d ^ d`. -/
private lemma one_div_pow_le_unitBallVolume {n d : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) :
    1 / (d : ℝ) ^ d ≤ unitBallVolume n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (n : ℝ) ≤ d := by exact_mod_cast hnd
  grw [← two_div_sqrt_pow_le_unitBallVolume hn, ← one_div_pow,
    pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity)) hnd,
    ← hd', sqrt_le_self_iff.2 (.inr hn')]
  gcongr
  norm_num

/-! ### The parameters of the counterexample -/

/-- The relative thickness `η = 1 / (2 * 4 ^ d)` of the shell in dimension `d`. -/
private noncomputable def thickness (d : ℕ) : ℝ := 1 / (2 * 4 ^ d)

/-- The height `κ = 2 / d ^ 8` of the caps cut off from the shell in dimension `d`. -/
private noncomputable def capHeight (d : ℕ) : ℝ := 2 / d ^ 8

/-- The thickness of the shell is positive. -/
private lemma thickness_pos (d : ℕ) : 0 < thickness d := by
  rw [thickness]
  positivity

/-- The thickness of the shell is at most `1 / 4`. -/
private lemma thickness_le {d : ℕ} (hd : 1 ≤ d) : thickness d ≤ 1 / 4 := by
  rw [thickness]
  gcongr
  linarith [le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (by grind : d ≠ 0)]

/-- The height of the caps is positive. -/
private lemma capHeight_pos {d : ℕ} (hd : 1 ≤ d) : 0 < capHeight d := by
  rw [capHeight]
  positivity

/-- The height of the caps is at most `1 / 2`. -/
private lemma capHeight_le {d : ℕ} (hd : 2 ≤ d) : capHeight d ≤ 1 / 2 := by
  rw [capHeight, div_le_div_iff₀ (by positivity) two_pos]
  nlinarith [pow_le_pow_left₀ zero_le_two (by exact_mod_cast hd : (2 : ℝ) ≤ d) 8]

/-- The `d * d` dyadic scales suffice: eventually `800 * d * 2 ^ d < η * 2 ^ (d * d)`. -/
private lemma eventually_lt_thickness_mul_two_pow :
    ∀ᶠ d : ℕ in atTop, 800 * d * 2 ^ d < thickness d * 2 ^ (d * d) := by
  filter_upwards [eventually_mul_pow_mul_pow_le 1601 (by norm_num : (0 : ℝ) ≤ 2 * 4) 1,
    eventually_ge_atTop 1] with d hd h₁
  have : (d : ℝ) ^ d ≤ (2 ^ d) ^ d :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.lt_two_pow_self.le) d
  rw [thickness, pow_mul, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
  rw [mul_pow] at hd
  nlinarith [mul_pos (mul_pos (by exact_mod_cast h₁ : (0 : ℝ) < d) (pow_pos two_pos d))
    (pow_pos four_pos d)]

/-- The robust sumset threshold `ε₀ = 1 / (d ^ d) ^ 2` is small enough for the `d * d` dyadic
scales. -/
private lemma eventually_mul_le_thickness_sq :
    ∀ᶠ d : ℕ in atTop,
      1 / ((d : ℝ) ^ d) ^ 2 * (1440 * (d * d : ℕ) * 20 ^ d * (400 * d * 2 ^ d) ^ 2) ≤
        thickness d ^ 2 * unitBallVolume (d - 1) := by
  filter_upwards [eventually_mul_pow_mul_pow_le (4 * 1440 * 160000)
    (by norm_num : (0 : ℝ) ≤ 4 * 4 * 20 * 2 * 2) 4, eventually_ge_atTop 2] with d hd h₂
  grw [← one_div_pow_le_unitBallVolume (by grind : 1 ≤ d - 1) (Nat.sub_le d 1)]
  simp only [mul_pow] at hd
  rw [thickness]
  push_cast
  field_simp
  linarith

/-- The caps are small compared to the robust sumset threshold `ε₀ = 1 / (d ^ d) ^ 2`. -/
private lemma eventually_mul_sqrt_pow_le :
    ∀ᶠ d : ℕ in atTop, 16 * capHeight d * unitBallVolume (d - 1) * √(2 * capHeight d) ^ (d - 1) ≤
      1 / ((d : ℝ) ^ d) ^ 2 * thickness d * unitBallVolume d := by
  filter_upwards [eventually_mul_pow_mul_pow_le 32 (by norm_num : (0 : ℝ) ≤ 2 * 2 * 4) 0,
    eventually_ge_atTop 2] with d hd h₂
  rw [capHeight, thickness, (by ring : 2 * (2 / (d : ℝ) ^ 8) = (2 / d ^ 4) ^ 2),
    sqrt_sq (by positivity), pow_sub₀ _ (by positivity) (by grind : 1 ≤ d)]
  grw [unitBallVolume_le, pow_le_pow_right₀ one_le_two (Nat.sub_le d 1),
    ← one_div_pow_le_unitBallVolume (by grind : 1 ≤ d) le_rfl]
  simp only [mul_pow] at hd
  rw [div_pow]
  field_simp
  rw [pow_right_comm _ 4 d]
  nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ ((d : ℝ) ^ d) ^ 3),
    one_le_pow₀ (Nat.one_le_cast.2 (by grind) : (1 : ℝ) ≤ d) (n := 4),
    (by positivity : (0 : ℝ) ≤ ((d : ℝ) ^ d) ^ 4)]

/-- The endpoint window `θ = 1 / (d ^ d) ^ 2` is narrow enough. -/
private lemma eventually_mul_le_thickness_mul :
    ∀ᶠ d : ℕ in atTop, 8 * 10 ^ d * (1 / ((d : ℝ) ^ d) ^ 2) ≤ thickness d * unitBallVolume d := by
  filter_upwards [eventually_mul_pow_mul_pow_le 16 (by norm_num : (0 : ℝ) ≤ 10 * 4) 0,
    eventually_ge_atTop 1] with d hd h₁
  rw [thickness]
  grw [← one_div_pow_le_unitBallVolume h₁ le_rfl]
  simp only [mul_pow] at hd
  field_simp
  linarith

/-- The interval length ratio `Λ = 8 * 10 ^ d * 4 ^ d * d ^ d` is large enough. -/
private lemma le_mul_thickness {d : ℕ} (hd : 1 ≤ d) :
    4 * 10 ^ d ≤ 8 * 10 ^ d * 4 ^ d * (d : ℝ) ^ d * thickness d * unitBallVolume d := by
  rw [thickness]
  grw [← one_div_pow_le_unitBallVolume hd le_rfl]
  field_simp
  norm_num

/-- If `24 ^ 4 * d ^ 4 < 8 ^ d`, then `(24 * d * 2 ^ (d / 4)) ^ d ≤ (2 ^ d) ^ d`. -/
private lemma mul_two_rpow_pow_le {d : ℕ} (hd : 24 ^ 4 * (d : ℝ) ^ 4 < 8 ^ d) :
    (2 * 2 * 2 * 3 * d * (2 : ℝ) ^ ((d : ℝ) / 4)) ^ d ≤ (2 ^ d) ^ d := by
  have hx₄ : ((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 4 = 2 ^ d := by
    rw [← rpow_natCast, ← rpow_mul two_pos.le]
    norm_num
  have hx₃ : 24 * d ≤ ((2 : ℝ) ^ ((d : ℝ) / 4)) ^ 3 := by
    apply le_of_pow_le_pow_left₀ four_ne_zero (by positivity)
    rw [pow_right_comm, hx₄, pow_right_comm, mul_pow]
    norm_num
    linarith
  rw [← hx₄]
  gcongr
  nlinarith [(by positivity : (0 : ℝ) < 2 ^ ((d : ℝ) / 4))]

/-- The shell has few three-term progressions: eventually
`4 * (3 * √(2 * η)) ^ d ≤ 2 ^ (-d ^ 2 / 4) * η * unitBallVolume d`. -/
private lemma eventually_four_mul_pow_le :
    ∀ᶠ d : ℕ in atTop, 4 * (3 * √(2 * thickness d)) ^ d ≤
      (2 : ℝ) ^ (-((d : ℝ) ^ 2 / 4)) * thickness d * unitBallVolume d := by
  filter_upwards [eventually_mul_pow_lt_pow (24 ^ 4) 4 (by norm_num : (1 : ℝ) < 8),
    eventually_ge_atTop 3] with d hd h₃
  have h₄ : (4 : ℝ) ^ d = (2 ^ d) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h₂ := mul_two_rpow_pow_le hd
  rw [rpow_neg two_pos.le, (by ring : (d : ℝ) ^ 2 / 4 = d / 4 * d), rpow_mul_natCast two_pos.le,
    thickness, h₄, (by ring : 2 * (1 / (2 * ((2 : ℝ) ^ d) ^ 2)) = (1 / 2 ^ d) ^ 2),
    sqrt_sq (by positivity)]
  grw [← one_div_pow_le_unitBallVolume (by grind : 1 ≤ d) le_rfl]
  simp only [mul_pow] at h₂
  rw [mul_one_div, div_pow]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h₃ : (2 : ℝ) ^ 3 ≤ 2 ^ d)
    (by positivity : (0 : ℝ) ≤ (2 ^ d) ^ 2 * 3 ^ d * (d : ℝ) ^ d * ((2 : ℝ) ^ ((d : ℝ) / 4)) ^ d)]

/-- The factor `√κ ^ (d - 3)` is at least `1 / (d ^ d) ^ 4`. -/
private lemma one_div_pow_le_sqrt_capHeight_pow {d : ℕ} (hd : 3 ≤ d) :
    1 / ((d : ℝ) ^ d) ^ 4 ≤ √(capHeight d) ^ (d - 3) := by
  have : 1 / (d : ℝ) ^ 4 ≤ √(capHeight d) := by
    rw [capHeight, le_sqrt (by positivity) (by positivity), div_pow, ← pow_mul]
    gcongr
    norm_num
  rw [← pow_right_comm, ← one_div_pow]
  grw [this]
  exact pow_le_pow_of_le_one (sqrt_nonneg _)
    (sqrt_le_one.2 (by linarith [capHeight_le (by grind : 2 ≤ d)])) (Nat.sub_le d 3)

/-- The product `κ * η` is at most `min κ η`. -/
private lemma capHeight_mul_thickness_le_min {d : ℕ} (hd : 2 ≤ d) :
    capHeight d * thickness d ≤ min (capHeight d) (thickness d) :=
  le_min (mul_le_of_le_one_right (capHeight_pos (by grind)).le
      (by linarith [thickness_le (by grind : 1 ≤ d)]))
    (mul_le_of_le_one_left (thickness_pos d).le (by linarith [capHeight_le hd]))

/-- A proportion `μ = 1 / (d ^ d) ^ 8` of the set lies near its left end. -/
private lemma eventually_mul_le_min :
    ∀ᶠ d : ℕ in atTop, 8 * d * thickness d * unitBallVolume d * (1 / ((d : ℝ) ^ d) ^ 8) ≤
      1 / ((d : ℝ) ^ d) ^ 2 * unitBallVolume (d - 1) * √(capHeight d) ^ (d - 3) *
        min (capHeight d) (thickness d) := by
  filter_upwards [eventually_mul_pow_mul_pow_le 4 zero_le_two 9, eventually_ge_atTop 3]
    with d hd h₃
  have hκ := one_div_pow_le_sqrt_capHeight_pow h₃
  have hmin := capHeight_mul_thickness_le_min (by grind : 2 ≤ d)
  simp only [capHeight, thickness] at hκ hmin ⊢
  grw [← one_div_pow_le_unitBallVolume (by grind : 1 ≤ d - 1) (Nat.sub_le d 1), ← hmin, ← hκ,
    unitBallVolume_le d]
  field_simp
  linarith

/-- The threshold `ε = ν / d ^ (10 * d)` is small compared to `ε₀` and `μ`. -/
private lemma eventually_mul_le_mul_min :
    ∀ᶠ d : ℕ in atTop, ∀ ν : ℝ, 0 < ν →
      240 * (8 * 10 ^ d * 4 ^ d * (d : ℝ) ^ d + 1) * (ν / d ^ (10 * d)) ≤
        ν * min (1 / ((d : ℝ) ^ d) ^ 2 / 2) (1 / ((d : ℝ) ^ d) ^ 8) := by
  filter_upwards [eventually_mul_pow_mul_pow_le 2160 (by norm_num : (0 : ℝ) ≤ 10 * 4) 0]
    with d hd ν hν
  simp only [mul_pow, pow_zero, mul_one] at hd
  have h₁ : (1 : ℝ) ≤ 10 ^ d * 4 ^ d :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  rw [pow_mul']
  generalize (d : ℝ) ^ d = N at hd ⊢
  have hN : 2 ≤ N := by nlinarith
  have h₂ : N ^ 2 * 2 ≤ N ^ 8 := by
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hN 6) (sq_nonneg N)]
  rw [div_div, min_eq_right (one_div_le_one_div_of_le (by positivity) h₂)]
  calc 240 * (8 * 10 ^ d * 4 ^ d * N + 1) * (ν / N ^ 10) ≤ N ^ 2 * (ν / N ^ 10) := by
        gcongr
        nlinarith
    _ = ν * (1 / N ^ 8) := by field_simp

/-- The robust sumset threshold `ε₀ = 1 / (d ^ d) ^ 2` is at most `1 / 5`. -/
private lemma one_div_sq_le {d : ℕ} (hd : 3 ≤ d) : 1 / ((d : ℝ) ^ d) ^ 2 ≤ 1 / 5 := by
  have : (3 : ℝ) ≤ d ^ d := by
    norm_cast
    grw [← Nat.le_self_pow (by grind) d]
    exact hd
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

/-- **The counterexample** for large `d`. For every large `d` and `0 < ν ≤ 1` there are `A ⊆ ℤ` and
`Γ ⊆ A ×ˢ A` with at least `(1 - 2 ^ (-d ^ 2 / 4)) * #A ^ 2` pairs and
`#(restrictedSumset Γ) ≤ (2 + ν) * #A`, such that every `A', B' ⊆ A` with at least `(1 - ε) * #A`
elements each, where `ε = ν / d ^ (10 * d)`, have `#(restrictedSumset Γ) + ε * #A < #(A' + B')`. -/
lemma exists_counterexample :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ ν : ℝ, 0 < ν → ν ≤ 1 →
      ∃ A : Finset ℤ, ∃ Γ ⊆ A ×ˢ A, (1 - (2 : ℝ) ^ (-((d : ℝ) ^ 2 / 4))) * #A ^ 2 ≤ #Γ ∧
        #(restrictedSumset Γ) ≤ (2 + ν) * #A ∧
          ∀ A' ⊆ A, ∀ B' ⊆ A, (1 - ν / d ^ (10 * d)) * #A ≤ #A' →
            (1 - ν / d ^ (10 * d)) * #A ≤ #B' →
              #(restrictedSumset Γ) + ν / d ^ (10 * d) * #A < #(A' + B') := by
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop 3, eventually_lt_thickness_mul_two_pow,
    eventually_mul_le_thickness_sq, eventually_mul_sqrt_pow_le, eventually_mul_le_thickness_mul,
    eventually_four_mul_pow_le, eventually_mul_le_min, eventually_mul_le_mul_min]
    with d h₃ hK hε₀ hcap hθ hδ hμ hεΛ
  intro ν hν hν₁
  exact exists_counterexample_of_le h₃ (thickness_pos d) (thickness_le (by grind)) hK hε₀
    (one_div_sq_le h₃) (capHeight_pos (by grind)) (capHeight_le (by grind)) hcap
    (by positivity) hθ (le_mul_thickness (by grind)) hδ hμ hν hν₁ (by positivity) (hεΛ ν hν)

/-! ### Theorem 1.4 -/

/-- A counterexample to Theorem 1.1 with constants `2 + ν ≤ K`, `ε'` and `δ'` bounds every modulus:
if `IsAlmostAllBSGModulus ℤ K ε δ` with `ε ≤ ε'`, then `δ < δ'`. -/
private lemma lt_of_isAlmostAllBSGModulus {K ε δ ε' δ' ν : ℝ} {A : Finset ℤ} {Γ : Finset (ℤ × ℤ)}
    (hΓA : Γ ⊆ A ×ˢ A) (hΓ : (1 - δ') * #A ^ 2 ≤ #Γ)
    (hΓν : #(restrictedSumset Γ) ≤ (2 + ν) * #A)
    (hA : ∀ A' ⊆ A, ∀ B' ⊆ A, (1 - ε') * #A ≤ #A' → (1 - ε') * #A ≤ #B' →
      #(restrictedSumset Γ) + ε' * #A < #(A' + B'))
    (hνK : 2 + ν ≤ K) (hεε' : ε ≤ ε') (h : IsAlmostAllBSGModulus ℤ K ε δ) : δ < δ' := by
  by_contra! hδ
  obtain ⟨A', hA', B', hB', h₁, h₂, h₃⟩ :=
    h rfl rfl hΓA (hΓ.trans' (by gcongr)) (hΓν.trans (by gcongr))
  have := hA A' hA' B' hB' (h₁.trans' (by gcongr)) (h₂.trans' (by gcongr))
  grw [h₃, hεε'] at this
  exact lt_irrefl _ this

/-- The dimension `⌊log D / (20 * log (log D))⌋₊` of the counterexample used against the ratio
`D = min (K - 2) 1 / ε`. -/
private noncomputable def dimension (D : ℝ) : ℕ := ⌊log D / (20 * log (log D))⌋₊

/-- Eventually `1 ≤ log (log D)` and `M ≤ log D / (40 * log (log D))`. -/
private lemma eventually_le_div_log_log (M : ℝ) :
    ∀ᶠ D : ℝ in atTop, 1 ≤ log (log D) ∧ M ≤ log D / (40 * log (log D)) := by
  have : ∀ᶠ L : ℝ in atTop, 1 ≤ log L ∧ M ≤ L / (40 * log L) := by
    filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1,
      isLittleO_log_id_atTop.bound (by positivity : (0 : ℝ) < 1 / (40 * (|M| + 1))),
      eventually_ge_atTop 0] with L h₁ h₂ h₃
    refine ⟨h₁, ?_⟩
    rw [norm_of_nonneg (by linarith), id, norm_of_nonneg h₃, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by positivity)] at h₂
    rw [le_div_iff₀ (by positivity)]
    nlinarith [le_abs_self M]
  exact tendsto_log_atTop.eventually this

/-- The dimension is at least `log D / (40 * log (log D))`. -/
private lemma div_le_dimension {D : ℝ} (h₁ : 1 ≤ log (log D))
    (h₂ : 1 ≤ log D / (40 * log (log D))) : log D / (40 * log (log D)) ≤ dimension D := by
  have : log D / (20 * log (log D)) = 2 * (log D / (40 * log (log D))) := by
    field_simp
    ring
  rw [dimension]
  linarith [Nat.lt_floor_add_one (log D / (20 * log (log D)))]

/-- The dimension `d` satisfies `d ^ (10 * d) ≤ D`. -/
private lemma pow_dimension_le {D : ℝ} (hD : 0 < D) (h₁ : 1 ≤ log (log D))
    (h₂ : 1 ≤ log D / (40 * log (log D))) : (dimension D : ℝ) ^ (10 * dimension D) ≤ D := by
  have hn : (1 : ℝ) ≤ dimension D := by linarith [div_le_dimension h₁ h₂]
  have hL : 0 < log D := by
    rw [le_div_iff₀ (by positivity)] at h₂
    linarith
  have hd : (dimension D : ℝ) ≤ log D / (20 * log (log D)) := Nat.floor_le (by positivity)
  have : log (dimension D) ≤ log (log D) := by
    gcongr
    grw [hd]
    exact div_le_self hL.le (by linarith)
  rw [← log_le_log_iff (by positivity) hD, log_pow]
  push_cast
  grw [this, hd]
  field_simp
  linarith

/-- The counterexample in the dimension of `D = ν / ε` has threshold at least `ε`. -/
private lemma le_div_pow_dimension {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (h₁ : 1 ≤ log (log (ν / ε))) (h₂ : 1 ≤ log (ν / ε) / (40 * log (log (ν / ε)))) :
    ε ≤ ν / dimension (ν / ε) ^ (10 * dimension (ν / ε)) := by
  have : (0 : ℝ) < dimension (ν / ε) := by linarith [div_le_dimension h₁ h₂]
  grw [pow_dimension_le (by positivity) h₁ h₂, div_div_cancel₀ hν.ne']

/-- If `L / (40 * l) ≤ x`, then `2 ^ (-x ^ 2 / 4) ≤ exp (-(log 2 / 6400) * L ^ 2 / l ^ 2)`. -/
private lemma two_rpow_le_exp {L l x : ℝ} (hx : L / (40 * l) ≤ x) (h : 0 ≤ L / (40 * l)) :
    (2 : ℝ) ^ (-(x ^ 2 / 4)) ≤ exp (-(log 2 / 6400) * L ^ 2 / l ^ 2) := by
  rw [rpow_def_of_pos two_pos, exp_le_exp]
  grw [← hx]
  apply le_of_eq
  ring

/-- Theorem 1.4 of Shao, stated through `IsAlmostAllBSGModulus`: there is an absolute `c > 0` such
that if `IsAlmostAllBSGModulus ℤ K ε δ` for `K > 2` and `ε > 0`, and `D = min (K - 2) 1 / ε` is
large enough, then `δ ≤ exp (-c * log D ^ 2 / log (log D) ^ 2)`. -/
private lemma exists_forall_le_exp_of_isAlmostAllBSGModulus :
    ∃ c > (0 : ℝ), ∃ D₀ : ℝ, ∀ K ε δ : ℝ, 2 < K → 0 < ε → D₀ ≤ min (K - 2) 1 / ε →
      IsAlmostAllBSGModulus ℤ K ε δ →
        δ ≤ exp (-c * log (min (K - 2) 1 / ε) ^ 2 / log (log (min (K - 2) 1 / ε)) ^ 2) := by
  obtain ⟨d₀, hd₀⟩ := exists_counterexample
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 ((eventually_le_div_log_log 1).and
    (eventually_le_div_log_log (d₀ + 1)))
  refine ⟨log 2 / 6400, by positivity, D₀, ?_⟩
  intro K ε δ hK hε hD h
  obtain ⟨⟨h₁, h₂⟩, -, h₃⟩ := hD₀ _ hD
  have hν : 0 < min (K - 2) 1 := lt_min (by linarith) one_pos
  have hd := div_le_dimension h₁ h₂
  obtain ⟨A, Γ, hΓA, hΓ, hΓν, hA⟩ := hd₀ (dimension (min (K - 2) 1 / ε))
    (Nat.cast_le.1 (by linarith : (d₀ : ℝ) ≤ dimension (min (K - 2) 1 / ε)))
    (min (K - 2) 1) hν (min_le_right _ _)
  grw [← two_rpow_le_exp hd (by linarith)]
  exact (lt_of_isAlmostAllBSGModulus hΓA hΓ hΓν hA (by linarith [min_le_left (K - 2) 1])
    (le_div_pow_dimension hν hε h₁ h₂) h).le

/-- **Theorem 1.4** of Shao. In Theorem 1.1 for `G = ℤ`, the modulus `δ` cannot depend polynomially
on `ε` and `K - 2`: there is an absolute `c > 0` such that if `K > 2`, `ε > 0`,
`D = min (K - 2) 1 / ε` is large enough, and for all `A` and `B` with `#A = #B = N` and all
`Γ ⊆ A ×ˢ B` with at least `(1 - δ) * N ^ 2` pairs and `#(restrictedSumset Γ) ≤ K * N` there are
`A' ⊆ A` and `B' ⊆ B` with at least `(1 - ε) * N` elements each such that
`#(A' + B') ≤ #(restrictedSumset Γ) + ε * N`, then `δ ≤ exp (-c * log D ^ 2 / log (log D) ^ 2)`. -/
theorem exists_forall_le_exp_of_forall_exists_subset_card_add_le_card_restrictedSumset_add :
    ∃ c > (0 : ℝ), ∃ D₀ : ℝ, ∀ K ε δ : ℝ, 2 < K → 0 < ε → D₀ ≤ min (K - 2) 1 / ε →
      (∀ (A B : Finset ℤ) (Γ : Finset (ℤ × ℤ)) (N : ℕ), #A = N → #B = N → Γ ⊆ A ×ˢ B →
        (1 - δ) * N ^ 2 ≤ #Γ → #(restrictedSumset Γ) ≤ K * N →
          ∃ A' ⊆ A, ∃ B' ⊆ B, (1 - ε) * N ≤ #A' ∧ (1 - ε) * N ≤ #B' ∧
            #(A' + B') ≤ #(restrictedSumset Γ) + ε * N) →
        δ ≤ exp (-c * log (min (K - 2) 1 / ε) ^ 2 / log (log (min (K - 2) 1 / ε)) ^ 2) :=
  exists_forall_le_exp_of_isAlmostAllBSGModulus

end AlmostAllBSG
