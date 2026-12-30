/-
# Proposition `inputv3:all-premises` at an admissible cut (Section `cutv3`)

"The regional construction lemmas remain valid for these cuts, with uniform constants."
With the physical `β` in the cold reaction, in the scalar matching `Λ` and in the root `a_c(β)`,
and an admissible cut `Z = 6 log βh`, `|log βh - log β| ≤ 1/12` (so `|Z - 6 log β| ≤ 1/2`), in
the three regions, the matching inputs `matchDataF K K' β βh ν` satisfy all hypotheses of Lemma
`matchv3:closure` (`input_all_premisesF`), with the same constants as at the standard cut.

* The cold region at the cut `Z` is the cold region of the shifted constant `c₀ + d`,
  `d = Z - 6 log β`, at the shifted Kummer zero `z + d` (`cL1F`, `cL2F`, `cL3F`, `cGF`): the
  Kummer data depend on `(c₀, z)` only through `z - c₀`, the matching root not at all
  (`acRoot_congr`), and the cold edge is `ℓ = 1 - (Z + c₀)/P`. The cold bounds are those of the
  uniform cold theorems (`cold_map_values_unif`, `cold_lip_line_unif`).
* The hot and middle regions at the cut `Z` are those of `βh`: they depend on `β` only through
  the cut.
* At `βh = β` the data are the standard ones (`matchDataF_self`).
-/
import ThermoBlowup.InputMatch

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- The cold edge datum `ℓ₁` at the physical `β` and the cut `cutZ βh`. -/
noncomputable def cL1F (K K' : ℝ → ℝ → ℝ) (ν β βh a z θ : ℝ) : ℝ :=
  cL1 K K' ν (innerC0 + (cutZ βh - cutZ β)) β a (z + (cutZ βh - cutZ β)) θ

/-- The cold edge datum `ℓ₂` at the physical `β` and the cut `cutZ βh`. -/
noncomputable def cL2F (K K' : ℝ → ℝ → ℝ) (ν β βh a z θ : ℝ) : ℝ :=
  cL2 K K' ν (innerC0 + (cutZ βh - cutZ β)) β a (z + (cutZ βh - cutZ β)) θ

/-- The cold edge datum `ℓ₃` at the physical `β` and the cut `cutZ βh`. -/
noncomputable def cL3F (K K' : ℝ → ℝ → ℝ) (ν β βh a z θ : ℝ) : ℝ :=
  cL3 K K' ν (innerC0 + (cutZ βh - cutZ β)) β a (z + (cutZ βh - cutZ β)) θ

/-- The cold centroid at the physical `β` and the cut `cutZ βh`. -/
noncomputable def cGF (K K' : ℝ → ℝ → ℝ) (ν β βh a z θ : ℝ) : ℝ :=
  cG K K' ν (innerC0 + (cutZ βh - cutZ β)) β a (z + (cutZ βh - cutZ β)) θ

/-- **The matching root does not depend on `c₀`** (it is the root at `z = c₀`, where the Kummer
data see only `z - c₀ = 0`). -/
lemma acRoot_congr (K K' : ℝ → ℝ → ℝ) (ν c₀ c₀' A β : ℝ) :
    acRoot K K' ν c₀ A β = acRoot K K' ν c₀' A β := by
  unfold acRoot LambdaM bM xiM; simp only [sub_self, zero_div, add_zero]

/-- The numerical facts about the scales at the physical `β` and the cut `cutZ βh`. -/
structure ScaleFactsF (β βh ν ac : ℝ) : Prop where
  hν : ν ∈ Icc (1 / 2 : ℝ) 1
  hβ : 1 ≤ β
  hlog : 10 ^ 6 ≤ log β
  hlogh : 10 ^ 6 ≤ log βh
  hβh : 0 < βh
  hββh : 11 * β ≤ 12 * βh
  hβhβ : 11 * βh ≤ 12 * β
  hhh : |log βh - log β| ≤ 1 / 12
  hbig : 2 * 10 ^ 28 * cutZ βh ^ 7 ≤ β
  hac₁ : log β + 1 ≤ ac
  hach : log βh + 1 ≤ ac
  hac₂ : ac + 1 ≤ 3 * log βh
  hPc₁ : β * ac / 2 ≤ Pstar ac
  hPc₂ : Pstar ac ≤ 2 * β * ac
  hPwin : ∀ a ∈ Icc (ac - 1) (ac + 1), Pstar ac / 16 ≤ Pstar a ∧ Pstar a ≤ 16 * Pstar ac
  hP32 : ∀ a ∈ Icc (ac - 1) (ac + 1), Pstar a ≤ 32 * β * a
  hP32h : ∀ a ∈ Icc (ac - 1) (ac + 1), Pstar a ≤ 32 * βh * a
  hexp45 : exp (-(4 / 5 * cutZ βh)) ≤ 1 / β ^ 4
  hexp25 : exp (-(2 * cutZ βh / 5)) ≤ 1 / β ^ 2
  hexpA : exp (-(9 / 10 * (cutZ βh - 1) / √2)) ≤ 3 / β ^ 3
  hq : ∀ a ∈ Icc (ac - 1) (ac + 1), ∀ θ : ℝ,
    |θ - (log (ν * Pstar ac ^ 2 / 2) - innerC0 - cutZ βh)| ≤ 1 → coldQ ν a θ ≤ 10 ^ 4 / β ^ 6
  hacl : |ac - 2 * log β| ≤ log (log β) + 6
  hPcl : |Pstar ac - β * ac| ≤ 2 * β

set_option maxHeartbeats 4000000 in
/-- **The scales at an admissible cut**: from the facts at the standard cut (`scale_facts`) and
`|log βh - log β| ≤ 1/12`. -/
theorem scale_factsF {β βh ν ac : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hlog : 10 ^ 40 ≤ log β)
    (hac : |ac - 2 * log β| ≤ log (log β) + 6) (hPc : |Pstar ac - β * ac| ≤ 2 * β)
    (hβh : 0 < βh) (hh : |log βh - log β| ≤ 1 / 12) : ScaleFactsF β βh ν ac := by
  have S := scale_facts hν hlog hac hPc
  have hβ1 := S.hβ
  have hβ0 : 0 < β := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = log β := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; linarith [show (0 : ℝ) < 10 ^ 40 by norm_num]
  have hx40 : 10 ^ 40 ≤ x := by rw [hx]; exact hlog
  have hβx : β = exp x := by rw [hx, exp_log hβ0]
  have hh' := abs_le.mp hh
  have hlh1 : log βh ≤ x + 1 / 12 := by rw [hx]; linarith
  have hlh2 : x - 1 / 12 ≤ log βh := by rw [hx]; linarith
  -- `log x + 8 ≤ x`
  have hlx : log x + 8 ≤ x := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < x / 16)
    rw [Real.log_div hx0.ne' (by norm_num)] at h1
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
    linarith
  have hacl' := abs_le.mp hac
  rw [← hx] at hacl'
  have hPc' := abs_le.mp hPc
  -- the two `β`'s
  have hβhx : βh = exp (log βh) := (exp_log hβh).symm
  have hem : 11 / 12 ≤ exp (-(1 / 12 : ℝ)) := by
    have := add_one_le_exp (-(1 / 12 : ℝ)); linarith
  have hep : exp (1 / 12 : ℝ) ≤ 12 / 11 := by
    have e : exp (1 / 12 : ℝ) * exp (-(1 / 12 : ℝ)) = 1 := by rw [← exp_add]; norm_num
    have h0 := exp_pos (1 / 12 : ℝ)
    nlinarith
  have hββh : 11 * β ≤ 12 * βh := by
    have h1 : exp (x - 1 / 12) ≤ βh := by rw [hβhx]; exact exp_le_exp.mpr hlh2
    have h2 : exp (x - 1 / 12) = β * exp (-(1 / 12 : ℝ)) := by
      rw [hβx, ← exp_add]; ring_nf
    have h3 : β * (11 / 12) ≤ β * exp (-(1 / 12 : ℝ)) := mul_le_mul_of_nonneg_left hem hβ0.le
    linarith
  have hβhβ : 11 * βh ≤ 12 * β := by
    have h1 : βh ≤ exp (x + 1 / 12) := by rw [hβhx]; exact exp_le_exp.mpr hlh1
    have h2 : exp (x + 1 / 12) = β * exp (1 / 12 : ℝ) := by rw [hβx, ← exp_add]
    have h3 : β * exp (1 / 12 : ℝ) ≤ β * (12 / 11) := mul_le_mul_of_nonneg_left hep hβ0.le
    linarith
  -- the cut
  have hZh : cutZ βh = 6 * log βh := rfl
  have hZ1 : 6 * x - 1 / 2 ≤ cutZ βh := by rw [hZh]; linarith
  have hZ2 : cutZ βh ≤ 6 * x + 1 / 2 := by rw [hZh]; linarith
  have hexp : ∀ n : ℕ, ∀ r : ℝ, (n : ℝ) * x ≤ r → exp (-r) ≤ 1 / β ^ n := by
    intro n r hr
    rw [← exp_neg_nat_mul_log hβ0 n]
    exact exp_le_exp.mpr (by rw [← hx]; linarith)
  have hexp45 : exp (-(4 / 5 * cutZ βh)) ≤ 1 / β ^ 4 :=
    hexp 4 _ (by push_cast; nlinarith)
  have hexp25 : exp (-(2 * cutZ βh / 5)) ≤ 1 / β ^ 2 :=
    hexp 2 _ (by push_cast; nlinarith)
  have hexpA : exp (-(9 / 10 * (cutZ βh - 1) / √2)) ≤ 3 / β ^ 3 := by
    have hs2 : √2 < 1415 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs0 : 0 < √2 := by positivity
    have h1 : 3 * x - 1 ≤ 9 / 10 * (cutZ βh - 1) / √2 := by
      rw [le_div_iff₀ hs0]
      have : (3 * x - 1) * √2 ≤ (3 * x - 1) * (1415 / 1000) :=
        mul_le_mul_of_nonneg_left hs2.le (by linarith)
      linarith
    have h2 : exp (-(9 / 10 * (cutZ βh - 1) / √2)) ≤ exp (-(3 * x - 1)) :=
      exp_le_exp.mpr (by linarith)
    have h3 : exp (-(3 * x - 1)) = exp 1 * exp (-((3 : ℕ) * log β)) := by
      rw [← exp_add, ← hx]; push_cast; ring_nf
    rw [exp_neg_nat_mul_log hβ0 3] at h3
    have h4 := Real.exp_one_lt_d9
    have h5 : 0 ≤ 1 / β ^ 3 := by positivity
    have h6 : exp 1 * (1 / β ^ 3) ≤ 3 * (1 / β ^ 3) := mul_le_mul_of_nonneg_right (by linarith) h5
    have h7 : 3 * (1 / β ^ 3) = 3 / β ^ 3 := by ring
    linarith
  -- the cold temperature
  have hq : ∀ a ∈ Icc (ac - 1) (ac + 1), ∀ θ : ℝ,
      |θ - (log (ν * Pstar ac ^ 2 / 2) - innerC0 - cutZ βh)| ≤ 1 →
      coldQ ν a θ ≤ 10 ^ 4 / β ^ 6 := by
    intro a ha θ hθ
    have hν0 : 0 < ν := by linarith [hν.1]
    have hPa := (S.hPwin a ha).1
    have hPc0 : 0 < Pstar ac := by
      have : 0 < β * ac / 2 := by have := S.hac₁; have : 0 < ac := by linarith [S.hlog]
                                  positivity
      linarith [S.hPc₁]
    have hPa0 : 0 < Pstar a := by linarith [div_pos hPc0 (by norm_num : (0 : ℝ) < 16)]
    have hθ' := (abs_le.mp hθ).2
    have hc := innerC0_bounds
    have hA : 0 < ν * Pstar ac ^ 2 / 2 := by positivity
    have h1 : exp θ ≤ exp (log (ν * Pstar ac ^ 2 / 2) + (3 / 2 - innerC0) +
        -((6 : ℕ) * log β)) := exp_le_exp.mpr (by push_cast; rw [← hx]; linarith)
    rw [exp_add, exp_add, exp_log hA, exp_neg_nat_mul_log hβ0 6] at h1
    have h27 : exp (3 / 2 - innerC0) ≤ 27 := by
      have : exp (3 / 2 - innerC0) ≤ exp 3 := exp_le_exp.mpr (by linarith [hc.1])
      have h3 : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
      have h4 := Real.exp_one_lt_d9
      have h5 : exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (exp_pos 1).le h4.le 3
      have h6 : (2.7182818286 : ℝ) ^ 3 ≤ 27 := by norm_num
      linarith
    have hb6 : 0 < β ^ 6 := by positivity
    unfold coldQ
    rw [div_le_div_iff₀ (by positivity) hb6]
    have h2 : exp θ * β ^ 6 ≤ ν * Pstar ac ^ 2 / 2 * 27 := by
      have := mul_le_mul_of_nonneg_right h1 hb6.le
      have e : ν * Pstar ac ^ 2 / 2 * exp (3 / 2 - innerC0) * (1 / β ^ 6) * β ^ 6 =
          ν * Pstar ac ^ 2 / 2 * exp (3 / 2 - innerC0) := by field_simp
      rw [e] at this
      have := mul_le_mul_of_nonneg_left h27 hA.le
      linarith
    have h3 : Pstar ac ^ 2 ≤ 256 * Pstar a ^ 2 := by nlinarith
    have h4 : ν * Pstar ac ^ 2 ≤ ν * (256 * Pstar a ^ 2) := mul_le_mul_of_nonneg_left h3 hν0.le
    nlinarith
  -- `2·10²⁸Z⁷ ≤ β`
  have hbig : 2 * 10 ^ 28 * cutZ βh ^ 7 ≤ β := by
    have h8 := Real.pow_div_factorial_le_exp (x := x) hx0.le 8
    have hf : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [hf] at h8
    have hx7 : 0 < x ^ 7 := by positivity
    have hX : (2 * 10 ^ 28 * 7 ^ 7 * 40320 : ℝ) ≤ x := by
      have : (2 * 10 ^ 28 * 7 ^ 7 * 40320 : ℝ) ≤ 10 ^ 40 := by norm_num
      linarith
    have h1 : 2 * 10 ^ 28 * (7 * x) ^ 7 ≤ x ^ 8 / 40320 := by
      rw [le_div_iff₀ (by norm_num)]
      have e1 : 2 * 10 ^ 28 * (7 * x) ^ 7 * 40320 = (2 * 10 ^ 28 * 7 ^ 7 * 40320) * x ^ 7 := by
        ring
      have e2 : x ^ 8 = x * x ^ 7 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right hX hx7.le
    have hZ7 : cutZ βh ^ 7 ≤ (7 * x) ^ 7 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 7
    rw [hβx]
    nlinarith
  -- the window at `βh`
  have hP32h : ∀ a ∈ Icc (ac - 1) (ac + 1), Pstar a ≤ 32 * βh * a := by
    intro a ha
    have h1 := (S.hPwin a ha).2
    have hac0 : 10 ^ 6 ≤ ac := by linarith [S.hac₁, S.hlog]
    have h2 : Pstar a ≤ 16 * (β * ac + 2 * β) := by linarith
    have h3 : 16 * (β * ac + 2 * β) ≤ 32 * βh * a := by
      have h4 : 32 * (11 / 12 * β) * (ac - 1) ≤ 32 * βh * a := by
        apply mul_le_mul (by linarith) ha.1 (by linarith) (by linarith)
      nlinarith
    linarith
  exact ⟨hν, hβ1, S.hlog, by linarith, hβh, hββh, hβhβ, hh, hbig, S.hac₁,
    by linarith, by linarith, S.hPc₁, S.hPc₂, S.hPwin, S.hP32, hP32h, hexp45, hexp25, hexpA, hq,
    hac, hPc⟩


namespace ScaleFactsF

variable {β βh ν ac : ℝ}

lemma β_pos (S : ScaleFactsF β βh ν ac) : 0 < β := by linarith [S.hβ]

lemma Z_ge (S : ScaleFactsF β βh ν ac) : 6 * 10 ^ 6 ≤ cutZ βh := by
  have := S.hlogh; show 6 * 10 ^ 6 ≤ 6 * log βh; linarith

lemma Z_one (S : ScaleFactsF β βh ν ac) : 1 ≤ cutZ βh := by linarith [S.Z_ge]

lemma Z_pos (S : ScaleFactsF β βh ν ac) : 0 < cutZ βh := by linarith [S.Z_ge]

lemma ac_ge (S : ScaleFactsF β βh ν ac) : 10 ^ 6 ≤ ac := by linarith [S.hac₁, S.hlog]

lemma ac_le (S : ScaleFactsF β βh ν ac) : ac + 1 ≤ cutZ βh / 2 := by
  have := S.hac₂; show ac + 1 ≤ 6 * log βh / 2; linarith

lemma Pc_pos (S : ScaleFactsF β βh ν ac) : 0 < Pstar ac := by
  have h := S.hPc₁; have := S.β_pos; have := S.ac_ge
  have : 0 < β * ac / 2 := by positivity
  linarith

lemma P_pos (S : ScaleFactsF β βh ν ac) {a : ℝ} (ha : a ∈ Icc (ac - 1) (ac + 1)) : 0 < Pstar a := by
  have := (S.hPwin a ha).1; have := S.Pc_pos; linarith [div_pos this (by norm_num : (0 : ℝ) < 16)]

lemma a_pos (S : ScaleFactsF β βh ν ac) {a : ℝ} (ha : a ∈ Icc (ac - 1) (ac + 1)) : 0 < a := by
  linarith [ha.1, S.ac_ge]

lemma ε_pos (S : ScaleFactsF β βh ν ac) : 0 < ac * cutZ βh ^ 2 / Pstar ac := by
  have := S.Pc_pos; have := S.Z_pos; have := S.ac_ge; positivity

/-- `Z² ≤ 2βε`. -/
lemma Zsq_le (S : ScaleFactsF β βh ν ac) : cutZ βh ^ 2 ≤ 2 * β * (ac * cutZ βh ^ 2 / Pstar ac) := by
  have hP := S.Pc_pos
  have h2 := S.hPc₂
  have hac := S.ac_ge
  have hZ := S.Z_pos
  rw [mul_div_assoc', le_div_iff₀ hP]
  have : cutZ βh ^ 2 * Pstar ac ≤ cutZ βh ^ 2 * (2 * β * ac) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

/-- `βε ≤ 2Z²`. -/
lemma βε_le (S : ScaleFactsF β βh ν ac) : β * (ac * cutZ βh ^ 2 / Pstar ac) ≤ 2 * cutZ βh ^ 2 := by
  have hP := S.Pc_pos
  have h1 := S.hPc₁
  have hac := S.ac_ge
  have hZ := S.Z_pos
  rw [mul_div_assoc', div_le_iff₀ hP]
  have : cutZ βh ^ 2 * (β * ac / 2) ≤ cutZ βh ^ 2 * Pstar ac :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

/-- **Tiny terms**: `T ≤ cZ^{m+2}/β` implies `T ≤ 2cεZ^m`. -/
lemma tiny (S : ScaleFactsF β βh ν ac) (m : ℕ) {T c : ℝ} (hc : 0 ≤ c)
    (hT : T ≤ c * cutZ βh ^ (m + 2) / β) :
    T ≤ 2 * c * (ac * cutZ βh ^ 2 / Pstar ac) * cutZ βh ^ m := by
  have hb := S.β_pos
  have h := S.Zsq_le
  have e : c * cutZ βh ^ (m + 2) / β = c * cutZ βh ^ m * (cutZ βh ^ 2 / β) := by
    rw [pow_add]; ring
  have h2 : cutZ βh ^ 2 / β ≤ 2 * (ac * cutZ βh ^ 2 / Pstar ac) := by
    rw [div_le_iff₀ hb]; linarith
  have hZm : 0 ≤ c * cutZ βh ^ m := mul_nonneg hc (pow_nonneg S.Z_pos.le m)
  have := mul_le_mul_of_nonneg_left h2 hZm
  rw [e] at hT
  linarith

/-- `T ≤ c/β` implies `T ≤ 2cε`. -/
lemma tiny0 (S : ScaleFactsF β βh ν ac) {T c : ℝ} (hc : 0 ≤ c) (hT : T ≤ c / β) :
    T ≤ 2 * c * (ac * cutZ βh ^ 2 / Pstar ac) := by
  have h := S.tiny 0 hc (T := T) (by
    have hZ : 1 ≤ cutZ βh ^ 2 := one_le_pow₀ S.Z_one
    have : c / β ≤ c * cutZ βh ^ (0 + 2) / β := by
      apply div_le_div_of_nonneg_right _ S.β_pos.le
      simp only [zero_add]; nlinarith
    linarith)
  simpa using h

/-- `CεZ⁵ ≤ 1/1000` with `C = 10²⁵`. -/
lemma small (S : ScaleFactsF β βh ν ac) :
    10 ^ 25 * (ac * cutZ βh ^ 2 / Pstar ac) * cutZ βh ^ 5 ≤ 1 / 1000 := by
  have h := S.βε_le
  have hb := S.β_pos
  have hbig := S.hbig
  have hε := S.ε_pos
  have hZ := S.Z_pos
  have h1 : β * (10 ^ 25 * (ac * cutZ βh ^ 2 / Pstar ac) * cutZ βh ^ 5) ≤
      10 ^ 25 * (2 * cutZ βh ^ 2) * cutZ βh ^ 5 := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (pow_nonneg hZ.le 5))
      (by norm_num : (0 : ℝ) ≤ 10 ^ 25)
    nlinarith
  have h2 : 10 ^ 25 * (2 * cutZ βh ^ 2) * cutZ βh ^ 5 = 2 * 10 ^ 25 * cutZ βh ^ 7 := by ring
  rw [h2] at h1
  have h3 : 1000 * (2 * 10 ^ 25 * cutZ βh ^ 7) ≤ β := by linarith
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

/-- `zEps(a) ≤ 32ε` on the window. -/
lemma zEps_le (S : ScaleFactsF β βh ν ac) {a : ℝ} (ha : a ∈ Icc (ac - 1) (ac + 1)) :
    zEps a (Pstar a) (cutZ βh) ≤ 32 * (ac * cutZ βh ^ 2 / Pstar ac) := by
  unfold zEps
  have hP := S.P_pos ha
  have hPc := S.Pc_pos
  have hPa := (S.hPwin a ha).1
  have hac := S.ac_ge
  have hZ := S.Z_pos
  rw [div_le_iff₀ hP]
  have e : 32 * (ac * cutZ βh ^ 2 / Pstar ac) * Pstar a =
      2 * ac * cutZ βh ^ 2 * (16 * Pstar a / Pstar ac) := by field_simp; ring
  rw [e]
  have h1 : 1 ≤ 16 * Pstar a / Pstar ac := by rw [le_div_iff₀ hPc]; linarith
  have h2 : a * cutZ βh ^ 2 ≤ 2 * ac * cutZ βh ^ 2 := by
    have : a ≤ 2 * ac := by linarith [ha.2]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h3 : 2 * ac * cutZ βh ^ 2 ≤ 2 * ac * cutZ βh ^ 2 * (16 * Pstar a / Pstar ac) :=
    le_mul_of_one_le_right (by positivity) h1
  linarith

/-- `aZ/P ≤ 32ε` on the window. -/
lemma aZP_le (S : ScaleFactsF β βh ν ac) {a : ℝ} (ha : a ∈ Icc (ac - 1) (ac + 1)) :
    a * cutZ βh / Pstar a ≤ 32 * (ac * cutZ βh ^ 2 / Pstar ac) := by
  have h := S.zEps_le ha
  unfold zEps at h
  have hP := S.P_pos ha
  have ha0 := S.a_pos ha
  have hZ := S.Z_one
  have : a * cutZ βh / Pstar a ≤ a * cutZ βh ^ 2 / Pstar a := by
    apply div_le_div_of_nonneg_right _ hP.le
    have : a * cutZ βh ≤ a * cutZ βh * cutZ βh := le_mul_of_one_le_right (by positivity) hZ
    nlinarith
  linarith

/-- The cold temperature is tiny: `βPq ≤ 1/β` (hence `βq ≤ 1/β`). -/
lemma βPq_le (S : ScaleFactsF β βh ν ac) {a θ : ℝ} (ha : a ∈ Icc (ac - 1) (ac + 1))
    (hθ : |θ - (log (ν * Pstar ac ^ 2 / 2) - innerC0 - cutZ βh)| ≤ 1) :
    β * Pstar a * coldQ ν a θ ≤ 1 / β := by
  have hq := S.hq a ha θ hθ
  have hb := S.β_pos
  have hP := S.P_pos ha
  have hPa := (S.hPwin a ha).2
  have hPc := S.hPc₂
  have hac := S.ac_ge
  have hacZ := S.ac_le
  have hbig := S.hbig
  have hZ := S.Z_one
  have hq0 : 0 ≤ coldQ ν a θ := by
    unfold coldQ
    exact div_nonneg (exp_pos _).le (mul_nonneg (by linarith [S.hν.1]) (sq_nonneg _))
  have h1 : β * Pstar a * coldQ ν a θ ≤ β * (32 * β * ac) * (10 ^ 4 / β ^ 6) := by
    apply mul_le_mul _ hq hq0 (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) hb.le
  have h2 : β * (32 * β * ac) * (10 ^ 4 / β ^ 6) = 32 * 10 ^ 4 * ac / β ^ 4 := by
    field_simp; try ring
  have h3 : 32 * 10 ^ 4 * ac / β ^ 4 ≤ 1 / β := by
    rw [div_le_div_iff₀ (by positivity) hb]
    have hZ7 : cutZ βh ≤ cutZ βh ^ 7 := by
      calc cutZ βh = cutZ βh ^ 1 := (pow_one _).symm
        _ ≤ cutZ βh ^ 7 := pow_le_pow_right₀ hZ (by norm_num)
    have hb3 : β ≤ β ^ 3 := le_self_pow₀ S.hβ (by norm_num)
    have hZ70 : 0 ≤ cutZ βh ^ 7 := by positivity
    have : 32 * 10 ^ 4 * ac ≤ β ^ 3 := by linarith
    have e : β ^ 4 = β ^ 3 * β := by ring
    rw [e]; nlinarith
  linarith

/-- The hot edge fuel is tiny: `PA ≤ 1/β`, and `hotCentLip ≤ 1/β`. -/
lemma hot_tiny (S : ScaleFactsF β βh ν ac) :
    (∀ a ∈ Icc (ac - 1) (ac + 1), ∀ lam ∈ Icc (9 / 10 : ℝ) (11 / 10), ∀ s ∈ Icc (-1 : ℝ) 1,
      Pstar a * hotA βh lam s ≤ 1 / β) ∧ hotCentLip βh (ac + 1) ≤ 1 / β := by
  have hb := S.β_pos
  have hZ := S.Z_one
  have hacZ := S.ac_le
  have hac := S.ac_ge
  have hbig := S.hbig
  have hE := S.hexpA
  have hE0 := exp_pos (-(9 / 10 * (cutZ βh - 1) / √2))
  have hZ7 : cutZ βh ^ 2 ≤ cutZ βh ^ 7 := pow_le_pow_right₀ hZ (by norm_num)
  have hZ2 : cutZ βh ≤ cutZ βh ^ 2 := by nlinarith
  constructor
  · intro a ha lam hl s hs
    have hA := hotA_le hZ hl hs
    have hA0 : 0 ≤ hotA βh lam s := (innerTheta_pos _).le
    have hP := S.hP32 a ha
    have hP0 := S.P_pos ha
    have h1 : Pstar a * hotA βh lam s ≤ (32 * β * (ac + 1)) * (2 * (3 / β ^ 3)) := by
      apply mul_le_mul _ (by linarith) hA0 (by positivity)
      have : 32 * β * a ≤ 32 * β * (ac + 1) := mul_le_mul_of_nonneg_left ha.2 (by positivity)
      linarith
    have h2 : (32 * β * (ac + 1)) * (2 * (3 / β ^ 3)) = 192 * (ac + 1) / β ^ 2 := by
      field_simp; ring
    have h3 : 192 * (ac + 1) / β ^ 2 ≤ 1 / β := by
      rw [div_le_div_iff₀ (by positivity) hb]
      have : 192 * (ac + 1) ≤ β := by nlinarith
      nlinarith
    linarith
  · unfold hotCentLip
    have hβh0 := S.hβh
    have hβh2 : βh ≤ 2 * β := by linarith [S.hβhβ]
    have h1 : 10 ^ 7 * cutZ βh * (32 * βh * (ac + 1)) * (2 * exp (-(9 / 10 * (cutZ βh - 1) / √2))) ≤
        10 ^ 7 * cutZ βh * (32 * βh * (ac + 1)) * (2 * (3 / β ^ 3)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hc0 : 0 ≤ 10 ^ 7 * cutZ βh * 32 * (ac + 1) * (2 * (3 / β ^ 3)) := by positivity
    have h1' : 10 ^ 7 * cutZ βh * (32 * βh * (ac + 1)) * (2 * (3 / β ^ 3)) ≤
        10 ^ 7 * cutZ βh * (32 * (2 * β) * (ac + 1)) * (2 * (3 / β ^ 3)) := by
      have e1 : 10 ^ 7 * cutZ βh * (32 * βh * (ac + 1)) * (2 * (3 / β ^ 3)) =
          (10 ^ 7 * cutZ βh * 32 * (ac + 1) * (2 * (3 / β ^ 3))) * βh := by ring
      have e2 : 10 ^ 7 * cutZ βh * (32 * (2 * β) * (ac + 1)) * (2 * (3 / β ^ 3)) =
          (10 ^ 7 * cutZ βh * 32 * (ac + 1) * (2 * (3 / β ^ 3))) * (2 * β) := by ring
      rw [e1, e2]; exact mul_le_mul_of_nonneg_left hβh2 hc0
    have h2 : 10 ^ 7 * cutZ βh * (32 * (2 * β) * (ac + 1)) * (2 * (3 / β ^ 3)) =
        384 * 10 ^ 7 * cutZ βh * (ac + 1) / β ^ 2 := by field_simp; ring
    have h3 : 384 * 10 ^ 7 * cutZ βh * (ac + 1) / β ^ 2 ≤ 1 / β := by
      rw [div_le_div_iff₀ (by positivity) hb]
      have h4 : cutZ βh * (ac + 1) ≤ cutZ βh ^ 2 := by nlinarith
      have : 384 * 10 ^ 7 * cutZ βh * (ac + 1) ≤ β := by nlinarith
      nlinarith
    linarith

/-- The chain-rule terms are tiny: `L_μ·M ≤ 1/β` for the three `μ`-Lipschitz constants, with
`M = 2μ_max = 820(a_c + 1)/β`. -/
lemma mu_tiny (S : ScaleFactsF β βh ν ac) {L : ℝ}
    (hL : L ≤ 10 ^ 18 * cutZ βh ^ 4 / (Pstar ac / 16) ∨ L ≤ 1 / β) (hL0 : 0 ≤ L) :
    L * (2 * (410 * (ac + 1) / β)) ≤ 1 / β := by
  have hb := S.β_pos
  have hZ := S.Z_one
  have hacZ := S.ac_le
  have hac := S.ac_ge
  have hbig := S.hbig
  have hPc := S.hPc₁
  have hPc0 := S.Pc_pos
  have hZ7 : cutZ βh ^ 5 ≤ cutZ βh ^ 7 := pow_le_pow_right₀ hZ (by norm_num)
  have hM0 : 0 ≤ 2 * (410 * (ac + 1) / β) := by positivity
  rcases hL with hL | hL
  · have h1 : L * (2 * (410 * (ac + 1) / β)) ≤
        10 ^ 18 * cutZ βh ^ 4 / (Pstar ac / 16) * (2 * (410 * (ac + 1) / β)) :=
      mul_le_mul_of_nonneg_right hL hM0
    have h2 : 10 ^ 18 * cutZ βh ^ 4 / (Pstar ac / 16) * (2 * (410 * (ac + 1) / β)) =
        16 * 820 * 10 ^ 18 * cutZ βh ^ 4 * (ac + 1) / (Pstar ac * β) := by
      field_simp; ring
    have h3 : 16 * 820 * 10 ^ 18 * cutZ βh ^ 4 * (ac + 1) / (Pstar ac * β) ≤ 1 / β := by
      rw [div_le_div_iff₀ (by positivity) hb]
      have h4 : cutZ βh ^ 4 * (ac + 1) ≤ cutZ βh ^ 5 := by
        have : cutZ βh ^ 5 = cutZ βh ^ 4 * cutZ βh := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h5 : 16 * 820 * 10 ^ 18 * cutZ βh ^ 4 * (ac + 1) ≤ β * ac / 2 := by
        have : 16 * 820 * 10 ^ 18 * cutZ βh ^ 5 ≤ β / 2 := by nlinarith
        have h6 : β / 2 ≤ β * ac / 2 := by nlinarith
        nlinarith
      have : 16 * 820 * 10 ^ 18 * cutZ βh ^ 4 * (ac + 1) ≤ Pstar ac := by linarith
      nlinarith
    linarith
  · have h1 : L * (2 * (410 * (ac + 1) / β)) ≤ 1 / β * (2 * (410 * (ac + 1) / β)) :=
      mul_le_mul_of_nonneg_right hL hM0
    have h2 : 2 * (410 * (ac + 1) / β) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hb]
      have hZ1 : cutZ βh ≤ cutZ βh ^ 7 := by
        calc cutZ βh = cutZ βh ^ 1 := (pow_one _).symm
          _ ≤ cutZ βh ^ 7 := pow_le_pow_right₀ hZ (by norm_num)
      have hZ70 : 0 ≤ cutZ βh ^ 7 := by positivity
      linarith
    have h3 : 1 / β * (2 * (410 * (ac + 1) / β)) ≤ 1 / β * 1 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith


/-- `βq ≤ 1/β`. -/
lemma βq_le (S : ScaleFactsF β βh ν ac) {a θ : ℝ} (ha : a ∈ Icc (ac - 1) (ac + 1))
    (hθ : |θ - (log (ν * Pstar ac ^ 2 / 2) - innerC0 - cutZ βh)| ≤ 1) :
    β * coldQ ν a θ ≤ 1 / β := by
  have h := S.βPq_le ha hθ
  have hb := S.β_pos
  have hP1 : 1 ≤ Pstar a := by
    have := (S.hPwin a ha).1; have := S.hPc₁; have := S.ac_ge
    have : 32 ≤ β * ac / 2 := by nlinarith [S.hβ]
    linarith
  have hq0 : 0 ≤ coldQ ν a θ := by
    unfold coldQ
    exact div_nonneg (exp_pos _).le (mul_nonneg (by linarith [S.hν.1]) (sq_nonneg _))
  have : β * coldQ ν a θ ≤ β * Pstar a * coldQ ν a θ := by
    have := mul_le_mul_of_nonneg_left hP1 (mul_nonneg hb.le hq0)
    nlinarith
  linarith

/-- Collecting terms: `c₁ε + c₂εZ + c₃εZ⁴ ≤ 10²⁵εZ⁴` when `c₁ + c₂ + c₃ ≤ 10²⁵`. -/
lemma collect (S : ScaleFactsF β βh ν ac) {T c₁ c₂ c₃ : ℝ} (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂)
    (h3 : 0 ≤ c₃) (hc : c₁ + c₂ + c₃ ≤ 10 ^ 25)
    (hT : T ≤ c₁ * (ac * cutZ βh ^ 2 / Pstar ac) + c₂ * (ac * cutZ βh ^ 2 / Pstar ac) * cutZ βh +
      c₃ * (ac * cutZ βh ^ 2 / Pstar ac) * cutZ βh ^ 4) :
    T ≤ 10 ^ 25 * (ac * cutZ βh ^ 2 / Pstar ac) * cutZ βh ^ 4 := by
  have hε := S.ε_pos
  have hZ := S.Z_one
  set ε := ac * cutZ βh ^ 2 / Pstar ac
  have hZ4 : 1 ≤ cutZ βh ^ 4 := one_le_pow₀ hZ
  have hZZ4 : cutZ βh ≤ cutZ βh ^ 4 := by
    calc cutZ βh = cutZ βh ^ 1 := (pow_one _).symm
      _ ≤ cutZ βh ^ 4 := pow_le_pow_right₀ hZ (by norm_num)
  have a1 : c₁ * ε ≤ c₁ * (ε * cutZ βh ^ 4) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hε.le hZ4) h1
  have a2 : c₂ * ε * cutZ βh ≤ c₂ * (ε * cutZ βh ^ 4) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZZ4 hε.le) h2
  have a3 : (c₁ + c₂ + c₃) * (ε * cutZ βh ^ 4) ≤ 10 ^ 25 * (ε * cutZ βh ^ 4) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  nlinarith


/-- `zoneLipK βh (32ε) ≤ 800ε + 3·10⁴K·32εZ⁴`. -/
lemma zoneLipK_le (S : ScaleFactsF β βh ν ac) :
    zoneLipK βh (32 * (ac * cutZ βh ^ 2 / Pstar ac)) ≤ 800 * (ac * cutZ βh ^ 2 / Pstar ac) +
      30000 * (3 * 10 ^ 9 + 13) * 32 * (ac * cutZ βh ^ 2 / Pstar ac) * cutZ βh ^ 4 := by
  unfold zoneLipK
  have hb := S.β_pos
  have he := S.hexp25
  have hZ := S.Z_pos
  have h1 : 400 * cutZ βh ^ 2 * exp (-(2 * cutZ βh / 5)) ≤ 400 * cutZ βh ^ (0 + 2) / β := by
    have h2 : 1 / β ^ 2 ≤ 1 / β := by
      apply div_le_div_of_nonneg_left (by norm_num) hb
      nlinarith [S.hβ]
    have h3 : 400 * cutZ βh ^ 2 * exp (-(2 * cutZ βh / 5)) ≤ 400 * cutZ βh ^ 2 * (1 / β) :=
      mul_le_mul_of_nonneg_left (he.trans h2) (by positivity)
    have e : 400 * cutZ βh ^ (0 + 2) / β = 400 * cutZ βh ^ 2 * (1 / β) := by
      simp only [zero_add]; ring
    linarith
  have h4 := S.tiny 0 (by norm_num : (0 : ℝ) ≤ 400) h1
  simp only [pow_zero, mul_one] at h4
  nlinarith

/-- `1/β ≤ 2ε`. -/
lemma inv_le (S : ScaleFactsF β βh ν ac) : 1 / β ≤ 2 * (ac * cutZ βh ^ 2 / Pstar ac) := by
  have := S.tiny0 (c := 1) (T := 1 / β) (by norm_num) (by rw [one_div])
  linarith

/-- The two cuts differ by at most `1/2`. -/
lemma cut_close (S : ScaleFactsF β βh ν ac) : |cutZ βh - cutZ β| ≤ 1 / 2 := by
  rw [show cutZ βh - cutZ β = 6 * (log βh - log β) by unfold cutZ; ring, abs_mul]
  have := S.hhh; norm_num; linarith

lemma Zβ_pos (S : ScaleFactsF β βh ν ac) : 0 < cutZ β := by
  have := S.hlog; show 0 < 6 * log β; linarith

/-- `aZ/P ≤ 32ε` on the window, with the physical cut in the numerator. -/
lemma aZP_le' (S : ScaleFactsF β βh ν ac) {a : ℝ} (ha : a ∈ Icc (ac - 1) (ac + 1)) :
    a * cutZ β / Pstar a ≤ 32 * (ac * cutZ βh ^ 2 / Pstar ac) := by
  have h := S.zEps_le ha
  unfold zEps at h
  have hP := S.P_pos ha
  have ha0 := S.a_pos ha
  have hZ := S.Z_ge
  have hc := abs_le.mp S.cut_close
  have : a * cutZ β / Pstar a ≤ a * cutZ βh ^ 2 / Pstar a := by
    apply div_le_div_of_nonneg_right _ hP.le
    have h1 : cutZ β ≤ cutZ βh ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left h1 ha0.le
  linarith

end ScaleFactsF

/-! ### The matching inputs at an admissible cut -/

/-- **The localized centroid at an admissible cut**: the cold centroid at the physical `β` and the
cut `cutZ βh`, and the middle and hot centroids at the cut `cutZ βh`. -/
noncomputable def mG5F (K K' : ℝ → ℝ → ℝ) (β βh ν : ℝ) (y : V5) : ℝ :=
  cGF K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) +
    zMid 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 +
    hotCent 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1

/-- **The inputs of Lemma `matchv3:closure` at the physical `β` and the cut `Z = cutZ βh`**: as
`matchData`, with the cut `Z` in the regions and in the scaled variables, and the physical `β` in
the cold reaction, in `Λ` and in `a_c`. -/
noncomputable def matchDataF (K K' : ℝ → ℝ → ℝ) (β βh ν : ℝ) : MatchInputs where
  Z := cutZ βh
  c₀ := innerC0
  ac := mAc K K' β ν
  ε := mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν)
  C := 10 ^ 25
  Cw := 2
  δa := 1 / 100
  δη := 1 / (100 * cutZ βh)
  Λ := fun a η => LambdaM K K' β ν innerC0 a η
  Λa := fun a η => deriv (fun a => LambdaM K K' β ν innerC0 a η) a
  Λη := fun a η => deriv (fun η => LambdaM K K' β ν innerC0 a η) η
  ws := fun a => log (ν * Pstar a ^ 2 / 2)
  ws' := fun a => 2 * PstarD a / Pstar a
  l1 := fun y => cL1F K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2)
  l2 := fun y => cL2F K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2)
  l3 := fun y => cL3F K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2)
  e1 := fun y => zE1 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1
  e2 := fun y => zE2 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1
  de := fun y => zDe 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1
  dEta := fun y => zDEta 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1
  R5 := fun y => mG5F K K' β βh ν y - (y.1 * (y.2.1 - innerC0) + innerC0)

/-- **At the standard cut the data are the standard ones.** -/
theorem matchDataF_self (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) :
    matchDataF K K' β β ν = matchData K K' β ν := by
  simp only [matchDataF, matchData, mG5F, mG5, cL1F, cL2F, cL3F, cGF, sub_self, add_zero]

/-- The regional facts used to verify `MatchHyp` at the physical `β` and the cut `cutZ βh`. The
cold bounds keep the physical cut `cutZ β` of the uniform cold theorems. -/
structure InputFactsF (K K' : ℝ → ℝ → ℝ) (β βh ν : ℝ) : Prop where
  S : ScaleFactsF β βh ν (mAc K K' β ν)
  hΛ0 : LambdaM K K' β ν innerC0 (mAc K K' β ν) innerC0 = 0
  hΛ : ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1), ∀ z ∈ Icc (innerC0 - 1) (innerC0 + 1),
    (∃ L, HasDerivAt (fun a => LambdaM K K' β ν innerC0 a z) L a ∧
      |L - (-1 / 2 + 1 / (2 * a))| ≤ 400 * (1 / a ^ 2 + 1 / Pstar a)) ∧
    (∃ L, HasDerivAt (fun z => LambdaM K K' β ν innerC0 a z) L z ∧ |L| ≤ 400 / Pstar a)
  hμ : ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1), ∀ z ∈ Icc (innerC0 - 1) (innerC0 + 1),
    0 < mMu K ν a z ∧ mMu K ν a z ≤ 410 * (mAc K K' β ν + 1) / β
  hμa : ∀ z ∈ Icc (innerC0 - 1) (innerC0 + 1), ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1),
    ∀ a' ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1),
    |mMu K ν a' z - mMu K ν a z| ≤ 2 * (410 * (mAc K K' β ν + 1) / β) * |a' - a|
  hμz : ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1), ∀ z ∈ Icc (innerC0 - 1) (innerC0 + 1),
    ∀ z' ∈ Icc (innerC0 - 1) (innerC0 + 1),
    |mMu K ν a z' - mMu K ν a z| ≤ 2 * (410 * (mAc K K' β ν + 1) / β) * |z' - z|
  hcoldV : ∀ a z θ : ℝ, |a - mAc K K' β ν| ≤ 1 → |z - innerC0| ≤ 1 →
    coldQ ν a θ ≤ 10 ^ 4 / β ^ 6 →
    |cL1F K K' ν β βh a z θ| ≤ 100 * a * cutZ β / Pstar a ∧
    |cL2F K K' ν β βh a z θ| ≤ 100 * a * cutZ β / Pstar a ∧
    |cL3F K K' ν β βh a z θ| ≤ 100 * a * cutZ β / Pstar a ∧
    |cGF K K' ν β βh a z θ| ≤ 200 * β * Pstar a * coldQ ν a θ
  hcoldL : ∀ {a₀ z₀ θ₀ ca cz cθ lo hi κ κq κa κG : ℝ}, lo < hi → 0 ≤ κ → 0 ≤ κq → 0 ≤ κa →
    0 ≤ κG →
    (∀ x ∈ Icc lo hi, 0 < a₀ + ca * x ∧ |a₀ + ca * x - mAc K K' β ν| ≤ 1 ∧
      |z₀ + cz * x - innerC0| ≤ 1 ∧ coldQ ν (a₀ + ca * x) (θ₀ + cθ * x) ≤ 10 ^ 4 / β ^ 6 ∧
      (a₀ + ca * x) * cutZ β / Pstar (a₀ + ca * x) ≤ κ ∧
      β * coldQ ν (a₀ + ca * x) (θ₀ + cθ * x) ≤ κq ∧ (a₀ + ca * x) * cutZ β ≤ κa ∧
      β * Pstar (a₀ + ca * x) * coldQ ν (a₀ + ca * x) (θ₀ + cθ * x) ≤ κG) →
    ∀ {x₀ x₁ : ℝ}, x₀ ∈ Icc lo hi → x₁ ∈ Icc lo hi →
    |cL1F K K' ν β βh (a₀ + ca * x₁) (z₀ + cz * x₁) (θ₀ + cθ * x₁) -
        cL1F K K' ν β βh (a₀ + ca * x₀) (z₀ + cz * x₀) (θ₀ + cθ * x₀)| ≤
      10 ^ 8 * (κ * (|ca| + |cz|) + κq * |cθ|) * |x₁ - x₀| ∧
    |cL2F K K' ν β βh (a₀ + ca * x₁) (z₀ + cz * x₁) (θ₀ + cθ * x₁) -
        cL2F K K' ν β βh (a₀ + ca * x₀) (z₀ + cz * x₀) (θ₀ + cθ * x₀)| ≤
      10 ^ 8 * (κ * (|ca| + |cz|) + κq * |cθ|) * |x₁ - x₀| ∧
    |cL3F K K' ν β βh (a₀ + ca * x₁) (z₀ + cz * x₁) (θ₀ + cθ * x₁) -
        cL3F K K' ν β βh (a₀ + ca * x₀) (z₀ + cz * x₀) (θ₀ + cθ * x₀)| ≤
      10 ^ 8 * (κ * (|ca| + |cz|) + κq * |cθ|) * |x₁ - x₀| ∧
    |cGF K K' ν β βh (a₀ + ca * x₁) (z₀ + cz * x₁) (θ₀ + cθ * x₁) -
        cGF K K' ν β βh (a₀ + ca * x₀) (z₀ + cz * x₀) (θ₀ + cθ * x₀)| ≤
      10 ^ 8 * (κa * (|ca| + |cz|) + |cθ|) * κG * |x₁ - x₀|

set_option maxHeartbeats 4000000 in
/-- **The regional facts at every admissible cut**: for every sufficiently large `β`, every `βh`
with `|log βh - log β| ≤ 1/12`, uniformly in `ν ∈ [1/2, 1]`. -/
theorem input_factsF (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ βh : ℝ, 0 < βh → |log βh - log β| ≤ 1 / 12 →
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, InputFactsF K K' β βh ν := by
  obtain ⟨β₁, -, -, hroot⟩ := hF.coldA_spec
  obtain ⟨Amd, hAmd, hmd⟩ := hF.matching_derivatives'
  obtain ⟨Amu, hAmu, hmu⟩ := ColdFamily.mu_curve hF
  obtain ⟨βV, hV⟩ := ColdFamily.cold_map_values_unif hF (|innerC0| + 1) (10 ^ 4)
  obtain ⟨βL, hL⟩ := ColdFamily.cold_lip_line_unif hF (|innerC0| + 1) (10 ^ 4)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 10 ^ 40 + Amd + Amu := ⟨_, rfl⟩
  refine ⟨max (max (β₁ + 1) βV) (max βL (exp X)), ?_⟩
  intro β hβ βh hβh hh ν hν
  have hβ₁ : β₁ < β := by
    have := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβ); linarith
  have hβV : βV ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβ)
  have hβL : βL ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβ)
  have hβX : exp X ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβ)
  have hlogβ : X ≤ log β := by
    rw [← log_exp X]; exact log_le_log (exp_pos X) hβX
  obtain ⟨-, -, hΛ0, hac, hPc, -, hμb⟩ := hroot ν hν innerC0 β hβ₁
  have S : ScaleFactsF β βh ν (mAc K K' β ν) := scale_factsF hν (by linarith) hac hPc hβh hh
  have hb : 0 < β := by linarith [S.hβ]
  have hac₁ := S.hac₁
  have hac0 : 10 ^ 6 ≤ mAc K K' β ν := by linarith [S.hlog]
  have haA : ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1), Amd ≤ a ∧ Amu ≤ a ∧ 400 ≤ a := by
    intro a ha
    refine ⟨by linarith [ha.1], by linarith [ha.1], by linarith [ha.1]⟩
  have hzw : ∀ z ∈ Icc (innerC0 - 1) (innerC0 + 1), |z - innerC0| ≤ 1 := fun z hz =>
    abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have haw : ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1), |a - mAc K K' β ν| ≤ 1 :=
    fun a ha => abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hμmax : ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1),
      ∀ z ∈ Icc (innerC0 - 1) (innerC0 + 1),
      0 < mMu K ν a z ∧ mMu K ν a z ≤ 410 * (mAc K K' β ν + 1) / β := by
    intro a ha z hz
    refine ⟨ColdFamily.muK_pos hF hν (haA a ha).2.2 (hzw z hz), ?_⟩
    have h1 := (hμb a z (haw a ha) (hzw z hz)).1
    have h2 : 410 * a / β ≤ 410 * (mAc K K' β ν + 1) / β :=
      div_le_div_of_nonneg_right (by linarith [ha.2]) hb.le
    exact h1.trans h2
  have hM0 : 0 ≤ 2 * (410 * (mAc K K' β ν + 1) / β) := by positivity
  -- the shift of the cold constant
  obtain ⟨d, hd⟩ : ∃ d, d = cutZ βh - cutZ β := ⟨_, rfl⟩
  have hd1 : |d| ≤ 1 / 2 := by
    rw [hd, show cutZ βh - cutZ β = 6 * (log βh - log β) by unfold cutZ; ring, abs_mul]
    norm_num; linarith
  have hcd : |innerC0 + d| ≤ |innerC0| + 1 := by
    have := abs_add_le innerC0 d; linarith
  have hroot' : ∀ a, |a - mAc K K' β ν| ≤ 1 →
      |a - acRoot K K' ν (innerC0 + d) (coldA K K') β| ≤ 1 := by
    intro a ha
    rw [acRoot_congr K K' ν (innerC0 + d) innerC0]; exact ha
  have hzs : ∀ z, |z - innerC0| ≤ 1 → |z + d - (innerC0 + d)| ≤ 1 := by
    intro z hz; rw [show z + d - (innerC0 + d) = z - innerC0 by ring]; exact hz
  refine ⟨S, hΛ0, ?_, hμmax, ?_, ?_, ?_, ?_⟩
  · intro a ha z hz
    obtain ⟨h1, h2, -, -⟩ := hmd ν hν innerC0 β z a (haA a ha).1 (hzw z hz)
    exact ⟨h1, h2⟩
  · intro z hz a ha a' ha'
    refine lip_of_curves (g := fun a => mMu K ν a z) (lo := mAc K K' β ν - 1)
      (hi := mAc K K' β ν + 1) (by linarith) hM0 ?_ ha ha'
    intro x r₀ x' hx hx' hxe
    have hx0 := hxe.self_of_nhds
    obtain ⟨μ', hμ', hbd⟩ := hmu ν hν innerC0 (a := x) (z := fun _ => z) (t₀ := r₀) (a' := x')
      (z' := 0) hx (hasDerivAt_const _ _) (haA _ hx0).2.1 (hzw z hz)
    refine ⟨μ', hμ', ?_⟩
    have hm := hμmax (x r₀) hx0 z hz
    simp only [abs_zero, add_zero] at hbd
    have : 2 * mMu K ν (x r₀) z * |x'| ≤ 2 * (410 * (mAc K K' β ν + 1) / β) * 1 := by
      apply mul_le_mul (by linarith [hm.2]) hx' (abs_nonneg _) hM0
    unfold mMu at this hm
    linarith
  · intro a ha z hz z' hz'
    refine lip_of_curves (g := fun z => mMu K ν a z) (lo := innerC0 - 1)
      (hi := innerC0 + 1) (by linarith) hM0 ?_ hz hz'
    intro x r₀ x' hx hx' hxe
    have hx0 := hxe.self_of_nhds
    obtain ⟨μ', hμ', hbd⟩ := hmu ν hν innerC0 (a := fun _ => a) (z := x) (t₀ := r₀) (a' := 0)
      (z' := x') (hasDerivAt_const _ _) hx (haA a ha).2.1 (hzw _ hx0)
    refine ⟨μ', hμ', ?_⟩
    have hm := hμmax a ha (x r₀) hx0
    simp only [abs_zero, zero_add] at hbd
    have : 2 * mMu K ν a (x r₀) * |x'| ≤ 2 * (410 * (mAc K K' β ν + 1) / β) * 1 := by
      apply mul_le_mul (by linarith [hm.2]) hx' (abs_nonneg _) hM0
    unfold mMu at this hm
    linarith
  · intro a z θ ha hz hq
    have h := hV (innerC0 + d) hcd β hβV ν hν a (z + d) θ (hroot' a ha) (hzs z hz) hq
    simp only [cL1F, cL2F, cL3F, cGF, ← hd]
    exact h
  · intro a₀ z₀ θ₀ ca cz cθ lo hi κ κq κa κG hlohi hκ hκq hκa hκG hbox x₀ x₁ hx₀ hx₁
    have h := hL (innerC0 + d) hcd β hβL ν hν (a₀ := a₀) (z₀ := z₀ + d) (θ₀ := θ₀) (ca := ca)
      (cz := cz) (cθ := cθ) hlohi hκ hκq hκa hκG
      (fun x hx => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hbox x hx
        refine ⟨b1, hroot' _ b2, ?_, b4, b5, b6, b7, b8⟩
        rw [show z₀ + d + cz * x - (innerC0 + d) = z₀ + cz * x - innerC0 by ring]; exact b3)
      hx₀ hx₁
    have e : ∀ x : ℝ, z₀ + cz * x + d = z₀ + d + cz * x := fun x => by ring
    simp only [cL1F, cL2F, cL3F, cGF, ← hd, e]
    exact h

/-- `θ_c = w_*(a_c) - c₀ - Z` at the cut `Z = cutZ βh`. -/
noncomputable def mThcF (K K' : ℝ → ℝ → ℝ) (β βh ν : ℝ) : ℝ :=
  log (ν * Pstar (mAc K K' β ν) ^ 2 / 2) - innerC0 - cutZ βh


namespace InputFactsF

variable {β βh ν : ℝ}

/-- The hot parameter box of the matching box. -/
lemma hotBox (I : InputFactsF K K' β βh ν) :
    HotBoxHyp 1000 innerC0 βh ν (mAc K K' β ν - 1) (mAc K K' β ν + 1)
      (410 * (mAc K K' β ν + 1) / β)
      (32 * (mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν))) (Pstar (mAc K K' β ν) / 16) := by
  have S := I.S
  have hb := S.β_pos
  have hac := S.ac_ge
  refine ⟨?_, S.hν, by linarith [S.hach], by linarith [S.hac₂], by linarith, S.hP32h, ?_,
    fun a ha => S.zEps_le ha, by linarith [S.Pc_pos], fun a ha => (S.hPwin a ha).1⟩
  · have := S.hlogh
    have hc : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [innerC0_bounds.1],
      by linarith [innerC0_bounds.2]⟩
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
    linarith
  · have hβh0 := S.hβh
    have hβh2 : βh ≤ 2 * β := by linarith [S.hβhβ]
    rw [div_le_div_iff₀ hb hβh0]
    have h1 : 410 * (mAc K K' β ν + 1) * βh ≤ 410 * (mAc K K' β ν + 1) * (2 * β) :=
      mul_le_mul_of_nonneg_left hβh2 (by positivity)
    nlinarith

/-- The memberships of a point of the matching box. -/
lemma box_mem (I : InputFactsF K K' β βh ν) {y : V5} (hy : y ∈ (matchDataF K K' β βh ν).box) :
    y.1 ∈ Icc (9 / 10 : ℝ) (11 / 10) ∧ y.2.1 ∈ Icc (-1 : ℝ) 1 ∧
      y.2.2.1 ∈ Icc (innerC0 - 1) (innerC0 + 1) ∧
      y.2.2.2.1 ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1) ∧
      y.2.2.2.2 ∈ Icc (mThcF K K' β βh ν / cutZ βh - 1 / cutZ βh) (mThcF K K' β βh ν / cutZ βh + 1 / cutZ βh) ∧
      |cutZ βh * y.2.2.2.2 - mThcF K K' β βh ν| ≤ 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hy
  change |y.2.2.2.2 - mThcF K K' β βh ν / cutZ βh| ≤ 1 / cutZ βh at h5
  change |y.2.2.1 - innerC0| ≤ 1 at h3
  change |y.2.2.2.1 - mAc K K' β ν| ≤ 1 at h4
  have hZ := I.S.Z_pos
  have a1 := abs_le.mp h1; have a2 := abs_le.mp h2; have a3 := abs_le.mp h3
  have a4 := abs_le.mp h4; have a5 := abs_le.mp h5
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  have e : cutZ βh * y.2.2.2.2 - mThcF K K' β βh ν =
      cutZ βh * (y.2.2.2.2 - mThcF K K' β βh ν / cutZ βh) := by field_simp
  rw [e, abs_mul, abs_of_pos hZ]
  calc cutZ βh * |y.2.2.2.2 - mThcF K K' β βh ν / cutZ βh| ≤ cutZ βh * (1 / cutZ βh) :=
        mul_le_mul_of_nonneg_left h5 hZ.le
    _ = 1 := by field_simp

end InputFactsF
namespace InputFactsF

variable {β βh ν : ℝ}

/-- The cold regime at a point of the box, with the uniform constants
`κ = 32ε`, `κ_q = 1/β`, `κ_a = Z²`, `κ_G = 1/β`. -/
lemma cold_point (I : InputFactsF K K' β βh ν) {a z θ : ℝ}
    (ha : a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1)) (hz : z ∈ Icc (innerC0 - 1) (innerC0 + 1))
    (hθ : |θ - mThcF K K' β βh ν| ≤ 1) :
    0 < a ∧ |a - mAc K K' β ν| ≤ 1 ∧ |z - innerC0| ≤ 1 ∧ coldQ ν a θ ≤ 10 ^ 4 / β ^ 6 ∧
      a * cutZ β / Pstar a ≤ 32 * (mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν)) ∧
      β * coldQ ν a θ ≤ 1 / β ∧ a * cutZ β ≤ cutZ βh ^ 2 ∧
      β * Pstar a * coldQ ν a θ ≤ 1 / β := by
  have S := I.S
  have hac := S.ac_le
  have hZ := S.Z_pos
  refine ⟨S.a_pos ha, abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩,
    abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩, S.hq a ha θ hθ, S.aZP_le' ha,
    S.βq_le ha hθ, ?_, S.βPq_le ha hθ⟩
  have hc := abs_le.mp S.cut_close
  have ha2 : a ≤ cutZ βh / 2 := by linarith [ha.2]
  have ha0 := S.a_pos ha
  have hZβ : cutZ β ≤ cutZ βh + 1 / 2 := by linarith
  have hZβ0 := S.Zβ_pos
  have hZ1 := S.Z_one
  have h1 : a * cutZ β ≤ cutZ βh / 2 * (cutZ βh + 1 / 2) :=
    mul_le_mul ha2 hZβ hZβ0.le (by positivity)
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **The cold data are Lipschitz on the matching box**: `ℓ₁, ℓ₂, ℓ₃` with the constant
`2·10⁸·32ε + 10⁸Z/β`, and `G_cold` with `2·10⁸Z²/β + 10⁸Z/β`. -/
theorem lip_cold (I : InputFactsF K K' β βh ν) {y y' : V5} (hy : y ∈ (matchDataF K K' β βh ν).box)
    (hy' : y' ∈ (matchDataF K K' β βh ν).box) :
    (|cL1F K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) -
        cL1F K K' ν β βh y'.2.2.2.1 y'.2.2.1 (cutZ βh * y'.2.2.2.2)| ≤
      (0 + 0 + 10 ^ 8 * (32 * (mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν))) +
        10 ^ 8 * (32 * (mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν))) +
        10 ^ 8 * (1 / β * cutZ βh)) * dist y y') ∧
    (|cL2F K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) -
        cL2F K K' ν β βh y'.2.2.2.1 y'.2.2.1 (cutZ βh * y'.2.2.2.2)| ≤
      (0 + 0 + 10 ^ 8 * (32 * (mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν))) +
        10 ^ 8 * (32 * (mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν))) +
        10 ^ 8 * (1 / β * cutZ βh)) * dist y y') ∧
    (|cL3F K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) -
        cL3F K K' ν β βh y'.2.2.2.1 y'.2.2.1 (cutZ βh * y'.2.2.2.2)| ≤
      (0 + 0 + 10 ^ 8 * (32 * (mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν))) +
        10 ^ 8 * (32 * (mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν))) +
        10 ^ 8 * (1 / β * cutZ βh)) * dist y y') ∧
    (|cGF K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) -
        cGF K K' ν β βh y'.2.2.2.1 y'.2.2.1 (cutZ βh * y'.2.2.2.2)| ≤
      (0 + 0 + 10 ^ 8 * cutZ βh ^ 2 * (1 / β) + 10 ^ 8 * cutZ βh ^ 2 * (1 / β) +
        10 ^ 8 * cutZ βh * (1 / β)) * dist y y') := by
  have S := I.S
  have hZ := S.Z_pos
  have hb := S.β_pos
  have hε := S.ε_pos
  set ε := mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν) with hεdef
  obtain ⟨-, -, hz, ha, ht, -⟩ := I.box_mem hy
  obtain ⟨-, -, hz', ha', ht', -⟩ := I.box_mem hy'
  have hκ : (0 : ℝ) ≤ 32 * ε := by positivity
  have hκq : (0 : ℝ) ≤ 1 / β := by positivity
  have hκa : (0 : ℝ) ≤ cutZ βh ^ 2 := by positivity
  -- the θ-window
  have htw : ∀ t ∈ Icc (mThcF K K' β βh ν / cutZ βh - 1 / cutZ βh) (mThcF K K' β βh ν / cutZ βh + 1 / cutZ βh),
      |cutZ βh * t - mThcF K K' β βh ν| ≤ 1 := by
    intro t ht
    have e : cutZ βh * t - mThcF K K' β βh ν = cutZ βh * (t - mThcF K K' β βh ν / cutZ βh) := by field_simp
    rw [e, abs_mul, abs_of_pos hZ]
    have h1 : |t - mThcF K K' β βh ν / cutZ βh| ≤ 1 / cutZ βh :=
      abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc cutZ βh * |t - mThcF K K' β βh ν / cutZ βh| ≤ cutZ βh * (1 / cutZ βh) :=
          mul_le_mul_of_nonneg_left h1 hZ.le
      _ = 1 := by field_simp
  have hlt : mThcF K K' β βh ν / cutZ βh - 1 / cutZ βh < mThcF K K' β βh ν / cutZ βh + 1 / cutZ βh := by
    have : 0 < 1 / cutZ βh := by positivity
    linarith
  -- the three coordinate lines
  have hA : ∀ z ∈ Icc (innerC0 - 1) (innerC0 + 1),
      ∀ t ∈ Icc (mThcF K K' β βh ν / cutZ βh - 1 / cutZ βh) (mThcF K K' β βh ν / cutZ βh + 1 / cutZ βh),
      ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1),
      ∀ a' ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1),
      |cL1F K K' ν β βh a' z (cutZ βh * t) - cL1F K K' ν β βh a z (cutZ βh * t)| ≤
          10 ^ 8 * (32 * ε) * |a' - a| ∧
      |cL2F K K' ν β βh a' z (cutZ βh * t) - cL2F K K' ν β βh a z (cutZ βh * t)| ≤
          10 ^ 8 * (32 * ε) * |a' - a| ∧
      |cL3F K K' ν β βh a' z (cutZ βh * t) - cL3F K K' ν β βh a z (cutZ βh * t)| ≤
          10 ^ 8 * (32 * ε) * |a' - a| ∧
      |cGF K K' ν β βh a' z (cutZ βh * t) - cGF K K' ν β βh a z (cutZ βh * t)| ≤
          10 ^ 8 * cutZ βh ^ 2 * (1 / β) * |a' - a| := by
    intro z hz t ht a ha a' ha'
    have h := I.hcoldL (a₀ := 0) (ca := 1) (z₀ := z) (cz := 0) (θ₀ := cutZ βh * t) (cθ := 0)
      (lo := mAc K K' β ν - 1) (hi := mAc K K' β ν + 1) (by linarith) hκ hκq hκa hκq
      (fun x hx => by
        simp only [zero_add, one_mul, zero_mul, add_zero]
        exact I.cold_point hx hz (htw t ht)) ha ha'
    simp only [zero_add, one_mul, zero_mul, add_zero, abs_one, abs_zero, mul_zero,
      mul_one] at h
    exact h
  have hZl : ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1),
      ∀ t ∈ Icc (mThcF K K' β βh ν / cutZ βh - 1 / cutZ βh) (mThcF K K' β βh ν / cutZ βh + 1 / cutZ βh),
      ∀ z ∈ Icc (innerC0 - 1) (innerC0 + 1), ∀ z' ∈ Icc (innerC0 - 1) (innerC0 + 1),
      |cL1F K K' ν β βh a z' (cutZ βh * t) - cL1F K K' ν β βh a z (cutZ βh * t)| ≤
          10 ^ 8 * (32 * ε) * |z' - z| ∧
      |cL2F K K' ν β βh a z' (cutZ βh * t) - cL2F K K' ν β βh a z (cutZ βh * t)| ≤
          10 ^ 8 * (32 * ε) * |z' - z| ∧
      |cL3F K K' ν β βh a z' (cutZ βh * t) - cL3F K K' ν β βh a z (cutZ βh * t)| ≤
          10 ^ 8 * (32 * ε) * |z' - z| ∧
      |cGF K K' ν β βh a z' (cutZ βh * t) - cGF K K' ν β βh a z (cutZ βh * t)| ≤
          10 ^ 8 * cutZ βh ^ 2 * (1 / β) * |z' - z| := by
    intro a ha t ht z hz z' hz'
    have h := I.hcoldL (a₀ := a) (ca := 0) (z₀ := 0) (cz := 1) (θ₀ := cutZ βh * t) (cθ := 0)
      (lo := innerC0 - 1) (hi := innerC0 + 1) (by linarith) hκ hκq hκa hκq
      (fun x hx => by
        simp only [zero_add, one_mul, zero_mul, add_zero]
        exact I.cold_point ha hx (htw t ht)) hz hz'
    simp only [zero_add, one_mul, zero_mul, add_zero, abs_one, abs_zero, mul_zero,
      mul_one] at h
    exact h
  have hT : ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1),
      ∀ z ∈ Icc (innerC0 - 1) (innerC0 + 1),
      ∀ t ∈ Icc (mThcF K K' β βh ν / cutZ βh - 1 / cutZ βh) (mThcF K K' β βh ν / cutZ βh + 1 / cutZ βh),
      ∀ t' ∈ Icc (mThcF K K' β βh ν / cutZ βh - 1 / cutZ βh) (mThcF K K' β βh ν / cutZ βh + 1 / cutZ βh),
      |cL1F K K' ν β βh a z (cutZ βh * t') - cL1F K K' ν β βh a z (cutZ βh * t)| ≤
          10 ^ 8 * (1 / β * cutZ βh) * |t' - t| ∧
      |cL2F K K' ν β βh a z (cutZ βh * t') - cL2F K K' ν β βh a z (cutZ βh * t)| ≤
          10 ^ 8 * (1 / β * cutZ βh) * |t' - t| ∧
      |cL3F K K' ν β βh a z (cutZ βh * t') - cL3F K K' ν β βh a z (cutZ βh * t)| ≤
          10 ^ 8 * (1 / β * cutZ βh) * |t' - t| ∧
      |cGF K K' ν β βh a z (cutZ βh * t') - cGF K K' ν β βh a z (cutZ βh * t)| ≤
          10 ^ 8 * cutZ βh * (1 / β) * |t' - t| := by
    intro a ha z hz t ht t' ht'
    have h := I.hcoldL (a₀ := a) (ca := 0) (z₀ := z) (cz := 0) (θ₀ := 0) (cθ := cutZ βh)
      (lo := mThcF K K' β βh ν / cutZ βh - 1 / cutZ βh) (hi := mThcF K K' β βh ν / cutZ βh + 1 / cutZ βh)
      hlt hκ hκq hκa hκq
      (fun x hx => by
        simp only [zero_add, one_mul, zero_mul, add_zero]
        exact I.cold_point ha hz (htw x hx)) ht ht'
    simp only [zero_add, one_mul, zero_mul, add_zero, abs_one, abs_zero, mul_zero,
      mul_one, abs_of_pos hZ] at h
    exact h
  have hL0 : (0 : ℝ) ≤ 10 ^ 8 * (32 * ε) := by positivity
  have hLt : (0 : ℝ) ≤ 10 ^ 8 * (1 / β * cutZ βh) := by positivity
  have hG0 : (0 : ℝ) ≤ 10 ^ 8 * cutZ βh ^ 2 * (1 / β) := by positivity
  have hGt : (0 : ℝ) ≤ 10 ^ 8 * cutZ βh * (1 / β) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lip_cold_type (g := cL1F K K' ν β βh) hL0 hL0 hLt
      (fun z hz t ht a ha a' ha' => (hA z hz t ht a ha a' ha').1)
      (fun a ha t ht z hz z' hz' => (hZl a ha t ht z hz z' hz').1)
      (fun a ha z hz t ht t' ht' => (hT a ha z hz t ht t' ht').1) ⟨hz, ha, ht⟩ ⟨hz', ha', ht'⟩
  · exact lip_cold_type (g := cL2F K K' ν β βh) hL0 hL0 hLt
      (fun z hz t ht a ha a' ha' => (hA z hz t ht a ha a' ha').2.1)
      (fun a ha t ht z hz z' hz' => (hZl a ha t ht z hz z' hz').2.1)
      (fun a ha z hz t ht t' ht' => (hT a ha z hz t ht t' ht').2.1) ⟨hz, ha, ht⟩ ⟨hz', ha', ht'⟩
  · exact lip_cold_type (g := cL3F K K' ν β βh) hL0 hL0 hLt
      (fun z hz t ht a ha a' ha' => (hA z hz t ht a ha a' ha').2.2.1)
      (fun a ha t ht z hz z' hz' => (hZl a ha t ht z hz z' hz').2.2.1)
      (fun a ha z hz t ht t' ht' => (hT a ha z hz t ht t' ht').2.2.1) ⟨hz, ha, ht⟩ ⟨hz', ha', ht'⟩
  · exact lip_cold_type (g := cGF K K' ν β βh) hG0 hG0 hGt
      (fun z hz t ht a ha a' ha' => (hA z hz t ht a ha a' ha').2.2.2)
      (fun a ha t ht z hz z' hz' => (hZl a ha t ht z hz z' hz').2.2.2)
      (fun a ha z hz t ht t' ht' => (hT a ha z hz t ht t' ht').2.2.2) ⟨hz, ha, ht⟩ ⟨hz', ha', ht'⟩

end InputFactsF



namespace InputFactsF

variable {β βh ν : ℝ}

set_option maxHeartbeats 4000000 in
/-- **The middle data are Lipschitz on the matching box** with the constant `10²⁵εZ⁴`
(`3·zoneLipK + 2L_μM` with the chain rule for `μ_K`). -/
theorem lip_mid (I : InputFactsF K K' β βh ν) {y y' : V5} (hy : y ∈ (matchDataF K K' β βh ν).box)
    (hy' : y' ∈ (matchDataF K K' β βh ν).box) :
    (|zE1 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
        zE1 1000 innerC0 βh ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1| ≤
      10 ^ 25 * (mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν)) * cutZ βh ^ 4 * dist y y') ∧
    (|zE2 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
        zE2 1000 innerC0 βh ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1| ≤
      10 ^ 25 * (mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν)) * cutZ βh ^ 4 * dist y y') ∧
    (|zDe 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
        zDe 1000 innerC0 βh ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1| ≤
      10 ^ 25 * (mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν)) * cutZ βh ^ 4 * dist y y') ∧
    (|zDEta 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
        zDEta 1000 innerC0 βh ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1| ≤
      10 ^ 25 * (mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν)) * cutZ βh ^ 4 * dist y y') := by
  have S := I.S
  have H := I.hotBox
  have hZ := S.Z_pos
  have hb := S.β_pos
  have hε := S.ε_pos
  have hac := S.ac_ge
  have hPc := S.Pc_pos
  set ε := mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν) with hεdef
  obtain ⟨h1, h2, hz, ha, -, -⟩ := I.box_mem hy
  obtain ⟨h1', h2', hz', ha', -, -⟩ := I.box_mem hy'
  have hlt : mAc K K' β ν - 1 < mAc K K' β ν + 1 := by linarith
  -- the constants
  set Lz := zoneLipK βh (32 * ε) with hLz
  set Lμ := 2000 * (3 * 10 ^ 9 + 13) * cutZ βh ^ 4 / (Pstar (mAc K K' β ν) / 16) with hLμ
  set M := 2 * (410 * (mAc K K' β ν + 1) / β) with hM
  have hLz0 : 0 ≤ Lz := by rw [hLz]; unfold zoneLipK; positivity
  have hLμ0 : 0 ≤ Lμ := by rw [hLμ]; positivity
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hLμM : Lμ * M ≤ 1 / β := S.mu_tiny (Or.inl (by
    rw [hLμ]; apply div_le_div_of_nonneg_right _ (by positivity)
    have : (0 : ℝ) ≤ cutZ βh ^ 4 := by positivity
    nlinarith)) hLμ0
  have hzl := S.zoneLipK_le
  have hinv := S.inv_le
  have hbound : (Lz + Lz + Lμ * M + (Lz + Lμ * M) + 0) ≤ 10 ^ 25 * ε * cutZ βh ^ 4 := by
    apply S.collect (c₁ := 2404) (c₂ := 0) (c₃ := 3 * (30000 * (3 * 10 ^ 9 + 13) * 32))
      (by norm_num) le_rfl (by norm_num) (by norm_num)
    have : 3 * (30000 * (3 * 10 ^ 9 + 13) * 32) * ε * cutZ βh ^ 4 =
        3 * (30000 * (3 * 10 ^ 9 + 13) * 32 * ε * cutZ βh ^ 4) := by ring
    nlinarith
  have hdist := dist_nonneg (x := y) (y := y')
  have key : ∀ G : ℝ → ℝ → ℝ → ℝ → ℝ,
      (∀ {ca cl cs a₀ l₀ s₀ μ lo hi : ℝ}, |ca| ≤ 1 → |cl| ≤ 1 → |cs| ≤ 1 → lo < hi →
        0 < μ → μ ≤ 410 * (mAc K K' β ν + 1) / β →
        (∀ x ∈ Icc lo hi, a₀ + ca * x ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1) ∧
          l₀ + cl * x ∈ Icc (9 / 10 : ℝ) (11 / 10) ∧ s₀ + cs * x ∈ Icc (-1 : ℝ) 1) →
        ∀ {x₀ x₁ : ℝ}, x₀ ∈ Icc lo hi → x₁ ∈ Icc lo hi →
        |G (a₀ + ca * x₁) μ (l₀ + cl * x₁) (s₀ + cs * x₁) -
            G (a₀ + ca * x₀) μ (l₀ + cl * x₀) (s₀ + cs * x₀)| ≤ Lz * |x₁ - x₀|) →
      (∀ {a lam s lo hi : ℝ}, a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1) →
        lam ∈ Icc (9 / 10 : ℝ) (11 / 10) → s ∈ Icc (-1 : ℝ) 1 → 0 < lo → lo < hi →
        hi ≤ 410 * (mAc K K' β ν + 1) / β → ∀ {x₀ x₁ : ℝ}, x₀ ∈ Icc lo hi →
        x₁ ∈ Icc lo hi → |G a x₁ lam s - G a x₀ lam s| ≤ Lμ * |x₁ - x₀|) →
      |G y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
          G y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1| ≤
        10 ^ 25 * ε * cutZ βh ^ 4 * dist y y' := by
    intro G hline hmu
    obtain ⟨hGa, hGl, hGs⟩ := coord_of_line hlt hline
    have hGμ := coord_of_mu hLμ0 hmu
    have := lip_compose_mu hLz0 hLz0 hLz0 hLμ0 hM0 I.hμ I.hμa I.hμz hGa hGl hGs hGμ
      ⟨h1, h2, hz, ha⟩ ⟨h1', h2', hz', ha'⟩
    exact this.trans (mul_le_mul_of_nonneg_right hbound hdist)
  refine ⟨key _ (fun {_ _ _ _ _ _ _ _ _} hca hcl hcs hlohi hμ0 hμ hbox {_ _} hx₀ hx₁ =>
      (zone_lip_line H hca hcl hcs hlohi hμ0 hμ hbox hx₀ hx₁).1)
      (fun {_ _ _ _ _} ha hl hs hlo hlohi hhi {_ _} hx₀ hx₁ => (zone_lip_mu H ha hl hs hlo hlohi hhi hx₀ hx₁).1),
    key _ (fun {_ _ _ _ _ _ _ _ _} hca hcl hcs hlohi hμ0 hμ hbox {_ _} hx₀ hx₁ =>
      (zone_lip_line H hca hcl hcs hlohi hμ0 hμ hbox hx₀ hx₁).2.1)
      (fun {_ _ _ _ _} ha hl hs hlo hlohi hhi {_ _} hx₀ hx₁ => (zone_lip_mu H ha hl hs hlo hlohi hhi hx₀ hx₁).2.1),
    key _ (fun {_ _ _ _ _ _ _ _ _} hca hcl hcs hlohi hμ0 hμ hbox {_ _} hx₀ hx₁ =>
      (zone_lip_line H hca hcl hcs hlohi hμ0 hμ hbox hx₀ hx₁).2.2.1)
      (fun {_ _ _ _ _} ha hl hs hlo hlohi hhi {_ _} hx₀ hx₁ =>
        (zone_lip_mu H ha hl hs hlo hlohi hhi hx₀ hx₁).2.2.1),
    key _ (fun {_ _ _ _ _ _ _ _ _} hca hcl hcs hlohi hμ0 hμ hbox {_ _} hx₀ hx₁ =>
      (zone_lip_line H hca hcl hcs hlohi hμ0 hμ hbox hx₀ hx₁).2.2.2.1)
      (fun {_ _ _ _ _} ha hl hs hlo hlohi hhi {_ _} hx₀ hx₁ =>
        (zone_lip_mu H ha hl hs hlo hlohi hhi hx₀ hx₁).2.2.2.1)⟩

end InputFactsF



namespace InputFactsF

variable {β βh ν : ℝ}

/-- **The centroid splitting** on the box: `R₅ = G_cold + H₊ + E(λ, s) + ∫(η - c₀)g`. -/
lemma R5_eq (I : InputFactsF K K' β βh ν) {y : V5} (hy : y ∈ (matchDataF K K' β βh ν).box) :
    (matchDataF K K' β βh ν).R5 y = cGF K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) +
      hotCent 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 +
      idealErr (cutZ βh) y.1 y.2.1 +
      zGapInt 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 := by
  obtain ⟨h1, h2, hz, ha, -, -⟩ := I.box_mem hy
  have hμ := I.hμ _ ha _ hz
  have hreg := I.hotBox.reg ha hμ.1 hμ.2 h1 h2
  have e := zMid_sub_eq hreg
  show mG5F K K' β βh ν y - (y.1 * (y.2.1 - innerC0) + innerC0) = _
  unfold mG5F
  linarith

set_option maxHeartbeats 8000000 in
/-- **`R₅` is Lipschitz on the matching box** with the constant `10²⁵εZ⁴` (the paper's
`|D_yR₅| ≤ Cε_cZ⁴` of `inputv3:centroid-final`). -/
theorem lip_R5 (I : InputFactsF K K' β βh ν) {y y' : V5} (hy : y ∈ (matchDataF K K' β βh ν).box)
    (hy' : y' ∈ (matchDataF K K' β βh ν).box) :
    |(matchDataF K K' β βh ν).R5 y - (matchDataF K K' β βh ν).R5 y'| ≤
      10 ^ 25 * (mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν)) * cutZ βh ^ 4 * dist y y' := by
  have S := I.S
  have H := I.hotBox
  have hZ := S.Z_pos
  have hZ1 := S.Z_one
  have hb := S.β_pos
  have hε := S.ε_pos
  have hac := S.ac_ge
  have hPc := S.Pc_pos
  set ε := mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν) with hεdef
  obtain ⟨h1, h2, hz, ha, -, -⟩ := I.box_mem hy
  obtain ⟨h1', h2', hz', ha', -, -⟩ := I.box_mem hy'
  have hlt : mAc K K' β ν - 1 < mAc K K' β ν + 1 := by linarith
  have hdist := dist_nonneg (x := y) (y := y')
  set M := 2 * (410 * (mAc K K' β ν + 1) / β) with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hinv := S.inv_le
  -- the cold centroid
  have hc := (I.lip_cold hy hy').2.2.2
  -- the hot centroid
  set h := hotCentLip βh (mAc K K' β ν + 1) with hhdef
  have hh0 : 0 ≤ h := H.hotCentLip_nonneg
  have hh1 : h ≤ 1 / β := S.hot_tiny.2
  have hhM : h * M ≤ 1 / β := S.mu_tiny (Or.inr hh1) hh0
  have hhot : |hotCent 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
      hotCent 1000 innerC0 βh ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1| ≤
      (3 * h + 3 * h + h * M + (3 * h + h * M) + 0) * dist y y' := by
    obtain ⟨hGa, hGl, hGs⟩ := coord_of_line (G := hotCent 1000 innerC0 βh ν) hlt
      (fun {_ _ _ _ _ _ _ _ _} hca hcl hcs hlohi hμ0 hμ hbox {_ _} hx₀ hx₁ =>
        hotCent_lip_line H hca hcl hcs hlohi hμ0 hμ hbox hx₀ hx₁)
    have hGμ := coord_of_mu (G := hotCent 1000 innerC0 βh ν) hh0
      (fun {_ _ _ _ _} ha hl hs hlo hlohi hhi {_ _} hx₀ hx₁ =>
        hotCent_lip_mu H ha hl hs hlo hlohi hhi hx₀ hx₁)
    exact lip_compose_mu (by positivity) (by positivity) (by positivity) hh0 hM0 I.hμ I.hμa I.hμz
      hGa hGl hGs hGμ ⟨h1, h2, hz, ha⟩ ⟨h1', h2', hz', ha'⟩
  -- the ideal error
  set Li := 2 * (200 * cutZ βh ^ 2 * exp (-(2 * cutZ βh / 5))) with hLi
  have hLi0 : 0 ≤ Li := by rw [hLi]; positivity
  have hideal : |idealErr (cutZ βh) y.1 y.2.1 - idealErr (cutZ βh) y'.1 y'.2.1| ≤
      (Li + Li + 0 * M + (Li + 0 * M) + 0) * dist y y' := by
    have hZ100 : (100 : ℝ) ≤ cutZ βh := by linarith [S.Z_ge]
    obtain ⟨hGa, hGl, hGs⟩ := coord_of_line (G := fun _ _ l s => idealErr (cutZ βh) l s)
      (μmax := 410 * (mAc K K' β ν + 1) / β) (L := Li) hlt
      (fun {_ _ _ _ _ _ _ _ _} _ hcl hcs hlohi _ _ hbox {_ _} hx₀ hx₁ =>
        idealErr_lip_line hZ100 hcl hcs hlohi (fun x hx => ⟨(hbox x hx).2.1, (hbox x hx).2.2⟩)
          hx₀ hx₁)
    have hGμ := coord_of_mu (G := fun _ _ l s => idealErr (cutZ βh) l s)
      (amin := mAc K K' β ν - 1) (amax := mAc K K' β ν + 1)
      (μmax := 410 * (mAc K K' β ν + 1) / β) le_rfl
      (fun {_ _ _ _ _} _ _ _ _ _ _ {_ _} _ _ => by simp)
    exact lip_compose_mu (G := fun _ _ l s => idealErr (cutZ βh) l s) hLi0 hLi0 hLi0 le_rfl hM0
      I.hμ I.hμa I.hμz hGa hGl hGs hGμ ⟨h1, h2, hz, ha⟩ ⟨h1', h2', hz', ha'⟩
  -- the reaction gap
  set Lg := 19 * (10 ^ 7 * (3 * 10 ^ 9 + 13) * (32 * ε) * cutZ βh ^ 4) with hLg
  set Lgμ := 19 * (10 ^ 6 * (3 * 10 ^ 9 + 13) * cutZ βh ^ 4 / (Pstar (mAc K K' β ν) / 16))
    with hLgμ
  have hLg0 : 0 ≤ Lg := by rw [hLg]; positivity
  have hLgμ0 : 0 ≤ Lgμ := by rw [hLgμ]; positivity
  have hLgμM : Lgμ * M ≤ 1 / β := S.mu_tiny (Or.inl (by
    rw [hLgμ]
    have e : 19 * (10 ^ 6 * (3 * 10 ^ 9 + 13) * cutZ βh ^ 4 / (Pstar (mAc K K' β ν) / 16)) =
        19 * 10 ^ 6 * (3 * 10 ^ 9 + 13) * cutZ βh ^ 4 / (Pstar (mAc K K' β ν) / 16) := by ring
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (0 : ℝ) ≤ cutZ βh ^ 4 := by positivity
    nlinarith)) hLgμ0
  have hgap : |zGapInt 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
      zGapInt 1000 innerC0 βh ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1| ≤
      (Lg + Lg + Lgμ * M + (Lg + Lgμ * M) + 0) * dist y y' := by
    obtain ⟨hGa, hGl, hGs⟩ := coord_of_line (G := zGapInt 1000 innerC0 βh ν) hlt
      (fun {_ _ _ _ _ _ _ _ _} hca hcl hcs hlohi hμ0 hμ hbox {_ _} hx₀ hx₁ =>
        zGapInt_lip_line H hca hcl hcs hlohi hμ0 hμ hbox hx₀ hx₁)
    have hGμ := coord_of_mu (G := zGapInt 1000 innerC0 βh ν) hLgμ0
      (fun {_ _ _ _ _} ha hl hs hlo hlohi hhi {_ _} hx₀ hx₁ =>
        zGapInt_lip_mu H ha hl hs hlo hlohi hhi hx₀ hx₁)
    exact lip_compose_mu hLg0 hLg0 hLg0 hLgμ0 hM0 I.hμ I.hμa I.hμz hGa hGl hGs hGμ
      ⟨h1, h2, hz, ha⟩ ⟨h1', h2', hz', ha'⟩
  -- the constants
  have hcold : 0 + 0 + 10 ^ 8 * cutZ βh ^ 2 * (1 / β) + 10 ^ 8 * cutZ βh ^ 2 * (1 / β) +
      10 ^ 8 * cutZ βh * (1 / β) ≤ 6 * 10 ^ 8 * ε := by
    have hZZ : cutZ βh ≤ cutZ βh ^ 2 := by nlinarith
    have h3 : 0 + 0 + 10 ^ 8 * cutZ βh ^ 2 * (1 / β) + 10 ^ 8 * cutZ βh ^ 2 * (1 / β) +
        10 ^ 8 * cutZ βh * (1 / β) ≤ 3 * 10 ^ 8 * cutZ βh ^ (0 + 2) / β := by
      have : 10 ^ 8 * cutZ βh * (1 / β) ≤ 10 ^ 8 * cutZ βh ^ 2 * (1 / β) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have e : 3 * 10 ^ 8 * cutZ βh ^ (0 + 2) / β = 3 * (10 ^ 8 * cutZ βh ^ 2 * (1 / β)) := by
        simp only [zero_add]; ring
      linarith
    have := S.tiny 0 (by norm_num) h3
    simp only [pow_zero, mul_one] at this
    linarith
  have hideal' : Li + Li + 0 * M + (Li + 0 * M) + 0 ≤ 2400 * ε := by
    have he := S.hexp25
    have h3 : Li ≤ 400 * cutZ βh ^ (0 + 2) / β := by
      rw [hLi]
      have h4 : 1 / β ^ 2 ≤ 1 / β := by
        apply div_le_div_of_nonneg_left (by norm_num) hb; nlinarith [S.hβ]
      have h5 : 2 * (200 * cutZ βh ^ 2 * exp (-(2 * cutZ βh / 5))) ≤ 2 * (200 * cutZ βh ^ 2 * (1 / β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he.trans h4) (by positivity))
          (by norm_num)
      have e : 400 * cutZ βh ^ (0 + 2) / β = 2 * (200 * cutZ βh ^ 2 * (1 / β)) := by
        simp only [zero_add]; ring
      linarith
    have := S.tiny 0 (by norm_num) h3
    simp only [pow_zero, mul_one] at this
    linarith
  have hbound : (0 + 0 + 10 ^ 8 * cutZ βh ^ 2 * (1 / β) + 10 ^ 8 * cutZ βh ^ 2 * (1 / β) +
      10 ^ 8 * cutZ βh * (1 / β)) + (3 * h + 3 * h + h * M + (3 * h + h * M) + 0) +
      (Li + Li + 0 * M + (Li + 0 * M) + 0) + (Lg + Lg + Lgμ * M + (Lg + Lgμ * M) + 0) ≤
      10 ^ 25 * ε * cutZ βh ^ 4 := by
    apply S.collect (c₁ := 6 * 10 ^ 8 + 2400 + 30) (c₂ := 0)
      (c₃ := 3 * (19 * (10 ^ 7 * (3 * 10 ^ 9 + 13) * 32))) (by norm_num) le_rfl (by norm_num)
      (by norm_num)
    have eg : Lg = 19 * (10 ^ 7 * (3 * 10 ^ 9 + 13) * 32) * ε * cutZ βh ^ 4 := by rw [hLg]; ring
    rw [eg]
    nlinarith
  rw [I.R5_eq hy, I.R5_eq hy']
  have tri := abs_add_five
    (cGF K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) -
      cGF K K' ν β βh y'.2.2.2.1 y'.2.2.1 (cutZ βh * y'.2.2.2.2))
    (hotCent 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
      hotCent 1000 innerC0 βh ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1)
    (idealErr (cutZ βh) y.1 y.2.1 - idealErr (cutZ βh) y'.1 y'.2.1)
    (zGapInt 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
      zGapInt 1000 innerC0 βh ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1) 0
  simp only [add_zero, abs_zero] at tri
  have e : cGF K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) +
      hotCent 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 +
      idealErr (cutZ βh) y.1 y.2.1 +
      zGapInt 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
      (cGF K K' ν β βh y'.2.2.2.1 y'.2.2.1 (cutZ βh * y'.2.2.2.2) +
        hotCent 1000 innerC0 βh ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1 +
        idealErr (cutZ βh) y'.1 y'.2.1 +
        zGapInt 1000 innerC0 βh ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1) =
      (cGF K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) -
        cGF K K' ν β βh y'.2.2.2.1 y'.2.2.1 (cutZ βh * y'.2.2.2.2)) +
      (hotCent 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
        hotCent 1000 innerC0 βh ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1) +
      (idealErr (cutZ βh) y.1 y.2.1 - idealErr (cutZ βh) y'.1 y'.2.1) +
      (zGapInt 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
        zGapInt 1000 innerC0 βh ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1) := by
    ring
  rw [e]
  have hsum := add_le_add (add_le_add (add_le_add hc hhot) hideal) hgap
  have hfin := mul_le_mul_of_nonneg_right hbound hdist
  nlinarith

end InputFactsF



namespace InputFactsF

variable {β βh ν : ℝ}

set_option maxHeartbeats 8000000 in
/-- **The regional data, zeroth order** (`matchv3:regional-C0a`, `matchv3:regional-C0b`, and the
first half of `inputv3:centroid-final`) with `C = 10²⁵`. -/
theorem values (I : InputFactsF K K' β βh ν) {y : V5} (hy : y ∈ (matchDataF K K' β βh ν).box) :
    |(matchDataF K K' β βh ν).l1 y| + |(matchDataF K K' β βh ν).l2 y| + |(matchDataF K K' β βh ν).l3 y| +
        |(matchDataF K K' β βh ν).e2 y| + |(matchDataF K K' β βh ν).dEta y| ≤
      10 ^ 25 * (mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν)) ∧
    |(matchDataF K K' β βh ν).e1 y| + |(matchDataF K K' β βh ν).de y| + |(matchDataF K K' β βh ν).R5 y| ≤
      10 ^ 25 * (mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν)) * cutZ βh := by
  have S := I.S
  have H := I.hotBox
  have hZ := S.Z_pos
  have hZ1 := S.Z_one
  have hb := S.β_pos
  have hε := S.ε_pos
  set ε := mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν) with hεdef
  obtain ⟨h1, h2, hz, ha, -, hθ⟩ := I.box_mem hy
  have hμ := I.hμ _ ha _ hz
  have hreg := H.reg ha hμ.1 hμ.2 h1 h2
  have hinv := S.inv_le
  -- the cold data
  obtain ⟨-, haw, hzw, hq, haZP, -, -, hβPq⟩ := I.cold_point ha hz hθ
  obtain ⟨c1, c2, c3, cg⟩ := I.hcoldV y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) haw hzw hq
  have e100 : 100 * y.2.2.2.1 * cutZ β / Pstar y.2.2.2.1 =
      100 * (y.2.2.2.1 * cutZ β / Pstar y.2.2.2.1) := by ring
  have e200 : 200 * β * Pstar y.2.2.2.1 * coldQ ν y.2.2.2.1 (cutZ βh * y.2.2.2.2) =
      200 * (β * Pstar y.2.2.2.1 * coldQ ν y.2.2.2.1 (cutZ βh * y.2.2.2.2)) := by ring
  rw [e100] at c1 c2 c3
  rw [e200] at cg
  -- the middle data
  obtain ⟨v1, v2, v3, v4⟩ := zone_values hreg
  have hm := zMid_value hreg
  have hh := hotCent_value hreg
  have hPA := S.hot_tiny.1 _ ha _ h1 _ h2
  have hPA' : 240 * Pstar y.2.2.2.1 * hotA βh y.1 y.2.1 ≤ 240 * (1 / β) := by
    have := mul_le_mul_of_nonneg_left hPA (by norm_num : (0 : ℝ) ≤ 240); linarith
  set E := zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ βh) with hEdef
  have hE := S.zEps_le ha
  have hE0 : 0 ≤ E := by
    rw [hEdef]; unfold zEps
    have := S.P_pos ha; have := S.a_pos ha; positivity
  have hEZ : E * cutZ βh ≤ 32 * ε * cutZ βh := mul_le_mul_of_nonneg_right hE hZ.le
  have hEZ' : E / cutZ βh ≤ E := div_le_self hE0 hZ1
  have hεZ : ε ≤ ε * cutZ βh := le_mul_of_one_le_right hε.le hZ1
  -- the exponentially small terms
  have hX : cutZ βh * exp (-(4 / 5 * cutZ βh)) ≤ 2 * ε := by
    have h4 : 1 / β ^ 4 ≤ 1 / β := by
      apply div_le_div_of_nonneg_left (by norm_num) hb
      calc β = β ^ 1 := (pow_one β).symm
        _ ≤ β ^ 4 := pow_le_pow_right₀ S.hβ (by norm_num)
    have h5 : cutZ βh * exp (-(4 / 5 * cutZ βh)) ≤ 1 * cutZ βh ^ (0 + 2) / β := by
      have : cutZ βh * exp (-(4 / 5 * cutZ βh)) ≤ cutZ βh * (1 / β) :=
        mul_le_mul_of_nonneg_left (S.hexp45.trans h4) hZ.le
      have h6 : cutZ βh * (1 / β) ≤ cutZ βh ^ 2 * (1 / β) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have e : 1 * cutZ βh ^ (0 + 2) / β = cutZ βh ^ 2 * (1 / β) := by simp only [zero_add]; ring
      linarith
    have := S.tiny 0 (by norm_num) h5
    simp only [pow_zero, mul_one] at this
    linarith
  have hY : cutZ βh ^ 2 * exp (-(2 * cutZ βh / 5)) ≤ 2 * ε := by
    have h4 : 1 / β ^ 2 ≤ 1 / β := by
      apply div_le_div_of_nonneg_left (by norm_num) hb; nlinarith [S.hβ]
    have h5 : cutZ βh ^ 2 * exp (-(2 * cutZ βh / 5)) ≤ 1 * cutZ βh ^ (0 + 2) / β := by
      have : cutZ βh ^ 2 * exp (-(2 * cutZ βh / 5)) ≤ cutZ βh ^ 2 * (1 / β) :=
        mul_le_mul_of_nonneg_left (S.hexp25.trans h4) (by positivity)
      have e : 1 * cutZ βh ^ (0 + 2) / β = cutZ βh ^ 2 * (1 / β) := by simp only [zero_add]; ring
      linarith
    have := S.tiny 0 (by norm_num) h5
    simp only [pow_zero, mul_one] at this
    linarith
  -- `R₅`
  have hR : (matchDataF K K' β βh ν).R5 y = cGF K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) +
      (zMid 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
        (y.1 * (y.2.1 - innerC0) + innerC0)) +
      hotCent 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 := by
    show mG5F K K' β βh ν y - (y.1 * (y.2.1 - innerC0) + innerC0) = _
    unfold mG5F; ring
  have hR5 : |(matchDataF K K' β βh ν).R5 y| ≤
      200 * (1 / β) + (200 * (cutZ βh ^ 2 * exp (-(2 * cutZ βh / 5))) +
        4200 * (2 * (3 * 10 ^ 9 + 13) * E + 6 * (11 / 10 * (70 * (3 * 10 ^ 9 + 5) * E * cutZ βh))))
      + 240 * (1 / β) := by
    rw [hR]
    have t1 := abs_add_le (cGF K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) +
      (zMid 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
        (y.1 * (y.2.1 - innerC0) + innerC0)))
      (hotCent 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1)
    have t2 := abs_add_le (cGF K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2))
      (zMid 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
        (y.1 * (y.2.1 - innerC0) + innerC0))
    have t3 : |cGF K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2)| ≤ 200 * (1 / β) := by
      have := mul_le_mul_of_nonneg_left hβPq (by norm_num : (0 : ℝ) ≤ 200); linarith
    have e2 : 200 * cutZ βh ^ 2 * exp (-(2 * cutZ βh / 5)) =
        200 * (cutZ βh ^ 2 * exp (-(2 * cutZ βh / 5))) := by ring
    rw [e2] at hm
    linarith
  constructor
  · show |cL1F K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2)| +
        |cL2F K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2)| +
        |cL3F K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2)| +
        |zE2 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1| +
        |zDEta 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1| ≤ 10 ^ 25 * ε
    have e60 : 60 * cutZ βh * exp (-(4 / 5 * cutZ βh)) = 60 * (cutZ βh * exp (-(4 / 5 * cutZ βh))) := by
      ring
    have eK : (3 * 10 ^ 9 + 13) * E / cutZ βh = (3 * 10 ^ 9 + 13) * (E / cutZ βh) := by ring
    rw [e60] at v2
    rw [eK] at v4
    nlinarith
  · show |zE1 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1| +
        |zDe 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1| +
        |(matchDataF K K' β βh ν).R5 y| ≤ 10 ^ 25 * ε * cutZ βh
    have e400 : 400 * cutZ βh * exp (-(4 / 5 * cutZ βh)) =
        400 * (cutZ βh * exp (-(4 / 5 * cutZ βh))) := by ring
    have eZ : 80 * (3 * 10 ^ 9 + 5) * E * cutZ βh = 80 * (3 * 10 ^ 9 + 5) * (E * cutZ βh) := by ring
    have eZ2 : 6 * (11 / 10 * (70 * (3 * 10 ^ 9 + 5) * E * cutZ βh)) =
        6 * (11 / 10 * (70 * (3 * 10 ^ 9 + 5))) * (E * cutZ βh) := by ring
    rw [e400, eZ] at v1
    rw [eZ2] at hR5
    have : 10 ^ 25 * ε * cutZ βh = 10 ^ 25 * (ε * cutZ βh) := by ring
    rw [this]
    nlinarith

end InputFactsF



namespace InputFactsF

variable {β βh ν : ℝ}

set_option maxHeartbeats 8000000 in
/-- **All hypotheses of Lemma `matchv3:closure`** for the actual regional maps at a fixed `β`,
`ν` with the regional facts. -/
theorem matchHyp (I : InputFactsF K K' β βh ν) : MatchHyp (matchDataF K K' β βh ν) := by
  have S := I.S
  have hZ := S.Z_pos
  have hZ1 := S.Z_one
  have hZg := S.Z_ge
  have hb := S.β_pos
  have hε := S.ε_pos
  have hac := S.ac_ge
  set ε := mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν) with hεdef
  -- facts on the window
  have hwin : ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1),
      10 ^ 5 ≤ a ∧ 40000 * cutZ βh ≤ Pstar a := by
    intro a ha
    refine ⟨by linarith [ha.1], ?_⟩
    have h1 := (S.hPwin a ha).1
    have h2 := S.hPc₁
    have h3 := S.hbig
    have h7 : cutZ βh ≤ cutZ βh ^ 7 := by
      calc cutZ βh = cutZ βh ^ 1 := (pow_one _).symm
        _ ≤ cutZ βh ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
    have h4 : β * 10 ^ 6 ≤ β * mAc K K' β ν := mul_le_mul_of_nonneg_left hac hb.le
    have h70 : (0 : ℝ) ≤ cutZ βh ^ 7 := by positivity
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, I.hΛ0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- `Z ≥ 100`, `|c₀| ≤ 5/4`, `C ≥ 0`, `ε ≥ 0`, `CεZ⁵ ≤ 1/1000`
  · show (100 : ℝ) ≤ cutZ βh; linarith
  · show |innerC0| ≤ 5 / 4
    exact abs_le.mpr ⟨by linarith [innerC0_bounds.1], by linarith [innerC0_bounds.2]⟩
  · show (0 : ℝ) ≤ 10 ^ 25; norm_num
  · show 0 ≤ ε; exact hε.le
  · show 10 ^ 25 * ε * cutZ βh ^ 5 ≤ 1 / 1000; exact S.small
  -- the cold flux `Λ`
  · intro a ha η hη
    obtain ⟨⟨L, hL, -⟩, -⟩ := I.hΛ a ha η hη
    show HasDerivAt (fun a => LambdaM K K' β ν innerC0 a η)
      (deriv (fun a => LambdaM K K' β ν innerC0 a η) a) a
    rw [hL.deriv]; exact hL
  · intro a ha η hη
    obtain ⟨-, ⟨L, hL, -⟩⟩ := I.hΛ a ha η hη
    show HasDerivAt (fun η => LambdaM K K' β ν innerC0 a η)
      (deriv (fun η => LambdaM K K' β ν innerC0 a η) η) η
    rw [hL.deriv]; exact hL
  · intro a ha η hη
    obtain ⟨⟨L, hL, hLb⟩, -⟩ := I.hΛ a ha η hη
    show |deriv (fun a => LambdaM K K' β ν innerC0 a η) a + 1 / 2| ≤ 1 / 100
    rw [hL.deriv]
    obtain ⟨ha5, hP5⟩ := hwin a ha
    have ha0 : 0 < a := by linarith
    have hP0 : 0 < Pstar a := by linarith
    have i1 : 1 / a ≤ 1 / 10 ^ 5 := one_div_le_one_div_of_le (by norm_num) ha5
    have i2 : 1 / Pstar a ≤ 1 / 10 ^ 5 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have i3 : 1 / a ^ 2 ≤ 1 / a := by
      apply one_div_le_one_div_of_le ha0; nlinarith
    have e : 1 / (2 * a) = 1 / 2 * (1 / a) := by field_simp
    have hL' := abs_le.mp hLb
    rw [e] at hL'
    have i4 : 0 ≤ 1 / a := by positivity
    rw [abs_le]; constructor <;> nlinarith
  · intro a ha η hη
    obtain ⟨-, ⟨L, hL, hLb⟩⟩ := I.hΛ a ha η hη
    show |deriv (fun η => LambdaM K K' β ν innerC0 a η) η| ≤ 1 / (100 * cutZ βh)
    rw [hL.deriv]
    obtain ⟨-, hP5⟩ := hwin a ha
    have hP0 : 0 < Pstar a := by linarith
    have : 400 / Pstar a ≤ 1 / (100 * cutZ βh) := by
      rw [div_le_div_iff₀ hP0 (by positivity)]; linarith
    linarith
  · show (1 / 100 : ℝ) ≤ 1 / 100; exact le_rfl
  · show 1 / (100 * cutZ βh) ≤ 1 / 100
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · show 1 / (100 * cutZ βh) * cutZ βh ≤ 1
    have : 1 / (100 * cutZ βh) * cutZ βh = 1 / 100 := by field_simp
    rw [this]; norm_num
  -- `w_* = log(νP²/2)`
  · intro a ha
    have ha0 : 0 < a := by linarith [(hwin a ha).1]
    have hP0 : 0 < Pstar a := Pstar_pos ha0
    have hν0 : 0 < ν := by linarith [S.hν.1]
    have hP := hasDerivAt_Pstar ha0
    have h2 := (((hP.fun_pow 2).const_mul ν).div_const 2).log
      (by positivity : ν * Pstar a ^ 2 / 2 ≠ 0)
    show HasDerivAt (fun a => log (ν * Pstar a ^ 2 / 2)) (2 * PstarD a / Pstar a) a
    convert h2 using 1
    unfold PstarD
    field_simp
    ring
  · intro a ha
    obtain ⟨ha5, hP5⟩ := hwin a ha
    have ha0 : 0 < a := by linarith
    have hP0 : 0 < Pstar a := by linarith
    show |2 * PstarD a / Pstar a| ≤ 2
    have hD0 := PstarD_pos ha0
    have hD := PstarD_le (a := a) (by linarith) (by linarith)
    have h0 : 0 ≤ 2 * PstarD a / Pstar a := div_nonneg (by linarith) hP0.le
    rw [abs_of_nonneg h0, div_le_iff₀ hP0]
    linarith
  · show 100 * (2 : ℝ) ≤ cutZ βh; linarith
  -- the regional data
  · exact fun y hy => (I.values hy).1
  · exact fun y hy => (I.values hy).2
  · intro g hg y hy y' hy'
    have hd := dist_nonneg (x := y) (y := y')
    have hcold : (0 + 0 + 10 ^ 8 * (32 * ε) + 10 ^ 8 * (32 * ε) + 10 ^ 8 * (1 / β * cutZ βh)) ≤
        10 ^ 25 * ε * cutZ βh ^ 4 := by
      apply S.collect (c₁ := 7 * 10 ^ 9) (c₂ := 0) (c₃ := 0) (by norm_num) le_rfl le_rfl
        (by norm_num)
      have h5 : 10 ^ 8 * (1 / β * cutZ βh) ≤ 10 ^ 8 * cutZ βh ^ (0 + 2) / β := by
        have : 1 / β * cutZ βh ≤ cutZ βh ^ 2 / β := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right (by nlinarith) hb.le
        simp only [zero_add]
        have e : 10 ^ 8 * cutZ βh ^ 2 / β = 10 ^ 8 * (cutZ βh ^ 2 / β) := by ring
        rw [e]; nlinarith
      have := S.tiny 0 (by norm_num) h5
      simp only [pow_zero, mul_one] at this
      nlinarith
    have hc := mul_le_mul_of_nonneg_right hcold hd
    obtain ⟨m1, m2, m3, m4⟩ := I.lip_mid hy hy'
    obtain ⟨c1, c2, c3, -⟩ := I.lip_cold hy hy'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c1.trans hc
    · exact c2.trans hc
    · exact c3.trans hc
    · exact m1
    · exact m2
    · exact m3
    · exact m4
    · exact I.lip_R5 hy hy'

end InputFactsF

/-- **Proposition `inputv3:all-premises` at every admissible cut**: for every sufficiently large
`β`, every `βh` with `|log βh - log β| ≤ 1/12` (the cut `Z = 6 log βh`, `|Z - 6 log β| ≤ 1/2`) and
every `ν ∈ [1/2, 1]`, the matching inputs at the physical `β` and the cut `Z` satisfy all
hypotheses of Lemma `matchv3:closure`, with the constants of the standard cut. -/
theorem input_all_premisesF (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ βh : ℝ, 0 < βh → |log βh - log β| ≤ 1 / 12 →
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, MatchHyp (matchDataF K K' β βh ν) := by
  obtain ⟨β₀, h⟩ := input_factsF hF
  exact ⟨β₀, fun β hβ βh hβh hh ν hν => (h β hβ βh hβh hh ν hν).matchHyp⟩

end ThermoBlowup
