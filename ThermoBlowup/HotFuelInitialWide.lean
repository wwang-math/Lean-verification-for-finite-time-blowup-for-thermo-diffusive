/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Corollary `hotfuelv5:initial` for every sufficiently wide hot cut

`hot_fuel_initial_family_wide`: the statement of `hot_fuel_initial_family`
(`HotFuelInitialFamily.lean`) for every hot cut `K_h ≥ 20(J + 2p + k + 4) + 7` (there the cut
is the smallest admissible one).  It gives the parameterwise reference comparison
`f ≤ F̄` (`hotfuelgradv5:referencesubtraction`) with one common cut for the hot temperature and
hot fuel regions.
-/
import ThermoBlowup.HotFuelInitialFamily

open Real Set Filter Topology

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 16000000 in
/-- **Corollary `hotfuelv5:initial` for the constructed family, for every sufficiently wide
hot cut.** Fix `ρ ≥ 2` (`p = ρ/(ρ − 1)`), `J ≥ 0`, `C_* > 0`, `R_e > 0`, a polynomial
`N_in(a) = C_in a^k` and `c_δ > 0`. For every hot cut `K_h ≥ 20(J + 2p + k + 4) + 7` there are
`B₁` and a threshold such that for every large `β` and `ν ∈ [1/2, 1]` (the cut satisfies
`b_h ≥ 1` and lies beyond the cut of Lemma `hotfuelv5:profile` of order `J + 2p + k + 1`), and
every `B ≥ B₁`, phase `|h| ≤ 1` and `δ ≥ c_δβ^{1−p}`: if `0 ≤ 𝓕 ≤ N_in(a)f_β` on `[b_h, X_e]`,
`X_e = R_e/λ`, `λ = e^{(W_h − B)/2}`, `W_h = 𝒲 + 2h`, then `𝓕 ≤ F̄` there.  This is
`hot_fuel_initial_family` (same proof) with the cut left free above its threshold. -/
theorem hot_fuel_initial_family_wide (hF : ColdFamily K K') {ρ J Cs Re Cin cδ : ℝ} (kin : ℕ)
    (hρ : 2 ≤ ρ) (hJ : 0 ≤ J) (hCs : 0 < Cs) (hRe : 0 < Re) (hCin : 0 ≤ Cin) (hcδ : 0 < cδ)
    {Kh : ℝ} (hKhw : 20 * (J + 2 * (ρ / (ρ - 1)) + kin + 1 + 3) + 7 ≤ Kh) :
    ∃ B₁ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      (1 ≤ hfiCut K K' Kh β ν ∧ aR β (mZero K K' β ν) +
          20 * (J + 2 * (ρ / (ρ - 1)) + kin + 1 + 3) * log (Pstar (famA K K' ν β)) /
            Pstar (famA K K' ν β) ≤ hfiCut K K' Kh β ν) ∧
      ∀ B ≥ B₁, ∀ h ∈ Icc (-1 : ℝ) 1, ∀ δ ≥ cδ * β ^ (1 - ρ / (ρ - 1)), ∀ F : ℝ → ℝ,
      (∀ x ∈ Icc (hfiCut K K' Kh β ν) (Re / exp ((calW β + 2 * h - B) / 2)),
        0 ≤ F x ∧ F x ≤ Cin * famA K K' ν β ^ kin * asmF K K' β ν (mZero K K' β ν) x) →
      ∀ x ∈ Icc (hfiCut K K' Kh β ν) (Re / exp ((calW β + 2 * h - B) / 2)),
        F x ≤ hfiBar K K' ρ B (calW β + 2 * h) Cs J δ Kh β ν x := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = ρ / (ρ - 1) := ⟨_, rfl⟩
  rw [← hp] at hKhw ⊢
  have hρ1 : 0 < ρ - 1 := by linarith
  have hp1 : 1 < p := by rw [hp, lt_div_iff₀ hρ1]; linarith
  obtain ⟨As, hAs⟩ : ∃ As : ℝ, As = J + 2 * p + kin + 1 := ⟨_, rfl⟩
  have hkin : (0 : ℝ) ≤ kin := Nat.cast_nonneg _
  have hAs1 : 1 ≤ As := by rw [hAs]; linarith
  obtain ⟨β₁, hH⟩ := hot_fuel_profile_family hF hAs1
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hAf⟩ := asm_facts hF
  obtain ⟨βS, hS⟩ := steady_profile_family hF
  obtain ⟨βC, hC⟩ := core_facts hF
  have hKh : 20 * (As + 3) + 7 ≤ Kh := by rw [hAs]; exact hKhw
  have hKh0 : 0 ≤ Kh := by linarith
  obtain ⟨Mρ, hMρ⟩ : ∃ Mρ : ℝ, Mρ = (1 / 2 : ℝ) ^ (ρ - 2) + (3 / 2 : ℝ) ^ (ρ - 2) := ⟨_, rfl⟩
  have hMρ0 : 0 ≤ Mρ := by rw [hMρ]; positivity
  refine ⟨max 60 (3600 * (ρ - 1) * Mρ / ρ + 1),
    max (max (max β₁ βZ) (max βA βS)) (max βC (max (exp (|innerC0| + 1))
      (max ((2 * Kh + |innerC0| + 1) ^ 2) (max (8 * Re + 1) (1800 * Cin / (Cs * cδ ^ 2) + 200))))),
    ?_⟩
  intro β hβ ν hν
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ1, hβZ⟩, hβA, hβS⟩, hβC, hβe, hβK, hβR, hβN⟩ := hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  have Fa := hAf β hβA ν hν _ hy hy0
  have S := hS β hβS ν hν
  obtain ⟨ha400, -, hβP, -, hPl, -, hμ0, hμu, -⟩ := hC β hβC ν hν
  obtain ⟨-, -, hpt⟩ := hH β hβ1 ν hν
  have hanc : |2 * log (Pstar (famA K K' ν β)) - calW β - 2 * log 2| ≤ 1 := anchor_scale Fa
  have hηR : innerC0 + Pstar (famA K K' ν β) * (aR β (mZero K K' β ν) - 1) = cutZ β := Fa.hηR
  have hode : ∀ x ≥ 0, PhysODE (famA K K' ν β) (famMu K K' ν β) ν
      (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν))
      (asmW K K' β ν (mZero K K' β ν)) (asmW' K K' β ν (mZero K K' β ν)) x := Fa.ode
  have hfpos : ∀ x ≥ 0, 0 < asmF K K' β ν (mZero K K' β ν) x := Fa.fpos
  have hpoly : ∃ C : ℝ, ∃ k : ℕ, ∀ x > 0, |asmF K K' β ν (mZero K K' β ν) x| ≤ C * (1 + x) ^ k :=
    S.pf
  -- abbreviations
  set a := famA K K' ν β with ha
  set μ := famMu K K' ν β with hμ
  set P := Pstar a with hP
  set fF := asmF K K' β ν (mZero K K' β ν) with hfF
  set wF := asmW K K' β ν (mZero K K' β ν) with hwF
  have hdiv : 0 ≤ 1800 * Cin / (Cs * cδ ^ 2) := by positivity
  have hP0 : 0 < P := by linarith
  have hβ0 : 0 < β := by linarith
  have hP200 : 200 ≤ P := by linarith
  have hlogP : log β ≤ log P := log_le_log hβ0 hβP
  have hlogβ : |innerC0| + 1 ≤ log β := by
    rw [← log_exp (|innerC0| + 1)]; exact log_le_log (exp_pos _) hβe
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha0 : 0 < a := by linarith
  -- `α = μ/a ≤ 1/5`
  have hα : μ / a ≤ 1 / 5 := by
    have hsa : √a ≤ a := by
      calc √a ≤ √(a ^ 2) := sqrt_le_sqrt (by nlinarith)
        _ = a := sqrt_sq ha0.le
    have hex : exp (-(a / (2 * ν))) ≤ exp (-(a / 2)) := by
      apply exp_le_exp.mpr
      have : a / 2 ≤ a / (2 * ν) :=
        div_le_div_of_nonneg_left ha0.le (by positivity) (by linarith [hν.2])
      linarith
    have h3 : (a / 2) ^ 3 / 6 ≤ exp (a / 2) := by
      have := Real.pow_div_factorial_le_exp (a / 2) (by positivity) 3
      norm_num [Nat.factorial] at this ⊢; linarith
    have hE : exp (-(a / 2)) * exp (a / 2) = 1 := by rw [← exp_add]; simp
    have hEpos := exp_pos (-(a / 2))
    rw [div_le_iff₀ ha0]
    have k1 : μ ≤ 12 * a * a * exp (-(a / 2)) := by
      calc μ ≤ 12 * a * √a * exp (-(a / (2 * ν))) := hμu
        _ ≤ 12 * a * a * exp (-(a / 2)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hsa (by positivity)) hex (exp_pos _).le
            (by positivity)
    have k3 : 60 * a ≤ exp (a / 2) := by
      have c1 : 0 ≤ a * a * (a - 400) := mul_nonneg (mul_nonneg ha0.le ha0.le) (by linarith)
      have c2 : 0 ≤ a * (a - 400) := mul_nonneg ha0.le (by linarith)
      nlinarith
    have k4 := mul_le_mul_of_nonneg_left k3 (mul_nonneg ha0.le hEpos.le)
    have k5 : a * exp (-(a / 2)) * exp (a / 2) = a := by rw [mul_assoc, hE, mul_one]
    nlinarith
  -- the hot cut
  have hcutZ : cutZ β = 6 * log β := rfl
  have hc1 := le_abs_self innerC0
  have hc2 := neg_abs_le innerC0
  set bh := hfiCut K K' Kh β ν with hbhdef
  have hbh_eq : bh = 1 + (Kh * log P - innerC0) / P := rfl
  have hlog0 : 0 ≤ log P := le_trans (by linarith) hlogP
  have hbh1 : 1 ≤ bh := by
    rw [hbh_eq]
    have : 0 ≤ (Kh * log P - innerC0) / P := by
      apply div_nonneg _ hP0.le
      have : 7 * log P ≤ Kh * log P := by
        apply mul_le_mul_of_nonneg_right _ hlog0; linarith
      linarith
    linarith
  have hbh2 : bh ≤ 2 := by
    rw [hbh_eq]
    have hsq : Kh * log P + |innerC0| ≤ P := by
      have hl := log_le_two_sqrt hP0
      have hs : 2 * Kh + |innerC0| + 1 ≤ √P := by
        have h1 : (2 * Kh + |innerC0| + 1) ^ 2 ≤ P := le_trans hβK hβP
        have h2 := sqrt_le_sqrt h1
        rwa [sqrt_sq (by positivity)] at h2
      have hsP : √P * √P = P := mul_self_sqrt hP0.le
      have h3 : Kh * log P ≤ Kh * (2 * √P) := mul_le_mul_of_nonneg_left hl hKh0
      have h4 := mul_le_mul_of_nonneg_right hs (sqrt_nonneg P)
      have h5 : 0 ≤ |innerC0| * (√P - 1) :=
        mul_nonneg (abs_nonneg _) (by linarith [abs_nonneg innerC0])
      nlinarith
    have : (Kh * log P - innerC0) / P ≤ 1 := by rw [div_le_one hP0]; linarith
    linarith
  have hcut : aR β (mZero K K' β ν) + 20 * (As + 3) * log P / P ≤ bh := by
    have haR : aR β (mZero K K' β ν) = 1 + (cutZ β - innerC0) / P := by
      have : P * (aR β (mZero K K' β ν) - 1) = cutZ β - innerC0 := by linarith
      field_simp; linarith
    rw [haR, hbh_eq, hcutZ]
    have : 6 * log β - innerC0 + 20 * (As + 3) * log P ≤ Kh * log P - innerC0 := by
      have hKl := mul_le_mul_of_nonneg_right hKh hlog0
      nlinarith
    have e : 1 + (6 * log β - innerC0) / P + 20 * (As + 3) * log P / P =
        1 + (6 * log β - innerC0 + 20 * (As + 3) * log P) / P := by ring
    rw [e]
    have := div_le_div_of_nonneg_right this hP0.le
    linarith
  have hcutA : aR β (mZero K K' β ν) + 20 * (J + 2 * p + kin + 1 + 3) * log P / P ≤ bh := by
    rw [← hAs]; exact hcut
  refine ⟨⟨hbh1, hcutA⟩, ?_⟩
  intro B hB h hh δ hδ F hFb
  simp only [ge_iff_le, max_le_iff] at hB
  -- the region
  set Wh := calW β + 2 * h with hWh
  set Xe := Re / exp ((Wh - B) / 2) with hXe
  have hx_cut : ∀ x ∈ Icc bh Xe, x ≥ aR β (mZero K K' β ν) + 20 * (As + 3) * log P / P :=
    fun x hx => le_trans hcut hx.1
  -- `xw₀' ≤ −1.99`
  have hw' : ∀ x ∈ Icc bh Xe, x * asmW' K K' β ν (mZero K K' β ν) x ≤ -199 / 100 := by
    intro x hx
    obtain ⟨-, -, -, -, -, -, -, -, -, hxw, -⟩ := hpt x (hx_cut x hx)
    have hx1 : 1 ≤ x := le_trans hbh1 hx.1
    have hx0 : 0 < x := by linarith
    have h1 : 2 / (a * x ^ 2) ≤ 1 / 200 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 1 ≤ x ^ 2 := one_le_pow₀ hx1
      nlinarith
    have h2 : P ^ (-As) * x ^ (-(7 / 4 : ℝ)) ≤ 1 / 200 := by
      have k1 : x ^ (-(7 / 4 : ℝ)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
      have k2 : P ^ (-As) ≤ P ^ (-1 : ℝ) :=
        rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have k3 : P ^ (-1 : ℝ) ≤ 1 / 200 := by
        rw [rpow_neg_one, inv_eq_one_div, div_le_div_iff₀ hP0 (by norm_num)]; linarith
      have k0 : 0 ≤ P ^ (-As) := rpow_nonneg hP0.le _
      calc P ^ (-As) * x ^ (-(7 / 4 : ℝ)) ≤ P ^ (-As) * 1 := mul_le_mul_of_nonneg_left k1 k0
        _ ≤ 1 / 200 := by linarith
    have := (abs_le.mp hxw).2
    linarith
  -- the scalar range `y_h ≥ −B`
  have hRe2 : log 50 + 2 * log Re ≤ 2 * log P := by
    have hP8 : 8 * Re + 1 ≤ P := le_trans hβR hβP
    have h1 : 50 * Re ^ 2 ≤ P ^ 2 := by
      have := mul_le_mul hP8 hP8 (by positivity) (by linarith)
      nlinarith
    have h2 := log_le_log (by positivity) h1
    rw [log_mul (by norm_num) (by positivity), log_pow, log_pow] at h2
    push_cast at h2; linarith
  have hyh : ∀ x ∈ Icc bh Xe, -B ≤ wF x - Wh := by
    intro x hx
    obtain ⟨-, -, hwsh, -⟩ := hpt x (hx_cut x hx)
    have hx0 : 0 < x := by linarith [hx.1]
    have hlx : log x ≤ log Re - (Wh - B) / 2 := by
      have h := log_le_log hx0 hx.2
      rw [hXe, log_div hRe.ne' (exp_pos _).ne', log_exp] at h
      exact h
    have := (abs_le.mp hwsh).1
    linarith
  -- the reference fuel at the cut
  obtain ⟨hElb, hEub, hwsb, -, -, hrb, -⟩ := hpt bh hcut
  have hfbpos := hfpos bh (by linarith)
  have hα0 : 0 ≤ μ / a := div_nonneg hμ0.le ha0.le
  have hPA : 0 ≤ P ^ (-As) := rpow_nonneg hP0.le _
  have hfb : fF bh ≤ 100 * P ^ (-As) / P ^ 2 := by
    have hr : profR K K' ν β bh = 1 / ν * exp (wF bh) * fF bh := rfl
    have hpow : bh ^ (-2 + μ / a) * bh ^ 2 ≤ 2 := by
      rw [← rpow_natCast bh 2, ← rpow_add (by linarith)]
      have e : -2 + μ / a + ((2 : ℕ) : ℝ) = μ / a := by push_cast; ring
      rw [e]
      calc bh ^ (μ / a) ≤ bh ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hbh1 (by linarith)
        _ = bh := rpow_one bh
        _ ≤ 2 := hbh2
    have k0 : exp (wF bh) * fF bh ≤ P ^ (-As) * bh ^ (-2 + μ / a) := by
      have h1 : exp (wF bh) * fF bh = ν * profR K K' ν β bh := by rw [hr]; field_simp
      have h2 : ν * profR K K' ν β bh ≤ 1 * (P ^ (-As) * bh ^ (-2 + μ / a)) :=
        mul_le_mul hν.2 hrb (by rw [hr]; positivity) zero_le_one
      linarith
    have k1 : P ^ 2 / (50 * bh ^ 2) * fF bh ≤ exp (wF bh) * fF bh :=
      mul_le_mul_of_nonneg_right hElb hfbpos.le
    have k2 : fF bh * P ^ 2 ≤ 50 * (P ^ (-As) * (bh ^ (-2 + μ / a) * bh ^ 2)) := by
      have e : P ^ 2 / (50 * bh ^ 2) * fF bh * (50 * bh ^ 2) = fF bh * P ^ 2 := by
        field_simp
      have := mul_le_mul_of_nonneg_right (le_trans k1 k0) (by positivity : (0 : ℝ) ≤ 50 * bh ^ 2)
      rw [e] at this
      calc fF bh * P ^ 2 ≤ P ^ (-As) * bh ^ (-2 + μ / a) * (50 * bh ^ 2) := this
        _ = 50 * (P ^ (-As) * (bh ^ (-2 + μ / a) * bh ^ 2)) := by ring
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hpow hPA
    linarith
  -- `Q_B(y_h(b_h)) ≤ 1`
  have hyb : |wF bh - Wh| ≤ 60 := by
    have hl2 : log 2 ≤ 1 := by
      have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hl50 : log 50 ≤ 49 := by
      have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 50); linarith
    have hlb0 : 0 ≤ log bh := log_nonneg hbh1
    have hlb2 : log bh ≤ log 2 := log_le_log (by linarith) hbh2
    have hl20 : 0 ≤ log 2 := log_nonneg (by norm_num)
    have hl500 : 0 ≤ log 50 := log_nonneg (by norm_num)
    rw [abs_le] at hwsb hanc ⊢
    obtain ⟨hh1, hh2⟩ := hh
    constructor <;> linarith
  have hB0 : 0 < B := by linarith [hB.1]
  have hρ0 : 0 < ρ := by linarith
  have hQ : hfQ ρ B (wF bh - Wh) ≤ 1 := by
    have hz : |wF bh - Wh| ≤ ρ * B / 2 := by
      have : 60 ≤ ρ * B / 2 := by nlinarith [hB.1]
      linarith
    have h := QB_bound (by linarith : 1 ≤ ρ) hB0 hz
    rw [← hMρ] at h
    have hz2 : (wF bh - Wh) ^ 2 ≤ 3600 := by
      have h1 := sq_abs (wF bh - Wh)
      have h2 := abs_nonneg (wF bh - Wh)
      nlinarith
    have k : ρ * (ρ - 1) * Mρ * (wF bh - Wh) ^ 2 / (ρ ^ 2 * B) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : ρ * (ρ - 1) * Mρ * (wF bh - Wh) ^ 2 ≤ ρ * (ρ - 1) * Mρ * 3600 :=
        mul_le_mul_of_nonneg_left hz2 (by positivity)
      have h3 : 3600 * (ρ - 1) * Mρ ≤ ρ * B := by
        have : 3600 * (ρ - 1) * Mρ / ρ ≤ B := by linarith [hB.2]
        rw [div_le_iff₀ hρ0] at this; linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hρ0.le
      nlinarith
    unfold hfQ
    exact le_trans (le_abs_self _) (le_trans h k)
  -- the inner value of the barrier
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  obtain ⟨Cst, hCst⟩ : ∃ Cst : ℝ, Cst = Cs * a * δ ^ 2 * P ^ (-J) := ⟨_, rfl⟩
  have hX1 : 0 < P ^ (-J) := rpow_pos_of_pos hP0 _
  have hCst0 : 0 < Cst := by rw [hCst]; positivity
  have hb : Cin * a ^ kin * fF bh ≤ Cst * exp (-(wF bh) - hfQ ρ B (wF bh - Wh)) := by
    obtain ⟨Q, hQdef⟩ : ∃ Q, Q = hfQ ρ B (wF bh - Wh) := ⟨_, rfl⟩
    rw [← hQdef] at hQ ⊢
    have hEb : exp (wF bh) ≤ 6 * P ^ 2 := by
      have hb2 : 1 ≤ bh ^ 2 := one_le_pow₀ hbh1
      calc exp (wF bh) ≤ 6 * P ^ 2 / bh ^ 2 := hEub
        _ ≤ 6 * P ^ 2 := div_le_self (by positivity) hb2
    have hlow : Cst / (18 * P ^ 2) ≤ Cst * exp (-(wF bh) - Q) := by
      rw [sub_eq_add_neg, exp_add, exp_neg]
      have e1 : 1 / 3 ≤ exp (-Q) := by
        have := Real.exp_neg_one_gt_d9
        have h2 : exp (-1) ≤ exp (-Q) := exp_le_exp.mpr (by linarith)
        norm_num at this; linarith
      have e2 : 1 / (6 * P ^ 2) ≤ (exp (wF bh))⁻¹ := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (exp_pos _) hEb
      have e3 : Cst / (18 * P ^ 2) = Cst * (1 / (6 * P ^ 2) * (1 / 3)) := by
        field_simp; ring
      rw [e3]
      apply mul_le_mul_of_nonneg_left _ hCst0.le
      exact mul_le_mul e2 e1 (by norm_num) (inv_nonneg.mpr (exp_pos _).le)
    have hsplit : P ^ (-As) = P ^ (-J) * P ^ (2 - 2 * p) * P ^ (-((kin : ℝ) + 3)) := by
      rw [← rpow_add hP0, ← rpow_add hP0]; congr 1; rw [hAs]; ring
    have hX3 : P ^ (-((kin : ℝ) + 3)) * P ^ (kin + 3) = 1 := by
      have e : ((kin : ℝ) + 3) = ((kin + 3 : ℕ) : ℝ) := by push_cast; ring
      rw [e, rpow_neg hP0.le, rpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hP0.ne')]
    have hX3' : P ^ kin * P ^ (-((kin : ℝ) + 3)) * P ^ 3 = 1 := by
      calc P ^ kin * P ^ (-((kin : ℝ) + 3)) * P ^ 3 =
            P ^ (-((kin : ℝ) + 3)) * (P ^ kin * P ^ 3) := by ring
        _ = P ^ (-((kin : ℝ) + 3)) * P ^ (kin + 3) := by rw [pow_add]
        _ = 1 := hX3
    have haP : a ≤ P := by
      have hs : √a ≤ exp (a / 2) := by
        have := add_one_le_exp (a / 2)
        have : √a ≤ (a + 1) / 2 := by
          nlinarith [sq_sqrt ha0.le, sqrt_nonneg a, sq_nonneg (√a - 1)]
        linarith
      have h1 : a ≤ √a * exp (a / 2) := by
        calc a = √a * √a := (mul_self_sqrt ha0.le).symm
          _ ≤ √a * exp (a / 2) := mul_le_mul_of_nonneg_left hs (sqrt_nonneg a)
      linarith
    have hak : a ^ kin ≤ P ^ kin := pow_le_pow_left₀ ha0.le haP kin
    have hX2 : 0 < P ^ (2 - 2 * p) := rpow_pos_of_pos hP0 _
    have hX3p : 0 < P ^ (-((kin : ℝ) + 3)) := rpow_pos_of_pos hP0 _
    have hδ2 : cδ ^ 2 * P ^ (2 - 2 * p) ≤ δ ^ 2 := by
      have hβp : P ^ (1 - p) ≤ β ^ (1 - p) := rpow_le_rpow_of_nonpos hβ0 hβP (by linarith)
      have h1 : cδ * P ^ (1 - p) ≤ δ := le_trans (mul_le_mul_of_nonneg_left hβp hcδ.le) hδ
      have h0 : 0 ≤ cδ * P ^ (1 - p) := by positivity
      have h2 := pow_le_pow_left₀ h0 h1 2
      have e : (cδ * P ^ (1 - p)) ^ 2 = cδ ^ 2 * P ^ (2 - 2 * p) := by
        rw [mul_pow, ← rpow_natCast (P ^ (1 - p)) 2, ← rpow_mul hP0.le]
        congr 2; push_cast; ring
      rw [e] at h2; exact h2
    have hP3 : 1800 * Cin ≤ Cs * cδ ^ 2 * P ^ 3 := by
      have h1 : 1800 * Cin / (Cs * cδ ^ 2) ≤ P ^ 3 := by
        have : P ≤ P ^ 3 := by nlinarith
        linarith
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    have hiii : 1800 * Cin * a ^ kin * P ^ (-As) ≤ Cst := by
      rw [hsplit, hCst]
      have hA : a ^ kin * P ^ (-((kin : ℝ) + 3)) ≤ P ^ kin * P ^ (-((kin : ℝ) + 3)) :=
        mul_le_mul_of_nonneg_right hak hX3p.le
      have h1 : 1800 * Cin * (a ^ kin * P ^ (-((kin : ℝ) + 3))) ≤ Cs * cδ ^ 2 := by
        have k1 : 1800 * Cin * (a ^ kin * P ^ (-((kin : ℝ) + 3))) ≤
            1800 * Cin * (P ^ kin * P ^ (-((kin : ℝ) + 3))) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
        have k2 : 1800 * Cin * (P ^ kin * P ^ (-((kin : ℝ) + 3))) * P ^ 3 = 1800 * Cin := by
          rw [mul_assoc, hX3', mul_one]
        have k3 : 1800 * Cin * (P ^ kin * P ^ (-((kin : ℝ) + 3))) ≤ Cs * cδ ^ 2 := by
          by_contra hcon
          push Not at hcon
          have := mul_lt_mul_of_pos_right hcon (by positivity : (0 : ℝ) < P ^ 3)
          linarith
        linarith
      have h2 : Cs * cδ ^ 2 * (P ^ (-J) * P ^ (2 - 2 * p)) ≤ Cs * a * δ ^ 2 * P ^ (-J) := by
        have k : cδ ^ 2 * P ^ (2 - 2 * p) ≤ a * δ ^ 2 := by
          have : δ ^ 2 ≤ a * δ ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith)
          linarith
        have := mul_le_mul_of_nonneg_left k (by positivity : (0 : ℝ) ≤ Cs * P ^ (-J))
        linarith
      have h3 := mul_le_mul_of_nonneg_right h1
        (by positivity : (0 : ℝ) ≤ P ^ (-J) * P ^ (2 - 2 * p))
      calc 1800 * Cin * a ^ kin * (P ^ (-J) * P ^ (2 - 2 * p) * P ^ (-((kin : ℝ) + 3)))
          = 1800 * Cin * (a ^ kin * P ^ (-((kin : ℝ) + 3))) * (P ^ (-J) * P ^ (2 - 2 * p)) := by
            ring
        _ ≤ Cs * cδ ^ 2 * (P ^ (-J) * P ^ (2 - 2 * p)) := h3
        _ ≤ Cs * a * δ ^ 2 * P ^ (-J) := h2
    calc Cin * a ^ kin * fF bh ≤ Cin * a ^ kin * (100 * P ^ (-As) / P ^ 2) :=
          mul_le_mul_of_nonneg_left hfb (by positivity)
      _ = 1800 * Cin * a ^ kin * P ^ (-As) / (18 * P ^ 2) := by ring
      _ ≤ Cst / (18 * P ^ 2) := div_le_div_of_nonneg_right hiii (by positivity)
      _ ≤ _ := hlow
  -- apply the abstract statement
  have hpoly' : ∃ C : ℝ, ∃ k : ℕ, ∀ x ≥ bh, fF x ≤ C * (1 + x) ^ k := by
    obtain ⟨C, k, hCk⟩ := hpoly
    exact ⟨C, k, fun x hx => le_trans (le_abs_self _) (hCk x (by linarith))⟩
  have hmain := hfi_abstract (f := fF) (f' := asmF' K K' β ν (mZero K K' β ν)) (w := wF)
    (w' := asmW' K K' β ν (mZero K K' β ν)) (a := a) (μ := μ) (ν := ν) (ρ := ρ) (B := B)
    (Wh := Wh) (Cst := Cst) (bh := bh) (Xe := Xe) (N := Cin * a ^ kin) hode hfpos hpoly'
    ha0 hν0 hμ0 hα hρ hB0 hCst0 hbh1 (by positivity) hw' hyh hb
  intro x hx
  have h1 := (hFb x hx).2
  have h2 := hmain x hx
  have e : Cst * exp (-(wF x) - hfQ ρ B (wF x - Wh)) * √(bh / x) =
      hfiBar K K' ρ B Wh Cs J δ Kh β ν x := by
    unfold hfiBar hfiE0
    rw [show -(wF x) - hfQ ρ B (wF x - Wh) = -(wF x + hfQ ρ B (wF x - Wh)) by ring,
      exp_neg, exp_add, hCst]
    simp only [div_eq_mul_inv]
    rfl
  rw [← e]
  exact le_trans h1 h2


end ThermoBlowup
