import ThermoBlowup.ActualB12
import ThermoBlowup.DirectHypM
import ThermoBlowup.ActualB4M
import ThermoBlowup.ActualB5M
import ThermoBlowup.ActualB6M
import ThermoBlowup.ActualB7M
import ThermoBlowup.ActualB8M
import ThermoBlowup.ActualB9M
import ThermoBlowup.ActualB10M
import ThermoBlowup.ActualB11M
/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B` for the actual amplitude row, part 12: the closing of Lemma
`directv4:lem:strip` for the actual row.

* `actual_strip_r`: the inputs of the variation of parameters (Step 5): `s' = ς_η`,
  `s'' = q(1-ϑ)s + r̃` and `|r̃| ≤ F̄ + (2a/P + p_c)Σ` on the strip.
* `Kh_leM`: `K_h ≤ k_S S + k_GΣ` for the explicit `K_h` of `actual_hot_packageM`.
* `actual_strip_closeM`: with `S = sup_{ξ≥ξ₋}|ψ_v|/(1+ξ)` (any bound), the strip bound
  `sup_I(|ς| + |ς_η|) ≤ (72κ + 4)((4 + β₂)X + (γ₁ + γ₂)S)`,
  `X = (|λ|(1 + N²) + F_c(1 + L)(1 + N²))/(νPm(1))`, under explicit smallness conditions on the
  coefficients `clα₁M, …` (which hold for large profiles).
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {Mc : ℝ}

section Close

variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

/-- **The derivatives on the strip** (`s' = ς_η`, `s'' = q(1-ϑ)s + r̃`). -/
theorem actual_strip_derivsM (hcut : Mc * log P + 2 ≤ P / 2) (R : RowODE a ν lam μ E F u u' v v') (hν0 : 0 < ν)
    (hP : 160801 ≤ P) :
    (∀ η ∈ Icc (-(Mc * log P)) (Mc * log P),
      HasDerivAt (stripS ν u v P) (stripS' ν u' v' P η) η) ∧
    (∀ η ∈ Icc (-(Mc * log P)) (Mc * log P),
      HasDerivAt (stripS' ν u' v' P) (stripQ η * stripS ν u v P η +
        (stripF a ν lam μ v v' P η - stripEps a ν P η * stripS' ν u' v' P η +
          (stripP a ν lam μ E F P η - stripQ η) * stripS ν u v P η)) η) := by
  have hP0 : 0 < P := by linarith
  have hZP := hcut
  have hc := innerC0_bounds
  have hx : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), 0 < stripX P η := by
    intro η hη
    unfold stripX
    have : -1 < (η - innerC0) / P := by
      rw [lt_div_iff₀ hP0]; linarith [hη.1]
    linarith
  exact ⟨fun η hη => strip_s_hasDerivAt R (hx η hη),
    fun η hη => (strip_s_ode R hν0 hP0.ne' (hx η hη)).congr_deriv (by ring)⟩

/-- **The bound on `r̃` on the strip** (Step 5): `|r̃| ≤ F̄ + (2a/P + p_c)Σ`. -/
theorem actual_strip_rboundM (hcut : Mc * log P + 2 ≤ P / 2) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha : 0 ≤ a) (hP : 160801 ≤ P) {Fb pc Sg : ℝ}
    (hF : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripF a ν lam μ v v' P η| ≤ Fb)
    (hpc : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P),
      |stripP a ν lam μ E F P η - stripQ η| ≤ pc)
    (hSg : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P),
      |stripS ν u v P η| + |stripS' ν u' v' P η| ≤ Sg) :
    ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P),
      |stripF a ν lam μ v v' P η - stripEps a ν P η * stripS' ν u' v' P η +
          (stripP a ν lam μ E F P η - stripQ η) * stripS ν u v P η| ≤
        Fb + (2 * a / P + pc) * Sg := by
  have hP0 : 0 < P := by linarith
  have hc := innerC0_bounds
  have hZP := hcut
  intro η hη
  have hx0 : 0 < stripX P η := by
    unfold stripX
    have : -1 < (η - innerC0) / P := by
      rw [lt_div_iff₀ hP0]; linarith [hη.1]
    linarith
  have hx2 : stripX P η ≤ 2 := by
    unfold stripX
    have : (η - innerC0) / P ≤ 1 := by
      rw [div_le_one hP0]; linarith [hη.2]
    linarith
  have hε := strip_eps_le hν1 hν2 ha hP0 hx0.le hx2
  have hs := hSg η hη
  have hs1 : |stripS ν u v P η| ≤ Sg := le_trans (by linarith [abs_nonneg (stripS' ν u' v' P η)]) hs
  have hs2 : |stripS' ν u' v' P η| ≤ Sg :=
    le_trans (by linarith [abs_nonneg (stripS ν u v P η)]) hs
  have t1 : |stripEps a ν P η * stripS' ν u' v' P η| ≤ 2 * a / P * Sg := by
    rw [abs_mul]; exact mul_le_mul hε hs2 (abs_nonneg _) (by positivity)
  have t2 : |(stripP a ν lam μ E F P η - stripQ η) * stripS ν u v P η| ≤ pc * Sg := by
    rw [abs_mul]
    exact mul_le_mul (hpc η hη) hs1 (abs_nonneg _) (le_trans (abs_nonneg _) (hpc η hη))
  calc _ ≤ |stripF a ν lam μ v v' P η - stripEps a ν P η * stripS' ν u' v' P η| +
        |(stripP a ν lam μ E F P η - stripQ η) * stripS ν u v P η| := abs_add_le _ _
    _ ≤ (|stripF a ν lam μ v v' P η| + |stripEps a ν P η * stripS' ν u' v' P η|) +
        |(stripP a ν lam μ E F P η - stripQ η) * stripS ν u v P η| := by
        gcongr; exact abs_sub _ _
    _ ≤ (Fb + 2 * a / P * Sg) + pc * Sg := by gcongr; exact hF η hη
    _ = Fb + (2 * a / P + pc) * Sg := by ring

/-! (General strip width `Mc`: the cut `Z = Mc log P`.)
 ### Nonnegativity of the coefficients -/

lemma clRho_nonnegM (hMcnn : 0 ≤ Mc) {ν P : ℝ} (hν : 0 ≤ ν) (hP : 0 ≤ P) : 0 ≤ clRhoM Mc ν P := by
  unfold clRhoM; positivity

lemma clKhS_nonnegM (hMcnn : 0 ≤ Mc) {a ν P : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hP : 0 ≤ P) :
    0 ≤ clKhSM Mc a ν P := by
  have hν0 : 0 < ν := by linarith
  have hL1 : 0 ≤ ν⁻¹ - 1 := by
    have : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith
    linarith
  have := clRho_nonnegM (Mc := Mc) (hMcnn := hMcnn) hν0.le hP
  unfold clKhSM clTau
  positivity

lemma clKhG_nonnegM (hMcnn : 0 ≤ Mc) {a ν P : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hP : 0 ≤ P) :
    0 ≤ clKhGM Mc a ν P := by
  have hν0 : 0 < ν := by linarith
  have hL1 : 0 ≤ ν⁻¹ - 1 := by
    have : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith
    linarith
  have := clRho_nonnegM (Mc := Mc) (hMcnn := hMcnn) hν0.le hP
  unfold clKhGM clTau
  positivity

lemma clPc_nonnegM (hMcnn : 0 ≤ Mc) {a P Cq : ℝ} (hP : 1 ≤ P) (hCq : 0 ≤ Cq) : 0 ≤ clPcM Mc a P Cq := by
  have := Real.log_nonneg hP
  unfold clPcM
  positivity

lemma clSt_nonnegM (hMcnn : 0 ≤ Mc) {P : ℝ} (hP : 1 ≤ P) : 0 ≤ clStM Mc P := by
  have := Real.log_nonneg hP
  unfold clStM
  have : (0 : ℝ) ≤ P := by linarith
  positivity

lemma clα₁_nonnegM (hMcnn : 0 ≤ Mc) {a ν P : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hP : 1 ≤ P) :
    0 ≤ clα₁M Mc a ν P := by
  have := clKhG_nonnegM (Mc := Mc) (hMcnn := hMcnn) ha hν1 hν2 (by linarith : (0 : ℝ) ≤ P)
  have := clSt_nonnegM (Mc := Mc) (hMcnn := hMcnn) hP
  have := clM4_nonneg
  unfold clα₁M clRho'M clTau
  positivity

lemma clγ₁_nonnegM (hMcnn : 0 ≤ Mc) {a ν P : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hP : 1 ≤ P) :
    0 ≤ clγ₁M Mc a ν P := by
  have := clKhS_nonnegM (Mc := Mc) (hMcnn := hMcnn) ha hν1 hν2 (by linarith : (0 : ℝ) ≤ P)
  have := clM4_nonneg
  unfold clγ₁M clRho'M clTau
  positivity

lemma clα₂_nonnegM (hMcnn : 0 ≤ Mc) {a ν P Cq : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hP : 1 ≤ P)
    (hCq : 0 ≤ Cq) : 0 ≤ clα₂M Mc a ν P Cq := by
  have hν0 : 0 < ν := by linarith
  have := clKhG_nonnegM (Mc := Mc) (hMcnn := hMcnn) ha hν1 hν2 (by linarith : (0 : ℝ) ≤ P)
  have := clPc_nonnegM (Mc := Mc) (hMcnn := hMcnn) (a := a) hP hCq
  have := clRho_nonnegM (Mc := Mc) (hMcnn := hMcnn) hν0.le (by linarith : (0 : ℝ) ≤ P)
  have hP0 : (0 : ℝ) ≤ P := by linarith
  unfold clα₂M clE2M clTau
  positivity

lemma clα₃_nonnegM (hMcnn : 0 ≤ Mc) (P : ℝ) : 0 ≤ clα₃M Mc P := by unfold clα₃M clE1M; positivity

lemma clγ₂_nonnegM (hMcnn : 0 ≤ Mc) {a ν P lam : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hP : 1 ≤ P) :
    0 ≤ clγ₂M Mc a ν P lam := by
  have hν0 : 0 < ν := by linarith
  have := clKhS_nonnegM (Mc := Mc) (hMcnn := hMcnn) ha hν1 hν2 (by linarith : (0 : ℝ) ≤ P)
  have := clRho_nonnegM (Mc := Mc) (hMcnn := hMcnn) hν0.le (by linarith : (0 : ℝ) ≤ P)
  have hP0 : (0 : ℝ) ≤ P := by linarith
  unfold clγ₂M clE2M clTau
  positivity

lemma clKap_nonnegM (hMcnn : 0 ≤ Mc) {P K : ℝ} (hK : 0 ≤ K) : 0 ≤ clKapM Mc P K := by unfold clKapM; positivity

/-- `K_h ≤ k_SS + k_GΣ` for `K_h = 1600P^{-2}(c a²S + L(L-1)aΦ)` with
`Φ = (A₊ + 18LS)ρ + (A₊ + 6LS)τ/(2a)` and `A₊ ≤ Σ`. -/
lemma Kh_leM {a ν P S Sg Ap Φ : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hP : 0 < P)
    (hS : 0 ≤ S) (hAp : Ap ≤ Sg)
    (hΦ : Φ = (Ap + 18 * ν⁻¹ * S) * clRhoM Mc ν P + (Ap + 6 * ν⁻¹ * S) * clTau P / (2 * a)) :
    4 / (1 / 400 * P ^ 2) * ((3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 * S +
        ν⁻¹ * (ν⁻¹ - 1) * a * Φ) ≤ clKhSM Mc a ν P * S + clKhGM Mc a ν P * Sg := by
  have hν0 : 0 < ν := by linarith
  have hL1 : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith
  have hρ : 0 ≤ clRhoM Mc ν P := by unfold clRhoM; positivity
  have hτ : 0 ≤ clTau P := by unfold clTau; positivity
  have hb : 0 ≤ ν⁻¹ * (ν⁻¹ - 1) * a := by
    have : 0 ≤ ν⁻¹ - 1 := by linarith
    positivity
  have hc : 0 ≤ 4 / (1 / 400 * P ^ 2) := by positivity
  have hΦ' : Φ ≤ (clRhoM Mc ν P + clTau P / (2 * a)) * Sg +
      (18 * ν⁻¹ * clRhoM Mc ν P + 6 * ν⁻¹ * clTau P / (2 * a)) * S := by
    rw [hΦ]
    have i1 : Ap * clRhoM Mc ν P ≤ Sg * clRhoM Mc ν P := mul_le_mul_of_nonneg_right hAp hρ
    have i2 : Ap * clTau P / (2 * a) ≤ Sg * clTau P / (2 * a) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAp hτ) (by positivity)
    have e : (Ap + 18 * ν⁻¹ * S) * clRhoM Mc ν P + (Ap + 6 * ν⁻¹ * S) * clTau P / (2 * a) =
        Ap * clRhoM Mc ν P + Ap * clTau P / (2 * a) +
          (18 * ν⁻¹ * clRhoM Mc ν P + 6 * ν⁻¹ * clTau P / (2 * a)) * S := by ring
    have e' : (clRhoM Mc ν P + clTau P / (2 * a)) * Sg = Sg * clRhoM Mc ν P + Sg * clTau P / (2 * a) := by
      ring
    linarith
  have i1 := mul_le_mul_of_nonneg_left hΦ' hb
  have i2 : 4 / (1 / 400 * P ^ 2) * ((3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 * S +
        ν⁻¹ * (ν⁻¹ - 1) * a * Φ) ≤ 4 / (1 / 400 * P ^ 2) *
      ((3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 * S + ν⁻¹ * (ν⁻¹ - 1) * a *
        ((clRhoM Mc ν P + clTau P / (2 * a)) * Sg +
          (18 * ν⁻¹ * clRhoM Mc ν P + 6 * ν⁻¹ * clTau P / (2 * a)) * S)) :=
    mul_le_mul_of_nonneg_left (by linarith) hc
  have e : 4 / (1 / 400 * P ^ 2) *
      ((3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 * S + ν⁻¹ * (ν⁻¹ - 1) * a *
        ((clRhoM Mc ν P + clTau P / (2 * a)) * Sg +
          (18 * ν⁻¹ * clRhoM Mc ν P + 6 * ν⁻¹ * clTau P / (2 * a)) * S)) =
      clKhSM Mc a ν P * S + clKhGM Mc a ν P * Sg := by
    unfold clKhSM clKhGM; ring
  linarith

set_option maxHeartbeats 4000000 in
/-- **The closing of Lemma `directv4:lem:strip` for the actual row.** -/
theorem actual_strip_closeM (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v') {Np : ℝ}
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2) {S : ℝ} (hS0 : 0 ≤ S)
    (hS : ∀ t ≥ stripX P (-(Mc * log P)), |v t| ≤ S * (1 + t))
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), 20 ≤ Z →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
      (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
      ∀ η ∈ Icc (-Z) Z,
        |ς η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1 η| ≤
            K * (1 + η ^ 2) * (Rt + |ς Z| + |ς' Z|) ∧
        |ς' η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1' η| ≤
            K * (1 + |η|) * (Rt + |ς Z| + |ς' Z|))
    (hlam : |lam| ≤ a / 16) (hμ1 : μ ≤ 1)
    (hcond : ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1))
    (hcond2 : |ν⁻¹ - 2| ≤ a * (ν⁻¹ - 1))
    (hcond3 : ν⁻¹ ≤ a ^ 2 * (ν⁻¹ - 1))
    (hcond4 : 20 + 5 * |ν⁻¹ - 2| * a ≤ a ^ 2 * (ν⁻¹ - 1) / 8)
    (hfsmall : 23 * exp (-((Mc * log P - 20) / 50)) ≤ 1 / 2)
    (hc : 2 * (Mc * log P) * (Cq * a ^ 6 / P * (1 + Mc * log P) *
      (1 / 2 + (6 + |innerC0| + Mc * log P) + Cq * a ^ 6 / P * (1 + Mc * log P))) ≤ 1 / 16)
    (hCV : (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(Mc * log P / √2)) ≤ 1 / 16)
    (has : a * clStM Mc P ≤ 1 / 6) (hP5 : 5 * a ^ 2 ≤ 12 * P ^ 2) (hPa : 80 * a ≤ 3 * P)
    (hα₁ : clα₁M Mc a ν P ≤ 1 / 4)
    (hθ : 36 * clKapM Mc P K * clα₂M Mc a ν P Cq + 17 * clKapM Mc P K * clα₃M Mc P + clα₄M Mc P K ≤ 1 / 2)
    (hα23 : 4 * clα₂M Mc a ν P Cq + 2 * clα₃M Mc P ≤ 1) :
    ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P),
      |stripS ν u v P η| + |stripS' ν u' v' P η| ≤
        (72 * clKapM Mc P K + 4) * ((4 + clβ₂ a ν P) * ((|lam| * (1 + Np ^ 2) +
          Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2)) / (ν * P * gw a 1)) +
          (clγ₁M Mc a ν P + clγ₂M Mc a ν P lam) * S) := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hZP := H.hcut
  have hl1 := one_le_log_of_large hPl
  have hcb := innerC0_bounds
  have hL0 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν0.le
  obtain ⟨hξ1, hξ2, hηξ⟩ := xi_plus_factsM (Mc := Mc) H
  obtain ⟨hm0, hmp⟩ := xi_minus_factsM (Mc := Mc) H
  have hZZ : -(Mc * log P) ≤ Mc * log P := by linarith
  have hZmem : Mc * log P ∈ Icc (-(Mc * log P)) (Mc * log P) := ⟨hZZ, le_rfl⟩
  have h20mem : (20 : ℝ) ∈ Icc (-(Mc * log P)) (Mc * log P) := ⟨by linarith, by linarith⟩
  have hg1 : gw a 1 = exp (-(a / 2)) := by unfold gw; congr 1; ring
  have hm1 := gw_pos a 1
  have hN240 : 1 / 240 ≤ ν * P * gw a 1 := by
    rw [hg1]
    have := H.hm1.1
    have h2 : P * exp (-(a / 2)) * (1 / 2) ≤ ν * P * exp (-(a / 2)) := by
      have := mul_le_mul_of_nonneg_left H.hν1 (by positivity : (0 : ℝ) ≤ P * exp (-(a / 2)))
      linarith
    linarith
  have hCq : 0 ≤ Cq := by
    have h1 := le_trans (H.hE 0 le_rfl).1 (H.hH4 0 ⟨le_rfl, hm0⟩)
    have h2 : 0 < P ^ 2 * exp (-(Mc * log P)) := by positivity
    by_contra hneg
    push_neg at hneg
    have : Cq * P ^ 2 * exp (-(Mc * log P)) < 0 := by
      have := mul_neg_of_neg_of_pos hneg h2
      linarith [show Cq * P ^ 2 * exp (-(Mc * log P)) = Cq * (P ^ 2 * exp (-(Mc * log P)))
        by ring]
    linarith
  -- derivatives on the strip and the maximum `Σ`
  obtain ⟨hd1, hd2⟩ := actual_strip_derivsM (Mc := Mc) (hcut := H.hcut) (lam := lam) (μ := μ) (a := a) R hν0 hPl
  have hcont : ContinuousOn (fun η => |stripS ν u v P η| + |stripS' ν u' v' P η|)
      (Icc (-(Mc * log P)) (Mc * log P)) := fun η hη =>
    ((hd1 η hη).continuousAt.abs.add (hd2 η hη).continuousAt.abs).continuousWithinAt
  obtain ⟨η₀, hη₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hZZ) hcont
  set Sg := |stripS ν u v P η₀| + |stripS' ν u' v' P η₀| with hSgdef
  have hSgall : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P),
      |stripS ν u v P η| + |stripS' ν u' v' P η| ≤ Sg := fun η hη => hmax hη
  have hSg0 : 0 ≤ Sg := by positivity
  have hSg1 : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripS ν u v P η| ≤ Sg :=
    fun η hη => le_trans (by linarith [abs_nonneg (stripS' ν u' v' P η)]) (hSgall η hη)
  -- `A₊`, the hot package and `K_h`
  set Ap := |-u (stripX P (Mc * log P)) + ν⁻¹ * v (stripX P (Mc * log P))| with hApdef
  have hAp0 : 0 ≤ Ap := abs_nonneg _
  have hAp : Ap ≤ Sg := hSg1 _ hZmem
  set Φ := (Ap + 18 * ν⁻¹ * S) * (575 * ν * P * exp (-((Mc * log P - 20) / 50))) +
    (Ap + 6 * ν⁻¹ * S) * exp (-(P / 50)) / (2 * a) with hΦdef
  have hΦ0 : 0 ≤ Φ := by rw [hΦdef]; positivity
  have hSp : ∀ t ≥ stripX P (Mc * log P), |v t| ≤ S * (1 + t) := fun t ht => hS t (hmp.trans ht)
  obtain ⟨hslopeH, hhot1, -⟩ := actual_hot_packageM (Mc := Mc) (Ap := Ap) (Φ := Φ) R H G hS0 hSp hApdef
    hΦdef hlam hμ1 hcond hcond2 hcond3 hcond4 hfsmall
  set Kh := 4 / (1 / 400 * P ^ 2) * ((3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 * S +
    ν⁻¹ * (ν⁻¹ - 1) * a * Φ) with hKhdef
  have hKh : Kh ≤ clKhSM Mc a ν P * S + clKhGM Mc a ν P * Sg :=
    Kh_leM (Mc := Mc) ha0 H.hν1 H.hν2 hP0 hS0 hAp (by rw [hΦdef]; rfl)
  have hKh0 : 0 ≤ Kh := by
    have hL1 : 0 ≤ ν⁻¹ - 1 := by
      have : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith [H.hν2]
      linarith
    rw [hKhdef]; positivity
  -- the slopes, `V` and the forcing bound `F̄`
  have hslopeI := actual_strip_slopeM (Mc := Mc) R H hu hu2 hv hv2 hSg1 (by linarith [hc]) has
  set X0 := |lam| * (1 + Np ^ 2) +
    Cq * P ^ 2 * exp (-(Mc * log P)) * P * (1 + ν⁻¹) * (1 + Np ^ 2) with hX0def
  have hX00 : 0 ≤ X0 := by rw [hX0def]; positivity
  set V := 2 * X0 / gw a 1 + 6 * ν * P * Sg + 3 * |lam| * S / a + Φ with hVdef
  have hV : ∀ t ∈ Icc (stripX P (-(Mc * log P))) 2, |v' t| ≤ V := by
    intro t ht
    rcases le_or_gt t (stripX P (Mc * log P)) with h | h
    · have h1 := hslopeI t ⟨ht.1, h⟩
      have : 0 ≤ 3 * |lam| * S / a := by positivity
      rw [hVdef]; linarith
    · have h1 := hslopeH t h.le
      have : 0 ≤ 2 * X0 / gw a 1 + 6 * ν * P * Sg := by positivity
      rw [hVdef]; linarith
  have hV0 : 0 ≤ V := by rw [hVdef]; positivity
  have hFall := actual_forcing_boundM (Mc := Mc) H hlam hμ1 hS0 hS hV
  set Fb := (4 * a * V + 162 * a ^ 2 * S) / P ^ 2 with hFbdef
  have hFb0 : 0 ≤ Fb := by rw [hFbdef]; positivity
  have hFI : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripF a ν lam μ v v' P η| ≤ Fb :=
    fun η hη => hFall η ⟨hη.1, by linarith [hη.2]⟩
  have hpc' : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P),
      |stripP a ν lam μ E F P η - stripQ η| ≤ clPcM Mc a P Cq := fun η hη =>
    strip_p_closeM (Mc := Mc) (lam := lam) H hlam hμ1 (by linarith) hη
  have hpc0 : 0 ≤ clPcM Mc a P Cq := clPc_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) (by linarith) hCq
  -- Step 5: the variation of parameters
  have hr := actual_strip_rboundM (Mc := Mc) (hcut := H.hcut) (u := u) H.hν1 H.hν2 ha0.le hPl hFI hpc' hSgall
  have hvar := hK (Mc * log P) (Fb + (2 * a / P + clPcM Mc a P Cq) * Sg) (stripS ν u v P)
    (stripS' ν u' v' P) _ (by linarith) hd1 hd2 hr
  set A := stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20 with hAdef
  set T := Fb + (2 * a / P + clPcM Mc a P Cq) * Sg + |stripS ν u v P (Mc * log P)| +
    |stripS' ν u' v' P (Mc * log P)| with hTdef
  have hT0 : 0 ≤ T := by rw [hTdef]; positivity
  have hκ0 := clKap_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) (P := P) hK0
  have hR1 : Sg ≤ 2 * |A| + 2 * clKapM Mc P K * T := by
    obtain ⟨h1, h2⟩ := hvar η₀ hη₀
    have hy1 := abs_fundY1_le_one η₀
    have hy2 : |fundY1' η₀| ≤ 1 := by
      rw [abs_of_nonneg (fundY1'_nonneg η₀)]; linarith [fundY1'_le_half η₀]
    have e1 : |stripS ν u v P η₀| ≤ |A| + K * (1 + η₀ ^ 2) * T := by
      have h3 := abs_sub_abs_le_abs_sub (stripS ν u v P η₀) (A * fundY1 η₀)
      rw [abs_mul] at h3
      have : |A| * |fundY1 η₀| ≤ |A| := mul_le_of_le_one_right (abs_nonneg _) hy1
      linarith
    have e2 : |stripS' ν u' v' P η₀| ≤ |A| + K * (1 + |η₀|) * T := by
      have h3 := abs_sub_abs_le_abs_sub (stripS' ν u' v' P η₀) (A * fundY1' η₀)
      rw [abs_mul] at h3
      have : |A| * |fundY1' η₀| ≤ |A| := mul_le_of_le_one_right (abs_nonneg _) hy2
      linarith
    have habs : |η₀| ≤ Mc * log P := abs_le.mpr ⟨hη₀.1, hη₀.2⟩
    have hZ1 : Mc * log P ≤ (Mc * log P) ^ 2 := by nlinarith
    have b1 : K * (1 + η₀ ^ 2) * T ≤ clKapM Mc P K * T := by
      unfold clKapM
      have : η₀ ^ 2 ≤ (Mc * log P) ^ 2 := by
        rw [← sq_abs η₀]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have := mul_le_mul_of_nonneg_left (show 1 + η₀ ^ 2 ≤ 1 + (Mc * log P) ^ 2 by linarith) hK0
      exact mul_le_mul_of_nonneg_right this hT0
    have b2 : K * (1 + |η₀|) * T ≤ clKapM Mc P K * T := by
      unfold clKapM
      have := mul_le_mul_of_nonneg_left (show 1 + |η₀| ≤ 1 + (Mc * log P) ^ 2 by linarith) hK0
      exact mul_le_mul_of_nonneg_right this hT0
    rw [hSgdef]; linarith
  have hR2 : |stripS ν u v P 20| ≤ |A| + K * (1 + 20 ^ 2) * T := by
    obtain ⟨h1, -⟩ := hvar 20 h20mem
    have hy1 := abs_fundY1_le_one 20
    have h3 := abs_sub_abs_le_abs_sub (stripS ν u v P 20) (A * fundY1 20)
    rw [abs_mul] at h3
    have : |A| * |fundY1 20| ≤ |A| := mul_le_of_le_one_right (abs_nonneg _) hy1
    linarith
  -- Steps 3–4: the endpoint
  have hend := actual_strip_endpointM (Mc := Mc) R H hlam hcond hμ1 hP5 hPa hFb0 (by linarith) (by linarith)
    (fun η hη => hFall η ⟨by linarith [hη.1], hη.2⟩)
  have hs2 : |stripS ν u v P (innerC0 + P)| ≤ Ap + 3 ^ 5 * Kh := by
    have e : stripX P (innerC0 + P) = 2 := by unfold stripX; field_simp; ring
    have h := hhot1 2 hξ2
    have e5 : (1 + (2 : ℝ)) ^ 5 = 3 ^ 5 := by norm_num
    rw [e5] at h
    unfold stripS; rw [e]
    have : Kh * 3 ^ 5 = 3 ^ 5 * Kh := by ring
    rw [hKhdef] at this ⊢
    linarith
  -- Lemma `directv4:lem:alpha`
  have halpha := actual_alphaM (Mc := Mc) R H G hu hu2 hv hv2 (A := A) (K₁ := K) (T := T) (Sg := Sg)
    (Ap := Ap) (Kh := Kh) hK0 hT0 hAp0 hKh0 (by linarith) (fun η hη => (hvar η hη).1) hSg1
    hhot1 hc hCV (le_trans has (by norm_num))
  rw [hηξ] at halpha
  have h2 := alpha_massage halpha hm1 (by positivity) hN240 (exp_pos _).le (exp_pos _).le
    clM4_nonneg hAp0 hKh0 hAp hKh
  have h2' : |A| ≤ clα₁M Mc a ν P * Sg + 8 * clKapM Mc P K * T + 4 * (X0 / (ν * P * gw a 1)) +
      clγ₁M Mc a ν P * S := h2
  have h3 := T_massage (T := T) (A := |A|) rfl hend hR2 hs2 hAp hKh hFbdef hVdef hΦdef ha0 hP0
    hm1 hν0 (exp_pos _).le (exp_pos _).le (exp_pos _).le (by positivity) (exp_pos _).le hL0 hS0
    hSg0 hAp0 (abs_nonneg _) (abs_nonneg _) hK0 hKh0
  have h3' : T ≤ clα₂M Mc a ν P Cq * Sg + clα₃M Mc P * |A| + clα₄M Mc P K * T +
      clβ₂ a ν P * (X0 / (ν * P * gw a 1)) + clγ₂M Mc a ν P lam * S := h3
  -- the absorption
  have hX : 0 ≤ X0 / (ν * P * gw a 1) := by positivity
  obtain ⟨-, hfin, -⟩ := strip_close_arithM hSg0 hT0 (abs_nonneg A) hS0 hX hκ0
    (clα₁_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) ha0 H.hν1 H.hν2 (by linarith)) (clα₂_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) ha0 H.hν1 H.hν2 (by linarith) hCq)
    (clα₃_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) P) (by norm_num : (0 : ℝ) ≤ 4) (clβ₂_nonneg ha0.le hν0.le hP0.le)
    (clγ₁_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) ha0 H.hν1 H.hν2 (by linarith)) (clγ₂_nonnegM (Mc := Mc) (hMcnn := H.Mc_nonneg) ha0 H.hν1 H.hν2 (by linarith))
    hR1 h2' h3' hα₁ hθ hα23
  intro η hη
  exact (hSgall η hη).trans hfin

end Close

end ThermoBlowup
