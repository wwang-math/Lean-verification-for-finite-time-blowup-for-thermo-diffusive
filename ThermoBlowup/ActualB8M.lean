import ThermoBlowup.ActualB8
import ThermoBlowup.DirectHypM
import ThermoBlowup.ActualB4M
import ThermoBlowup.ActualB5M
import ThermoBlowup.ActualB6M
import ThermoBlowup.ActualB7M
/-
Copyright (c) 2026. All rights reserved.

Theorem `directv4:thm:B` for the actual amplitude row, part 8: Steps 2–5 of Lemma
`directv4:lem:strip` for the actual `ς`.

In the inner variable (`stripS`, `stripS'`, coefficients `stripEps`, `stripP`, forcing `stripF`):
* `strip_s_ode`: `s'' = F̃ - ε̃s' + p̃s` (with the chain rule, on `ξ > 0`);
* `strip_p_closeM`: `|p̃ - q(1 - ϑ)| ≤ 5a²/P² + δ(2 + ϑ_max + δ)` on the strip ((H2));
* `strip_eps_le`: `|ε̃| ≤ 2a/P` for `0 ≤ ξ ≤ 2`;
* `strip_forcing_le`: `|F̃| ≤ (4aV + 162a²S)/P²` when `|v'| ≤ V`, `|v| ≤ S(1 + ξ)`;
* `actual_strip_endpointM`: Steps 3–4, `(directv4:eq:endpoint)` (`strip_endpoint_combined`);
* `actual_strip_variationM`: the consequences of Step 5 (`strip_sigma_bound`), with
  `R̃ = F̄ + (2a/P + p_close)Σ`.
-/

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

variable {Mc : ℝ}

section StripActual
variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}
/-- **`p̃` is close to `q(1 - ϑ)` on the strip** ((H2)):
`|p̃ - q(1 - ϑ)| ≤ 5a²/P² + δ(2 + (6 + |c₀| + Z) + δ)`, `δ = C_qa⁶(1 + Z)/P`. -/
lemma strip_p_closeM (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (hlam : |lam| ≤ a / 16)
    (hμ1 : μ ≤ 1) (hZP : Mc * log P + 2 ≤ P) {η : ℝ} (hη : η ∈ Icc (-(Mc * log P)) (Mc * log P)) :
    |stripP a ν lam μ E F P η - stripQ η| ≤ 5 * a ^ 2 / P ^ 2 +
      Cq * a ^ 6 / P * (1 + Mc * log P) *
        (2 + (6 + |innerC0| + Mc * log P) + Cq * a ^ 6 / P * (1 + Mc * log P)) := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha4 : 4 ≤ a := by linarith [H.ha]
  have ha0 : 0 < a := by linarith
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hlogP : 0 ≤ log P := Real.log_nonneg (by linarith)
  have hL1 : 1 < ν⁻¹ := by rw [lt_inv_comm₀ one_pos hν0, inv_one]; exact H.hν2
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  have hc := innerC0_bounds
  set Z := Mc * log P with hZ
  have hηa : |η| ≤ Z := abs_le.mpr ⟨hη.1, hη.2⟩
  set ξ := stripX P η with hξ
  have hξ0 : 0 ≤ ξ := xi_nonneg_of_cutM (by linarith [hPl]) H.hcut (by linarith)
  have hξ2 : ξ ≤ 2 := by
    rw [hξ]; unfold stripX
    have : (η - innerC0) / P ≤ 1 := by
      rw [div_le_one hP0]; linarith [hη.2, hc.1]
    linarith
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  -- the potential part
  have hV : |a * (ν⁻¹ - 1) * (a * ξ ^ 2 - 1) + ν⁻¹ * (lam - μ)| ≤ 5 * a ^ 2 := by
    have hL' : 0 ≤ ν⁻¹ - 1 := by linarith
    have hL'' : ν⁻¹ - 1 ≤ 1 := by linarith
    have h1 : |a * ξ ^ 2 - 1| ≤ 4 * a + 1 := by
      have hξ4 : ξ ^ 2 ≤ 4 := by nlinarith
      have k1 : a * ξ ^ 2 ≤ a * 4 := mul_le_mul_of_nonneg_left hξ4 ha0.le
      have k2 : 0 ≤ a * ξ ^ 2 := by positivity
      rw [abs_le]; constructor <;> linarith
    have h2 : |a * (ν⁻¹ - 1) * (a * ξ ^ 2 - 1)| ≤ a * (4 * a + 1) := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha0.le, abs_of_nonneg hL']
      have := mul_le_mul (mul_le_mul_of_nonneg_left hL'' ha0.le) h1 (abs_nonneg _) (by positivity)
      linarith
    have h3 : |ν⁻¹ * (lam - μ)| ≤ 2 * (a / 16 + 1) := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ ν⁻¹)]
      have : |lam - μ| ≤ a / 16 + 1 := (abs_sub _ _).trans (by rw [abs_of_nonneg hμ0]; linarith)
      exact mul_le_mul hL2 this (abs_nonneg _) (by norm_num)
    calc _ ≤ |a * (ν⁻¹ - 1) * (a * ξ ^ 2 - 1)| + |ν⁻¹ * (lam - μ)| := abs_add_le _ _
      _ ≤ a * (4 * a + 1) + 2 * (a / 16 + 1) := add_le_add h2 h3
      _ ≤ 5 * a ^ 2 := by nlinarith
  -- the reaction part
  have hH2 : |E ξ / (ν * P ^ 2) - innerQ η| + |f ξ - innerTheta η| ≤
      Cq * a ^ 6 / P * (1 + |η|) := H.hH2 η hηa
  set δ := Cq * a ^ 6 / P * (1 + Z) with hδ
  have hCq0 : 0 ≤ Cq * a ^ 6 / P * (1 + |η|) := le_trans (by positivity) hH2
  have hδη : Cq * a ^ 6 / P * (1 + |η|) ≤ δ := by
    have h0 : 0 ≤ Cq * a ^ 6 / P := by
      by_contra hneg; push Not at hneg
      have : Cq * a ^ 6 / P * (1 + |η|) < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
      linarith
    exact mul_le_mul_of_nonneg_left (by linarith) h0
  have hδ0 : 0 ≤ δ := le_trans hCq0 hδη
  set q₁ := E ξ / (ν * P ^ 2) with hq₁
  have hdq : |q₁ - innerQ η| ≤ δ := by
    have := abs_nonneg (f ξ - innerTheta η); linarith
  have hdf : |f ξ - innerTheta η| ≤ δ := by
    have := abs_nonneg (q₁ - innerQ η); linarith
  have hθb : innerTheta η ≤ 6 + |innerC0| + Z := by
    rcases le_total η 0 with h | h
    · have := two_add_innerTheta_le h; linarith
    · have := innerTheta_le_one h; have := abs_nonneg innerC0; linarith
  have hθ0 := innerTheta_pos η
  have hQ0 : 0 ≤ innerQ η := by unfold innerQ; positivity
  have hQ1 := innerQ_le_half η
  have hf0 := (H.henv ξ hξ0).1
  have hfb : f ξ ≤ innerTheta η + δ := by have := (abs_le.mp hdf).2; linarith
  have hreact : |q₁ * (1 - f ξ) - innerQ η * (1 - innerTheta η)| ≤
      δ * (2 + (6 + |innerC0| + Z) + δ) := by
    have e : q₁ * (1 - f ξ) - innerQ η * (1 - innerTheta η) =
        (q₁ - innerQ η) * (1 - f ξ) + innerQ η * (innerTheta η - f ξ) := by ring
    rw [e]
    have h1 : |(q₁ - innerQ η) * (1 - f ξ)| ≤ δ * (1 + (6 + |innerC0| + Z) + δ) := by
      rw [abs_mul]
      have : |1 - f ξ| ≤ 1 + (6 + |innerC0| + Z) + δ := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul hdq this (abs_nonneg _) hδ0
    have h2 : |innerQ η * (innerTheta η - f ξ)| ≤ δ := by
      rw [abs_mul, abs_of_nonneg hQ0, abs_sub_comm]
      have := mul_le_mul hQ1 hdf (abs_nonneg _) (by norm_num)
      linarith
    calc _ ≤ |(q₁ - innerQ η) * (1 - f ξ)| + |innerQ η * (innerTheta η - f ξ)| :=
          abs_add_le _ _
      _ ≤ δ * (1 + (6 + |innerC0| + Z) + δ) + δ := add_le_add h1 h2
      _ = δ * (2 + (6 + |innerC0| + Z) + δ) := by ring
  have e : stripP a ν lam μ E F P η - stripQ η =
      (a * (ν⁻¹ - 1) * (a * ξ ^ 2 - 1) + ν⁻¹ * (lam - μ)) / P ^ 2 +
        (q₁ * (1 - f ξ) - innerQ η * (1 - innerTheta η)) := by
    unfold stripP stripQ
    rw [← hξ, H.hF ξ hξ0, hq₁]
    field_simp
    ring
  rw [e]
  have hP2 : 0 < P ^ 2 := by positivity
  calc _ ≤ |(a * (ν⁻¹ - 1) * (a * ξ ^ 2 - 1) + ν⁻¹ * (lam - μ)) / P ^ 2| +
        |q₁ * (1 - f ξ) - innerQ η * (1 - innerTheta η)| := abs_add_le _ _
    _ ≤ 5 * a ^ 2 / P ^ 2 + δ * (2 + (6 + |innerC0| + Z) + δ) := by
        rw [abs_div, abs_of_pos hP2]
        exact add_le_add (div_le_div_of_nonneg_right hV hP2.le) hreact

/-- **Steps 3–4 of Lemma `directv4:lem:strip`, `(directv4:eq:endpoint)`, for the actual `ς`**:
with `η_h = 20`, `η₂ = η(2) = c₀ + P`, `c₁ = 1/40`, `c_h = 1/400`, `C_p = 13`:
`|s(Z)| + |s'(Z)| ≤ 31(e^{1/40}(|s(20)|e^{-(Z-20)/40} + |s(η₂)|e^{-(η₂-Z)/40}) + 400F̄) + 2F̄`. -/
theorem actual_strip_endpointM (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (hlam : |lam| ≤ a / 16)
    (hcond : ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1)) (hμ1 : μ ≤ 1)
    (hP5 : 5 * a ^ 2 ≤ 12 * P ^ 2) (hPa : 80 * a ≤ 3 * P) {Fb : ℝ} (hFb0 : 0 ≤ Fb)
    (hZ1 : 20 ≤ Mc * log P - 1) (hZ2 : Mc * log P + 1 ≤ innerC0 + P)
    (hF : ∀ η ∈ Icc 20 (innerC0 + P), |stripF a ν lam μ v v' P η| ≤ Fb) :
    |stripS ν u v P (Mc * log P)| + |stripS' ν u' v' P (Mc * log P)| ≤
      (5 + 2 * 13) * (exp (1 / 40) * (|stripS ν u v P 20| * exp (-(1 / 40) * (Mc * log P - 20)) +
        |stripS ν u v P (innerC0 + P)| * exp (-(1 / 40) * ((innerC0 + P) - Mc * log P))) +
          Fb / (1 / 400)) + 2 * Fb := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hc := innerC0_bounds
  -- the open set `ξ > 0`
  have hU : IsOpen (Ioi (innerC0 - P)) := isOpen_Ioi
  have hxU : ∀ η ∈ Ioi (innerC0 - P), 0 < stripX P η := fun η hη => by
    unfold stripX
    have : -1 < (η - innerC0) / P := by
      rw [lt_div_iff₀ hP0]; linarith [mem_Ioi.mp hη]
    linarith
  have hIU : Icc 20 (innerC0 + P) ⊆ Ioi (innerC0 - P) := fun η hη => by
    rw [mem_Ioi]; linarith [hη.1]
  have hb : ∀ η ∈ Icc 20 (innerC0 + P), 1 / 400 ≤ stripP a ν lam μ E F P η ∧
      stripP a ν lam μ E F P η ≤ 13 ∧ |stripEps a ν P η| ≤ 2 * a / P := fun η hη =>
    strip_p_boundsM (Mc := Mc) H hlam hcond hμ1 hP5 hη
  have hεsmall : 2 * a / P ≤ 3 / 40 := by
    rw [div_le_iff₀ hP0]; linarith
  exact strip_endpoint_combined (ς := stripS ν u v P) (ς' := stripS' ν u' v' P)
    (ε := stripEps a ν P) (p := stripP a ν lam μ E F P) (F := stripF a ν lam μ v v' P)
    (by norm_num : (0 : ℝ) ≤ 1 / 40) (by norm_num : (0 : ℝ) < 1 / 400) hFb0 hZ1 hZ2 hU hIU
    (fun η hη => strip_s_hasDerivAt R (hxU η hη))
    (fun η hη => strip_s_ode R hν0 hP0.ne' (hxU η hη))
    (fun η hη => (hb η hη).1) (fun η hη => (hb η hη).2.1)
    (fun η hη => by
      have h1 := (hb η hη).1
      have h2 := (hb η hη).2.2
      have : |stripEps a ν P η| * (1 / 40) ≤ 3 / 40 * (1 / 40) :=
        mul_le_mul_of_nonneg_right (h2.trans hεsmall) (by norm_num)
      nlinarith)
    (fun η hη => ((hb η hη).2.2.trans hεsmall).trans (by norm_num)) hF

/-- **The consequences of Step 5 of Lemma `directv4:lem:strip` for the actual `ς`**: with the
residual `r = s'' - q(1 - ϑ)s` bounded by `R̃ = F̄ + (2a/P + p_c)Σ` on the strip, where
`|p̃ - q(1 - ϑ)| ≤ p_c` and `|s| + |s'| ≤ Σ` there, and `A = Γ₁(20)`:
`|s| + |s'| ≤ 2|A| + K(1 + Z²)(R̃ + |s(Z)| + |s'(Z)|)` on the strip and
`|s(20)| ≤ |A| + K(R̃ + |s(Z)| + |s'(Z)|)`. -/
theorem actual_strip_variationM (R : RowODE a ν lam μ E F u u' v v') (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (ha : 0 ≤ a) (hP : 160801 ≤ P) {K : ℝ}
    (hK : ∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), 20 ≤ Z →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
      (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
      (∀ η ∈ Icc (-Z) Z, |ς η| + |ς' η| ≤
          2 * |ς 20 * fundY2' 20 - ς' 20 * fundY2 20| +
            K * (1 + Z ^ 2) * (Rt + |ς Z| + |ς' Z|)) ∧
      |ς 20| ≤ |ς 20 * fundY2' 20 - ς' 20 * fundY2 20| + K * (Rt + |ς Z| + |ς' Z|))
    {Fb pc Sg : ℝ} (hZ : 20 ≤ Mc * log P) (hcut : Mc * log P + 2 ≤ P / 2)
    (hF : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripF a ν lam μ v v' P η| ≤ Fb)
    (hpc : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P),
      |stripP a ν lam μ E F P η - stripQ η| ≤ pc)
    (hSg : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P),
      |stripS ν u v P η| + |stripS' ν u' v' P η| ≤ Sg) :
    (∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), |stripS ν u v P η| + |stripS' ν u' v' P η| ≤
      2 * |stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20| +
        K * (1 + (Mc * log P) ^ 2) * ((Fb + (2 * a / P + pc) * Sg) +
          |stripS ν u v P (Mc * log P)| + |stripS' ν u' v' P (Mc * log P)|)) ∧
    |stripS ν u v P 20| ≤ |stripS ν u v P 20 * fundY2' 20 - stripS' ν u' v' P 20 * fundY2 20| +
      K * ((Fb + (2 * a / P + pc) * Sg) + |stripS ν u v P (Mc * log P)| +
        |stripS' ν u' v' P (Mc * log P)|) := by
  have hν0 : 0 < ν := by linarith
  have hP0 : 0 < P := by linarith
  have hc := innerC0_bounds
  have hZP := hcut
  have hlogP : 0 ≤ log P := Real.log_nonneg (by linarith)
  have hx : ∀ η ∈ Icc (-(Mc * log P)) (Mc * log P), 0 < stripX P η ∧ stripX P η ≤ 2 := by
    intro η hη
    constructor
    · unfold stripX
      have : -1 < (η - innerC0) / P := by
        rw [lt_div_iff₀ hP0]; linarith [hη.1]
      linarith
    · unfold stripX
      have : (η - innerC0) / P ≤ 1 := by
        rw [div_le_one hP0]; linarith [hη.2]
      linarith
  refine hK (Mc * log P) (Fb + (2 * a / P + pc) * Sg) (stripS ν u v P) (stripS' ν u' v' P)
    (fun η => stripF a ν lam μ v v' P η - stripEps a ν P η * stripS' ν u' v' P η +
      (stripP a ν lam μ E F P η - stripQ η) * stripS ν u v P η) hZ
    (fun η hη => strip_s_hasDerivAt R (hx η hη).1)
    (fun η hη => (strip_s_ode R hν0 hP0.ne' (hx η hη).1).congr_deriv (by ring))
    (fun η hη => ?_)
  obtain ⟨hx0, hx2⟩ := hx η hη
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

end StripActual

end ThermoBlowup
