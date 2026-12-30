/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Theorem `rawprepv5:theorem` along the chart of the physical solution

"The actual cutoff raw dilation is prepared": the regional gradient results for the same actual
raw field `U = (u, v)` are combined into the prepared-norm bound for `g_s = D U^χ(s)/(P_sΔ_s)`,
`U^χ(s, x) = χ(λ(s)x)U(s, x)`.

* `rawprep_bridge`: the fixed-time passage from the raw field to its physical cutoff
  (`D U^χ = χ DU + (Dχ)U` on the annulus `Ξ ≤ x ≤ 2Ξ`, `U^χ = U` inside, `U^χ = 0` outside),
  feeding the abstract assembly `rawprep_assembly` (`RawPrepAssembly.lean`);
* `rawprep_regional`: the fixed-time regional form — from the conclusions of Corollary
  `coldgradv5:physical`, Lemma `coldgradv5:strip`, Theorems `hottempgradv5:theorem` and
  `hotfuelgradv5:theorem` and the hot value comparisons on the annulus to all conclusions of
  the theorem;
* `cut_scalar_facts`, `mem_stripSet_of_cuts`: the ordered logarithmic cuts;
* `rawprep_envelope`, `rawprep_final_poly`: the polynomial envelopes;
* `x2Norm_rpow_weight_le`: real powers of the polynomial weight;
* `chart_basic_facts`: scalar facts and differentiability along the chart;
* `rawprepv5_theorem_chart`: **the theorem** for the chart of an even nonnegative classical
  solution, with the cuts chosen in the order `K_c`, `K_h`, `K_g`, `K_out`, `K_p`, from
  `coldgradv5_physical_chart_tr`, `coldgradv5_strip_chart`, `hottempgradv5_chart`,
  `hotfuelgradv5_chart`, `hotfuel_chart_core` and `hot_potential_chart`.
-/
import ThermoBlowup.RawPrepAssembly
import ThermoBlowup.DynRawPrepAux
import ThermoBlowup.DynColdPhysicalTr

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

/-- **The fixed-time bridge for Theorem `rawprepv5:theorem`.** Let `Z = (Z_u, Z_v)` be the raw field
at one time and `χ` a physical cutoff with `|χ'| ≤ S`; put `Ξ = R/λ > 3`.  Suppose the regional
gradient bounds for `DZ` (cold interval `[0, ζ]`, strip and hot collar `(ζ, c]`, hot region
`(c, 2Ξ]`, fuel tail beyond `x_p`) and, on the annulus `[Ξ, 2Ξ]`, differentiability of `Z` and
the value bounds `|Z_u| ≤ MΔP^{−H−1}(1 + x)^{7/2}`, `|Z_v| ≤ MΔ(1 + x)^{5/2}`.  Then the dilation
`G = D(χ(λ·)Z)` of the cut-off field satisfies all the conclusions of `rawprep_assembly` with
`M` replaced by `(1 + 2RS)M`: `D U^χ = χ DU + (Dχ)U` on the annulus, `U^χ = U` inside and
`U^χ = 0` outside. -/
theorem rawprep_bridge (q : ℕ) :
    ∃ Cq : ℝ, 1 ≤ Cq ∧ ∀ {a P Δ μ ν M ζ c Ξ xp H Jsp R S lam : ℝ} {χ Zu Zv : ℝ → ℝ},
      1 ≤ a → 1 ≤ P → 0 < Δ → 0 < μ → 0 < ν → ν ≤ 1 → 1 ≤ M →
      0 ≤ ζ → ζ ≤ 1 → 1 ≤ c → c ≤ 3 → 0 ≤ H → 7 / 2 ≤ Jsp →
      IsPhysCutoff R χ → 0 < R → 0 ≤ S → (∀ X, |deriv χ X| ≤ S) → 0 < lam → Ξ = R / lam →
      3 < Ξ →
      (∀ x ∈ Icc 0 ζ, |Dyn.dilOp Zu x| ≤ M * P * Δ ∧ |Dyn.dilOp Zv x| ≤ M * P * Δ) →
      (∫ x in Icc 0 ζ, (Dyn.dilOp Zu x ^ 2 + Dyn.dilOp Zv x ^ 2) * gw a x) ≤ (M * √P * Δ) ^ 2 →
      (∫ x in Icc 0 ζ, |Dyn.dilOp Zu x| * gw (a / ν) x) ≤ M * μ * P * Δ →
      (∫ x in Icc 0 ζ, Dyn.dilOp Zu x ^ 2 * gw (a / ν) x) ≤ (M * √μ * P * Δ) ^ 2 →
      (∀ x ∈ Ioc ζ c, |Dyn.dilOp Zu x| ≤ M * P * Δ ∧ |Dyn.dilOp Zv x| ≤ M * P * Δ) →
      gw a ζ ≤ M / P → gw (a / ν) ζ ≤ M * μ →
      (∀ x ∈ Ioc c (2 * Ξ),
        |Dyn.dilOp Zu x| ≤ M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) ∧
        |Dyn.dilOp Zv x| ≤ M * Δ * (1 + x) ^ (5 / 2 : ℝ)) →
      0 ≤ xp →
      (∀ x, xp ≤ x → x ≤ 2 * Ξ →
        |Dyn.dilOp Zu x| ≤ M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ)) →
      (∀ x ∈ Icc Ξ (2 * Ξ), DifferentiableAt ℝ Zu x ∧ DifferentiableAt ℝ Zv x ∧
        |Zu x| ≤ M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) ∧
        |Zv x| ≤ M * Δ * (1 + x) ^ (5 / 2 : ℝ)) →
      Real.exp (-(a / 2)) ≤ M / P → Real.exp (-(a / (2 * ν))) ≤ μ →
      IntegrableOn (fun x => (Dyn.dilOp (fun z => χ (lam * z) * Zu z) x ^ 2 + Dyn.dilOp (fun z => χ (lam * z) * Zv z) x ^ 2) * gw a x) (Ioi 0) ∧
      IntegrableOn (fun x => |Dyn.dilOp (fun z => χ (lam * z) * Zu z) x| * gw (a / ν) x) (Ioi 0) ∧
      IntegrableOn (fun x => Dyn.dilOp (fun z => χ (lam * z) * Zu z) x ^ 2 * gw (a / ν) x) (Ioi 0) ∧
      IntegrableOn (fun x => ((Dyn.dilOp (fun z => χ (lam * z) * Zu z) x / (P * Δ)) ^ 2 + (Dyn.dilOp (fun z => χ (lam * z) * Zv z) x / (P * Δ)) ^ 2) * gw a x) (Ioi 0) ∧
      IntegrableOn (fun x => (((1 + x) ^ q * (Dyn.dilOp (fun z => χ (lam * z) * Zu z) x / (P * Δ))) ^ 2 +
        ((1 + x) ^ q * (Dyn.dilOp (fun z => χ (lam * z) * Zv z) x / (P * Δ))) ^ 2) * gw a x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (Dyn.dilOp (fun z => χ (lam * z) * Zu z) x ^ 2 + Dyn.dilOp (fun z => χ (lam * z) * Zv z) x ^ 2) * gw a x) ≤ Cq * ((1 + 2 * R * S) * M) ^ 2 * √P * Δ ∧
      (∀ x ∈ Icc (0 : ℝ) 3, |Dyn.dilOp (fun z => χ (lam * z) * Zu z) x| + |Dyn.dilOp (fun z => χ (lam * z) * Zv z) x| ≤ Cq * ((1 + 2 * R * S) * M) ^ 2 * P * Δ) ∧
      (∫ x in Ioi 0, |Dyn.dilOp (fun z => χ (lam * z) * Zu z) x| * gw (a / ν) x) ≤ Cq * ((1 + 2 * R * S) * M) ^ 2 * μ * P * Δ ∧
      √(∫ x in Ioi 0, Dyn.dilOp (fun z => χ (lam * z) * Zu z) x ^ 2 * gw (a / ν) x) ≤ Cq * ((1 + 2 * R * S) * M) ^ 2 * √μ * P * Δ ∧
      (∀ x, 0 ≤ x → |Dyn.dilOp (fun z => χ (lam * z) * Zu z) x / (P * Δ)| + |Dyn.dilOp (fun z => χ (lam * z) * Zv z) x / (P * Δ)| ≤ Cq * ((1 + 2 * R * S) * M) ^ 2 * (1 + x) ^ 4) ∧
      (∀ x, xp ≤ x → P ^ H * ((1 + x) ^ (-Jsp) * |Dyn.dilOp (fun z => χ (lam * z) * Zu z) x / (P * Δ)|) ≤ Cq * ((1 + 2 * R * S) * M) ^ 2) ∧
      √(∫ x in Ioi 0, ((Dyn.dilOp (fun z => χ (lam * z) * Zu z) x / (P * Δ)) ^ 2 + (Dyn.dilOp (fun z => χ (lam * z) * Zv z) x / (P * Δ)) ^ 2) * gw a x) ≤
        Cq * ((1 + 2 * R * S) * M) ^ 2 / √P ∧
      √(∫ x in Ioi 0, (((1 + x) ^ q * (Dyn.dilOp (fun z => χ (lam * z) * Zu z) x / (P * Δ))) ^ 2 +
        ((1 + x) ^ q * (Dyn.dilOp (fun z => χ (lam * z) * Zv z) x / (P * Δ))) ^ 2) * gw a x) ≤ Cq * ((1 + 2 * R * S) * M) ^ 2 / √P := by
  obtain ⟨Cq, hCq1, hasm⟩ := rawprep_assembly q
  refine ⟨Cq, hCq1, ?_⟩
  intro a P Δ μ ν M ζ c Ξ xp H Jsp R S lam χ Zu Zv ha hP hΔ hμ hν0 hν1 hM hζ0 hζ1 hc1 hc3 hH hJsp
    hχ hR hS hSχ hlam hΞ hΞ3 hcold hI1 hI2 hI3 hmid hgw1 hgw2 hfar hxp0 htail hann hexp1 hexp2
  have hP0 : 0 < P := by linarith
  have hM0 : 0 < M := by linarith
  have hK0 : 0 ≤ 2 * R * S := by positivity
  have hM' : 1 ≤ (1 + 2 * R * S) * M := by nlinarith
  have hMM : M ≤ (1 + 2 * R * S) * M := by nlinarith
  have elam : lam * Ξ = R := by rw [hΞ]; field_simp
  have elam2 : lam * (2 * Ξ) = 2 * R := by rw [hΞ]; field_simp
  -- inside the cutoff
  have hinner : ∀ x, 0 ≤ x → x < Ξ →
      Dyn.dilOp (fun z => χ (lam * z) * Zu z) x = Dyn.dilOp Zu x ∧
      Dyn.dilOp (fun z => χ (lam * z) * Zv z) x = Dyn.dilOp Zv x := by
    intro x hx0 hx
    have h1 : |lam * x| < R := by
      rw [abs_of_nonneg (by positivity)]
      have : lam * x < lam * Ξ := mul_lt_mul_of_pos_left hx hlam
      linarith
    exact ⟨dilOp_cut_inner hχ h1, dilOp_cut_inner hχ h1⟩
  -- the annulus
  have hann' : ∀ x, Ξ ≤ x → x ≤ 2 * Ξ →
      |Dyn.dilOp (fun z => χ (lam * z) * Zu z) x| ≤ |Dyn.dilOp Zu x| + 2 * R * S * |Zu x| ∧
      |Dyn.dilOp (fun z => χ (lam * z) * Zv z) x| ≤ |Dyn.dilOp Zv x| + 2 * R * S * |Zv x| := by
    intro x hx1 hx2
    obtain ⟨hdu, hdv, -, -⟩ := hann x ⟨hx1, hx2⟩
    have hx0 : 0 ≤ x := by linarith
    have h0 : 0 ≤ lam * x := by positivity
    have h2 : lam * x ≤ 2 * R := by
      have : lam * x ≤ lam * (2 * Ξ) := mul_le_mul_of_nonneg_left hx2 hlam.le
      linarith
    exact ⟨dilOp_cut_le hχ hSχ hdu h0 h2, dilOp_cut_le hχ hSχ hdv h0 h2⟩
  -- outside the cutoff
  have hout : ∀ x, 2 * Ξ < x →
      Dyn.dilOp (fun z => χ (lam * z) * Zu z) x = 0 ∧
      Dyn.dilOp (fun z => χ (lam * z) * Zv z) x = 0 := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have h1 : 2 * R < |lam * x| := by
      rw [abs_of_nonneg (by positivity)]
      have : lam * (2 * Ξ) < lam * x := mul_lt_mul_of_pos_left hx hlam
      linarith
    exact ⟨dilOp_cut_outer hχ h1, dilOp_cut_outer hχ h1⟩
  -- the fuel bound through the cutoff
  have hfu : ∀ x, 0 ≤ x → x ≤ 2 * Ξ →
      |Dyn.dilOp Zu x| ≤ M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) →
      |Dyn.dilOp (fun z => χ (lam * z) * Zu z) x| ≤
        (1 + 2 * R * S) * M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) := by
    intro x hx0 hx2 hD
    have hB0 : 0 ≤ M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) := by positivity
    rcases lt_or_ge x Ξ with hx | hx
    · rw [(hinner x hx0 hx).1]
      nlinarith
    · obtain ⟨-, -, hzu, -⟩ := hann x ⟨hx, hx2⟩
      have h1 := (hann' x hx hx2).1
      have h2 : 2 * R * S * |Zu x| ≤
          2 * R * S * (M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hzu hK0
      calc |Dyn.dilOp (fun z => χ (lam * z) * Zu z) x|
          ≤ |Dyn.dilOp Zu x| + 2 * R * S * |Zu x| := h1
        _ ≤ M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) +
            2 * R * S * (M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ)) := by linarith
        _ = (1 + 2 * R * S) * M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) := by ring
  have hfv : ∀ x, 0 ≤ x → x ≤ 2 * Ξ →
      |Dyn.dilOp Zv x| ≤ M * Δ * (1 + x) ^ (5 / 2 : ℝ) →
      |Dyn.dilOp (fun z => χ (lam * z) * Zv z) x| ≤
        (1 + 2 * R * S) * M * Δ * (1 + x) ^ (5 / 2 : ℝ) := by
    intro x hx0 hx2 hD
    have hB0 : 0 ≤ M * Δ * (1 + x) ^ (5 / 2 : ℝ) := by positivity
    rcases lt_or_ge x Ξ with hx | hx
    · rw [(hinner x hx0 hx).2]
      nlinarith
    · obtain ⟨-, -, -, hzv⟩ := hann x ⟨hx, hx2⟩
      have h1 := (hann' x hx hx2).2
      have h2 : 2 * R * S * |Zv x| ≤ 2 * R * S * (M * Δ * (1 + x) ^ (5 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hzv hK0
      calc |Dyn.dilOp (fun z => χ (lam * z) * Zv z) x|
          ≤ |Dyn.dilOp Zv x| + 2 * R * S * |Zv x| := h1
        _ ≤ M * Δ * (1 + x) ^ (5 / 2 : ℝ) + 2 * R * S * (M * Δ * (1 + x) ^ (5 / 2 : ℝ)) := by
            linarith
        _ = (1 + 2 * R * S) * M * Δ * (1 + x) ^ (5 / 2 : ℝ) := by ring
  have hPΔ : 0 ≤ P * Δ := by positivity
  have hup : M * P * Δ ≤ (1 + 2 * R * S) * M * P * Δ := by
    have := mul_le_mul_of_nonneg_right hMM hPΔ
    linarith
  have hmeas : ∀ g : ℝ → ℝ, Measurable (Dyn.dilOp g) := fun g =>
    (measurable_id.mul (measurable_deriv g)).neg
  refine hasm (a := a) (P := P) (Δ := Δ) (μ := μ) (ν := ν) (M := (1 + 2 * R * S) * M) (ζ := ζ)
    (c := c) (X := 2 * Ξ) (xp := xp) (H := H) (Jsp := Jsp)
    (Gu := Dyn.dilOp (fun z => χ (lam * z) * Zu z))
    (Gv := Dyn.dilOp (fun z => χ (lam * z) * Zv z))
    ha hP hΔ hμ hν0 hν1 hM' hζ0 hζ1 hc1 hc3 (by linarith) hH hJsp (hmeas _) (hmeas _)
    ?cold ?I1 ?I2 ?I3 ?mid ?g1 ?g2 ?far ?tail ?out ?e1 hexp2
  case cold =>
    intro x hx
    obtain ⟨h1, h2⟩ := hinner x hx.1 (by linarith [hx.2])
    obtain ⟨h3, h4⟩ := hcold x hx
    rw [h1, h2]
    exact ⟨h3.trans hup, h4.trans hup⟩
  case I1 =>
    have e : (∫ x in Icc 0 ζ, (Dyn.dilOp (fun z => χ (lam * z) * Zu z) x ^ 2 +
        Dyn.dilOp (fun z => χ (lam * z) * Zv z) x ^ 2) * gw a x) =
        ∫ x in Icc 0 ζ, (Dyn.dilOp Zu x ^ 2 + Dyn.dilOp Zv x ^ 2) * gw a x := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      obtain ⟨h1, h2⟩ := hinner x hx.1 (by linarith [hx.2])
      simp only [h1, h2]
    rw [e]
    refine hI1.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    have := mul_le_mul_of_nonneg_right hMM (by positivity : (0 : ℝ) ≤ √P * Δ)
    linarith
  case I2 =>
    have e : (∫ x in Icc 0 ζ, |Dyn.dilOp (fun z => χ (lam * z) * Zu z) x| * gw (a / ν) x) =
        ∫ x in Icc 0 ζ, |Dyn.dilOp Zu x| * gw (a / ν) x := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      obtain ⟨h1, -⟩ := hinner x hx.1 (by linarith [hx.2])
      simp only [h1]
    rw [e]
    refine hI2.trans ?_
    have := mul_le_mul_of_nonneg_right hMM (by positivity : (0 : ℝ) ≤ μ * P * Δ)
    linarith
  case I3 =>
    have e : (∫ x in Icc 0 ζ, Dyn.dilOp (fun z => χ (lam * z) * Zu z) x ^ 2 * gw (a / ν) x) =
        ∫ x in Icc 0 ζ, Dyn.dilOp Zu x ^ 2 * gw (a / ν) x := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      obtain ⟨h1, -⟩ := hinner x hx.1 (by linarith [hx.2])
      simp only [h1]
    rw [e]
    refine hI3.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    have := mul_le_mul_of_nonneg_right hMM (by positivity : (0 : ℝ) ≤ √μ * P * Δ)
    linarith
  case mid =>
    intro x hx
    obtain ⟨h1, h2⟩ := hinner x (by linarith [hx.1]) (by linarith [hx.2])
    obtain ⟨h3, h4⟩ := hmid x hx
    rw [h1, h2]
    exact ⟨h3.trans hup, h4.trans hup⟩
  case g1 =>
    exact hgw1.trans (div_le_div_of_nonneg_right hMM hP0.le)
  case g2 =>
    exact hgw2.trans (mul_le_mul_of_nonneg_right hMM hμ.le)
  case far =>
    intro x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    obtain ⟨h1, h2⟩ := hfar x hx
    exact ⟨hfu x hx0 hx.2 h1, hfv x hx0 hx.2 h2⟩
  case tail =>
    intro x hx1 hx2
    have hx0 : 0 ≤ x := by linarith
    exact ⟨hx0, hfu x hx0 hx2 (htail x hx1 hx2)⟩
  case out =>
    exact hout
  case e1 =>
    exact hexp1.trans (div_le_div_of_nonneg_right hMM hP0.le)


set_option maxHeartbeats 1600000 in
/-- **The fixed-time regional form of Theorem `rawprepv5:theorem`.** At one time, let `Z = (Z_u, Z_v)`
be the raw field, and suppose the conclusions of the four regional gradient results in the form in
which they are proved along the chart:

* the cold interval `[0, ζ]` (Corollary `coldgradv5:physical`): the weighted pointwise bounds
  `|DZ_u| ≤ n_c μPΔ/m_ν`, `|DZ_v| ≤ n_c Δ(1 + x²/m₁)` and the three integral bounds;
* the strip `(ζ, b_g]` (Lemma `coldgradv5:strip`): `|∂_x Z| ≤ n_s PΔ`;
* the hot temperature gradient (Theorem `hottempgradv5:theorem`): `|DZ_v| ≤ n_t Pδ` on the
  collar `[b_g, b_h + 2/a]` and `|DZ_v| ≤ n_t δ(1 + x)^{5/2}` on `[b_h + 2/a, 2Ξ]`;
* the hot fuel gradient (Theorem `hotfuelgradv5:theorem`):
  `|DZ_u| ≤ n_f δ²P^{−J_f−1}(x^{5/2} + (a/P)x^{7/2})` on `[b_g, 2Ξ]`;
* on the annulus `[Ξ, 2Ξ]`: the fuel comparison `|Z_u| ≤ \overline{𝓕}`, `E₀ ≥ P²/(50x²)`,
  `Q_B ≥ 0`, and the hot temperature value bounds,

with `δ = n_δΔ ≤ 1`, `Δ ≤ 1`, `J_f ≥ H`.  Then, for an envelope
`M ≥ 2a²n_c + 2n_s + 512 n_f n_δ² + n_t n_δ + (C_m + 2)n_δ + 50 C_* a n_δ² + 15a`, the dilation of
the cut-off field `D(χ(λ·)Z)` satisfies all the conclusions of `rawprep_bridge`.  This is the
proof of Theorem `rawprepv5:theorem` at a fixed time: `m₁^{-1} ≤ N(a)P` and `μ m_ν^{-1} ≤ N(a)`
on the cold interval, the strip and the collar have `|DU| ≤ N(a)PΔ`, the hot bounds are
polynomial, and on the annulus `|u| ≤ \overline{𝓕} ≤ N(a)δ²P^{−J_f−2}x²`,
`|v| ≤ N(a)δ(1 + x)^{1/2}`. -/
theorem rawprep_regional (q : ℕ) :
    ∃ Cq : ℝ, 1 ≤ Cq ∧
      ∀ {a P Δ μ ν M ζ bh bg xp Ξ H Jsp Jf R S lam nc ns nt nf nδ Cm Cst : ℝ}
        {χ Zu Zv E Q : ℝ → ℝ},
      50000 ≤ a → 1 ≤ P → a ≤ P → Real.exp (a / 2) ≤ P → P ≤ 4 * a * Real.exp (a / 2) →
      Real.exp (-(a / (2 * ν))) ≤ μ → μ ≤ 2 * a ^ 2 * Real.exp (-(a / (2 * ν))) →
      0 < Δ → Δ ≤ 1 → 1 / 2 ≤ ν → ν ≤ 1 →
      0 ≤ ζ → ζ ≤ 1 → a * (1 - ζ) ≤ 1 →
      1 ≤ bh → bh ≤ bg → bg ≤ bh + 2 / a → bg ≤ 2 → bg ≤ xp →
      0 ≤ H → H ≤ Jf → 7 / 2 ≤ Jsp →
      IsPhysCutoff R χ → 0 < R → 0 ≤ S → (∀ X, |deriv χ X| ≤ S) → 0 < lam → Ξ = R / lam →
      4 ≤ Ξ →
      0 ≤ nc → 0 ≤ ns → 0 ≤ nt → 0 ≤ nf → 0 ≤ nδ → 0 ≤ Cm → 0 ≤ Cst →
      2 * a ^ 2 * nc + 2 * ns + 512 * (nf * nδ ^ 2) + nt * nδ + (Cm + 2) * nδ +
        50 * Cst * a * nδ ^ 2 + 15 * a ≤ M →
      (∀ x ∈ Icc 0 ζ, |Dyn.dilOp Zu x| ≤ nc * μ * P * Δ / gwNu a ν x ∧
        |Dyn.dilOp Zv x| ≤ nc * Δ * (1 + x ^ 2 / gw a x)) →
      √(∫ x in Icc 0 ζ, (Dyn.dilOp Zu x ^ 2 + Dyn.dilOp Zv x ^ 2) * gw a x) ≤ nc * √P * Δ →
      (∫ x in Icc 0 ζ, gwNu a ν x * |Dyn.dilOp Zu x|) ≤ nc * μ * P * Δ →
      √(∫ x in Icc 0 ζ, Dyn.dilOp Zu x ^ 2 * gwNu a ν x) ≤ nc * √μ * P * Δ →
      (∀ x ∈ Ioc ζ bg, |deriv Zu x| + |deriv Zv x| ≤ ns * P * Δ) →
      (∀ x ∈ Icc bg (bh + 2 / a), |Dyn.dilOp Zv x| ≤ nt * P * (nδ * Δ)) →
      (∀ x ∈ Icc (bh + 2 / a) (2 * Ξ),
        |Dyn.dilOp Zv x| ≤ nt * (nδ * Δ) * (1 + x) ^ (5 / 2 : ℝ)) →
      (∀ x ∈ Icc bg (2 * Ξ), |Dyn.dilOp Zu x| ≤ nf * (nδ * Δ) ^ 2 * P ^ (-Jf - 1) *
        (x ^ (5 / 2 : ℝ) + a / P * x ^ (7 / 2 : ℝ))) →
      (∀ x ∈ Icc Ξ (2 * Ξ), DifferentiableAt ℝ Zu x ∧ DifferentiableAt ℝ Zv x ∧
        |Zu x| ≤ Cst * a * (nδ * Δ) ^ 2 * P ^ (-Jf) / (E x * Real.exp (Q x)) * √(bh / x) ∧
        0 ≤ Q x ∧ 1 / 50 * P ^ 2 / x ^ 2 ≤ E x ∧
        -(Cm * (nδ * Δ) * √(x / bh)) ≤ Zv x ∧ Zv x ≤ nδ * Δ * (2 - √(bh / x))) →
      IntegrableOn (fun x => (Dyn.dilOp (fun z => χ (lam * z) * Zu z) x ^ 2 + Dyn.dilOp (fun z => χ (lam * z) * Zv z) x ^ 2) * gw a x) (Ioi 0) ∧
      IntegrableOn (fun x => |Dyn.dilOp (fun z => χ (lam * z) * Zu z) x| * gw (a / ν) x) (Ioi 0) ∧
      IntegrableOn (fun x => Dyn.dilOp (fun z => χ (lam * z) * Zu z) x ^ 2 * gw (a / ν) x) (Ioi 0) ∧
      IntegrableOn (fun x => ((Dyn.dilOp (fun z => χ (lam * z) * Zu z) x / (P * Δ)) ^ 2 + (Dyn.dilOp (fun z => χ (lam * z) * Zv z) x / (P * Δ)) ^ 2) * gw a x) (Ioi 0) ∧
      IntegrableOn (fun x => (((1 + x) ^ q * (Dyn.dilOp (fun z => χ (lam * z) * Zu z) x / (P * Δ))) ^ 2 +
        ((1 + x) ^ q * (Dyn.dilOp (fun z => χ (lam * z) * Zv z) x / (P * Δ))) ^ 2) * gw a x) (Ioi 0) ∧
      √(∫ x in Ioi 0, (Dyn.dilOp (fun z => χ (lam * z) * Zu z) x ^ 2 + Dyn.dilOp (fun z => χ (lam * z) * Zv z) x ^ 2) * gw a x) ≤ Cq * ((1 + 2 * R * S) * M) ^ 2 * √P * Δ ∧
      (∀ x ∈ Icc (0 : ℝ) 3, |Dyn.dilOp (fun z => χ (lam * z) * Zu z) x| + |Dyn.dilOp (fun z => χ (lam * z) * Zv z) x| ≤ Cq * ((1 + 2 * R * S) * M) ^ 2 * P * Δ) ∧
      (∫ x in Ioi 0, |Dyn.dilOp (fun z => χ (lam * z) * Zu z) x| * gw (a / ν) x) ≤ Cq * ((1 + 2 * R * S) * M) ^ 2 * μ * P * Δ ∧
      √(∫ x in Ioi 0, Dyn.dilOp (fun z => χ (lam * z) * Zu z) x ^ 2 * gw (a / ν) x) ≤ Cq * ((1 + 2 * R * S) * M) ^ 2 * √μ * P * Δ ∧
      (∀ x, 0 ≤ x → |Dyn.dilOp (fun z => χ (lam * z) * Zu z) x / (P * Δ)| + |Dyn.dilOp (fun z => χ (lam * z) * Zv z) x / (P * Δ)| ≤ Cq * ((1 + 2 * R * S) * M) ^ 2 * (1 + x) ^ 4) ∧
      (∀ x, xp ≤ x → P ^ H * ((1 + x) ^ (-Jsp) * |Dyn.dilOp (fun z => χ (lam * z) * Zu z) x / (P * Δ)|) ≤ Cq * ((1 + 2 * R * S) * M) ^ 2) ∧
      √(∫ x in Ioi 0, ((Dyn.dilOp (fun z => χ (lam * z) * Zu z) x / (P * Δ)) ^ 2 + (Dyn.dilOp (fun z => χ (lam * z) * Zv z) x / (P * Δ)) ^ 2) * gw a x) ≤
        Cq * ((1 + 2 * R * S) * M) ^ 2 / √P ∧
      √(∫ x in Ioi 0, (((1 + x) ^ q * (Dyn.dilOp (fun z => χ (lam * z) * Zu z) x / (P * Δ))) ^ 2 +
        ((1 + x) ^ q * (Dyn.dilOp (fun z => χ (lam * z) * Zv z) x / (P * Δ))) ^ 2) * gw a x) ≤ Cq * ((1 + 2 * R * S) * M) ^ 2 / √P := by
  obtain ⟨Cq, hCq1, hbr⟩ := rawprep_bridge q
  refine ⟨Cq, hCq1, ?_⟩
  intro a P Δ μ ν M ζ bh bg xp Ξ H Jsp Jf R S lam nc ns nt nf nδ Cm Cst χ Zu Zv E Q
    ha hP haP hexpP hPhi hμlo hμhi hΔ hΔ1 hν1 hν2 hζ0 hζ1 hζa hbh hbhg hbgc hbg2 hbgp hH hHJ hJsp
    hχ hR hS hSχ hlam hΞ hΞ4 hnc hns hnt hnf hnδ hCm hCst hM hcold hI1 hI2 hI3 hstrip htn htf hfu
    hann
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hP0 : 0 < P := by linarith
  have hν0 : 0 < ν := by linarith
  have hμ0 : 0 < μ := lt_of_lt_of_le (Real.exp_pos _) hμlo
  have t1 : 0 ≤ 2 * a ^ 2 * nc := by positivity
  have t2 : 0 ≤ 2 * ns := by positivity
  have t3 : 0 ≤ nf * nδ ^ 2 := by positivity
  have t4 : 0 ≤ nt * nδ := by positivity
  have t5 : 0 ≤ (Cm + 2) * nδ := by positivity
  have t6 : 0 ≤ 50 * Cst * a * nδ ^ 2 := by positivity
  have hM15 : 15 * a ≤ M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hMnc : 2 * a ^ 2 * nc ≤ M := by linarith
  have hMns : 2 * ns ≤ M := by linarith
  have hMnf : 512 * (nf * nδ ^ 2) ≤ M := by linarith
  have hMnt : nt * nδ ≤ M := by linarith
  have hMcm : (Cm + 2) * nδ ≤ M := by linarith
  have hMcs : 50 * Cst * a * nδ ^ 2 ≤ M := by linarith
  have hnca : nc ≤ a ^ 2 * nc := le_mul_of_one_le_left hnc (one_le_pow₀ ha1)
  have hnc2 : 2 * nc ≤ M := by linarith
  have hncM : nc ≤ M := by linarith
  have hc1 : 1 ≤ bh + 2 / a := by
    have : 0 ≤ 2 / a := by positivity
    linarith
  have hc3 : bh + 2 / a ≤ 3 := by
    have : 2 / a ≤ 1 := by rw [div_le_one ha0]; linarith
    linarith
  have hΞ3 : 3 < Ξ := by linarith
  have hPΔ : 0 ≤ P * Δ := by positivity
  have hδ2 : (nδ * Δ) ^ 2 ≤ nδ ^ 2 * Δ := by
    have h1 : Δ ^ 2 ≤ Δ := by
      have := mul_le_mul_of_nonneg_left hΔ1 hΔ.le
      rw [pow_two]; linarith
    have h := mul_le_mul_of_nonneg_left h1 (sq_nonneg nδ)
    calc (nδ * Δ) ^ 2 = nδ ^ 2 * Δ ^ 2 := by ring
      _ ≤ nδ ^ 2 * Δ := h
  have hxsq : ∀ x ∈ Icc (0 : ℝ) ζ, x ^ 2 ≤ 1 := by
    intro x hx
    have : x ≤ 1 := hx.2.trans hζ1
    exact pow_le_one₀ hx.1 this
  -- weights on the cold interval
  have hgν : ∀ x ∈ Icc (0 : ℝ) ζ, Real.exp (-(a / (2 * ν))) ≤ gwNu a ν x := by
    intro x hx
    unfold gwNu
    apply Real.exp_le_exp.mpr
    have hx1 := hxsq x hx
    have h0 : 0 ≤ a / ν := by positivity
    have h1 : a / ν * x ^ 2 ≤ a / ν := mul_le_of_le_one_right h0 hx1
    have e : a / (2 * ν) = a / ν / 2 := by field_simp
    rw [e]; linarith
  have hg1 : ∀ x ∈ Icc (0 : ℝ) ζ, Real.exp (-(a / 2)) ≤ gw a x := by
    intro x hx
    unfold gw
    apply Real.exp_le_exp.mpr
    have hx1 := hxsq x hx
    have h1 : a * x ^ 2 ≤ a := mul_le_of_le_one_right ha0.le hx1
    linarith
  -- the cold interval
  have hcold' : ∀ x ∈ Icc 0 ζ, |Dyn.dilOp Zu x| ≤ M * P * Δ ∧ |Dyn.dilOp Zv x| ≤ M * P * Δ := by
    intro x hx
    obtain ⟨h1, h2⟩ := hcold x hx
    have hg := hgν x hx
    have he0 : 0 < Real.exp (-(a / (2 * ν))) := Real.exp_pos _
    constructor
    · have hnum : 0 ≤ nc * μ * P * Δ := by positivity
      have h3 : nc * μ * P * Δ / gwNu a ν x ≤ nc * μ * P * Δ / Real.exp (-(a / (2 * ν))) :=
        div_le_div_of_nonneg_left hnum he0 hg
      have h4 : nc * μ * P * Δ / Real.exp (-(a / (2 * ν))) ≤ 2 * a ^ 2 * nc * P * Δ := by
        rw [div_le_iff₀ he0]
        have : nc * P * Δ * μ ≤ nc * P * Δ * (2 * a ^ 2 * Real.exp (-(a / (2 * ν)))) :=
          mul_le_mul_of_nonneg_left hμhi (by positivity)
        linarith
      have h5 : 2 * a ^ 2 * nc * P * Δ ≤ M * P * Δ := by
        have := mul_le_mul_of_nonneg_right hMnc hPΔ
        linarith
      linarith
    · have hg' := hg1 x hx
      have hgp : 0 < gw a x := gw_pos _ _
      have hx1 := hxsq x hx
      have h3 : x ^ 2 / gw a x ≤ P := by
        rw [div_le_iff₀ hgp]
        have h4 : 1 ≤ P * gw a x := by
          have e : Real.exp (a / 2) * Real.exp (-(a / 2)) = 1 := by
            rw [← Real.exp_add]; simp
          calc (1 : ℝ) = Real.exp (a / 2) * Real.exp (-(a / 2)) := e.symm
            _ ≤ P * gw a x := mul_le_mul hexpP hg' (Real.exp_pos _).le hP0.le
        linarith
      have h5 : nc * Δ * (1 + x ^ 2 / gw a x) ≤ nc * Δ * (2 * P) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      have h6 : nc * Δ * (2 * P) ≤ M * P * Δ := by
        have := mul_le_mul_of_nonneg_right hnc2 hPΔ
        linarith
      linarith
  have hI1' : (∫ x in Icc 0 ζ, (Dyn.dilOp Zu x ^ 2 + Dyn.dilOp Zv x ^ 2) * gw a x) ≤
      (M * √P * Δ) ^ 2 := by
    have h := (Real.sqrt_le_iff.mp hI1).2
    refine h.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    have := mul_le_mul_of_nonneg_right hncM (by positivity : (0 : ℝ) ≤ √P * Δ)
    linarith
  have hI2' : (∫ x in Icc 0 ζ, |Dyn.dilOp Zu x| * gw (a / ν) x) ≤ M * μ * P * Δ := by
    have e : (∫ x in Icc 0 ζ, |Dyn.dilOp Zu x| * gw (a / ν) x) =
        ∫ x in Icc 0 ζ, gwNu a ν x * |Dyn.dilOp Zu x| :=
      setIntegral_congr_fun measurableSet_Icc fun x _ => mul_comm _ _
    rw [e]
    refine hI2.trans ?_
    have := mul_le_mul_of_nonneg_right hncM (by positivity : (0 : ℝ) ≤ μ * P * Δ)
    linarith
  have hI3' : (∫ x in Icc 0 ζ, Dyn.dilOp Zu x ^ 2 * gw (a / ν) x) ≤ (M * √μ * P * Δ) ^ 2 := by
    have hI3a : √(∫ x in Icc 0 ζ, Dyn.dilOp Zu x ^ 2 * gw (a / ν) x) ≤ nc * √μ * P * Δ := hI3
    have h := (Real.sqrt_le_iff.mp hI3a).2
    refine h.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    have := mul_le_mul_of_nonneg_right hncM (by positivity : (0 : ℝ) ≤ √μ * P * Δ)
    linarith
  -- the hot fuel gradient in polynomial form
  have hfuel : ∀ x, bg ≤ x → x ≤ 2 * Ξ →
      |Dyn.dilOp Zu x| ≤ 2 * (nf * nδ ^ 2) * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) := by
    intro x hx1 hx2
    have hx0 : 0 ≤ x := by linarith
    have h1 := hfu x ⟨hx1, hx2⟩
    have hPJ : P ^ (-Jf - 1) ≤ P ^ (-H - 1) :=
      Real.rpow_le_rpow_of_exponent_le hP (by linarith)
    have hPJ0 : 0 ≤ P ^ (-Jf - 1) := Real.rpow_nonneg hP0.le _
    have hx52 : x ^ (5 / 2 : ℝ) ≤ (1 + x) ^ (7 / 2 : ℝ) :=
      (Real.rpow_le_rpow hx0 (by linarith) (by norm_num)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have hx72 : x ^ (7 / 2 : ℝ) ≤ (1 + x) ^ (7 / 2 : ℝ) :=
      Real.rpow_le_rpow hx0 (by linarith) (by norm_num)
    have hx72' : 0 ≤ x ^ (7 / 2 : ℝ) := Real.rpow_nonneg hx0 _
    have hx52' : 0 ≤ x ^ (5 / 2 : ℝ) := Real.rpow_nonneg hx0 _
    have haP1 : a / P ≤ 1 := by rw [div_le_one hP0]; exact haP
    have haP0 : 0 ≤ a / P := by positivity
    have hsum : x ^ (5 / 2 : ℝ) + a / P * x ^ (7 / 2 : ℝ) ≤ 2 * (1 + x) ^ (7 / 2 : ℝ) := by
      have : a / P * x ^ (7 / 2 : ℝ) ≤ 1 * x ^ (7 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right haP1 hx72'
      linarith
    have hsum0 : 0 ≤ x ^ (5 / 2 : ℝ) + a / P * x ^ (7 / 2 : ℝ) := by positivity
    calc |Dyn.dilOp Zu x|
        ≤ nf * (nδ * Δ) ^ 2 * P ^ (-Jf - 1) * (x ^ (5 / 2 : ℝ) + a / P * x ^ (7 / 2 : ℝ)) := h1
      _ ≤ nf * (nδ ^ 2 * Δ) * P ^ (-H - 1) * (2 * (1 + x) ^ (7 / 2 : ℝ)) := by
          apply mul_le_mul _ hsum hsum0 (by positivity)
          apply mul_le_mul _ hPJ hPJ0 (by positivity)
          exact mul_le_mul_of_nonneg_left hδ2 hnf
      _ = 2 * (nf * nδ ^ 2) * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) := by ring
  have hfuelM : ∀ x, bg ≤ x → x ≤ 2 * Ξ →
      |Dyn.dilOp Zu x| ≤ M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) := by
    intro x hx1 hx2
    have hx0 : 0 ≤ x := by linarith
    have h := hfuel x hx1 hx2
    have hB : 0 ≤ Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) := by positivity
    have h2 : 2 * (nf * nδ ^ 2) ≤ M := by linarith
    have := mul_le_mul_of_nonneg_right h2 hB
    linarith
  -- the strip and the hot collar
  have hmid' : ∀ x ∈ Ioc ζ (bh + 2 / a),
      |Dyn.dilOp Zu x| ≤ M * P * Δ ∧ |Dyn.dilOp Zv x| ≤ M * P * Δ := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    rcases le_or_gt x bg with hxg | hxg
    · have h1 := hstrip x ⟨hx.1, hxg⟩
      have hx2 : x ≤ 2 := hxg.trans hbg2
      have hu : |Dyn.dilOp Zu x| ≤ 2 * |deriv Zu x| := by
        unfold Dyn.dilOp
        rw [abs_neg, abs_mul, abs_of_nonneg hx0]
        exact mul_le_mul_of_nonneg_right hx2 (abs_nonneg _)
      have hv : |Dyn.dilOp Zv x| ≤ 2 * |deriv Zv x| := by
        unfold Dyn.dilOp
        rw [abs_neg, abs_mul, abs_of_nonneg hx0]
        exact mul_le_mul_of_nonneg_right hx2 (abs_nonneg _)
      have h2 : 2 * (ns * P * Δ) ≤ M * P * Δ := by
        have := mul_le_mul_of_nonneg_right hMns hPΔ
        linarith
      constructor
      · linarith [abs_nonneg (deriv Zv x)]
      · linarith [abs_nonneg (deriv Zu x)]
    · have hx3 : x ≤ 3 := hx.2.trans hc3
      have hx2Ξ : x ≤ 2 * Ξ := by linarith
      constructor
      · have h := hfuel x hxg.le hx2Ξ
        have hp1 : P ^ (-H - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by linarith)
        have hp0 : 0 ≤ P ^ (-H - 1) := Real.rpow_nonneg hP0.le _
        have hx4 : (1 + x) ^ (7 / 2 : ℝ) ≤ 256 := by
          have h1 := rpow_le_pow_four (y := 1 + x) (θ := 7 / 2) (by linarith) (by norm_num)
          have h2 : (1 + x) ^ 4 ≤ 4 ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
          norm_num at h2
          linarith
        have hx40 : 0 ≤ (1 + x) ^ (7 / 2 : ℝ) := by positivity
        have h3 : 2 * (nf * nδ ^ 2) * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) ≤
            2 * (nf * nδ ^ 2) * Δ * 1 * 256 := by
          apply mul_le_mul _ hx4 hx40 (by positivity)
          exact mul_le_mul_of_nonneg_left hp1 (by positivity)
        have h4 : 2 * (nf * nδ ^ 2) * Δ * 1 * 256 ≤ M * P * Δ := by
          have h5 := mul_le_mul_of_nonneg_right hMnf hΔ.le
          have h6 : M * Δ ≤ M * P * Δ := by
            have h7 : M * 1 ≤ M * P := mul_le_mul_of_nonneg_left hP hM0.le
            have := mul_le_mul_of_nonneg_right h7 hΔ.le
            linarith
          linarith
        linarith
      · have h := htn x ⟨hxg.le, hx.2⟩
        have h2 : nt * P * (nδ * Δ) ≤ M * P * Δ := by
          have := mul_le_mul_of_nonneg_right hMnt hPΔ
          linarith
        linarith
  -- the end-point weights
  have hem : Real.exp (-(a / 2)) ≤ 4 * a / P := by
    rw [le_div_iff₀ hP0]
    have e : Real.exp (-(a / 2)) * Real.exp (a / 2) = 1 := by rw [← Real.exp_add]; simp
    have h4 := mul_le_mul_of_nonneg_left hPhi (Real.exp_pos (-(a / 2))).le
    have e2 : Real.exp (-(a / 2)) * (4 * a * Real.exp (a / 2)) = 4 * a := by
      rw [show Real.exp (-(a / 2)) * (4 * a * Real.exp (a / 2)) =
        4 * a * (Real.exp (-(a / 2)) * Real.exp (a / 2)) by ring, e, mul_one]
    linarith
  have hexp1 : Real.exp (-(a / 2)) ≤ M / P :=
    hem.trans (div_le_div_of_nonneg_right (by linarith) hP0.le)
  have hgw1 : gw a ζ ≤ M / P := by
    have h1 : gw a ζ ≤ Real.exp 1 * Real.exp (-(a / 2)) := by
      unfold gw
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h2 : a * ζ ^ 2 ≥ a - 2 := by
        linarith [mul_nonneg ha0.le (sq_nonneg (1 - ζ)), hζa]
      linarith
    have he3 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have h5 : Real.exp 1 * Real.exp (-(a / 2)) ≤ 3 * (4 * a / P) :=
      mul_le_mul he3 hem (Real.exp_pos _).le (by norm_num)
    have h6 : 3 * (4 * a / P) ≤ M / P := by
      rw [show 3 * (4 * a / P) = 12 * a / P by ring]
      exact div_le_div_of_nonneg_right (by linarith) hP0.le
    linarith
  have hgw2 : gw (a / ν) ζ ≤ M * μ := by
    have h1 : gw (a / ν) ζ ≤ Real.exp 2 * Real.exp (-(a / (2 * ν))) := by
      unfold gw
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have haν : 0 ≤ a / ν := by positivity
      have h3 : a / ν ≤ 2 * a := by
        rw [div_le_iff₀ hν0]
        have := mul_le_mul_of_nonneg_left hν1 (by positivity : (0 : ℝ) ≤ 2 * a)
        linarith
      have h4 : 0 ≤ 1 - ζ := by linarith
      have h2 : a / ν * (1 - ζ) ≤ 2 := by
        have := mul_le_mul_of_nonneg_right h3 h4
        linarith
      have h5 : a / ν * ζ ^ 2 ≥ a / ν - 2 * (a / ν * (1 - ζ)) := by
        linarith [mul_nonneg haν (sq_nonneg (1 - ζ))]
      have e : a / (2 * ν) = a / ν / 2 := by field_simp
      rw [e]; linarith
    calc gw (a / ν) ζ ≤ Real.exp 2 * Real.exp (-(a / (2 * ν))) := h1
      _ ≤ 8 * μ := mul_le_mul exp_two_le_eight hμlo (Real.exp_pos _).le (by norm_num)
      _ ≤ M * μ := mul_le_mul_of_nonneg_right (by linarith) hμ0.le
  -- the hot region
  have hfar' : ∀ x ∈ Ioc (bh + 2 / a) (2 * Ξ),
      |Dyn.dilOp Zu x| ≤ M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) ∧
      |Dyn.dilOp Zv x| ≤ M * Δ * (1 + x) ^ (5 / 2 : ℝ) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith [hx.1]
    refine ⟨hfuelM x (by linarith [hx.1]) hx.2, ?_⟩
    have h := htf x ⟨hx.1.le, hx.2⟩
    have hB : 0 ≤ Δ * (1 + x) ^ (5 / 2 : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_right hMnt hB
    linarith
  have htail' : ∀ x, xp ≤ x → x ≤ 2 * Ξ →
      |Dyn.dilOp Zu x| ≤ M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) :=
    fun x h1 h2 => hfuelM x (hbgp.trans h1) h2
  -- the annulus
  have hann' : ∀ x ∈ Icc Ξ (2 * Ξ), DifferentiableAt ℝ Zu x ∧ DifferentiableAt ℝ Zv x ∧
      |Zu x| ≤ M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) ∧
      |Zv x| ≤ M * Δ * (1 + x) ^ (5 / 2 : ℝ) := by
    intro x hx
    obtain ⟨hdu, hdv, hzu, hQ, hE, hvlo, hvhi⟩ := hann x hx
    have hx4 : 4 ≤ x := hΞ4.trans hx.1
    have hx0 : 0 < x := by linarith
    have hbx : bh ≤ x := by linarith
    have hbh0 : 0 < bh := by linarith
    have h1x : (0 : ℝ) ≤ 1 + x := by linarith
    refine ⟨hdu, hdv, ?_, ?_⟩
    · have hE0 : 0 < 1 / 50 * P ^ 2 / x ^ 2 := by positivity
      have hEpos : 0 < E x := lt_of_lt_of_le hE0 hE
      have hexpQ : 1 ≤ Real.exp (Q x) := Real.one_le_exp hQ
      have hden : 1 / 50 * P ^ 2 / x ^ 2 ≤ E x * Real.exp (Q x) := by
        calc 1 / 50 * P ^ 2 / x ^ 2 ≤ E x := hE
          _ = E x * 1 := (mul_one _).symm
          _ ≤ E x * Real.exp (Q x) := mul_le_mul_of_nonneg_left hexpQ hEpos.le
      have hsq1 : √(bh / x) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hx0).mpr hbx)
      have hnum0 : 0 ≤ Cst * a * (nδ * Δ) ^ 2 * P ^ (-Jf) := by positivity
      have h1 : Cst * a * (nδ * Δ) ^ 2 * P ^ (-Jf) / (E x * Real.exp (Q x)) ≤
          Cst * a * (nδ * Δ) ^ 2 * P ^ (-Jf) / (1 / 50 * P ^ 2 / x ^ 2) :=
        div_le_div_of_nonneg_left hnum0 hE0 hden
      have h1' : 0 ≤ Cst * a * (nδ * Δ) ^ 2 * P ^ (-Jf) / (E x * Real.exp (Q x)) := by
        positivity
      have hPJ : P ^ (-Jf) / P ^ 2 ≤ P ^ (-H - 1) := by
        have e1 : P ^ (-Jf) = P ^ (-Jf - 1) * P := by
          have := Real.rpow_add hP0 (-Jf - 1) 1
          rw [Real.rpow_one] at this
          rw [← this]; congr 1; ring
        rw [e1, div_le_iff₀ (by positivity)]
        have h2 : P ^ (-Jf - 1) ≤ P ^ (-H - 1) :=
          Real.rpow_le_rpow_of_exponent_le hP (by linarith)
        have h3 : 0 ≤ P ^ (-H - 1) := Real.rpow_nonneg hP0.le _
        have h4 : P ≤ P ^ 2 := by
          have := mul_le_mul_of_nonneg_left hP hP0.le
          rw [pow_two]; linarith
        calc P ^ (-Jf - 1) * P ≤ P ^ (-H - 1) * P := mul_le_mul_of_nonneg_right h2 hP0.le
          _ ≤ P ^ (-H - 1) * P ^ 2 := mul_le_mul_of_nonneg_left h4 h3
      have hx2 : x ^ 2 ≤ (1 + x) ^ (7 / 2 : ℝ) := by
        have h1 : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx0.le (by linarith) 2
        have h2 : (1 + x) ^ (2 : ℝ) ≤ (1 + x) ^ (7 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        rw [Real.rpow_two] at h2
        linarith
      calc |Zu x|
          ≤ Cst * a * (nδ * Δ) ^ 2 * P ^ (-Jf) / (E x * Real.exp (Q x)) * √(bh / x) := hzu
        _ ≤ Cst * a * (nδ * Δ) ^ 2 * P ^ (-Jf) / (E x * Real.exp (Q x)) * 1 :=
            mul_le_mul_of_nonneg_left hsq1 h1'
        _ ≤ Cst * a * (nδ * Δ) ^ 2 * P ^ (-Jf) / (1 / 50 * P ^ 2 / x ^ 2) := by
            rw [mul_one]; exact h1
        _ = 50 * Cst * a * (nδ * Δ) ^ 2 * (P ^ (-Jf) / P ^ 2) * x ^ 2 := by
            field_simp
        _ ≤ 50 * Cst * a * (nδ ^ 2 * Δ) * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) := by
            apply mul_le_mul _ hx2 (by positivity) (by positivity)
            apply mul_le_mul _ hPJ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hδ2 (by positivity)
        _ = (50 * Cst * a * nδ ^ 2) * (Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ)) := by ring
        _ ≤ M * (Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hMcs (by positivity)
        _ = M * Δ * P ^ (-H - 1) * (1 + x) ^ (7 / 2 : ℝ) := by ring
    · have hsx : √(x / bh) ≤ 1 + x := by
        have h1 : x / bh ≤ x := div_le_self hx0.le hbh
        have h2 : √(x / bh) ≤ √x := Real.sqrt_le_sqrt h1
        have h3 : √x ≤ 1 + x := by
          rw [Real.sqrt_le_iff]
          exact ⟨by linarith, by linarith [sq_nonneg x]⟩
        linarith
      have h52 : 1 + x ≤ (1 + x) ^ (5 / 2 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le (x := 1 + x) (by linarith)
          (show (1 : ℝ) ≤ 5 / 2 by norm_num)
        rwa [Real.rpow_one] at this
      have hδ0 : 0 ≤ nδ * Δ := by positivity
      have hsq0 : 0 ≤ √(bh / x) := Real.sqrt_nonneg _
      have hup : Zv x ≤ 2 * (nδ * Δ) := by linarith [mul_nonneg hδ0 hsq0]
      have hlo : -(Cm * (nδ * Δ) * (1 + x)) ≤ Zv x := by
        have := mul_le_mul_of_nonneg_left hsx (by positivity : 0 ≤ Cm * (nδ * Δ))
        linarith
      have habs : |Zv x| ≤ (Cm + 2) * (nδ * Δ) * (1 + x) := by
        rw [abs_le]
        constructor
        · linarith [mul_nonneg hδ0 h1x]
        · linarith [mul_nonneg (mul_nonneg hCm hδ0) h1x, mul_nonneg hδ0 hx0.le]
      calc |Zv x| ≤ (Cm + 2) * (nδ * Δ) * (1 + x) := habs
        _ ≤ (Cm + 2) * (nδ * Δ) * (1 + x) ^ (5 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left h52 (by positivity)
        _ = (Cm + 2) * nδ * (Δ * (1 + x) ^ (5 / 2 : ℝ)) := by ring
        _ ≤ M * (Δ * (1 + x) ^ (5 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hMcm (by positivity)
        _ = M * Δ * (1 + x) ^ (5 / 2 : ℝ) := by ring
  exact hbr (a := a) (P := P) (Δ := Δ) (μ := μ) (ν := ν) (M := M) (ζ := ζ) (c := bh + 2 / a)
    (Ξ := Ξ) (xp := xp) (H := H) (Jsp := Jsp) (R := R) (S := S) (lam := lam) (χ := χ)
    (Zu := Zu) (Zv := Zv)
    ha1 hP hΔ hμ0 hν0 hν2 hM1 hζ0 hζ1 hc1 hc3 hH hJsp hχ hR hS hSχ hlam hΞ hΞ3
    hcold' hI1' hI2' hI3' hmid' hgw1 hgw2 hfar' (by linarith) htail' hann' hexp1 hμlo


/-! ### Scalar facts about the logarithmic cuts -/

/-- The cuts `x(k) = 1 + (k log P − c₀)/P` for `P ≥ a⁴/384`, `log P ≤ a`: the cold cut is within
`1/a` of `1`, the hot gradient cut within `2/a` of the hot cut and below `2`; and `a ≤ P`. -/
lemma cut_scalar_facts {a P Kc Kh Kg : ℝ} (ha : 50000 ≤ a) (hP4 : a ^ 4 / 384 ≤ P)
    (hlogP : Real.log P ≤ a) (hlog0 : 0 ≤ Real.log P) (hKc0 : 0 ≤ Kc)
    (hKca : 768 * (Kc + 1) ≤ a) (hKh0 : 0 ≤ Kh) (hKhg : Kh ≤ Kg) (hKga : 192 * Kg ≤ a) :
    a * (1 - cutPoint (-Kc) P) ≤ 1 ∧ cutPoint Kg P ≤ cutPoint Kh P + 2 / a ∧
      cutPoint Kg P ≤ 2 ∧ a ≤ P := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have ha2 : (2500000000 : ℝ) ≤ a ^ 2 := by nlinarith
  have ha4 : 2500000000 * a ^ 2 ≤ a ^ 4 := by
    have := mul_le_mul_of_nonneg_right ha2 (sq_nonneg a)
    calc 2500000000 * a ^ 2 ≤ a ^ 2 * a ^ 2 := this
      _ = a ^ 4 := by ring
  have ha34 : a ^ 3 ≤ a ^ 4 := by
    have := mul_le_mul_of_nonneg_left ha1 (by positivity : (0 : ℝ) ≤ a ^ 3)
    calc a ^ 3 = a ^ 3 * 1 := by ring
      _ ≤ a ^ 3 * a := this
      _ = a ^ 4 := by ring
  have ha12 : a ≤ a ^ 2 := by nlinarith
  have hP0 : 0 < P := by nlinarith
  obtain ⟨hc1, hc2⟩ := innerC0_bounds
  have hKg0 : 0 ≤ Kg := by linarith
  refine ⟨?_, ?_, ?_, by linarith⟩
  · have e1 : 1 - cutPoint (-Kc) P = (Kc * Real.log P + innerC0) / P := by
      unfold cutPoint; ring
    rw [e1, ← mul_div_assoc, div_le_one hP0]
    have h1 : Kc * Real.log P ≤ Kc * a := mul_le_mul_of_nonneg_left hlogP hKc0
    have h2 : (Kc + 1) * a ≤ a / 768 * a := mul_le_mul_of_nonneg_right (by linarith) ha0.le
    have h3 : Kc * Real.log P + innerC0 ≤ a ^ 2 / 768 := by linarith
    have h4 : a * (Kc * Real.log P + innerC0) ≤ a * (a ^ 2 / 768) :=
      mul_le_mul_of_nonneg_left h3 ha0.le
    have h5 : (0 : ℝ) ≤ a ^ 4 := by positivity
    linarith
  · have e2 : cutPoint Kg P - cutPoint Kh P = (Kg - Kh) * Real.log P / P := by
      unfold cutPoint; ring
    have h6 : (Kg - Kh) * Real.log P ≤ Kg * Real.log P :=
      mul_le_mul_of_nonneg_right (by linarith) hlog0
    have h7 : Kg * Real.log P ≤ Kg * a := mul_le_mul_of_nonneg_left hlogP hKg0
    have h8 : (Kg - Kh) * Real.log P / P ≤ 2 / a := by
      rw [div_le_div_iff₀ hP0 ha0]
      have h9 : (Kg - Kh) * Real.log P * a ≤ Kg * a * a :=
        mul_le_mul_of_nonneg_right (by linarith) ha0.le
      have h10 : Kg * a * a ≤ a / 192 * a * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ha0.le) ha0.le
      linarith
    linarith
  · have h11 : (Kg * Real.log P - innerC0) / P ≤ 1 := by
      rw [div_le_one hP0]
      have h12 : Kg * Real.log P ≤ Kg * a := mul_le_mul_of_nonneg_left hlogP hKg0
      have h13 : Kg * a ≤ a / 192 * a := mul_le_mul_of_nonneg_right (by linarith) ha0.le
      linarith
    unfold cutPoint
    linarith

/-- A point between the cuts `x(−k₁)` and `x(k₂)` lies in the logarithmic strip `I_M` for
`M ≥ k₁, k₂`. -/
lemma mem_stripSet_of_cuts {P k₁ k₂ M x : ℝ} (hP : 1 ≤ P) (hx0 : 0 ≤ x)
    (h1 : cutPoint (-k₁) P ≤ x) (h2 : x ≤ cutPoint k₂ P) (hk1 : k₁ ≤ M) (hk2 : k₂ ≤ M) :
    x ∈ stripSet P M := by
  have hP0 : 0 < P := by linarith
  have hL : 0 ≤ Real.log P := Real.log_nonneg hP
  unfold cutPoint at h1 h2
  have h1' : ((-k₁) * Real.log P - innerC0) / P ≤ x - 1 := by linarith
  have h2' : x - 1 ≤ (k₂ * Real.log P - innerC0) / P := by linarith
  rw [div_le_iff₀ hP0] at h1'
  rw [le_div_iff₀ hP0] at h2'
  have h3 : k₁ * Real.log P ≤ M * Real.log P := mul_le_mul_of_nonneg_right hk1 hL
  have h4 : k₂ * Real.log P ≤ M * Real.log P := mul_le_mul_of_nonneg_right hk2 hL
  refine ⟨hx0, abs_le.mpr ⟨?_, ?_⟩⟩
  · unfold Dyn.etaCoord; linarith
  · unfold Dyn.etaCoord; linarith

/-! ### Polynomial envelopes -/

/-- One positive polynomial dominating the regional envelopes of `rawprep_regional`. -/
lemma rawprep_envelope (Nc Ns Nt Nf Nδ : PosPoly) {Cm Cst : ℝ} (hCm : 0 ≤ Cm) (hCst : 0 ≤ Cst) :
    ∃ Mp : PosPoly, ∀ a : ℝ, 1 ≤ a →
      2 * a ^ 2 * Nc.eval a + 2 * Ns.eval a + 512 * (Nf.eval a * Nδ.eval a ^ 2) +
        Nt.eval a * Nδ.eval a + (Cm + 2) * Nδ.eval a + 50 * Cst * a * Nδ.eval a ^ 2 +
        15 * a ≤ Mp.eval a := by
  obtain ⟨N1, h1⟩ := posPoly_scale_le 2 (by norm_num) 2 Nc
  obtain ⟨N2, h2⟩ := posPoly_scale_le 2 (by norm_num) 0 Ns
  obtain ⟨Nδ2, hδ2⟩ := posPoly_mul_le Nδ Nδ
  obtain ⟨Nf2, hf2⟩ := posPoly_mul_le Nf Nδ2
  obtain ⟨N3, h3⟩ := posPoly_scale_le 512 (by norm_num) 0 Nf2
  obtain ⟨N4, h4⟩ := posPoly_mul_le Nt Nδ
  obtain ⟨N5, h5⟩ := posPoly_scale_le (Cm + 2) (by linarith) 0 Nδ
  obtain ⟨N6, h6⟩ := posPoly_scale_le (50 * Cst) (by positivity) 1 Nδ2
  obtain ⟨N7, h7⟩ := exists_posPoly_ge 15 1
  obtain ⟨S1, g1⟩ := posPoly_sum_le N1 N2
  obtain ⟨S2, g2⟩ := posPoly_sum_le S1 N3
  obtain ⟨S3, g3⟩ := posPoly_sum_le S2 N4
  obtain ⟨S4, g4⟩ := posPoly_sum_le S3 N5
  obtain ⟨S5, g5⟩ := posPoly_sum_le S4 N6
  obtain ⟨S6, g6⟩ := posPoly_sum_le S5 N7
  refine ⟨S6, fun a ha => ?_⟩
  have ha0 : 0 ≤ a := by linarith
  have e1 := h1 a ha
  have e2 := h2 a ha
  have eδ := hδ2 a ha
  have ef := hf2 a ha
  have e3 := h3 a ha
  have e4 := h4 a ha
  have e5 := h5 a ha
  have e6 := h6 a ha
  have e7 := h7 a ha0
  rw [pow_zero] at e2 e3 e5
  rw [pow_one] at e6 e7
  have hNf0 := Nf.eval_nonneg ha0
  have t3 : 512 * (Nf.eval a * Nδ.eval a ^ 2) ≤ N3.eval a := by
    have : Nf.eval a * Nδ.eval a ^ 2 ≤ Nf.eval a * Nδ2.eval a := by
      apply mul_le_mul_of_nonneg_left _ hNf0
      rw [pow_two]; exact eδ
    linarith
  have t6 : 50 * Cst * a * Nδ.eval a ^ 2 ≤ N6.eval a := by
    have : 50 * Cst * a * Nδ.eval a ^ 2 ≤ 50 * Cst * a * Nδ2.eval a := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [pow_two]; exact eδ
    linarith
  have q1 := g1 a ha
  have q2 := g2 a ha
  have q3 := g3 a ha
  have q4 := g4 a ha
  have q5 := g5 a ha
  have q6 := g6 a ha
  linarith

/-- `C·M(a)² ≤ N(a)` for a suitable positive polynomial `N`. -/
lemma rawprep_final_poly (Mp : PosPoly) (C : ℝ) (hC : 0 ≤ C) :
    ∃ N : PosPoly, ∀ a : ℝ, 1 ≤ a → C * Mp.eval a ^ 2 ≤ N.eval a := by
  obtain ⟨M2, h2⟩ := posPoly_mul_le Mp Mp
  obtain ⟨N, hN⟩ := posPoly_scale_le C hC 0 M2
  refine ⟨N, fun a ha => ?_⟩
  have e1 := h2 a ha
  have e2 := hN a ha
  rw [pow_zero] at e2
  have : C * Mp.eval a ^ 2 ≤ C * M2.eval a := by
    apply mul_le_mul_of_nonneg_left _ hC
    rw [pow_two]; exact e1
  linarith

/-! ### Real powers of the polynomial weight -/

/-- A real power `(1 + x)^r` below a natural power `(1 + x)^q`: integrability and monotonicity of
the weighted common norm. -/
lemma x2Norm_rpow_weight_le {a : ℝ} {gu gv : ℝ → ℝ} (hgu : Measurable gu) (hgv : Measurable gv)
    {r : ℝ} {q : ℕ} (hrq : r ≤ q)
    (hint : IntegrableOn (fun x => (((1 + x) ^ q * gu x) ^ 2 + ((1 + x) ^ q * gv x) ^ 2) *
      gw a x) (Ioi 0)) :
    IntegrableOn (fun x => (((1 + x) ^ r * gu x) ^ 2 + ((1 + x) ^ r * gv x) ^ 2) * gw a x)
        (Ioi 0) ∧
      x2Norm a (fun x => (1 + x) ^ r * gu x) (fun x => (1 + x) ^ r * gv x) ≤
        x2Norm a (fun x => (1 + x) ^ q * gu x) (fun x => (1 + x) ^ q * gv x) := by
  have hpt : ∀ x ∈ Ioi (0 : ℝ),
      (((1 + x) ^ r * gu x) ^ 2 + ((1 + x) ^ r * gv x) ^ 2) * gw a x ≤
        (((1 + x) ^ q * gu x) ^ 2 + ((1 + x) ^ q * gv x) ^ 2) * gw a x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have h1 : (1 + x) ^ r ≤ (1 + x) ^ q := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 1 + x) (by linarith) hrq
      rwa [Real.rpow_natCast] at this
    have h0 : 0 ≤ (1 + x) ^ r := Real.rpow_nonneg (by linarith) _
    have hsq : ((1 + x) ^ r) ^ 2 ≤ ((1 + x) ^ q) ^ 2 := pow_le_pow_left₀ h0 h1 2
    apply mul_le_mul_of_nonneg_right _ (gw_pos _ _).le
    calc ((1 + x) ^ r * gu x) ^ 2 + ((1 + x) ^ r * gv x) ^ 2
        = ((1 + x) ^ r) ^ 2 * gu x ^ 2 + ((1 + x) ^ r) ^ 2 * gv x ^ 2 := by ring
      _ ≤ ((1 + x) ^ q) ^ 2 * gu x ^ 2 + ((1 + x) ^ q) ^ 2 * gv x ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
      _ = ((1 + x) ^ q * gu x) ^ 2 + ((1 + x) ^ q * gv x) ^ 2 := by ring
  have hmeas : Measurable
      (fun x : ℝ => (((1 + x) ^ r * gu x) ^ 2 + ((1 + x) ^ r * gv x) ^ 2) * gw a x) := by
    have hw : Measurable (fun x : ℝ => (1 + x) ^ r) :=
      (measurable_const.add measurable_id).pow_const r
    have hg : Measurable (fun x : ℝ => gw a x) := by unfold gw; fun_prop
    exact (((hw.mul hgu).pow_const 2).add ((hw.mul hgv).pow_const 2)).mul hg
  have hnn : ∀ x ∈ Ioi (0 : ℝ),
      0 ≤ (((1 + x) ^ r * gu x) ^ 2 + ((1 + x) ^ r * gv x) ^ 2) * gw a x :=
    fun x _ => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos _ _).le
  have hint' : IntegrableOn
      (fun x => (((1 + x) ^ r * gu x) ^ 2 + ((1 + x) ^ r * gv x) ^ 2) * gw a x) (Ioi 0) := by
    refine Integrable.mono' hint hmeas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun x hx => ?_
    rw [Real.norm_of_nonneg (hnn x hx)]
    exact hpt x hx
  refine ⟨hint', ?_⟩
  unfold x2Norm
  apply Real.sqrt_le_sqrt
  exact setIntegral_mono_on hint' hint measurableSet_Ioi hpt

/-! ### Basic facts along the chart -/

set_option maxHeartbeats 1600000 in
/-- **Basic facts along the chart.** For a chart trajectory of an even nonnegative classical
solution satisfying the gauge `(H1)`, with `β(s₀)` large: at every time the cold profile facts
`ColdGradFacts` hold, `0 < Δ ≤ 1`, `N_δ(a)Δ ≤ 1`, `0 < λ ≤ R/4`, `a ≥ D`, the reference profile is
differentiable, and after the initial time the raw perturbations are differentiable in `x`. -/
theorem chart_basic_facts {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nδ : PosPoly) {R : ℝ} (hR : 0 < R) {Kc : ℝ} (hKc : 21 ≤ Kc) (D : ℝ) :
    ∃ (CH βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁,
          ColdGradFacts canonK canonK' ν Kc CH (y.β s) ∧
          0 < deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ∧
          deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1 ∧
          Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1 ∧
          0 < (y.state s).lam ρ ∧ (y.state s).lam ρ ≤ R / 4 ∧
          D ≤ refA ν (y.β s) ∧
          (∀ x, DifferentiableAt ℝ (fun z => Dyn.profF ν (y.β s) z) x ∧
            DifferentiableAt ℝ (fun z => profW ν (y.β s) z) x) ∧
          (s₀ < s → ∀ x, DifferentiableAt ℝ ((y.state s).rawZu ν ρ F) x ∧
            DifferentiableAt ℝ ((y.state s).rawZv ν ρ T) x) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hKp : 0 < Kplus := by linarith
  obtain ⟨CH, -, hfacts⟩ := cold_grad_facts canonColdFamily
  obtain ⟨βF, hF⟩ := hfacts Kc hKc
  obtain ⟨βS, hS⟩ := steady_profile_family canonColdFamily
  obtain ⟨βB, hβB1, hBB⟩ := chartB_ge_seven hρ hKp
  obtain ⟨β5, hβ5, h5⟩ := posPoly_prod_small (PosPoly.const 1 one_pos) M₀ 0 1 (by norm_num)
    (κ := pExp ρ - 1) (η := 1) (by linarith) (by norm_num)
  obtain ⟨β6, hβ6, h6⟩ := posPoly_prod_small Nδ M₀ 0 1 (by norm_num)
    (κ := pExp ρ - 1) (η := 1) (by linarith) (by norm_num)
  obtain ⟨β7, hβ7, h7⟩ := posPoly_prod_small Ng M₀ 0 1 (by norm_num)
    (κ := pExp ρ - 1) (η := 1) (by linarith) (by norm_num)
  obtain ⟨βstar, hβstar⟩ : ∃ b : ℝ, b = |βF| + |βS| + |βB| + |β5| + |β6| + |β7| + |Real.exp D| + |Real.log (R / 4)| + 5 := ⟨_, rfl⟩
  have hs_F : βF ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βF), abs_nonneg (βF), abs_nonneg (βS), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (Real.exp D), abs_nonneg (Real.log (R / 4))]
  have hs_S : βS ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βS), abs_nonneg (βF), abs_nonneg (βS), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (Real.exp D), abs_nonneg (Real.log (R / 4))]
  have hs_B : βB ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βB), abs_nonneg (βF), abs_nonneg (βS), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (Real.exp D), abs_nonneg (Real.log (R / 4))]
  have hs_5 : β5 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (β5), abs_nonneg (βF), abs_nonneg (βS), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (Real.exp D), abs_nonneg (Real.log (R / 4))]
  have hs_6 : β6 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (β6), abs_nonneg (βF), abs_nonneg (βS), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (Real.exp D), abs_nonneg (Real.log (R / 4))]
  have hs_7 : β7 ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (β7), abs_nonneg (βF), abs_nonneg (βS), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (Real.exp D), abs_nonneg (Real.log (R / 4))]
  have hs_D : Real.exp D ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (Real.exp D), abs_nonneg (βF), abs_nonneg (βS), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (Real.exp D), abs_nonneg (Real.log (R / 4))]
  have hs_R : Real.log (R / 4) ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (Real.log (R / 4)), abs_nonneg (βF), abs_nonneg (βS), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (Real.exp D), abs_nonneg (Real.log (R / 4))]
  have hs_five : (5 : ℝ) ≤ βstar := by
    rw [hβstar]; linarith [abs_nonneg (βF), abs_nonneg (βS), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (Real.exp D), abs_nonneg (Real.log (R / 4))]
  have hs_Rabs : |Real.log (R / 4)| ≤ βstar := by
    rw [hβstar]; linarith [abs_nonneg (βF), abs_nonneg (βS), abs_nonneg (βB), abs_nonneg (β5), abs_nonneg (β6), abs_nonneg (β7), abs_nonneg (Real.exp D)]
  refine ⟨CH, βstar, by linarith, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβs₀ hctx hH1 s hs
  have hH : ∀ s ∈ Icc s₀ s₁,
      Kminus / 2 ≤ y.K s ∧ y.K s ≤ Kplus ∧ 0 ≤ (y.state s).speedE ν ρ ∧
      (y.state s).speedE ν ρ ≤ Ng.eval (refA ν (y.β s)) * (y.β s) ^ (-pExp ρ) ∧
      |(y.state s).b| + |y.h s| + |y.cVel ν s| ≤
        Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
    fun s hs => hH1 s hs
  have hβ₀pos : 0 < y.β s₀ := by linarith
  have hmono := beta_mono hctx hβ₀pos (fun s hs => (hH s hs).2.2.1)
  have hβs : βstar ≤ y.β s := hβs₀.trans (hmono s hs)
  obtain ⟨hK1, hK2, he0, he1, hbhc⟩ := hH s hs
  have Fc := hF (y.β s) (hs_F.trans hβs) ν hνI
  have ha50 : (50000 : ℝ) ≤ refA ν (y.β s) := Fc.cf.ha
  have ha1 : (1 : ℝ) ≤ refA ν (y.β s) := by linarith
  have ha0 : (0 : ℝ) < refA ν (y.β s) := by linarith
  have halog : refA ν (y.β s) ≤ 3 * Real.log (y.β s) := Fc.cf.halog
  have hloga : Real.log (y.β s) ≤ refA ν (y.β s) := Fc.cf.hloga
  have hb5 : (5 : ℝ) ≤ y.β s := hs_five.trans hβs
  have hb0 : 0 < y.β s := by linarith
  have hexp : (y.β s) ^ (1 - pExp ρ) = (y.β s) ^ (-(pExp ρ - 1)) := by congr 1; ring
  have hr0 : 0 < (y.β s) ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hb0 _
  have hΔdef : deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) =
      M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ) := rfl
  have hΔpos : 0 < deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) := by
    rw [hΔdef]; exact mul_pos (M₀.eval_pos ha0.le) hr0
  have hΔ1 : deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1 := by
    have h := h5 (y.β s) (hs_5.trans hβs) _ ha1 halog
    rw [pow_zero, PosPoly.eval_const] at h
    rw [hΔdef, hexp]; linarith
  have hδ1 : Nδ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1 := by
    have h := h6 (y.β s) (hs_6.trans hβs) _ ha1 halog
    rw [pow_zero] at h
    rw [hΔdef, hexp]; linarith
  have hσ1 : Ng.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) ≤ 1 := by
    have h := h7 (y.β s) (hs_7.trans hβs) _ ha1 halog
    rw [pow_zero] at h
    rw [hΔdef, hexp]; linarith
  have hK0 : 0 < y.K s := by linarith
  have hlog6 : (10 : ℝ) ^ 6 ≤ Real.log (y.β s) := Fc.cf.hlogβ
  have hlog1 : 1 ≤ Real.log (y.β s) := by
    have : (1 : ℝ) ≤ 10 ^ 6 := by norm_num
    linarith
  have hh1 : |y.h s| ≤ 1 := by
    linarith [abs_nonneg (y.state s).b, abs_nonneg (y.cVel ν s)]
  have hB7 : 7 * y.β s * Real.log (y.β s) ≤ chartB ρ (y.β s) (y.K s) :=
    hBB (y.β s) (hs_B.trans hβs) (y.K s) hK0 hK2
  obtain ⟨hhl, hhu⟩ := abs_le.mp hh1
  have hW4 : calW (y.β s) ≤ 4 * Real.log (y.β s) := by
    unfold calW
    have : Real.log (Real.log (y.β s)) ≤ Real.log (y.β s) :=
      Real.log_le_log (by linarith) (Real.log_le_self hb0.le)
    linarith
  have hexpo : (calW (y.β s) - chartB ρ (y.β s) (y.K s)) / 2 + y.h s ≤ Real.log (R / 4) := by
    have h1 : -(y.β s) ≤ Real.log (R / 4) := by
      have := neg_abs_le (Real.log (R / 4))
      linarith [hs_Rabs.trans hβs]
    have h2 : y.β s ≤ y.β s * Real.log (y.β s) := le_mul_of_one_le_right hb0.le hlog1
    have h3 : 5 * Real.log (y.β s) ≤ y.β s * Real.log (y.β s) :=
      mul_le_mul_of_nonneg_right hb5 (by linarith)
    linarith
  have hlam0 : 0 < (y.state s).lam ρ := Real.exp_pos _
  have hlam : (y.state s).lam ρ ≤ R / 4 := by
    have := Real.exp_le_exp.mpr hexpo
    rw [Real.exp_log (by positivity)] at this
    exact this
  have hDa : D ≤ refA ν (y.β s) := by
    have := Real.log_le_log (Real.exp_pos D) (hs_D.trans hβs)
    rw [Real.log_exp] at this
    linarith
  have hSP := hS (y.β s) (hs_S.trans hβs) ν hνI
  have hprof : ∀ x, DifferentiableAt ℝ (fun z => Dyn.profF ν (y.β s) z) x ∧
      DifferentiableAt ℝ (fun z => profW ν (y.β s) z) x :=
    fun x => ⟨(steady_even hSP hν0 x).1.differentiableAt,
      (steady_even hSP hν0 x).2.2.1.differentiableAt⟩
  refine ⟨Fc, hΔpos, hΔ1, hδ1, hlam0, hlam, hDa, hprof, ?_⟩
  intro hs0 x
  have hτ0 : 0 < y.τ s := tau_pos hctx s ⟨hs0, hs.2⟩
  have hτ : y.τ s ∈ Ioo 0 τmax := ⟨hτ0, (hctx.τ_mem s hs).2⟩
  have hT2 : Differentiable ℝ (T (y.τ s)) :=
    (hctx.sol.contDiffSpace_T _ hτ).differentiable (by norm_num)
  have hF2 : Differentiable ℝ (F (y.τ s)) :=
    (hctx.sol.contDiffSpace_F _ hτ).differentiable (by norm_num)
  have hlin : DifferentiableAt ℝ (fun z : ℝ => (y.state s).lam ρ * z) x :=
    differentiableAt_id.const_mul _
  have h1 : DifferentiableAt ℝ
      (fun z => (y.state s).q * (T (y.τ s) ((y.state s).lam ρ * z) - (y.state s).Theta ρ)) x :=
    (((hT2 _).comp x hlin).sub_const _).const_mul _
  have h3 : DifferentiableAt ℝ
      (fun z => (y.state s).q * ν * F (y.τ s) ((y.state s).lam ρ * z)) x :=
    ((hF2 _).comp x hlin).const_mul _
  exact ⟨h3.sub (hprof x).1, (h1.sub (hprof x).2).add_const _⟩

/-! ### The theorem along the chart -/

set_option maxHeartbeats 6400000 in
/-- **Theorem `rawprepv5:theorem` ("The actual cutoff raw dilation is prepared") for the chart of
the physical solution.** Fix `H ≥ 6`, `J_sp ≥ 4` and a hot fuel suppression order `J_f ≥ H`.
Let `(F, T)` be an even nonnegative classical solution and `y` a chart trajectory of it on
`[s₀, s₁]` (`ChartCtx`) satisfying the gauge `(H1)`.  Choose the cuts in the order
`K_c ≥ K_{c,0}`, `K_h ≥ 20(J_f + 2p + 4) + 7`, `K_g > K_h`, `K_out > max(K_c, K_g)`, `K_p ≥ K_g`.
Assume

* the initialized cold depth comparison: the cold fuel cap `0 ≤ f + u ≤ C_fβ` on `[0, x(−K_c)]`
  and the cold initial data (`|v(s₀)| ≤ N(a₀)Δ₀(1 + d)`, `m_ν|u_x(s₀)| ≤ N(a₀)μ₀P₀Δ₀`,
  `m₁|v_x(s₀)| ≤ N(a₀)Δ₀`);
* the wider reaction strip `I_{K_out}`: `|U| ≤ N(a)Δ`, and `|∂_x U(s₀)| ≤ N(a₀)P₀Δ₀`;
* the hot value comparisons through physical radius `4R`: `(hottempv5:bounds)` and the fuel
  comparison `0 ≤ f + u ≤ \overline{𝓕}` on `[b_h, 4Ξ]`;
* the initial derivative hypotheses of the hot temperature and fuel gradient theorems.

Let `χ` be a physical cutoff (`IsPhysCutoff R χ`), `U^χ(s, x) = χ(λ(s)x)U(s, x)` and
`g_s = D U^χ(s)/(P_sΔ_s)`.  Then there are a positive polynomial `N` and, for every `q`, a positive
polynomial `N_q` such that at every time of `[s₀, s₁]` (down to the initial time), all the
Gaussian integrals converge and

* `‖g_s‖_{𝒢^{H, J_sp, K_p}} ≤ N(a)` (`(rawprepv5:prepared)`);
* `‖D U^χ‖_{X²} ≤ N(a)√P Δ`, `sup_{[0, 3]}|D U^χ| ≤ N(a)PΔ` (`(rawprepv5:ordinary)`);
* `∫₀^∞ m_ν|D U^χ_u| ≤ N(a)μPΔ`, `‖D U^χ_u‖_{L²(m_ν)} ≤ N(a)√μ PΔ` (`(rawprepv5:natural)`);
* `|g_s(x)| ≤ N(a)(1 + x)⁴` for `x ≥ 0` (`(rawprepv5:envelope)`);
* `‖(1 + x)^q g_s‖_{X²} ≤ N_q(a)/√P`, and the same bound for every real power `(1 + x)^r`, `r ≤ q`.

Here `Δ = M₀(a)β^{1−p}` and the hot hypotheses are stated with `δ = N_δ(a)Δ`. -/
theorem rawprepv5_theorem_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹)
    (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nδ Nval Ncin Ncgi Nsin Nhin Nfin : PosPoly)
    {R Cf Cm Cst H Jsp Jf : ℝ} (hR : 0 < R) (hCf : 0 < Cf) (hCm : 0 ≤ Cm) (hCst : 0 < Cst)
    (hH : 6 ≤ H) (hJsp : 4 ≤ Jsp) (hJf : H ≤ Jf)
    {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) :
    ∃ Kc₀ : ℝ, ∀ Kc ≥ Kc₀, ∀ Kh : ℝ, 20 * (Jf + 2 * pExp ρ + 4) + 7 ≤ Kh →
      ∀ Kg : ℝ, Kh < Kg → ∀ Kout : ℝ, max Kc Kg < Kout → ∀ Kp : ℝ, Kg ≤ Kp →
      ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧ ∀ q : ℕ, ∃ Nq : PosPoly,
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ Cf * y.β s) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ stripSet ((y.state s).P ν) Kout,
          |(y.state s).rawZu ν ρ F x| + |(y.state s).rawZv ν ρ T x| ≤ Nval.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R),
          -(Cm * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) * √(x / cutPoint Kh ((y.state s).P ν))) ≤ (y.state s).rawZv ν ρ T x ∧
            (y.state s).rawZv ν ρ T x ≤ Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) * (2 - √(cutPoint Kh ((y.state s).P ν) / x))) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ Cst * (y.state s).a ν * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-Jf) / (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) * √(cutPoint Kh ((y.state s).P ν) / x)) →
        (∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s₀).P ν)),
          DifferentiableAt ℝ ((y.state s₀).rawZu ν ρ F) x ∧ DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |(y.state s₀).rawZv ν ρ T x| ≤ Ncin.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) * (1 + refDepth ν (y.β s₀) x) ∧
          gwNu ((y.state s₀).a ν) ν x * |deriv ((y.state s₀).rawZu ν ρ F) x| ≤ Ncgi.eval ((y.state s₀).a ν) * (y.state s₀).mu ν * (y.state s₀).P ν * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀) ∧
          gw ((y.state s₀).a ν) x * |deriv ((y.state s₀).rawZv ν ρ T) x| ≤ Ncgi.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) →
        (∀ x ∈ stripSet ((y.state s₀).P ν) Kout,
          DifferentiableAt ℝ ((y.state s₀).rawZu ν ρ F) x ∧ DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |deriv ((y.state s₀).rawZu ν ρ F) x| + |deriv ((y.state s₀).rawZv ν ρ T) x| ≤ Nsin.eval ((y.state s₀).a ν) * (y.state s₀).P ν * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν)) (cutPoint Kh ((y.state s₀).P ν) + 3 / (y.state s₀).a ν),
          DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |deriv ((y.state s₀).rawZv ν ρ T) x| ≤ Nhin.eval ((y.state s₀).a ν) * (y.state s₀).P ν * (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀))) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν) + 1 / (y.state s₀).a ν) (4 * (y.state s₀).Xi ρ R),
          DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |deriv ((y.state s₀).rawZv ν ρ T) x| ≤ Nhin.eval ((y.state s₀).a ν) * (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) * (1 + x) ^ (3 / 2 : ℝ)) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν)) (4 * (y.state s₀).Xi ρ R),
          DifferentiableAt ℝ ((y.state s₀).fullFuel ν ρ F) x ∧
          |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤ Nfin.eval ((y.state s₀).a ν) * ((y.state s₀).P ν + (y.state s₀).a ν * x) * (Cst * (y.state s₀).a ν * (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ^ 2 * (y.state s₀).P ν ^ (-Jf) / (profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ ((y.state s₀).B ρ) ((y.state s₀).yh ν x))) * √(cutPoint Kh ((y.state s₀).P ν) / x))) →
        ∀ s ∈ Icc s₀ s₁,
          IntegrableOn (fun x => (Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x ^ 2 + Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x ^ 2) * gw ((y.state s).a ν) x) (Ioi 0) ∧
          IntegrableOn (fun x => |Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x| * gwNu ((y.state s).a ν) ν x) (Ioi 0) ∧
          IntegrableOn (fun x => Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x ^ 2 * gwNu ((y.state s).a ν) ν x) (Ioi 0) ∧
          IntegrableOn (fun x => (((1 + x) ^ q * (Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)))) ^ 2 +
            ((1 + x) ^ q * (Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)))) ^ 2) * gw ((y.state s).a ν) x) (Ioi 0) ∧
          prepFnNorm ((y.state s).a ν) ((y.state s).P ν) H Jsp Kp (fun x => Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) (fun x => Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) ≤ N.eval ((y.state s).a ν) ∧
          x2Norm ((y.state s).a ν) (Dyn.dilOp ((y.state s).cutVu ν ρ χ F)) (Dyn.dilOp ((y.state s).cutVv ν ρ χ T)) ≤ N.eval ((y.state s).a ν) * √((y.state s).P ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ∧
          (∀ x ∈ Icc (0 : ℝ) 3, |Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x| + |Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x| ≤ N.eval ((y.state s).a ν) * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ∧
          xNuMass ((y.state s).a ν) ν (Dyn.dilOp ((y.state s).cutVu ν ρ χ F)) ≤ N.eval ((y.state s).a ν) * (y.state s).mu ν * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ∧
          xNuNorm ((y.state s).a ν) ν (Dyn.dilOp ((y.state s).cutVu ν ρ χ F)) ≤ N.eval ((y.state s).a ν) * √((y.state s).mu ν) * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ∧
          (∀ x, 0 ≤ x → |Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))| + |Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))| ≤
            N.eval ((y.state s).a ν) * (1 + x) ^ 4) ∧
          x2Norm ((y.state s).a ν) (fun x => (1 + x) ^ q * (Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))))
            (fun x => (1 + x) ^ q * (Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)))) ≤ Nq.eval ((y.state s).a ν) / √((y.state s).P ν) ∧
          (∀ r : ℝ, r ≤ q →
            IntegrableOn (fun x => (((1 + x) ^ r * (Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)))) ^ 2 +
              ((1 + x) ^ r * (Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)))) ^ 2) * gw ((y.state s).a ν) x) (Ioi 0) ∧
            x2Norm ((y.state s).a ν) (fun x => (1 + x) ^ r * (Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))))
              (fun x => (1 + x) ^ r * (Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)))) ≤ Nq.eval ((y.state s).a ν) / √((y.state s).P ν)) := by
  have hν0 : 0 < ν := by linarith
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hH0 : 0 ≤ H := by linarith
  have hJf0 : 0 ≤ Jf := by linarith
  obtain ⟨Kc₁, hKcold⟩ := coldgradv5_physical_chart_tr hν1 hν2 hρ hp hKm hKmp M₀ Ng Nval Ncin
    Ncgi hCf
  refine ⟨max Kc₁ 21, fun Kc hKc Kh hKh Kg hKg Kout hKout Kp hKp => ?_⟩
  have hKc1 : Kc₁ ≤ Kc := le_trans (le_max_left _ _) hKc
  have hKc21 : (21 : ℝ) ≤ Kc := le_trans (le_max_right _ _) hKc
  have hKh247 : (247 : ℝ) ≤ Kh := by linarith
  have hKh66 : 66 + 20 * pExp ρ ≤ Kh := by linarith
  have hKin0 : 0 < max Kc Kg := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hKcout : Kc ≤ Kout := by linarith [le_max_left Kc Kg]
  have hKgout : Kg ≤ Kout := by linarith [le_max_right Kc Kg]
  obtain ⟨Ngrad, βs, hβs1, hstrip⟩ := coldgradv5_strip_chart hν1 hν2 hρ hKm hKmp M₀ Ng Nval Nsin
    (Kin := max Kc Kg) (Kout := Kout) hKin0 hKout
  obtain ⟨Nc, βc, hβc1, hcold⟩ := hKcold Kc hKc1 Ngrad
  obtain ⟨Nt, Ntq, βt, hβt1, htemp⟩ := hottempgradv5_chart hν1 hν2 hρ hKm hKmp M₀ Ng Nδ Nhin
    (R := R) (Kh := Kh) (Kg := Kg) (Cm := Cm) (CF := Cst) (J := Jf) (q := 0) hR hKh66 hKg hCm
    hCst.le hJf0 le_rfl
  obtain ⟨Cp, βp, hCp0, hβp1, hpot⟩ := hot_potential_chart hν1 hν2 hρ hKm hKmp M₀ Ng
    (Re := 4 * R) (Kh := Kh) (by positivity) (by linarith)
  obtain ⟨Nf, βf, hβf1, hfuelg⟩ := hotfuelgradv5_chart hν1 hν2 hρ hKm hKmp M₀ Ng Nδ Nfin
    (K₀ := Kh) (K₁ := Kg) (Rg := 2 * R) (Re := 4 * R) (Cst := Cst) (Cp := Cp) (J := Jf)
    hKh hKg (by positivity) (by linarith) hCst hCp0 hJf0
  obtain ⟨βk, hβk1, hcore⟩ := hotfuel_chart_core hν1 hν2 hρ hKm hKmp M₀ Ng Nδ Nfin
    (K₀ := Kh) (K₁ := Kg) (Rg := 2 * R) (Re := 4 * R) (Cst := Cst) (Cp := Cp) (J := Jf)
    hKh hKg (by positivity) (by linarith) hCst hJf0 0
  obtain ⟨CH, βb, hβb1, hbasic⟩ := chart_basic_facts hν1 hν2 hρ hKm hKmp M₀ Ng Nδ hR hKc21
    (192 * Kg)
  obtain ⟨S, hS0, hSχ⟩ := physCutoff_deriv_bounded hχ
  obtain ⟨Mp, hMp⟩ := rawprep_envelope Nc Ngrad Nt Nf Nδ hCm hCst.le
  obtain ⟨C0, hC01, hreg0⟩ := rawprep_regional 0
  have hC00 : 0 ≤ C0 := by linarith
  obtain ⟨N, hN⟩ := rawprep_final_poly Mp (258 * C0 * (1 + 2 * R * S) ^ 2) (by positivity)
  obtain ⟨βstar, hβstar⟩ : ∃ b : ℝ, b = |βs| + |βc| + |βt| + |βp| + |βf| + |βk| + |βb| + 5 := ⟨_, rfl⟩
  have hs_s : βs ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βs), abs_nonneg (βs), abs_nonneg (βc), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb)]
  have hs_c : βc ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βc), abs_nonneg (βs), abs_nonneg (βc), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb)]
  have hs_t : βt ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βt), abs_nonneg (βs), abs_nonneg (βc), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb)]
  have hs_p : βp ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βp), abs_nonneg (βs), abs_nonneg (βc), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb)]
  have hs_f : βf ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βf), abs_nonneg (βs), abs_nonneg (βc), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb)]
  have hs_k : βk ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βk), abs_nonneg (βs), abs_nonneg (βc), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb)]
  have hs_b : βb ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βb), abs_nonneg (βs), abs_nonneg (βc), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb)]
  have hs_five : (5 : ℝ) ≤ βstar := by
    rw [hβstar]; linarith [abs_nonneg (βs), abs_nonneg (βc), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb)]
  refine ⟨N, βstar, by linarith, fun q => ?_⟩
  obtain ⟨Cq, hCq1, hregq⟩ := rawprep_regional q
  have hCq0 : 0 ≤ Cq := by linarith
  obtain ⟨Nq, hNq⟩ := rawprep_final_poly Mp (Cq * (1 + 2 * R * S) ^ 2) (by positivity)
  refine ⟨Nq, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hs01 hβs₀ hctx hH1 hcap hsv htv hfv hcin hsin hhin1 hhin2 hfin
  have hΞe : ∀ t : ℝ, 4 * R / (y.state t).lam ρ = 4 * (y.state t).Xi ρ R :=
    fun t => mul_div_assoc _ _ _
  have hΞe2 : ∀ t : ℝ, 2 * R / (y.state t).lam ρ = 2 * (y.state t).Xi ρ R :=
    fun t => mul_div_assoc _ _ _
  have hbas := hbasic F₀ T₀ F T τmax y s₀ s₁ (hs_b.trans hβs₀) hctx hH1
  -- scalar facts at every time
  have hsc : ∀ t ∈ Icc s₀ s₁,
      (50000 : ℝ) ≤ (y.state t).a ν ∧ (1 : ℝ) ≤ (y.state t).P ν ∧
      (y.state t).a ν ≤ (y.state t).P ν ∧
      Real.exp ((y.state t).a ν / 2) ≤ (y.state t).P ν ∧
      (y.state t).P ν ≤ 4 * (y.state t).a ν * Real.exp ((y.state t).a ν / 2) ∧
      Real.exp (-((y.state t).a ν / (2 * ν))) ≤ (y.state t).mu ν ∧
      (y.state t).mu ν ≤ 2 * (y.state t).a ν ^ 2 * Real.exp (-((y.state t).a ν / (2 * ν))) ∧
      0 ≤ cutPoint (-Kc) ((y.state t).P ν) ∧ cutPoint (-Kc) ((y.state t).P ν) ≤ 1 ∧
      (y.state t).a ν * (1 - cutPoint (-Kc) ((y.state t).P ν)) ≤ 1 ∧
      cutPoint Kg ((y.state t).P ν) ≤ cutPoint Kh ((y.state t).P ν) + 2 / (y.state t).a ν ∧
      cutPoint Kg ((y.state t).P ν) ≤ 2 := by
    intro t ht
    obtain ⟨Fc, -, -, -, -, -, hD, -, -⟩ := hbas t ht
    have ha50 : (50000 : ℝ) ≤ (y.state t).a ν := Fc.cf.ha
    have hP8 : (10 : ℝ) ^ 8 ≤ (y.state t).P ν := Fc.cf.hPb
    have hP1 : (1 : ℝ) ≤ (y.state t).P ν := by
      have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
      linarith
    have hlogP : Real.log ((y.state t).P ν) ≤ (y.state t).a ν := Fc.cf.hlogP
    have hP4 : (y.state t).a ν ^ 4 / 384 ≤ (y.state t).P ν :=
      Pstar_ge_pow4 (a := (y.state t).a ν) (by linarith)
    have hbigK : 768 * (Kc + 1) ≤ (y.state t).a ν := Fc.hbigK
    have hKga : 192 * Kg ≤ (y.state t).a ν := hD
    obtain ⟨g1, g2, g3, g4⟩ := cut_scalar_facts (Kc := Kc) (Kh := Kh) (Kg := Kg) ha50 hP4 hlogP
      (Real.log_nonneg hP1) (by linarith) hbigK (by linarith) hKg.le hKga
    have hζlo : (1 : ℝ) / 2 ≤ cutPoint (-Kc) ((y.state t).P ν) := by
      have h := Fc.cf.hζ0
      rw [← cutPoint_eq_coldZeta Kc ν (y.β t)] at h
      exact h
    have hζhi : cutPoint (-Kc) ((y.state t).P ν) < 1 := by
      have h := Fc.cf.hζ1
      rw [← cutPoint_eq_coldZeta Kc ν (y.β t)] at h
      exact h
    exact ⟨ha50, hP1, g4, Fc.cf.hexpP, Fc.hPb_hi, Fc.hmu_lo, Fc.hmu_hi, by linarith, hζhi.le,
      g1, g2, g3⟩
  -- the strip
  have hstripc := hstrip F₀ T₀ F T τmax y s₀ s₁ hs01 (hs_s.trans hβs₀) hctx hH1 hsv hsin
  have hmemζ : ∀ t ∈ Icc s₀ s₁, ∀ M : ℝ, Kc ≤ M → Kg ≤ M →
      cutPoint (-Kc) ((y.state t).P ν) ∈ stripSet ((y.state t).P ν) M := by
    intro t ht M h1 h2
    obtain ⟨-, hP1, -, -, -, -, -, hζ0, -, -, -, -⟩ := hsc t ht
    exact mem_stripSet_of_cuts (k₁ := Kc) (k₂ := Kg) hP1 hζ0 le_rfl
      (cutPoint_mono hP1 (by linarith)) h1 h2
  -- the cold interval
  have hcoldc := hcold F₀ T₀ F T τmax y s₀ s₁ hs01 (hs_c.trans hβs₀) hctx hH1 hcap
    (fun t ht => by
      have h := hsv t ht _ (hmemζ t ht Kout hKcout hKgout)
      linarith [abs_nonneg ((y.state t).rawZu ν ρ F (cutPoint (-Kc) ((y.state t).P ν)))])
    (fun t ht => hstripc t (Ioo_subset_Icc_self ht) _
      (hmemζ t (Ioo_subset_Icc_self ht) (max Kc Kg) (le_max_left _ _) (le_max_right _ _)))
    hcin
  -- the hot temperature gradient
  have htempc := htemp F₀ T₀ F T τmax y s₀ s₁ (hs_t.trans hβs₀) hctx hH1 htv hfv hhin1 hhin2
  have hpotc := hpot F₀ T₀ F T τmax y s₀ s₁ (hs_p.trans hβs₀) hctx hH1
  have hv2 : ∀ t ∈ Icc s₀ s₁,
      ∀ x ∈ Icc (cutPoint Kh ((y.state t).P ν)) (4 * (y.state t).Xi ρ R),
      (y.state t).rawZv ν ρ T x ≤ 2 := by
    intro t ht x hx
    obtain ⟨-, hΔpos, -, hδ1, -, -, -, -, -⟩ := hbas t ht
    have h := (htv t ht x hx).2
    have hδ1' : Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) ≤ 1 := hδ1
    have hΔpos' : 0 < deltaScale M₀ ρ ((y.state t).a ν) (y.β t) := hΔpos
    have h50 := (hsc t ht).1
    have hδ0 : 0 ≤ Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) :=
      mul_nonneg (Nδ.eval_nonneg (by linarith)) hΔpos'.le
    have hsq : 0 ≤ √(cutPoint Kh ((y.state t).P ν) / x) := Real.sqrt_nonneg _
    linarith [mul_nonneg hδ0 hsq]
  -- the hot fuel gradient
  have hfuelc := hfuelg F₀ T₀ F T τmax y s₀ s₁ (hs_f.trans hβs₀) hctx hH1
    (fun t ht x hx => hfv t ht x ⟨hx.1, hx.2.trans_eq (hΞe t)⟩)
    (fun t ht x hx => (hpotc t ht x hx (hv2 t ht x ⟨hx.1, hx.2.trans_eq (hΞe t)⟩)).2.2)
    (fun x hx => hfin x ⟨hx.1, hx.2.trans_eq (hΞe s₀)⟩)
  obtain ⟨-, -, -, -, -, -, -, -, -, hrefs, -, hbar, hfacts⟩ :=
    hcore F₀ T₀ F T τmax y s₀ s₁ (hs_k.trans hβs₀) hctx hH1
      (fun t ht x hx => hfv t ht x ⟨hx.1, hx.2.trans_eq (hΞe t)⟩)
      (fun t ht x hx => (hpotc t ht x hx (hv2 t ht x ⟨hx.1, hx.2.trans_eq (hΞe t)⟩)).2.2)
      (fun x hx => hfin x ⟨hx.1, hx.2.trans_eq (hΞe s₀)⟩)
  -- differentiability on the annulus at the initial time
  have hs₀I : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs01⟩
  have hdiff0 : ∀ x ∈ Icc ((y.state s₀).Xi ρ R) (2 * (y.state s₀).Xi ρ R),
      DifferentiableAt ℝ ((y.state s₀).rawZu ν ρ F) x ∧
      DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x := by
    intro x hx
    obtain ⟨ha50, hP1, -, -, -, -, -, -, -, -, hgc, hg2⟩ := hsc s₀ hs₀I
    obtain ⟨-, -, -, -, hlam0, hlam, -, hprof, -⟩ := hbas s₀ hs₀I
    have hΞ4 : 4 ≤ (y.state s₀).Xi ρ R := by
      show 4 ≤ R / (y.state s₀).lam ρ
      rw [le_div_iff₀ hlam0]; linarith
    have hbh : cutPoint Kh ((y.state s₀).P ν) ≤ 2 := (cutPoint_mono hP1 hKg.le).trans hg2
    have ha0' : (0 : ℝ) < (y.state s₀).a ν := by linarith
    have h1a : 1 / (y.state s₀).a ν ≤ 1 := by
      rw [div_le_one ha0']; linarith
    have h1a0 : 0 ≤ 1 / (y.state s₀).a ν := by positivity
    have hx1 : cutPoint Kh ((y.state s₀).P ν) + 1 / (y.state s₀).a ν < x := by linarith [hx.1]
    have hx2 : x < 4 * (y.state s₀).Xi ρ R := by linarith [hx.2]
    have hv := (hhin2 x ⟨hx1, hx2⟩).1
    have hF := (hfin x ⟨by linarith, hx2⟩).1
    have hf := (hprof x).1
    exact ⟨hF.sub hf, hv⟩
  -- a fixed time
  intro s hs
  obtain ⟨ha50, hP1, haP, hexpP, hPhi, hμlo, hμhi, hζ0, hζ1, hζa, hgc, hg2⟩ := hsc s hs
  obtain ⟨Fc, hΔpos, hΔ1, hδ1, hlam0, hlam, hD, hprof, hdpos⟩ := hbas s hs
  have hΔpos' : 0 < deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := hΔpos
  have hΔ1' : deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ≤ 1 := hΔ1
  have ha1 : (1 : ℝ) ≤ (y.state s).a ν := by linarith
  have hP0 : 0 < (y.state s).P ν := by linarith
  have hΞdef : (y.state s).Xi ρ R = R / (y.state s).lam ρ := rfl
  have hΞ4 : 4 ≤ (y.state s).Xi ρ R := by
    rw [hΞdef, le_div_iff₀ hlam0]; linarith
  obtain ⟨-, -, -, hbh1, hbhg⟩ := hfacts s hs
  have hbh1' : 1 ≤ cutPoint Kh ((y.state s).P ν) := hbh1
  have hbhg' : cutPoint Kh ((y.state s).P ν) ≤ cutPoint Kg ((y.state s).P ν) := hbhg
  have hbgp : cutPoint Kg ((y.state s).P ν) ≤ cutPoint Kp ((y.state s).P ν) := cutPoint_mono hP1 hKp
  obtain ⟨hc_pt, hc_I1, hc_I2, hc_I3⟩ := hcoldc s hs
  have hst : ∀ x ∈ Ioc (cutPoint (-Kc) ((y.state s).P ν)) (cutPoint Kg ((y.state s).P ν)),
      |deriv ((y.state s).rawZu ν ρ F) x| + |deriv ((y.state s).rawZv ν ρ T) x| ≤ Ngrad.eval ((y.state s).a ν) * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := fun x hx =>
    hstripc s hs x (mem_stripSet_of_cuts (k₁ := Kc) (k₂ := Kg) hP1 (by linarith [hx.1]) hx.1.le
      hx.2 (le_max_left _ _) (le_max_right _ _))
  obtain ⟨ht_near, ht_far, -⟩ := htempc s hs
  have hfu : ∀ x ∈ Icc (cutPoint Kg ((y.state s).P ν)) (2 * (y.state s).Xi ρ R),
      |Dyn.dilOp ((y.state s).rawZu ν ρ F) x| ≤ Nf.eval ((y.state s).a ν) * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-Jf - 1) *
        (x ^ (5 / 2 : ℝ) + (y.state s).a ν / (y.state s).P ν * x ^ (7 / 2 : ℝ)) :=
    fun x hx => (hfuelc s hs x ⟨hx.1, hx.2.trans_eq (hΞe2 s).symm⟩).2.1
  have hdiffs : ∀ x ∈ Icc ((y.state s).Xi ρ R) (2 * (y.state s).Xi ρ R),
      DifferentiableAt ℝ ((y.state s).rawZu ν ρ F) x ∧ DifferentiableAt ℝ ((y.state s).rawZv ν ρ T) x := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h]; exact hdiff0
    · exact fun x _ => hdpos h x
  have hann : ∀ x ∈ Icc ((y.state s).Xi ρ R) (2 * (y.state s).Xi ρ R),
      DifferentiableAt ℝ ((y.state s).rawZu ν ρ F) x ∧ DifferentiableAt ℝ ((y.state s).rawZv ν ρ T) x ∧
      |(y.state s).rawZu ν ρ F x| ≤ Cst * (y.state s).a ν * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-Jf) / (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) * √(cutPoint Kh ((y.state s).P ν) / x) ∧
      0 ≤ lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x) ∧ 1 / 50 * (y.state s).P ν ^ 2 / x ^ 2 ≤ profEvalE ν (y.β s) x ∧
      -(Cm * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) * √(x / cutPoint Kh ((y.state s).P ν))) ≤ (y.state s).rawZv ν ρ T x ∧
      (y.state s).rawZv ν ρ T x ≤ Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) * (2 - √(cutPoint Kh ((y.state s).P ν) / x)) := by
    intro x hx
    obtain ⟨hdu, hdv⟩ := hdiffs x hx
    have hx4 : 4 ≤ x := hΞ4.trans hx.1
    have hx0 : 0 < x := by linarith
    have hxh : cutPoint Kh ((y.state s).P ν) ≤ x := by linarith
    have hxg : cutPoint Kg ((y.state s).P ν) ≤ x := by linarith
    have hx4Ξ : x ≤ 4 * (y.state s).Xi ρ R := by linarith [hx.2]
    have hmem4 : x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R) := ⟨hxh, hx4Ξ⟩
    obtain ⟨hF0, hFb⟩ := hfv s hs x hmem4
    obtain ⟨hvlo, hvhi⟩ := htv s hs x hmem4
    obtain ⟨hQ, -, -⟩ := hpotc s hs x ⟨hxh, hx4Ξ.trans_eq (hΞe s).symm⟩ (hv2 s hs x hmem4)
    have e3 : 2 * (y.state s).Xi ρ R = 2 * R * (1 / (y.state s).lam ρ) := by
      rw [hΞdef]; ring
    obtain ⟨-, hf0, hfb, -, hE⟩ := hrefs s hs x hxg (hx.2.trans_eq e3)
    have hfb' : refF canonK canonK' ν (y.β s) x ≤ Cst * (y.state s).a ν * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-Jf) / (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) * √(cutPoint Kh ((y.state s).P ν) / x) := hfb.trans_eq (hbar s hs x hx0)
    have hZu : (y.state s).rawZu ν ρ F x = (y.state s).fullFuel ν ρ F x - refF canonK canonK' ν (y.β s) x := by
      have := fullFuel_eq ν ρ F y s x
      linarith
    refine ⟨hdu, hdv, ?_, hQ, hE, hvlo, hvhi⟩
    rw [hZu, abs_le]
    constructor <;> linarith
  have hMs := hMp ((y.state s).a ν) ha1
  have R0 := hreg0 (a := (y.state s).a ν) (P := (y.state s).P ν) (Δ := deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) (μ := (y.state s).mu ν) (ν := ν)
    (M := Mp.eval ((y.state s).a ν)) (ζ := cutPoint (-Kc) ((y.state s).P ν)) (bh := cutPoint Kh ((y.state s).P ν)) (bg := cutPoint Kg ((y.state s).P ν)) (xp := cutPoint Kp ((y.state s).P ν)) (Ξ := (y.state s).Xi ρ R)
    (H := H) (Jsp := Jsp) (Jf := Jf) (R := R) (S := S) (lam := (y.state s).lam ρ)
    (nc := Nc.eval ((y.state s).a ν)) (ns := Ngrad.eval ((y.state s).a ν)) (nt := Nt.eval ((y.state s).a ν)) (nf := Nf.eval ((y.state s).a ν))
    (nδ := Nδ.eval ((y.state s).a ν)) (Cm := Cm) (Cst := Cst) (χ := χ) (Zu := (y.state s).rawZu ν ρ F) (Zv := (y.state s).rawZv ν ρ T)
    (E := profEvalE ν (y.β s)) (Q := fun x => lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))
    ha50 hP1 haP hexpP hPhi hμlo hμhi hΔpos' hΔ1' hν1 hν2.le hζ0 hζ1 hζa hbh1' hbhg' hgc hg2 hbgp
    hH0 hJf (by linarith) hχ hR hS0 hSχ hlam0 hΞdef hΞ4
    (Nc.eval_nonneg (by linarith)) (Ngrad.eval_nonneg (by linarith))
    (Nt.eval_nonneg (by linarith)) (Nf.eval_nonneg (by linarith))
    (Nδ.eval_nonneg (by linarith)) hCm hCst.le hMs
    hc_pt hc_I1 hc_I2 hc_I3 hst ht_near ht_far hfu hann
  have Rq := hregq (a := (y.state s).a ν) (P := (y.state s).P ν) (Δ := deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) (μ := (y.state s).mu ν) (ν := ν)
    (M := Mp.eval ((y.state s).a ν)) (ζ := cutPoint (-Kc) ((y.state s).P ν)) (bh := cutPoint Kh ((y.state s).P ν)) (bg := cutPoint Kg ((y.state s).P ν)) (xp := cutPoint Kp ((y.state s).P ν)) (Ξ := (y.state s).Xi ρ R)
    (H := H) (Jsp := Jsp) (Jf := Jf) (R := R) (S := S) (lam := (y.state s).lam ρ)
    (nc := Nc.eval ((y.state s).a ν)) (ns := Ngrad.eval ((y.state s).a ν)) (nt := Nt.eval ((y.state s).a ν)) (nf := Nf.eval ((y.state s).a ν))
    (nδ := Nδ.eval ((y.state s).a ν)) (Cm := Cm) (Cst := Cst) (χ := χ) (Zu := (y.state s).rawZu ν ρ F) (Zv := (y.state s).rawZv ν ρ T)
    (E := profEvalE ν (y.β s)) (Q := fun x => lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))
    ha50 hP1 haP hexpP hPhi hμlo hμhi hΔpos' hΔ1' hν1 hν2.le hζ0 hζ1 hζa hbh1' hbhg' hgc hg2 hbgp
    hH0 hJf (by linarith) hχ hR hS0 hSχ hlam0 hΞdef hΞ4
    (Nc.eval_nonneg (by linarith)) (Ngrad.eval_nonneg (by linarith))
    (Nt.eval_nonneg (by linarith)) (Nf.eval_nonneg (by linarith))
    (Nδ.eval_nonneg (by linarith)) hCm hCst.le hMs
    hc_pt hc_I1 hc_I2 hc_I3 hst ht_near ht_far hfu hann
  obtain ⟨i1, i2, i3, -, -, c6, c7, c8, c9, c10, c11, c12, -⟩ := R0
  obtain ⟨-, -, -, -, j5, -, -, -, -, -, -, -, d13⟩ := Rq
  have hMp0 : 0 ≤ Mp.eval ((y.state s).a ν) := Mp.eval_nonneg (by linarith)
  have hK00 : 0 ≤ C0 * ((1 + 2 * R * S) * Mp.eval ((y.state s).a ν)) ^ 2 := by positivity
  have hK0N : 258 * (C0 * ((1 + 2 * R * S) * Mp.eval ((y.state s).a ν)) ^ 2) ≤ N.eval ((y.state s).a ν) := by
    have h := hN ((y.state s).a ν) ha1
    have e : 258 * (C0 * ((1 + 2 * R * S) * Mp.eval ((y.state s).a ν)) ^ 2) = 258 * C0 * (1 + 2 * R * S) ^ 2 * Mp.eval ((y.state s).a ν) ^ 2 := by ring
    rw [e]; exact h
  have hK0le : C0 * ((1 + 2 * R * S) * Mp.eval ((y.state s).a ν)) ^ 2 ≤ N.eval ((y.state s).a ν) := by linarith
  have hKqle : Cq * ((1 + 2 * R * S) * Mp.eval ((y.state s).a ν)) ^ 2 ≤ Nq.eval ((y.state s).a ν) := by
    have h := hNq ((y.state s).a ν) ha1
    have e : Cq * ((1 + 2 * R * S) * Mp.eval ((y.state s).a ν)) ^ 2 = Cq * (1 + 2 * R * S) ^ 2 * Mp.eval ((y.state s).a ν) ^ 2 := by ring
    rw [e]; exact h
  have hsP : 0 < √((y.state s).P ν) := Real.sqrt_pos.mpr hP0
  have hPH : 0 < (y.state s).P ν ^ H := Real.rpow_pos_of_pos hP0 _
  have hprep : prepFnNorm ((y.state s).a ν) ((y.state s).P ν) H Jsp Kp (fun x => Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) (fun x => Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) ≤ N.eval ((y.state s).a ν) := by
    have h1 := prepNorm_le (a := (y.state s).a ν) (P := (y.state s).P ν) (H := H) (J := Jsp) (Kc := Kp)
      (A := C0 * ((1 + 2 * R * S) * Mp.eval ((y.state s).a ν)) ^ 2 / √((y.state s).P ν)) (S := C0 * ((1 + 2 * R * S) * Mp.eval ((y.state s).a ν)) ^ 2 * 256) (T := C0 * ((1 + 2 * R * S) * Mp.eval ((y.state s).a ν)) ^ 2 / (y.state s).P ν ^ H)
      (gu := (fun x => Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)))) (gv := (fun x => Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)))) hP0.le c12
      (fun x hx => by
        have h := c10 x hx.1
        have h4 : (1 + x) ^ 4 ≤ 256 := by
          have : (1 + x) ^ 4 ≤ 4 ^ 4 :=
            pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) 4
          norm_num at this
          exact this
        exact h.trans (mul_le_mul_of_nonneg_left h4 hK00))
      (fun x hx => by
        have h := c11 x hx
        rw [le_div_iff₀' hPH]
        exact h)
    have e1 : √((y.state s).P ν) * (C0 * ((1 + 2 * R * S) * Mp.eval ((y.state s).a ν)) ^ 2 / √((y.state s).P ν)) = C0 * ((1 + 2 * R * S) * Mp.eval ((y.state s).a ν)) ^ 2 := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hsP.ne']
    have e2 : (y.state s).P ν ^ H * (C0 * ((1 + 2 * R * S) * Mp.eval ((y.state s).a ν)) ^ 2 / (y.state s).P ν ^ H) = C0 * ((1 + 2 * R * S) * Mp.eval ((y.state s).a ν)) ^ 2 := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hPH.ne']
    rw [e1, e2] at h1
    linarith
  have hsPΔ : (0 : ℝ) ≤ √((y.state s).P ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := mul_nonneg hsP.le hΔpos'.le
  have hPΔ : (0 : ℝ) ≤ (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := mul_nonneg hP0.le hΔpos'.le
  have hμ0 : 0 < (y.state s).mu ν := lt_of_lt_of_le (Real.exp_pos _) hμlo
  have hmeasD : ∀ g : ℝ → ℝ, Measurable (Dyn.dilOp g) := fun g =>
    (measurable_id.mul (measurable_deriv g)).neg
  have j5' : IntegrableOn (fun x => (((1 + x) ^ q * (Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)))) ^ 2 +
      ((1 + x) ^ q * (Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)))) ^ 2) * gw ((y.state s).a ν) x) (Ioi 0) := j5
  have d13' : x2Norm ((y.state s).a ν) (fun x => (1 + x) ^ q * (Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))))
      (fun x => (1 + x) ^ q * (Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)))) ≤ Cq * ((1 + 2 * R * S) * Mp.eval ((y.state s).a ν)) ^ 2 / √((y.state s).P ν) := d13
  have d13'' : x2Norm ((y.state s).a ν) (fun x => (1 + x) ^ q * (Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))))
      (fun x => (1 + x) ^ q * (Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)))) ≤ Nq.eval ((y.state s).a ν) / √((y.state s).P ν) :=
    d13'.trans (div_le_div_of_nonneg_right hKqle hsP.le)
  refine ⟨i1, i2, i3, j5', hprep, ?_, ?_, ?_, ?_, ?_, d13'', ?_⟩
  · have c6' : x2Norm ((y.state s).a ν) (Dyn.dilOp ((y.state s).cutVu ν ρ χ F)) (Dyn.dilOp ((y.state s).cutVv ν ρ χ T)) ≤ C0 * ((1 + 2 * R * S) * Mp.eval ((y.state s).a ν)) ^ 2 * √((y.state s).P ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := c6
    have := mul_le_mul_of_nonneg_right hK0le hsPΔ
    linarith
  · intro x hx
    have h : |Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x| + |Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x| ≤ C0 * ((1 + 2 * R * S) * Mp.eval ((y.state s).a ν)) ^ 2 * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := c7 x hx
    have := mul_le_mul_of_nonneg_right hK0le hPΔ
    linarith
  · have c8' : xNuMass ((y.state s).a ν) ν (Dyn.dilOp ((y.state s).cutVu ν ρ χ F)) ≤ C0 * ((1 + 2 * R * S) * Mp.eval ((y.state s).a ν)) ^ 2 * (y.state s).mu ν * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := c8
    have := mul_le_mul_of_nonneg_right hK0le
      (mul_nonneg hμ0.le hPΔ : (0 : ℝ) ≤ (y.state s).mu ν * ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)))
    linarith
  · have c9' : xNuNorm ((y.state s).a ν) ν (Dyn.dilOp ((y.state s).cutVu ν ρ χ F)) ≤ C0 * ((1 + 2 * R * S) * Mp.eval ((y.state s).a ν)) ^ 2 * √((y.state s).mu ν) * (y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := c9
    have := mul_le_mul_of_nonneg_right hK0le
      (mul_nonneg (Real.sqrt_nonneg _) hPΔ : (0 : ℝ) ≤ √((y.state s).mu ν) * ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)))
    linarith
  · intro x hx
    have h : |Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))| + |Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))| ≤ C0 * ((1 + 2 * R * S) * Mp.eval ((y.state s).a ν)) ^ 2 * (1 + x) ^ 4 :=
      c10 x hx
    have h4 : (0 : ℝ) ≤ (1 + x) ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_right hK0le h4
    linarith
  · intro r hr
    have hmu : Measurable (fun x => Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) := (hmeasD _).div_const _
    have hmv : Measurable (fun x => Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s))) := (hmeasD _).div_const _
    obtain ⟨h1, h2⟩ := x2Norm_rpow_weight_le (a := (y.state s).a ν) (gu := (fun x => Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)))) (gv := (fun x => Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x / ((y.state s).P ν * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)))) hmu hmv hr j5'
    exact ⟨h1, h2.trans d13''⟩

end ThermoBlowup.DynCold
