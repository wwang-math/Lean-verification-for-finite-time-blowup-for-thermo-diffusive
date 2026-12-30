/-
Copyright (c) 2026. All rights reserved.

# Track W, File 9: Sharp Physical Diagonal Amplitude Connection — Part 1 (`ampdiagv4:weaknumerator`, `ampdiagv4:column`)

Full unconditional formalization for the constructed family (`ColdFamily K K'`) of:

1. **Lemma `ampdiagv4:weaknumerator`** (`ampdiagv4_weaknumerator_family`, `paper.txt` lines 15283–15313):
   - Sharp weak-row parameter numerator bounds for BOTH actual central columns:
     `‖ψ_s (𝓛̇_β φ_s)‖ ≤ N(a) / Pstar a` and `‖ψ_s (𝓛̇_β φ_amp)‖ ≤ N(a) / Pstar a`.
   - Exact Hellmann–Feynman derivative identity `β ∂_β λ_s(β) = ψ_s (𝓛̇_β φ_s)` via
     fixed-domain differentiation of `Π_s_dom` (no moving-Gaussian normalization needed),
     yielding `|β ∂_β λ_s(β)| ≤ N(a) / Pstar a`.

2. **Lemma `ampdiagv4:column`** (`ampdiagv4_column_family`, `paper.txt` lines 15315–15426):
   - Polynomial bound `‖φ̇_amp‖_{𝓗} ≤ N(a)` for the physical derivative `φ̇_amp = β ∂_β φ_amp`
     of the core-normalized actual amplitude column `φ_amp_dom` from `ampparamv4:domain`.
   - Decomposes `φ̇_amp = c φ_amp + d φ_s + W`, bounds `|d| ≤ N(a)` via `ampdiagv4:weaknumerator`
     and `central_eigenvalue_gap_family`, bounds `‖W‖ ≤ N(a)` via `BurnRows2.burnlowv4_theorem_family`
     and `CentralSp6.centralspacev4_hot_family` + `CentralSp7.dilation_norm_comp_at`,
     bounds `|W_u(0)| ≤ N(a)` directly via `FuelClassical.commonOp_classical_ae` +
     `CentralSp7.coldK_of_ode_Icc` on `[0, a^{-1/2}]`, and recovers `c = -d φ_{s,u}(0) - W_u(0)`
     from `φ̇_{amp,u}(0) = 0`.

(`ampdiagv4:cold` and `ampdiagv4:theorem` follow in `Wave2_W10.lean`.)
-/
import ThermoBlowup.Wave2_W8
import ThermoBlowup.Wave2_W4
import ThermoBlowup.ActualW9
import ThermoBlowup.BurnRows2
import ThermoBlowup.BurnRows3b
import ThermoBlowup.FuelClassical

open MeasureTheory Set Filter Topology Metric Real
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Wave2

/-! ### Section 1: Reusable analytic helpers (tent bump, Cauchy resolvent, cold Volterra) -/

section AmpDiagHelpers

/-- Continuous tent bump on `[-1, 1]` with nonzero pairing against `innerTheta'`, used to
instantiate `BurnRows.burnlowv4_theorem_family` unconditionally. -/
noncomputable def tentBump (η : ℝ) : ℝ := max 0 (1 - |η|)

lemma tentBump_continuous : Continuous tentBump :=
  continuous_const.max (continuous_const.sub continuous_abs)

lemma tentBump_support (η : ℝ) (hη : 1 ≤ |η|) : tentBump η = 0 := by
  unfold tentBump; exact max_eq_left (by linarith only [hη])

lemma tentBump_integral_ne_zero : ∫ η, tentBump η * deriv innerTheta η ≠ 0 := by
  have hd : ∀ η, deriv innerTheta η = -Real.sqrt (innerF (innerTheta η)) := fun η =>
    (hasDerivAt_innerTheta η).deriv
  have hneg_eq : (fun η => -(tentBump η * deriv innerTheta η)) =
      fun η => tentBump η * Real.sqrt (innerF (innerTheta η)) := by
    ext η; rw [hd η]; ring
  have hcont : Continuous (fun η => tentBump η * Real.sqrt (innerF (innerTheta η))) :=
    tentBump_continuous.mul (Real.continuous_sqrt.comp (continuous_innerF.comp continuous_innerTheta))
  have hsupp : HasCompactSupport (fun η => tentBump η * Real.sqrt (innerF (innerTheta η))) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) ?_
    intro η hη
    rw [Function.mem_support] at hη
    by_contra hnot
    simp only [mem_Icc, not_and_or, not_le] at hnot
    have habs : 1 ≤ |η| := by
      rcases hnot with h | h
      · rw [abs_of_neg (by linarith only [h])]; linarith only [h]
      · rw [abs_of_pos (by linarith only [h])]; linarith only [h]
    exact hη (by rw [tentBump_support η habs, zero_mul])
  have hint : Integrable (fun η => tentBump η * Real.sqrt (innerF (innerTheta η))) :=
    hcont.integrable_of_hasCompactSupport hsupp
  have hnn : 0 ≤ fun η => tentBump η * Real.sqrt (innerF (innerTheta η)) := fun η =>
    mul_nonneg (le_max_left 0 _) (Real.sqrt_nonneg _)
  have hne0 : tentBump 0 * Real.sqrt (innerF (innerTheta 0)) ≠ 0 := by
    have ht0 : tentBump 0 = 1 := by unfold tentBump; norm_num
    rw [ht0, one_mul]
    exact (Real.sqrt_pos.mpr (innerF_pos (innerTheta_pos 0))).ne'
  have hpos : 0 < ∫ η, tentBump η * Real.sqrt (innerF (innerTheta η)) :=
    integral_pos_of_integrable_nonneg_ne_zero hcont hint hnn hne0
  rw [← hneg_eq, integral_neg] at hpos
  linarith only [hpos]

/-- Congruence of `cauchyRes` for two resolvents of the same operator `T` on the same open set `U`. -/
lemma cauchyRes_congr_res {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R₁ R₂ : ℂ → E →L[ℂ] E}
    (H₁ : IsResolventOn T U R₁) (H₂ : IsResolventOn T U R₂)
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hS : sphere c r ⊆ U) (z : ℂ) :
    cauchyRes R₁ c r z = cauchyRes R₂ c r z := by
  unfold cauchyRes
  congr 1
  refine circleIntegral.integral_congr hr fun ζ hζ => ?_
  rw [H₁.eq_of_isResolventOn H₂ (hS hζ)]

/-- For `z` inside the circle `C(c, r)`, `cauchyRes R c r z (z • u - T u) = u - rieszP R c r u`
for every `u ∈ D`. -/
lemma cauchyRes_apply_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
    (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere c r ⊆ U)
    (hRc : ContinuousOn R (sphere c r)) {z : ℂ} (hz : dist z c < r) (u : D) :
    cauchyRes R c r z (z • (u : E) - T u) = (u : E) - rieszP R c r (u : E) := by
  have hne : ∀ ζ ∈ sphere c r, ζ - z ≠ 0 := by
    intro ζ hζ h; rw [sub_eq_zero] at h; subst h; rw [mem_sphere] at hζ; linarith only [hζ, hz]
  have hφ : ContinuousOn (fun ζ => (ζ - z)⁻¹) (sphere c r) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hne
  have hint_R : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • R ζ) c r :=
    (hφ.smul hRc).circleIntegrable hr.le
  have hint_const : CircleIntegrable (fun ζ => (ζ - z)⁻¹ • (u : E)) c r :=
    (hφ.smul continuousOn_const).circleIntegrable hr.le
  have hint_Ru : CircleIntegrable (fun ζ => R ζ (u : E)) c r :=
    (hRc.clm_apply continuousOn_const).circleIntegrable hr.le
  have hpt : EqOn (fun ζ => ((ζ - z)⁻¹ • R ζ) (z • (u : E) - T u))
      (fun ζ => (ζ - z)⁻¹ • (u : E) - R ζ (u : E)) (sphere c r) := by
    intro ζ hζ
    have hR_sub : R ζ (z • (u : E) - T u) = (u : E) - (ζ - z) • R ζ (u : E) := by
      have hdecomp : z • (u : E) - T u = (ζ • (u : E) - T u) - (ζ - z) • (u : E) := by
        rw [sub_smul]; abel
      rw [hdecomp, map_sub, map_smul, H.left ζ (hS hζ) u]
    simp only [smul_apply, hR_sub, smul_sub, smul_smul,
      inv_mul_cancel₀ (hne ζ hζ), one_smul]
  have hev : (∮ ζ in C(c, r), (ζ - z)⁻¹ • R ζ) (z • (u : E) - T u) =
      ∮ ζ in C(c, r), ((ζ - z)⁻¹ • R ζ) (z • (u : E) - T u) :=
    (clm_circleIntegral (ContinuousLinearMap.apply ℂ E (z • (u : E) - T u)) hint_R).symm
  have hevP : (∮ ζ in C(c, r), R ζ) (u : E) = ∮ ζ in C(c, r), R ζ (u : E) :=
    (clm_circleIntegral (ContinuousLinearMap.apply ℂ E (u : E)) (hRc.circleIntegrable hr.le)).symm
  have hci : (∮ ζ in C(c, r), (ζ - z)⁻¹ • (u : E)) = (2 * Real.pi * Complex.I : ℂ) • (u : E) := by
    have h1 := circleIntegral.integral_smul_const (c := c) (R := r) (f := fun ζ => (ζ - z)⁻¹) (u : E)
    rw [h1, circleIntegral_sub_inv_in hz]
  unfold cauchyRes rieszP cInt
  simp only [smul_apply, one_smul]
  rw [hev, circleIntegral.integral_congr hr.le hpt,
    circleIntegral.integral_sub hint_const hint_Ru, hci, ← hevP, smul_sub, smul_smul,
    inv_mul_cancel₀ two_pi_I_ne, one_smul]

/-- For an eigenvector `u` with eigenvalue `lam` strictly inside `ball c r`,
`cauchyRes R c r z u = 0` for EVERY `z ∈ ball c r` (including `z = lam`). -/
lemma cauchyRes_apply_eigen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
    (H : IsResolventOn T U R) {c : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere c r ⊆ U)
    (hRc : ContinuousOn R (sphere c r)) {z lam : ℂ} (hz : dist z c < r) (hlam : dist lam c < r)
    (u : D) (hu : T u = lam • (u : E)) :
    cauchyRes R c r z (u : E) = 0 := by
  have hzero_ne : ∀ w : ℂ, dist w c < r → w ≠ lam → cauchyRes R c r w (u : E) = 0 := by
    intro w hw hne_wl
    have hne_w : ∀ ζ ∈ sphere c r, ζ - w ≠ 0 := by
      intro ζ hζ h; rw [sub_eq_zero] at h; subst h; rw [mem_sphere] at hζ; linarith only [hζ, hw]
    have hne_l : ∀ ζ ∈ sphere c r, ζ - lam ≠ 0 := by
      intro ζ hζ h; rw [sub_eq_zero] at h; subst h; rw [mem_sphere] at hζ; linarith only [hζ, hlam]
    have hR_eig : ∀ ζ ∈ sphere c r, R ζ (u : E) = (ζ - lam)⁻¹ • (u : E) := by
      intro ζ hζ
      have h1 := H.left ζ (hS hζ) u
      rw [hu, ← sub_smul, map_smul] at h1
      have h2 := congrArg ((ζ - lam)⁻¹ • ·) h1
      simpa only [smul_smul, inv_mul_cancel₀ (hne_l ζ hζ), one_smul] using h2
    have hφw : ContinuousOn (fun ζ => (ζ - w)⁻¹) (sphere c r) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hne_w
    have hφl : ContinuousOn (fun ζ => (ζ - lam)⁻¹) (sphere c r) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hne_l
    have hint_R : CircleIntegrable (fun ζ => (ζ - w)⁻¹ • R ζ) c r :=
      (hφw.smul hRc).circleIntegrable hr.le
    have hpt : EqOn (fun ζ => ((ζ - w)⁻¹ • R ζ) (u : E))
        (fun ζ => (w - lam)⁻¹ • ((ζ - w)⁻¹ • (u : E) - (ζ - lam)⁻¹ • (u : E))) (sphere c r) := by
      intro ζ hζ
      simp only [smul_apply, hR_eig ζ hζ, smul_smul, ← sub_smul]
      congr 1
      have hwl : w - lam ≠ 0 := sub_ne_zero.mpr hne_wl
      field_simp [hne_w ζ hζ, hne_l ζ hζ, hwl]
      ring
    have hev : (∮ ζ in C(c, r), (ζ - w)⁻¹ • R ζ) (u : E) =
        ∮ ζ in C(c, r), ((ζ - w)⁻¹ • R ζ) (u : E) :=
      (clm_circleIntegral (ContinuousLinearMap.apply ℂ E (u : E)) hint_R).symm
    have hi1 : CircleIntegrable (fun ζ => (ζ - w)⁻¹ • (u : E)) c r :=
      (hφw.smul continuousOn_const).circleIntegrable hr.le
    have hi2 : CircleIntegrable (fun ζ => (ζ - lam)⁻¹ • (u : E)) c r :=
      (hφl.smul continuousOn_const).circleIntegrable hr.le
    unfold cauchyRes
    simp only [smul_apply]
    rw [hev, circleIntegral.integral_congr hr.le hpt, circleIntegral.integral_smul,
      circleIntegral.integral_sub hi1 hi2,
      circleIntegral.integral_smul_const, circleIntegral.integral_smul_const,
      circleIntegral_sub_inv_in hw, circleIntegral_sub_inv_in hlam, sub_self, smul_zero, smul_zero]
  by_cases hzl : z = lam
  · subst hzl
    -- Use continuity of `w ↦ cauchyRes R c r w u` at `z` along `z + δ / (n + 1)`
    have hcont : ContinuousAt (fun w => cauchyRes R c r w (u : E)) z :=
      ((ContinuousLinearMap.apply ℂ E (u : E)).continuous.continuousAt).comp
        (differentiableAt_cauchyRes hr.le hRc (by rw [mem_sphere]; exact hz.ne)).continuousAt
    let seq : ℕ → ℂ := fun n => z + (((r - dist z c) / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ)
    have hgap : 0 < r - dist z c := sub_pos.mpr hz
    have htend : Tendsto seq atTop (𝓝 z) := by
      have h0 : Tendsto (fun n : ℕ => ((r - dist z c) / (2 * ((n : ℝ) + 1)) : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (r - dist z c) / 2 * ((n : ℝ) + 1)⁻¹) atTop (𝓝 ((r - dist z c) / 2 * 0)) :=
          tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [mul_zero] at h1
        exact h1.congr fun n => by
          have hne_n : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne_n]
      have h2 := tendsto_const_nhds (x := z) |>.add (Complex.continuous_ofReal.continuousAt.tendsto.comp h0)
      rw [Complex.ofReal_zero, add_zero] at h2
      exact h2
    have hval : ∀ n, cauchyRes R c r (seq n) (u : E) = 0 := fun n => by
      have hpos_n : 0 < (r - dist z c) / (2 * ((n : ℝ) + 1)) := by positivity
      have hlt_n : (r - dist z c) / (2 * ((n : ℝ) + 1)) < r - dist z c := by
        rw [div_lt_iff₀ (by positivity)]
        have hge2 : (2 : ℝ) ≤ 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith only [hgap, hge2]
      refine hzero_ne (seq n) ?_ ?_
      · calc dist (seq n) c ≤ dist (seq n) z + dist z c := dist_triangle _ _ _
          _ = (r - dist z c) / (2 * ((n : ℝ) + 1)) + dist z c := by
              rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_n]
          _ < (r - dist z c) + dist z c := by linarith only [hlt_n]
          _ = r := sub_add_cancel r _
      · intro h0
        have h1 : (((r - dist z c) / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) = 0 := by
          simpa [seq] using h0
        exact hpos_n.ne' (Complex.ofReal_eq_zero.mp h1)
    have hlim : Tendsto (fun n => cauchyRes R c r (seq n) (u : E)) atTop (𝓝 (cauchyRes R c r z (u : E))) :=
      hcont.tendsto.comp htend
    have hlim0 : Tendsto (fun n => cauchyRes R c r (seq n) (u : E)) atTop (𝓝 (0 : E)) := by
      simp only [hval]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hlim0
  · exact hzero_ne z hz hzl

/-- Uniform half-disc operator norm bound for `cauchyRes`: if `‖R ζ‖ ≤ M` on `sphere c r` and
`dist z c ≤ r / 2`, then `‖cauchyRes R c r z‖ ≤ 2 * M`. -/
lemma norm_cauchyRes_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {R : ℂ → E →L[ℂ] E} {c z : ℂ} {r M : ℝ} (hr : 0 < r) (_hM : 0 ≤ M)
    (hbd : ∀ ζ ∈ sphere c r, ‖R ζ‖ ≤ M) (hz : dist z c ≤ r / 2) :
    ‖cauchyRes R c r z‖ ≤ 2 * M := by
  unfold cauchyRes
  rw [norm_smul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hpt : ∀ ζ ∈ sphere c r, ‖(ζ - z)⁻¹ • R ζ‖ ≤ (2 / r) * M := by
    intro ζ hζ
    have hdist : r / 2 ≤ ‖ζ - z‖ := by
      have h1 : r = dist ζ c := (mem_sphere.mp hζ).symm
      have h2 : dist ζ c ≤ dist ζ z + dist z c := dist_triangle ζ z c
      rw [← h1, dist_eq_norm ζ z] at h2
      linarith only [h2, hz]
    have hinv : ‖(ζ - z)⁻¹‖ ≤ 2 / r := by
      rw [norm_inv]
      have h1 : (‖ζ - z‖)⁻¹ ≤ (r / 2)⁻¹ := inv_anti₀ (half_pos hr) hdist
      rwa [inv_div] at h1
    rw [norm_smul]
    exact mul_le_mul hinv (hbd ζ hζ) (norm_nonneg _) (by positivity)
  have hint := circleIntegral.norm_integral_le_of_norm_le_const hr.le hpt
  calc (2 * Real.pi)⁻¹ * ‖∮ ζ in C(c, r), (ζ - z)⁻¹ • R ζ‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * ((2 / r) * M)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 2 * M := by field_simp [Real.pi_pos.ne', hr.ne']

/-- Zero-cutoff cold trace bound at `x = 0` for any `u : ouDomain ha` solving `commonOp u =ᵐ f`
with continuous `f` on `[0, ∞)`, proved by `FuelClassical.commonOp_classical_ae` and
`CentralSp.coldK_of_ode_Icc` on `[0, a^{-1/2}]`. -/
lemma cold_u0_bound_of_commonOp {a ν K : ℝ} (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {V : ℝ → ℝ} (hV : Measurable V) (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K) (hVc : Continuous V)
    (u : ouDomain (lt_of_lt_of_le one_pos ha1)) {f : ℝ → ℂ} (hf : ContinuousOn f (Ici 0))
    (hae : (commonOp (lt_of_lt_of_le one_pos ha1) hν1 hν2 V hV hK0 hK u : ℝ → ℂ) =ᵐ[ouMeasure a] f) :
    ‖ouRep (lt_of_lt_of_le one_pos ha1) (u : Lp ℂ 2 (ouMeasure a)) 0‖ ≤
      4 * (a + 1) * ‖(u : Lp ℂ 2 (ouMeasure a))‖ +
      12 * Real.sqrt (∫ s in Ioc 0 (a ^ (-(1 / 2 : ℝ))),
        ‖f s - (V s : ℂ) * ouRep (lt_of_lt_of_le one_pos ha1) (u : Lp ℂ 2 (ouMeasure a)) s‖ ^ 2) := by
  have ha : 0 < a := lt_of_lt_of_le one_pos ha1
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  set b : ℝ := a ^ (-(1 / 2 : ℝ))
  have hb0 : 0 < b := Real.rpow_pos_of_pos ha _
  have hb1 : b ≤ 1 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    rwa [Real.rpow_zero] at h1
  have hb_sq : a * b ^ 2 = 1 := by
    simp only [b, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ ha.ne']
  have hinv_sb : (Real.sqrt b)⁻¹ ≤ a + 1 := by
    have h1 : Real.sqrt b = a ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le]; norm_num
    rw [h1, ← Real.rpow_neg ha.le, neg_neg]
    have h2 := (Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one a)
    linarith only [h2]
  -- Continuity of `g := f - V * ouRep u` on `Icc 0 b`
  have hform := mem_formDomain_of_ouDomain ha u
  have huc : ContinuousOn (ouRep ha (u : Lp ℂ 2 (ouMeasure a))) (Ici 0) := (ouRep_spec ha hform).1
  have hudc : ContinuousOn (ouRepD ha (u : Lp ℂ 2 (ouMeasure a))) (Ici 0) := (ouRep_domain ha u).1
  have hgc : ContinuousOn (fun s => f s - (V s : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) s) (Icc 0 b) :=
    (hf.sub ((Complex.continuous_ofReal.comp hVc).continuousOn.mul huc)).mono Icc_subset_Ici_self
  have hgnorm_int : IntegrableOn (fun s => ‖f s - (V s : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) s‖ ^ 2) (Ioc 0 b) :=
    (hgc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  -- Helper for real/imaginary parts via `commonOp_classical_ae` + `coldK_of_ode_Icc`
  have hpart : ∀ (proj : ℂ →L[ℝ] ℝ) (hproj_le : ∀ z : ℂ, |proj z| ≤ ‖z‖),
      |proj (ouRep ha (u : Lp ℂ 2 (ouMeasure a)) 0)| ≤
        2 * (a + 1) * ‖(u : Lp ℂ 2 (ouMeasure a))‖ +
        6 * Real.sqrt (∫ s in Ioc 0 b,
          ‖f s - (V s : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) s‖ ^ 2) := by
    intro proj hproj_le
    let w : ℝ → ℝ := fun x => proj (ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x)
    let w' : ℝ → ℝ := fun x => proj (ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x)
    let h : ℝ → ℝ := fun x => proj (f x - (V x : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x)
    let w'' : ℝ → ℝ := fun x => ν⁻¹ * (a * x * w' x + h x)
    have hwc : ContinuousOn w (Icc 0 b) :=
      proj.continuous.comp_continuousOn (huc.mono Icc_subset_Ici_self)
    have hw'c : ContinuousOn w' (Icc 0 b) :=
      proj.continuous.comp_continuousOn (hudc.mono Icc_subset_Ici_self)
    have hhc : ContinuousOn h (Icc 0 b) := proj.continuous.comp_continuousOn hgc
    have hw''c : ContinuousOn w'' (Icc 0 b) :=
      continuousOn_const.mul (((continuousOn_const.mul continuousOn_id).mul hw'c).add hhc)
    have hw_d : ∀ x ∈ Ioo 0 b, HasDerivAt w (w' x) x := fun x hx =>
      proj.hasFDerivAt.comp_hasDerivAt x ((ouRep_domain ha u).2.2.1 x hx.1)
    have hw'_d : ∀ x ∈ Ioo 0 b, HasDerivAt w' (w'' x) x := fun x hx => by
      have hd := commonOp_classical_ae ha hν1 hν2 hV hK0 hK hVc u hf hae hx.1
      have hd2 := proj.hasFDerivAt.comp_hasDerivAt x hd
      refine hd2.congr_deriv ?_
      have hlin : ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x +
            f x - (V x : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x)) =
          ν⁻¹ • ((a * x) • ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x +
            (f x - (V x : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x)) := by
        simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul]
        ring
      rw [hlin, proj.map_smul, proj.map_add, proj.map_smul]
      rfl
    have hw'0 : w' 0 = 0 := by simp only [w', (ouRep_domain ha u).2.1, map_zero]
    have hode_eq : ∀ s, (ν⁻¹)⁻¹ * w'' s - a * s * w' s = h s := fun s => by
      simp only [w'', inv_inv]; field_simp [hν0.ne']; ring
    -- Pointwise Volterra bound on `Icc 0 b`
    have hvol : ∀ ξ ∈ Icc 0 b, |w ξ - w 0| ≤
        6 * Real.sqrt (∫ s in Ioc 0 b,
          ‖f s - (V s : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) s‖ ^ 2) := by
      intro ξ hξ
      have hrep := (CentralSp.coldK_of_ode_Icc (a := a) (L := ν⁻¹) (inv_ne_zero hν0.ne') hb0.le
        hwc hw'c hw''c hw_d hw'_d hw'0 hξ).2
      have hsub_eq : w ξ - w 0 = coldK a ν⁻¹ h ξ := by
        have hfn : (fun s => (ν⁻¹)⁻¹ * w'' s - a * s * w' s) = h := funext hode_eq
        rw [hfn] at hrep; linarith only [hrep]
      rw [hsub_eq]
      have hinner : ∀ t ∈ Icc 0 b, |∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * h s| ≤
          Real.sqrt b * Real.sqrt (∫ s in Ioc 0 b,
            ‖f s - (V s : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) s‖ ^ 2) := by
        intro t ht
        have h1 : |∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * h s| ≤ ∫ s in Ioc 0 b, |h s| := by
          rw [intervalIntegral.integral_of_le ht.1, ← Real.norm_eq_abs]
          calc ‖∫ s in Ioc 0 t, gw (a * ν⁻¹) s * h s‖
              ≤ ∫ s in Ioc 0 t, ‖gw (a * ν⁻¹) s * h s‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ s in Ioc 0 t, |h s| := by
                refine setIntegral_mono_on
                  ((((continuous_gw _).continuousOn.mul hhc).norm.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                  ((hhc.abs.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                  measurableSet_Ioc fun s _ => ?_
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos _ _)]
                exact mul_le_of_le_one_left (abs_nonneg _) (gw_le_one' (by positivity) s)
            _ ≤ ∫ s in Ioc 0 b, |h s| :=
                setIntegral_mono_set (hhc.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                  ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ _ => abs_nonneg _))
                  (Eventually.of_forall (Ioc_subset_Ioc_right ht.2))
        have hcs : ∫ s in Ioc 0 b, |h s| ≤
            Real.sqrt b * Real.sqrt (∫ s in Ioc 0 b, (h s) ^ 2) := by
          have hi1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 b) := integrableOn_const (by simp)
          have hsq_i : IntegrableOn (fun s => (h s) ^ 2) (Ioc 0 b) :=
            (hhc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
          have hcs0 := AgmonScalar.integral_mul_le_sqrt (μ := volume.restrict (Ioc 0 b))
            (u := fun _ => (1 : ℝ)) (v := fun s => |h s|)
            (fun _ => zero_le_one) (fun _ => abs_nonneg _)
            aestronglyMeasurable_const
            ((hhc.abs.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self)
            (by simp only [one_pow]; exact hi1) (by simp only [sq_abs]; exact hsq_i)
          have h1v : ∫ s in Ioc 0 b, (1 : ℝ) ^ 2 = b := by
            simp [Real.volume_real_Ioc_of_le hb0.le]
          simpa only [one_mul, sq_abs, h1v] using hcs0
        have hle_gn : ∫ s in Ioc 0 b, (h s) ^ 2 ≤
            ∫ s in Ioc 0 b, ‖f s - (V s : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) s‖ ^ 2 := by
          refine setIntegral_mono_on ((hhc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            hgnorm_int measurableSet_Ioc fun s _ => ?_
          rw [← sq_abs (h s)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hproj_le _) 2
        exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle_gn) (Real.sqrt_nonneg _)))
      unfold coldK
      rw [← Real.norm_eq_abs]
      have houter := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ξ)
        (C := 6 * Real.sqrt b * Real.sqrt (∫ s in Ioc 0 b,
          ‖f s - (V s : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) s‖ ^ 2))
        (f := fun t => ν⁻¹ * expSq (a * ν⁻¹ / 2) t * ∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * h s)
        fun t ht => by
          rw [uIoc_of_le hξ.1] at ht
          have ht_b : t ∈ Icc 0 b := ⟨ht.1.le, ht.2.trans hξ.2⟩
          have hexp_pos : 0 < expSq (a * ν⁻¹ / 2) t := exp_pos _
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0),
            abs_of_pos hexp_pos]
          have hν_le2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
          have hexp3 : expSq (a * ν⁻¹ / 2) t ≤ 3 := by
            unfold expSq
            have hle1 : a * ν⁻¹ / 2 * t ^ 2 ≤ 1 := by
              have ht2 : t ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ht.1.le ht_b.2 2
              calc a * ν⁻¹ / 2 * t ^ 2 ≤ a * 2 / 2 * b ^ 2 := by
                    have h1 : a * ν⁻¹ / 2 ≤ a * 2 / 2 := by nlinarith only [ha, hν_le2]
                    exact mul_le_mul h1 ht2 (sq_nonneg t) (by positivity)
                _ = a * b ^ 2 := by ring
                _ = 1 := hb_sq
            exact (exp_le_exp.mpr hle1).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
          calc ν⁻¹ * expSq (a * ν⁻¹ / 2) t * |∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * h s|
              ≤ (2 * 3) * (Real.sqrt b * Real.sqrt (∫ s in Ioc 0 b,
                  ‖f s - (V s : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) s‖ ^ 2)) :=
                mul_le_mul (mul_le_mul hν_le2 hexp3 (exp_pos _).le two_pos.le) (hinner t ht_b)
                  (abs_nonneg _) (by positivity)
            _ = 6 * Real.sqrt b * Real.sqrt (∫ s in Ioc 0 b,
                  ‖f s - (V s : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) s‖ ^ 2) := by ring
      rw [sub_zero, abs_of_nonneg hξ.1] at houter
      have hξb : ξ * Real.sqrt b ≤ 1 := by
        have hsb1 : Real.sqrt b ≤ 1 := (Real.sqrt_le_sqrt hb1).trans_eq Real.sqrt_one
        exact (mul_le_mul (hξ.2.trans hb1) hsb1 (Real.sqrt_nonneg _) zero_le_one).trans_eq (mul_one 1)
      calc ‖∫ t in (0 : ℝ)..ξ, ν⁻¹ * expSq (a * ν⁻¹ / 2) t * ∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * h s‖
          ≤ 6 * Real.sqrt b * Real.sqrt (∫ s in Ioc 0 b,
              ‖f s - (V s : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) s‖ ^ 2) * ξ := houter
        _ = 6 * (ξ * Real.sqrt b) * Real.sqrt (∫ s in Ioc 0 b,
              ‖f s - (V s : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) s‖ ^ 2) := by ring
        _ ≤ 6 * 1 * Real.sqrt (∫ s in Ioc 0 b,
              ‖f s - (V s : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) s‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξb (by norm_num)) (Real.sqrt_nonneg _)
        _ = 6 * Real.sqrt (∫ s in Ioc 0 b,
              ‖f s - (V s : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) s‖ ^ 2) := by ring
    -- Average `|w 0| ≤ |w ξ| + |w ξ - w 0|` over `ξ ∈ Ioc 0 b`
    set M_vol : ℝ := 6 * Real.sqrt (∫ s in Ioc 0 b,
      ‖f s - (V s : ℂ) * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) s‖ ^ 2)
    have havg : b * |w 0| ≤ (∫ ξ in Ioc 0 b, |w ξ|) + b * M_vol := by
      have hi_w : IntegrableOn (fun ξ => |w ξ|) (Ioc 0 b) :=
        hwc.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hi_c : IntegrableOn (fun _ : ℝ => M_vol) (Ioc 0 b) := integrableOn_const (by simp)
      have hi_0 : IntegrableOn (fun _ : ℝ => |w 0|) (Ioc 0 b) := integrableOn_const (by simp)
      have hle := setIntegral_mono_on hi_0 (hi_w.add hi_c) measurableSet_Ioc fun ξ hξ => by
        have htri : |w 0| ≤ |w ξ| + |w ξ - w 0| := by
          have := abs_sub_le (w 0) (w ξ) 0
          rw [sub_zero, sub_zero, abs_sub_comm] at this; linarith only [this]
        exact htri.trans (add_le_add le_rfl (hvol ξ ⟨hξ.1.le, hξ.2⟩))
      change ∫ _ in Ioc 0 b, |w 0| ≤ ∫ ξ in Ioc 0 b, (|w ξ| + M_vol) at hle
      rw [integral_add hi_w hi_c] at hle
      simpa [Real.volume_real_Ioc_of_le hb0.le] using hle
    -- Cauchy–Schwarz on `∫_{Ioc 0 b} |w ξ| ≤ √b * √(∫_{Ioc 0 b} (w ξ)^2) ≤ √b * 2 * ‖u‖`
    have hw_L2 : ∫ ξ in Ioc 0 b, |w ξ| ≤ 2 * Real.sqrt b * ‖(u : Lp ℂ 2 (ouMeasure a))‖ := by
      have hi1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 b) := integrableOn_const (by simp)
      have hw2_i : IntegrableOn (fun ξ => (w ξ) ^ 2) (Ioc 0 b) :=
        (hwc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hcs0 := AgmonScalar.integral_mul_le_sqrt (μ := volume.restrict (Ioc 0 b))
        (u := fun _ => (1 : ℝ)) (v := fun ξ => |w ξ|)
        (fun _ => zero_le_one) (fun _ => abs_nonneg _)
        aestronglyMeasurable_const
        ((hwc.abs.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self)
        (by simp only [one_pow]; exact hi1) (by simp only [sq_abs]; exact hw2_i)
      have h1v : ∫ ξ in Ioc 0 b, (1 : ℝ) ^ 2 = b := by simp [Real.volume_real_Ioc_of_le hb0.le]
      have hcs : ∫ ξ in Ioc 0 b, |w ξ| ≤ Real.sqrt b * Real.sqrt (∫ ξ in Ioc 0 b, (w ξ) ^ 2) := by
        simpa only [one_mul, sq_abs, h1v] using hcs0
      have hu_norm_sq : ‖(u : Lp ℂ 2 (ouMeasure a))‖ ^ 2 =
          ∫ ξ in Ioi 0, gw a ξ * ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) ξ‖ ^ 2 := by
        rw [norm_sq_eq_integral]
        have hae_u : (fun ξ => ‖(u : Lp ℂ 2 (ouMeasure a)) ξ‖ ^ 2) =ᵐ[ouMeasure a]
            fun ξ => ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) ξ‖ ^ 2 := by
          filter_upwards [(ouRep_spec ha hform).2.1] with ξ hξ; rw [hξ]
        rw [integral_congr_ae hae_u, integral_ouMeasure_real]
        refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ => ?_
        rw [show ouW a ξ = gw a ξ by unfold ouW gw; congr 1; ring]
      have hu_int : IntegrableOn (fun ξ => gw a ξ * ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) ξ‖ ^ 2) (Ioi 0) := by
        have h1 : Integrable (fun ξ => ‖(u : Lp ℂ 2 (ouMeasure a)) ξ‖ ^ 2) (ouMeasure a) :=
          (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
        have hae_u : (fun ξ => ‖(u : Lp ℂ 2 (ouMeasure a)) ξ‖ ^ 2) =ᵐ[ouMeasure a]
            fun ξ => ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) ξ‖ ^ 2 := by
          filter_upwards [(ouRep_spec ha hform).2.1] with ξ hξ; rw [hξ]
        have h2 := h1.congr hae_u
        unfold ouMeasure at h2
        rw [integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h2
        have h2' : IntegrableOn (fun ξ => ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) ξ‖ ^ 2 *
            (ENNReal.ofReal (ouW a ξ)).toReal) (Ioi 0) := ⟨h2.1, h2.2⟩
        refine h2'.congr_fun (fun ξ _ => ?_) measurableSet_Ioi
        dsimp only
        rw [ENNReal.toReal_ofReal (ouW_pos a ξ).le,
          show ouW a ξ = gw a ξ by unfold ouW gw; congr 1; ring, mul_comm]
      have hsq_le : ∫ ξ in Ioc 0 b, (w ξ) ^ 2 ≤ 4 * ‖(u : Lp ℂ 2 (ouMeasure a))‖ ^ 2 := by
        rw [hu_norm_sq, ← integral_const_mul]
        have hsub_le : ∫ ξ in Ioc 0 b, 4 * (gw a ξ * ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) ξ‖ ^ 2) ≤
            ∫ ξ in Ioi 0, 4 * (gw a ξ * ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) ξ‖ ^ 2) :=
          setIntegral_mono_set (hu_int.const_mul 4)
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun ξ _ =>
              mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (mul_nonneg (gw_pos a ξ).le (sq_nonneg _))))
            (Eventually.of_forall Ioc_subset_Ioi_self)
        refine (setIntegral_mono_on hw2_i ((hu_int.mono_set Ioc_subset_Ioi_self).const_mul 4)
          measurableSet_Ioc fun ξ hξ => ?_).trans hsub_le
        have hgw4 : (1 : ℝ) ≤ 4 * gw a ξ := by
          have hle1 : a * ξ ^ 2 / 2 ≤ 1 := by
            have hξ2 : ξ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hξ.1.le hξ.2 2
            calc a * ξ ^ 2 / 2 ≤ a * b ^ 2 / 2 := by nlinarith only [ha, hξ2]
              _ = 1 / 2 := by rw [hb_sq]
              _ ≤ 1 := by norm_num
          have h1 : exp (-1) ≤ gw a ξ := by unfold gw; apply exp_le_exp.mpr; linarith only [hle1]
          have he : exp 1 ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
          have h4 : (1 : ℝ) ≤ 4 * exp (-1) := by
            rw [exp_neg]; have := mul_inv_cancel₀ (exp_pos 1).ne'
            have := mul_le_mul_of_nonneg_right he (inv_nonneg.mpr (exp_pos 1).le)
            linarith only [this, mul_inv_cancel₀ (exp_pos 1).ne']
          linarith only [h4, mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)]
        have hw_le_n : (w ξ) ^ 2 ≤ ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) ξ‖ ^ 2 := by
          rw [← sq_abs (w ξ)]; exact pow_le_pow_left₀ (abs_nonneg _) (hproj_le _) 2
        calc (w ξ) ^ 2 = 1 * (w ξ) ^ 2 := (one_mul _).symm
          _ ≤ (4 * gw a ξ) * ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) ξ‖ ^ 2 :=
              mul_le_mul hgw4 hw_le_n (sq_nonneg _) (by positivity)
          _ = 4 * (gw a ξ * ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) ξ‖ ^ 2) := by ring
      have hrt : Real.sqrt (∫ ξ in Ioc 0 b, (w ξ) ^ 2) ≤ 2 * ‖(u : Lp ℂ 2 (ouMeasure a))‖ := by
        calc Real.sqrt (∫ ξ in Ioc 0 b, (w ξ) ^ 2)
            ≤ Real.sqrt (4 * ‖(u : Lp ℂ 2 (ouMeasure a))‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
          _ = Real.sqrt ((2 * ‖(u : Lp ℂ 2 (ouMeasure a))‖) ^ 2) := by congr 1; ring
          _ = 2 * ‖(u : Lp ℂ 2 (ouMeasure a))‖ := Real.sqrt_sq (by positivity)
      calc ∫ ξ in Ioc 0 b, |w ξ| ≤ Real.sqrt b * (2 * ‖(u : Lp ℂ 2 (ouMeasure a))‖) :=
            hcs.trans (mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _))
        _ = 2 * Real.sqrt b * ‖(u : Lp ℂ 2 (ouMeasure a))‖ := by ring
    -- Divide by `b`
    have hdiv : |w 0| ≤ 2 * (Real.sqrt b)⁻¹ * ‖(u : Lp ℂ 2 (ouMeasure a))‖ + M_vol := by
      have h1 : b * |w 0| ≤ b * (2 * (Real.sqrt b)⁻¹ * ‖(u : Lp ℂ 2 (ouMeasure a))‖ + M_vol) := by
        have hbs : b * (Real.sqrt b)⁻¹ = Real.sqrt b := by
          have := Real.mul_self_sqrt hb0.le
          field_simp [(Real.sqrt_pos.mpr hb0).ne']
          linarith only [this]
        calc b * |w 0| ≤ 2 * Real.sqrt b * ‖(u : Lp ℂ 2 (ouMeasure a))‖ + b * M_vol :=
              havg.trans (add_le_add hw_L2 le_rfl)
          _ = b * (2 * (Real.sqrt b)⁻¹ * ‖(u : Lp ℂ 2 (ouMeasure a))‖ + M_vol) := by
              rw [mul_add, show b * (2 * (Real.sqrt b)⁻¹ * ‖(u : Lp ℂ 2 (ouMeasure a))‖) =
                2 * (b * (Real.sqrt b)⁻¹) * ‖(u : Lp ℂ 2 (ouMeasure a))‖ by ring, hbs]
      exact le_of_mul_le_mul_left h1 hb0
    exact hdiv.trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_sb two_pos.le) (norm_nonneg _)) le_rfl)
  have hre := hpart Complex.reCLM Complex.abs_re_le_norm
  have him := hpart Complex.imCLM Complex.abs_im_le_norm
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  have hnorm_le : ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) 0‖ ≤
      |(ouRep ha (u : Lp ℂ 2 (ouMeasure a)) 0).re| + |(ouRep ha (u : Lp ℂ 2 (ouMeasure a)) 0).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  linarith only [hnorm_le, hre, him]

/-- `L²(ouMeasure a)`-to-weighted-sup bound for `coldK a ν⁻¹` on `Icc 0 x_c` (`x_c ≤ 1`). -/
lemma coldK_L2_weighted_bound {a ν x_c : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hxc0 : 0 ≤ x_c) (hxc1 : x_c ≤ 1) {h : ℝ → ℝ} (hhc : ContinuousOn h (Icc 0 x_c))
    {x : ℝ} (hx : x ∈ Icc 0 x_c) :
    gw (a / ν) x * |coldK a ν⁻¹ h x| ≤ 2 * Real.sqrt (∫ s in Ioc 0 x_c, gw a s * (h s) ^ 2) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hν_le2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
  have hgw_eq : a * ν⁻¹ = a / ν := by ring
  -- Inner integral bound: `|∫_0^t gw (a/ν) s * h s| ≤ √(∫_{Ioc 0 x_c} gw a s * (h s)^2)`
  have hinner : ∀ t ∈ Icc 0 x, |∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * h s| ≤
      Real.sqrt (∫ s in Ioc 0 x_c, gw a s * (h s) ^ 2) := by
    intro t ht
    have ht_xc : t ≤ x_c := ht.2.trans hx.2
    have h1 : |∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * h s| ≤ ∫ s in Ioc 0 x_c, gw (a / ν) s * |h s| := by
      rw [intervalIntegral.integral_of_le ht.1, ← Real.norm_eq_abs]
      calc ‖∫ s in Ioc 0 t, gw (a * ν⁻¹) s * h s‖
          ≤ ∫ s in Ioc 0 t, ‖gw (a * ν⁻¹) s * h s‖ := norm_integral_le_integral_norm _
        _ = ∫ s in Ioc 0 t, gw (a / ν) s * |h s| := by
            refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gw_pos _ _), hgw_eq]
        _ ≤ ∫ s in Ioc 0 x_c, gw (a / ν) s * |h s| :=
            setIntegral_mono_set
              (((continuous_gw _).continuousOn.mul hhc.abs).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ _ =>
                mul_nonneg (gw_pos _ _).le (abs_nonneg _)))
              (Eventually.of_forall (Ioc_subset_Ioc_right ht_xc))
    -- Cauchy–Schwarz with `f₁(s) = gw (a/ν) s / √(gw a s)` and `f₂(s) = √(gw a s) * |h s|`
    let f₁ : ℝ → ℝ := fun s => gw (a / ν) s / Real.sqrt (gw a s)
    let f₂ : ℝ → ℝ := fun s => Real.sqrt (gw a s) * |h s|
    have hf₁c : ContinuousOn f₁ (Icc 0 x_c) :=
      (continuous_gw _).continuousOn.div (Real.continuous_sqrt.comp (continuous_gw a)).continuousOn
        fun s _ => (Real.sqrt_pos.mpr (gw_pos a s)).ne'
    have hf₂c : ContinuousOn f₂ (Icc 0 x_c) :=
      (Real.continuous_sqrt.comp (continuous_gw a)).continuousOn.mul hhc.abs
    have hprod_eq : ∀ s, gw (a / ν) s * |h s| = f₁ s * f₂ s := fun s => by
      simp only [f₁, f₂]
      have hsp : Real.sqrt (gw a s) ≠ 0 := (Real.sqrt_pos.mpr (gw_pos a s)).ne'
      field_simp [hsp]
    have hcs0 := AgmonScalar.integral_mul_le_sqrt (μ := volume.restrict (Ioc 0 x_c)) (u := f₁) (v := f₂)
      (fun s => div_nonneg (gw_pos _ _).le (Real.sqrt_nonneg _))
      (fun s => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
      ((hf₁c.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self)
      ((hf₂c.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self)
      ((hf₁c.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hf₂c.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    have hf₁_sq_le : ∫ s in Ioc 0 x_c, (f₁ s) ^ 2 ≤ 1 := by
      have hpt : ∀ s ∈ Ioc 0 x_c, (f₁ s) ^ 2 ≤ 1 := fun s _ => by
        simp only [f₁, div_pow, Real.sq_sqrt (gw_pos a s).le]
        rw [div_le_one (gw_pos a s)]
        unfold gw
        rw [← exp_nat_mul, exp_le_exp]
        have h2ν : (1 : ℝ) ≤ 2 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
        have h2a : a ≤ 2 * (a / ν) := by
          have := mul_le_mul_of_nonneg_left h2ν ha.le
          linarith only [this, show a * (2 / ν) = 2 * (a / ν) by ring]
        nlinarith only [h2a, sq_nonneg s]
      have h1_i : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 x_c) := integrableOn_const (by simp)
      have hle := setIntegral_mono_on ((hf₁c.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        h1_i measurableSet_Ioc hpt
      simpa [Real.volume_real_Ioc_of_le hxc0] using hle.trans (by simpa [Real.volume_real_Ioc_of_le hxc0] using hxc1)
    have hf₂_sq_eq : (fun s => (f₂ s) ^ 2) = fun s => gw a s * (h s) ^ 2 := by
      ext s; simp only [f₂, mul_pow, Real.sq_sqrt (gw_pos a s).le, sq_abs]
    have hcs : ∫ s in Ioc 0 x_c, gw (a / ν) s * |h s| ≤ Real.sqrt (∫ s in Ioc 0 x_c, gw a s * (h s) ^ 2) := by
      simp_rw [hprod_eq]
      have hrt1 : Real.sqrt (∫ s in Ioc 0 x_c, (f₁ s) ^ 2) ≤ 1 :=
        (Real.sqrt_le_sqrt hf₁_sq_le).trans_eq Real.sqrt_one
      calc ∫ s in Ioc 0 x_c, f₁ s * f₂ s
          ≤ Real.sqrt (∫ s in Ioc 0 x_c, (f₁ s) ^ 2) * Real.sqrt (∫ s in Ioc 0 x_c, (f₂ s) ^ 2) := by
            simpa only [Real.norm_eq_abs, sq_abs] using hcs0
        _ ≤ 1 * Real.sqrt (∫ s in Ioc 0 x_c, gw a s * (h s) ^ 2) := by
            rw [hf₂_sq_eq]; exact mul_le_mul_of_nonneg_right hrt1 (Real.sqrt_nonneg _)
        _ = Real.sqrt (∫ s in Ioc 0 x_c, gw a s * (h s) ^ 2) := one_mul _
    exact h1.trans hcs
  -- Outer integral: pull `gw (a / ν) x` inside and use `gw (a/ν) x * expSq (a/(2ν)) t ≤ 1` for `t ≤ x`
  unfold coldK
  rw [← abs_of_pos (gw_pos (a / ν) x), ← abs_mul, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (C := 2 * Real.sqrt (∫ s in Ioc 0 x_c, gw a s * (h s) ^ 2))
    (f := fun t => gw (a / ν) x * (ν⁻¹ * expSq (a * ν⁻¹ / 2) t * ∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * h s))
    fun t ht => by
      rw [uIoc_of_le hx.1] at ht
      have ht_x : t ∈ Icc 0 x := ⟨ht.1.le, ht.2⟩
      have hexp_pos : 0 < expSq (a * ν⁻¹ / 2) t := exp_pos _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (gw_pos _ _),
        abs_of_pos (inv_pos.mpr hν0), abs_of_pos hexp_pos]
      have hge_le1 : gw (a / ν) x * expSq (a * ν⁻¹ / 2) t ≤ 1 := by
        unfold gw expSq
        rw [← exp_add, exp_le_one_iff]
        have ht2 : t ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ ht.1.le ht.2 2
        have hpos_a : 0 < a / ν / 2 := by positivity
        have heq : -(a / ν * x ^ 2) / 2 + a * ν⁻¹ / 2 * t ^ 2 = -(a / ν / 2) * (x ^ 2 - t ^ 2) := by ring
        rw [heq]; nlinarith only [hpos_a, ht2]
      calc gw (a / ν) x * (ν⁻¹ * expSq (a * ν⁻¹ / 2) t * |∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * h s|)
          = ν⁻¹ * (gw (a / ν) x * expSq (a * ν⁻¹ / 2) t) * |∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * h s| := by ring
        _ ≤ (2 * 1) * Real.sqrt (∫ s in Ioc 0 x_c, gw a s * (h s) ^ 2) :=
            mul_le_mul (mul_le_mul hν_le2 hge_le1 (mul_nonneg (gw_pos _ _).le hexp_pos.le) two_pos.le)
              (hinner t ht_x) (abs_nonneg _) (by positivity)
        _ = 2 * Real.sqrt (∫ s in Ioc 0 x_c, gw a s * (h s) ^ 2) := by ring
  rw [sub_zero, abs_of_nonneg hx.1] at houter
  exact houter.trans (mul_le_of_le_one_right (by positivity) (hx.2.trans hxc1))

/-- Standalone real Volterra weighted-supremum absorption lemma on `Icc 0 x_c` (`ampdiagv4:cold`). -/
lemma cold_volterra_sup_bound {a ν x_c M0 MR : ℝ} (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hxc0 : 0 ≤ x_c) (hxc1 : x_c ≤ 1) (hM0 : 0 ≤ M0) (_hMR : 0 ≤ MR)
    {w w' w'' c g0 gR : ℝ → ℝ}
    (hwc : ContinuousOn w (Icc 0 x_c)) (hw'c : ContinuousOn w' (Icc 0 x_c))
    (hw''c : ContinuousOn w'' (Icc 0 x_c)) (hcc : ContinuousOn c (Icc 0 x_c))
    (hg0c : ContinuousOn g0 (Icc 0 x_c)) (hgRc : ContinuousOn gR (Icc 0 x_c))
    (hw : ∀ x ∈ Ioo 0 x_c, HasDerivAt w (w' x) x)
    (hw' : ∀ x ∈ Ioo 0 x_c, HasDerivAt w' (w'' x) x)
    (hw0 : w 0 = 0) (hw'0 : w' 0 = 0)
    (hode : ∀ s ∈ Icc 0 x_c, ν * w'' s - a * s * w' s = c s * w s + g0 s + gR s)
    (hc_bd : ∀ s ∈ Icc 0 x_c, |c s| ≤ 4)
    (hg0_bd : ∀ s ∈ Icc 0 x_c, gw (a / ν) s * |g0 s| ≤ M0)
    (hgR_bd : Real.sqrt (∫ s in Ioc 0 x_c, gw a s * (gR s) ^ 2) ≤ MR) :
    ∀ x ∈ Icc 0 x_c, gw (a / ν) x * |w x| ≤ 2 * (M0 / a + 2 * MR) := by
  have ha : 0 < a := by linarith only [ha800]
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hcw_c : ContinuousOn (fun s => c s * w s) (Icc 0 x_c) := hcc.mul hwc
  -- Compactness gives maximum `M_sup = sup_{Icc 0 x_c} gw (a/ν) x * |w x|`
  have hwt_c : ContinuousOn (fun x => gw (a / ν) x * |w x|) (Icc 0 x_c) :=
    (continuous_gw _).continuousOn.mul hwc.abs
  have hne : (Icc 0 x_c).Nonempty := ⟨0, le_rfl, hxc0⟩
  obtain ⟨x_max, hx_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hwt_c
  let M_sup : ℝ := gw (a / ν) x_max * |w x_max|
  have hM_nn : 0 ≤ M_sup := mul_nonneg (gw_pos _ _).le (abs_nonneg _)
  -- Helper: `coldK a ν⁻¹` is additive on continuous functions on `Icc 0 x_c`
  have hcoldK_add : ∀ {f₁ f₂ : ℝ → ℝ}, ContinuousOn f₁ (Icc 0 x_c) → ContinuousOn f₂ (Icc 0 x_c) →
      ∀ x ∈ Icc 0 x_c, coldK a ν⁻¹ (fun s => f₁ s + f₂ s) x = coldK a ν⁻¹ f₁ x + coldK a ν⁻¹ f₂ x := by
    intro f₁ f₂ hf₁ hf₂ x hx
    have hinner : ∀ t ∈ Icc 0 x_c,
        (∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * (f₁ s + f₂ s)) =
        (∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * f₁ s) + (∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * f₂ s) := by
      intro t ht
      have heq : (fun s => gw (a * ν⁻¹) s * (f₁ s + f₂ s)) =
          fun s => gw (a * ν⁻¹) s * f₁ s + gw (a * ν⁻¹) s * f₂ s := by ext s; ring
      rw [heq, intervalIntegral.integral_add]
      · exact ((continuous_gw _).continuousOn.mul hf₁).mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2) |>.intervalIntegrable
      · exact ((continuous_gw _).continuousOn.mul hf₂).mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2) |>.intervalIntegrable
    have hout : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 x_c) →
        IntervalIntegrable (fun t => ν⁻¹ * expSq (a * ν⁻¹ / 2) t * ∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * f s) volume 0 x := by
      intro f hf
      have hc1 : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * f s) (Icc 0 x_c) := by
        have hint_f : IntervalIntegrable (fun s => gw (a * ν⁻¹) s * f s) volume 0 x_c :=
          ((continuous_gw _).continuousOn.mul hf).intervalIntegrable_of_Icc hxc0
        have h0_mem : (0 : ℝ) ∈ uIcc 0 x_c := by rw [uIcc_of_le hxc0]; exact left_mem_Icc.mpr hxc0
        simpa only [uIcc_of_le hxc0] using
          intervalIntegral.continuousOn_primitive_interval' hint_f h0_mem
      have hexp_c : Continuous (expSq (a * ν⁻¹ / 2)) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
      have hc2 : ContinuousOn (fun t => ν⁻¹ * expSq (a * ν⁻¹ / 2) t * ∫ s in (0 : ℝ)..t, gw (a * ν⁻¹) s * f s) (Icc 0 x) :=
        (continuousOn_const.mul hexp_c.continuousOn).mul (hc1.mono (Icc_subset_Icc_right hx.2))
      exact hc2.intervalIntegrable_of_Icc hx.1
    unfold coldK
    rw [← intervalIntegral.integral_add (hout hf₁) (hout hf₂)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hx.1] at ht
    rw [hinner t ⟨ht.1, ht.2.trans hx.2⟩]; ring
  -- Evaluate at `x_max`
  have hrep := (CentralSp.coldK_of_ode_Icc (a := a) (L := ν⁻¹) (inv_ne_zero hν0.ne') hxc0
    hwc hw'c hw''c hw hw' hw'0 hx_max).2
  have hrep2 : w x_max = coldK a ν⁻¹ (fun s => c s * w s + g0 s + gR s) x_max := by
    rw [hw0, zero_add] at hrep
    rw [hrep]
    unfold coldK
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hx_max.1] at ht
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    have hs_m : s ∈ Icc 0 x_c := ⟨hs.1, hs.2.trans (ht.2.trans hx_max.2)⟩
    congr 1
    rw [inv_inv]; exact hode s hs_m
  have hcw_g0_c : ContinuousOn (fun s => c s * w s + g0 s) (Icc 0 x_c) := hcw_c.add hg0c
  have hsplit : w x_max = coldK a ν⁻¹ (fun s => c s * w s) x_max + coldK a ν⁻¹ g0 x_max + coldK a ν⁻¹ gR x_max := by
    rw [hrep2, hcoldK_add hcw_g0_c hgRc x_max hx_max, hcoldK_add hcw_c hg0c x_max hx_max]
  -- Bound each of the 3 terms weighted by `gw (a / ν) x_max`
  have hT1 : gw (a / ν) x_max * |coldK a ν⁻¹ (fun s => c s * w s) x_max| ≤ (4 / a) * M_sup := by
    have hcw_exp : ∀ s ∈ Icc 0 x_c, |c s * w s| ≤ (4 * M_sup) * expSq (a / (2 * ν)) s := fun s hs => by
      have hm_s : gw (a / ν) s * |w s| ≤ M_sup := hmax hs
      have h1 : |w s| ≤ M_sup * expSq (a / (2 * ν)) s := by
        have heq := expSq_mul_gw (a / ν) s
        have heq2 : a / ν / 2 = a / (2 * ν) := by ring
        rw [heq2] at heq
        calc |w s| = expSq (a / (2 * ν)) s * (gw (a / ν) s * |w s|) := by
              rw [← mul_assoc, heq, one_mul]
          _ ≤ expSq (a / (2 * ν)) s * M_sup := mul_le_mul_of_nonneg_left hm_s (exp_pos _).le
          _ = M_sup * expSq (a / (2 * ν)) s := mul_comm _ _
      rw [abs_mul]
      calc |c s| * |w s| ≤ 4 * (M_sup * expSq (a / (2 * ν)) s) :=
            mul_le_mul (hc_bd s hs) h1 (abs_nonneg _) (by norm_num)
        _ = 4 * M_sup * expSq (a / (2 * ν)) s := by ring
    have hb1 := (CentralSp.coldK_weighted_bound ha hν0 (by positivity) hcw_c hcw_exp hx_max).2
    have heq := expSq_mul_gw (a / ν) x_max
    have heq2 : a / ν / 2 = a / (2 * ν) := by ring
    rw [heq2] at heq
    calc gw (a / ν) x_max * |coldK a ν⁻¹ (fun s => c s * w s) x_max|
        ≤ gw (a / ν) x_max * ((4 * M_sup / a) * expSq (a / (2 * ν)) x_max) :=
          mul_le_mul_of_nonneg_left hb1 (gw_pos _ _).le
      _ = (4 / a) * M_sup * (expSq (a / (2 * ν)) x_max * gw (a / ν) x_max) := by ring
      _ = (4 / a) * M_sup := by rw [heq, mul_one]
  have hT2 : gw (a / ν) x_max * |coldK a ν⁻¹ g0 x_max| ≤ M0 / a := by
    have hg0_exp : ∀ s ∈ Icc 0 x_c, |g0 s| ≤ M0 * expSq (a / (2 * ν)) s := fun s hs => by
      have heq := expSq_mul_gw (a / ν) s
      have heq2 : a / ν / 2 = a / (2 * ν) := by ring
      rw [heq2] at heq
      calc |g0 s| = expSq (a / (2 * ν)) s * (gw (a / ν) s * |g0 s|) := by
            rw [← mul_assoc, heq, one_mul]
        _ ≤ expSq (a / (2 * ν)) s * M0 := mul_le_mul_of_nonneg_left (hg0_bd s hs) (exp_pos _).le
        _ = M0 * expSq (a / (2 * ν)) s := mul_comm _ _
    have hb2 := (CentralSp.coldK_weighted_bound ha hν0 hM0 hg0c hg0_exp hx_max).2
    have heq := expSq_mul_gw (a / ν) x_max
    have heq2 : a / ν / 2 = a / (2 * ν) := by ring
    rw [heq2] at heq
    calc gw (a / ν) x_max * |coldK a ν⁻¹ g0 x_max|
        ≤ gw (a / ν) x_max * ((M0 / a) * expSq (a / (2 * ν)) x_max) :=
          mul_le_mul_of_nonneg_left hb2 (gw_pos _ _).le
      _ = (M0 / a) * (expSq (a / (2 * ν)) x_max * gw (a / ν) x_max) := by ring
      _ = M0 / a := by rw [heq, mul_one]
  have hT3 : gw (a / ν) x_max * |coldK a ν⁻¹ gR x_max| ≤ 2 * MR :=
    (coldK_L2_weighted_bound ha hν1 hν2 hxc0 hxc1 hgRc hx_max).trans
      (mul_le_mul_of_nonneg_left hgR_bd two_pos.le)
  have hM_le : M_sup ≤ (4 / a) * M_sup + M0 / a + 2 * MR := by
    have htri : |w x_max| ≤ |coldK a ν⁻¹ (fun s => c s * w s) x_max| +
        |coldK a ν⁻¹ g0 x_max| + |coldK a ν⁻¹ gR x_max| := by
      rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hmul := mul_le_mul_of_nonneg_left htri (gw_pos (a / ν) x_max).le
    rw [mul_add, mul_add] at hmul
    linarith only [hmul, hT1, hT2, hT3]
  have h4a : (4 / a) * M_sup ≤ (1 / 2) * M_sup := by
    have h1 : 4 / a ≤ 1 / 2 := by rw [div_le_div_iff₀ ha two_pos]; linarith only [ha800]
    exact mul_le_mul_of_nonneg_right h1 hM_nn
  have hM_final : M_sup ≤ 2 * (M0 / a + 2 * MR) := by linarith only [hM_le, h4a]
  intro x hx
  exact (hmax hx).trans hM_final

/-- For any eigenrow `ψ'` of `T` with eigenvalue `lam` inside `ball c r`, `ψ'` is invariant under
`rieszP R c r`, and hence if `rieszP R c r g = ψ g • φ` with `‖φ‖ = 1` and `ψ' φ' = 1` for
another unit-norm eigenvector `φ'` inside `ball c r` (rank-1 range), then `‖ψ g‖ = ‖ψ' g‖`. -/
lemma norm_eigenrow_eq_of_rank_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}
    (H : IsResolventOn T U R) {c lam : ℂ} {r : ℝ} (hr : 0 < r) (hS : sphere c r ⊆ U)
    (hRc : ContinuousOn R (sphere c r)) (hlam : dist lam c < r)
    {ψ ψ' : E →L[ℂ] ℂ} {φ φ' : D}
    (hψ'_eig : ∀ u : D, ψ' (T u) = lam * ψ' (u : E))
    (hψ'_1 : ψ' (φ' : E) = 1)
    (hPi : ∀ g : E, rieszP R c r g = ψ g • (φ : E))
    {t : ℂ} (hnt : ‖t‖ = 1) (hsc : (φ' : E) = t • (φ : E)) :
    ∀ g : E, ‖ψ g‖ = ‖ψ' g‖ := by
  have hne : ∀ ζ ∈ sphere c r, ζ - lam ≠ 0 := by
    intro ζ hζ h; rw [sub_eq_zero] at h; subst h; rw [mem_sphere] at hζ; linarith only [hζ, hlam]
  have hinv : ∀ g : E, ψ' (rieszP R c r g) = ψ' g := by
    intro g
    have hpt : EqOn (fun ζ => ψ' (R ζ g)) (fun ζ => (ζ - lam)⁻¹ * ψ' g) (sphere c r) := by
      intro ζ hζ
      have h1 := congrArg ψ' (H.right ζ (hS hζ) g)
      rw [map_sub, map_smul, smul_eq_mul, hψ'_eig ⟨R ζ g, H.mem ζ (hS hζ) g⟩] at h1
      have h2 : (ζ - lam) * ψ' (R ζ g) = ψ' g := by linear_combination h1
      have h3 := congrArg ((ζ - lam)⁻¹ * ·) h2
      simpa only [← mul_assoc, inv_mul_cancel₀ (hne ζ hζ), one_mul] using h3
    have hint_R : CircleIntegrable (fun ζ => R ζ g) c r :=
      (hRc.clm_apply continuousOn_const).circleIntegrable hr.le
    have hev : (∮ ζ in C(c, r), R ζ) g = ∮ ζ in C(c, r), R ζ g :=
      (clm_circleIntegral (ContinuousLinearMap.apply ℂ E g) (hRc.circleIntegrable hr.le)).symm
    unfold rieszP cInt
    simp only [smul_apply, one_smul]
    have hpt' : EqOn (fun ζ => ψ' (R ζ g)) (fun ζ => (ζ - lam)⁻¹ • ψ' g) (sphere c r) := fun ζ hζ => by
      simpa only [smul_eq_mul] using hpt hζ
    rw [map_smul, hev, ← clm_circleIntegral ψ' hint_R, circleIntegral.integral_congr hr.le hpt',
      circleIntegral.integral_smul_const, circleIntegral_sub_inv_in hlam, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ two_pi_I_ne, one_mul]
  have hsc_val : ‖ψ' (φ : E)‖ = 1 := by
    have h1 := congrArg ψ' hsc
    rw [hψ'_1, map_smul, smul_eq_mul] at h1
    have h2 := congrArg norm h1
    rw [norm_one, norm_mul, hnt, one_mul] at h2
    exact h2.symm
  intro g
  have h1 := hinv g
  rw [hPi g, map_smul, smul_eq_mul] at h1
  have h2 := congrArg norm h1
  rw [norm_mul, hsc_val, mul_one] at h2
  exact h2

/-- Explicit continuous representative on `Ici 0` of the reaction part of
`-(β • physOpDomDeriv K K' ν ha β (dom0OfDom ha w)).1`, using `ProfileC1.refEBcf` and
`ProfileC1.refRBcf` directly. -/
noncomputable def physOpDomDerivFstReacRep (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) {a : ℝ} (ha : 0 < a)
    (w : (ouDomain ha).prod (ouDomain ha)) (x : ℝ) : ℂ :=
  ((β * (deriv (ProfileC1.refEBcf K K' ν) β) ⟨max x 0, le_max_right x 0⟩ : ℝ) : ℂ) *
    ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x +
  ((β * ν * (deriv (ProfileC1.refRBcf K K' ν) β) ⟨max x 0, le_max_right x 0⟩ : ℝ) : ℂ) *
    ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x

/-- Explicit continuous representative on `Ici 0` of `(β • physOpDomDeriv K K' ν ha β (dom0OfDom ha w)).1`. -/
noncomputable def physOpDomDerivFstRep (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) {a : ℝ} (ha : 0 < a)
    (w : (ouDomain ha).prod (ouDomain ha)) (x : ℝ) : ℂ :=
  ((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) *
    (-((x : ℂ) * ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x)) +
  ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) *
    ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x -
  physOpDomDerivFstReacRep K K' ν β ha w x

lemma continuousOn_physOpDomDerivFstReacRep (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) {a : ℝ} (ha : 0 < a)
    (w : (ouDomain ha).prod (ouDomain ha)) :
    ContinuousOn (physOpDomDerivFstReacRep K K' ν β ha w) (Ici 0) := by
  have hmax : Continuous (fun x : ℝ => (⟨max x 0, le_max_right x 0⟩ : Ici (0 : ℝ))) :=
    Continuous.subtype_mk (continuous_id.max continuous_const) _
  have hE' : Continuous (fun x : ℝ =>
      ((β * (deriv (ProfileC1.refEBcf K K' ν) β) ⟨max x 0, le_max_right x 0⟩ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_const.mul ((deriv (ProfileC1.refEBcf K K' ν) β).continuous.comp hmax))
  have hR' : Continuous (fun x : ℝ =>
      ((β * ν * (deriv (ProfileC1.refRBcf K K' ν) β) ⟨max x 0, le_max_right x 0⟩ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_const.mul ((deriv (ProfileC1.refRBcf K K' ν) β).continuous.comp hmax))
  have hu : ContinuousOn (ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1) (Ici 0) :=
    (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨w.1.1, (Submodule.mem_prod.mp w.2).1⟩)).1
  have hv : ContinuousOn (ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2) (Ici 0) :=
    (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨w.1.2, (Submodule.mem_prod.mp w.2).2⟩)).1
  exact (hE'.continuousOn.mul hu).add (hR'.continuousOn.mul hv)

lemma continuousOn_physOpDomDerivFstRep (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) {a : ℝ} (ha : 0 < a)
    (w : (ouDomain ha).prod (ouDomain ha)) :
    ContinuousOn (physOpDomDerivFstRep K K' ν β ha w) (Ici 0) := by
  have hu : ContinuousOn (ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1) (Ici 0) :=
    (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨w.1.1, (Submodule.mem_prod.mp w.2).1⟩)).1
  have hud : ContinuousOn (ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1) (Ici 0) :=
    (ouRep_domain ha ⟨w.1.1, (Submodule.mem_prod.mp w.2).1⟩).1
  have h1 : ContinuousOn (fun x : ℝ =>
      ((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) *
        (-((x : ℂ) * ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x))) (Ici 0) :=
    continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn.mul hud).neg)
  have h2 : ContinuousOn (fun x : ℝ =>
      ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) *
        ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x) (Ici 0) :=
    continuousOn_const.mul hu
  exact (h1.add h2).sub (continuousOn_physOpDomDerivFstReacRep K K' ν β ha w)

/-- Pointwise a.e. identification of `(β • physOpDomDeriv K K' ν ha β (dom0OfDom ha w)).1` with its
explicit continuous representative `physOpDomDerivFstRep`. -/
lemma physOpDomDeriv_fst_ae (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) {a : ℝ} (ha : 0 < a)
    (w : (ouDomain ha).prod (ouDomain ha)) :
    (((β • physOpDomDeriv K K' ν ha β (dom0OfDom ha w)).1 : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ)
      =ᵐ[ouMeasure a] physOpDomDerivFstRep K K' ν β ha w := by
  let w₁ : ouDomain ha := ⟨w.1.1, (Submodule.mem_prod.mp w.2).1⟩
  let w₂ : ouDomain ha := ⟨w.1.2, (Submodule.mem_prod.mp w.2).2⟩
  let E'm := multOfBcf ha (deriv (ProfileC1.refEBcf K K' ν) β)
  let R'm := multOfBcf ha (deriv (ProfileC1.refRBcf K K' ν) β)
  have hfst : (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha w)).1 =
      β • ((-(deriv (ProfileC1.refA K K' ν) β)) • dilOp ha w₁ +
        ((deriv (ProfileC1.refMu K K' ν) β) • w₁.1 - E'm w₁.1 + (-ν) • R'm w₂.1)) := by
    simp only [Prod.smul_fst, physOpDomDeriv, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, dom0Incl_dom0OfDom, dom0Dil_apply, dom0ToDom_dom0OfDom,
      dilProd, LinearMap.coe_mk, AddHom.coe_mk, physMultPertDeriv, block2x2L_apply,
      sub_apply, one_apply_eq_self, Prod.fst_add]
    rfl
  rw [hfst]
  have hE'ae := multOfBcf_ae ha (deriv (ProfileC1.refEBcf K K' ν) β) w₁.1
  have hR'ae := multOfBcf_ae ha (deriv (ProfileC1.refRBcf K K' ν) β) w₂.1
  filter_upwards [
    Lp.coeFn_smul β ((-(deriv (ProfileC1.refA K K' ν) β)) • dilOp ha w₁ +
      ((deriv (ProfileC1.refMu K K' ν) β) • w₁.1 - E'm w₁.1 + (-ν) • R'm w₂.1)),
    Lp.coeFn_add ((-(deriv (ProfileC1.refA K K' ν) β)) • dilOp ha w₁)
      ((deriv (ProfileC1.refMu K K' ν) β) • w₁.1 - E'm w₁.1 + (-ν) • R'm w₂.1),
    Lp.coeFn_smul (-(deriv (ProfileC1.refA K K' ν) β)) (dilOp ha w₁),
    Lp.coeFn_add ((deriv (ProfileC1.refMu K K' ν) β) • w₁.1 - E'm w₁.1) ((-ν) • R'm w₂.1),
    Lp.coeFn_sub ((deriv (ProfileC1.refMu K K' ν) β) • w₁.1) (E'm w₁.1),
    Lp.coeFn_smul (deriv (ProfileC1.refMu K K' ν) β) w₁.1,
    Lp.coeFn_smul (-ν) (R'm w₂.1),
    dilOp_ae ha w₁, hE'ae, hR'ae,
    (ouRep_spec ha (mem_formDomain_of_ouDomain ha w₁)).2.1,
    (ouRep_spec ha (mem_formDomain_of_ouDomain ha w₂)).2.1,
    ae_ouMeasure_of_pos (b := a) fun x hx => hx] with
    x h1 h2 h3 h4 h5 h6 h7 hdil hEa hRa hu1 hu2 hpos
  rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, Pi.add_apply, h5, Pi.sub_apply,
    h6, Pi.smul_apply, h7, Pi.smul_apply, hdil, hEa, hRa, hu1, hu2]
  simp only [physOpDomDerivFstRep, physOpDomDerivFstReacRep, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_neg, max_eq_left hpos.le, w₁, w₂]
  ring

/-- A.e. identification of `physOpDomDerivFstReacRep` with `√(refE) * Bφ`, enabling instant
`L²(ouMeasure a)` bounds on cold subintervals via `ampparamv4:reaction` without differentiating
individual profile remainders. -/
lemma physOpDomDerivFstReacRep_ae_eq {K K' : ℝ → ℝ → ℝ} {a ν β₁ β : ℝ}
    (ha : 0 < a) (hν0 : 0 < ν) (hβ_lt : β₁ < β)
    (hE_cd : ContDiffOn ℝ 1 (ProfileC1.refEBcf K K' ν) (Ici β₁))
    (hR_cd : ContDiffOn ℝ 1 (ProfileC1.refRBcf K K' ν) (Ici β₁))
    (hE_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ)
    (hR_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ)
    (hf_pos : ∀ ξ ≥ 0, 0 < ProfileC1.refF K K' ν β ξ)
    (hW_pt : ∀ ξ ≥ 0, DifferentiableAt ℝ (fun t => ProfileC1.refW K K' ν t ξ) β)
    (w : (ouDomain ha).prod (ouDomain ha))
    {Bφ : Lp ℂ 2 (ouMeasure a)}
    (hBφ_ae : (Bφ : ℝ → ℂ) =ᵐ[ouMeasure a]
      reactionDerivFactor K K' ν β
        (ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1)
        (ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2))
    {CrB : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)}
    (hCr1 : (CrB.1 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => -((Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x)
    (hCr2 : (CrB.2 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((ν⁻¹ * Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x) :
    physOpDomDerivFstReacRep K K' ν β ha w =ᵐ[ouMeasure a]
      fun x => ((Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x := by
  let w₁ : ouDomain ha := ⟨w.1.1, (Submodule.mem_prod.mp w.2).1⟩
  have hLdot := congrArg Prod.fst (physOpDom_Ldot_eq ha hν0 hβ_lt hE_cd hR_cd hE_val hR_val
    hf_pos hW_pt (dom0OfDom ha w) hBφ_ae hCr1 hCr2)
  have h1 := physOpDomDeriv_fst_ae K K' ν β ha w
  rw [hLdot] at h1
  have h2 : (((((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-dom0Dil ha (dom0OfDom ha w)) +
      ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) •
        ((dom0Incl ha (dom0OfDom ha w)).1, (0 : Lp ℂ 2 (ouMeasure a))) + CrB).1 :
        Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) *
          (-((x : ℂ) * ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x)) +
        ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) *
          ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x -
        ((Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x := by
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_neg, dom0Incl_dom0OfDom, dom0Dil_apply,
      dom0ToDom_dom0OfDom, dilProd, LinearMap.coe_mk, AddHom.coe_mk]
    filter_upwards [
      Lp.coeFn_add (((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-dilOp ha w₁) +
        ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • w₁.1) CrB.1,
      Lp.coeFn_add (((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-dilOp ha w₁))
        (((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) • w₁.1),
      Lp.coeFn_smul ((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) (-dilOp ha w₁),
      Lp.coeFn_neg (dilOp ha w₁),
      Lp.coeFn_smul ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) w₁.1,
      dilOp_ae ha w₁, (ouRep_spec ha (mem_formDomain_of_ouDomain ha w₁)).2.1, hCr1] with
      x ha1 ha2 hs1 hn hs2 hd hu hc1
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hs1, Pi.smul_apply, hn, Pi.neg_apply,
      hs2, Pi.smul_apply, hd, hu, hc1, smul_eq_mul, smul_eq_mul]
    ring
  filter_upwards [h1, h2] with x hx1 hx2
  have heq : physOpDomDerivFstRep K K' ν β ha w x =
      ((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) *
          (-((x : ℂ) * ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x)) +
        ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) *
          ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x -
        ((Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x :=
    hx1.symm.trans hx2
  simp only [physOpDomDerivFstRep] at heq
  linear_combination -heq

end AmpDiagHelpers

/-! ### Section 2: **Lemma `ampdiagv4:weaknumerator`** -/

section AmpDiagWeakNumerator

variable {K K' : ℝ → ℝ → ℝ}

/-- Point-level weak-row numerator bound helper (`ampdiagv4:weaknumerator`), keeping
`ampdiagv4_weaknumerator_family` well under the heartbeat budget. -/
lemma ampdiagv4_weak_num_at {K K' : ℝ → ℝ → ℝ} {a ν β₁ β μ Ps Kw C_w Kb C_R : ℝ} {k_b : ℕ}
    (ha800 : 800 ≤ a) (hν0 : 0 < ν) (hμ0 : 0 ≤ μ) (hPs0 : 0 < Ps)
    (hKw0 : 0 ≤ Kw) (hCw0 : 0 ≤ C_w) (hCR0 : 0 ≤ C_R)
    (hβ_lt : β₁ < β)
    (hE_cd : ContDiffOn ℝ 1 (ProfileC1.refEBcf K K' ν) (Ici β₁))
    (hR_cd : ContDiffOn ℝ 1 (ProfileC1.refRBcf K K' ν) (Ici β₁))
    (hE_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ)
    (hR_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ)
    (hf_pos : ∀ ξ ≥ 0, 0 < ProfileC1.refF K K' ν β ξ)
    (hW_pt : ∀ ξ ≥ 0, DifferentiableAt ℝ (fun t => ProfileC1.refW K K' ν t ξ) β)
    (ha_vel : |β * deriv (ProfileC1.refA K K' ν) β| ≤ 21 / 10)
    (hμ_vel : |β * deriv (ProfileC1.refMu K K' ν) β| ≤ 9 * μ)
    (hμ_Ps : μ ≤ 14400 * 10 ^ 5 * a ^ 8 / Ps)
    (hPs_Pstar : (Pstar a)⁻¹ ≤ 120 * a ^ 2 / Ps)
    {P' : CoupledProfile}
    (hP'E_eq : ∀ x (_hx : 0 < x), P'.E x = ProfileC1.refE K K' ν β x)
    {wu' wv' : ouDomain (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)}
    (hwu' : star (wu' : Lp ℂ 2 (ouMeasure a)) = wu')
    (hwv' : star (wv' : Lp ℂ 2 (ouMeasure a)) = wv')
    {ψS : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ}
    (hrep_ψS : ∀ g, ψS g = inner ℂ (wu' : Lp ℂ 2 (ouMeasure a)) g.1 +
      inner ℂ (wv' : Lp ℂ 2 (ouMeasure a)) g.2)
    (hψn : ‖ψS‖ ≤ Kw * (a + 1) ^ 18)
    (hint_burn : IntegrableOn (fun x => gw a x * P'.E x *
      (-(ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) (wu' : Lp ℂ 2 (ouMeasure a)) x).re +
        ν⁻¹ * (ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) (wv' : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2)
      (Ioi 0))
    (hbd_burn : ∫ x in Ioi 0, gw a x * P'.E x *
      (-(ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) (wu' : Lp ℂ 2 (ouMeasure a)) x).re +
        ν⁻¹ * (ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) (wv' : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2 ≤
      Kb * (a + 1) ^ k_b / Pstar a ^ 2)
    {Kcol : ℝ} (hKcol0 : 0 ≤ Kcol)
    {φ : (ouDomain (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)).prod
      (ouDomain (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800))}
    {Bφ : Lp ℂ 2 (ouMeasure a)}
    (hφn : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ Kcol * (a + 1) ^ 2)
    (hdrB : ‖ψS (dom0Dil (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
      (dom0OfDom (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φ))‖ ≤
      C_w * (a + 1) ^ 80 / Ps)
    (hBφ_ae : (Bφ : ℝ → ℂ) =ᵐ[ouMeasure a]
      reactionDerivFactor K K' ν β
        (ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
          (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1)
        (ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
          (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2))
    (hBn : ‖Bφ‖ ≤ C_R * (a + 1) ^ 26) :
    ‖ψS (β • physOpDomDeriv K K' ν (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) β
      (dom0OfDom (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φ))‖ ≤
      ((21 / 10) * C_w + 9 * 14400 * 10 ^ 5 * Kw * Kcol + 120 * Real.sqrt (max Kb 0) * C_R) *
        (a + 1) ^ (max 80 ((k_b + 1) / 2 + 28)) / Ps := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha800
  have ha1 : 1 ≤ a + 1 := by linarith only [ha]
  have ha_le : a ≤ a + 1 := le_add_of_nonneg_right zero_le_one
  let k_wn : ℕ := max 80 ((k_b + 1) / 2 + 28)
  let sqrtE_m : Mult :=
    ⟨fun x => Real.sqrt (P'.E x), Real.continuous_sqrt.measurable.comp P'.hE,
      Real.sqrt P'.KE, Real.sqrt_nonneg _, fun x => by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (P'.hEb x)⟩
  let CrB : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
    (-(sqrtE_m.op Bφ), ((ν⁻¹ : ℝ) : ℂ) • sqrtE_m.op Bφ)
  have hCr1 : (CrB.1 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => -((Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x := by
    filter_upwards [Lp.coeFn_neg (sqrtE_m.op Bφ), sqrtE_m.op_ae Bφ,
      ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hn hop hpos
    rw [hn, Pi.neg_apply, hop]; simp only [sqrtE_m, hP'E_eq x hpos, neg_mul]
  have hCr2 : (CrB.2 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((ν⁻¹ * Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x := by
    filter_upwards [Lp.coeFn_smul ((ν⁻¹ : ℝ) : ℂ) (sqrtE_m.op Bφ), sqrtE_m.op_ae Bφ,
      ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hs hop hpos
    rw [hs, Pi.smul_apply, hop, smul_eq_mul]; simp only [sqrtE_m, hP'E_eq x hpos]; push_cast; rw [mul_assoc]
  have hCr1_P : (CrB.1 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => -((Real.sqrt (P'.E x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x := by
    filter_upwards [Lp.coeFn_neg (sqrtE_m.op Bφ), sqrtE_m.op_ae Bφ] with x hn hop
    rw [hn, Pi.neg_apply, hop]; simp only [sqrtE_m, neg_mul]
  have hCr2_P : (CrB.2 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((ν⁻¹ * Real.sqrt (P'.E x) : ℝ) : ℂ) * (Bφ : ℝ → ℂ) x := by
    filter_upwards [Lp.coeFn_smul ((ν⁻¹ : ℝ) : ℂ) (sqrtE_m.op Bφ), sqrtE_m.op_ae Bφ] with x hs hop
    rw [hs, Pi.smul_apply, hop, smul_eq_mul]; simp only [sqrtE_m]; push_cast; rw [mul_assoc]
  have hLdot := physOpDom_Ldot_eq ha hν0 hβ_lt hE_cd hR_cd hE_val hR_val hf_pos hW_pt
    (dom0OfDom ha φ) hBφ_ae hCr1 hCr2
  rw [hLdot, map_add, map_add, map_smul, map_smul, map_neg]
  have hT1 : ‖((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) •
      (-ψS (dom0Dil ha (dom0OfDom ha φ)))‖ ≤ (21 / 10) * C_w * (a + 1) ^ k_wn / Ps := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_neg]
    have hp : (a + 1) ^ 80 ≤ (a + 1) ^ k_wn := pow_le_pow_right₀ ha1 (le_max_left _ _)
    calc |β * deriv (ProfileC1.refA K K' ν) β| * ‖ψS (dom0Dil ha (dom0OfDom ha φ))‖
        ≤ (21 / 10) * (C_w * (a + 1) ^ 80 / Ps) :=
          mul_le_mul ha_vel hdrB (norm_nonneg _) (by norm_num)
      _ = (21 / 10) * C_w * (a + 1) ^ 80 / Ps := by ring
      _ ≤ (21 / 10) * C_w * (a + 1) ^ k_wn / Ps :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hPs0.le
  have hT2 : ‖((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) •
      ψS ((dom0Incl ha (dom0OfDom ha φ)).1, (0 : Lp ℂ 2 (ouMeasure a)))‖ ≤
      9 * 14400 * 10 ^ 5 * Kw * Kcol * (a + 1) ^ k_wn / Ps := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, dom0Incl_dom0OfDom]
    have hφ1_le : ‖((φ.1.1 : Lp ℂ 2 (ouMeasure a)), (0 : Lp ℂ 2 (ouMeasure a)))‖ ≤ ‖φ.1‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]; exact norm_fst_le φ.1
    have hψφ : ‖ψS (φ.1.1, (0 : Lp ℂ 2 (ouMeasure a)))‖ ≤ Kw * Kcol * (a + 1) ^ 20 := by
      calc ‖ψS (φ.1.1, (0 : Lp ℂ 2 (ouMeasure a)))‖
          ≤ ‖ψS‖ * ‖(φ.1.1, (0 : Lp ℂ 2 (ouMeasure a)))‖ := ψS.le_opNorm _
        _ ≤ (Kw * (a + 1) ^ 18) * (Kcol * (a + 1) ^ 2) :=
            mul_le_mul hψn (hφ1_le.trans hφn) (norm_nonneg _) (by positivity)
        _ = Kw * Kcol * ((a + 1) ^ 18 * (a + 1) ^ 2) := by ring
        _ = Kw * Kcol * (a + 1) ^ 20 := by rw [← pow_add]
    have ha8 : a ^ 8 ≤ (a + 1) ^ 8 := pow_le_pow_left₀ ha.le ha_le 8
    have hp28 : (a + 1) ^ 28 ≤ (a + 1) ^ k_wn :=
      pow_le_pow_right₀ ha1 ((by norm_num : 28 ≤ 80).trans (le_max_left _ _))
    calc |β * deriv (ProfileC1.refMu K K' ν) β| * ‖ψS (φ.1.1, (0 : Lp ℂ 2 (ouMeasure a)))‖
        ≤ (9 * μ) * (Kw * Kcol * (a + 1) ^ 20) :=
          mul_le_mul hμ_vel hψφ (norm_nonneg _) (by positivity)
      _ ≤ (9 * (14400 * 10 ^ 5 * a ^ 8 / Ps)) * (Kw * Kcol * (a + 1) ^ 20) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_Ps (by norm_num)) (by positivity)
      _ = 9 * 14400 * 10 ^ 5 * Kw * Kcol * (a ^ 8 * (a + 1) ^ 20) / Ps := by ring
      _ ≤ 9 * 14400 * 10 ^ 5 * Kw * Kcol * ((a + 1) ^ 8 * (a + 1) ^ 20) / Ps :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ha8 (by positivity)) (by positivity)) hPs0.le
      _ = 9 * 14400 * 10 ^ 5 * Kw * Kcol * (a + 1) ^ 28 / Ps := by rw [← pow_add]
      _ ≤ 9 * 14400 * 10 ^ 5 * Kw * Kcol * (a + 1) ^ k_wn / Ps :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp28 (by positivity)) hPs0.le
  have hT3 : ‖ψS CrB‖ ≤ 120 * Real.sqrt (max Kb 0) * C_R * (a + 1) ^ k_wn / Ps := by
    have hPst_pos : 0 < Pstar a :=
      lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr ha) (exp_pos _)) (Pstar_bounds (by linarith only [ha800])).1
    have hbd_burn' : ∫ x in Ioi 0, gw a x * P'.E x *
        (-(ouRep ha (wu' : Lp ℂ 2 (ouMeasure a)) x).re +
          ν⁻¹ * (ouRep ha (wv' : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2 ≤
        Kb * (a + 1) ^ k_b * (Pstar a)⁻¹ ^ 2 := by
      simpa only [div_eq_mul_inv, inv_pow] using hbd_burn
    have hcr := amp_Cr_adj_pairing_le ha hν0 (inv_nonneg.mpr hPst_pos.le) P'.hE0 hwu' hwv'
      hrep_ψS hint_burn hbd_burn' P'.hE hCr1_P hCr2_P
    have ha2 : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha.le ha_le 2
    have hp : (a + 1) ^ ((k_b + 1) / 2 + 28) ≤ (a + 1) ^ k_wn :=
      pow_le_pow_right₀ ha1 (le_max_right _ _)
    calc ‖ψS CrB‖
        ≤ Real.sqrt (max Kb 0) * (a + 1) ^ ((k_b + 1) / 2) * (Pstar a)⁻¹ * ‖Bφ‖ := hcr
      _ ≤ Real.sqrt (max Kb 0) * (a + 1) ^ ((k_b + 1) / 2) * (120 * a ^ 2 / Ps) * (C_R * (a + 1) ^ 26) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPs_Pstar (by positivity)) hBn (norm_nonneg _) (by positivity)
      _ = 120 * Real.sqrt (max Kb 0) * C_R * ((a + 1) ^ ((k_b + 1) / 2) * (a + 1) ^ 26 * a ^ 2) / Ps := by
          generalize (a + 1) ^ ((k_b + 1) / 2) = T1; generalize (a + 1) ^ 26 = T2; ring
      _ ≤ 120 * Real.sqrt (max Kb 0) * C_R * ((a + 1) ^ ((k_b + 1) / 2) * (a + 1) ^ 26 * (a + 1) ^ 2) / Ps :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ha2 (by positivity)) (by positivity)) hPs0.le
      _ = 120 * Real.sqrt (max Kb 0) * C_R * (a + 1) ^ ((k_b + 1) / 2 + 28) / Ps := by
          rw [← pow_add, ← pow_add, show (k_b + 1) / 2 + 26 + 2 = (k_b + 1) / 2 + 28 by omega]
      _ ≤ 120 * Real.sqrt (max Kb 0) * C_R * (a + 1) ^ k_wn / Ps :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hPs0.le
  have htri : ‖((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-ψS (dom0Dil ha (dom0OfDom ha φ))) +
        ((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) •
          ψS ((dom0Incl ha (dom0OfDom ha φ)).1, (0 : Lp ℂ 2 (ouMeasure a))) + ψS CrB‖ ≤
      ‖((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) • (-ψS (dom0Dil ha (dom0OfDom ha φ)))‖ +
        ‖((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) •
          ψS ((dom0Incl ha (dom0OfDom ha φ)).1, (0 : Lp ℂ 2 (ouMeasure a)))‖ + ‖ψS CrB‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine htri.trans ?_
  have hsum := add_le_add (add_le_add hT1 hT2) hT3
  exact hsum.trans_eq (by generalize (a + 1) ^ k_wn = A; ring)

/-- Sharp variant of `weak_burning_family` (`ActualW9`) that also exposes `|lamS| ≤ 1`
(immediate from lines 161 & 166 of `ActualW9.lean`), enabling direct eigenvalue alignment
against `pocketv4_two_family` on the `ρ = 1 / 32` central disc. -/
private lemma weak_burning_family_sharp (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ Kw : ℝ, 0 ≤ Kw ∧ ∃ Kb : ℝ, ∃ k : ℕ, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamS : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
        WeakRowData K K' ν N₀ β hν1 hν2 ha P lamS φ ψ wu wv ∧
        ‖ψ‖ ≤ Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 18 ∧ lamS < 0 ∧ |lamS| ≤ 1 ∧
        IntegrableOn (fun x => gw (mZero K K' β ν).2.2.2.1 x * P.E x *
          (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2)
          (Ioi 0) ∧
        ∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * P.E x *
          (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re +
            ν⁻¹ * (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re) ^ 2 ≤
          Kb * ((mZero K K' β ν).2.2.2.1 + 1) ^ k / Pstar (mZero K K' β ν).2.2.2.1 ^ 2 := by
  have h1ν : 0 < 1 - ν := by linarith only [hν2]
  obtain ⟨Kw, hKw0, βW, hW⟩ := weakRowData_exists hF hν1 hν2 hN₀
  obtain ⟨Cq, hCq, βH, hH⟩ := directHyp_family hF
  obtain ⟨βG, hG⟩ := weakRowGrowth_of_data hF (N₀ := N₀) hν1 hν2
  obtain ⟨Ksv, hKsv0, hKsv⟩ := strip_variation (ηh := 20) (by norm_num)
  obtain ⟨βE, hβE⟩ := scale_error_eventually (δ := 1 / 2) (by norm_num)
  let KS : ℝ := 720 / (1 - ν)
  have hKS0 : 0 ≤ KS := by positivity
  obtain ⟨a₀, ha₀⟩ := Filter.eventually_atTop.1
    (((eventually_poly_le_exp (10 ^ 40 * (1 + 0) * (1 + Cq)) (1 / 3) 30 (by norm_num)).and
      (eventually_poly_le_exp (clDbig Ksv Cq) (1 / 3) 12 (by norm_num))).and
      (eventually_poly_le_exp (1 + KS) (1 / 3) 6 (by norm_num)))
  obtain ⟨βA, hAβ⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF ⟨hν1, hν2.le⟩).eventually_ge_atTop (max a₀ (2 + 400 / (ν⁻¹ - 1))))
  refine ⟨Kw, hKw0, 230400 * (10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2) *
      (10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) ^ 17, 1106,
      max (max (max βW βH) (max βG βE)) βA, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβW, hβH⟩, hβG, hβE'⟩, hβA⟩ := hβ
  obtain ⟨ha, P, lamS, φ, ψ, wu, wv, Ps, D, hψ, hlamS0, hPs0, hratio, hlamS⟩ := hW β hβW
  obtain ⟨Pd, H⟩ := hH β hβH ν hν1 hν2
  have G := hG β hβG ha P lamS φ ψ wu wv D
  have hAa : max a₀ (2 + 400 / (ν⁻¹ - 1)) ≤ (mZero K K' β ν).2.2.2.1 := hAβ β hβA
  have ha₀a : a₀ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_left _ _) hAa
  have haν : 2 + 400 / (ν⁻¹ - 1) ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_right _ _) hAa
  obtain ⟨⟨e1, e2⟩, e3⟩ := ha₀ _ ha₀a
  obtain ⟨hPbig, hPD⟩ := fin_thresholds H.hPa.1 e1 e2
  have hPd0 : 0 < Pd := lt_of_lt_of_le (exp_pos _) H.hPa.1
  have hPS : (1 + KS) * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 ≤ Pd := by
    have e : 1 / 3 * (mZero K K' β ν).2.2.2.1 = (mZero K K' β ν).2.2.2.1 / 3 := by ring
    rw [e] at e3; exact e3.trans H.hPa.1
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith only [H.ha]
  have hlS : |lamS| ≤ KS * ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 / Pd := by
    have hPst : exp ((mZero K K' β ν).2.2.2.1 / 2) ≤ Pstar (mZero K K' β ν).2.2.2.1 := by
      have h1 := (Pstar_bounds ha1).1
      have hsa : 1 ≤ √(mZero K K' β ν).2.2.2.1 := by
        rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt ha1
      have := mul_le_mul_of_nonneg_right hsa (exp_pos ((mZero K K' β ν).2.2.2.1 / 2)).le
      linarith only [h1, this]
    exact weak_lam_bound ha1 hν2 hPs0 (hratio.trans (hβE β hβE')) hPst hPd0 H.hm1.2 hlamS
  have hlamS_le1 : |lamS| ≤ 1 := by
    refine hlS.trans ((div_le_one hPd0).mpr ?_)
    have hpow0 : 0 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 6 := by positivity
    nlinarith only [hPS, hpow0]
  have hA0 : 0 ≤ (mZero K K' β ν).2.2.2.1 + 1 := (add_pos ha one_pos).le
  have hψ19 : ‖ψ‖ ≤ Kw * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 :=
    hψ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [ha]) (by norm_num)) hKw0)
  have FH : FinHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Pd Cq Ksv 0 Kw 0 ‖ψ‖ :=
    { ha := H.ha, hν1 := hν1, hν2 := hν2, hPa := H.hPa, hm1 := H.hm1, hμ := H.hμ,
      hCq := hCq.le, hK := hKsv0, hKA := le_rfl, hKN := hKw0,
      hlam := by simp, hNp0 := norm_nonneg _, hNp := hψ19, hPbig := hPbig, hPD := hPD }
  have R : RowODE (mZero K K' β ν).2.2.2.1 ν lamS (famMu K K' ν β)
      (profE K K' β ν (mZero K K' β ν))
      (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
      (fun x => (ouRep ha (wu : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wu x).re)
      (fun x => (ouRep ha (wv : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) x).re)
      (fun x => (ouRepD ha wv x).re) := by
    have R0 := weakRowODE_of_data D
    have hPF' : P.F = fun x =>
        profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0) :=
      funext D.hPF
    rw [D.hPE, D.hPμ, hPF'] at R0; exact R0
  obtain ⟨hIu, hu⟩ := re_sq_integral_le ha wu
  obtain ⟨hIv, hv⟩ := re_sq_integral_le ha wv
  obtain ⟨hnu, hnv⟩ := density_norm_le ψ _ _ D.hrep
  obtain ⟨hint, hb⟩ := weak_burning_core R H G FH hIu
    (hu.trans (pow_le_pow_left₀ (norm_nonneg _) hnu 2)) hIv
    (hv.trans (pow_le_pow_left₀ (norm_nonneg _) hnv 2)) hKsv haν hKS0 hPS hlS
  refine ⟨ha, P, lamS, φ, ψ, wu, wv, D, hψ, hlamS0, hlamS_le1, ?_⟩
  rw [D.hPE]
  refine ⟨hint, hb.trans ?_⟩
  have hPP := Pstar_sq_le ha1 H.hm1.1
  have hPst0 : 0 < Pstar (mZero K K' β ν).2.2.2.1 :=
    lt_of_lt_of_le (mul_pos (Real.sqrt_pos.2 ha) (exp_pos _)) (Pstar_bounds ha1).1
  have hT0 : 0 ≤ 10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2 := by
    have := clM10_nonneg; have := clM4_nonneg; positivity
  have hc0 : 0 ≤ 10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv)) := by
    have := hCq.le; positivity
  have hR : finR (mZero K K' β ν).2.2.2.1 Cq Ksv 0 Kw ^ 17 =
      (10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) ^ 17 *
        ((mZero K K' β ν).2.2.2.1 + 1) ^ 1105 := by
    rw [finR_zero_eq]; exact pow17_aux _ _
  rw [hR, pow1106_aux]
  exact weak_final_aux (T := 10 ^ 78 * (1 + clM10) * (1 + clM4) ^ 2 * (1 + KS) ^ 2)
    (c := 10 ^ 14 * ((1 + 0) * (1 + Kw) ^ 2 * (1 + Cq) * (1 + Ksv))) hT0 hc0
    (pow_nonneg hA0 _) hPd0 hPst0 (le_add_of_nonneg_right zero_le_one) hPP

set_option maxHeartbeats 2000000 in
/-- **Lemma `ampdiagv4:weaknumerator` for the constructed family (`paper.txt` lines 15283–15313)**:
For every fixed `ν ∈ [1/2, 1)` and `N₀ ≥ pocketN0`, there exist `C_wn ≥ 0`, `k_wn : ℕ`, and
`β_min : ℝ` such that for all `β ≥ β_min`:
1. Both normalized actual central columns `φS` and `φA` satisfy the sharp weak-row numerator bound
   `‖ψS (β • 𝓛̇_β φS)‖ ≤ C_wn * (a + 1)^k_wn / Ps` and
   `‖ψS (β • 𝓛̇_β φA)‖ ≤ C_wn * (a + 1)^k_wn / Ps` (equivalently `N(a) / Pstar a`).
2. `actualLamS K K' ν` is differentiable at `β` with exact Hellmann–Feynman identity
   `β * deriv (actualLamS K K' ν) β = ψS (β • 𝓛̇_β φS)` and
   `|β * deriv (actualLamS K K' ν) β| ≤ C_wn * (a + 1)^k_wn / Ps`. -/
theorem ampdiagv4_weaknumerator_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_wn : ℝ) (k_wn : ℕ), 0 ≤ C_wn ∧ ∃ β_min : ℝ, ∀ β ≥ β_min,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (Ps lamS lamA : ℝ)
        (φS φA : (ouDomain ha).prod (ouDomain ha))
        (ψS ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        0 < Ps ∧ lamS < 0 ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
          (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) φS =
          (lamS : ℂ) • (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ‖(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ = 1 ∧
        star (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φS ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1))
          (Pr.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) hν1)) φA =
          (lamA : ℂ) • (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 ∧
        star (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA ∧
        ψS (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1 ∧
        ψS (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 0 ∧
        (∀ U : (ouDomain ha).prod (ouDomain ha),
          ψS (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) U) =
            (lamS : ℂ) * ψS (U : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
        ψA (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1 ∧
        actualLamS K K' ν β = lamS ∧
        actualLamA K K' ν N₀ β = lamA ∧
        -- (1) Sharp weak-row numerator bounds (`ampdiagv4:weaknumeratorbound`)
        ‖ψS (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φS))‖ ≤
          C_wn * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_wn / Pstar (mZero K K' β ν).2.2.2.1 ∧
        ‖ψS (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φA))‖ ≤
          C_wn * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_wn / Pstar (mZero K K' β ν).2.2.2.1 ∧
        -- (2) Hellmann–Feynman derivative of `λ_s` and sharp bound `|λ̇_s| ≤ N(a) / Pstar a`
        DifferentiableAt ℝ (actualLamS K K' ν) β ∧
        ((β * deriv (actualLamS K K' ν) β : ℝ) : ℂ) =
          ψS (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φS)) ∧
        |β * deriv (actualLamS K K' ν) β| ≤
          C_wn * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_wn / Pstar (mZero K K' β ν).2.2.2.1 := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_dom, hdom⟩ := ampparamv4_domain_family hF hν1 hν2 hN₀
  obtain ⟨C_w, hCw0, β_wp, hwp⟩ :=
    weakdriftv4_pairings_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨C_R, hCR0, β_re, hreac⟩ :=
    ampparamv4_reaction_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨Kw, hKw0, Kb, k_b, β_wb, hwb⟩ := weak_burning_family_sharp hF hν1 hν2 hN₀
  obtain ⟨_, KN, _, _, _, hKN0, _, _, hamp_all⟩ := ampadjv4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨β_amp, hamp⟩ := hamp_all (1 / 2) (by norm_num)
  obtain ⟨Cq, _, β_dh, hdh⟩ := directHyp_family hF
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, hE_cd, hR_cd, _, hW_pt_cd, hasm⟩ := hasm_all ν hνI
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ (ρ := 1 / 32) (by norm_num) le_rfl
    (ε := 1 / 2) (by norm_num)
  obtain ⟨β_core, hcore⟩ := core_facts hF
  let Kcol : ℝ := max KN 1
  have hKcol0 : 0 ≤ Kcol := le_trans zero_le_one (le_max_right _ _)
  let C_wn0 : ℝ := (21 / 10) * C_w + 9 * 14400 * 10 ^ 5 * Kw * Kcol + 120 * Real.sqrt (max Kb 0) * C_R
  let C_wn : ℝ := 480 * C_wn0
  let k_wn : ℕ := max 80 ((k_b + 1) / 2 + 28) + 1
  refine ⟨C_wn, k_wn, by positivity,
    max (max (max β_dom β_wp) (max β_re β_wb))
      (max (max β_amp β_dh) (max (max (β_asm + 1) β_pk) (max β_core (Real.exp 800)))),
    fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ_dom, hβ_wp⟩, hβ_re, hβ_wb⟩, ⟨hβ_amp, hβ_dh⟩, ⟨hβ_asm, hβ_pk⟩, hβ_core, hβ_exp⟩ := hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβ_exp
  have hβ_asm_lt : β_asm < β := by linarith only [hβ_asm]
  -- Unpack upstream theorems at `β`
  obtain ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψS, ψA, wu, wv, hPE, hPμ, hPF, hPs0, hPs_lo, hPs_hi,
    HR, hWRD, hlamS_neg, hlamS_le1, hlamA_lt, hψS_eig, hφS_eig, hφS_norm, hφS_star, hφA_eig, hφA0,
    hφA_star, hψS1, hψS_φA, hψA1, hR_s_eq, hψS_rep, _, _, _, _, hdr_sum⟩ := hwp β hβ_wp
  obtain ⟨ha_wb, P_wb, lamS_wb, φS_wb, ψS_wb, wu_wb, wv_wb, hDW, hψS_wb_n, hlamS_wb_neg,
    hlamS_wb_le1, hint_burn, hbd_burn⟩ := hwb β hβ_wb
  obtain ⟨ha_re, Pr_re, _, _, lamS_re, lamA_re, φS_re, φA_re, _, hmemS_re, hmemA_re,
    hPE_re, hPμ_re, hPF_re, _, hlamS_re_neg, hlamS_re_le1, hlamA_re_lt, hφS_re_eig, hφS_re_norm, _,
    hφA_re_eig, hφA_re_0, _, _, _, hnormS_re, hnormA_re⟩ := hreac β hβ_re
  obtain ⟨ha_a, P_a, lamA_a, φA_a, _, _, _, _, _, _, hDA, honlyA_a, hφA_a_n, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hlamA_a_pos, _, _⟩ := hamp β hβ_amp
  obtain ⟨ha_pk, Pr_pk, R_pk, _, lamS_pk, lamA_pk, hPE_pk, hPμ_pk, hPF_pk, _, _, HR_pk,
    hlamS_pk_ex, _, _, hSs_pk, hks_pk, hdistS_pk, honlyS_pk,
    hlamA_pk_ex, habsA_pk, _, hSa_pk, hka_pk, honlyA_pk, _, _, _, honly2_pk⟩ := hpk β hβ_pk
  obtain ⟨ha_d, Pr_d, δ_d, _, Pi_s_dom, _, _, hδ_d, hPE_d, hPμ_d, hPF_d,
    _, hOp_d_hd, _, hPs_dom_cd, _, hPs_dom_props, hBase_riesz, hactS_cd, _, _, _⟩ := hdom β hβ_dom
  obtain ⟨-, hla, -, -, -, -, hμpos, -, -⟩ := hcore β hβ_core ν hνI
  obtain ⟨_, _, _, _, hf_pos, _, _, _, hvel, _, _, _, _, hER_eval⟩ := hasm β hβ_asm_lt.le
  obtain ⟨Ps_dh, hDir⟩ := hdh β hβ_dh ν hν1 hν2
  have ha800 : 800 ≤ (mZero K K' β ν).2.2.2.1 :=
    ((Real.le_log_iff_exp_le hβ_pos).mpr hβ_exp).trans hla
  have ha1_le : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith only [ha800]
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith only [ha800]
  have hμ0 : 0 < Pr.μ := by rw [hPμ]; exact hμpos
  have hPst_bds := Pstar_bounds ha1_le
  have hPst_pos : 0 < Pstar (mZero K K' β ν).2.2.2.1 :=
    lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr ha) (exp_pos _)) hPst_bds.1
  -- Scale comparisons between `Ps`, `Ps_dh`, `Pstar a`, and `Pr.μ`
  have hPs_Pstar : (Pstar (mZero K K' β ν).2.2.2.1)⁻¹ ≤
      120 * (mZero K K' β ν).2.2.2.1 ^ 2 / Ps := by
    rw [inv_le_iff_one_le_mul₀ hPst_pos, div_mul_eq_mul_div, le_div_iff₀ hPs0, one_mul]
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (mZero K K' β ν).2.2.2.1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1_le
    have h1 : Ps ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 * exp ((mZero K K' β ν).2.2.2.1 / 2) := by
      have h := mul_le_mul_of_nonneg_right hPs_hi (exp_pos ((mZero K K' β ν).2.2.2.1 / 2)).le
      rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h; exact h
    calc Ps ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 * (1 * exp ((mZero K K' β ν).2.2.2.1 / 2)) := by
          simpa only [one_mul] using h1
      _ ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 * (Real.sqrt (mZero K K' β ν).2.2.2.1 * exp ((mZero K K' β ν).2.2.2.1 / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq1 (exp_pos _).le) (by positivity)
      _ ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 * Pstar (mZero K K' β ν).2.2.2.1 :=
          mul_le_mul_of_nonneg_left hPst_bds.1 (by positivity)
  have hPstar_Ps : Ps⁻¹ ≤ 480 * ((mZero K K' β ν).2.2.2.1 + 1) / Pstar (mZero K K' β ν).2.2.2.1 := by
    rw [inv_le_iff_one_le_mul₀ hPs0, div_mul_eq_mul_div, le_div_iff₀ hPst_pos, one_mul]
    have hsq_le : Real.sqrt (mZero K K' β ν).2.2.2.1 ≤ (mZero K K' β ν).2.2.2.1 + 1 := by
      have hsq : Real.sqrt (mZero K K' β ν).2.2.2.1 ^ 2 = (mZero K K' β ν).2.2.2.1 := Real.sq_sqrt ha.le
      nlinarith only [hsq, Real.sqrt_nonneg (mZero K K' β ν).2.2.2.1, ha1_le]
    have h1 : exp ((mZero K K' β ν).2.2.2.1 / 2) ≤ 120 * Ps := by
      have h := mul_le_mul_of_nonneg_right hPs_lo (exp_pos ((mZero K K' β ν).2.2.2.1 / 2)).le
      rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at h; linarith only [h]
    calc Pstar (mZero K K' β ν).2.2.2.1 ≤ 4 * Real.sqrt (mZero K K' β ν).2.2.2.1 * exp ((mZero K K' β ν).2.2.2.1 / 2) := hPst_bds.2
      _ ≤ 4 * ((mZero K K' β ν).2.2.2.1 + 1) * (120 * Ps) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) h1 (exp_pos _).le (by positivity)
      _ = 480 * ((mZero K K' β ν).2.2.2.1 + 1) * Ps := by ring
  have hμ_Ps : Pr.μ ≤ 14400 * 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 8 / Ps := by
    have hPs_dh0 : 0 < Ps_dh := lt_of_lt_of_le (by norm_num) (P_large hDir.ha hDir.hPa.1)
    have hPs_dh1 : 1 ≤ Ps_dh := by linarith only [P_large hDir.ha hDir.hPa.1]
    have hPs_ratio : Ps ≤ 14400 * (mZero K K' β ν).2.2.2.1 ^ 2 * Ps_dh := by
      have h1 : Ps * exp (-((mZero K K' β ν).2.2.2.1 / 2)) ≤ 14400 * (mZero K K' β ν).2.2.2.1 ^ 2 *
          (Ps_dh * exp (-((mZero K K' β ν).2.2.2.1 / 2))) := by
        calc Ps * exp (-((mZero K K' β ν).2.2.2.1 / 2))
            ≤ 120 * (mZero K K' β ν).2.2.2.1 ^ 2 := hPs_hi
          _ = 14400 * (mZero K K' β ν).2.2.2.1 ^ 2 * (1 / 120) := by ring
          _ ≤ 14400 * (mZero K K' β ν).2.2.2.1 ^ 2 * (Ps_dh * exp (-((mZero K K' β ν).2.2.2.1 / 2))) :=
              mul_le_mul_of_nonneg_left hDir.hm1.1 (by positivity)
      exact le_of_mul_le_mul_right (by linarith only [h1]) (exp_pos _)
    have hinv_ν : -(1 / ν) ≤ -(1 : ℝ) := by
      have h1 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
      linarith only [h1]
    have hpow_le : Ps_dh ^ (-(1 / ν)) ≤ Ps_dh⁻¹ := by
      calc Ps_dh ^ (-(1 / ν)) ≤ Ps_dh ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hPs_dh1 hinv_ν
        _ = Ps_dh⁻¹ := Real.rpow_neg_one Ps_dh
    rw [le_div_iff₀ hPs0]
    have hμ_dh : Pr.μ ≤ 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Ps_dh⁻¹ := by
      have h1 : Pr.μ ≤ 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Ps_dh ^ (-(1 / ν)) := by
        rw [hPμ]; exact hDir.hμ.2
      exact h1.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    calc Pr.μ * Ps ≤ (10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Ps_dh⁻¹) *
          (14400 * (mZero K K' β ν).2.2.2.1 ^ 2 * Ps_dh) :=
          mul_le_mul hμ_dh hPs_ratio hPs0.le (by positivity)
      _ = 14400 * 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 8 * (Ps_dh⁻¹ * Ps_dh) := by ring
      _ = 14400 * 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 8 := by rw [inv_mul_cancel₀ hPs_dh0.ne', mul_one]
  -- Align operators across `Pr, P_wb, Pr_re, P_a, Pr_pk, Pr_d`
  have hop_wb : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le P_wb.Vm P_wb.Bm (P_wb.Cm hν0) (P_wb.Rm hν0) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hDW.hPE.trans hPE.symm)
      (fun x => (hDW.hPF x).trans (hPF x).symm) (hDW.hPμ.trans hPμ.symm) U
  have hop_re : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le Pr_re.Vm Pr_re.Bm (Pr_re.Cm hν0) (Pr_re.Rm hν0) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hPE_re.trans hPE.symm)
      (fun x => (hPF_re x).trans (hPF x).symm) (hPμ_re.trans hPμ.symm) U
  have hop_a : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le P_a.Vm P_a.Bm (P_a.Cm hν0) (P_a.Rm hν0) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hDA.hPE.trans hPE.symm)
      (fun x => (hDA.hPF x).trans (hPF x).symm) (hDA.hPμ.trans hPμ.symm) U
  have hop_pk : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hPE_pk.trans hPE.symm)
      (fun x => (hPF_pk x).trans (hPF x).symm) (hPμ_pk.trans hPμ.symm) U
  have hop_d : ∀ U : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) U =
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hPE_d.trans hPE.symm)
      (fun x => (hPF_d x).trans (hPF x).symm) (hPμ_d.trans hPμ.symm) U
  -- Align eigenvalues `lamS, lamA` with `actualLamS, actualLamA`, `lamS_wb`, `lamS_re`, `lamA_re`, `lamA_a`
  have hφS_ne : (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS_norm; exact zero_ne_one hφS_norm
  have hφA_ne : (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0; have := hφA0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha le_rfl] at this
    exact zero_ne_one this
  have hφS_wb_ne : (φS_wb : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0; have hfn := hDW.hφn; rw [h0, norm_zero] at hfn; exact zero_ne_one hfn
  have hφS_re_ne : (φS_re : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS_re_norm; exact zero_ne_one hφS_re_norm
  have hφA_re_ne : (φA_re : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0; have := hφA_re_0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha_re le_rfl] at this
    exact zero_ne_one this
  let ra : ℝ := 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)
  have hra0 : 0 < ra := lt_of_le_of_lt (abs_nonneg _) hlamA_lt
  have hlamA_eq_pk : lamA = lamA_pk :=
    Complex.ofReal_injective (honlyA_pk φA (lamA : ℂ) hφA_ne ((hop_pk φA).trans hφA_eig)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlamA_lt))
  have hlamA_re_eq_pk : lamA_re = lamA_pk :=
    Complex.ofReal_injective (honlyA_pk φA_re (lamA_re : ℂ) hφA_re_ne
      ((hop_pk φA_re).trans ((hop_re φA_re).symm.trans hφA_re_eig))
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlamA_re_lt))
  have hlamA_a_eq_pk : lamA_a = lamA_pk := by
    obtain ⟨w_p, hw_ne, hw_eig⟩ := hlamA_pk_ex
    exact (Complex.ofReal_injective (honlyA_a w_p (lamA_pk : ℂ) hw_ne
      ((hop_a w_p).trans ((hop_pk w_p).symm.trans hw_eig))
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact habsA_pk))).symm
  have hlamA_pos : 0 < lamA_pk := by linarith only [hlamA_a_eq_pk, hlamA_a_pos]
  have hlamS_eq_pk : lamS = lamS_pk := by
    have hlt : ‖(lamS : ℂ)‖ < 1 / 32 * (mZero K K' β ν).2.2.2.1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS_le1, ha800]
    rcases honly2_pk φS (lamS : ℂ) hφS_ne ((hop_pk φS).trans hφS_eig) hlt with h | h
    · exact Complex.ofReal_injective h
    · exfalso; have := Complex.ofReal_injective h; linarith only [this, hlamS_neg, hlamA_pos]
  have hlamS_wb_eq_pk : lamS_wb = lamS_pk := by
    have hlt : ‖(lamS_wb : ℂ)‖ < 1 / 32 * (mZero K K' β ν).2.2.2.1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS_wb_le1, ha800]
    rcases honly2_pk φS_wb (lamS_wb : ℂ) hφS_wb_ne
        ((hop_pk φS_wb).trans ((hop_wb φS_wb).symm.trans hDW.hφe)) hlt with h | h
    · exact Complex.ofReal_injective h
    · exfalso; have := Complex.ofReal_injective h
      linarith only [this, hlamS_wb_neg, hlamA_pos]
  have hlamS_re_eq_pk : lamS_re = lamS_pk := by
    have hlt : ‖(lamS_re : ℂ)‖ < 1 / 32 * (mZero K K' β ν).2.2.2.1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS_re_le1, ha800]
    rcases honly2_pk φS_re (lamS_re : ℂ) hφS_re_ne
        ((hop_pk φS_re).trans ((hop_re φS_re).symm.trans hφS_re_eig)) hlt with h | h
    · exact Complex.ofReal_injective h
    · exfalso; have := Complex.ofReal_injective h; linarith only [this, hlamS_re_neg, hlamA_pos]
  have hactS : actualLamS K K' ν β = lamS := by
    rw [actualLamS_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hlamS_pk_ex hdistS_pk honlyS_pk, hlamS_eq_pk]
  have hactA : actualLamA K K' ν N₀ β = lamA := by
    rw [actualLamA_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hlamA_pk_ex habsA_pk honlyA_pk, hlamA_eq_pk]
  -- Align columns `φA_a, φA_re` with `φA`, and `φS_wb, φS_re` with `φS` up to unit scalar
  have hφA_a_eq : (φA_a : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA :=
    ampparamv4_ampCol_unique ha_pk hν1 hν2 HR_pk hra0 hSa_pk hka_pk
      ((hop_pk φA_a).trans ((hop_a φA_a).symm.trans hDA.hφe))
      ((hop_pk φA).trans hφA_eig) hDA.hφ0 hφA0
      (by rw [hlamA_a_eq_pk]; exact habsA_pk) hlamA_lt
  have hφA_re_eq : (φA_re : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA :=
    ampparamv4_ampCol_unique ha_pk hν1 hν2 HR_pk hra0 hSa_pk hka_pk
      ((hop_pk φA_re).trans ((hop_re φA_re).symm.trans hφA_re_eig))
      ((hop_pk φA).trans hφA_eig) hφA_re_0 hφA0 hlamA_re_lt hlamA_lt
  have hrs_pos : 0 < 1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖ :=
    lt_of_le_of_lt dist_nonneg hdistS_pk
  obtain ⟨tS_re, hntS_re, hφS_re_sc⟩ := ampparamv4_weakCol_scale ha_pk hν1 hν2 HR_pk hrs_pos hSs_pk hks_pk
    ((hop_pk φS).trans hφS_eig) ((hop_pk φS_re).trans ((hop_re φS_re).symm.trans hφS_re_eig))
    hφS_norm hφS_re_norm (by rw [hlamS_eq_pk]; exact hdistS_pk) (by rw [hlamS_re_eq_pk]; exact hdistS_pk)
  obtain ⟨tS_wb, hntS_wb, hφS_wb_sc⟩ := ampparamv4_weakCol_scale ha_pk hν1 hν2 HR_pk hrs_pos hSs_pk hks_pk
    ((hop_pk φS_wb).trans ((hop_wb φS_wb).symm.trans hDW.hφe)) ((hop_pk φS).trans hφS_eig)
    hDW.hφn hφS_norm (by rw [hlamS_wb_eq_pk]; exact hdistS_pk) (by rw [hlamS_eq_pk]; exact hdistS_pk)
  -- Identify `‖ψS g‖ = ‖ψS_wb g‖` via `norm_eigenrow_eq_of_rank_one`!
  have hnorm_ψS_eq : ∀ g, ‖ψS g‖ = ‖ψS_wb g‖ := by
    obtain ⟨R₀, HR₀, hR₀d, _, _⟩ :=
      coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
    have hL_pk : coupledLin ha_pk hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) =
        coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) := by
      ext1 w; exact hop_pk w
    have hSs_Pr : sphere (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
        (1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) ⊆
        nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := by
      rw [← hL_pk]; exact hSs_pk
    have hPi0 : ∀ g, rieszP R₀ (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
        (1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) g = ψS g • (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := fun g => by
      rw [rieszP_congr_res HR₀ HR hrs_pos.le hSs_Pr]; exact hR_s_eq g
    have hψwb_eig_Pr : ∀ u : (ouDomain ha).prod (ouDomain ha),
        ψS_wb (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) u) =
          (lamS : ℂ) * ψS_wb (u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := fun u => by
      change ψS_wb (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) u) = _
      rw [← hop_wb u, hDW.hψe u, hlamS_wb_eq_pk, ← hlamS_eq_pk]
    exact norm_eigenrow_eq_of_rank_one HR₀ hrs_pos hSs_Pr (hR₀d.continuousOn.mono hSs_Pr)
      (by rw [hlamS_eq_pk]; exact hdistS_pk) hψwb_eig_Pr hDW.hψ1 hPi0 hntS_wb hφS_wb_sc
  -- Build a.e. reaction factors `BφS, BφA` and apply `ampdiagv4_weak_num_at` using `ψS_wb`!
  have hBφS_ae : ((tS_re • hmemS_re.toLp _ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) : ℝ → ℂ)
      =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1]
      reactionDerivFactor K K' ν β
        (ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1)
        (ouRep ha (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2) := by
    filter_upwards [Lp.coeFn_smul tS_re (hmemS_re.toLp _), hmemS_re.coeFn_toLp,
      ae_ouMeasure_of_pos (b := (mZero K K' β ν).2.2.2.1) fun x hx => hx] with x hsm hlp hpos
    rw [hsm, Pi.smul_apply, hlp, smul_eq_mul]
    have h1 : ouRep ha φS.1.1 x = tS_re * ouRep ha φS_re.1.1 x := by
      have hfm := mem_formDomain_of_ouDomain ha ⟨φS_re.1.1, (Submodule.mem_prod.mp φS_re.2).1⟩
      rw [hφS_re_sc, Prod.smul_fst, ouRep_smul_of_mem ha tS_re hfm (smul_mem_formDomain ha tS_re hfm) hpos.le]
    have h2 : ouRep ha φS.1.2 x = tS_re * ouRep ha φS_re.1.2 x := by
      have hfm := mem_formDomain_of_ouDomain ha ⟨φS_re.1.2, (Submodule.mem_prod.mp φS_re.2).2⟩
      rw [hφS_re_sc, Prod.smul_snd, ouRep_smul_of_mem ha tS_re hfm (smul_mem_formDomain ha tS_re hfm) hpos.le]
    unfold reactionDerivFactor; rw [h1, h2]; ring
  have hBφA_ae : ((hmemA_re.toLp _ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) : ℝ → ℂ)
      =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1]
      reactionDerivFactor K K' ν β
        (ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1)
        (ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2) := by
    simpa only [hφA_re_eq] using hmemA_re.coeFn_toLp
  have hφS_nle : ‖(φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤ Kcol * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 := by
    rw [hφS_norm]
    have h1 : (1 : ℝ) ≤ Kcol := le_max_right KN 1
    have h2 : (1 : ℝ) ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 := one_le_pow₀ ha1
    nlinarith only [h1, h2]
  have hφA_nle : ‖(φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤ Kcol * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 := by
    rw [← hφA_a_eq]
    exact hφA_a_n.trans (mul_le_mul_of_nonneg_right (le_max_left KN 1) (by positivity))
  have hdrS_wb : ‖ψS_wb (dom0Dil ha (dom0OfDom ha φS))‖ ≤
      C_w * ((mZero K K' β ν).2.2.2.1 + 1) ^ 80 / Ps := by
    rw [← hnorm_ψS_eq]
    have h1 : ‖ψS (dom0Dil ha (dom0OfDom ha φS))‖ ≤
        ‖ψS (dom0Dil ha (dom0OfDom ha φS))‖ + ‖ψS (dom0Dil ha (dom0OfDom ha φA))‖ :=
      le_add_of_nonneg_right (norm_nonneg _)
    exact h1.trans hdr_sum
  have hdrA_wb : ‖ψS_wb (dom0Dil ha (dom0OfDom ha φA))‖ ≤
      C_w * ((mZero K K' β ν).2.2.2.1 + 1) ^ 80 / Ps := by
    rw [← hnorm_ψS_eq]
    have h1 : ‖ψS (dom0Dil ha (dom0OfDom ha φA))‖ ≤
        ‖ψS (dom0Dil ha (dom0OfDom ha φS))‖ + ‖ψS (dom0Dil ha (dom0OfDom ha φA))‖ :=
      le_add_of_nonneg_left (norm_nonneg _)
    exact h1.trans hdr_sum
  have hPwb_E : ∀ x (hx : 0 < x), P_wb.E x = ProfileC1.refE K K' ν β x := fun x hx => by
    rw [hDW.hPE]; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx.le]
  have hnumS_Ps : ‖ψS (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φS))‖ ≤
      C_wn0 * ((mZero K K' β ν).2.2.2.1 + 1) ^ (max 80 ((k_b + 1) / 2 + 28)) / Ps := by
    rw [hnorm_ψS_eq]
    exact ampdiagv4_weak_num_at ha800 hν0 hμ0.le hPs0 hKw0 hCw0 hCR0 hβ_asm_lt hE_cd hR_cd
      (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).1)
      (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2)
      hf_pos (fun ξ hξ => ((hW_pt_cd ξ hξ).2.contDiffAt
        (Filter.mem_of_superset (Ioi_mem_nhds hβ_asm_lt) Ioi_subset_Ici_self)).differentiableAt one_ne_zero)
      (abs_le.mpr ⟨by linarith only [hvel.1], hvel.2.1⟩) (by rw [hPμ]; exact hvel.2.2.1)
      hμ_Ps hPs_Pstar hPwb_E hDW.hwu hDW.hwv hDW.hrep hψS_wb_n hint_burn hbd_burn hKcol0
      hφS_nle hdrS_wb hBφS_ae (by rw [norm_smul, hntS_re, one_mul]; exact hnormS_re)
  have hnumA_Ps : ‖ψS (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φA))‖ ≤
      C_wn0 * ((mZero K K' β ν).2.2.2.1 + 1) ^ (max 80 ((k_b + 1) / 2 + 28)) / Ps := by
    rw [hnorm_ψS_eq]
    exact ampdiagv4_weak_num_at ha800 hν0 hμ0.le hPs0 hKw0 hCw0 hCR0 hβ_asm_lt hE_cd hR_cd
      (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).1)
      (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2)
      hf_pos (fun ξ hξ => ((hW_pt_cd ξ hξ).2.contDiffAt
        (Filter.mem_of_superset (Ioi_mem_nhds hβ_asm_lt) Ioi_subset_Ici_self)).differentiableAt one_ne_zero)
      (abs_le.mpr ⟨by linarith only [hvel.1], hvel.2.1⟩) (by rw [hPμ]; exact hvel.2.2.1)
      hμ_Ps hPs_Pstar hPwb_E hDW.hwu hDW.hwv hDW.hrep hψS_wb_n hint_burn hbd_burn hKcol0
      hφA_nle hdrA_wb hBφA_ae hnormA_re
  have hconv : ∀ y : ℝ, y ≤ C_wn0 * ((mZero K K' β ν).2.2.2.1 + 1) ^ (max 80 ((k_b + 1) / 2 + 28)) / Ps →
      y ≤ C_wn * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_wn / Pstar (mZero K K' β ν).2.2.2.1 := fun y hy => by
    have h1 : C_wn0 * ((mZero K K' β ν).2.2.2.1 + 1) ^ (max 80 ((k_b + 1) / 2 + 28)) / Ps ≤
        C_wn * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_wn / Pstar (mZero K K' β ν).2.2.2.1 := by
      rw [div_eq_mul_inv]
      calc C_wn0 * ((mZero K K' β ν).2.2.2.1 + 1) ^ (max 80 ((k_b + 1) / 2 + 28)) * Ps⁻¹
          ≤ C_wn0 * ((mZero K K' β ν).2.2.2.1 + 1) ^ (max 80 ((k_b + 1) / 2 + 28)) *
              (480 * ((mZero K K' β ν).2.2.2.1 + 1) / Pstar (mZero K K' β ν).2.2.2.1) :=
            mul_le_mul_of_nonneg_left hPstar_Ps (by positivity)
        _ = C_wn * (((mZero K K' β ν).2.2.2.1 + 1) ^ (max 80 ((k_b + 1) / 2 + 28)) *
              ((mZero K K' β ν).2.2.2.1 + 1)) / Pstar (mZero K K' β ν).2.2.2.1 := by
            simp only [C_wn]; ring
        _ = C_wn * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_wn / Pstar (mZero K K' β ν).2.2.2.1 := by
            simp only [k_wn, pow_succ]
    exact hy.trans h1
  have hnumS := hconv _ hnumS_Ps
  have hnumA := hconv _ hnumA_Ps
  -- Hellmann–Feynman derivative of `actualLamS` via `v(t) := Pi_s_dom t φS` (no moving-Gaussian normalization!)
  have hβ_mem : β ∈ ball β δ_d := Metric.mem_ball_self hδ_d
  have hnhds_d : ball β δ_d ∈ 𝓝 β := Metric.isOpen_ball.mem_nhds hβ_mem
  have hd_lamS : HasDerivAt (actualLamS K K' ν) (deriv (actualLamS K K' ν) β) β :=
    ((hactS_cd.contDiffAt hnhds_d).differentiableAt one_ne_zero).hasDerivAt
  let v_dom : ℝ → dom0Submodule ha_d := fun t =>
    Pi_s_dom t (φS : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
  have hv_cd : ContDiffOn ℝ 1 v_dom (ball β δ_d) := contDiffOn_apply_clm _ hPs_dom_cd
  have hd_v : HasDerivAt v_dom (deriv v_dom β) β :=
    ((hv_cd.contDiffAt hnhds_d).differentiableAt one_ne_zero).hasDerivAt
  have hd_L : HasDerivAt (physOpDom K K' β ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0))
      (physOpDomDeriv K K' ν ha_d β) β := hOp_d_hd β hβ_mem
  have hd_lhs : HasDerivAt
      (fun t => physOpDom K K' β ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) t (v_dom t))
      (physOpDomDeriv K K' ν ha_d β (v_dom β) +
        physOpDom K K' β ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) β (deriv v_dom β)) β :=
    hasDerivAt_clm_apply_clm hd_L hd_v
  have hd_rhs : HasDerivAt (fun t => (actualLamS K K' ν t : ℂ) • dom0Incl ha_d (v_dom t))
      (((deriv (actualLamS K K' ν) β : ℝ) : ℂ) • dom0Incl ha_d (v_dom β) +
        (actualLamS K K' ν β : ℂ) • dom0Incl ha_d (deriv v_dom β)) β := by
    have hd1 : HasDerivAt (fun t => (actualLamS K K' ν t : ℂ)) ((deriv (actualLamS K K' ν) β : ℝ) : ℂ) β :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt β hd_lamS
    have hd2 : HasDerivAt (fun t => dom0Incl ha_d (v_dom t)) (dom0Incl ha_d (deriv v_dom β)) β :=
      ((dom0Incl ha_d).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β hd_v
    exact (hd1.smul hd2).congr_deriv (add_comm _ _)
  have hev_eq : (fun t => physOpDom K K' β ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) t (v_dom t))
      =ᶠ[𝓝 β] (fun t => (actualLamS K K' ν t : ℂ) • dom0Incl ha_d (v_dom t)) := by
    filter_upwards [hnhds_d] with t ht
    exact (hPs_dom_props t ht).2.2.1 _
  have hderiv_eq : physOpDomDeriv K K' ν ha_d β (v_dom β) +
      physOpDom K K' β ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) β (deriv v_dom β) =
      ((deriv (actualLamS K K' ν) β : ℝ) : ℂ) • dom0Incl ha_d (v_dom β) +
        (actualLamS K K' ν β : ℂ) • dom0Incl ha_d (deriv v_dom β) :=
    (hd_lhs.congr_of_eventuallyEq hev_eq.symm).unique hd_rhs
  have hv_at_β : v_dom β = dom0OfDom ha_d φS := by
    have hL_d : coupledLin ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) =
        coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) := by
      ext1 w; exact hop_d w
    have HR_d : IsResolventOn (coupledLin ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0))
        (nonEig (coupledLin ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0))) R := by
      rw [hL_d]; exact HR
    have hPs0 := (hBase_riesz R HR_d).1
    apply dom0Incl_injective ha_d
    rw [dom0Incl_dom0OfDom]
    have h1 := congrArg (fun T : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] _ => T (φS : Lp ℂ 2 _ × Lp ℂ 2 _)) hPs0
    change dom0Incl ha_d (v_dom β) = _ at h1
    rw [h1, hR_s_eq, hψS1, one_smul]
  have hψS_L0 : ∀ w : dom0Submodule ha_d,
      ψS (physOpDom K K' β ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) β w) =
        (lamS : ℂ) * ψS (dom0Incl ha_d w) := fun w => by
    rw [physOpDom_apply_eq_driftFamily]
    have hdrift0 : driftFamily ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0)
        (ProfileC1.refA K K' ν) (physMultPert K K' ν β ha_d) β (dom0ToDom ha_d w) =
        coupledOp ha_d hν1 hν2.le Pr_d.Vm Pr_d.Bm (Pr_d.Cm hν0) (Pr_d.Rm hν0) (dom0ToDom ha_d w) := by
      simp [driftFamily, ProfileC1.refA, physMultPert_self]; rfl
    rw [hdrift0, hop_d]
    exact hψS_eig (dom0ToDom ha_d w)
  have hHF_raw : ((deriv (actualLamS K K' ν) β : ℝ) : ℂ) =
      ψS (physOpDomDeriv K K' ν ha β (dom0OfDom ha φS)) := by
    have h1 := congrArg ψS hderiv_eq
    rw [map_add, map_add, map_smul, map_smul, hψS_L0, hv_at_β, dom0Incl_dom0OfDom, hψS1,
      hactS, smul_eq_mul, smul_eq_mul, mul_one] at h1
    linear_combination -h1
  have hHF : ((β * deriv (actualLamS K K' ν) β : ℝ) : ℂ) =
      ψS (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φS)) := by
    rw [ψS.map_smul_of_tower, ← hHF_raw, Complex.real_smul, Complex.ofReal_mul]
  have hlamS_bd : |β * deriv (actualLamS K K' ν) β| ≤
      C_wn * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_wn / Pstar (mZero K K' β ν).2.2.2.1 := by
    have h1 := congrArg norm hHF
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    rw [h1]; exact hnumS
  exact ⟨ha, Pr, Ps, lamS, lamA, φS, φA, ψS, ψA, hPE, hPμ, hPF, hPs0, hlamS_neg,
    hφS_eig, hφS_norm, hφS_star, hφA_eig, hφA0, hφA_star, hψS1, hψS_φA, hψS_eig, hψA1,
    hactS, hactA, hnumS, hnumA, hd_lamS.differentiableAt, hHF, hlamS_bd⟩

end AmpDiagWeakNumerator

/-! ### Section 3: Lemma `ampdiagv4:column` -/

section AmpDiagColumn

variable {K K' : ℝ → ℝ → ℝ}

/-- Helper: on `Ioc 0 (a ^ (-(1/2)))` (for `1 ≤ a`), `∫_{Ioc 0 b} ‖f s‖^2 ≤ 2 * ‖g‖_{ouMeasure a}^2`
whenever `(g : ℝ → ℂ) =ᵐ[ouMeasure a] f` and `f` is continuous on `Icc 0 b`. -/
lemma l2_sq_Ioc_inv_sqrt_le {a : ℝ} (ha1 : 1 ≤ a) (g : Lp ℂ 2 (ouMeasure a))
    {f : ℝ → ℂ} (hfc : ContinuousOn f (Icc 0 (a ^ (-(1 / 2 : ℝ)))))
    (hae : (g : ℝ → ℂ) =ᵐ[ouMeasure a] f) :
    ∫ s in Ioc 0 (a ^ (-(1 / 2 : ℝ))), ‖f s‖ ^ 2 ≤ 2 * ‖g‖ ^ 2 := by
  have ha : 0 < a := lt_of_lt_of_le one_pos ha1
  let b : ℝ := a ^ (-(1 / 2 : ℝ))
  have hb0 : 0 < b := Real.rpow_pos_of_pos ha _
  have hb_sq : a * b ^ 2 = 1 := by
    simp only [b, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ ha.ne']
  have hgnorm_sq : ‖g‖ ^ 2 = ∫ s in Ioi 0, gw a s * ‖(g : ℝ → ℂ) s‖ ^ 2 := by
    rw [norm_sq_eq_integral, integral_ouMeasure_real]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [show ouW a s = gw a s by unfold ouW gw; congr 1; ring]
  have hg_int : IntegrableOn (fun s => gw a s * ‖(g : ℝ → ℂ) s‖ ^ 2) (Ioi 0) := by
    have h1 : Integrable (fun s => ‖(g : ℝ → ℂ) s‖ ^ 2) (ouMeasure a) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
    unfold ouMeasure at h1
    rw [integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
    have h1' : IntegrableOn (fun s => ‖(g : ℝ → ℂ) s‖ ^ 2 * (ENNReal.ofReal (ouW a s)).toReal) (Ioi 0) :=
      ⟨h1.1, h1.2⟩
    refine h1'.congr_fun (fun s _ => ?_) measurableSet_Ioi
    dsimp only
    rw [ENNReal.toReal_ofReal (ouW_pos a s).le,
      show ouW a s = gw a s by unfold ouW gw; congr 1; ring, mul_comm]
  have hae_Ioi : (g : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] f := (ouMeasure_ac a).ae_le hae
  have hae_Ioc : (g : ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 b)] f :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hae_Ioi
  have hfsq_int : IntegrableOn (fun s => ‖f s‖ ^ 2) (Ioc 0 b) :=
    (hfc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h1_le_2gw : ∀ s ∈ Ioc 0 b, (1 : ℝ) ≤ 2 * gw a s := fun s hs => by
    have hs2 : s ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hs.1.le hs.2 2
    have hle : a * s ^ 2 / 2 ≤ 1 / 2 := by
      calc a * s ^ 2 / 2 ≤ a * b ^ 2 / 2 := by nlinarith only [ha, hs2]
        _ = 1 / 2 := by rw [hb_sq]
    have hge : exp (-(1 / 2 : ℝ)) ≤ gw a s := by
      unfold gw; exact exp_le_exp.mpr (by linarith only [hle])
    have he2 : exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : exp (1 / 2 : ℝ) ^ 2 ≤ 4 := by
        rw [← exp_nat_mul]; norm_num
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith only [hsq, exp_pos (1 / 2 : ℝ)]
    have h2e : (1 : ℝ) ≤ 2 * exp (-(1 / 2 : ℝ)) := by
      rw [exp_neg]
      have h := mul_le_mul_of_nonneg_right he2 (inv_nonneg.mpr (exp_pos (1 / 2 : ℝ)).le)
      rw [mul_inv_cancel₀ (exp_pos (1 / 2 : ℝ)).ne'] at h
      exact h
    linarith only [h2e, mul_le_mul_of_nonneg_left hge two_pos.le]
  have hle_Ioc : ∫ s in Ioc 0 b, ‖f s‖ ^ 2 ≤ ∫ s in Ioc 0 b, 2 * (gw a s * ‖(g : ℝ → ℂ) s‖ ^ 2) := by
    refine setIntegral_mono_ae_restrict hfsq_int ((hg_int.mono_set Ioc_subset_Ioi_self).const_mul 2) ?_
    filter_upwards [hae_Ioc, self_mem_ae_restrict measurableSet_Ioc] with s hgs hs
    rw [hgs]
    have h1 := h1_le_2gw s hs
    calc ‖f s‖ ^ 2 = 1 * ‖f s‖ ^ 2 := (one_mul _).symm
      _ ≤ (2 * gw a s) * ‖f s‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = 2 * (gw a s * ‖f s‖ ^ 2) := by ring
  have hsub : ∫ s in Ioc 0 b, 2 * (gw a s * ‖(g : ℝ → ℂ) s‖ ^ 2) ≤
      ∫ s in Ioi 0, 2 * (gw a s * ‖(g : ℝ → ℂ) s‖ ^ 2) :=
    setIntegral_mono_set (hg_int.const_mul 2)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s _ =>
        mul_nonneg two_pos.le (mul_nonneg (gw_pos a s).le (sq_nonneg _))))
      (Eventually.of_forall Ioc_subset_Ioi_self)
  rw [integral_const_mul] at hle_Ioc
  rw [integral_const_mul, integral_const_mul, ← hgnorm_sq] at hsub
  exact hle_Ioc.trans hsub

/-- Elementary 4-term Cauchy–Schwarz sum-of-squares inequality in `ℝ`. -/
private lemma sq_sum4_le (x₁ x₂ x₃ x₄ : ℝ) :
    (x₁ + x₂ + x₃ + x₄) ^ 2 ≤ 4 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) := by
  nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃), sq_nonneg (x₁ - x₄),
    sq_nonneg (x₂ - x₃), sq_nonneg (x₂ - x₄), sq_nonneg (x₃ - x₄)]

/-- Elementary 7-term Cauchy–Schwarz sum-of-squares inequality in `ℝ`. -/
private lemma sq_sum7_le (x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℝ) :
    (x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇) ^ 2 ≤
      8 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 + x₅ ^ 2 + x₆ ^ 2 + x₇ ^ 2) := by
  have h1 : ((x₁ + x₂ + x₃ + x₄) + (x₅ + x₆ + x₇)) ^ 2 ≤
      2 * ((x₁ + x₂ + x₃ + x₄) ^ 2 + (x₅ + x₆ + x₇) ^ 2) := by
    nlinarith [sq_nonneg ((x₁ + x₂ + x₃ + x₄) - (x₅ + x₆ + x₇))]
  have h2 := sq_sum4_le x₁ x₂ x₃ x₄
  have h3 := sq_sum4_le x₅ x₆ x₇ 0
  simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h3
  have heq : x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇ = (x₁ + x₂ + x₃ + x₄) + (x₅ + x₆ + x₇) := by ring
  rw [heq]; linarith only [h1, h2, h3]

/-- Elementary sum-of-squares bound for 7 nonnegative reals: `∑ x_i^2 ≤ (∑ x_i)^2`. -/
private lemma sum7_sq_le_sq_sum7 {x₁ x₂ x₃ x₄ x₅ x₆ x₇ : ℝ}
    (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃) (h₄ : 0 ≤ x₄)
    (h₅ : 0 ≤ x₅) (h₆ : 0 ≤ x₆) (h₇ : 0 ≤ x₇) :
    x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 + x₅ ^ 2 + x₆ ^ 2 + x₇ ^ 2 ≤
      (x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇) ^ 2 := by
  have h2sq : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → u ^ 2 + v ^ 2 ≤ (u + v) ^ 2 := fun hu hv => by
    nlinarith only [mul_nonneg hu hv]
  have s12 := h2sq h₁ h₂
  have s123 := h2sq (add_nonneg h₁ h₂) h₃
  have s1234 := h2sq (add_nonneg (add_nonneg h₁ h₂) h₃) h₄
  have s12345 := h2sq (add_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) h₄) h₅
  have s123456 := h2sq (add_nonneg (add_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) h₄) h₅) h₆
  have s1234567 := h2sq (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) h₄) h₅) h₆) h₇
  linarith only [s12, s123, s1234, s12345, s123456, s1234567]

/-- Opaque-operator helper to differentiate `L_dom t (φ_dom t) = (lam t : ℂ) • dom0Incl (φ_dom t)`
and `dom0EvalU0 (φ_dom t) = 1` at `β`, avoiding `isDefEq` blowup in `ampdiagv4_column_family`. -/
private lemma ampdiagv4_diff_eig_at {a β δ lam0 : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    {L_dom : ℝ → dom0Submodule ha →L[ℂ] (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {L_deriv : dom0Submodule ha →L[ℂ] (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {L_lin : (ouDomain ha).prod (ouDomain ha) →ₗ[ℂ] (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    {lam : ℝ → ℝ} {φ_dom : ℝ → dom0Submodule ha} {φ0 : (ouDomain ha).prod (ouDomain ha)}
    (hd_L : HasDerivAt L_dom L_deriv β)
    (hlam_cd : ContDiffOn ℝ 1 lam (ball β δ))
    (hφ_cd : ContDiffOn ℝ 1 φ_dom (ball β δ))
    (heig : ∀ t ∈ ball β δ, L_dom t (φ_dom t) = (lam t : ℂ) • dom0Incl ha (φ_dom t))
    (hu0 : ∀ t ∈ ball β δ, dom0EvalU0 ha (φ_dom t) = 1)
    (hL0 : ∀ w : dom0Submodule ha, L_dom β w = L_lin (dom0ToDom ha w))
    (hφ_at : φ_dom β = dom0OfDom ha φ0)
    (hlam_at : lam β = lam0) :
    β • L_deriv (dom0OfDom ha φ0) + L_lin (dom0ToDom ha (β • deriv φ_dom β)) =
      ((β * deriv lam β : ℝ) : ℂ) • (φ0 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) +
        (lam0 : ℂ) • dom0Incl ha (β • deriv φ_dom β) ∧
    dom0EvalU0 ha (β • deriv φ_dom β) = 0 := by
  have hβ_mem : β ∈ ball β δ := Metric.mem_ball_self hδ
  have hnhds : ball β δ ∈ 𝓝 β := isOpen_ball.mem_nhds hβ_mem
  have hd_lam : HasDerivAt lam (deriv lam β) β :=
    ((hlam_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_φ : HasDerivAt φ_dom (deriv φ_dom β) β :=
    ((hφ_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_lhs := hasDerivAt_clm_apply_clm hd_L hd_φ
  have hd_rhs : HasDerivAt (fun t => (lam t : ℂ) • dom0Incl ha (φ_dom t))
      (((deriv lam β : ℝ) : ℂ) • dom0Incl ha (φ_dom β) +
        (lam β : ℂ) • dom0Incl ha (deriv φ_dom β)) β := by
    have hd1 : HasDerivAt (fun t => (lam t : ℂ)) ((deriv lam β : ℝ) : ℂ) β :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt β hd_lam
    have hd2 : HasDerivAt (fun t => dom0Incl ha (φ_dom t)) (dom0Incl ha (deriv φ_dom β)) β :=
      ((dom0Incl ha).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β hd_φ
    exact (hd1.smul hd2).congr_deriv (add_comm _ _)
  have hev_eig : (fun t => L_dom t (φ_dom t)) =ᶠ[𝓝 β] (fun t => (lam t : ℂ) • dom0Incl ha (φ_dom t)) := by
    filter_upwards [hnhds] with t ht; exact heig t ht
  have hraw := (hd_lhs.congr_of_eventuallyEq hev_eig.symm).unique hd_rhs
  constructor
  · have hsm : ∀ (r : ℝ) (z : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)),
        r • z = (r : ℂ) • z := fun r z =>
      Prod.ext (Complex.coe_smul r z.1).symm (Complex.coe_smul r z.2).symm
    have h1 := congrArg (β • ·) hraw
    rw [smul_add, smul_add, hφ_at, dom0Incl_dom0OfDom, hlam_at, hL0] at h1
    have hdom_smul : dom0ToDom ha (β • deriv φ_dom β) = (β : ℂ) • dom0ToDom ha (deriv φ_dom β) := by
      apply Subtype.ext
      change dom0Incl ha (β • deriv φ_dom β) = (β : ℂ) • dom0Incl ha (deriv φ_dom β)
      rw [(dom0Incl ha).map_smul_of_tower, hsm]
    have hL_smul : β • L_lin (dom0ToDom ha (deriv φ_dom β)) = L_lin (dom0ToDom ha (β • deriv φ_dom β)) := by
      rw [hdom_smul, L_lin.map_smul, ← hsm]
    have hr1 : β • (((deriv lam β : ℝ) : ℂ) • (φ0 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) =
        ((β * deriv lam β : ℝ) : ℂ) • (φ0 : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
      rw [hsm, smul_smul, ← Complex.ofReal_mul]
    have hr2 : β • ((lam0 : ℂ) • dom0Incl ha (deriv φ_dom β)) =
        (lam0 : ℂ) • dom0Incl ha (β • deriv φ_dom β) := by
      rw [(dom0Incl ha).map_smul_of_tower, smul_comm]
    rw [hL_smul, hr1, hr2] at h1
    exact h1
  · have hd_ev : HasDerivAt (fun t => dom0EvalU0 ha (φ_dom t)) (dom0EvalU0 ha (deriv φ_dom β)) β :=
      ((dom0EvalU0 ha).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β hd_φ
    have hev_1 : (fun t => dom0EvalU0 ha (φ_dom t)) =ᶠ[𝓝 β] fun _ => (1 : ℂ) := by
      filter_upwards [hnhds] with t ht; exact hu0 t ht
    have h0 : dom0EvalU0 ha (deriv φ_dom β) = 0 :=
      (hd_ev.congr_of_eventuallyEq hev_1.symm).unique (hasDerivAt_const β (1 : ℂ))
    rw [(dom0EvalU0 ha).map_smul_of_tower, h0, smul_zero]

set_option maxHeartbeats 2000000 in
/-- Point-level operator decomposition and polynomial norm bound for `φ̇_amp` (`ampdiagv4:column`),
keeping `ampdiagv4_column_family` concise and well under the heartbeat budget. -/
lemma ampdiagv4_column_at {K K' : ℝ → ℝ → ℝ}
    {a ν β₁ β lamS lamA lamAdot KN C_wn C_lam C_ord D_ord C_amb C_dil C_R : ℝ}
    {k_wn k_lam : ℕ}
    (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hβ_lt : β₁ < β)
    (hKN0 : 0 ≤ KN) (hCwn0 : 0 ≤ C_wn) (hClam0 : 0 ≤ C_lam)
    (hCord0 : 0 ≤ C_ord) (hDord0 : 0 ≤ D_ord) (hCamb0 : 0 ≤ C_amb)
    (hCdil0 : 0 ≤ C_dil) (hCR0 : 0 ≤ C_R)
    (hE_cd : ContDiffOn ℝ 1 (ProfileC1.refEBcf K K' ν) (Ici β₁))
    (hR_cd : ContDiffOn ℝ 1 (ProfileC1.refRBcf K K' ν) (Ici β₁))
    (hE_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ)
    (hR_val : ∀ t ≥ β₁, ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ)
    (hf_pos : ∀ ξ ≥ 0, 0 < ProfileC1.refF K K' ν β ξ)
    (hW_pt : ∀ ξ ≥ 0, DifferentiableAt ℝ (fun t => ProfileC1.refW K K' ν t ξ) β)
    (ha_vel : |β * deriv (ProfileC1.refA K K' ν) β| ≤ 21 / 10)
    (hμ_vel : |β * deriv (ProfileC1.refMu K K' ν) β| ≤ 9 * ProfileC1.refMu K K' ν β)
    {Pr : CoupledProfile}
    (hPrEc : Continuous Pr.E) (hPrFc : Continuous Pr.F)
    (hPrE_eq : ∀ x, 0 < x → Pr.E x = ProfileC1.refE K K' ν β x)
    (hPrμ_eq : Pr.μ = ProfileC1.refMu K K' ν β)
    (hPrμ0 : 0 ≤ Pr.μ) (hPrμ1 : Pr.μ ≤ 1)
    (hE_b : ∀ x ∈ Icc 0 (a ^ (-(1 / 2 : ℝ))), Pr.E x ≤ 1)
    (hF_b : ∀ x ∈ Icc 0 (a ^ (-(1 / 2 : ℝ))), Pr.F x ≤ 1)
    {R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (HR : IsResolventOn
      (coupledLin (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) hν1 hν2.le
        Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))
      (nonEig (coupledLin (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) hν1 hν2.le
        Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R)
    (hS_sub : sphere (0 : ℂ) (1 / 32 * a) ⊆
      nonEig (coupledLin (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) hν1 hν2.le
        Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))))
    (hRc : ContinuousOn R (sphere (0 : ℂ) (1 / 32 * a)))
    (hlamS_le1 : |lamS| ≤ 1) (hlamA_le1 : |lamA| ≤ 1)
    (hlamAdot : |lamAdot| ≤ C_lam * (a + 1) ^ k_lam)
    {φS φA : (ouDomain (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)).prod
      (ouDomain (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800))}
    {ψS ψA : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ}
    {φdot : dom0Submodule (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)}
    {BφA : Lp ℂ 2 (ouMeasure a)}
    (hφS_eig : coupledOp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) hν1 hν2.le
      Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
      (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) φS = (lamS : ℂ) • (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφS_norm : ‖(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ = 1)
    (hφA_eig : coupledOp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) hν1 hν2.le
      Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
      (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) φA = (lamA : ℂ) • (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφA0 : ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
      (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 = 1)
    (hφAn : ‖(φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ KN * (a + 1) ^ 2)
    (hψS_eig : ∀ U : (ouDomain (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)).prod
      (ouDomain (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)),
      ψS (coupledOp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) hν1 hν2.le
        Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) U) =
        (lamS : ℂ) * ψS (U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hψS_φA : ψS (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 0)
    (hprojC : ∀ g, rieszP R 0 (1 / 32 * a) g =
      ψS g • (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) +
      ψA g • (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hdiff_eig : β • physOpDomDeriv K K' ν (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) β
        (dom0OfDom (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φA) +
      coupledOp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) hν1 hν2.le
        Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
        (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))
        (dom0ToDom (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φdot) =
      (lamAdot : ℂ) • (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) +
        (lamA : ℂ) • dom0Incl (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φdot)
    (hdiff_u0 : dom0EvalU0 (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φdot = 0)
    (hgap : a ^ 2 / (240 * (1 - ν) * Pstar a) ≤ lamA - lamS)
    (hnumS : ‖ψS (β • physOpDomDeriv K K' ν (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) β
      (dom0OfDom (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φA))‖ ≤
      C_wn * (a + 1) ^ k_wn / Pstar a)
    (hSQ_norm : ‖cauchyRes R 0 (1 / 32 * a) (lamA : ℂ)‖ ≤ 2 * C_ord * a ^ D_ord)
    (hSQ_burn : ‖cauchyRes R 0 (1 / 32 * a) (lamA : ℂ) (R10.burnSource ν Pr BφA)‖ ≤
      2 * C_amb * a ^ (-(1 / 2 : ℝ)) * ‖BφA‖)
    (hdilA : ‖dom0Dil (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
      (dom0OfDom (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φA)‖ ≤ C_dil * (a + 1) ^ 22)
    (hBφA_ae : (BφA : ℝ → ℂ) =ᵐ[ouMeasure a]
      reactionDerivFactor K K' ν β
        (ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
          (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1)
        (ouRep (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800)
          (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2))
    (hBn : ‖BφA‖ ≤ C_R * (a + 1) ^ 26) :
    let k_W : ℕ := max (Nat.ceil D_ord + 22) 26
    let C_W : ℝ := 2 * C_ord * ((21 / 10) * C_dil + 9 * KN) + 2 * C_amb * C_R
    let k_F : ℕ := max (max k_W k_wn) (max (k_lam + 2) 26)
    let C_F : ℝ := 4 * C_W + C_wn + C_lam * KN + (21 / 10) * C_dil + 9 * KN + C_R
    let k_c : ℕ := max (k_wn + 1) (max (k_W + 1) k_F)
    let C_c : ℝ := 240 * C_wn * 120 + (4 * C_W + 48 * C_F)
    ‖dom0Incl (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 800) ha800) φdot‖ ≤
      (C_c * KN + 240 * C_wn + C_W) * (a + 1) ^ (k_c + 2) := by
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) ha800
  have ha1_le : 1 ≤ a := by linarith only [ha800]
  have ha1 : 1 ≤ a + 1 := by linarith only [ha800]
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have h1ν : 0 < 1 - ν := by linarith only [hν2]
  have hPst_pos : 0 < Pstar a :=
    lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr ha) (exp_pos _)) (Pstar_bounds ha1_le).1
  let H₀ := Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)
  let Ldot_φA : H₀ := β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φA)
  let d : ℂ := ψS (dom0Incl ha φdot)
  let c : ℂ := ψA (dom0Incl ha φdot)
  let W : H₀ := dom0Incl ha φdot - rieszP R 0 (1 / 32 * a) (dom0Incl ha φdot)
  -- Step 1: Bound `‖d‖ ≤ 240 * C_wn * (a + 1)^k_wn`
  dsimp only
  have hd_eq : ((lamA - lamS : ℝ) : ℂ) * d = ψS Ldot_φA := by
    have h1 := congrArg ψS hdiff_eig
    change ψS (Ldot_φA + coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) (dom0ToDom ha φdot)) =
      ψS ((lamAdot : ℂ) • (φA : H₀) + (lamA : ℂ) • dom0Incl ha φdot) at h1
    rw [map_add, map_add, ψS.map_smul, ψS.map_smul, hψS_eig, hψS_φA, smul_zero, zero_add, smul_eq_mul] at h1
    change ψS Ldot_φA + (lamS : ℂ) * d = (lamA : ℂ) * d at h1
    push_cast; linear_combination -h1
  have hgap_pos : 0 < lamA - lamS := lt_of_lt_of_le (by positivity) hgap
  have hd_norm : ‖d‖ ≤ 240 * C_wn * (a + 1) ^ k_wn := by
    have h1 := congrArg norm hd_eq
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hgap_pos] at h1
    have hle1 : (lamA - lamS) * ‖d‖ ≤ C_wn * (a + 1) ^ k_wn / Pstar a := h1.le.trans hnumS
    have hle2 : (a ^ 2 / (240 * (1 - ν) * Pstar a)) * ‖d‖ ≤ C_wn * (a + 1) ^ k_wn / Pstar a :=
      (mul_le_mul_of_nonneg_right hgap (norm_nonneg _)).trans hle1
    have hmul : a ^ 2 * ‖d‖ ≤ 240 * (1 - ν) * (C_wn * (a + 1) ^ k_wn) := by
      have hpos_den : 0 < 240 * (1 - ν) * Pstar a := by positivity
      have h2 := mul_le_mul_of_nonneg_left hle2 hpos_den.le
      have hl : 240 * (1 - ν) * Pstar a * (a ^ 2 / (240 * (1 - ν) * Pstar a) * ‖d‖) = a ^ 2 * ‖d‖ := by
        field_simp [h1ν.ne', hPst_pos.ne']
      have hr : 240 * (1 - ν) * Pstar a * (C_wn * (a + 1) ^ k_wn / Pstar a) =
          240 * (1 - ν) * (C_wn * (a + 1) ^ k_wn) := by
        field_simp [hPst_pos.ne']
      linarith only [h2, hl, hr]
    have ha2_ge1 : (1 : ℝ) ≤ a ^ 2 := by nlinarith only [ha1_le]
    have h1ν_le1 : 1 - ν ≤ 1 := by linarith only [hν1]
    calc ‖d‖ ≤ a ^ 2 * ‖d‖ := le_mul_of_one_le_left (norm_nonneg _) ha2_ge1
      _ ≤ 240 * (1 - ν) * (C_wn * (a + 1) ^ k_wn) := hmul
      _ ≤ 240 * 1 * (C_wn * (a + 1) ^ k_wn) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1ν_le1 (by norm_num)) (by positivity)
      _ = 240 * C_wn * (a + 1) ^ k_wn := by ring
  -- Step 2: Exact identity `W = cauchyRes R 0 (1/32 * a) lamA Ldot_φA` and bound `‖W‖ ≤ C_W * (a + 1)^k_W`
  have hr_pos : (0 : ℝ) < 1 / 32 * a := by positivity
  have hlamA_in : dist (lamA : ℂ) 0 < 1 / 32 * a := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamA_le1, ha800]
  have hW_eq_SQ : W = cauchyRes R 0 (1 / 32 * a) (lamA : ℂ) Ldot_φA := by
    have hsub := cauchyRes_apply_sub HR hr_pos hS_sub hRc hlamA_in (dom0ToDom ha φdot)
    have hsub_arg : (lamA : ℂ) • dom0Incl ha φdot -
        coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) (dom0ToDom ha φdot) =
        Ldot_φA - (lamAdot : ℂ) • (φA : H₀) := by
      change (lamA : ℂ) • dom0Incl ha φdot -
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) (dom0ToDom ha φdot) = _
      rw [sub_eq_sub_iff_add_eq_add]
      have h := hdiff_eig.symm
      change (lamAdot : ℂ) • (φA : H₀) + (lamA : ℂ) • dom0Incl ha φdot =
        Ldot_φA + coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) (dom0ToDom ha φdot) at h
      rw [add_comm] at h; exact h
    have heig0 : cauchyRes R 0 (1 / 32 * a) (lamA : ℂ) (φA : H₀) = 0 :=
      cauchyRes_apply_eigen HR hr_pos hS_sub hRc hlamA_in hlamA_in φA hφA_eig
    change cauchyRes R 0 (1 / 32 * a) (lamA : ℂ)
      ((lamA : ℂ) • dom0Incl ha φdot -
        coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) (dom0ToDom ha φdot)) = W at hsub
    rw [hsub_arg, map_sub, (cauchyRes R 0 (1 / 32 * a) (lamA : ℂ)).map_smul (lamAdot : ℂ),
      heig0, smul_zero, sub_zero] at hsub
    exact hsub.symm
  -- Factor `Ldot_φA` using `physOpDom_Ldot_eq` with `CrB = R10.burnSource ν Pr BφA`
  have hCr1 : ((R10.burnSource ν Pr BφA).1 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => -((Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (BφA : ℝ → ℂ) x := by
    rw [R10.burnSource_fst]
    filter_upwards [Lp.coeFn_neg (Pr.SE.op BφA), Pr.SE.op_ae BφA,
      ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hn hop hpos
    rw [hn, Pi.neg_apply, hop]
    change -(((Real.sqrt (Pr.E x) : ℝ) : ℂ) * (BφA : ℝ → ℂ) x) = _
    rw [hPrE_eq x hpos, neg_mul]
  have hCr2 : ((R10.burnSource ν Pr BφA).2 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((ν⁻¹ * Real.sqrt (ProfileC1.refE K K' ν β x) : ℝ) : ℂ) * (BφA : ℝ → ℂ) x := by
    rw [R10.burnSource_snd]
    filter_upwards [Lp.coeFn_smul ((ν : ℂ)⁻¹) (Pr.SE.op BφA), Pr.SE.op_ae BφA,
      ae_ouMeasure_of_pos (b := a) fun x hx => hx] with x hs hop hpos
    rw [hs, Pi.smul_apply, hop, smul_eq_mul]
    change (ν : ℂ)⁻¹ * (((Real.sqrt (Pr.E x) : ℝ) : ℂ) * (BφA : ℝ → ℂ) x) = _
    rw [hPrE_eq x hpos]; push_cast; rw [mul_assoc]
  have hLdot_fact := physOpDom_Ldot_eq ha hν0 hβ_lt hE_cd hR_cd hE_val hR_val hf_pos hW_pt
    (dom0OfDom ha φA) hBφA_ae hCr1 hCr2
  let k_ord : ℕ := Nat.ceil D_ord
  let k_W : ℕ := max (k_ord + 22) 26
  let C_W : ℝ := 2 * C_ord * ((21 / 10) * C_dil + 9 * KN) + 2 * C_amb * C_R
  have hCW0 : 0 ≤ C_W := by positivity
  have ha_Dord : a ^ D_ord ≤ (a + 1) ^ k_ord := by
    calc a ^ D_ord ≤ (a + 1) ^ D_ord :=
          Real.rpow_le_rpow ha.le (le_add_of_nonneg_right zero_le_one) hDord0
      _ ≤ (a + 1) ^ (k_ord : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (Nat.le_ceil D_ord)
      _ = (a + 1) ^ k_ord := Real.rpow_natCast (a + 1) k_ord
  have hW_norm : ‖W‖ ≤ C_W * (a + 1) ^ k_W := by
    rw [hW_eq_SQ]; change ‖cauchyRes R 0 (1 / 32 * a) (lamA : ℂ) Ldot_φA‖ ≤ _
    rw [show Ldot_φA = _ from hLdot_fact, map_add, map_add, map_smul, map_smul, map_neg]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    have hμv1 : |β * deriv (ProfileC1.refMu K K' ν) β| ≤ 9 := by
      have := hμ_vel; rw [← hPrμ_eq] at this; linarith only [this, hPrμ1]
    have hT1 : ‖((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) •
        -(cauchyRes R 0 (1 / 32 * a) (lamA : ℂ) (dom0Dil ha (dom0OfDom ha φA)))‖ ≤
        2 * C_ord * (21 / 10) * C_dil * (a + 1) ^ k_W := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_neg]
      have hp : (a + 1) ^ (k_ord + 22) ≤ (a + 1) ^ k_W := pow_le_pow_right₀ ha1 (le_max_left _ _)
      calc |β * deriv (ProfileC1.refA K K' ν) β| *
            ‖cauchyRes R 0 (1 / 32 * a) (lamA : ℂ) (dom0Dil ha (dom0OfDom ha φA))‖
          ≤ (21 / 10) * (‖cauchyRes R 0 (1 / 32 * a) (lamA : ℂ)‖ * ‖dom0Dil ha (dom0OfDom ha φA)‖) :=
            mul_le_mul ha_vel (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by norm_num)
        _ ≤ (21 / 10) * ((2 * C_ord * (a + 1) ^ k_ord) * (C_dil * (a + 1) ^ 22)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hSQ_norm.trans (mul_le_mul_of_nonneg_left ha_Dord (by positivity))) hdilA
                (norm_nonneg _) (by positivity)) (by norm_num)
        _ = 2 * C_ord * (21 / 10) * C_dil * ((a + 1) ^ k_ord * (a + 1) ^ 22) := by ring
        _ = 2 * C_ord * (21 / 10) * C_dil * (a + 1) ^ (k_ord + 22) := by rw [← pow_add]
        _ ≤ 2 * C_ord * (21 / 10) * C_dil * (a + 1) ^ k_W :=
            mul_le_mul_of_nonneg_left hp (by positivity)
    have hT2 : ‖((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ) •
        cauchyRes R 0 (1 / 32 * a) (lamA : ℂ) ((dom0Incl ha (dom0OfDom ha φA)).1, 0)‖ ≤
        2 * C_ord * (9 * KN) * (a + 1) ^ k_W := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, dom0Incl_dom0OfDom]
      have hφ1_le : ‖((φA : H₀).1, (0 : Lp ℂ 2 (ouMeasure a)))‖ ≤ ‖(φA : H₀)‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]; exact norm_fst_le (φA : H₀)
      have hp : (a + 1) ^ (k_ord + 2) ≤ (a + 1) ^ k_W :=
        pow_le_pow_right₀ ha1 ((Nat.add_le_add_left (by norm_num : 2 ≤ 22) k_ord).trans (le_max_left _ _))
      calc |β * deriv (ProfileC1.refMu K K' ν) β| *
            ‖cauchyRes R 0 (1 / 32 * a) (lamA : ℂ) ((φA : H₀).1, 0)‖
          ≤ 9 * (‖cauchyRes R 0 (1 / 32 * a) (lamA : ℂ)‖ * ‖((φA : H₀).1, (0 : Lp ℂ 2 (ouMeasure a)))‖) :=
            mul_le_mul hμv1 (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by norm_num)
        _ ≤ 9 * ((2 * C_ord * (a + 1) ^ k_ord) * (KN * (a + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hSQ_norm.trans (mul_le_mul_of_nonneg_left ha_Dord (by positivity)))
                (hφ1_le.trans hφAn) (norm_nonneg _) (by positivity)) (by norm_num)
        _ = 2 * C_ord * (9 * KN) * ((a + 1) ^ k_ord * (a + 1) ^ 2) := by ring
        _ = 2 * C_ord * (9 * KN) * (a + 1) ^ (k_ord + 2) := by rw [← pow_add]
        _ ≤ 2 * C_ord * (9 * KN) * (a + 1) ^ k_W :=
            mul_le_mul_of_nonneg_left hp (by positivity)
    have hT3 : ‖cauchyRes R 0 (1 / 32 * a) (lamA : ℂ) (R10.burnSource ν Pr BφA)‖ ≤
        2 * C_amb * C_R * (a + 1) ^ k_W := by
      have ha_mhalf : a ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        have h := Real.rpow_le_rpow_of_exponent_le ha1_le (by norm_num : -(1 / 2 : ℝ) ≤ 0)
        rwa [Real.rpow_zero] at h
      have hp : (a + 1) ^ 26 ≤ (a + 1) ^ k_W := pow_le_pow_right₀ ha1 (le_max_right _ _)
      calc ‖cauchyRes R 0 (1 / 32 * a) (lamA : ℂ) (R10.burnSource ν Pr BφA)‖
          ≤ 2 * C_amb * a ^ (-(1 / 2 : ℝ)) * ‖BφA‖ := hSQ_burn
        _ ≤ 2 * C_amb * 1 * (C_R * (a + 1) ^ 26) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha_mhalf (by positivity)) hBn (norm_nonneg _) (by positivity)
        _ = 2 * C_amb * C_R * (a + 1) ^ 26 := by ring
        _ ≤ 2 * C_amb * C_R * (a + 1) ^ k_W := mul_le_mul_of_nonneg_left hp (by positivity)
    have hsum := add_le_add (add_le_add hT1 hT2) hT3
    exact hsum.trans_eq (by simp only [C_W]; ring)
  -- Step 3: Domain membership of `W` and trace bounds `‖ouRep ha φS.1 0‖` and `‖ouRep ha W.1 0‖`
  have hW_eq_sub : W = dom0Incl ha φdot - d • (φS : H₀) - c • (φA : H₀) := by
    simp only [W, hprojC, d, c]; abel
  have hW_dom : W ∈ (ouDomain ha).prod (ouDomain ha) := by
    rw [hW_eq_sub]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (dom0ToDom ha φdot).2 (Submodule.smul_mem _ _ φS.2))
      (Submodule.smul_mem _ _ φA.2)
  let W_D : (ouDomain ha).prod (ouDomain ha) := ⟨W, hW_dom⟩
  have hWD_eq : W_D = dom0ToDom ha φdot - d • φS - c • φA := Subtype.ext hW_eq_sub
  have hLW : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) W_D =
      (lamA : ℂ) • W + ψS Ldot_φA • (φS : H₀) + (lamAdot : ℂ) • (φA : H₀) - Ldot_φA := by
    let hlin := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
    change hlin W_D = _
    rw [hWD_eq, map_sub, map_sub, map_smul, map_smul]
    change coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) (dom0ToDom ha φdot) -
      d • coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φS -
      c • coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φA = _
    rw [hφS_eig, hφA_eig, smul_smul, smul_smul]
    have hLφdot : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) (dom0ToDom ha φdot) =
        (lamAdot : ℂ) • (φA : H₀) + (lamA : ℂ) • dom0Incl ha φdot - Ldot_φA :=
      eq_sub_of_add_eq' hdiff_eig
    rw [hLφdot, hW_eq_sub, smul_sub, smul_sub, smul_smul, smul_smul, ← hd_eq]
    have hmul_sub : (((lamA - lamS : ℝ) : ℂ) * d) • (φS : H₀) =
        ((lamA : ℂ) * d) • (φS : H₀) - (d * (lamS : ℂ)) • (φS : H₀) := by
      rw [← sub_smul]; congr 1; push_cast; ring
    rw [hmul_sub, mul_comm c (lamA : ℂ)]
    abel
  have hVmc : Continuous Pr.Vm.f := continuous_const.sub hPrEc
  -- Trace bound for `φS`: `‖ouRep ha φS.1 0‖ ≤ 120 * (a + 1)`
  have hφS_u0 : ‖ouRep ha (φS : H₀).1 0‖ ≤ 120 * (a + 1) := by
    let φS1 : ouDomain ha := ⟨(φS : H₀).1, (Submodule.mem_prod.mp φS.2).1⟩
    let φS2 : ouDomain ha := ⟨(φS : H₀).2, (Submodule.mem_prod.mp φS.2).2⟩
    let fS : ℝ → ℂ := fun x => (lamS : ℂ) * ouRep ha φS1.1 x + (Pr.F x : ℂ) * ouRep ha φS2.1 x
    have hfSc : ContinuousOn fS (Ici 0) :=
      (continuousOn_const.mul (ouRep_spec ha (mem_formDomain_of_ouDomain ha φS1)).1).add
        ((Complex.continuous_ofReal.comp hPrFc).continuousOn.mul
          (ouRep_spec ha (mem_formDomain_of_ouDomain ha φS2)).1)
    have hcomS : commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound φS1 =
        (lamS : ℂ) • φS1.1 - Pr.Bm.op φS2.1 := by
      have h1 := congrArg Prod.fst hφS_eig
      change commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound φS1 +
        Pr.Bm.op φS2.1 = (lamS : ℂ) • φS1.1 at h1
      exact eq_sub_of_add_eq h1
    have hcomS_ae : (commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound φS1 : ℝ → ℂ)
        =ᵐ[ouMeasure a] fS := by
      rw [hcomS]
      filter_upwards [Lp.coeFn_sub ((lamS : ℂ) • φS1.1) (Pr.Bm.op φS2.1),
        Lp.coeFn_smul (lamS : ℂ) φS1.1, Pr.Bm.op_ae φS2.1,
        (ouRep_spec ha (mem_formDomain_of_ouDomain ha φS1)).2.1,
        (ouRep_spec ha (mem_formDomain_of_ouDomain ha φS2)).2.1] with x hsub hsm hbm hu1 hu2
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, hbm, hu1, hu2, smul_eq_mul]
      change (lamS : ℂ) * ouRep ha φS1.1 x - ((-Pr.F x : ℝ) : ℂ) * ouRep ha φS2.1 x = fS x
      simp only [fS, Complex.ofReal_neg, neg_mul, sub_neg_eq_add]
    have hbd0 := cold_u0_bound_of_commonOp ha1_le hν1 hν2.le Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound hVmc
      φS1 hfSc hcomS_ae
    have hL2_S : ∫ s in Ioc 0 (a ^ (-(1 / 2 : ℝ))),
        ‖fS s - (Pr.Vm.f s : ℂ) * ouRep ha φS1.1 s‖ ^ 2 ≤ 40 := by
      have hc1 : ContinuousOn (ouRep ha φS1.1) (Icc 0 (a ^ (-(1 / 2 : ℝ)))) :=
        (ouRep_spec ha (mem_formDomain_of_ouDomain ha φS1)).1.mono Icc_subset_Ici_self
      have hc2 : ContinuousOn (ouRep ha φS2.1) (Icc 0 (a ^ (-(1 / 2 : ℝ)))) :=
        (ouRep_spec ha (mem_formDomain_of_ouDomain ha φS2)).1.mono Icc_subset_Ici_self
      have hi1 : IntegrableOn (fun s => ‖ouRep ha φS1.1 s‖ ^ 2) (Ioc 0 (a ^ (-(1 / 2 : ℝ)))) :=
        (hc1.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hi2 : IntegrableOn (fun s => ‖ouRep ha φS2.1 s‖ ^ 2) (Ioc 0 (a ^ (-(1 / 2 : ℝ)))) :=
        (hc2.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hfgc : ContinuousOn (fun s => fS s - (Pr.Vm.f s : ℂ) * ouRep ha φS1.1 s)
          (Icc 0 (a ^ (-(1 / 2 : ℝ)))) :=
        (hfSc.mono Icc_subset_Ici_self).sub ((Complex.continuous_ofReal.comp hVmc).continuousOn.mul hc1)
      have hpt : ∀ s ∈ Ioc 0 (a ^ (-(1 / 2 : ℝ))),
          ‖fS s - (Pr.Vm.f s : ℂ) * ouRep ha φS1.1 s‖ ^ 2 ≤
            18 * ‖ouRep ha φS1.1 s‖ ^ 2 + 2 * ‖ouRep ha φS2.1 s‖ ^ 2 := fun s hs => by
        have hsm : s ∈ Icc 0 (a ^ (-(1 / 2 : ℝ))) := ⟨hs.1.le, hs.2⟩
        have heq : fS s - (Pr.Vm.f s : ℂ) * ouRep ha φS1.1 s =
            ((lamS - Pr.μ + Pr.E s : ℝ) : ℂ) * ouRep ha φS1.1 s + (Pr.F s : ℂ) * ouRep ha φS2.1 s := by
          simp only [fS]; change _ - ((Pr.μ - Pr.E s : ℝ) : ℂ) * _ = _; push_cast; ring
        have hcoef : |lamS - Pr.μ + Pr.E s| ≤ 3 := by
          have h1 := abs_le.mp hlamS_le1
          have h2 := Pr.hE0 s; have h3 := hE_b s hsm
          exact abs_le.mpr ⟨by linarith only [h1.1, hPrμ1, h2], by linarith only [h1.2, hPrμ0, h3]⟩
        have hF1 : |Pr.F s| ≤ 1 := by rw [abs_of_nonneg (Pr.hF0 s)]; exact hF_b s hsm
        have htri : ‖fS s - (Pr.Vm.f s : ℂ) * ouRep ha φS1.1 s‖ ≤
            3 * ‖ouRep ha φS1.1 s‖ + 1 * ‖ouRep ha φS2.1 s‖ := by
          rw [heq]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right hF1 (norm_nonneg _)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (3 * ‖ouRep ha φS1.1 s‖ - ‖ouRep ha φS2.1 s‖), hsq]
      have hmono := setIntegral_mono_on
        ((hfgc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        ((hi1.const_mul 18).add (hi2.const_mul 2)) measurableSet_Ioc hpt
      change ∫ s in Ioc 0 (a ^ (-(1 / 2 : ℝ))), ‖fS s - (Pr.Vm.f s : ℂ) * ouRep ha φS1.1 s‖ ^ 2 ≤
        ∫ s in Ioc 0 (a ^ (-(1 / 2 : ℝ))),
          (18 * ‖ouRep ha φS1.1 s‖ ^ 2 + 2 * ‖ouRep ha φS2.1 s‖ ^ 2) at hmono
      rw [integral_add (hi1.const_mul 18) (hi2.const_mul 2), integral_const_mul, integral_const_mul] at hmono
      have hI1 := l2_sq_Ioc_inv_sqrt_le ha1_le φS1.1 hc1
        (ouRep_spec ha (mem_formDomain_of_ouDomain ha φS1)).2.1
      have hI2 := l2_sq_Ioc_inv_sqrt_le ha1_le φS2.1 hc2
        (ouRep_spec ha (mem_formDomain_of_ouDomain ha φS2)).2.1
      have hn1 : ‖φS1.1‖ ^ 2 ≤ 1 := by
        have := (norm_fst_le (φS : H₀)).trans_eq hφS_norm
        nlinarith only [this, norm_nonneg φS1.1]
      have hn2 : ‖φS2.1‖ ^ 2 ≤ 1 := by
        have := (norm_snd_le (φS : H₀)).trans_eq hφS_norm
        nlinarith only [this, norm_nonneg φS2.1]
      linarith only [hmono, hI1, hI2, hn1, hn2]
    have hrt40 : Real.sqrt (∫ s in Ioc 0 (a ^ (-(1 / 2 : ℝ))),
        ‖fS s - (Pr.Vm.f s : ℂ) * ouRep ha φS1.1 s‖ ^ 2) ≤ 7 :=
      (Real.sqrt_le_sqrt hL2_S).trans (by
        rw [show (7 : ℝ) = Real.sqrt 49 by rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num))
    have hφS1_le1 : ‖φS1.1‖ ≤ 1 := (norm_fst_le (φS : H₀)).trans_eq hφS_norm
    calc ‖ouRep ha (φS : H₀).1 0‖
        ≤ 4 * (a + 1) * ‖φS1.1‖ + 12 * 7 := hbd0.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrt40 (by norm_num)))
      _ ≤ 4 * (a + 1) * 1 + 84 * (a + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hφS1_le1 (by positivity)) (by linarith only [ha1])
      _ ≤ 120 * (a + 1) := by linarith only [ha1]
  -- Trace bound for `W`: `‖ouRep ha W.1 0‖ ≤ (4 * C_W + 48 * C_F) * (a + 1)^max(k_W + 1, k_F)`
  let k_F : ℕ := max (max k_W k_wn) (max (k_lam + 2) 26)
  let C_F : ℝ := 4 * C_W + C_wn + C_lam * KN + (21 / 10) * C_dil + 9 * KN + C_R
  have hCF0 : 0 ≤ C_F := by positivity
  have hW_u0 : ‖ouRep ha W.1 0‖ ≤ (4 * C_W + 48 * C_F) * (a + 1) ^ max (k_W + 1) k_F := by
    let W1 : ouDomain ha := ⟨W.1, (Submodule.mem_prod.mp W_D.2).1⟩
    let W2 : ouDomain ha := ⟨W.2, (Submodule.mem_prod.mp W_D.2).2⟩
    let φA1 : ouDomain ha := ⟨(φA : H₀).1, (Submodule.mem_prod.mp φA.2).1⟩
    let φS1 : ouDomain ha := ⟨(φS : H₀).1, (Submodule.mem_prod.mp φS.2).1⟩
    let fW : ℝ → ℂ := fun x =>
      (lamA : ℂ) * ouRep ha W1.1 x + ψS Ldot_φA * ouRep ha φS1.1 x +
        (lamAdot : ℂ) * ouRep ha φA1.1 x - physOpDomDerivFstRep K K' ν β ha φA x +
        (Pr.F x : ℂ) * ouRep ha W2.1 x
    have hfWc : ContinuousOn fW (Ici 0) :=
      ((((continuousOn_const.mul (ouRep_spec ha (mem_formDomain_of_ouDomain ha W1)).1).add
        (continuousOn_const.mul (ouRep_spec ha (mem_formDomain_of_ouDomain ha φS1)).1)).add
        (continuousOn_const.mul (ouRep_spec ha (mem_formDomain_of_ouDomain ha φA1)).1)).sub
        (continuousOn_physOpDomDerivFstRep K K' ν β ha φA)).add
        ((Complex.continuous_ofReal.comp hPrFc).continuousOn.mul
          (ouRep_spec ha (mem_formDomain_of_ouDomain ha W2)).1)
    have hcomW : commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound W1 =
        (lamA : ℂ) • W1.1 + ψS Ldot_φA • φS1.1 + (lamAdot : ℂ) • φA1.1 - Ldot_φA.1 - Pr.Bm.op W2.1 := by
      have h1 := congrArg Prod.fst hLW
      change commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound W1 + Pr.Bm.op W2.1 =
        (lamA : ℂ) • W1.1 + ψS Ldot_φA • φS1.1 + (lamAdot : ℂ) • φA1.1 - Ldot_φA.1 at h1
      exact eq_sub_of_add_eq h1
    have hcomW_ae : (commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound W1 : ℝ → ℂ)
        =ᵐ[ouMeasure a] fW := by
      rw [hcomW]
      filter_upwards [
        Lp.coeFn_sub ((lamA : ℂ) • W1.1 + ψS Ldot_φA • φS1.1 + (lamAdot : ℂ) • φA1.1 - Ldot_φA.1) (Pr.Bm.op W2.1),
        Lp.coeFn_sub ((lamA : ℂ) • W1.1 + ψS Ldot_φA • φS1.1 + (lamAdot : ℂ) • φA1.1) Ldot_φA.1,
        Lp.coeFn_add ((lamA : ℂ) • W1.1 + ψS Ldot_φA • φS1.1) ((lamAdot : ℂ) • φA1.1),
        Lp.coeFn_add ((lamA : ℂ) • W1.1) (ψS Ldot_φA • φS1.1),
        Lp.coeFn_smul (lamA : ℂ) W1.1, Lp.coeFn_smul (ψS Ldot_φA) φS1.1,
        Lp.coeFn_smul (lamAdot : ℂ) φA1.1, Pr.Bm.op_ae W2.1,
        physOpDomDeriv_fst_ae K K' ν β ha φA,
        (ouRep_spec ha (mem_formDomain_of_ouDomain ha W1)).2.1,
        (ouRep_spec ha (mem_formDomain_of_ouDomain ha W2)).2.1,
        (ouRep_spec ha (mem_formDomain_of_ouDomain ha φS1)).2.1,
        (ouRep_spec ha (mem_formDomain_of_ouDomain ha φA1)).2.1] with
        x hs1 hs2 ha1' ha2' hsm1 hsm2 hsm3 hbm hld huW1 huW2 huS1 huA1
      rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, ha1', Pi.add_apply, ha2', Pi.add_apply,
        hsm1, Pi.smul_apply, hsm2, Pi.smul_apply, hsm3, Pi.smul_apply, hbm, hld,
        huW1, huW2, huS1, huA1, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      change _ - ((-Pr.F x : ℝ) : ℂ) * ouRep ha W2.1 x = fW x
      simp only [fW, Complex.ofReal_neg, neg_mul, sub_neg_eq_add]
    have hbd0 := cold_u0_bound_of_commonOp ha1_le hν1 hν2.le Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound hVmc
      W1 hfWc hcomW_ae
    -- Bound the `L²(Ioc 0 b)` forcing integral by `(4 * C_F * (a + 1)^k_F)^2`
    let b : ℝ := a ^ (-(1 / 2 : ℝ))
    have hcW1 : ContinuousOn (ouRep ha W1.1) (Icc 0 b) :=
      (ouRep_spec ha (mem_formDomain_of_ouDomain ha W1)).1.mono Icc_subset_Ici_self
    have hcW2 : ContinuousOn (ouRep ha W2.1) (Icc 0 b) :=
      (ouRep_spec ha (mem_formDomain_of_ouDomain ha W2)).1.mono Icc_subset_Ici_self
    have hcS1 : ContinuousOn (ouRep ha φS1.1) (Icc 0 b) :=
      (ouRep_spec ha (mem_formDomain_of_ouDomain ha φS1)).1.mono Icc_subset_Ici_self
    have hcA1 : ContinuousOn (ouRep ha φA1.1) (Icc 0 b) :=
      (ouRep_spec ha (mem_formDomain_of_ouDomain ha φA1)).1.mono Icc_subset_Ici_self
    have hcD1 : ContinuousOn (fun s : ℝ => (s : ℂ) * ouRepD ha φA1.1 s) (Icc 0 b) :=
      (Complex.continuous_ofReal.continuousOn.mul (ouRep_domain ha φA1).1).mono Icc_subset_Ici_self
    have hcReac : ContinuousOn (physOpDomDerivFstReacRep K K' ν β ha φA) (Icc 0 b) :=
      (continuousOn_physOpDomDerivFstReacRep K K' ν β ha φA).mono Icc_subset_Ici_self
    have hfgc : ContinuousOn (fun s => fW s - (Pr.Vm.f s : ℂ) * ouRep ha W1.1 s) (Icc 0 b) :=
      (hfWc.mono Icc_subset_Ici_self).sub ((Complex.continuous_ofReal.comp hVmc).continuousOn.mul hcW1)
    have hμv1 : |β * deriv (ProfileC1.refMu K K' ν) β| ≤ 9 := by
      have := hμ_vel; rw [← hPrμ_eq] at this; linarith only [this, hPrμ1]
    have hpt_W : ∀ s ∈ Ioc 0 b,
        ‖fW s - (Pr.Vm.f s : ℂ) * ouRep ha W1.1 s‖ ^ 2 ≤
          8 * (9 * ‖ouRep ha W1.1 s‖ ^ 2 + ‖ouRep ha W2.1 s‖ ^ 2 +
            ‖ψS Ldot_φA‖ ^ 2 * ‖ouRep ha φS1.1 s‖ ^ 2 +
            |lamAdot| ^ 2 * ‖ouRep ha φA1.1 s‖ ^ 2 +
            (21 / 10) ^ 2 * ‖(s : ℂ) * ouRepD ha φA1.1 s‖ ^ 2 +
            9 ^ 2 * ‖ouRep ha φA1.1 s‖ ^ 2 +
            ‖physOpDomDerivFstReacRep K K' ν β ha φA s‖ ^ 2) := fun s hs => by
      have hsm : s ∈ Icc 0 b := ⟨hs.1.le, hs.2⟩
      have heq : fW s - (Pr.Vm.f s : ℂ) * ouRep ha W1.1 s =
          ((lamA - Pr.μ + Pr.E s : ℝ) : ℂ) * ouRep ha W1.1 s +
          (Pr.F s : ℂ) * ouRep ha W2.1 s +
          ψS Ldot_φA * ouRep ha φS1.1 s +
          (lamAdot : ℂ) * ouRep ha φA1.1 s +
          ((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) * ((s : ℂ) * ouRepD ha φA1.1 s) +
          (-((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ)) * ouRep ha φA1.1 s +
          physOpDomDerivFstReacRep K K' ν β ha φA s := by
        simp only [fW, physOpDomDerivFstRep]
        change _ - ((Pr.μ - Pr.E s : ℝ) : ℂ) * _ = _; push_cast; ring
      have hcoef : |lamA - Pr.μ + Pr.E s| ≤ 3 := by
        have h1 := abs_le.mp hlamA_le1
        have h2 := Pr.hE0 s; have h3 := hE_b s hsm
        exact abs_le.mpr ⟨by linarith only [h1.1, hPrμ1, h2], by linarith only [h1.2, hPrμ0, h3]⟩
      have hF1 : |Pr.F s| ≤ 1 := by rw [abs_of_nonneg (Pr.hF0 s)]; exact hF_b s hsm
      have htri : ‖fW s - (Pr.Vm.f s : ℂ) * ouRep ha W1.1 s‖ ≤
          3 * ‖ouRep ha W1.1 s‖ + ‖ouRep ha W2.1 s‖ + ‖ψS Ldot_φA‖ * ‖ouRep ha φS1.1 s‖ +
          |lamAdot| * ‖ouRep ha φA1.1 s‖ + (21 / 10) * ‖(s : ℂ) * ouRepD ha φA1.1 s‖ +
          9 * ‖ouRep ha φA1.1 s‖ + ‖physOpDomDerivFstReacRep K K' ν β ha φA s‖ := by
        rw [heq]
        have hsum_norm : ∀ z₁ z₂ z₃ z₄ z₅ z₆ z₇ : ℂ,
            ‖z₁ + z₂ + z₃ + z₄ + z₅ + z₆ + z₇‖ ≤
              ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖ + ‖z₆‖ + ‖z₇‖ := fun z₁ z₂ z₃ z₄ z₅ z₆ z₇ =>
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
              ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)
        refine (hsum_norm _ _ _ _ _ _ _).trans ?_
        have b1 : ‖((lamA - Pr.μ + Pr.E s : ℝ) : ℂ) * ouRep ha W1.1 s‖ ≤ 3 * ‖ouRep ha W1.1 s‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
        have b2 : ‖(Pr.F s : ℂ) * ouRep ha W2.1 s‖ ≤ ‖ouRep ha W2.1 s‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) hF1
        have b3 : ‖ψS Ldot_φA * ouRep ha φS1.1 s‖ = ‖ψS Ldot_φA‖ * ‖ouRep ha φS1.1 s‖ := norm_mul _ _
        have b4 : ‖(lamAdot : ℂ) * ouRep ha φA1.1 s‖ = |lamAdot| * ‖ouRep ha φA1.1 s‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have b5 : ‖((β * deriv (ProfileC1.refA K K' ν) β : ℝ) : ℂ) * ((s : ℂ) * ouRepD ha φA1.1 s)‖ ≤
            (21 / 10) * ‖(s : ℂ) * ouRepD ha φA1.1 s‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right ha_vel (norm_nonneg _)
        have b6 : ‖(-((β * deriv (ProfileC1.refMu K K' ν) β : ℝ) : ℂ)) * ouRep ha φA1.1 s‖ ≤
            9 * ‖ouRep ha φA1.1 s‖ := by
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right hμv1 (norm_nonneg _)
        linarith only [b1, b2, b3, b4, b5, b6]
      have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (sq_sum7_le _ _ _ _ _ _ _)
      refine hsq.trans_eq ?_; ring
    -- Bound each of the 7 `Ioc 0 b` integrals by `2 * (L²(ouMeasure a) norm)^2`
    have hI_W1 : ∫ s in Ioc 0 b, ‖ouRep ha W1.1 s‖ ^ 2 ≤ 2 * (C_W * (a + 1) ^ k_W) ^ 2 :=
      (l2_sq_Ioc_inv_sqrt_le ha1_le W1.1 hcW1 (ouRep_spec ha (mem_formDomain_of_ouDomain ha W1)).2.1).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le W).trans hW_norm) 2) two_pos.le)
    have hI_W2 : ∫ s in Ioc 0 b, ‖ouRep ha W2.1 s‖ ^ 2 ≤ 2 * (C_W * (a + 1) ^ k_W) ^ 2 :=
      (l2_sq_Ioc_inv_sqrt_le ha1_le W2.1 hcW2 (ouRep_spec ha (mem_formDomain_of_ouDomain ha W2)).2.1).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le W).trans hW_norm) 2) two_pos.le)
    have hI_S1 : ∫ s in Ioc 0 b, ‖ouRep ha φS1.1 s‖ ^ 2 ≤ 2 := by
      have h1 := l2_sq_Ioc_inv_sqrt_le ha1_le φS1.1 hcS1 (ouRep_spec ha (mem_formDomain_of_ouDomain ha φS1)).2.1
      have hn : ‖φS1.1‖ ^ 2 ≤ 1 := by
        have := (norm_fst_le (φS : H₀)).trans_eq hφS_norm; nlinarith only [this, norm_nonneg φS1.1]
      linarith only [h1, hn]
    have hI_A1 : ∫ s in Ioc 0 b, ‖ouRep ha φA1.1 s‖ ^ 2 ≤ 2 * (KN * (a + 1) ^ 2) ^ 2 :=
      (l2_sq_Ioc_inv_sqrt_le ha1_le φA1.1 hcA1 (ouRep_spec ha (mem_formDomain_of_ouDomain ha φA1)).2.1).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le (φA : H₀)).trans hφAn) 2) two_pos.le)
    have hI_D1 : ∫ s in Ioc 0 b, ‖(s : ℂ) * ouRepD ha φA1.1 s‖ ^ 2 ≤ 2 * (C_dil * (a + 1) ^ 22) ^ 2 := by
      have h1 := l2_sq_Ioc_inv_sqrt_le ha1_le (dilOp ha φA1) hcD1 (dilOp_ae ha φA1)
      have hn : ‖dilOp ha φA1‖ ≤ C_dil * (a + 1) ^ 22 := by
        have hfst : ‖dilOp ha φA1‖ ≤ ‖dom0Dil ha (dom0OfDom ha φA)‖ :=
          norm_fst_le (dom0Dil ha (dom0OfDom ha φA))
        exact hfst.trans hdilA
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) two_pos.le)
    have hI_Reac : ∫ s in Ioc 0 b, ‖physOpDomDerivFstReacRep K K' ν β ha φA s‖ ^ 2 ≤
        2 * (C_R * (a + 1) ^ 26) ^ 2 := by
      have hae_r := physOpDomDerivFstReacRep_ae_eq ha hν0 hβ_lt hE_cd hR_cd hE_val hR_val hf_pos
        hW_pt φA hBφA_ae hCr1 hCr2
      have hsq_le : ∫ s in Ioc 0 b, ‖physOpDomDerivFstReacRep K K' ν β ha φA s‖ ^ 2 ≤
          2 * ‖BφA‖ ^ 2 := by
        have hB_sq : ‖BφA‖ ^ 2 = ∫ s in Ioi 0, gw a s * ‖(BφA : ℝ → ℂ) s‖ ^ 2 := by
          rw [norm_sq_eq_integral, integral_ouMeasure_real]
          refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
          rw [show ouW a s = gw a s by unfold ouW gw; congr 1; ring]
        have hB_int : IntegrableOn (fun s => gw a s * ‖(BφA : ℝ → ℂ) s‖ ^ 2) (Ioi 0) := by
          have h1 : Integrable (fun s => ‖(BφA : ℝ → ℂ) s‖ ^ 2) (ouMeasure a) :=
            (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
          unfold ouMeasure at h1
          rw [integrable_withDensity_iff (measurable_ouDensity a) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
          have h1' : IntegrableOn (fun s => ‖(BφA : ℝ → ℂ) s‖ ^ 2 * (ENNReal.ofReal (ouW a s)).toReal) (Ioi 0) :=
            ⟨h1.1, h1.2⟩
          refine h1'.congr_fun (fun s _ => ?_) measurableSet_Ioi
          dsimp only
          rw [ENNReal.toReal_ofReal (ouW_pos a s).le,
            show ouW a s = gw a s by unfold ouW gw; congr 1; ring, mul_comm]
        have hae_Ioc : physOpDomDerivFstReacRep K K' ν β ha φA =ᵐ[volume.restrict (Ioc 0 b)]
            fun s => ((Real.sqrt (ProfileC1.refE K K' ν β s) : ℝ) : ℂ) * (BφA : ℝ → ℂ) s :=
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self ((ouMeasure_ac a).ae_le hae_r)
        have hb_sq : a * b ^ 2 = 1 := by
          simp only [b, ← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
          rw [Real.rpow_neg_one, mul_inv_cancel₀ ha.ne']
        have hle_Ioc : ∫ s in Ioc 0 b, ‖physOpDomDerivFstReacRep K K' ν β ha φA s‖ ^ 2 ≤
            ∫ s in Ioc 0 b, 2 * (gw a s * ‖(BφA : ℝ → ℂ) s‖ ^ 2) := by
          refine setIntegral_mono_ae_restrict ((hcReac.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            ((hB_int.mono_set Ioc_subset_Ioi_self).const_mul 2) ?_
          filter_upwards [hae_Ioc, self_mem_ae_restrict measurableSet_Ioc] with s hsr hs
          have hreE0 : 0 ≤ ProfileC1.refE K K' ν β s := (exp_pos _).le
          rw [hsr, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hreE0, ← hPrE_eq s hs.1]
          have hE1 : Pr.E s ≤ 1 := hE_b s ⟨hs.1.le, hs.2⟩
          have h1_le_2gw : (1 : ℝ) ≤ 2 * gw a s := by
            have hs2 : s ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hs.1.le hs.2 2
            have hle : a * s ^ 2 / 2 ≤ 1 / 2 := by
              calc a * s ^ 2 / 2 ≤ a * b ^ 2 / 2 := by nlinarith only [ha, hs2]
                _ = 1 / 2 := by rw [hb_sq]
            have hge : exp (-(1 / 2 : ℝ)) ≤ gw a s := by unfold gw; exact exp_le_exp.mpr (by linarith only [hle])
            have he2 : exp (1 / 2 : ℝ) ≤ 2 := by
              have hsq : exp (1 / 2 : ℝ) ^ 2 ≤ 4 := by
                rw [← exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.le.trans (by norm_num)
              nlinarith only [hsq, exp_pos (1 / 2 : ℝ)]
            have h2e : (1 : ℝ) ≤ 2 * exp (-(1 / 2 : ℝ)) := by
              rw [exp_neg]
              have h := mul_le_mul_of_nonneg_right he2 (inv_nonneg.mpr (exp_pos (1 / 2 : ℝ)).le)
              rw [mul_inv_cancel₀ (exp_pos (1 / 2 : ℝ)).ne'] at h; exact h
            linarith only [h2e, mul_le_mul_of_nonneg_left hge two_pos.le]
          calc Pr.E s * ‖(BφA : ℝ → ℂ) s‖ ^ 2 ≤ 1 * ‖(BφA : ℝ → ℂ) s‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hE1 (sq_nonneg _)
            _ ≤ (2 * gw a s) * ‖(BφA : ℝ → ℂ) s‖ ^ 2 := mul_le_mul_of_nonneg_right h1_le_2gw (sq_nonneg _)
            _ = 2 * (gw a s * ‖(BφA : ℝ → ℂ) s‖ ^ 2) := by ring
        have hsub : ∫ s in Ioc 0 b, 2 * (gw a s * ‖(BφA : ℝ → ℂ) s‖ ^ 2) ≤
            ∫ s in Ioi 0, 2 * (gw a s * ‖(BφA : ℝ → ℂ) s‖ ^ 2) :=
          setIntegral_mono_set (hB_int.const_mul 2)
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s _ =>
              mul_nonneg two_pos.le (mul_nonneg (gw_pos a s).le (sq_nonneg _))))
            (Eventually.of_forall Ioc_subset_Ioi_self)
        rw [integral_const_mul] at hle_Ioc
        rw [integral_const_mul, integral_const_mul, ← hB_sq] at hsub
        exact hle_Ioc.trans hsub
      exact hsq_le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hBn 2) two_pos.le)
    -- Combine the 7 integrals into `(4 * C_F * (a + 1)^k_F)^2`
    have hPst_ge1 : (1 : ℝ) ≤ Pstar a := by
      have h1 := (Pstar_bounds ha1_le).1
      have hsq : 1 ≤ Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1_le
      have hexp : 1 ≤ exp (a / 2) := one_le_exp (by positivity)
      nlinarith only [h1, hsq, hexp]
    have hnumS_le : ‖ψS Ldot_φA‖ ≤ C_wn * (a + 1) ^ k_wn :=
      hnumS.trans (div_le_self (by positivity) hPst_ge1)
    have hL2_W : ∫ s in Ioc 0 b, ‖fW s - (Pr.Vm.f s : ℂ) * ouRep ha W1.1 s‖ ^ 2 ≤
        (4 * C_F * (a + 1) ^ k_F) ^ 2 := by
      have i1 : IntegrableOn (fun s => ‖ouRep ha W1.1 s‖ ^ 2) (Ioc 0 b) :=
        (hcW1.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have i2 : IntegrableOn (fun s => ‖ouRep ha W2.1 s‖ ^ 2) (Ioc 0 b) :=
        (hcW2.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have i3 : IntegrableOn (fun s => ‖ouRep ha φS1.1 s‖ ^ 2) (Ioc 0 b) :=
        (hcS1.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have i4 : IntegrableOn (fun s => ‖ouRep ha φA1.1 s‖ ^ 2) (Ioc 0 b) :=
        (hcA1.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have i5 : IntegrableOn (fun s : ℝ => ‖(s : ℂ) * ouRepD ha φA1.1 s‖ ^ 2) (Ioc 0 b) :=
        (hcD1.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have i7 : IntegrableOn (fun s => ‖physOpDomDerivFstReacRep K K' ν β ha φA s‖ ^ 2) (Ioc 0 b) :=
        (hcReac.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hInt_rhs : IntegrableOn (fun s =>
          8 * (9 * ‖ouRep ha W1.1 s‖ ^ 2 + ‖ouRep ha W2.1 s‖ ^ 2 +
            ‖ψS Ldot_φA‖ ^ 2 * ‖ouRep ha φS1.1 s‖ ^ 2 +
            |lamAdot| ^ 2 * ‖ouRep ha φA1.1 s‖ ^ 2 +
            (21 / 10) ^ 2 * ‖(s : ℂ) * ouRepD ha φA1.1 s‖ ^ 2 +
            9 ^ 2 * ‖ouRep ha φA1.1 s‖ ^ 2 +
            ‖physOpDomDerivFstReacRep K K' ν β ha φA s‖ ^ 2)) (Ioc 0 b) :=
        ((((((i1.const_mul 9).add i2).add (i3.const_mul _)).add (i4.const_mul _)).add
          (i5.const_mul _)).add (i4.const_mul _)).add i7 |>.const_mul 8
      have hI_add : ∀ {f₁ f₂ : ℝ → ℝ}, IntegrableOn f₁ (Ioc 0 b) → IntegrableOn f₂ (Ioc 0 b) →
          ∫ s in Ioc 0 b, (f₁ s + f₂ s) = (∫ s in Ioc 0 b, f₁ s) + (∫ s in Ioc 0 b, f₂ s) :=
        fun h1 h2 => integral_add h1 h2
      have hmono := setIntegral_mono_on
        ((hfgc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self) hInt_rhs measurableSet_Ioc hpt_W
      change ∫ s in Ioc 0 b, ‖fW s - (Pr.Vm.f s : ℂ) * ouRep ha W1.1 s‖ ^ 2 ≤
        ∫ s in Ioc 0 b, 8 * (9 * ‖ouRep ha W1.1 s‖ ^ 2 + ‖ouRep ha W2.1 s‖ ^ 2 +
            ‖ψS Ldot_φA‖ ^ 2 * ‖ouRep ha φS1.1 s‖ ^ 2 +
            |lamAdot| ^ 2 * ‖ouRep ha φA1.1 s‖ ^ 2 +
            (21 / 10) ^ 2 * ‖(s : ℂ) * ouRepD ha φA1.1 s‖ ^ 2 +
            9 ^ 2 * ‖ouRep ha φA1.1 s‖ ^ 2 +
            ‖physOpDomDerivFstReacRep K K' ν β ha φA s‖ ^ 2) at hmono
      have hi_12 : IntegrableOn (fun s => 9 * ‖ouRep ha W1.1 s‖ ^ 2 + ‖ouRep ha W2.1 s‖ ^ 2) (Ioc 0 b) :=
        (i1.const_mul 9).add i2
      have hi_123 : IntegrableOn (fun s => 9 * ‖ouRep ha W1.1 s‖ ^ 2 + ‖ouRep ha W2.1 s‖ ^ 2 +
          ‖ψS Ldot_φA‖ ^ 2 * ‖ouRep ha φS1.1 s‖ ^ 2) (Ioc 0 b) := hi_12.add (i3.const_mul _)
      have hi_1234 : IntegrableOn (fun s => 9 * ‖ouRep ha W1.1 s‖ ^ 2 + ‖ouRep ha W2.1 s‖ ^ 2 +
          ‖ψS Ldot_φA‖ ^ 2 * ‖ouRep ha φS1.1 s‖ ^ 2 + |lamAdot| ^ 2 * ‖ouRep ha φA1.1 s‖ ^ 2) (Ioc 0 b) :=
        hi_123.add (i4.const_mul _)
      have hi_12345 : IntegrableOn (fun s => 9 * ‖ouRep ha W1.1 s‖ ^ 2 + ‖ouRep ha W2.1 s‖ ^ 2 +
          ‖ψS Ldot_φA‖ ^ 2 * ‖ouRep ha φS1.1 s‖ ^ 2 + |lamAdot| ^ 2 * ‖ouRep ha φA1.1 s‖ ^ 2 +
          (21 / 10) ^ 2 * ‖(s : ℂ) * ouRepD ha φA1.1 s‖ ^ 2) (Ioc 0 b) := hi_1234.add (i5.const_mul _)
      have hi_123456 : IntegrableOn (fun s => 9 * ‖ouRep ha W1.1 s‖ ^ 2 + ‖ouRep ha W2.1 s‖ ^ 2 +
          ‖ψS Ldot_φA‖ ^ 2 * ‖ouRep ha φS1.1 s‖ ^ 2 + |lamAdot| ^ 2 * ‖ouRep ha φA1.1 s‖ ^ 2 +
          (21 / 10) ^ 2 * ‖(s : ℂ) * ouRepD ha φA1.1 s‖ ^ 2 + 9 ^ 2 * ‖ouRep ha φA1.1 s‖ ^ 2) (Ioc 0 b) :=
        hi_12345.add (i4.const_mul _)
      rw [integral_const_mul, hI_add hi_123456 i7, hI_add hi_12345 (i4.const_mul _),
        hI_add hi_1234 (i5.const_mul _), hI_add hi_123 (i4.const_mul _), hI_add hi_12 (i3.const_mul _),
        hI_add (i1.const_mul 9) i2,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul] at hmono
      -- Each term `≤ 2 * (c_i * (a + 1)^k_F)^2`, sum of squares `≤ (∑ c_i)^2`
      let X := (a + 1) ^ k_F
      have hX0 : 0 ≤ X := by positivity
      have hpW : (a + 1) ^ k_W ≤ X := pow_le_pow_right₀ ha1 ((le_max_left _ _).trans (le_max_left _ _))
      have hpwn : (a + 1) ^ k_wn ≤ X := pow_le_pow_right₀ ha1 ((le_max_right _ _).trans (le_max_left _ _))
      have hplam : (a + 1) ^ (k_lam + 2) ≤ X := pow_le_pow_right₀ ha1 ((le_max_left _ _).trans (le_max_right _ _))
      have hp2 : (a + 1) ^ 2 ≤ X := pow_le_pow_right₀ ha1 (((by norm_num : 2 ≤ 26).trans (le_max_right _ _)).trans (le_max_right _ _))
      have hp22 : (a + 1) ^ 22 ≤ X := pow_le_pow_right₀ ha1 (((by norm_num : 22 ≤ 26).trans (le_max_right _ _)).trans (le_max_right _ _))
      have hp26 : (a + 1) ^ 26 ≤ X := pow_le_pow_right₀ ha1 ((le_max_right _ _).trans (le_max_right _ _))
      have ht1 : 9 * ∫ s in Ioc 0 b, ‖ouRep ha W1.1 s‖ ^ 2 ≤ 2 * (3 * C_W * X) ^ 2 := by
        calc 9 * ∫ s in Ioc 0 b, ‖ouRep ha W1.1 s‖ ^ 2
            ≤ 9 * (2 * (C_W * (a + 1) ^ k_W) ^ 2) := mul_le_mul_of_nonneg_left hI_W1 (by norm_num)
          _ ≤ 9 * (2 * (C_W * X) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hpW hCW0) 2) two_pos.le) (by norm_num)
          _ = 2 * (3 * C_W * X) ^ 2 := by ring
      have ht2 : ∫ s in Ioc 0 b, ‖ouRep ha W2.1 s‖ ^ 2 ≤ 2 * (C_W * X) ^ 2 :=
        hI_W2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hpW hCW0) 2) two_pos.le)
      have ht3 : ‖ψS Ldot_φA‖ ^ 2 * ∫ s in Ioc 0 b, ‖ouRep ha φS1.1 s‖ ^ 2 ≤ 2 * (C_wn * X) ^ 2 := by
        have hsq : ‖ψS Ldot_φA‖ ^ 2 ≤ (C_wn * X) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hnumS_le.trans (mul_le_mul_of_nonneg_left hpwn hCwn0)) 2
        calc ‖ψS Ldot_φA‖ ^ 2 * ∫ s in Ioc 0 b, ‖ouRep ha φS1.1 s‖ ^ 2
            ≤ (C_wn * X) ^ 2 * 2 := mul_le_mul hsq hI_S1 (integral_nonneg fun _ => sq_nonneg _) (by positivity)
          _ = 2 * (C_wn * X) ^ 2 := mul_comm _ _
      have ht4 : |lamAdot| ^ 2 * ∫ s in Ioc 0 b, ‖ouRep ha φA1.1 s‖ ^ 2 ≤ 2 * (C_lam * KN * X) ^ 2 := by
        have hprod : |lamAdot| * (KN * (a + 1) ^ 2) ≤ C_lam * KN * X := by
          calc |lamAdot| * (KN * (a + 1) ^ 2)
              ≤ (C_lam * (a + 1) ^ k_lam) * (KN * (a + 1) ^ 2) :=
                mul_le_mul_of_nonneg_right hlamAdot (by positivity)
            _ = C_lam * KN * ((a + 1) ^ k_lam * (a + 1) ^ 2) := by ring
            _ = C_lam * KN * (a + 1) ^ (k_lam + 2) := by rw [← pow_add]
            _ ≤ C_lam * KN * X := mul_le_mul_of_nonneg_left hplam (by positivity)
        calc |lamAdot| ^ 2 * ∫ s in Ioc 0 b, ‖ouRep ha φA1.1 s‖ ^ 2
            ≤ |lamAdot| ^ 2 * (2 * (KN * (a + 1) ^ 2) ^ 2) := mul_le_mul_of_nonneg_left hI_A1 (sq_nonneg _)
          _ = 2 * (|lamAdot| * (KN * (a + 1) ^ 2)) ^ 2 := by ring
          _ ≤ 2 * (C_lam * KN * X) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hprod 2) two_pos.le
      have ht5 : (21 / 10 : ℝ) ^ 2 * ∫ s in Ioc 0 b, ‖(s : ℂ) * ouRepD ha φA1.1 s‖ ^ 2 ≤
          2 * ((21 / 10) * C_dil * X) ^ 2 := by
        calc (21 / 10 : ℝ) ^ 2 * ∫ s in Ioc 0 b, ‖(s : ℂ) * ouRepD ha φA1.1 s‖ ^ 2
            ≤ (21 / 10) ^ 2 * (2 * (C_dil * (a + 1) ^ 22) ^ 2) := mul_le_mul_of_nonneg_left hI_D1 (by positivity)
          _ ≤ (21 / 10) ^ 2 * (2 * (C_dil * X) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hp22 hCdil0) 2) two_pos.le) (by positivity)
          _ = 2 * ((21 / 10) * C_dil * X) ^ 2 := by ring
      have ht6 : (9 : ℝ) ^ 2 * ∫ s in Ioc 0 b, ‖ouRep ha φA1.1 s‖ ^ 2 ≤ 2 * (9 * KN * X) ^ 2 := by
        calc (9 : ℝ) ^ 2 * ∫ s in Ioc 0 b, ‖ouRep ha φA1.1 s‖ ^ 2
            ≤ 9 ^ 2 * (2 * (KN * (a + 1) ^ 2) ^ 2) := mul_le_mul_of_nonneg_left hI_A1 (by positivity)
          _ ≤ 9 ^ 2 * (2 * (KN * X) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hp2 hKN0) 2) two_pos.le) (by positivity)
          _ = 2 * (9 * KN * X) ^ 2 := by ring
      have ht7 : ∫ s in Ioc 0 b, ‖physOpDomDerivFstReacRep K K' ν β ha φA s‖ ^ 2 ≤ 2 * (C_R * X) ^ 2 :=
        hI_Reac.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hp26 hCR0) 2) two_pos.le)
      have hssq : (3 * C_W) ^ 2 + C_W ^ 2 + C_wn ^ 2 + (C_lam * KN) ^ 2 +
          ((21 / 10) * C_dil) ^ 2 + (9 * KN) ^ 2 + C_R ^ 2 ≤ C_F ^ 2 := by
        have heqF : C_F = (3 * C_W) + C_W + C_wn + (C_lam * KN) + ((21 / 10) * C_dil) + (9 * KN) + C_R := by
          simp only [C_F]; ring
        rw [heqF]
        exact sum7_sq_le_sq_sum7 (by positivity) hCW0 hCwn0 (by positivity) (by positivity) (by positivity) hCR0
      have hcomb : 8 * (2 * (3 * C_W * X) ^ 2 + 2 * (C_W * X) ^ 2 + 2 * (C_wn * X) ^ 2 +
          2 * (C_lam * KN * X) ^ 2 + 2 * ((21 / 10) * C_dil * X) ^ 2 +
          2 * (9 * KN * X) ^ 2 + 2 * (C_R * X) ^ 2) ≤ (4 * C_F * X) ^ 2 := by
        have hfac := mul_le_mul_of_nonneg_right hssq (sq_nonneg (4 * X))
        calc 8 * (2 * (3 * C_W * X) ^ 2 + 2 * (C_W * X) ^ 2 + 2 * (C_wn * X) ^ 2 +
              2 * (C_lam * KN * X) ^ 2 + 2 * ((21 / 10) * C_dil * X) ^ 2 +
              2 * (9 * KN * X) ^ 2 + 2 * (C_R * X) ^ 2)
            = ((3 * C_W) ^ 2 + C_W ^ 2 + C_wn ^ 2 + (C_lam * KN) ^ 2 +
              ((21 / 10) * C_dil) ^ 2 + (9 * KN) ^ 2 + C_R ^ 2) * (4 * X) ^ 2 := by ring
          _ ≤ C_F ^ 2 * (4 * X) ^ 2 := hfac
          _ = (4 * C_F * X) ^ 2 := by ring
      refine hmono.trans ((mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 8)).trans hcomb)
      linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7]
    have hrtW : Real.sqrt (∫ s in Ioc 0 b, ‖fW s - (Pr.Vm.f s : ℂ) * ouRep ha W1.1 s‖ ^ 2) ≤
        4 * C_F * (a + 1) ^ k_F :=
      (Real.sqrt_le_sqrt hL2_W).trans_eq (Real.sqrt_sq (by positivity))
    have hW1_le : 4 * (a + 1) * ‖W1.1‖ ≤ 4 * C_W * (a + 1) ^ max (k_W + 1) k_F := by
      have hp : (a + 1) ^ (k_W + 1) ≤ (a + 1) ^ max (k_W + 1) k_F := pow_le_pow_right₀ ha1 (le_max_left _ _)
      calc 4 * (a + 1) * ‖W1.1‖ ≤ 4 * (a + 1) * (C_W * (a + 1) ^ k_W) :=
            mul_le_mul_of_nonneg_left ((norm_fst_le W).trans hW_norm) (by positivity)
        _ = 4 * C_W * ((a + 1) ^ k_W * (a + 1)) := by ring
        _ = 4 * C_W * (a + 1) ^ (k_W + 1) := by rw [← pow_succ]
        _ ≤ 4 * C_W * (a + 1) ^ max (k_W + 1) k_F := mul_le_mul_of_nonneg_left hp (by positivity)
    have hF_le : 12 * (4 * C_F * (a + 1) ^ k_F) ≤ 48 * C_F * (a + 1) ^ max (k_W + 1) k_F := by
      have hp : (a + 1) ^ k_F ≤ (a + 1) ^ max (k_W + 1) k_F := pow_le_pow_right₀ ha1 (le_max_right _ _)
      calc 12 * (4 * C_F * (a + 1) ^ k_F) = 48 * C_F * (a + 1) ^ k_F := by ring
        _ ≤ 48 * C_F * (a + 1) ^ max (k_W + 1) k_F := mul_le_mul_of_nonneg_left hp (by positivity)
    calc ‖ouRep ha W.1 0‖ ≤ 4 * (a + 1) * ‖W1.1‖ + 12 * (4 * C_F * (a + 1) ^ k_F) :=
          hbd0.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrtW (by norm_num)))
      _ ≤ 4 * C_W * (a + 1) ^ max (k_W + 1) k_F + 48 * C_F * (a + 1) ^ max (k_W + 1) k_F :=
          add_le_add hW1_le hF_le
      _ = (4 * C_W + 48 * C_F) * (a + 1) ^ max (k_W + 1) k_F := by ring
  -- Step 4: Recover `c = -(d * ouRep ha φS.1 0 + ouRep ha W.1 0)` from `dom0EvalU0 ha φdot = 0`
  have hφdot_eq : dom0Incl ha φdot = c • (φA : H₀) + d • (φS : H₀) + W := by
    rw [hW_eq_sub]; abel
  have hc_eq : c = -(d * ouRep ha (φS : H₀).1 0 + ouRep ha W.1 0) := by
    have hfA := mem_formDomain_of_ouDomain ha ⟨(φA : H₀).1, (Submodule.mem_prod.mp φA.2).1⟩
    have hfS := mem_formDomain_of_ouDomain ha ⟨(φS : H₀).1, (Submodule.mem_prod.mp φS.2).1⟩
    have hfW := mem_formDomain_of_ouDomain ha ⟨W.1, (Submodule.mem_prod.mp W_D.2).1⟩
    have hfcA := smul_mem_formDomain ha c hfA
    have hfdS := smul_mem_formDomain ha d hfS
    have hfcd := add_mem_formDomain ha hfcA hfdS
    have h0 : ouRep ha (dom0Incl ha φdot).1 0 = 0 := hdiff_u0
    rw [hφdot_eq, Prod.fst_add, Prod.fst_add, Prod.smul_fst, Prod.smul_fst,
      ouRep_add_of_mem ha hfcd hfW (add_mem_formDomain ha hfcd hfW) le_rfl,
      ouRep_add_of_mem ha hfcA hfdS hfcd le_rfl,
      ouRep_smul_of_mem ha c hfA hfcA le_rfl,
      ouRep_smul_of_mem ha d hfS hfdS le_rfl, hφA0, mul_one] at h0
    linear_combination h0
  let k_c : ℕ := max (k_wn + 1) (max (k_W + 1) k_F)
  let C_c : ℝ := 240 * C_wn * 120 + (4 * C_W + 48 * C_F)
  have hCc0 : 0 ≤ C_c := by positivity
  have hc_norm : ‖c‖ ≤ C_c * (a + 1) ^ k_c := by
    rw [hc_eq, norm_neg]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖d * ouRep ha (φS : H₀).1 0‖ ≤ 240 * C_wn * 120 * (a + 1) ^ k_c := by
      rw [norm_mul]
      have hp : (a + 1) ^ (k_wn + 1) ≤ (a + 1) ^ k_c := pow_le_pow_right₀ ha1 (le_max_left _ _)
      calc ‖d‖ * ‖ouRep ha (φS : H₀).1 0‖
          ≤ (240 * C_wn * (a + 1) ^ k_wn) * (120 * (a + 1)) :=
            mul_le_mul hd_norm hφS_u0 (norm_nonneg _) (by positivity)
        _ = 240 * C_wn * 120 * ((a + 1) ^ k_wn * (a + 1)) := by ring
        _ = 240 * C_wn * 120 * (a + 1) ^ (k_wn + 1) := by rw [← pow_succ]
        _ ≤ 240 * C_wn * 120 * (a + 1) ^ k_c := mul_le_mul_of_nonneg_left hp (by positivity)
    have h2 : ‖ouRep ha W.1 0‖ ≤ (4 * C_W + 48 * C_F) * (a + 1) ^ k_c := by
      have hp : (a + 1) ^ max (k_W + 1) k_F ≤ (a + 1) ^ k_c := pow_le_pow_right₀ ha1 (le_max_right _ _)
      exact hW_u0.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    exact (add_le_add h1 h2).trans_eq (by simp only [C_c]; ring)
  -- Step 5: Assemble `‖dom0Incl ha φdot‖ ≤ (C_c * KN + 240 * C_wn + C_W) * (a + 1) ^ (k_c + 2)`
  rw [hφdot_eq]
  change ‖c • (φA : H₀) + d • (φS : H₀) + W‖ ≤ (C_c * KN + 240 * C_wn + C_W) * (a + 1) ^ (k_c + 2)
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  have hA : ‖c • (φA : H₀)‖ ≤ C_c * KN * (a + 1) ^ (k_c + 2) := by
    rw [norm_smul]
    calc ‖c‖ * ‖(φA : H₀)‖ ≤ (C_c * (a + 1) ^ k_c) * (KN * (a + 1) ^ 2) :=
          mul_le_mul hc_norm hφAn (norm_nonneg _) (by positivity)
      _ = C_c * KN * ((a + 1) ^ k_c * (a + 1) ^ 2) := by ring
      _ = C_c * KN * (a + 1) ^ (k_c + 2) := by rw [← pow_add]
  have hB : ‖d • (φS : H₀)‖ ≤ 240 * C_wn * (a + 1) ^ (k_c + 2) := by
    rw [norm_smul, hφS_norm, mul_one]
    have hp : (a + 1) ^ k_wn ≤ (a + 1) ^ (k_c + 2) :=
      pow_le_pow_right₀ ha1 (by omega)
    exact hd_norm.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  have hC : ‖W‖ ≤ C_W * (a + 1) ^ (k_c + 2) := by
    have hp : (a + 1) ^ k_W ≤ (a + 1) ^ (k_c + 2) :=
      pow_le_pow_right₀ ha1 (by omega)
    exact hW_norm.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  exact (add_le_add (add_le_add hA hB) hC).trans_eq (by ring)

/-- Standalone opaque-operator helper for the Cauchy-resolvent norm bound on `|lam| ≤ 1` from
`prelow_local_amplitude_family`, avoiding `whnf` blowup inside `ampdiagv4_column_family`. -/
private lemma ampdiagv4_SQ_norm_of_prelow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {L : D →ₗ[ℂ] E} {R R_pl : ℂ → E →L[ℂ] E}
    {a lam C_ord D_ord : ℝ} (ha800 : 800 ≤ a) (hCord0 : 0 ≤ C_ord) (hlam1 : |lam| ≤ 1)
    (HR : IsResolventOn L (nonEig L) R) (HR_pl : IsResolventOn L (nonEig L) R_pl)
    (hS : sphere (0 : ℂ) (1 / 32 * a) ⊆ nonEig L)
    (hpl : ∀ b ∈ lowAnnulus (1 / 64) (3 / 2), (1 / 4 : ℝ) / 2 ≤ ‖b - 1 / 2‖ →
      (1 / 4 : ℝ) / 2 ≤ ‖b - 1‖ → ‖R_pl (2 * (a : ℂ) * b)‖ ≤ C_ord * a ^ D_ord) :
    ‖cauchyRes R 0 (1 / 32 * a) (lam : ℂ)‖ ≤ 2 * C_ord * a ^ D_ord := by
  have ha : 0 < a := by linarith only [ha800]
  have hM0 : 0 ≤ C_ord * a ^ D_ord := mul_nonneg hCord0 (Real.rpow_nonneg ha.le _)
  have h1 := norm_cauchyRes_le (R := R) (c := 0) (z := (lam : ℂ)) (r := 1 / 32 * a)
    (M := C_ord * a ^ D_ord) (by positivity) hM0 (fun ζ hζ => ?_)
    (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith only [hlam1, ha800])
  · exact h1.trans_eq (by ring)
  · let b : ℂ := ζ / (2 * (a : ℂ))
    have hζn : ‖ζ‖ = 1 / 32 * a := mem_sphere_zero_iff_norm.mp hζ
    have hbn : ‖b‖ = 1 / 64 := by
      simp only [b, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ha, hζn]
      field_simp [ha.ne']; norm_num
    have hb_ann : b ∈ lowAnnulus (1 / 64) (3 / 2) := by
      refine ⟨?_, by rw [hbn]; norm_num, by rw [hbn]; norm_num⟩
      have h2 : -|b.re| ≤ b.re := neg_abs_le b.re
      have h3 : |b.re| ≤ ‖b‖ := Complex.abs_re_le_norm b
      rw [hbn] at h3; linarith only [h2, h3]
    have hb_half : (1 / 4 : ℝ) / 2 ≤ ‖b - 1 / 2‖ := by
      have htri : ‖(1 / 2 : ℂ)‖ ≤ ‖b - 1 / 2‖ + ‖b‖ := by
        have := norm_add_le (1 / 2 - b) b; rw [sub_add_cancel, norm_sub_rev] at this; exact this
      have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [h12, hbn] at htri; linarith only [htri]
    have hb_one : (1 / 4 : ℝ) / 2 ≤ ‖b - 1‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖b - 1‖ + ‖b‖ := by
        have := norm_add_le (1 - b) b; rw [sub_add_cancel, norm_sub_rev] at this; exact this
      rw [norm_one, hbn] at htri; linarith only [htri]
    have hzb : 2 * (a : ℂ) * b = ζ := by
      simp only [b]
      exact mul_div_cancel₀ ζ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'))
    rw [HR.eq_of_isResolventOn HR_pl (hS hζ), ← hzb]
    exact hpl b hb_ann hb_half hb_one

set_option maxHeartbeats 3000000 in
/-- **Lemma `ampdiagv4:column` for the constructed family (`paper.txt` lines 15315–15426)**:
For every fixed `ν ∈ [1/2, 1)` and `N₀ ≥ pocketN0`, there exist `C_col ≥ 0`, `k_col : ℕ`, and
`β_min : ℝ` such that for every `β ≥ β_min`, the fixed-domain physical derivative
`φ̇_amp = β • deriv φ_amp_dom β` of the core-normalized actual amplitude column satisfies:
1. `‖dom0Incl ha (β • deriv φ_amp_dom β)‖ ≤ C_col * (a + 1) ^ k_col`,
2. `dom0EvalU0 ha (β • deriv φ_amp_dom β) = 0`,
3. exact differentiated eigen-equation in `𝓗₀`,
together with all `ampparamv4:domain` data (`Pi_amp_dom`, `φ_amp_dom`, `actualLamA`, etc.)
ready for `ampdiagv4:cold` and `ampdiagv4:theorem`. -/
theorem ampdiagv4_column_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_col : ℝ) (k_col : ℕ), 0 ≤ C_col ∧ ∃ β_min : ℝ, ∀ β ≥ β_min,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (δ : ℝ)
        (Pi_amp_dom : ℝ →
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] dom0Submodule ha)
        (φ_amp_dom : ℝ → dom0Submodule ha)
        (Ps lamS lamA : ℝ)
        (φA : (ouDomain ha).prod (ouDomain ha))
        (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        0 < δ ∧
        Pr.E = profE K K' β ν (mZero K K' β ν) ∧
        Pr.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        Continuous Pr.E ∧ Continuous Pr.F ∧ 0 < Ps ∧
        ContDiffOn ℝ 1 Pi_amp_dom (ball β δ) ∧
        ContDiffOn ℝ 1 φ_amp_dom (ball β δ) ∧
        (∀ t ∈ ball β δ,
          physOpDom K K' β ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) t (φ_amp_dom t) =
            (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha (φ_amp_dom t) ∧
          Pi_amp_dom t (dom0Incl ha (φ_amp_dom t)) = φ_amp_dom t ∧
          dom0EvalU0 ha (φ_amp_dom t) = 1) ∧
        (∀ g, dom0Incl ha (Pi_amp_dom β g) = ψA g • (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
        φ_amp_dom β = dom0OfDom ha φA ∧
        actualLamS K K' ν β = lamS ∧ actualLamA K K' ν N₀ β = lamA ∧
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
          (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) φA =
          (lamA : ℂ) • (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ouRep ha (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 ∧
        ψA (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = 1 ∧
        -- (1) Polynomial derivative bound (`ampdiagv4:columnbound`)
        ‖dom0Incl ha (β • deriv φ_amp_dom β)‖ ≤ C_col * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_col ∧
        -- (2) Differentiated core normalization (`φ̇_{amp,u}(0) = 0`)
        dom0EvalU0 ha (β • deriv φ_amp_dom β) = 0 ∧
        -- (3) Differentiated eigen-equation in `𝓗₀`
        β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φA) +
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)) (dom0ToDom ha (β • deriv φ_amp_dom β)) =
          ((β * deriv (actualLamA K K' ν N₀) β : ℝ) : ℂ) •
            (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) +
          (lamA : ℂ) • dom0Incl ha (β • deriv φ_amp_dom β) ∧
        -- (4) Exact Riesz projection characterization of `ψA, φA`
        (∀ R' : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)),
          IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))
            (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R' →
          ∀ g, rieszP R' 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)) g =
            ψA g • (φA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β_dom, hdom⟩ := ampparamv4_domain_family hF hν1 hν2 hN₀
  obtain ⟨C_wn, k_wn, hCwn0, β_wn, hwn⟩ := ampdiagv4_weaknumerator_family hF hν1 hν2 hN₀
  obtain ⟨C_lam, k_lam, hClam0, β_lam, hlam⟩ := ampparamv4_lambda_family hF hν1 hν2 hN₀
  obtain ⟨C_R, hCR0, β_re, hreac⟩ :=
    ampparamv4_reaction_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨K_h, C_h, _, N_D, _, KN_h, _, _, _, hCh0, _, hND0, _, hKNh0, _, β_hot, hhot⟩ :=
    CentralSp.centralspacev4_hot_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
      (K_strip := 0) le_rfl (Hexp := 1) one_pos (q := 0) le_rfl
  obtain ⟨C_amb, _, _, _, _, _, hCamb0, _, _, _, _, _, β_br, hbr⟩ :=
    BurnRows.burnlowv4_theorem_family hF (ρ := 1 / 32) (M := 1) (ω := tentBump) hν1 hν2
      (by norm_num) le_rfl zero_le_one tentBump_continuous tentBump_support tentBump_integral_ne_zero
  obtain ⟨C_ord, D_ord, _, _, hCord0, hDord0, _, _, β_pl, hpl⟩ :=
    BurnRows.prelow_local_amplitude_family hF (ρ := 1 / 64) (B := 3 / 2) (ε := 1 / 4) hν1 hν2
      (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
  obtain ⟨_, KN, _, _, _, hKN0, _, _, hamp_all⟩ := ampadjv4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨β_amp, hamp⟩ := hamp_all (1 / 2) (by norm_num)
  obtain ⟨_, _, β_wp, hwp⟩ :=
    weakdriftv4_pairings_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ (ρ := 1 / 32) (by norm_num) le_rfl
    (ε := 1 / 2) (by norm_num)
  obtain ⟨A_geom, _, hgeom⟩ := pocket_cluster_geometry hν1 hν2 (N₀ := N₀)
    (by linarith only [hN₀, four_le_pocketN0]) (ρ := 1 / 32) (by norm_num)
  obtain ⟨Cq, hCq0, β_dh, hdh⟩ := directHyp_family hF
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, hE_cd, hR_cd, _, hW_pt_cd, hasm⟩ := hasm_all ν hνI
  obtain ⟨β_core, hcore⟩ := core_facts hF
  obtain ⟨β_se, hse⟩ := scale_error_eventually (δ := 1 / 2) (by norm_num)
  -- Threshold so `Cq * Ps^(-97) ≤ 1` and `Pr.μ ≤ 1 / 3`
  obtain ⟨A_small, hA_small⟩ := Filter.eventually_atTop.1
    ((eventually_poly_le_exp (max (3 * 10 ^ 5) Cq + 1) (1 / 3) 8 (by norm_num)).and
      (eventually_poly_le_exp (1000 : ℝ) (1 / 3) 2 (by norm_num)))
  let C_dil : ℝ := 2 * N_D + 6 * C_h
  have hCdil0 : 0 ≤ C_dil := by positivity
  let k_W : ℕ := max (Nat.ceil D_ord + 22) 26
  let C_W : ℝ := 2 * C_ord * ((21 / 10) * C_dil + 9 * KN) + 2 * C_amb * C_R
  let k_F : ℕ := max (max k_W k_wn) (max (k_lam + 2) 26)
  let C_F : ℝ := 4 * C_W + C_wn + C_lam * KN + (21 / 10) * C_dil + 9 * KN + C_R
  let k_c : ℕ := max (k_wn + 1) (max (k_W + 1) k_F)
  let C_c : ℝ := 240 * C_wn * 120 + (4 * C_W + 48 * C_F)
  let C_col : ℝ := C_c * KN + 240 * C_wn + C_W
  let k_col : ℕ := k_c + 2
  refine ⟨C_col, k_col, by positivity,
    max (max (max (max β_dom β_wn) (max β_lam β_re)) (max β_hot (max β_br β_pl)))
      (max (max (max β_amp β_wp) (max β_pk β_dh))
        (max (max (β_asm + 1) (max β_core β_se)) (Real.exp (max (max 800 A_geom) A_small)))),
    fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨⟨hβ_dom, hβ_wn⟩, hβ_lam, hβ_re⟩, hβ_hot, hβ_br, hβ_pl⟩,
    ⟨⟨hβ_amp, hβ_wp⟩, hβ_pk, hβ_dh⟩, ⟨hβ_asm, hβ_core, hβ_se⟩, hβ_exp⟩ := hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβ_exp
  have hβ_asm_lt : β_asm < β := by linarith only [hβ_asm]
  -- Unpack upstream theorems at `β`
  obtain ⟨ha, Pr, δ, _, Pi_s_dom, Pi_amp_dom, φ_amp_dom, hδ, hPE, hPμ, hPF,
    _, hOp_hd, _, _, hPa_cd, hPsPa_props, hBase_riesz, _, hactA_cd, hφdom_cd, hφdom_props⟩ :=
    hdom β hβ_dom
  obtain ⟨ha_wn, Pr_wn, _, lamS_wn, lamA_wn, φS_wn, φA_wn, ψS_wn, _, hPE_wn, hPμ_wn, hPF_wn,
    _, _, hφS_wn_eig, hφS_wn_norm, _, hφA_wn_eig, hφA_wn_0, _, hψS_wn_1, _, hψS_wn_eig, _,
    hactS_wn, hactA_wn, _, hnumS_wn, _, _, _⟩ := hwn β hβ_wn
  obtain ⟨ha_lam, Pr_lam, _, _, _, _, _, _, hPμ_lam, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, hlamAdot_bd⟩ := hlam β hβ_lam
  obtain ⟨ha_re, Pr_re, _, _, _, lamA_re, _, φA_re, _, _, hmemA_re, hPE_re, hPμ_re, hPF_re,
    _, _, _, hlamA_re_lt, _, _, _, hφA_re_eig, hφA_re_0, _, _, _, _, hnormA_re⟩ := hreac β hβ_re
  obtain ⟨ha_hot, Pr_hot, R_hot, Ps_hot, _, lamA_hot, _, φA_hot, ψA_hot,
    hPE_hot, hPμ_hot, hPF_hot, hEc_hot, hFc_hot, _, _, hDir_hot, HR_hot,
    _, _, _, _, _, _, _, _, hlamA_hot_lt, _, hlamA_hot_le1, hφA_hot_eig, hφA_hot_0, _, _, _,
    hψA_hot_1, hR_hot_a, _, _, _, _, _, hφA_hot_f1, hφA_hot_f2, _, hxh2_hot, _, hA_pt_hot,
    _, _, _, _, _, _, _, _⟩ := hhot β hβ_hot
  obtain ⟨ha_br, Pr_br, R_br, _, _, _, _, hPE_br, hPμ_br, hPF_br, HR_br,
    hS_br_sub, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSQ_br_bd, _, _⟩ := hbr β hβ_br
  obtain ⟨ha_pl, Pr_pl, _, _, R_pl, hPE_pl, hPμ_pl, hPF_pl, _, _, HR_pl, hpl_ann⟩ := hpl β hβ_pl
  obtain ⟨ha_a, P_a, lamA_a, φA_a, _, _, _, _, _, _, hDA, honlyA_a, hφA_a_n, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hlamA_a_rat, hlamA_a_pos, _, _⟩ := hamp β hβ_amp
  obtain ⟨ha_wp, Pr_wp, R_wp, Ps_wp, lamS_wp, lamA_wp, φS_wp, φA_wp, ψS_wp, _, _, _,
    hPE_wp, hPμ_wp, hPF_wp, hPs_wp_pos, _, _, HR_wp, _, hlamS_wp_neg, hlamS_wp_le1, hlamA_wp_lt,
    hψS_wp_eig, hφS_wp_eig, hφS_wp_norm, _, hφA_wp_eig, hφA_wp_0, _, hψS_wp_1, hψS_wp_φA,
    _, hR_wp_s, _, _, _, _, _, _⟩ := hwp β hβ_wp
  obtain ⟨ha_pk, Pr_pk, R_pk, Ps_pk, lamS_pk, lamA_pk, hPE_pk, hPμ_pk, hPF_pk, hPs_pk_pos,
    hPs_pk_rat, HR_pk, hlamS_pk_ex, _, hlamS_pk_asymp, hSs_pk, hks_pk, hdistS_pk, honlyS_pk,
    hlamA_pk_ex, habsA_pk, _, hSa_pk, hka_pk, honlyA_pk, _, _, _, honly2_pk⟩ := hpk β hβ_pk
  obtain ⟨Ps_dh, hDir⟩ := hdh β hβ_dh ν hν1 hν2
  obtain ⟨-, hla, -, -, -, -, hμpos, -, -⟩ := hcore β hβ_core ν hνI
  obtain ⟨_, _, _, _, hf_pos, _, _, _, hvel, _, _, _, _, _⟩ := hasm β hβ_asm_lt.le
  -- Scale inequalities for `a, Ps_dh, Ps_pk, Pr.μ`
  have ha_big : max (max 800 A_geom) A_small ≤ (mZero K K' β ν).2.2.2.1 :=
    ((Real.le_log_iff_exp_le hβ_pos).mpr hβ_exp).trans hla
  have ha800 : 800 ≤ (mZero K K' β ν).2.2.2.1 :=
    ((le_max_left 800 A_geom).trans (le_max_left _ _)).trans ha_big
  have ha_geom : A_geom ≤ (mZero K K' β ν).2.2.2.1 :=
    ((le_max_right 800 A_geom).trans (le_max_left _ _)).trans ha_big
  have ha_small : A_small ≤ (mZero K K' β ν).2.2.2.1 := (le_max_right _ _).trans ha_big
  have ha1_le : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith only [ha800]
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith only [ha800]
  have h1ν : 0 < 1 - ν := by linarith only [hν2]
  have hμ0 : 0 < Pr.μ := by rw [hPμ]; exact hμpos
  obtain ⟨hsmall1, _⟩ := hA_small _ ha_small
  have hPs_dh_ge : (max (3 * 10 ^ 5) Cq + 1) * (mZero K K' β ν).2.2.2.1 ^ 8 ≤ Ps_dh := by
    have ha_pow : (mZero K K' β ν).2.2.2.1 ^ 8 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 8 :=
      pow_le_pow_left₀ ha.le (le_add_of_nonneg_right zero_le_one) 8
    have h1 : (max (3 * 10 ^ 5) Cq + 1) * (mZero K K' β ν).2.2.2.1 ^ 8 ≤
        exp (1 / 3 * (mZero K K' β ν).2.2.2.1) :=
      (mul_le_mul_of_nonneg_left ha_pow (by positivity)).trans hsmall1
    rw [show 1 / 3 * (mZero K K' β ν).2.2.2.1 = (mZero K K' β ν).2.2.2.1 / 3 by ring] at h1
    exact h1.trans hDir.hPa.1
  have hPs_dh1 : 1 ≤ Ps_dh := by linarith only [P_large hDir.ha hDir.hPa.1]
  have hPs_dh0 : 0 < Ps_dh := by linarith only [hPs_dh1]
  have hPrμ_third : Pr.μ ≤ 1 / 3 := by
    have hinv : Ps_dh ^ (-(1 / ν)) ≤ Ps_dh⁻¹ := by
      have h1 : -(1 / ν) ≤ -(1 : ℝ) := by
        have : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
        linarith only [this]
      exact (Real.rpow_le_rpow_of_exponent_le hPs_dh1 h1).trans_eq (Real.rpow_neg_one _)
    have h1 : Pr.μ ≤ 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Ps_dh⁻¹ := by
      have h2 : Pr.μ ≤ 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * Ps_dh ^ (-(1 / ν)) := by
        rw [hPμ]; exact hDir.hμ.2
      exact h2.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
    refine h1.trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ hPs_dh0 (by norm_num : (0 : ℝ) < 3), one_mul]
    have ha68 : (mZero K K' β ν).2.2.2.1 ^ 6 ≤ (mZero K K' β ν).2.2.2.1 ^ 8 :=
      pow_le_pow_right₀ ha1_le (by norm_num)
    have h305 : (3 * 10 ^ 5 : ℝ) ≤ max (3 * 10 ^ 5) Cq + 1 := by
      linarith only [le_max_left (3 * 10 ^ 5 : ℝ) Cq]
    calc 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 * 3 =
          3 * 10 ^ 5 * (mZero K K' β ν).2.2.2.1 ^ 6 := by ring
      _ ≤ (max (3 * 10 ^ 5) Cq + 1) * (mZero K K' β ν).2.2.2.1 ^ 8 :=
          mul_le_mul h305 ha68 (by positivity) (by positivity)
      _ ≤ Ps_dh := hPs_dh_ge
  have hPrμ1 : Pr.μ ≤ 1 := by linarith only [hPrμ_third]
  -- Cold bounds `Pr.E x ≤ 1` and `Pr.F x ≤ 1` on `Icc 0 (a ^ (-(1/2)))`
  have hb_le_xc : (mZero K K' β ν).2.2.2.1 ^ (-(1 / 2 : ℝ)) ≤ stripX Ps_dh (-(100 * log Ps_dh)) := by
    have hxc_half : (1 / 2 : ℝ) ≤ stripX Ps_dh (-(100 * log Ps_dh)) := by
      have hcut := hDir.toM.hcut
      have hc0 := innerC0_bounds.2
      unfold stripX
      have hle : (100 * log Ps_dh + innerC0) / Ps_dh ≤ 1 / 2 := by
        rw [div_le_iff₀ hPs_dh0]; linarith only [hcut, hc0]
      linarith only [hle, show 1 + (-(100 * log Ps_dh) - innerC0) / Ps_dh = 1 - (100 * log Ps_dh + innerC0) / Ps_dh by ring]
    have hb_half : (mZero K K' β ν).2.2.2.1 ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
      have h1 : (4 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 := by linarith only [ha800]
      have h2 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 4) h1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]; norm_num
      linarith only [h2, h4]
    exact hb_half.trans hxc_half
  have hCq_le : Cq ≤ Ps_dh := by
    have h1 : Cq ≤ (max (3 * 10 ^ 5) Cq + 1) * (mZero K K' β ν).2.2.2.1 ^ 8 := by
      have hpow1 : (1 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 ^ 8 := one_le_pow₀ ha1_le
      have := le_max_right (3 * 10 ^ 5 : ℝ) Cq; nlinarith only [this, hpow1, hCq0]
    exact h1.trans hPs_dh_ge
  have hE_b : ∀ x ∈ Icc 0 ((mZero K K' β ν).2.2.2.1 ^ (-(1 / 2 : ℝ))), Pr.E x ≤ 1 := fun x hx => by
    have hxm : x ∈ Icc 0 (1 + (-(100 * log Ps_dh) - innerC0) / Ps_dh) := ⟨hx.1, hx.2.trans hb_le_xc⟩
    have hE1 : Pr.E x ≤ Cq * Ps_dh ^ 2 * (Ps_dh ^ 100)⁻¹ := by
      rw [hPE]
      have h := hDir.hH4 x hxm
      rwa [exp_neg, show 100 * log Ps_dh = ((100 : ℕ) : ℝ) * log Ps_dh by norm_num,
        exp_nat_mul, exp_log hPs_dh0] at h
    refine hE1.trans ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    calc Cq * Ps_dh ^ 2 ≤ Ps_dh * Ps_dh ^ 2 := mul_le_mul_of_nonneg_right hCq_le (sq_nonneg _)
      _ = Ps_dh ^ 3 := by ring
      _ ≤ Ps_dh ^ 100 := pow_le_pow_right₀ hPs_dh1 (by norm_num)
  have hF_b : ∀ x ∈ Icc 0 ((mZero K K' β ν).2.2.2.1 ^ (-(1 / 2 : ℝ))), Pr.F x ≤ 1 := fun x hx => by
    have hxm : x ∈ Icc 0 (1 + (-(100 * log Ps_dh) - innerC0) / Ps_dh) := ⟨hx.1, hx.2.trans hb_le_xc⟩
    have hE1 : Pr.E x ≤ Cq * Ps_dh ^ 2 * (Ps_dh ^ 100)⁻¹ := by
      rw [hPE]
      have h := hDir.hH4 x hxm
      rwa [exp_neg, show 100 * log Ps_dh = ((100 : ℕ) : ℝ) * log Ps_dh by norm_num,
        exp_nat_mul, exp_log hPs_dh0] at h
    have hf1 : asmF K K' β ν (mZero K K' β ν) x ≤ Ps_dh := (hDir.hfcold x hxm).trans hDir.hf0
    have hFeq : Pr.F x = Pr.E x * asmF K K' β ν (mZero K K' β ν) x := by
      rw [hPF x, hPE, max_eq_left hx.1]
    rw [hFeq]
    calc Pr.E x * asmF K K' β ν (mZero K K' β ν) x
        ≤ (Cq * Ps_dh ^ 2 * (Ps_dh ^ 100)⁻¹) * Ps_dh :=
          mul_le_mul hE1 hf1 (hDir.henv x hx.1).1.le (by positivity)
      _ = Cq * Ps_dh ^ 3 / Ps_dh ^ 100 := by ring
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          calc Cq * Ps_dh ^ 3 ≤ Ps_dh * Ps_dh ^ 3 := mul_le_mul_of_nonneg_right hCq_le (by positivity)
            _ = Ps_dh ^ 4 := by ring
            _ ≤ Ps_dh ^ 100 := pow_le_pow_right₀ hPs_dh1 (by norm_num)
  -- Align operators across all profiles to `Pr`
  have hL_eq_of : ∀ (Q : CoupledProfile), Q.E = profE K K' β ν (mZero K K' β ν) →
      Q.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 →
      (∀ x, Q.F x = profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0)) →
      ∀ U : (ouDomain ha).prod (ouDomain ha),
        coupledOp ha hν1 hν2.le Q.Vm Q.Bm (Q.Cm hν0) (Q.Rm hν0) U =
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U := fun Q hQE hQμ hQF U =>
    CentralSp.coupledOp_eq_of_eq_EFmu ha hν1 hν2.le (hQE.trans hPE.symm)
      (fun x => (hQF x).trans (hPF x).symm) (hQμ.trans hPμ.symm) U
  have hL_lin_of : ∀ (Q : CoupledProfile), Q.E = profE K K' β ν (mZero K K' β ν) →
      Q.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 →
      (∀ x, Q.F x = profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0)) →
      coupledLin ha hν1 hν2.le Q.Vm Q.Bm (Q.Cm hν0) (Q.Rm hν0) =
      coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) := fun Q hQE hQμ hQF =>
    LinearMap.ext fun U => hL_eq_of Q hQE hQμ hQF U
  have hop_wn := hL_eq_of Pr_wn hPE_wn hPμ_wn hPF_wn
  have hop_re := hL_eq_of Pr_re hPE_re hPμ_re hPF_re
  have hop_hot := hL_eq_of Pr_hot hPE_hot hPμ_hot hPF_hot
  have hop_a := hL_eq_of P_a hDA.hPE hDA.hPμ hDA.hPF
  have hop_wp := hL_eq_of Pr_wp hPE_wp hPμ_wp hPF_wp
  have hop_pk := hL_eq_of Pr_pk hPE_pk hPμ_pk hPF_pk
  have hEc : Continuous Pr.E := by rw [hPE, ← hPE_hot]; exact hEc_hot
  have hFc : Continuous Pr.F := by
    have : Pr.F = Pr_hot.F := funext fun x => (hPF x).trans (hPF_hot x).symm
    rw [this]; exact hFc_hot
  -- Build a single resolvent `R` of `L := coupledLin Pr`
  obtain ⟨R, HR, hRd, hRo, hcptR⟩ :=
    coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  have hR_eq_on : ∀ (Q : CoupledProfile) (RQ : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))),
      Q.E = profE K K' β ν (mZero K K' β ν) →
      Q.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 →
      (∀ x, Q.F x = profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0)) →
      IsResolventOn (coupledLin ha hν1 hν2.le Q.Vm Q.Bm (Q.Cm hν0) (Q.Rm hν0))
        (nonEig (coupledLin ha hν1 hν2.le Q.Vm Q.Bm (Q.Cm hν0) (Q.Rm hν0))) RQ →
      IsResolventOn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
        (nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))) RQ :=
    fun Q RQ hQE hQμ hQF HRQ => by rw [← hL_lin_of Q hQE hQμ hQF]; exact HRQ
  have HR_wp' := hR_eq_on Pr_wp R_wp hPE_wp hPμ_wp hPF_wp HR_wp
  have HR_hot' := hR_eq_on Pr_hot R_hot hPE_hot hPμ_hot hPF_hot HR_hot
  have HR_br' := hR_eq_on Pr_br R_br hPE_br hPμ_br hPF_br HR_br
  have HR_pl' := hR_eq_on Pr_pl R_pl hPE_pl hPμ_pl hPF_pl HR_pl
  -- Align eigenvalues `lamS_wp, lamA_wp` with `actualLamS, actualLamA`, `lamS_pk`, `lamA_pk`, `lamA_a`
  let ra : ℝ := 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2)
  have hra0 : 0 < ra := lt_of_le_of_lt (abs_nonneg _) hlamA_wp_lt
  have hφA_wp_ne : (φA_wp : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0; have := hφA_wp_0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha_wp le_rfl] at this
    exact zero_ne_one this
  have hφS_wp_ne : (φS_wp : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hφS_wp_norm; exact zero_ne_one hφS_wp_norm
  have hlamA_wp_eq_pk : lamA_wp = lamA_pk :=
    Complex.ofReal_injective (honlyA_pk φA_wp (lamA_wp : ℂ) hφA_wp_ne
      ((hop_pk φA_wp).trans ((hop_wp φA_wp).symm.trans hφA_wp_eig))
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlamA_wp_lt))
  have hlamA_a_eq_pk : lamA_a = lamA_pk := by
    obtain ⟨w_p, hw_ne, hw_eig⟩ := hlamA_pk_ex
    exact (Complex.ofReal_injective (honlyA_a w_p (lamA_pk : ℂ) hw_ne
      ((hop_a w_p).trans ((hop_pk w_p).symm.trans hw_eig))
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact habsA_pk))).symm
  have hlamA_pos : 0 < lamA_wp := by linarith only [hlamA_wp_eq_pk, hlamA_a_eq_pk, hlamA_a_pos]
  have hlamA_wp_le1 : |lamA_wp| ≤ 1 := by
    rw [abs_of_pos hlamA_pos, hlamA_wp_eq_pk, ← hlamA_a_eq_pk]
    have hhi : lamA_a / Pr.μ ≤ ν⁻¹ + 1 / 2 := by
      have h1 := (abs_le.mp hlamA_a_rat).2
      change lamA_a / mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 - ν⁻¹ ≤ 1 / 2 at h1
      rw [← hPμ] at h1; linarith only [h1]
    have hνinv : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
    have h1 : lamA_a ≤ (5 / 2) * Pr.μ := by
      have := (div_le_iff₀ hμ0).mp hhi; nlinarith only [this, hνinv, hμ0]
    linarith only [h1, hPrμ_third]
  have hlamS_wp_eq_pk : lamS_wp = lamS_pk := by
    have hlt : ‖(lamS_wp : ℂ)‖ < 1 / 32 * (mZero K K' β ν).2.2.2.1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS_wp_le1, ha800]
    rcases honly2_pk φS_wp (lamS_wp : ℂ) hφS_wp_ne
        ((hop_pk φS_wp).trans ((hop_wp φS_wp).symm.trans hφS_wp_eig)) hlt with h | h
    · exact Complex.ofReal_injective h
    · exfalso; have := Complex.ofReal_injective h
      linarith only [this, hlamS_wp_neg, hlamA_pos, hlamA_wp_eq_pk]
  have hactS : actualLamS K K' ν β = lamS_wp := by
    rw [actualLamS_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hlamS_pk_ex hdistS_pk honlyS_pk, hlamS_wp_eq_pk]
  have hactA : actualLamA K K' ν N₀ β = lamA_wp := by
    rw [actualLamA_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hlamA_pk_ex habsA_pk honlyA_pk, hlamA_wp_eq_pk]
  -- Eigenvalue gap `a^2 / (240 * (1 - ν) * Pstar a) ≤ lamA_wp - lamS_wp`
  have hgap : (mZero K K' β ν).2.2.2.1 ^ 2 / (240 * (1 - ν) * Pstar (mZero K K' β ν).2.2.2.1) ≤
      lamA_wp - lamS_wp := by
    have hPst_pos : 0 < Pstar (mZero K K' β ν).2.2.2.1 :=
      lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr ha) (exp_pos _)) (Pstar_bounds ha1_le).1
    have hPs_pk_le : Ps_pk ≤ 3 / 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
      have hr : Ps_pk / Pstar (mZero K K' β ν).2.2.2.1 - 1 ≤ 1 / 2 :=
        (abs_le.mp (hPs_pk_rat.trans (hse β hβ_se))).2
      have h1 : Ps_pk / Pstar (mZero K K' β ν).2.2.2.1 ≤ 3 / 2 := by linarith only [hr]
      exact (div_le_iff₀ hPst_pos).mp h1
    have hneg_ge : 1 / 2 ≤ -lamS_wp * ((1 - ν) * Ps_pk / (mZero K K' β ν).2.2.2.1 ^ 4) := by
      have h1 := (abs_le.mp hlamS_pk_asymp).2
      rw [← hlamS_wp_eq_pk] at h1; linarith only [h1]
    have hlamS_ge : (mZero K K' β ν).2.2.2.1 ^ 4 / (3 * (1 - ν) * Pstar (mZero K K' β ν).2.2.2.1) ≤
        -lamS_wp := by
      have h1 : (mZero K K' β ν).2.2.2.1 ^ 4 / (2 * (1 - ν) * Ps_pk) ≤ -lamS_wp := by
        rw [div_le_iff₀ (by positivity)]
        have h2 := mul_le_mul_of_nonneg_right hneg_ge (show 0 ≤ 2 * (mZero K K' β ν).2.2.2.1 ^ 4 by positivity)
        have hl : 1 / 2 * (2 * (mZero K K' β ν).2.2.2.1 ^ 4) = (mZero K K' β ν).2.2.2.1 ^ 4 := by ring
        have hr : -lamS_wp * ((1 - ν) * Ps_pk / (mZero K K' β ν).2.2.2.1 ^ 4) *
            (2 * (mZero K K' β ν).2.2.2.1 ^ 4) = -lamS_wp * (2 * (1 - ν) * Ps_pk) := by
          field_simp [ha.ne']
        linarith only [h2, hl, hr]
      have hden : 2 * (1 - ν) * Ps_pk ≤ 3 * (1 - ν) * Pstar (mZero K K' β ν).2.2.2.1 := by
        have := mul_le_mul_of_nonneg_left hPs_pk_le (by positivity : 0 ≤ 2 * (1 - ν))
        linarith only [this]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans h1
    have ha24 : (mZero K K' β ν).2.2.2.1 ^ 2 ≤ (mZero K K' β ν).2.2.2.1 ^ 4 :=
      pow_le_pow_right₀ ha1_le (by norm_num)
    have h3_240 : 3 * (1 - ν) * Pstar (mZero K K' β ν).2.2.2.1 ≤
        240 * (1 - ν) * Pstar (mZero K K' β ν).2.2.2.1 := by nlinarith only [h1ν, hPst_pos]
    have hcomp : (mZero K K' β ν).2.2.2.1 ^ 2 / (240 * (1 - ν) * Pstar (mZero K K' β ν).2.2.2.1) ≤
        (mZero K K' β ν).2.2.2.1 ^ 4 / (3 * (1 - ν) * Pstar (mZero K K' β ν).2.2.2.1) :=
      (div_le_div_of_nonneg_right ha24 (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) h3_240)
    linarith only [hcomp, hlamS_ge, hlamA_pos]
  -- Align all amplitude columns with `φA_wp`
  have hφA_eq_of : ∀ (Q : CoupledProfile) (hQE : Q.E = profE K K' β ν (mZero K K' β ν))
      (hQμ : Q.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1)
      (hQF : ∀ x, Q.F x = profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
      (lA : ℝ) (φ : (ouDomain ha).prod (ouDomain ha)),
      coupledOp ha hν1 hν2.le Q.Vm Q.Bm (Q.Cm hν0) (Q.Rm hν0) φ =
        (lA : ℂ) • (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
      ouRep ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 →
      |lA| < ra →
      (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA_wp :=
    fun Q hQE hQμ hQF lA φ hfe hf0 hlA =>
      ampparamv4_ampCol_unique ha_pk hν1 hν2 HR_pk hra0 hSa_pk hka_pk
        ((hop_pk φ).trans ((hL_eq_of Q hQE hQμ hQF φ).symm.trans hfe))
        ((hop_pk φA_wp).trans ((hop_wp φA_wp).symm.trans hφA_wp_eig)) hf0 hφA_wp_0 hlA hlamA_wp_lt
  have hφA_wn_eq : (φA_wn : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA_wp :=
    hφA_eq_of Pr_wn hPE_wn hPμ_wn hPF_wn lamA_wn φA_wn hφA_wn_eig hφA_wn_0
      (by rw [← hactA_wn, hactA]; exact hlamA_wp_lt)
  have hφA_re_eq : (φA_re : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA_wp :=
    hφA_eq_of Pr_re hPE_re hPμ_re hPF_re lamA_re φA_re hφA_re_eig hφA_re_0 hlamA_re_lt
  have hφA_hot_eq : (φA_hot : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA_wp :=
    hφA_eq_of Pr_hot hPE_hot hPμ_hot hPF_hot lamA_hot φA_hot hφA_hot_eig hφA_hot_0 hlamA_hot_lt
  have hφA_a_eq : (φA_a : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA_wp :=
    hφA_eq_of P_a hDA.hPE hDA.hPμ hDA.hPF lamA_a φA_a hDA.hφe hDA.hφ0
      (by rw [hlamA_a_eq_pk]; exact habsA_pk)
  -- Align `φ_amp_dom β` with `dom0OfDom ha φA_wp`
  have hβ_mem : β ∈ ball β δ := Metric.mem_ball_self hδ
  have hnhds : ball β δ ∈ 𝓝 β := isOpen_ball.mem_nhds hβ_mem
  have hφdom_at_β : φ_amp_dom β = dom0OfDom ha φA_wp := by
    have h1 := (hφdom_props β hβ_mem).1
    rw [physOpDom_apply_eq_driftFamily] at h1
    have hdrift0 : driftFamily ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
        (ProfileC1.refA K K' ν) (physMultPert K K' ν β ha) β (dom0ToDom ha (φ_amp_dom β)) =
        coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) (dom0ToDom ha (φ_amp_dom β)) := by
      simp [driftFamily, ProfileC1.refA, physMultPert_self]; rfl
    rw [hdrift0, hactA] at h1
    have heq : (dom0ToDom ha (φ_amp_dom β) : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) = φA_wp :=
      hφA_eq_of Pr hPE hPμ hPF lamA_wp (dom0ToDom ha (φ_amp_dom β)) h1 (hφdom_props β hβ_mem).2.1 hlamA_wp_lt
    apply dom0Incl_injective ha
    rw [dom0Incl_dom0OfDom]; exact heq
  -- Weak-row norm equality `‖ψS_wp g‖ = ‖ψS_wn g‖` via `norm_eigenrow_eq_of_rank_one`
  have hrs_pos : 0 < 1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖ := lt_of_le_of_lt dist_nonneg hdistS_pk
  have hSs_Pr : sphere (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
      (1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := by
    rw [← hL_lin_of Pr_pk hPE_pk hPμ_pk hPF_pk]; exact hSs_pk
  have hSa_Pr : sphere (0 : ℂ) ra ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := by
    rw [← hL_lin_of Pr_pk hPE_pk hPμ_pk hPF_pk]; exact hSa_pk
  have hS_Pr : sphere (0 : ℂ) (1 / 32 * (mZero K K' β ν).2.2.2.1) ⊆
      nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) := by
    rw [← hL_lin_of Pr_br hPE_br hPμ_br hPF_br]; exact hS_br_sub
  have hnumS_wp : ‖ψS_wp (β • physOpDomDeriv K K' ν ha β (dom0OfDom ha φA_wp))‖ ≤
      C_wn * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_wn / Pstar (mZero K K' β ν).2.2.2.1 := by
    have hlamS_wn_eq : lamS_wn = lamS_wp := by rw [← hactS_wn, hactS]
    obtain ⟨tS, hntS, hscS⟩ := ampparamv4_weakCol_scale ha_pk hν1 hν2 HR_pk hrs_pos hSs_pk hks_pk
      ((hop_pk φS_wn).trans ((hop_wn φS_wn).symm.trans hφS_wn_eig))
      ((hop_pk φS_wp).trans ((hop_wp φS_wp).symm.trans hφS_wp_eig))
      hφS_wn_norm hφS_wp_norm
      (by rw [hlamS_wn_eq, hlamS_wp_eq_pk]; exact hdistS_pk)
      (by rw [hlamS_wp_eq_pk]; exact hdistS_pk)
    have hPi_s : ∀ g, rieszP R (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
        (1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) g =
        ψS_wp g • (φS_wp : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := fun g => by
      rw [rieszP_congr_res HR HR_wp' hrs_pos.le hSs_Pr]; exact hR_wp_s g
    have hψwn_eig : ∀ U : (ouDomain ha).prod (ouDomain ha),
        ψS_wn (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U) =
          (lamS_wp : ℂ) * ψS_wn (U : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := fun U => by
      change ψS_wn (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) U) = _
      rw [← hop_wn U, hψS_wn_eig U, hlamS_wn_eq]
    have hnorm_eq := norm_eigenrow_eq_of_rank_one HR hrs_pos hSs_Pr (hRd.continuousOn.mono hSs_Pr)
      (by rw [hlamS_wp_eq_pk]; exact hdistS_pk) hψwn_eig hψS_wn_1 hPi_s hntS hscS
    have hφA_sub : φA_wp = φA_wn := Subtype.ext hφA_wn_eq.symm
    rw [hnorm_eq, hφA_sub]
    exact hnumS_wn
  -- Central cluster projection split `rieszP R 0 (1/32 * a) g = ψS_wp g • φS_wp + ψA_hot g • φA_wp`
  have hprojC : ∀ g, rieszP R 0 (1 / 32 * (mZero K K' β ν).2.2.2.1) g =
      ψS_wp g • (φS_wp : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) +
      ψA_hot g • (φA_wp : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := by
    obtain ⟨hg1, hg2, hg3⟩ := hgeom _ ha_geom
    have hsplit : rieszP R 0 (1 / 32 * (mZero K K' β ν).2.2.2.1) =
        rieszP R (pocketZ0 (mZero K K' β ν).2.2.2.1 ν) (1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) +
        rieszP R 0 ra := by
      refine rieszP_split HR hRo hRd hcptR (by positivity) hrs_pos hra0 hS_Pr hSs_Pr hSa_Pr ?_ ?_ ?_ ?_
      · intro w hw
        rw [mem_closedBall, dist_eq_norm] at hw
        rw [mem_ball_zero_iff]
        have htri : ‖w‖ ≤ ‖w - pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖ +
            ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖ := by
          have := norm_add_le (w - pocketZ0 (mZero K K' β ν).2.2.2.1 ν) (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
          simpa only [sub_add_cancel] using this
        linarith only [htri, hw, hg1]
      · intro w hw; rw [mem_closedBall_zero_iff] at hw; rw [mem_ball_zero_iff]; linarith only [hw, hg2]
      · rw [dist_zero_right]; linarith only [hg3]
      · intro u z hu hTu hdist
        rw [dist_zero_right] at hdist
        rcases honly2_pk u z hu ((hop_pk u).trans hTu) hdist with rfl | rfl
        · exact Or.inl hdistS_pk
        · exact Or.inr (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact habsA_pk)
    intro g
    rw [hsplit, add_apply,
      rieszP_congr_res HR HR_wp' hrs_pos.le hSs_Pr, hR_wp_s g,
      rieszP_congr_res HR HR_hot' hra0.le hSa_Pr, hR_hot_a g, hφA_hot_eq]
  -- Dilation norm bound `‖dom0Dil ha (dom0OfDom ha φA_wp)‖ ≤ C_dil * (a + 1)^22` via `dilation_norm_comp_at`
  have hdilA : ‖dom0Dil ha (dom0OfDom ha φA_wp)‖ ≤ C_dil * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := by
    have hP1_hot : 1 ≤ Ps_hot := by linarith only [P_large hDir_hot.ha hDir_hot.hPa.1]
    have hPm1 : Ps_hot ^ (-(1 : ℝ)) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le hP1_hot (by norm_num : -(1 : ℝ) ≤ 0); rwa [Real.rpow_zero] at this
    have hp17 : ((mZero K K' β ν).2.2.2.1 + 1) ^ 17 ≤ ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 :=
      pow_le_pow_right₀ ha1 (by norm_num)
    have heq_dil : dom0Dil ha (dom0OfDom ha φA_wp) =
        (dilOp ha ⟨(φA_hot : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1, (Submodule.mem_prod.mp φA_hot.2).1⟩,
         dilOp ha ⟨(φA_hot : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2, (Submodule.mem_prod.mp φA_hot.2).2⟩) := by
      have hsub : φA_wp = φA_hot := Subtype.ext hφA_hot_eq.symm
      rw [hsub]; rfl
    rw [heq_dil, Prod.norm_def]
    refine max_le ?_ ?_
    · have h1 := CentralSp.dilation_norm_comp_at ha ha1_le (by positivity) (by positivity)
        ⟨(φA_hot : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1, (Submodule.mem_prod.mp φA_hot.2).1⟩
        hφA_hot_f1 (fun x hx => (hA_pt_hot x (by linarith only [hxh2_hot, hx])).2.2.1.trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hPm1)
            (Real.rpow_nonneg (by linarith only [hx]) _)))
      have h2 := mul_le_mul_of_nonneg_left hp17 (by positivity : 0 ≤ 2 * N_D)
      have h3 : 0 ≤ 3 * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := by positivity
      simp only [C_dil]; linarith only [h1, h2, h3]
    · have h1 := CentralSp.dilation_norm_comp_at
        (F := N_D * ((mZero K K' β ν).2.2.2.1 + 1) ^ 17)
        (D_h := 2 * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22)
        ha ha1_le (by positivity) (by positivity)
        ⟨(φA_hot : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2, (Submodule.mem_prod.mp φA_hot.2).2⟩
        hφA_hot_f2 (fun x hx => (hA_pt_hot x (by linarith only [hxh2_hot, hx])).2.2.2.2.trans
          (mul_le_mul_of_nonneg_right (by
            have hle2 : |lamA_hot| + Ps_hot ^ (-(1 : ℝ)) ≤ 2 := by linarith only [hlamA_hot_le1, hPm1]
            calc C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * (|lamA_hot| + Ps_hot ^ (-(1 : ℝ)))
                ≤ C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 * 2 :=
                  mul_le_mul_of_nonneg_left hle2 (by positivity)
              _ = 2 * C_h * ((mZero K K' β ν).2.2.2.1 + 1) ^ 22 := by ring)
            (Real.rpow_nonneg (by linarith only [hx]) _)))
      have h2 := mul_le_mul_of_nonneg_left hp17 (by positivity : 0 ≤ 2 * N_D)
      simp only [C_dil]; linarith only [h1, h2]
  -- Contour Cauchy resolvent bounds `hSQ_norm` and `hSQ_burn`
  have hSQ_norm : ‖cauchyRes R 0 (1 / 32 * (mZero K K' β ν).2.2.2.1) (lamA_wp : ℂ)‖ ≤
      2 * C_ord * (mZero K K' β ν).2.2.2.1 ^ D_ord :=
    ampdiagv4_SQ_norm_of_prelow ha800 hCord0 hlamA_wp_le1 HR HR_pl' hS_Pr
      (fun b hb h1 h2 => (hpl_ann b hb h1 h2).2.1)
  let BφA : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) := hmemA_re.toLp _
  have hBφA_ae : (BφA : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1]
      reactionDerivFactor K K' ν β
        (ouRep ha (φA_wp : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1)
        (ouRep ha (φA_wp : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).2) := by
    filter_upwards [hmemA_re.coeFn_toLp] with x hx
    rw [hx, hφA_re_eq]
  have hSQ_burn : ‖cauchyRes R 0 (1 / 32 * (mZero K K' β ν).2.2.2.1) (lamA_wp : ℂ)
      (R10.burnSource ν Pr BφA)‖ ≤
      2 * C_amb * (mZero K K' β ν).2.2.2.1 ^ (-(1 / 2 : ℝ)) * ‖BφA‖ := by
    have hlam_cb : (lamA_wp : ℂ) ∈ closedBall (0 : ℂ) (1 / 32 * (mZero K K' β ν).2.2.2.1 / 2) := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamA_wp_le1, ha800]
    have hsrc_eq : R10.burnSource ν Pr BφA = R10.burnSource ν Pr_br BφA := by
      have hSE : (Pr.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) BφA = Pr_br.SE.op BφA := by
        apply Lp.ext
        filter_upwards [Pr.SE.op_ae BφA, Pr_br.SE.op_ae BφA] with x h1 h2
        rw [h1, h2]; change ((Real.sqrt (Pr.E x) : ℝ) : ℂ) * _ = ((Real.sqrt (Pr_br.E x) : ℝ) : ℂ) * _
        rw [hPE, hPE_br]
      ext1
      · change -(Pr.SE.op BφA) = -(Pr_br.SE.op BφA); rw [hSE]
      · change ((ν : ℂ)⁻¹) • Pr.SE.op BφA = ((ν : ℂ)⁻¹) • Pr_br.SE.op BφA; rw [hSE]
    rw [cauchyRes_congr_res HR HR_br' (by positivity) hS_Pr, hsrc_eq]
    exact (hSQ_br_bd (lamA_wp : ℂ) hlam_cb BφA).1
  -- Differentiate the eigen-equation and core normalization at `β` via `ampdiagv4_diff_eig_at`
  obtain ⟨hdiff_eig, hdiff_u0⟩ := ampdiagv4_diff_eig_at ha hδ
    (L_lin := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0))
    (hOp_hd β hβ_mem) hactA_cd hφdom_cd
    (fun t ht => (hφdom_props t ht).1) (fun t ht => (hφdom_props t ht).2.1)
    (fun w => by rw [physOpDom_apply_eq_driftFamily]; simp [driftFamily, ProfileC1.refA, physMultPert_self])
    hφdom_at_β hactA
  -- Apply `ampdiagv4_column_at`!
  have hcol_bd : ‖dom0Incl ha (β • deriv φ_amp_dom β)‖ ≤
      C_col * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_col := by
    have hlamAdot_le : |β * deriv (actualLamA K K' ν N₀) β| ≤
        C_lam * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_lam := by
      have h1 : |β * deriv (actualLamA K K' ν N₀) β| ≤
          C_lam * ((mZero K K' β ν).2.2.2.1 + 1) ^ k_lam * Pr.μ := by
        rw [hPμ, ← hPμ_lam]; exact hlamAdot_bd
      exact h1.trans (mul_le_of_le_one_right (by positivity) hPrμ1)
    exact ampdiagv4_column_at ha800 hν1 hν2 hβ_asm_lt hKN0 hCwn0 hClam0 hCord0 hDord0 hCamb0.le
      hCdil0 hCR0 hE_cd hR_cd
      (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).1)
      (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2)
      hf_pos (fun ξ hξ => ((hW_pt_cd ξ hξ).2.contDiffAt
        (Filter.mem_of_superset (Ioi_mem_nhds hβ_asm_lt) Ioi_subset_Ici_self)).differentiableAt one_ne_zero)
      (abs_le.mpr ⟨by linarith only [hvel.1], hvel.2.1⟩) hvel.2.2.1 hEc hFc
      (fun x hx => by rw [hPE]; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx.le])
      hPμ hμ0.le hPrμ1 hE_b hF_b HR hS_Pr (hRd.continuousOn.mono hS_Pr) hlamS_wp_le1 hlamA_wp_le1
      hlamAdot_le ((hop_wp φS_wp).symm.trans hφS_wp_eig) hφS_wp_norm
      ((hop_wp φA_wp).symm.trans hφA_wp_eig) hφA_wp_0 (by rw [← hφA_a_eq]; exact hφA_a_n)
      (fun U => by rw [← hop_wp U]; exact hψS_wp_eig U) hψS_wp_φA hprojC hdiff_eig hdiff_u0
      hgap hnumS_wp hSQ_norm hSQ_burn hdilA hBφA_ae hnormA_re
  -- Identify `dom0Incl ha (Pi_amp_dom β g) = ψA_hot g • φA_wp`
  have hPi_amp_at_β : ∀ g, dom0Incl ha (Pi_amp_dom β g) =
      ψA_hot g • (φA_wp : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := fun g => by
    have h1 := congrArg (fun T : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] _ => T g) (hBase_riesz R HR).2
    change dom0Incl ha (Pi_amp_dom β g) = rieszP R 0 ra g at h1
    rw [h1, rieszP_congr_res HR HR_hot' hra0.le hSa_Pr, hR_hot_a g, hφA_hot_eq]
  refine ⟨ha, Pr, δ, Pi_amp_dom, φ_amp_dom, Ps_wp, lamS_wp, lamA_wp, φA_wp, ψA_hot,
    hδ, hPE, hPμ, hPF, hEc, hFc, hPs_wp_pos, hPa_cd, hφdom_cd,
    fun t ht => ⟨(hφdom_props t ht).1, (hPsPa_props t ht).2.2.2.2.2 (φ_amp_dom t) (hφdom_props t ht).1,
      (hφdom_props t ht).2.1⟩,
    hPi_amp_at_β, hφdom_at_β, hactS, hactA,
    (hop_wp φA_wp).symm.trans hφA_wp_eig, hφA_wp_0, by rw [← hφA_hot_eq]; exact hψA_hot_1,
    hcol_bd, hdiff_u0, hdiff_eig,
    fun R' HR' g => by rw [rieszP_congr_res HR' HR_hot' hra0.le hSa_Pr, hR_hot_a g, hφA_hot_eq]⟩

end AmpDiagColumn

end ThermoBlowup.Wave2
