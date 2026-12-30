/-
# Task M (self-assigned), part 3: the native fuel comparison in the sector

Let `N` be the data of `nativesectorv4:green` on the cut `[−Z, ∞)` (`N.Cut Z`, `4a ≤ γP`,
`2aZ ≤ P`), with a bounded profile `q_β ≤ Q_b` that is relatively close to the limiting `q` on
`J = [−Z, Z]`: `|q_β − q| ≤ δq`. For a continuous source `s` supported in `[−Z, Y]`,
`0 ≤ Y ≤ Z`, the native solution `G_zs = ∫G_z(·, t)s(t)dt` and the limiting solution
`R₀s = idealSol s` satisfy, for every `η ∈ J` (`sector_fuel_compare`),

  `|R₀s(η) − G_zs(η)| ≤ |θ_c − θ₀|·3(1 + Z)S₁·12C_trZ
      + e·C_L1Z²·3S₁[(δ/2 + E_sc)(1 + Z) + (Q_b + 1/2 + E_sc)e^{−(Z−Y)/3}]`,

with `S₁ = ∫_{−Z}^Y(1 + |t|)|s|`, `C_L1 = C_tr(360 + 900/γ + 9·10⁶/γ²)`,
`E_sc = (R + 1 + a/2)/(νP²) + a²/(4ν²P²)` and `θ₀ = u₋'(−Z)/u₋(−Z) ≤ e^{−Z/2}`.

This is the comparison `‖w(G_z − R₀)w‖ ≤ C(δ + κ√Z + κ²Z³ + P^{−10})` of the proof of
`sectorcoupledv4:reduction` (and `transv4:fuelcompare`, `transv4:boundarycompare` in the sector
form), in the solution form used for the low annulus (`fuel_block`): the Robin difference
(`θ_c − θ₀`), the profile difference (`δ`), the spectral and confining potential (`E_sc`), and the
hot tail beyond the comparison interval (`e^{−(Z−Y)/3}`, i.e. `P^{−K/4}` for `Y = Z/4`).
The proof is the exact Green identity `native_green_solution` with `R = R₀s`, `W_c = q`,
`θ' = θ₀`, the row integral `native_L1`, and the decay `idealSol_decay` beyond the sources.
-/
import ThermoBlowup.GreenIdent4

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.GreenIdent

open SectorGreen SectorGreen.Robin SectorGreen.Native CutIdent

/-! ### The potential difference `W − q` -/

/-- The spectral and confining size `(R + 1 + a/2)/(νP²) + a²/(4ν²P²)` per unit of `1 + x²`. -/
noncomputable def Esc (N : Native) : ℝ :=
  (N.R + 1 + N.a / 2) / (N.ν * N.P ^ 2) + N.a ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2)

lemma Esc_nonneg (N : Native) : 0 ≤ Esc N := by
  have := N.ν_pos; have := N.hP; have := N.R_pos; have := N.ha
  unfold Esc; positivity

lemma continuous_innerQ : Continuous innerQ := by
  unfold innerQ; exact (Real.continuous_exp.comp continuous_innerTheta.neg).div_const 2

lemma innerQ_pos (t : ℝ) : 0 < innerQ t := by unfold innerQ; positivity

lemma innerQ_le_half (t : ℝ) : innerQ t ≤ 1 / 2 := by
  unfold innerQ
  have : Real.exp (-innerTheta t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [innerTheta_pos t])
  linarith

/-- **`|W − q| ≤ |q_β − q| + (1 + x²)E_sc`.** -/
lemma norm_W_sub_q_le (N : Native) (t : ℝ) :
    ‖N.W t - (innerQ t : ℂ)‖ ≤ |N.q t - innerQ t| + (1 + N.xx t ^ 2) * Esc N := by
  have hν := N.ν_pos
  have hP := N.hP
  have hνP : 0 < N.ν * N.P ^ 2 := by positivity
  have hνP' : 0 < 4 * N.ν ^ 2 * N.P ^ 2 := by positivity
  rw [N.W_eq t]
  have e : (N.q t : ℂ) + (N.z - N.μ - N.a / 2) / (N.ν * N.P ^ 2) +
      N.a ^ 2 * N.xx t ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) - (innerQ t : ℂ) =
      ((N.q t - innerQ t : ℝ) : ℂ) + (N.z - ((N.μ + N.a / 2 : ℝ) : ℂ)) / ((N.ν * N.P ^ 2 : ℝ) : ℂ) +
      ((N.a ^ 2 * N.xx t ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  have h1 : ‖((N.q t - innerQ t : ℝ) : ℂ)‖ = |N.q t - innerQ t| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖(N.z - ((N.μ + N.a / 2 : ℝ) : ℂ)) / ((N.ν * N.P ^ 2 : ℝ) : ℂ)‖ ≤
      (N.R + 1 + N.a / 2) / (N.ν * N.P ^ 2) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hνP]
    refine div_le_div_of_nonneg_right ?_ hνP.le
    have hz := norm_sub_le N.z ((N.μ + N.a / 2 : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [N.hμ0, N.ha])] at hz
    have : N.R = ‖N.z‖ := rfl
    linarith [N.hμ1]
  have h3 : ‖((N.a ^ 2 * N.xx t ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) : ℝ) : ℂ)‖ =
      N.a ^ 2 * N.xx t ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h4 : (N.R + 1 + N.a / 2) / (N.ν * N.P ^ 2) + N.a ^ 2 * N.xx t ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2)
      ≤ (1 + N.xx t ^ 2) * Esc N := by
    unfold Esc
    have hx := sq_nonneg (N.xx t)
    have hA : 0 ≤ (N.R + 1 + N.a / 2) / (N.ν * N.P ^ 2) := by
      have := N.R_pos; have := N.ha; positivity
    have e2 : N.a ^ 2 * N.xx t ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) =
        N.xx t ^ 2 * (N.a ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2)) := by ring
    have hB : 0 ≤ N.a ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) := by positivity
    rw [e2]; nlinarith
  calc ‖((N.q t - innerQ t : ℝ) : ℂ) + (N.z - ((N.μ + N.a / 2 : ℝ) : ℂ)) /
        ((N.ν * N.P ^ 2 : ℝ) : ℂ) + ((N.a ^ 2 * N.xx t ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) : ℝ) : ℂ)‖
      ≤ ‖((N.q t - innerQ t : ℝ) : ℂ)‖ + ‖(N.z - ((N.μ + N.a / 2 : ℝ) : ℂ)) /
        ((N.ν * N.P ^ 2 : ℝ) : ℂ)‖ +
          ‖((N.a ^ 2 * N.xx t ^ 2 / (4 * N.ν ^ 2 * N.P ^ 2) : ℝ) : ℂ)‖ := norm_add₃_le
    _ ≤ |N.q t - innerQ t| + (1 + N.xx t ^ 2) * Esc N := by rw [h1, h3]; linarith

/-- `|q_β − q| ≤ Q_b + 1/2`. -/
lemma abs_q_sub_le (N : Native) {Qb : ℝ} (hqb : ∀ t, N.q t ≤ Qb) (t : ℝ) :
    |N.q t - innerQ t| ≤ Qb + 1 / 2 := by
  have h1 := N.hq0 t; have h2 := hqb t; have h3 := innerQ_pos t; have h4 := innerQ_le_half t
  rw [abs_le]; constructor <;> linarith

/-! ### Positions on the cut -/

variable {N : Native} {Z : ℝ}

/-- On `[−Z, Z]`: `0 ≤ x ≤ 2`. -/
lemma xx_bounds_J (hc : N.Cut Z) {t : ℝ} (ht1 : -Z ≤ t) (ht2 : t ≤ Z) :
    0 ≤ N.xx t ∧ N.xx t ≤ 2 :=
  ⟨hc.xx_nonneg ht1, N.xx_le_two (ht2.trans hc.ZH)⟩

/-- Beyond `Y ∈ [0, Z]`: `0 ≤ x(t) ≤ 2 + (t − Y)`. -/
lemma xx_bounds_hot (hc : N.Cut Z) {Y : ℝ} (hY0 : 0 ≤ Y) (hYZ : Y ≤ Z) {t : ℝ} (hYt : Y ≤ t) :
    0 ≤ N.xx t ∧ N.xx t ≤ 2 + (t - Y) := by
  have hZ := hc.Z_pos
  refine ⟨hc.xx_nonneg (by linarith), ?_⟩
  have h1 := N.xx_le_two (hYZ.trans hc.ZH)
  have hP1 := hc.P_ge
  have e : N.xx t = N.xx Y + (t - Y) / N.P := by unfold Native.xx; ring
  have h2 : (t - Y) / N.P ≤ t - Y := div_le_self (by linarith) hP1
  linarith

/-! ### The ideal solution `R₀s` belongs to the native form domain -/

section Ideal

variable {Y Qb : ℝ} {s : ℝ → ℂ}

/-- `|R₀s(t)| ≤ |∫u₋s| e^{−(t−Y)/3}` and `|(R₀s)'(t)| ≤ |∫u₋s| e^{−(t−Y)/3}` beyond the sources. -/
lemma idealSol_hot_bounds (hsupp : ∀ t, t ∉ Icc (-Z) Y → s t = 0) (hs : Continuous s)
    (hY0 : 0 ≤ Y) {t : ℝ} (hYt : Y ≤ t) :
    ‖idealSol s (-Z) Y t‖ ≤ ‖zeroGreenL s (-Z) Y‖ * Real.exp (-((t - Y) / 3)) ∧
      ‖idealSolD s (-Z) Y t‖ ≤ ‖zeroGreenL s (-Z) Y‖ * Real.exp (-((t - Y) / 3)) := by
  obtain ⟨h1, h2⟩ := idealSol_right hsupp hYt hs
  have hθ := theta_le_exp hY0 hYt
  have hθ0 := innerTheta_pos t
  have hd := absD_le_theta t
  have hd0 := absD_pos t
  have hc0 := norm_nonneg (zeroGreenL s (-Z) Y)
  constructor
  · rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ0]
    nlinarith
  · rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hd0]
    nlinarith

/-- `e^{−u/3}² = e^{−2u/3}`. -/
lemma exp_third_sq (u : ℝ) : Real.exp (-(u / 3)) ^ 2 = Real.exp (-(2 * u / 3)) := by
  rw [sq, ← Real.exp_add]; ring_nf

/-- **`R₀s ∈ L²(W₀dη)`** on `(−Z, ∞)`. -/
theorem idealSol_memLp_μ₂ (hc : N.Cut Z) (hqb : ∀ t, N.q t ≤ Qb) (hY0 : 0 ≤ Y) (hYZ : Y ≤ Z)
    (hs : Continuous s) (hsupp : ∀ t, t ∉ Icc (-Z) Y → s t = 0) :
    MemLp (idealSol s (-Z) Y) 2 (N.robin Z).μ₂ := by
  have hZ := hc.Z_pos
  have hZY : -Z ≤ Y := by linarith
  set R := idealSol s (-Z) Y with hRd
  set cL := zeroGreenL s (-Z) Y with hcL
  have hRc : Continuous R := continuous_idealSol hs
  have hmeas : AEStronglyMeasurable R (N.robin Z).μ₂ := hRc.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  rw [integrable_μ₂_iff]
  change Integrable (fun t => N.W₀ t • ‖R t‖ ^ 2) (volume.restrict (Ioi (-Z)))
  have hW0 : ∀ t, 0 ≤ N.W₀ t := fun t => ((N.robin Z).W₀_pos t).le
  have hmF : ∀ S : Set ℝ, AEStronglyMeasurable (fun t => N.W₀ t • ‖R t‖ ^ 2)
      (volume.restrict S) := fun S =>
    (N.measurable_W₀.aestronglyMeasurable).smul (hRc.norm.pow 2).aestronglyMeasurable
  have hqb0 : 0 ≤ Qb := (N.hq0 0).trans (hqb 0)
  have h1 : IntegrableOn (fun t => N.W₀ t • ‖R t‖ ^ 2) (Ioc (-Z) Y) := by
    have hM : IntegrableOn (fun t => (Qb + N.κ ^ 2 + 4 * N.a ^ 2 / N.P ^ 2) * ‖R t‖ ^ 2)
        (Ioc (-Z) Y) :=
      ((continuous_const.mul (hRc.norm.pow 2)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    refine Integrable.mono' hM (hmF _) ((ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ fun t ht => ?_))
    rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW0 t) (by positivity))]
    have hx := xx_bounds_J hc (le_of_lt ht.1) (ht.2.trans hYZ)
    have hW : N.W₀ t ≤ Qb + N.κ ^ 2 + 4 * N.a ^ 2 / N.P ^ 2 := by
      unfold Native.W₀
      have : N.a ^ 2 * N.xx t ^ 2 / N.P ^ 2 ≤ 4 * N.a ^ 2 / N.P ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hx2 : N.xx t ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
        calc N.a ^ 2 * N.xx t ^ 2 ≤ N.a ^ 2 * 4 := mul_le_mul_of_nonneg_left hx2 (sq_nonneg _)
          _ = 4 * N.a ^ 2 := by ring
      linarith [hqb t]
    exact mul_le_mul_of_nonneg_right hW (by positivity)
  have h2 : IntegrableOn (fun t => N.W₀ t • ‖R t‖ ^ 2) (Ioi Y) := by
    refine integrableOn_of_poly_exp (A := (Qb + N.κ ^ 2 + 9 * (N.a ^ 2 / N.P ^ 2)) * ‖cL‖ ^ 2)
      (B := 3 * (N.a ^ 2 / N.P ^ 2) * ‖cL‖ ^ 2) (by positivity) (by positivity) (hmF _)
      (fun t ht => ?_)
    set u := t - Y with hu
    have hu0 : 0 ≤ u := by rw [hu]; linarith
    rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW0 t) (by positivity))]
    have hx := xx_bounds_hot hc hY0 hYZ (le_of_lt ht)
    have hR := (idealSol_hot_bounds hsupp hs hY0 (le_of_lt ht)).1
    have hR2 : ‖R t‖ ^ 2 ≤ ‖cL‖ ^ 2 * Real.exp (-(2 * u / 3)) := by
      rw [← exp_third_sq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hR 2
    have hxx : N.xx t ^ 2 ≤ 9 + 3 * u ^ 4 := by
      have h1 : N.xx t ^ 2 ≤ (2 + u) ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
      nlinarith [sq_nonneg (u - 1), sq_nonneg (u ^ 2 - 1)]
    have hW : N.W₀ t ≤ Qb + N.κ ^ 2 + N.a ^ 2 / N.P ^ 2 * (9 + 3 * u ^ 4) := by
      unfold Native.W₀
      have : N.a ^ 2 * N.xx t ^ 2 / N.P ^ 2 = N.a ^ 2 / N.P ^ 2 * N.xx t ^ 2 := by ring
      rw [this]
      have : N.a ^ 2 / N.P ^ 2 * N.xx t ^ 2 ≤ N.a ^ 2 / N.P ^ 2 * (9 + 3 * u ^ 4) :=
        mul_le_mul_of_nonneg_left hxx (by positivity)
      linarith [hqb t]
    have hE := Real.exp_pos (-(2 * u / 3))
    calc N.W₀ t * ‖R t‖ ^ 2 ≤ (Qb + N.κ ^ 2 + N.a ^ 2 / N.P ^ 2 * (9 + 3 * u ^ 4)) *
          (‖cL‖ ^ 2 * Real.exp (-(2 * u / 3))) :=
          mul_le_mul hW hR2 (by positivity) (by positivity)
      _ = ((Qb + N.κ ^ 2 + 9 * (N.a ^ 2 / N.P ^ 2)) * ‖cL‖ ^ 2 +
          3 * (N.a ^ 2 / N.P ^ 2) * ‖cL‖ ^ 2 * u ^ 4) * Real.exp (-(2 * u / 3)) := by ring
  rw [← Ioc_union_Ioi_eq_Ioi hZY]
  exact h1.union h2

/-- **`(R₀s)' ∈ L²`** on `(−Z, ∞)`. -/
theorem idealSolD_memLp (hc : N.Cut Z) (hY0 : 0 ≤ Y) (hs : Continuous s)
    (hsupp : ∀ t, t ∉ Icc (-Z) Y → s t = 0) :
    MemLp (idealSolD s (-Z) Y) 2 (N.robin Z).μ₁ := by
  have hZ := hc.Z_pos
  have hZY : -Z ≤ Y := by linarith
  set D := idealSolD s (-Z) Y with hDd
  set cL := zeroGreenL s (-Z) Y with hcL
  have hDc : Continuous D := continuous_idealSolD hs
  have hmeas : AEStronglyMeasurable D (N.robin Z).μ₁ := hDc.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  change Integrable (fun t => ‖D t‖ ^ 2) (volume.restrict (Ioi (-Z)))
  have h1 : IntegrableOn (fun t => ‖D t‖ ^ 2) (Ioc (-Z) Y) :=
    ((hDc.norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun t => ‖D t‖ ^ 2) (Ioi Y) := by
    refine integrableOn_of_poly_exp (A := ‖cL‖ ^ 2) (B := 0) (by positivity) le_rfl
      (hDc.norm.pow 2).aestronglyMeasurable (fun t ht => ?_)
    have hD := (idealSol_hot_bounds hsupp hs hY0 (le_of_lt ht)).2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), zero_mul, add_zero, ← exp_third_sq,
      ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hD 2
  rw [← Ioc_union_Ioi_eq_Ioi hZY]
  exact h1.union h2

/-- **`(W − q)R₀s ∈ L²`** on `(−Z, ∞)`. -/
theorem potential_idealSol_memLp (hc : N.Cut Z) (hqb : ∀ t, N.q t ≤ Qb) (hY0 : 0 ≤ Y)
    (hYZ : Y ≤ Z) (hs : Continuous s) (hsupp : ∀ t, t ∉ Icc (-Z) Y → s t = 0) :
    MemLp (fun t => (N.W t - (innerQ t : ℂ)) * idealSol s (-Z) Y t) 2 (N.robin Z).μ₁ := by
  have hZ := hc.Z_pos
  have hZY : -Z ≤ Y := by linarith
  set R := idealSol s (-Z) Y with hRd
  set cL := zeroGreenL s (-Z) Y with hcL
  have hRc : Continuous R := continuous_idealSol hs
  have hqc : Continuous fun t => (innerQ t : ℂ) := Complex.continuous_ofReal.comp continuous_innerQ
  have hmF : ∀ S : Set ℝ, AEStronglyMeasurable (fun t => (N.W t - (innerQ t : ℂ)) * R t)
      (volume.restrict S) := fun S =>
    ((N.measurable_W.sub hqc.measurable).mul hRc.measurable).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun t => (N.W t - (innerQ t : ℂ)) * R t) (N.robin Z).μ₁ :=
    hmF _
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  change Integrable (fun t => ‖(N.W t - (innerQ t : ℂ)) * R t‖ ^ 2) (volume.restrict (Ioi (-Z)))
  have hqb0 : 0 ≤ Qb := (N.hq0 0).trans (hqb 0)
  have hE0 := Esc_nonneg N
  have hm2 : ∀ S : Set ℝ, AEStronglyMeasurable
      (fun t => ‖(N.W t - (innerQ t : ℂ)) * R t‖ ^ 2) (volume.restrict S) :=
    fun S => (hmF S).norm.pow 2
  have h1 : IntegrableOn (fun t => ‖(N.W t - (innerQ t : ℂ)) * R t‖ ^ 2) (Ioc (-Z) Y) := by
    have hM : IntegrableOn (fun t => (Qb + 1 / 2 + 5 * Esc N) ^ 2 * ‖R t‖ ^ 2) (Ioc (-Z) Y) :=
      ((continuous_const.mul (hRc.norm.pow 2)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    refine Integrable.mono' hM (hm2 _) ((ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ fun t ht => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, mul_pow]
    have hx := xx_bounds_J hc (le_of_lt ht.1) (ht.2.trans hYZ)
    have hWq : ‖N.W t - (innerQ t : ℂ)‖ ≤ Qb + 1 / 2 + 5 * Esc N := by
      have h := norm_W_sub_q_le N t
      have h2 := abs_q_sub_le N hqb t
      have h3 : (1 + N.xx t ^ 2) * Esc N ≤ 5 * Esc N :=
        mul_le_mul_of_nonneg_right (by nlinarith [hx.1, hx.2]) hE0
      linarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hWq 2) (by positivity)
  have h2 : IntegrableOn (fun t => ‖(N.W t - (innerQ t : ℂ)) * R t‖ ^ 2) (Ioi Y) := by
    set C := Qb + 1 / 2 + 7 * Esc N with hC
    set D := 3 * Esc N with hD
    refine integrableOn_of_poly_exp (A := 2 * C ^ 2 * ‖cL‖ ^ 2) (B := 2 * D ^ 2 * ‖cL‖ ^ 2)
      (by positivity) (by positivity) (hm2 _) (fun t ht => ?_)
    set u := t - Y with hu
    have hu0 : 0 ≤ u := by rw [hu]; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, mul_pow]
    have hx := xx_bounds_hot hc hY0 hYZ (le_of_lt ht)
    have hR := (idealSol_hot_bounds hsupp hs hY0 (le_of_lt ht)).1
    have hR2 : ‖R t‖ ^ 2 ≤ ‖cL‖ ^ 2 * Real.exp (-(2 * u / 3)) := by
      rw [← exp_third_sq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hR 2
    have hxx : 1 + N.xx t ^ 2 ≤ 7 + 3 * u ^ 2 := by
      have h1 : N.xx t ^ 2 ≤ (2 + u) ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
      nlinarith [sq_nonneg (u - 1)]
    have hWq : ‖N.W t - (innerQ t : ℂ)‖ ≤ C + D * u ^ 2 := by
      have h := norm_W_sub_q_le N t
      have h2 := abs_q_sub_le N hqb t
      have h3 : (1 + N.xx t ^ 2) * Esc N ≤ (7 + 3 * u ^ 2) * Esc N :=
        mul_le_mul_of_nonneg_right hxx hE0
      rw [hC, hD]; nlinarith
    have hWq2 : ‖N.W t - (innerQ t : ℂ)‖ ^ 2 ≤ 2 * C ^ 2 + 2 * D ^ 2 * u ^ 4 := by
      have h0 : 0 ≤ C + D * u ^ 2 := by positivity
      have := pow_le_pow_left₀ (norm_nonneg _) hWq 2
      nlinarith [sq_nonneg (C - D * u ^ 2)]
    have hE := Real.exp_pos (-(2 * u / 3))
    calc ‖N.W t - (innerQ t : ℂ)‖ ^ 2 * ‖R t‖ ^ 2 ≤ (2 * C ^ 2 + 2 * D ^ 2 * u ^ 4) *
          (‖cL‖ ^ 2 * Real.exp (-(2 * u / 3))) :=
          mul_le_mul hWq2 hR2 (by positivity) (by positivity)
      _ = (2 * C ^ 2 * ‖cL‖ ^ 2 + 2 * D ^ 2 * ‖cL‖ ^ 2 * u ^ 4) *
          Real.exp (-(2 * u / 3)) := by ring
  rw [← Ioc_union_Ioi_eq_Ioi hZY]
  exact h1.union h2

/-- A continuous source supported in `[−Z, Y]` lies in `L²`. -/
lemma source_memLp (hs : Continuous s) (hsupp : ∀ t, t ∉ Icc (-Z) Y → s t = 0) :
    MemLp s 2 (N.robin Z).μ₁ := by
  have hcs : HasCompactSupport s := HasCompactSupport.intro (isCompact_Icc (a := -Z) (b := Y))
    (fun t ht => hsupp t ht)
  exact (hs.memLp_of_hasCompactSupport hcs).restrict _

/-- **The exact Green identity for `R₀s`**: for `η ≥ −Z`,
`R₀s(η) − G_zs(η) = ∫G_z(η, t)(W − q)(t)R₀s(t)dt + (θ_c − θ₀)R₀s(−Z)G_z(η, −Z)`. -/
theorem idealSol_green_identity (hc : N.Cut Z) (hqb : ∀ t, N.q t ≤ Qb) (hY0 : 0 ≤ Y)
    (hYZ : Y ≤ Z) (hs : Continuous s) (hsupp : ∀ t, t ∉ Icc (-Z) Y → s t = 0) {η : ℝ}
    (hη : -Z ≤ η) :
    idealSol s (-Z) Y η - ∫ t in Ioi (-Z), N.green Z η t * s t =
      (∫ t in Ioi (-Z), N.green Z η t * ((N.W t - (innerQ t : ℂ)) * idealSol s (-Z) Y t)) +
        (N.θc - (theta0 Z : ℂ)) * idealSol s (-Z) Y (-Z) * N.green Z η (-Z) := by
  have hZ := hc.Z_pos
  have hZY : -Z ≤ Y := by linarith
  set R := idealSol s (-Z) Y with hRd
  set D := idealSolD s (-Z) Y with hDd
  have hRc : Continuous R := continuous_idealSol hs
  have hDc : Continuous D := continuous_idealSolD hs
  have hqc : Continuous fun t => (innerQ t : ℂ) := Complex.continuous_ofReal.comp continuous_innerQ
  refine native_green_solution N (R := R) (DR := D) (Wc := fun t => (innerQ t : ℂ)) (s := s)
    (θ' := (theta0 Z : ℂ)) (idealSol_memLp_μ₂ hc hqb hY0 hYZ hs hsupp)
    (idealSolD_memLp hc hY0 hs hsupp) ?_ ?_ ?_ ?_ (source_memLp hs hsupp)
    (potential_idealSol_memLp hc hqb hY0 hYZ hs hsupp) hη
  · intro t ht
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_idealSol (A := -Z) (B := Y) hs x) (hDc.intervalIntegrable (-Z) t)
    rw [h]; ring
  · intro t ht
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_idealSolD (A := -Z) (B := Y) hs x)
      (((hqc.mul hRc).sub hs).intervalIntegrable (-Z) t)
    rw [h]; ring
  · intro t ht
    exact ((hqc.mul hRc).sub hs).intervalIntegrable (-Z) t
  · obtain ⟨h1, h2⟩ := idealSol_left hsupp (η := -Z) le_rfl hZY hs
    show idealSolD s (-Z) Y (-Z) = (theta0 Z : ℂ) * idealSol s (-Z) Y (-Z)
    rw [h1, h2]
    have hu : ((uMinus (-Z) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (uMinus_pos (-Z)).ne'
    unfold theta0
    push_cast
    field_simp

end Ideal

/-! ### The row integral of the native kernel -/

/-- The constant of `native_L1`. -/
noncomputable def CL1 (N : Native) : ℝ := N.Ctr * (360 + 900 / N.γ + 9 * 10 ^ 6 / N.γ ^ 2)

/-- `|G_z(t, η)| ≤ e|𝔑_z(t, η)|` for `t ≥ −Z`, `η ∈ [−Z, Z]` (the common weight costs at most
`e^{2aZ/P} ≤ e`). -/
lemma green_le_frak (hc : N.Cut Z) (haZ : 2 * N.a * Z ≤ N.P) {t η : ℝ} (ht : -Z ≤ t)
    (hη : -Z ≤ η) (hηZ : η ≤ Z) : ‖N.green Z t η‖ ≤ Real.exp 1 * ‖N.frak Z t η‖ := by
  rw [norm_frak, ← mul_assoc, ← Real.exp_add]
  have hZ := hc.Z_pos
  have hP := N.hP
  have hb0 : 0 ≤ N.b₀ := by
    have := N.ν_pos; have := N.hν2; have := N.ha
    unfold Native.b₀; apply div_nonneg _ (by positivity); nlinarith
  have hx0 := hc.xx_nonneg (le_refl (-Z))
  have hxt : N.xx (-Z) ≤ N.xx t := N.xx_mono ht
  have hηH : η ≤ N.H := hηZ.trans hc.ZH
  have hg := gauge_le hc hη hηH (le_refl (-Z)) ((neg_le_self (by linarith)).trans hc.ZH)
  have h1 : N.b₀ * (N.xx η ^ 2 - N.xx t ^ 2) ≤ N.b₀ * (N.xx η ^ 2 - N.xx (-Z) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hb0; nlinarith
  have h2 : N.a / N.P * max (η - -Z) 0 ≤ 1 := by
    rw [max_eq_left (by linarith)]
    rw [div_mul_eq_mul_div, div_le_one hP]
    have := N.ha; nlinarith
  have h3 : 0 ≤ 1 + N.b₀ * (N.xx t ^ 2 - N.xx η ^ 2) := by nlinarith
  have h4 : 1 ≤ Real.exp (1 + N.b₀ * (N.xx t ^ 2 - N.xx η ^ 2)) := Real.one_le_exp h3
  have := norm_nonneg (N.green Z t η)
  nlinarith

/-- **The row integral**: `∫_{−Z}^∞(1 + x(t)²)|G_z(t, η)|dt ≤ e·C_L1·Z²` for `η ∈ [−Z, Z]`. -/
theorem native_row_L1 (hc : N.Cut Z) (haP : 4 * N.a ≤ N.γ * N.P) (haZ : 2 * N.a * Z ≤ N.P)
    {η : ℝ} (hη : -Z ≤ η) (hηZ : η ≤ Z) :
    IntegrableOn (fun t => (1 + N.xx t ^ 2) * ‖N.green Z t η‖) (Ioi (-Z)) ∧
      ∫ t in Ioi (-Z), (1 + N.xx t ^ 2) * ‖N.green Z t η‖ ≤ Real.exp 1 * CL1 N * Z ^ 2 := by
  obtain ⟨hi, hb⟩ := native_L1 hc haP haZ hη hηZ
  have hcont : ContinuousOn (fun t => (1 + N.xx t ^ 2) * ‖N.green Z t η‖) (Ioi (-Z)) :=
    ((continuous_const.add ((continuous_xx N).pow 2)).continuousOn.mul
      (continuousOn_green η).norm).mono Ioi_subset_Ici_self
  have hmeas := hcont.aestronglyMeasurable (μ := volume) measurableSet_Ioi
  have hpt : ∀ t ∈ Ioi (-Z), (1 + N.xx t ^ 2) * ‖N.green Z t η‖ ≤
      Real.exp 1 * ((1 + N.xx t ^ 2) * ‖N.frak Z t η‖) := by
    intro t ht
    have h := green_le_frak hc haZ (le_of_lt ht) hη hηZ
    have h1 : 0 ≤ 1 + N.xx t ^ 2 := by positivity
    calc (1 + N.xx t ^ 2) * ‖N.green Z t η‖ ≤ (1 + N.xx t ^ 2) * (Real.exp 1 * ‖N.frak Z t η‖) :=
          mul_le_mul_of_nonneg_left h h1
      _ = _ := by ring
  have hint : IntegrableOn (fun t => (1 + N.xx t ^ 2) * ‖N.green Z t η‖) (Ioi (-Z)) := by
    refine Integrable.mono' (hi.const_mul (Real.exp 1)) hmeas
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt t ht
  refine ⟨hint, ?_⟩
  calc ∫ t in Ioi (-Z), (1 + N.xx t ^ 2) * ‖N.green Z t η‖
      ≤ ∫ t in Ioi (-Z), Real.exp 1 * ((1 + N.xx t ^ 2) * ‖N.frak Z t η‖) :=
        setIntegral_mono_on hint (hi.const_mul (Real.exp 1)) measurableSet_Ioi hpt
    _ = Real.exp 1 * ∫ t in Ioi (-Z), (1 + N.xx t ^ 2) * ‖N.frak Z t η‖ := integral_const_mul _ _
    _ ≤ Real.exp 1 * (CL1 N * Z ^ 2) := mul_le_mul_of_nonneg_left hb (Real.exp_pos 1).le
    _ = Real.exp 1 * CL1 N * Z ^ 2 := by unfold CL1; ring

/-! ### The comparison -/

/-- **The native fuel comparison in the sector** (`sectorcoupledv4:reduction`, the bound on
`G_z − R₀`; solution form): for a continuous source `s` supported in `[−Z, Y]`, `0 ≤ Y ≤ Z`, and
every `η ∈ [−Z, Z]`,
`|R₀s(η) − G_zs(η)| ≤ |θ_c − θ₀|·3(1 + Z)S₁·12C_trZ
  + e·C_L1Z²·3S₁[(δ/2 + E_sc)(1 + Z) + (Q_b + 1/2 + E_sc)e^{−(Z−Y)/3}]`,
`S₁ = ∫_{−Z}^Y(1 + |t|)|s(t)|dt`. -/
theorem sector_fuel_compare (hc : N.Cut Z) (haP : 4 * N.a ≤ N.γ * N.P)
    (haZ : 2 * N.a * Z ≤ N.P) {Qb δ : ℝ} (hqb : ∀ t, N.q t ≤ Qb)
    (hδ : ∀ t ∈ Icc (-Z) Z, |N.q t - innerQ t| ≤ δ * innerQ t)
    {Y : ℝ} (hY0 : 0 ≤ Y) (hYZ : Y ≤ Z) {s : ℝ → ℂ} (hs : Continuous s)
    (hsupp : ∀ t, t ∉ Icc (-Z) Y → s t = 0) {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    ‖idealSol s (-Z) Y η - ∫ t in Ioi (-Z), N.green Z η t * s t‖ ≤
      ‖N.θc - (theta0 Z : ℂ)‖ * (3 * (1 + Z) * ∫ t in (-Z)..Y, (1 + |t|) * ‖s t‖) *
          (12 * N.Ctr * Z) +
        Real.exp 1 * CL1 N * Z ^ 2 * (3 * (∫ t in (-Z)..Y, (1 + |t|) * ‖s t‖) *
          ((δ / 2 + Esc N) * (1 + Z) + (Qb + 1 / 2 + Esc N) * Real.exp (-((Z - Y) / 3)))) := by
  have hZ := hc.Z_pos
  have hZY : -Z ≤ Y := by linarith
  set R := idealSol s (-Z) Y with hRd
  set S₁ := ∫ t in (-Z)..Y, (1 + |t|) * ‖s t‖ with hS₁
  have hS₁0 : 0 ≤ S₁ := intervalIntegral.integral_nonneg hZY fun t _ => by positivity
  have hqb0 : 0 ≤ Qb := (N.hq0 0).trans (hqb 0)
  have hE0 := Esc_nonneg N
  -- `δ ≥ 0`
  have hδ0 : 0 ≤ δ := by
    have h := hδ 0 ⟨by linarith, by linarith⟩
    have h0 : 0 ≤ δ * innerQ 0 := (abs_nonneg _).trans h
    exact (mul_nonneg_iff_of_pos_right (innerQ_pos 0)).mp h0
  -- the identity
  rw [idealSol_green_identity hc hqb hY0 hYZ hs hsupp hη.1]
  -- the Robin term
  have hB : ‖(N.θc - (theta0 Z : ℂ)) * R (-Z) * N.green Z η (-Z)‖ ≤
      ‖N.θc - (theta0 Z : ℂ)‖ * (3 * (1 + Z) * S₁) * (12 * N.Ctr * Z) := by
    rw [norm_mul, norm_mul]
    have hR : ‖R (-Z)‖ ≤ 3 * (1 + Z) * S₁ := by
      have h := norm_idealSol_le hsupp hZY hs (-Z)
      rwa [abs_neg, abs_of_pos (by linarith : (0 : ℝ) < Z)] at h
    have hG : ‖N.green Z η (-Z)‖ ≤ 12 * N.Ctr * Z := by
      have hZH : -Z ≤ N.H := by linarith [hc.ZH]
      have h := native_core hc hη.1 (hη.2.trans hc.ZH) le_rfl hZH
      have hl1 := hc.ell_le hη.1
      have hl2 := hc.ell_le (le_refl (-Z))
      have hl1' := one_le_ell0 N.h η
      have hl2' := one_le_ell0 N.h (-Z)
      have hs2 : √(ell0 N.h η * ell0 N.h (-Z)) ≤ 2 * Z := by
        have h2Z : √((2 * Z) ^ 2) = 2 * Z := Real.sqrt_sq (by linarith)
        calc √(ell0 N.h η * ell0 N.h (-Z)) ≤ √((2 * Z) ^ 2) := by
              apply Real.sqrt_le_sqrt; nlinarith
          _ = 2 * Z := h2Z
      have hC := N.Ctr_pos
      nlinarith
    have h0 := norm_nonneg (N.θc - (theta0 Z : ℂ))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hR h0) hG (norm_nonneg _) (by positivity)
  -- the potential term
  set M := 3 * S₁ * ((δ / 2 + Esc N) * (1 + Z) + (Qb + 1 / 2 + Esc N) *
    Real.exp (-((Z - Y) / 3))) with hM
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨hrowI, hrowB⟩ := native_row_L1 hc haP haZ hη.1 hη.2
  have hpt : ∀ t ∈ Ioi (-Z), ‖N.green Z η t * ((N.W t - (innerQ t : ℂ)) * R t)‖ ≤
      M * ((1 + N.xx t ^ 2) * ‖N.green Z t η‖) := by
    intro t ht
    rw [N.native_green_symm Z hη.1 (le_of_lt ht), norm_mul, norm_mul]
    have hG0 := norm_nonneg (N.green Z t η)
    -- `|W − q||R| ≤ (1 + x²)M`
    have hkey : ‖N.W t - (innerQ t : ℂ)‖ * ‖R t‖ ≤ (1 + N.xx t ^ 2) * M := by
      have hW := norm_W_sub_q_le N t
      have hx2 : 0 ≤ N.xx t ^ 2 := sq_nonneg _
      rcases le_or_gt t Z with htZ | htZ
      · -- on the comparison interval
        have hq := hδ t ⟨le_of_lt ht, htZ⟩
        have hq' : |N.q t - innerQ t| ≤ δ / 2 := by
          have := innerQ_le_half t
          nlinarith
        have hW' : ‖N.W t - (innerQ t : ℂ)‖ ≤ (1 + N.xx t ^ 2) * (δ / 2 + Esc N) := by
          nlinarith
        have hR : ‖R t‖ ≤ 3 * (1 + Z) * S₁ := by
          have h := norm_idealSol_le hsupp hZY hs t
          have habs : |t| ≤ Z := abs_le.mpr ⟨le_of_lt ht, htZ⟩
          have : 3 * (1 + |t|) * S₁ ≤ 3 * (1 + Z) * S₁ :=
            mul_le_mul_of_nonneg_right (by linarith) hS₁0
          linarith
        have hT : 0 ≤ (Qb + 1 / 2 + Esc N) * Real.exp (-((Z - Y) / 3)) := by positivity
        calc ‖N.W t - (innerQ t : ℂ)‖ * ‖R t‖
            ≤ (1 + N.xx t ^ 2) * (δ / 2 + Esc N) * (3 * (1 + Z) * S₁) :=
              mul_le_mul hW' hR (norm_nonneg _) (by positivity)
          _ ≤ (1 + N.xx t ^ 2) * M := by
              rw [hM]
              have h1 : 0 ≤ 1 + N.xx t ^ 2 := by positivity
              have h2 : 0 ≤ 3 * S₁ * ((Qb + 1 / 2 + Esc N) * Real.exp (-((Z - Y) / 3))) :=
                by positivity
              nlinarith
      · -- beyond the comparison interval: the decay of `R₀s`
        have hq := abs_q_sub_le N hqb t
        have hW' : ‖N.W t - (innerQ t : ℂ)‖ ≤ (1 + N.xx t ^ 2) * (Qb + 1 / 2 + Esc N) := by
          nlinarith
        have hS0 : ∫ r in (-Z)..Y, ‖s r‖ ≤ S₁ := by
          refine intervalIntegral.integral_mono_on hZY (hs.norm.intervalIntegrable _ _)
            ((continuous_const.add continuous_abs).mul hs.norm |>.intervalIntegrable _ _)
            fun r _ => ?_
          have := abs_nonneg r; have := norm_nonneg (s r); nlinarith
        have hR : ‖R t‖ ≤ 3 * Real.exp (-((Z - Y) / 3)) * S₁ := by
          have h := idealSol_decay hsupp hZY hs hY0 (hYZ.trans (le_of_lt htZ))
          have hE : Real.exp (-((t - Y) / 3)) ≤ Real.exp (-((Z - Y) / 3)) :=
            Real.exp_le_exp.mpr (by linarith)
          have hI0 : 0 ≤ ∫ r in (-Z)..Y, ‖s r‖ :=
            intervalIntegral.integral_nonneg hZY fun r _ => norm_nonneg _
          calc ‖R t‖ ≤ 3 * Real.exp (-((t - Y) / 3)) * ∫ r in (-Z)..Y, ‖s r‖ := h
            _ ≤ 3 * Real.exp (-((Z - Y) / 3)) * S₁ :=
                mul_le_mul (by linarith) hS0 hI0 (by positivity)
        have hJ : 0 ≤ (δ / 2 + Esc N) * (1 + Z) := by positivity
        calc ‖N.W t - (innerQ t : ℂ)‖ * ‖R t‖
            ≤ (1 + N.xx t ^ 2) * (Qb + 1 / 2 + Esc N) *
                (3 * Real.exp (-((Z - Y) / 3)) * S₁) :=
              mul_le_mul hW' hR (norm_nonneg _) (by positivity)
          _ ≤ (1 + N.xx t ^ 2) * M := by
              rw [hM]
              have h1 : 0 ≤ 1 + N.xx t ^ 2 := by positivity
              have h2 : 0 ≤ 3 * S₁ * ((δ / 2 + Esc N) * (1 + Z)) := by positivity
              nlinarith
    calc ‖N.green Z t η‖ * (‖N.W t - (innerQ t : ℂ)‖ * ‖R t‖)
        ≤ ‖N.green Z t η‖ * ((1 + N.xx t ^ 2) * M) := mul_le_mul_of_nonneg_left hkey hG0
      _ = M * ((1 + N.xx t ^ 2) * ‖N.green Z t η‖) := by ring
  have hI : ‖∫ t in Ioi (-Z), N.green Z η t * ((N.W t - (innerQ t : ℂ)) * R t)‖ ≤
      Real.exp 1 * CL1 N * Z ^ 2 * M := by
    have hg : Integrable (fun t => M * ((1 + N.xx t ^ 2) * ‖N.green Z t η‖))
        (volume.restrict (Ioi (-Z))) := hrowI.const_mul M
    calc ‖∫ t in Ioi (-Z), N.green Z η t * ((N.W t - (innerQ t : ℂ)) * R t)‖
        ≤ ∫ t in Ioi (-Z), M * ((1 + N.xx t ^ 2) * ‖N.green Z t η‖) :=
          norm_integral_le_of_norm_le hg ((ae_restrict_iff' measurableSet_Ioi).mpr
            (ae_of_all _ hpt))
      _ = M * ∫ t in Ioi (-Z), (1 + N.xx t ^ 2) * ‖N.green Z t η‖ := integral_const_mul _ _
      _ ≤ M * (Real.exp 1 * CL1 N * Z ^ 2) := mul_le_mul_of_nonneg_left hrowB hM0
      _ = Real.exp 1 * CL1 N * Z ^ 2 * M := by ring
  calc ‖(∫ t in Ioi (-Z), N.green Z η t * ((N.W t - (innerQ t : ℂ)) * R t)) +
        (N.θc - (theta0 Z : ℂ)) * R (-Z) * N.green Z η (-Z)‖
      ≤ ‖∫ t in Ioi (-Z), N.green Z η t * ((N.W t - (innerQ t : ℂ)) * R t)‖ +
        ‖(N.θc - (theta0 Z : ℂ)) * R (-Z) * N.green Z η (-Z)‖ := norm_add_le _ _
    _ ≤ Real.exp 1 * CL1 N * Z ^ 2 * M +
        ‖N.θc - (theta0 Z : ℂ)‖ * (3 * (1 + Z) * S₁) * (12 * N.Ctr * Z) := add_le_add hI hB
    _ = _ := by rw [hM]; ring

end ThermoBlowup.GreenIdent
