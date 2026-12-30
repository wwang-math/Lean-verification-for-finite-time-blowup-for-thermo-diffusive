/-
# Task P (round 5), M2 part 3: the fuel comparison for the actual profile

The native fuel comparison of the proof of `sectorcoupledv4:reduction` (`sector_fuel_compare`,
`sector_fuel_solution`) was stated with a *relative* profile error `|q_β − q| ≤ δq` on the
comparison interval `[−Z, Z]`. The profile facts of the actual profile (`DirectHyp.hH2`) give an
*absolute* error `|E(x(η))/(νP²) − q(η)| ≤ C_qa⁶(1 + |η|)/P`, and `q` is exponentially small on
the cold part of `[−Z, Z]`, so the relative form is not available there; the proofs only use
`|q_β − q| ≤ δ/2`, and the variants `sector_fuel_compare_abs`, `sector_fuel_solution_abs` take
the absolute form. For the actual profile (`ActualGreen`, `Z = 100 log P`) this gives
(`actual_fuel_compare`)

  `|R₀s(η) − G_zs(η)| ≤ (37κ + e^{−Z/2})·3(1 + Z)S₁·12·1606Z
      + e·C_L1Z²·3S₁[(δ_P + E_sc)(1 + Z) + (1 + E_sc)e^{−(Z−Y)/3}]`,

`κ = √|z|/P`, `δ_P = C_qa⁶(1 + Z)/P`, and its weighted form (`actual_fuel_weighted`): for
`s = wg`, pointwise on `J`, `|w(η)|·|R₀s(η) − G_zs(η)| ≤ A|w(η)|‖(1 + |t|)w‖_{L²(−Z,Y)}‖g‖_{L²(−Z,Y)}`;
squaring and integrating over `J` gives the paper's `‖w(G_z − R₀)w‖ ≤ C(δ + κ√Z + κ²Z³ + P^{−10})`-type
bound (the integrated operator-norm statement itself is not stated here).
-/
import ThermoBlowup.SectorRed2
import ThermoBlowup.GreenIdent6

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.SectorRed

open SectorGreen SectorGreen.Robin SectorGreen.Native CutIdent AgmonScalar SectorFrame GreenIdent

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### The comparison with an absolute profile error -/

/-- **The native fuel comparison with an absolute profile error** (`sector_fuel_compare` with
`|q_β − q| ≤ δ` on `[−Z, Z]` in place of the relative `|q_β − q| ≤ δq`; the proof is the same,
it only uses `|q_β − q| ≤ δ` there): for a continuous source `s` supported in `[−Z, Y]` and
`η ∈ [−Z, Z]`,
`|R₀s(η) − G_zs(η)| ≤ |θ_c − θ₀|·3(1 + Z)S₁·12C_trZ
  + e·C_L1Z²·3S₁[(δ + E_sc)(1 + Z) + (Q_b + 1/2 + E_sc)e^{−(Z−Y)/3}]`. -/
theorem sector_fuel_compare_abs {N : Native} {Z : ℝ} (hc : N.Cut Z) (haP : 4 * N.a ≤ N.γ * N.P)
    (haZ : 2 * N.a * Z ≤ N.P) {Qb δ : ℝ} (hqb : ∀ t, N.q t ≤ Qb)
    (hδ : ∀ t ∈ Icc (-Z) Z, |N.q t - innerQ t| ≤ δ)
    {Y : ℝ} (hY0 : 0 ≤ Y) (hYZ : Y ≤ Z) {s : ℝ → ℂ} (hs : Continuous s)
    (hsupp : ∀ t, t ∉ Icc (-Z) Y → s t = 0) {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    ‖idealSol s (-Z) Y η - ∫ t in Ioi (-Z), N.green Z η t * s t‖ ≤
      ‖N.θc - (theta0 Z : ℂ)‖ * (3 * (1 + Z) * ∫ t in (-Z)..Y, (1 + |t|) * ‖s t‖) *
          (12 * N.Ctr * Z) +
        Real.exp 1 * CL1 N * Z ^ 2 * (3 * (∫ t in (-Z)..Y, (1 + |t|) * ‖s t‖) *
          ((δ + Esc N) * (1 + Z) + (Qb + 1 / 2 + Esc N) * Real.exp (-((Z - Y) / 3)))) := by
  have hZ := hc.Z_pos
  have hZY : -Z ≤ Y := by linarith
  set R := idealSol s (-Z) Y with hRd
  set S₁ := ∫ t in (-Z)..Y, (1 + |t|) * ‖s t‖ with hS₁
  have hS₁0 : 0 ≤ S₁ := intervalIntegral.integral_nonneg hZY fun t _ => by positivity
  have hqb0 : 0 ≤ Qb := (N.hq0 0).trans (hqb 0)
  have hE0 := Esc_nonneg N
  -- `δ ≥ 0`
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ 0 ⟨by linarith, by linarith⟩)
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
  set M := 3 * S₁ * ((δ + Esc N) * (1 + Z) + (Qb + 1 / 2 + Esc N) *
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
        have hq' : |N.q t - innerQ t| ≤ δ := hδ t ⟨le_of_lt ht, htZ⟩
        have hW' : ‖N.W t - (innerQ t : ℂ)‖ ≤ (1 + N.xx t ^ 2) * (δ + Esc N) := by
          nlinarith
        have hR : ‖R t‖ ≤ 3 * (1 + Z) * S₁ := by
          have h := norm_idealSol_le hsupp hZY hs t
          have habs : |t| ≤ Z := abs_le.mpr ⟨le_of_lt ht, htZ⟩
          have : 3 * (1 + |t|) * S₁ ≤ 3 * (1 + Z) * S₁ :=
            mul_le_mul_of_nonneg_right (by linarith) hS₁0
          linarith
        have hT : 0 ≤ (Qb + 1 / 2 + Esc N) * Real.exp (-((Z - Y) / 3)) := by positivity
        calc ‖N.W t - (innerQ t : ℂ)‖ * ‖R t‖
            ≤ (1 + N.xx t ^ 2) * (δ + Esc N) * (3 * (1 + Z) * S₁) :=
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
        have hJ : 0 ≤ (δ + Esc N) * (1 + Z) := by positivity
        calc ‖N.W t - (innerQ t : ℂ)‖ * ‖R t‖
            ≤ (1 + N.xx t ^ 2) * (Qb + 1 / 2 + Esc N) *
                (3 * Real.exp (-((Z - Y) / 3)) * S₁) :=
              mul_le_mul hW' hR (norm_nonneg _) (by positivity)
          _ ≤ (1 + N.xx t ^ 2) * M := by
              rw [hM]
              have h1 : 0 ≤ 1 + N.xx t ^ 2 := by positivity
              have h2 : 0 ≤ 3 * S₁ * ((δ + Esc N) * (1 + Z)) := by positivity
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


/-- **The actual sector fuel solution against `R₀`, absolute profile error**
(`sector_fuel_solution` with `|q_β − q| ≤ δ` on `[−Z, Z]`). -/
theorem sector_fuel_solution_abs (N : Native) {Z : ℝ} (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)
    (hNa : N.a = a) (hNν : N.ν = ν)
    (hq : ∀ η, -Z ≤ η → N.q η = (N.μ - V (N.xx η)) / (ν * N.P ^ 2))
    (hc : N.Cut Z) (haP : 4 * N.a ≤ N.γ * N.P) (haZ : 2 * N.a * Z ≤ N.P)
    {Qb δ : ℝ} (hqb : ∀ t, N.q t ≤ Qb)
    (hδ : ∀ t ∈ Icc (-Z) Z, |N.q t - innerQ t| ≤ δ)
    {Y : ℝ} (hY0 : 0 ≤ Y) (hYZ : Y ≤ Z)
    (u : ouDomain ha) {g : 𝓗} {G₀ : ℝ → ℂ}
    (heq : N.z • (u : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK u = g)
    (hG : (g : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) (hG₀c : Continuous G₀)
    (hG₀s : ∀ x, x ∉ Icc (N.xx (-Z)) (N.xx Y) → G₀ x = 0)
    {gc gc1 gc2 : ℝ → ℂ} (hgc : ∀ x, HasDerivAt gc (gc1 x) x)
    (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
    (hode : ∀ x ∈ Icc 0 (N.xx (-Z)), (ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
      ((N.μ - V x : ℝ) : ℂ) * gc x = (N.z - ((a + N.μ : ℝ) : ℂ)) * gc x)
    (hneu : gc1 0 = 0) (hgb : gc (N.xx (-Z)) ≠ 0)
    (hθ : N.θc = (gc1 (N.xx (-Z)) / gc (N.xx (-Z)) +
      ((a * N.xx (-Z) / (2 * ν) : ℝ) : ℂ)) / N.P)
    {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    ‖idealSol (fEta a ν N G₀) (-Z) Y η - wEta ha ν N (u : 𝓗) η‖ ≤
      ‖N.θc - (theta0 Z : ℂ)‖ * (3 * (1 + Z) * ∫ t in (-Z)..Y, (1 + |t|) * ‖fEta a ν N G₀ t‖) *
          (12 * N.Ctr * Z) +
        Real.exp 1 * CL1 N * Z ^ 2 * (3 * (∫ t in (-Z)..Y, (1 + |t|) * ‖fEta a ν N G₀ t‖) *
          ((δ + Esc N) * (1 + Z) + (Qb + 1 / 2 + Esc N) * Real.exp (-((Z - Y) / 3)))) := by
  have hb : 0 ≤ N.xx (-Z) := hc.xx_nonneg le_rfl
  -- the source vanishes at the cut
  have hsupp : ∀ t, t ≤ N.xx (-Z) → G₀ t = 0 := by
    have hclosed : IsClosed {x | G₀ x = 0} := isClosed_eq hG₀c continuous_const
    have hsub : Iio (N.xx (-Z)) ⊆ {x | G₀ x = 0} := fun x hx =>
      hG₀s x (fun h => absurd h.1 (not_le.mpr hx))
    intro t ht
    rcases lt_or_eq_of_le ht with h | h
    · exact hsub h
    · have hcl : N.xx (-Z) ∈ closure (Iio (N.xx (-Z))) := by
        rw [closure_Iio]; exact mem_Iic.mpr le_rfl
      rw [h]; exact hclosed.closure_subset_iff.mpr hsub hcl
  have hG₀m : Measurable G₀ := hG₀c.measurable
  -- `w = G_z f`
  obtain ⟨p, hpV, hrep, hweak⟩ := scalar_robin N ha hν1 hν2 V hV hK0 hK hNa hNν hq hb u heq hG
    hG₀m hsupp hgc hgc1 hode hneu hgb hθ
  have hkr := kernel_rep (N.prob Z) hweak (y := η) hη.1 hpV
  have hw : wEta ha ν N (u : 𝓗) η = ∫ t in Ioi (-Z), N.green Z η t * fEta a ν N G₀ t := by
    rw [← hrep η hη.1, hkr]; rfl
  rw [hw]
  obtain ⟨hfc, hfs⟩ := fEta_facts (a := a) (ν := ν) N hG₀c hG₀s
  exact sector_fuel_compare_abs hc haP haZ hqb hδ hY0 hYZ hfc hfs hη


/-! ### The actual profile -/

lemma CL1_of_ch {N : Native} (h : N.ch = 1 / 400) : CL1 N = CL1act := by
  unfold CL1 CL1act; rw [Ctr_of_ch h, γ_of_ch h]; norm_num

section Actual

variable {ν μ P c₀ Cq : ℝ} {E F f f' : ℝ → ℝ}

/-- **The absolute profile error of the actual profile** on the comparison interval
`J = [−Z, Z]`, `Z = 100 log P`: `|q_β − q| ≤ C_qa⁶(1 + Z)/P` (`hH2`). -/
lemma actual_q_close (h : DirectHyp a ν μ P c₀ Cq E F f f') (hc₀ : |c₀| ≤ 2)
    {D : ScalarData a} {σ : ℝ} {z : ℂ} {N : Native} (hG : ActualGreen a ν μ P c₀ E D σ z N) :
    ∀ t ∈ Icc (-(100 * Real.log P)) (100 * Real.log P),
      |N.q t - innerQ t| ≤ Cq * a ^ 6 / P * (1 + 100 * Real.log P) := by
  intro t ht
  have hP0 := P_pos h
  obtain ⟨hP8, hlog, -, -⟩ := scale_facts h
  have ha := h.ha
  obtain ⟨hw1, -, -, hw4⟩ := window_facts hP8 hlog (by linarith) hc₀
  have habs : |t| ≤ 100 * Real.log P := abs_le.mpr ht
  have hx0 : 0 ≤ 1 + (t - c₀) / P := by
    have : -(1 / 4 : ℝ) ≤ (t - c₀) / P := by
      rw [le_div_iff₀ hP0]
      have := le_abs_self c₀
      linarith [ht.1]
    linarith
  have h2 := h.hH2 t habs
  rw [hG.hq t, max_eq_left hx0]
  have h3 : |E (1 + (t - c₀) / P) / (ν * P ^ 2) - innerQ t| ≤ Cq * a ^ 6 / P * (1 + |t|) := by
    have := abs_nonneg (f (1 + (t - c₀) / P) - innerTheta t)
    linarith
  have hC0 : 0 ≤ Cq * a ^ 6 / P := by
    have h0 := h.hH2 0 (by rw [abs_zero]; linarith)
    have := abs_nonneg (E (1 + (0 - c₀) / P) / (ν * P ^ 2) - innerQ 0)
    have := abs_nonneg (f (1 + (0 - c₀) / P) - innerTheta 0)
    rw [abs_zero, add_zero, mul_one] at h0
    linarith
  calc |E (1 + (t - c₀) / P) / (ν * P ^ 2) - innerQ t| ≤ Cq * a ^ 6 / P * (1 + |t|) := h3
    _ ≤ Cq * a ^ 6 / P * (1 + 100 * Real.log P) :=
      mul_le_mul_of_nonneg_left (by linarith) hC0

/-- **The native fuel comparison for the actual profile** (`sectorcoupledv4:reduction`, the
bound on `G_z − R₀` with the actual data): for `N` with `ActualGreen`, `Z = 100 log P`, a
continuous source `s` supported in `[−Z, Y]` (`0 ≤ Y ≤ Z`) and every `η ∈ [−Z, Z]`,
`|R₀s(η) − G_zs(η)| ≤ (37κ + e^{−Z/2})·3(1 + Z)S₁·(12·1606Z)
  + e·C_L1Z²·3S₁[(δ_P + E_sc)(1 + Z) + (1 + E_sc)e^{−(Z−Y)/3}]`,
`κ = √|z|/P`, `δ_P = C_qa⁶(1 + Z)/P`, `S₁ = ∫_{−Z}^Y(1 + |t|)|s|`. -/
theorem actual_fuel_compare (h : DirectHyp a ν μ P c₀ Cq E F f f') (hc₀ : |c₀| ≤ 2)
    {D : ScalarData a} {σ : ℝ} {z : ℂ} {N : Native} (hG : ActualGreen a ν μ P c₀ E D σ z N)
    {Y : ℝ} (hY0 : 0 ≤ Y) (hYZ : Y ≤ 100 * Real.log P) {s : ℝ → ℂ} (hs : Continuous s)
    (hsupp : ∀ t, t ∉ Icc (-(100 * Real.log P)) Y → s t = 0)
    {η : ℝ} (hη : η ∈ Icc (-(100 * Real.log P)) (100 * Real.log P)) :
    ‖idealSol s (-(100 * Real.log P)) Y η -
        ∫ t in Ioi (-(100 * Real.log P)), N.green (100 * Real.log P) η t * s t‖ ≤
      (37 * (√‖z‖ / P) + Real.exp (-(100 * Real.log P / 2))) *
          (3 * (1 + 100 * Real.log P) *
            ∫ t in (-(100 * Real.log P))..Y, (1 + |t|) * ‖s t‖) *
          (12 * 1606 * (100 * Real.log P)) +
        Real.exp 1 * CL1act * (100 * Real.log P) ^ 2 *
          (3 * (∫ t in (-(100 * Real.log P))..Y, (1 + |t|) * ‖s t‖) *
            ((Cq * a ^ 6 / P * (1 + 100 * Real.log P) + Esc N) * (1 + 100 * Real.log P) +
              (1 / 2 + 1 / 2 + Esc N) * Real.exp (-((100 * Real.log P - Y) / 3)))) := by
  have ha := h.ha
  obtain ⟨hcut, haZ, haP, -⟩ := act_cut h hc₀ hG.hP hG.hc₀ hG.ha hG.hh hG.hch
  have hZ0 : 0 ≤ 100 * Real.log P := by linarith [hcut.Z_pos]
  have hqb : ∀ t, N.q t ≤ 1 / 2 := by
    intro t
    rw [hG.hq t]
    have hν0 := nu_pos h
    have hP0 := P_pos h
    obtain ⟨-, h1⟩ := h.hE _ (le_max_right (1 + (t - c₀) / P) 0)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hcomp := sector_fuel_compare_abs hcut haP haZ hqb (actual_q_close h hc₀ hG) hY0 hYZ hs
    hsupp hη
  rw [Ctr_of_ch hG.hch, CL1_of_ch hG.hch] at hcomp
  refine hcomp.trans ?_
  have hθ : ‖N.θc - (theta0 (100 * Real.log P) : ℂ)‖ ≤
      37 * (√‖z‖ / P) + Real.exp (-(100 * Real.log P / 2)) := by
    refine (norm_sub_le _ _).trans (add_le_add hG.hθn ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (theta0_le hZ0).1]
    exact (theta0_le hZ0).2
  have hS₁ : 0 ≤ ∫ t in (-(100 * Real.log P))..Y, (1 + |t|) * ‖s t‖ :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => by positivity
  have hA : 0 ≤ 3 * (1 + 100 * Real.log P) *
      ∫ t in (-(100 * Real.log P))..Y, (1 + |t|) * ‖s t‖ := by positivity
  have hB : 0 ≤ 12 * 1606 * (100 * Real.log P) := by positivity
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hθ hA) hB
  linarith

/-- **The weighted (operator) form of the actual fuel comparison**: for a continuous weight `w`
and a continuous `h` supported in `[−Z, Y]`, the source `s = wh` satisfies, for every
`η ∈ [−Z, Z]`,
`|w(η)|·|R₀s(η) − G_zs(η)| ≤ A·|w(η)|·‖(1 + |t|)w‖_{L²(−Z,Y)}‖h‖_{L²(−Z,Y)}`,
with `A` the coefficient of `S₁` in `actual_fuel_compare` (Cauchy–Schwarz,
`S₁ ≤ ‖(1 + |t|)w‖‖h‖`). Integrating `|w(η)|²` over `J` gives the bound
`‖w(G_z − R₀)w‖_{L²(J)} ≤ A‖w‖_{L²(J)}‖(1 + |t|)w‖` of the paper. -/
theorem actual_fuel_weighted (h : DirectHyp a ν μ P c₀ Cq E F f f') (hc₀ : |c₀| ≤ 2)
    {D : ScalarData a} {σ : ℝ} {z : ℂ} {N : Native} (hG : ActualGreen a ν μ P c₀ E D σ z N)
    {Y : ℝ} (hY0 : 0 ≤ Y) (hYZ : Y ≤ 100 * Real.log P) {w : ℝ → ℝ} (hw : Continuous w)
    {g : ℝ → ℂ} (hg : Continuous g) (hgs : ∀ t, t ∉ Icc (-(100 * Real.log P)) Y → g t = 0)
    {η : ℝ} (hη : η ∈ Icc (-(100 * Real.log P)) (100 * Real.log P)) :
    |w η| * ‖idealSol (fun t => (w t : ℂ) * g t) (-(100 * Real.log P)) Y η -
        ∫ t in Ioi (-(100 * Real.log P)),
          N.green (100 * Real.log P) η t * ((w t : ℂ) * g t)‖ ≤
      |w η| * ((37 * (√‖z‖ / P) + Real.exp (-(100 * Real.log P / 2))) *
          (3 * (1 + 100 * Real.log P)) * (12 * 1606 * (100 * Real.log P)) +
        Real.exp 1 * CL1act * (100 * Real.log P) ^ 2 * 3 *
          ((Cq * a ^ 6 / P * (1 + 100 * Real.log P) + Esc N) * (1 + 100 * Real.log P) +
            (1 / 2 + 1 / 2 + Esc N) * Real.exp (-((100 * Real.log P - Y) / 3)))) *
        (√(∫ t in (-(100 * Real.log P))..Y, ((1 + |t|) * |w t|) ^ 2) *
          √(∫ t in (-(100 * Real.log P))..Y, ‖g t‖ ^ 2)) := by
  have hZY : -(100 * Real.log P) ≤ Y := by
    have := (act_cut h hc₀ hG.hP hG.hc₀ hG.ha hG.hh hG.hch).1.Z_pos
    linarith
  have hsc : Continuous fun t => (w t : ℂ) * g t := (Complex.continuous_ofReal.comp hw).mul hg
  have hss : ∀ t, t ∉ Icc (-(100 * Real.log P)) Y → (w t : ℂ) * g t = 0 := fun t ht => by
    rw [hgs t ht, mul_zero]
  have hcomp := actual_fuel_compare h hc₀ hG hY0 hYZ hsc hss hη
  -- `S₁ ≤ ‖(1 + |t|)w‖‖g‖`
  have hS₁ : ∫ t in (-(100 * Real.log P))..Y, (1 + |t|) * ‖(w t : ℂ) * g t‖ ≤
      √(∫ t in (-(100 * Real.log P))..Y, ((1 + |t|) * |w t|) ^ 2) *
        √(∫ t in (-(100 * Real.log P))..Y, ‖g t‖ ^ 2) := by
    have e : ∫ t in (-(100 * Real.log P))..Y, (1 + |t|) * ‖(w t : ℂ) * g t‖ =
        ∫ t in (-(100 * Real.log P))..Y, ((1 + |t|) * |w t|) * ‖g t‖ := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      show (1 + |t|) * ‖(w t : ℂ) * g t‖ = ((1 + |t|) * |w t|) * ‖g t‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
    rw [e]
    exact integral_mul_le_sqrt hZY
      ((continuous_const.add continuous_abs).mul hw.abs).continuousOn
      hg.norm.continuousOn (fun t _ => by positivity) (fun t _ => norm_nonneg _)
  have hS0 : 0 ≤ ∫ t in (-(100 * Real.log P))..Y, (1 + |t|) * ‖(w t : ℂ) * g t‖ :=
    intervalIntegral.integral_nonneg hZY fun t _ => by positivity
  have hP0 := P_pos h
  have hlog0 : 0 ≤ 100 * Real.log P := by linarith
  have hEsc := Esc_nonneg N
  have hK0 : 0 ≤ (37 * (√‖z‖ / P) + Real.exp (-(100 * Real.log P / 2))) *
          (3 * (1 + 100 * Real.log P)) * (12 * 1606 * (100 * Real.log P)) +
        Real.exp 1 * CL1act * (100 * Real.log P) ^ 2 * 3 *
          ((Cq * a ^ 6 / P * (1 + 100 * Real.log P) + Esc N) * (1 + 100 * Real.log P) +
            (1 / 2 + 1 / 2 + Esc N) * Real.exp (-((100 * Real.log P - Y) / 3))) := by
    have hδ0 : 0 ≤ Cq * a ^ 6 / P := by
      have h0 := actual_q_close h hc₀ hG 0 ⟨by linarith, by linarith⟩
      have := abs_nonneg (N.q 0 - innerQ 0)
      have h1 : 0 ≤ Cq * a ^ 6 / P * (1 + 100 * Real.log P) := by linarith
      exact (mul_nonneg_iff_of_pos_right (by linarith)).mp h1
    unfold CL1act
    positivity
  have hmain : ‖idealSol (fun t => (w t : ℂ) * g t) (-(100 * Real.log P)) Y η -
        ∫ t in Ioi (-(100 * Real.log P)),
          N.green (100 * Real.log P) η t * ((w t : ℂ) * g t)‖ ≤
      ((37 * (√‖z‖ / P) + Real.exp (-(100 * Real.log P / 2))) *
          (3 * (1 + 100 * Real.log P)) * (12 * 1606 * (100 * Real.log P)) +
        Real.exp 1 * CL1act * (100 * Real.log P) ^ 2 * 3 *
          ((Cq * a ^ 6 / P * (1 + 100 * Real.log P) + Esc N) * (1 + 100 * Real.log P) +
            (1 / 2 + 1 / 2 + Esc N) * Real.exp (-((100 * Real.log P - Y) / 3)))) *
        ∫ t in (-(100 * Real.log P))..Y, (1 + |t|) * ‖(w t : ℂ) * g t‖ := by
    refine hcomp.trans (le_of_eq ?_)
    ring
  have h2 := hmain.trans (mul_le_mul_of_nonneg_left hS₁ hK0)
  calc |w η| * ‖idealSol (fun t => (w t : ℂ) * g t) (-(100 * Real.log P)) Y η -
        ∫ t in Ioi (-(100 * Real.log P)),
          N.green (100 * Real.log P) η t * ((w t : ℂ) * g t)‖
      ≤ |w η| * (((37 * (√‖z‖ / P) + Real.exp (-(100 * Real.log P / 2))) *
          (3 * (1 + 100 * Real.log P)) * (12 * 1606 * (100 * Real.log P)) +
        Real.exp 1 * CL1act * (100 * Real.log P) ^ 2 * 3 *
          ((Cq * a ^ 6 / P * (1 + 100 * Real.log P) + Esc N) * (1 + 100 * Real.log P) +
            (1 / 2 + 1 / 2 + Esc N) * Real.exp (-((100 * Real.log P - Y) / 3)))) *
        (√(∫ t in (-(100 * Real.log P))..Y, ((1 + |t|) * |w t|) ^ 2) *
          √(∫ t in (-(100 * Real.log P))..Y, ‖g t‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = _ := by ring

end Actual

end ThermoBlowup.SectorRed
