/-
# Task M (self-assigned), part 4: the actual sector fuel solution against `R₀`

Let `u` be the common-space fuel resolvent applied to a source `g` (`z u − T_V u = g`,
`T_V = ν∂² − ax∂ + V`), where `g = G₀` a.e. with `G₀` continuous and supported in
`[x(−Z), x(Y)]`, and let `θ_c` be the actual cold logarithmic derivative (the even cold solution
`g_c` of Task I). Its native transform `w(η) = e^{−βx²}û(x)` (`wEta`, `x = x(η)`) is the native
Robin solution with source `f = e^{−βx²}G₀(x)/(νP²)` (`fEta`): `w = G_zf` (Task I, `scalar_robin`,
and the kernel representation). Hence `sector_fuel_compare` applies (`sector_fuel_solution`):

  `|R₀f(η) − w(η)| ≤ |θ_c − θ₀|·3(1 + Z)S₁·12C_trZ
      + e·C_L1Z²·3S₁[(δ/2 + E_sc)(1 + Z) + (Q_b + 1/2 + E_sc)e^{−(Z−Y)/3}]`,

`S₁ = ∫_{−Z}^Y(1 + |t|)|f(t)|dt`, for every `η ∈ [−Z, Z]`. This is the sector form of the fuel
comparison of the reduction (`fuel_block` in the low annulus), with no sign condition on `Re z`.
-/
import ThermoBlowup.GreenIdent5
import ThermoBlowup.CutIdent5
import ThermoBlowup.RedBlockTools

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.GreenIdent

open SectorGreen SectorGreen.Robin SectorGreen.Native CutIdent

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `x(t) = 1 + (t − c₀)/P` is strictly increasing. -/
lemma xx_lt_xx (N : Native) {s t : ℝ} (h : s < t) : N.xx s < N.xx t := by
  unfold Native.xx
  have := div_lt_div_of_pos_right (show s - N.c₀ < t - N.c₀ by linarith) N.hP
  linarith

/-- The native source `f = e^{−βx²}G₀(x)/(νP²)` is continuous and supported in `[−Z, Y]`. -/
lemma fEta_facts (N : Native) {ν : ℝ} {Z Y : ℝ} {G₀ : ℝ → ℂ} (hG₀c : Continuous G₀)
    (hG₀s : ∀ x, x ∉ Icc (N.xx (-Z)) (N.xx Y) → G₀ x = 0) :
    Continuous (fEta a ν N G₀) ∧ ∀ t, t ∉ Icc (-Z) Y → fEta a ν N G₀ t = 0 := by
  refine ⟨?_, fun t ht => ?_⟩
  · unfold fEta
    exact (((by fun_prop : Continuous fun x : ℝ => ((Real.exp (-(gβ a ν * x ^ 2)) : ℝ) : ℂ)).comp
      (Native.continuous_xx N)).mul (hG₀c.comp (Native.continuous_xx N))).div_const _
  · have hx : N.xx t ∉ Icc (N.xx (-Z)) (N.xx Y) := by
      intro hx
      apply ht
      rw [mem_Icc] at hx ⊢
      constructor
      · exact le_of_not_gt fun h => by linarith [xx_lt_xx N h]
      · exact le_of_not_gt fun h => by linarith [xx_lt_xx N h]
    unfold fEta
    rw [hG₀s _ hx, mul_zero, zero_div]

/-- **The actual sector fuel solution against the limiting solution** (`sectorcoupledv4:reduction`,
the fuel comparison in solution form): for every `η ∈ [−Z, Z]`,
`|R₀f(η) − w(η)| ≤ |θ_c − θ₀|·3(1 + Z)S₁·12C_trZ
  + e·C_L1Z²·3S₁[(δ/2 + E_sc)(1 + Z) + (Q_b + 1/2 + E_sc)e^{−(Z−Y)/3}]`,
where `w = wEta u` is the native transform of the fuel resolvent `u` and `f = fEta G₀`. -/
theorem sector_fuel_solution (N : Native) {Z : ℝ} (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (V : ℝ → ℝ) (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)
    (hNa : N.a = a) (hNν : N.ν = ν)
    (hq : ∀ η, -Z ≤ η → N.q η = (N.μ - V (N.xx η)) / (ν * N.P ^ 2))
    (hc : N.Cut Z) (haP : 4 * N.a ≤ N.γ * N.P) (haZ : 2 * N.a * Z ≤ N.P)
    {Qb δ : ℝ} (hqb : ∀ t, N.q t ≤ Qb)
    (hδ : ∀ t ∈ Icc (-Z) Z, |N.q t - innerQ t| ≤ δ * innerQ t)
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
          ((δ / 2 + Esc N) * (1 + Z) + (Qb + 1 / 2 + Esc N) * Real.exp (-((Z - Y) / 3)))) := by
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
  exact sector_fuel_compare hc haP haZ hqb hδ hY0 hYZ hfc hfs hη

/-- `∫_{−Z}^Y(1 + |t|)|s| ≤ (1 + Z)√(2Z)‖s‖_{L²(−Z, Y)}` (Cauchy–Schwarz). -/
lemma S1_le_L2 {Z Y : ℝ} (hZ : 0 ≤ Z) (hZY : -Z ≤ Y) (hYZ : Y ≤ Z) {s : ℝ → ℂ}
    (hs : Continuous s) :
    ∫ t in (-Z)..Y, (1 + |t|) * ‖s t‖ ≤
      (1 + Z) * Real.sqrt (2 * Z) * Real.sqrt (∫ t in (-Z)..Y, ‖s t‖ ^ 2) := by
  have hk : ContinuousOn (fun t : ℝ => 1 + |t|) (Icc (-Z) Y) :=
    (continuous_const.add continuous_abs).continuousOn
  have h := integral_mul_le_sqrt hZY hk hs.norm.continuousOn
    (fun t _ => by positivity) (fun t _ => norm_nonneg _)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hI : ∫ t in (-Z)..Y, (1 + |t|) ^ 2 ≤ (1 + Z) ^ 2 * (2 * Z) := by
    have h1 : ∫ t in (-Z)..Y, (1 + |t|) ^ 2 ≤ ∫ t in (-Z)..Y, (1 + Z) ^ 2 := by
      refine intervalIntegral.integral_mono_on hZY
        (((continuous_const.add continuous_abs).pow 2).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t ht => ?_
      have : |t| ≤ Z := abs_le.mpr ⟨ht.1, ht.2.trans hYZ⟩
      have := abs_nonneg t
      nlinarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have h2 : (Y - -Z) * (1 + Z) ^ 2 ≤ (1 + Z) ^ 2 * (2 * Z) := by nlinarith [sq_nonneg (1 + Z)]
    linarith
  calc Real.sqrt (∫ t in (-Z)..Y, (1 + |t|) ^ 2) ≤ Real.sqrt ((1 + Z) ^ 2 * (2 * Z)) :=
        Real.sqrt_le_sqrt hI
    _ = (1 + Z) * Real.sqrt (2 * Z) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]

end ThermoBlowup.GreenIdent
