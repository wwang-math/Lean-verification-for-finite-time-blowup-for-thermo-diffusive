/-
# Task I, part 6: the identification of the cut kernel (`M3`)

**Theorem (`cut_identification`).** Let `N` be the data of Theorem `nativesectorv4:green`
(`SectorGreen.Native`) with a cut `Z` (`N.Cut Z`), and `D` the scalar problem
(`AgmonScalar.ScalarData`, `T = ν∂² - ax∂ + V`), with the same `a` and `ν`, and with
`q(η) = (μ - V(x(η)))/(νP²)` on `[-Z, ∞)` (`q_β = E/(νP²)`, `E = μ - V`, paper line 2872).
Let `g_c` be the cold solution on `[0, b]`, `b = x(-Z)` (convention of `ColdRiccati`:
`ν g'' + ax g' - E g = (z - a - μ) g`, `g'(0) = 0`), with `g_c(b) ≠ 0`, and let the Robin
coefficient be its log-derivative, `θ_c = (g_c'(b)/g_c(b) + ab/(2ν))/P`. If moreover
`10a ≤ |z|`, then for `η, y ≥ -Z`
`𝔑_z(η, y) = νP Φ̂_z(x(η), x(y))`,
where `𝔑_z = N.frak Z` is the common-weight native kernel and `Φ̂_z = D.kernel z` the conjugated
scalar kernel (`√m(x)(Φ_zg)^(x) = ∫Φ̂_z(x, y)√m(y)g(y)dy`).

Proof: for a source `g = e^{ay²/4}1_S` with `S ⊆ (b, B]`, `u = Φ_z g` restricts (part 5) to the
solution `w` of the Robin problem with source `f`, so `w(η) = ∫G_z(η, t)f(t)dt`
(`kernel_rep`); on the other hand `w(η) = e^{-b₀x²}√m(x)û(x) = e^{-b₀x²}∫_SΦ̂_z(x, s)ds`
(`kernel_integral_repr`). Changing variables (`dη = P dx`) gives
`∫_S [e^{-b₀x²}Φ̂_z(x, s) - (νP)⁻¹G_z(η, η(s))e^{-b₀s²}] ds = 0` for all such `S`
(`set_identity`); both terms are continuous in `s` (`KernelJoint`, `native_green_continuous`),
so the bracket vanishes on `[b, ∞)`.
-/
import ThermoBlowup.CutIdent5
import ThermoBlowup.AgmonCor
import ThermoBlowup.KernelJoint

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.CutIdent

open SectorGreen SectorGreen.Robin AgmonScalar

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### Elementary facts -/

lemma cut_xx_ge {N : Native} {Z : ℝ} (hc : N.Cut Z) : 1 / 2 ≤ N.xx (-Z) := by
  have h1 := hc.hZP
  have h2 := le_abs_self N.c₀
  have hP := N.hP
  have : -(1 / 2 : ℝ) ≤ (-Z - N.c₀) / N.P := by
    rw [le_div_iff₀ hP]; linarith
  unfold Native.xx; linarith

lemma good_of_native {N : Native} (D : ScalarData a) (hRa : 10 * a ≤ ‖N.z‖) : D.Good N.z := by
  refine ⟨?_, hRa⟩
  have := N.hre; have := N.hσ; have := N.hσ0; have := norm_nonneg N.z
  nlinarith

lemma ηOf_ge {N : Native} {Z s : ℝ} (hs : N.xx (-Z) ≤ s) : -Z ≤ ηOf N.P N.c₀ s := by
  have e : ηOf N.P N.c₀ (N.xx (-Z)) = -Z := ηOf_xOf N.hP.ne' N.c₀ (-Z)
  have hP := N.hP
  have : ηOf N.P N.c₀ s - ηOf N.P N.c₀ (N.xx (-Z)) = N.P * (s - N.xx (-Z)) := by
    unfold ηOf; ring
  nlinarith

lemma exp_gβ_mul (a : ℝ) {ν : ℝ} (hν : ν ≠ 0) (s : ℝ) :
    ((Real.exp (-(gβ a ν * s ^ 2)) : ℝ) : ℂ) * ((Real.exp (a * s ^ 2 / 4) : ℝ) : ℂ) =
      ((Real.exp (-(gb₀ a ν * s ^ 2)) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  have := gβ_sub a hν
  congr 2
  rw [← this]; ring

/-! ### Continuity of the two kernels in the second variable -/

/-- The scalar kernel `s ↦ Φ̂_z(x, s)` is continuous on `[0, ∞)` (column representers of
`KernelJoint` are the canonical columns). -/
lemma kernel_continuousOn_snd (D : ScalarData a) {z : ℂ} (hgood : D.Good z) {c : ℝ}
    (hc0 : 0 ≤ c) (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖) {x : ℝ}
    (hx : 0 ≤ x) : ContinuousOn (fun s => D.kernel z x s) (Ici 0) := by
  obtain ⟨j, hj, hjc⟩ := green_fuel_kernel_continuous D.hVμ D.hμa hc0 hzre hzR (D.inv z)
    (ScalarData.inv_mem hgood) (ScalarData.inv_eq hgood)
  have hcol : ∀ s, 0 ≤ s → D.col z s = j s := fun s hs =>
    ext_inner_right ℂ fun g => by rw [← (ScalarData.col_spec hgood hs).2.1 g, hj s hs g]
  have hc : Continuous fun s : ℝ => ((x, s) : ℝ × ℝ) := by fun_prop
  have hmap : MapsTo (fun s : ℝ => ((x, s) : ℝ × ℝ)) (Ici 0) (Ici 0 ×ˢ Ici 0) :=
    fun s hs => Set.mk_mem_prod hx hs
  have h1 : ContinuousOn (fun s => conjRep D.ha (j s) x) (Ici 0) := by
    have h3 := hjc.comp hc.continuousOn hmap
    simpa only [Function.comp_def] using h3
  refine h1.congr fun s hs => ?_
  show conjRep D.ha (D.col z s) x = conjRep D.ha (j s) x
  rw [hcol s hs]

/-- The native kernel `s ↦ G_z(η, η(s))` is continuous on `[x(-Z), ∞)`. -/
lemma green_continuousOn_snd (N : Native) {Z η : ℝ} (hη : -Z ≤ η) :
    ContinuousOn (fun s => N.green Z η (ηOf N.P N.c₀ s)) (Ici (N.xx (-Z))) := by
  have hg := N.native_green_continuous Z
  have hc : Continuous fun s : ℝ => ((η, ηOf N.P N.c₀ s) : ℝ × ℝ) := by unfold ηOf; fun_prop
  have hmap : MapsTo (fun s : ℝ => ((η, ηOf N.P N.c₀ s) : ℝ × ℝ)) (Ici (N.xx (-Z)))
      (Ici (-Z) ×ˢ Ici (-Z)) := fun s hs => Set.mk_mem_prod hη (ηOf_ge hs)
  have h3 := hg.comp hc.continuousOn hmap
  simpa only [Function.comp_def] using h3

/-! ### The identity on sets -/

/-- **The integrated identity**: for measurable `S ⊆ (b, B]`,
`e^{-b₀x²}∫_SΦ̂_z(x, s)ds = P ∫_S G_z(η, η(s))e^{-b₀s²}/(νP²) ds`. -/
theorem set_identity (N : Native) (D : ScalarData a) (hNa : N.a = a) (hNν : N.ν = D.ν)
    {Z : ℝ} (hq : ∀ η, -Z ≤ η → N.q η = (N.μ - D.V (N.xx η)) / (D.ν * N.P ^ 2))
    (hb : 0 ≤ N.xx (-Z)) (hgood : D.Good N.z) {gc gc1 gc2 : ℝ → ℂ}
    (hgc : ∀ x, HasDerivAt gc (gc1 x) x) (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
    (hode : ∀ x ∈ Icc 0 (N.xx (-Z)), (D.ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
      ((N.μ - D.V x : ℝ) : ℂ) * gc x = (N.z - ((a + N.μ : ℝ) : ℂ)) * gc x)
    (hneu : gc1 0 = 0) (hgb : gc (N.xx (-Z)) ≠ 0)
    (hθ : N.θc = (gc1 (N.xx (-Z)) / gc (N.xx (-Z)) +
      ((a * N.xx (-Z) / (2 * D.ν) : ℝ) : ℂ)) / N.P)
    {η : ℝ} (hη : -Z ≤ η) {S : Set ℝ} (hS : MeasurableSet S) {B : ℝ}
    (hSB : S ⊆ Ioc (N.xx (-Z)) B) :
    (Real.exp (-(gb₀ a D.ν * N.xx η ^ 2)) : ℂ) * ∫ s in S, D.kernel N.z (N.xx η) s =
      N.P • ∫ s in S, N.green Z η (ηOf N.P N.c₀ s) *
        ((Real.exp (-(gb₀ a D.ν * s ^ 2)) : ℂ) / ((D.ν * N.P ^ 2 : ℝ) : ℂ)) := by
  have ha := D.ha
  have hν0 : 0 < D.ν := by linarith [D.hν1]
  have hSsub : S ⊆ Ioi (N.xx (-Z)) := fun s hs => (hSB hs).1
  -- the source `G₀ = e^{as²/4}1_S`
  set G₀ : ℝ → ℂ := S.indicator (fun s => ((Real.exp (a * s ^ 2 / 4) : ℝ) : ℂ)) with hG₀def
  have hG₀m : Measurable G₀ :=
    (by fun_prop : Measurable (fun s : ℝ => ((Real.exp (a * s ^ 2 / 4) : ℝ) : ℂ))).indicator hS
  have := isFiniteMeasure_ouMeasure ha
  have hG2 : MemLp G₀ 2 (ouMeasure a) := by
    refine MemLp.of_bound hG₀m.aestronglyMeasurable (Real.exp (a * B ^ 2 / 4))
      (ae_of_all _ fun s => ?_)
    by_cases hs : s ∈ S
    · rw [hG₀def, Set.indicator_of_mem hs, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      have h1 := hSB hs
      have h2 : s ^ 2 ≤ B ^ 2 := by nlinarith [h1.1, h1.2]
      have h3 : a * s ^ 2 ≤ a * B ^ 2 := mul_le_mul_of_nonneg_left h2 ha.le
      linarith
    · rw [hG₀def, Set.indicator_of_notMem hs, norm_zero]; positivity
  have hsupp : ∀ t, t ≤ N.xx (-Z) → G₀ t = 0 := fun t ht =>
    Set.indicator_of_notMem (fun h => absurd (hSB h).1 (not_lt.mpr ht)) _
  set g : 𝓗 := hG2.toLp G₀ with hgdef
  have hG : (g : ℝ → ℂ) =ᵐ[ouMeasure a] G₀ := hG2.coeFn_toLp
  -- the scalar solution and its restriction
  set u : ouDomain D.ha := ⟨D.inv N.z g, ScalarData.inv_mem hgood g⟩ with hudef
  have heq : N.z • (u : 𝓗) - commonOp D.ha D.hν1 D.hν2 D.V D.hV D.hK0 D.hK u = g :=
    ScalarData.inv_eq hgood g
  obtain ⟨p, hpV, hrep, hweak⟩ := scalar_robin N D.ha D.hν1 D.hν2 D.V D.hV D.hK0 D.hK hNa hNν
    hq hb u heq hG hG₀m hsupp hgc hgc1 hode hneu hgb hθ
  have hk := kernel_rep (P := N.prob Z) hweak (y := η) hη hpV
  rw [hrep η hη] at hk
  -- the scalar side
  have hx0 : 0 ≤ N.xx η := hb.trans (xx_mono N hη)
  have hL : wEta D.ha D.ν N (u : 𝓗) η = (Real.exp (-(gb₀ a D.ν * N.xx η ^ 2)) : ℂ) *
      ∫ s in S, D.kernel N.z (N.xx η) s := by
    rw [wEta, flatW_eq_conj D.ha hν0.ne']
    congr 1
    rw [show ((u : 𝓗)) = D.inv N.z g from rfl, ScalarData.kernel_integral_repr hgood hx0 g]
    have hSsub0 : S ⊆ Ioi 0 := fun s hs => lt_of_le_of_lt hb (hSB hs).1
    have hae : (fun s => D.kernel N.z (N.xx η) s * ((Real.exp (-(a * s ^ 2) / 4) : ℂ) * g s))
        =ᵐ[volume.restrict (Ioi 0)] S.indicator (fun s => D.kernel N.z (N.xx η) s) := by
      filter_upwards [(ouMeasure_ac a).ae_le hG] with s hs
      rw [hs]
      by_cases hsS : s ∈ S
      · rw [hG₀def, Set.indicator_of_mem hsS, Set.indicator_of_mem hsS, ← Complex.ofReal_mul,
          ← Real.exp_add]
        have : -(a * s ^ 2) / 4 + a * s ^ 2 / 4 = 0 := by ring
        rw [this, Real.exp_zero, Complex.ofReal_one, mul_one]
      · rw [hG₀def, Set.indicator_of_notMem hsS, Set.indicator_of_notMem hsS, mul_zero,
          mul_zero]
    rw [integral_congr_ae hae, setIntegral_indicator hS, inter_eq_right.mpr hSsub0]
  -- the native side
  have hR : ∫ t, (N.prob Z).kernel η t * fEta a D.ν N G₀ t ∂(N.prob Z).S.μ₁ =
      N.P • ∫ s in S, N.green Z η (ηOf N.P N.c₀ s) *
        ((Real.exp (-(gb₀ a D.ν * s ^ 2)) : ℂ) / ((D.ν * N.P ^ 2 : ℝ) : ℂ)) := by
    change ∫ t in Ioi (-Z), N.green Z η t * fEta a D.ν N G₀ t = _
    have e1 : ∀ t, N.green Z η t * fEta a D.ν N G₀ t =
        (fun s => N.green Z η (ηOf N.P N.c₀ s) * ((Real.exp (-(gβ a D.ν * s ^ 2)) : ℂ) * G₀ s /
          ((D.ν * N.P ^ 2 : ℝ) : ℂ))) (xOf N.P N.c₀ t) := by
      intro t
      show _ = N.green Z η (ηOf N.P N.c₀ (xOf N.P N.c₀ t)) * _
      rw [ηOf_xOf N.hP.ne']
      rfl
    have hcv := integral_xOf_Ioi (fun s => N.green Z η (ηOf N.P N.c₀ s) *
      ((Real.exp (-(gβ a D.ν * s ^ 2)) : ℂ) * G₀ s / ((D.ν * N.P ^ 2 : ℝ) : ℂ))) N.hP N.c₀ (-Z)
    refine (setIntegral_congr_fun measurableSet_Ioi (fun t _ => e1 t)).trans
      (hcv.trans (congrArg (fun I => N.P • I) ?_))
    have e2 : EqOn (fun s => N.green Z η (ηOf N.P N.c₀ s) *
        ((Real.exp (-(gβ a D.ν * s ^ 2)) : ℂ) * G₀ s / ((D.ν * N.P ^ 2 : ℝ) : ℂ)))
        (S.indicator fun s => N.green Z η (ηOf N.P N.c₀ s) *
          ((Real.exp (-(gb₀ a D.ν * s ^ 2)) : ℂ) / ((D.ν * N.P ^ 2 : ℝ) : ℂ)))
        (Ioi (xOf N.P N.c₀ (-Z))) := by
      intro s _
      by_cases hsS : s ∈ S
      · simp only
        rw [hG₀def, Set.indicator_of_mem hsS, Set.indicator_of_mem hsS,
          exp_gβ_mul a hν0.ne' s]
      · simp only
        rw [hG₀def, Set.indicator_of_notMem hsS, Set.indicator_of_notMem hsS, mul_zero,
          zero_div, mul_zero]
    have hSsub' : S ⊆ Ioi (xOf N.P N.c₀ (-Z)) := hSsub
    rw [setIntegral_congr_fun measurableSet_Ioi e2, setIntegral_indicator hS,
      inter_eq_right.mpr hSsub']
  rw [← hL, hk, hR]

/-! ### `M3` -/

/-- **`M3`: the identification of the cut kernel**,
`𝔑_z(η, y) = νP Φ̂_z(x(η), x(y))` for `η, y ≥ -Z`. -/
theorem cut_identification (N : Native) (D : ScalarData a) (hNa : N.a = a) (hNν : N.ν = D.ν)
    {Z : ℝ} (hc : N.Cut Z)
    (hq : ∀ η, -Z ≤ η → N.q η = (N.μ - D.V (N.xx η)) / (D.ν * N.P ^ 2))
    (hRa : 10 * a ≤ ‖N.z‖) {gc gc1 gc2 : ℝ → ℂ}
    (hgc : ∀ x, HasDerivAt gc (gc1 x) x) (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
    (hode : ∀ x ∈ Icc 0 (N.xx (-Z)), (D.ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
      ((N.μ - D.V x : ℝ) : ℂ) * gc x = (N.z - ((a + N.μ : ℝ) : ℂ)) * gc x)
    (hneu : gc1 0 = 0) (hgb : gc (N.xx (-Z)) ≠ 0)
    (hθ : N.θc = (gc1 (N.xx (-Z)) / gc (N.xx (-Z)) +
      ((a * N.xx (-Z) / (2 * D.ν) : ℝ) : ℂ)) / N.P)
    {η y : ℝ} (hη : -Z ≤ η) (hy : -Z ≤ y) :
    N.frak Z η y = ((N.ν * N.P : ℝ) : ℂ) * D.kernel N.z (N.xx η) (N.xx y) := by
  have ha := D.ha
  have hν0 : 0 < D.ν := by linarith [D.hν1]
  have hb : 0 ≤ N.xx (-Z) := le_trans (by norm_num) (cut_xx_ge hc)
  have hgood := good_of_native D hRa
  -- the constants of `KernelJoint`
  have hca : N.σ * ‖N.z‖ / a * a = N.σ * ‖N.z‖ := by field_simp
  have hc0 : 0 ≤ N.σ * ‖N.z‖ / a := by have := N.hσ0; positivity
  have hzre : -(N.σ * ‖N.z‖ / a * a) ≤ N.z.re := by rw [hca]; exact N.hre
  have hzR : (4 * (N.σ * ‖N.z‖ / a) + 3) * a ≤ ‖N.z‖ := by
    have e : (4 * (N.σ * ‖N.z‖ / a) + 3) * a = 4 * (N.σ * ‖N.z‖ / a * a) + 3 * a := by ring
    rw [e, hca]
    have := N.hσ; have := N.hσ0; have := norm_nonneg N.z
    nlinarith
  have hx0 : 0 ≤ N.xx η := hb.trans (xx_mono N hη)
  have hKc := kernel_continuousOn_snd D hgood hc0 hzre hzR hx0
  have hGc := green_continuousOn_snd N hη
  -- the bracket `Ψ`
  set x := N.xx η with hxdef
  set s₀ := N.xx y with hs₀def
  have hs₀ : N.xx (-Z) ≤ s₀ := xx_mono N hy
  set b := N.xx (-Z) with hbdef
  set B := s₀ + 1 with hBdef
  set c : ℂ := ((D.ν * N.P ^ 2 : ℝ) : ℂ) with hcdef
  set Ψ : ℝ → ℂ := fun s => (Real.exp (-(gb₀ a D.ν * x ^ 2)) : ℂ) * D.kernel N.z x s -
    (N.P : ℂ) * (N.green Z η (ηOf N.P N.c₀ s) * ((Real.exp (-(gb₀ a D.ν * s ^ 2)) : ℂ) / c))
    with hΨdef
  have hsubI : Icc b B ⊆ Ici 0 := fun s hs => hb.trans hs.1
  have hc1 : ContinuousOn (fun s => (Real.exp (-(gb₀ a D.ν * x ^ 2)) : ℂ) * D.kernel N.z x s)
      (Icc b B) := continuousOn_const.mul (hKc.mono hsubI)
  have hc2 : ContinuousOn (fun s => (N.P : ℂ) * (N.green Z η (ηOf N.P N.c₀ s) *
      ((Real.exp (-(gb₀ a D.ν * s ^ 2)) : ℂ) / c))) (Icc b B) :=
    continuousOn_const.mul ((hGc.mono Icc_subset_Ici_self).mul
      ((by fun_prop : Continuous fun s : ℝ => ((Real.exp (-(gb₀ a D.ν * s ^ 2)) : ℝ) : ℂ) / c)
        |>.continuousOn))
  have hΨc : ContinuousOn Ψ (Icc b B) := hc1.sub hc2
  have hΨi : IntegrableOn Ψ (Ioc b B) := (hΨc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hset : ∀ T, MeasurableSet T → T ⊆ Ioc b B → ∫ s in T, Ψ s = 0 := by
    intro T hT hTB
    have hid := set_identity N D hNa hNν hq hb hgood hgc hgc1 hode hneu hgb hθ hη hT hTB
    have hTI : T ⊆ Icc b B := hTB.trans Ioc_subset_Icc_self
    have hi1 := (hc1.integrableOn_Icc (μ := volume)).mono_set hTI
    have hi2 := (hc2.integrableOn_Icc (μ := volume)).mono_set hTI
    rw [hΨdef, integral_sub hi1 hi2, integral_const_mul, integral_const_mul, hid,
      Complex.real_smul, sub_self]
  have hae : Ψ =ᵐ[volume.restrict (Ioc b B)] 0 := by
    refine hΨi.ae_eq_zero_of_forall_setIntegral_eq_zero fun T hT _ => ?_
    rw [Measure.restrict_restrict hT]
    exact hset _ (hT.inter measurableSet_Ioc) inter_subset_right
  have hzero : EqOn Ψ 0 (Icc b B) := by
    refine Measure.eqOn_Icc_of_ae_eq volume (by linarith) ?_ hΨc continuousOn_const
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae
  have h0 : Ψ s₀ = 0 := hzero ⟨hs₀, by linarith⟩
  -- the algebra
  have hyη : ηOf N.P N.c₀ s₀ = y := ηOf_xOf N.hP.ne' N.c₀ y
  simp only [hΨdef, hyη] at h0
  have hc0' : c ≠ 0 := by
    rw [hcdef]; exact_mod_cast (show (0 : ℝ) < D.ν * N.P ^ 2 by have := N.hP; positivity).ne'
  have h1 := sub_eq_zero.mp h0
  have h2 : (Real.exp (-(gb₀ a D.ν * x ^ 2)) : ℂ) * D.kernel N.z x s₀ * c =
      (N.P : ℂ) * (N.green Z η y * (Real.exp (-(gb₀ a D.ν * s₀ ^ 2)) : ℂ)) := by
    rw [h1]; field_simp
  have hb₀ : N.b₀ = gb₀ a D.ν := by
    unfold Native.b₀ gb₀; rw [hNa, hNν]
  have hA : ((Real.exp (gb₀ a D.ν * (x ^ 2 - s₀ ^ 2)) : ℝ) : ℂ) *
      ((Real.exp (-(gb₀ a D.ν * x ^ 2)) : ℝ) : ℂ) = ((Real.exp (-(gb₀ a D.ν * s₀ ^ 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hEx : ((Real.exp (-(gb₀ a D.ν * x ^ 2)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos _).ne'
  have hPc : (N.P : ℂ) ≠ 0 := by exact_mod_cast N.hP.ne'
  rw [Native.frak, hb₀, hNν, ← hxdef, ← hs₀def]
  apply mul_right_cancel₀ (mul_ne_zero hEx hPc)
  rw [hcdef] at h2
  push_cast at h2 hA ⊢
  linear_combination ((N.P : ℂ) * N.green Z η y) * hA - h2

end ThermoBlowup.CutIdent
