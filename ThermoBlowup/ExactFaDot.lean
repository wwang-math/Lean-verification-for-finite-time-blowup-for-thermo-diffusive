import ThermoBlowup.ExactReact
import ThermoBlowup.ExactFrozen
import ThermoBlowup.FimiLambda2

/-!
# The parameter derivative of the operator on the scaling column

For the constructed family, `β ↦ F_{a,β}` is a curve in the fixed operator domain, continuous in the graph norm
(`graph_cont`), which solves `𝓛_βF_{a,β} = 2a_βF_{a,β} + 2μ_βF_{0,β}` (`Fa_fixed_family`). Differentiating this equation
in the weak form (`weak_deriv`) gives the identity `(uc8:LdotFa)` of the paper for every eigenrow (`LdotFa_family`). The
base fuel column `F₀ = (f, 0)` and its parameter derivative are bounded by `N(a)P` (`F0_norm_family`).
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold

/-! ### Abstract tools -/

section Abstract

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- **Continuity in the graph norm**: if `(z₀J − A(β₀))` has the bounded left inverse `R`, `A` is continuous at
`β₀` in operator norm and `β ↦ z₀Jw(β) − A(β)w(β)` is continuous at `β₀`, then so is `β ↦ w(β)`. -/
theorem graph_cont {A : ℝ → X →L[ℂ] Y} {J : X →L[ℂ] Y} {R : Y →L[ℂ] X} {z₀ : ℂ} {β₀ : ℝ} {w : ℝ → X}
    (hR : ∀ x, R (z₀ • J x - A β₀ x) = x) (hA : ContinuousAt A β₀)
    (hq : ContinuousAt (fun β => z₀ • J (w β) - A β (w β)) β₀) : ContinuousAt w β₀ := by
  obtain ⟨q, hqd⟩ : ∃ q : ℝ → Y, q = fun β => z₀ • J (w β) - A β (w β) := ⟨_, rfl⟩
  have hw : ∀ β, w β = R (q β + (A β - A β₀) (w β)) := by
    intro β
    have e : q β + (A β - A β₀) (w β) = z₀ • J (w β) - A β₀ (w β) := by
      rw [hqd]; show z₀ • J (w β) - A β (w β) + (A β (w β) - A β₀ (w β)) = _; abel
    rw [e, hR]
  rw [← hqd] at hq
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ‖R‖ := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact norm_nonneg _
  have hε : Tendsto (fun β => ‖A β - A β₀‖) (𝓝 β₀) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hA
  -- a bound near `β₀`
  have hb1 : ∀ᶠ β in 𝓝 β₀, ρ * ‖A β - A β₀‖ < 1 / 2 := by
    have := hε.const_mul ρ
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  have hb2 : ∀ᶠ β in 𝓝 β₀, ‖q β‖ < ‖q β₀‖ + 1 := hq.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * ρ * (‖q β₀‖ + 1) := ⟨_, rfl⟩
  have hbd : ∀ᶠ β in 𝓝 β₀, ‖w β‖ ≤ B := by
    filter_upwards [hb1, hb2] with β h1 h2
    have h3 : ‖w β‖ ≤ ρ * (‖q β‖ + ‖A β - A β₀‖ * ‖w β‖) := by
      conv_lhs => rw [hw β]
      refine (R.le_opNorm _).trans ?_
      rw [← hρ]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl ((A β - A β₀).le_opNorm _))) hρ0
    have h4 : ρ * ‖A β - A β₀‖ * ‖w β‖ ≤ 1 / 2 * ‖w β‖ := mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)
    have h5 : ρ * ‖q β‖ ≤ ρ * (‖q β₀‖ + 1) := mul_le_mul_of_nonneg_left h2.le hρ0
    rw [hB]; nlinarith
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun β => ρ * (‖q β - q β₀‖ + ‖A β - A β₀‖ * B)) (𝓝 β₀) (𝓝 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hq
    have h2 := (h1.add (hε.mul_const B)).const_mul ρ
    rw [zero_mul, add_zero, mul_zero] at h2
    exact h2
  refine squeeze_zero' (Eventually.of_forall fun β => norm_nonneg _) ?_ hlim
  filter_upwards [hbd] with β h1
  have e : w β - w β₀ = R ((q β - q β₀) + (A β - A β₀) (w β)) := by
    have h2 := hw β
    have h3 := hw β₀
    have h4 : (A β₀ - A β₀) (w β₀) = 0 := by rw [sub_self]; rfl
    rw [h4, add_zero] at h3
    calc w β - w β₀ = R (q β + (A β - A β₀) (w β)) - R (q β₀) := by rw [← h2, ← h3]
      _ = _ := by rw [← map_sub]; congr 1; abel
  rw [e]
  refine (R.le_opNorm _).trans ?_
  rw [← hρ]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) hρ0
  exact ((A β - A β₀).le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))

/-- **Differentiation of `A(β)w(β) = h(β)` tested against an eigenrow** of `A(β₀)`:
`ψ(A'w(β₀)) = ψ(h') − λψ((Jw)')`. -/
theorem weak_deriv {A : ℝ → X →L[ℂ] Y} {A' : X →L[ℂ] Y} {J : X →L[ℂ] Y} {β₀ : ℝ} {w : ℝ → X} {h : ℝ → Y}
    {h' F' : Y} {ψ : Y →L[ℂ] ℂ} {lam : ℂ} (hA : HasDerivAt A A' β₀) (hw : ContinuousAt w β₀)
    (he : ∀ᶠ β in 𝓝 β₀, A β (w β) = h β) (hh : HasDerivAt h h' β₀)
    (hF : HasDerivAt (fun β => J (w β)) F' β₀) (hψ : ∀ x, ψ (A β₀ x) = lam * ψ (J x)) :
    ψ (A' (w β₀)) = ψ h' - lam * ψ F' := by
  -- the left side
  have h1 : Tendsto (fun β => ψ ((slope A β₀ β) (w β))) (𝓝[≠] β₀) (𝓝 (ψ (A' (w β₀)))) := by
    have k1 := hasDerivAt_iff_tendsto_slope.mp hA
    have k2 : Tendsto w (𝓝[≠] β₀) (𝓝 (w β₀)) := hw.tendsto.mono_left nhdsWithin_le_nhds
    exact (ψ.continuous.tendsto _).comp
      ((isBoundedBilinearMap_apply (𝕜 := ℂ).continuous.tendsto (A', w β₀)).comp (k1.prodMk_nhds k2))
  -- the right side
  have d1 : HasDerivAt (fun β => ψ (h β) - lam * ψ (J (w β))) (ψ h' - lam * ψ F') β₀ := by
    have a1 : HasDerivAt (fun β => ψ (h β)) (ψ h') β₀ := hasDerivAt_clm_const (T := ψ) hh
    have a2 : HasDerivAt (fun β => ψ (J (w β))) (ψ F') β₀ := hasDerivAt_clm_const (T := ψ) hF
    exact a1.sub (a2.const_mul lam)
  have h2 := hasDerivAt_iff_tendsto_slope.mp d1
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [nhdsWithin_le_nhds he] with β hβ
  have e0 : ψ (h β₀) = lam * ψ (J (w β₀)) := by rw [← hψ, he.self_of_nhds]
  rw [slope_def_module, slope_def_module]
  have e1 : ((β - β₀)⁻¹ • (A β - A β₀)) (w β) = (β - β₀)⁻¹ • (h β - A β₀ (w β)) := by
    show (β - β₀)⁻¹ • (A β (w β) - A β₀ (w β)) = _; rw [hβ]
  rw [e1, ContinuousLinearMap.map_smul_of_tower, map_sub, hψ, e0]
  congr 1; ring

end Abstract

/-! ### The base fuel and the scaling column as curves in the fixed space -/

/-- The parameter derivative `Ḟ₀ = (β∂_βf, 0)` of the base fuel column. -/
noncomputable def refF0DotAt (ν β b : ℝ) : H2Space b :=
  (R10.toLpOU b (fun x => ((refDot (fun s => Dyn.profF ν s x) β : ℝ) : ℂ)), 0)

/-- The class `Ḟ_a` of the parameter derivative of the scaling column. -/
noncomputable def refFaDotAt (ν β b : ℝ) : H2Space b := toX2 b (refFaDotU ν β) (refFaDotV ν β)

/-- Pointwise bounds of the base fuel and of its parameter derivative, with one constant. -/
theorem F0_pt_family : ∃ β₁ : ℝ, 1 ≤ β₁ ∧ ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x, 0 ≤ x →
    |Dyn.profF ν β x| ≤ 720000 * (refA ν β * Dyn.refP ν β) * (1 + x) ^ 3 ∧
      |refDot (fun s => Dyn.profF ν s x) β| ≤ 720000 * (refA ν β * Dyn.refP ν β) * (1 + x) ^ 3 := by
  obtain ⟨β₂, h2⟩ := F0_pointwise_bounds canonColdFamily
  obtain ⟨β₃, h3⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨max (max β₂ β₃) 1, le_max_right _ _, fun β hβ ν hν x hx => ?_⟩
  have b2 : β₂ ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
  have b3 : β₃ ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ
  have b6 : (1 : ℝ) ≤ β := (le_max_right _ _).trans hβ
  have hfac := h3 β b3 ν hν
  have ha5 : (50000 : ℝ) ≤ refA ν β := hfac.ha
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := hfac.hPb
  have hlog : Real.log β ≤ refA ν β := hfac.hloga
  obtain ⟨g1, g2, fd, g3, g4⟩ := (h2 β b2 ν hν).2 x hx
  have e1 : ∀ s, Dyn.profF ν s x = asmF canonK canonK' s ν (mZero canonK canonK' s ν) x := fun s => by
    unfold Dyn.profF; rw [abs_of_nonneg hx]
  have g2' : asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 4 * Dyn.refP ν β * (1 + x) ^ 2 := g2
  have g4' : |β * fd| ≤ 80000 * (2 + cutZ (β * Real.exp (1 / 24))) * Dyn.refP ν β * (1 + x) ^ 2 := g4
  have e2 : refDot (fun s => Dyn.profF ν s x) β = β * fd := by
    unfold refDot
    rw [funext e1, g3.deriv]
  rw [e2, e1, abs_of_pos g1]
  clear e2 e1 g3 g2 g4 h2 h3 hfac g1
  have hcz : cutZ (β * Real.exp (1 / 24)) ≤ 6 * refA ν β + 1 := by
    unfold cutZ
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]; linarith
  generalize refA ν β = a at *
  generalize Dyn.refP ν β = P at *
  generalize cutZ (β * Real.exp (1 / 24)) = Z at *
  generalize asmF canonK canonK' β ν (mZero canonK canonK' β ν) x = f at *
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP8
  have haP : P ≤ a * P := le_mul_of_one_le_left hP0.le (by linarith)
  have hx3 : (1 + x) ^ 2 ≤ (1 + x) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hx2 : 0 ≤ (1 + x) ^ 2 := sq_nonneg _
  have hc0 : 0 ≤ 720000 * (a * P) := by positivity
  refine ⟨g2'.trans (mul_le_mul (by linarith) hx3 hx2 hc0), g4'.trans (mul_le_mul ?_ hx3 hx2 hc0)⟩
  calc 80000 * (2 + Z) * P ≤ 80000 * (9 * a) * P := mul_le_mul_of_nonneg_right (by linarith) hP0.le
    _ = _ := by ring

/-- Slices of a jointly `C¹` family are continuous. -/
lemma JointC1.slices {β₁ : ℝ} {g : ℝ → ℝ → ℝ} (h : JointC1 β₁ g) {β : ℝ} (hβ : β₁ < β) :
    ContinuousOn (fun x => g β x) (Ici 0) ∧
      ContinuousOn (fun x => refDot (fun s => g s x) β) (Ici 0) := by
  have c0 : ContinuousOn (fun x : ℝ => (β, x)) (Ici 0) := by fun_prop
  have hm : MapsTo (fun x : ℝ => (β, x)) (Ici 0) (Ioi β₁ ×ˢ Ici 0) := fun x hx => ⟨hβ, hx⟩
  constructor
  · exact h.1.comp c0 hm
  · unfold refDot
    exact continuousOn_const.mul (h.2.2.comp c0 hm)

/-- Continuity of the base fuel and of its parameter derivative in `x`. -/
theorem F0_cont_family {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ β₁ : ℝ, JointC1 β₁ (Dyn.profF ν) ∧
    ∀ β, β₁ < β → ContinuousOn (fun x => Dyn.profF ν β x) (Ici 0) ∧
      ContinuousOn (fun x => refDot (fun s => Dyn.profF ν s x) β) (Ici 0) := by
  obtain ⟨β₄, h4, -⟩ := profile_joint hν
  exact ⟨β₄, h4, fun β hβ => JointC1.slices h4 hβ⟩

set_option maxHeartbeats 600000 in
/-- The derivative of `β ↦ F₀` in every Gaussian space. -/
theorem F0_deriv_family {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ β₁ : ℝ, ∀ β, β₁ < β →
    ∀ b : ℝ, 0 < b → HasDerivAt (fun t => FimiTwo.refF0At ν t b) ((β⁻¹ : ℝ) • refF0DotAt ν β b) β := by
  obtain ⟨β₁, h11, h1⟩ := F0_pt_family
  obtain ⟨β₄, h4, -⟩ := F0_cont_family hν
  obtain ⟨β₅, -, h5⟩ := scale_locally_bounded hν
  refine ⟨max (max β₁ β₄) β₅, fun β hβ b hb => ?_⟩
  simp only [max_lt_iff] at hβ
  obtain ⟨⟨b1, b4⟩, b5⟩ := hβ
  obtain ⟨A, hA0, hA⟩ := h5 β b5 1 1 1
  have hev : ∀ᶠ t in 𝓝 β, (β₁ < t ∧ β₄ < t) ∧ 1 * refA ν t ^ 1 * Dyn.refP ν t ^ 1 ≤ A :=
    ((eventually_gt_nhds b1).and (eventually_gt_nhds b4)).and hA
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hbd : ∀ t ∈ ball β δ, ∀ x, 0 ≤ x → |Dyn.profF ν t x| ≤ 720000 * A * (1 + x) ^ 3 ∧
      |refDot (fun s => Dyn.profF ν s x) t| ≤ 720000 * A * (1 + x) ^ 3 := by
    intro t ht x hx
    obtain ⟨q1, q2⟩ := hball t ht
    rw [one_mul, pow_one, pow_one] at q2
    obtain ⟨k1, k2⟩ := h1 t q1.1.le ν hν x hx
    have k3 : 720000 * (refA ν t * Dyn.refP ν t) * (1 + x) ^ 3 ≤ 720000 * A * (1 + x) ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q2 (by norm_num)) (by positivity)
    exact ⟨k1.trans k3, k2.trans k3⟩
  have key := (toLpOU_dot_C1 hb hδ (g := Dyn.profF ν) h4
    (fun t ht => ⟨(hball t ht).1.2, by linarith [(hball t ht).1.1]⟩)
    (fun t ht x hx => (hbd t ht x hx).1) (fun t ht x hx => (hbd t ht x hx).2)).1
  have k2 := key.prodMk (hasDerivAt_const β (0 : HSpace b))
  refine k2.congr_deriv ?_
  refine Prod.ext rfl ?_
  show (0 : HSpace b) = (β⁻¹ : ℝ) • (0 : HSpace b)
  rw [smul_zero]

/-- The base fuel and its parameter derivative are square integrable for every Gaussian weight. -/
theorem F0_memLp_family {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ β₁ : ℝ, ∀ β, β₁ < β →
    ∀ b : ℝ, 0 < b → MemLp (fun x => ((Dyn.profF ν β x : ℝ) : ℂ)) 2 (ouMeasure b) ∧
      MemLp (fun x => ((refDot (fun s => Dyn.profF ν s x) β : ℝ) : ℂ)) 2 (ouMeasure b) := by
  obtain ⟨β₁, h11, h1⟩ := F0_pt_family
  obtain ⟨β₄, -, h4⟩ := F0_cont_family hν
  refine ⟨max β₁ β₄, fun β hβ b hb => ?_⟩
  obtain ⟨b1, b4⟩ := max_lt_iff.mp hβ
  obtain ⟨c1, c2⟩ := h4 β b4
  constructor
  · exact memLp_poly hb (Complex.continuous_ofReal.comp_continuousOn c1) (k := 3) fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact (h1 β b1.le ν hν x hx.le).1
  · exact memLp_poly hb (Complex.continuous_ofReal.comp_continuousOn c2) (k := 3) fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact (h1 β b1.le ν hν x hx.le).2

/-- The norm of a real function in the Gaussian space as a square root of an integral. -/
lemma norm_toLpOU_real {a : ℝ} {f : ℝ → ℝ} (h : MemLp (fun x => ((f x : ℝ) : ℂ)) 2 (ouMeasure a)) :
    ‖R10.toLpOU a (fun x => ((f x : ℝ) : ℂ))‖ = √(∫ x in Ioi (0 : ℝ), f x ^ 2 * gw a x) := by
  have q1 := (EnergyDom.norm_sq_int h).2
  have e1 : ∫ x in Ioi (0 : ℝ), ‖((f x : ℝ) : ℂ)‖ ^ 2 * gw a x = ∫ x in Ioi (0 : ℝ), f x ^ 2 * gw a x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [e1] at q1
  rw [← q1, Real.sqrt_sq (norm_nonneg _)]

set_option maxHeartbeats 600000 in
/-- `‖F₀‖ + ‖Ḟ₀‖ ≤ N(a)P` in `X²_β`. -/
theorem F0_norm_family : ∃ C : ℝ, 1 ≤ C ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∃ β₁ : ℝ, ∀ β, β₁ < β →
    ‖FimiTwo.refF0At ν β (refA ν β)‖ ≤ C * refA ν β * Dyn.refP ν β ∧
    ‖refF0DotAt ν β (refA ν β)‖ ≤ C * refA ν β * Dyn.refP ν β := by
  obtain ⟨C, hC, β₁, h1⟩ := F0_family canonColdFamily
  obtain ⟨β₃, h3⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨2 * C + 1, by linarith, fun ν hν => ?_⟩
  obtain ⟨β₂, h2⟩ := F0_memLp_family hν
  refine ⟨max (max β₁ β₃) β₂, fun β hβ => ?_⟩
  simp only [max_lt_iff] at hβ
  obtain ⟨⟨b1, b3⟩, b2⟩ := hβ
  have hfac := h3 β b3.le ν hν
  have ha5 : (50000 : ℝ) ≤ refA ν β := hfac.ha
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := hfac.hPb
  have ha0 : 0 < refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := lt_of_lt_of_le (by norm_num) hP8
  obtain ⟨m1, m2⟩ := h2 β b2 (refA ν β) ha0
  have k3 := (h1 β b1.le ν hν).2.2
  have hfin : C * (1 + refA ν β) * Dyn.refP ν β ≤ (2 * C + 1) * refA ν β * Dyn.refP ν β := by
    refine mul_le_mul_of_nonneg_right ?_ hP0.le
    have : C * 1 ≤ C * refA ν β := mul_le_mul_of_nonneg_left (by linarith) hC
    linarith [this]
  have e1 : ∫ x in Ioi (0 : ℝ), Dyn.profF ν β x ^ 2 * gw (refA ν β) x =
      ∫ x in Ioi 0, asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ^ 2 *
        gw (mZero canonK canonK' β ν).2.2.2.1 x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    unfold Dyn.profF; rw [abs_of_pos hx0]; rfl
  have e2 : ∫ x in Ioi (0 : ℝ), refDot (fun s => Dyn.profF ν s x) β ^ 2 * gw (refA ν β) x =
      ∫ x in Ioi 0, (β * deriv (fun s => asmF canonK canonK' s ν (mZero canonK canonK' s ν) x) β) ^ 2 *
        gw (mZero canonK canonK' β ν).2.2.2.1 x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    unfold refDot Dyn.profF; rw [abs_of_pos hx0]; rfl
  rw [← e1, ← e2, ← norm_toLpOU_real m1, ← norm_toLpOU_real m2] at k3
  have n1 : ‖FimiTwo.refF0At ν β (refA ν β)‖ =
      ‖R10.toLpOU (refA ν β) (fun x => ((Dyn.profF ν β x : ℝ) : ℂ))‖ := by
    unfold FimiTwo.refF0At; rw [Prod.norm_def, norm_zero]; exact max_eq_left (norm_nonneg _)
  have n2 : ‖refF0DotAt ν β (refA ν β)‖ =
      ‖R10.toLpOU (refA ν β) (fun x => ((refDot (fun s => Dyn.profF ν s x) β : ℝ) : ℂ))‖ := by
    unfold refF0DotAt; rw [Prod.norm_def, norm_zero]; exact max_eq_left (norm_nonneg _)
  rw [← n1, ← n2] at k3
  have k4 : ‖FimiTwo.refF0At ν β (refA ν β)‖ + ‖refF0DotAt ν β (refA ν β)‖ ≤
      C * (1 + refA ν β) * Dyn.refP ν β := k3
  have p1 := norm_nonneg (FimiTwo.refF0At ν β (refA ν β))
  have p2 := norm_nonneg (refF0DotAt ν β (refA ν β))
  exact ⟨by linarith, by linarith⟩

/-- The inclusion of the Gaussian spaces is injective. -/
lemma incl2_inj {a b : ℝ} (hab : a ≤ b) {U V : H2Space a} (h : incl2 hab U = incl2 hab V) : U = V := by
  have key : ∀ {u v : HSpace a}, inclCLM hab u = inclCLM hab v → u = v := by
    intro u v huv
    refine Lp.ext ?_
    have h1 : (inclCLM hab u : ℝ → ℂ) =ᵐ[ouMeasure b] (u : ℝ → ℂ) := incl_ae hab u
    have h2 : (inclCLM hab v : ℝ → ℂ) =ᵐ[ouMeasure b] (v : ℝ → ℂ) := incl_ae hab v
    rw [huv] at h1
    have h3 : (u : ℝ → ℂ) =ᵐ[ouMeasure b] (v : ℝ → ℂ) := h1.symm.trans h2
    exact (ouMeasure_ac' a).ae_le ((ouMeasure_ac b).ae_le h3)
  exact Prod.ext (key (congrArg Prod.fst h)) (key (congrArg Prod.snd h))

/-- The inclusion of the Gaussian spaces respects the base fuel column. -/
lemma incl2_refF0At {ν β a b : ℝ} (hab : a ≤ b)
    (m1 : MemLp (fun x => ((Dyn.profF ν β x : ℝ) : ℂ)) 2 (ouMeasure a))
    (m2 : MemLp (fun x => ((Dyn.profF ν β x : ℝ) : ℂ)) 2 (ouMeasure b)) :
    incl2 hab (FimiTwo.refF0At ν β a) = FimiTwo.refF0At ν β b := by
  refine Prod.ext ?_ ?_
  · show inclCLM hab (R10.toLpOU a (fun x => ((Dyn.profF ν β x : ℝ) : ℂ))) =
      R10.toLpOU b (fun x => ((Dyn.profF ν β x : ℝ) : ℂ))
    rw [R10.toLpOU_eq_of_memLp m1, R10.toLpOU_eq_of_memLp m2]
    exact incl_toLp hab m1 m2
  · show inclCLM hab (0 : HSpace a) = 0
    exact map_zero _

set_option maxHeartbeats 1000000 in
/-- **The scaling column on the fixed space**: for `β₀, β` large, `F_{a,β}`, read in `X²_{β₀}`, lies in the fixed
domain and the realization of `𝓛_β` maps it to `2a_βF_{a,β} + 2μ_βF_{0,β}`. -/
theorem Fa_fixed_family {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ β₁ : ℝ, ∀ β₀ > β₁, ∀ β > β₁,
    ∀ (D₀ : ProfileCoupledData ν β₀ (refA ν β₀)) (_ : ProfileCoupledData ν β (refA ν β)),
      ∃ h : refColAt ν β (refA ν β₀) ∈ (ouDomain D₀.ha).prod (ouDomain D₀.ha),
        fixedOp D₀ β ⟨_, h⟩ = ((2 * refA ν β : ℝ) : ℂ) • refColAt ν β (refA ν β₀) +
          ((2 * refMu ν β : ℝ) : ℂ) • FimiTwo.refF0At ν β (refA ν β₀) := by
  obtain ⟨β₁, h1⟩ := FimiTwo.linOp_refCol
  obtain ⟨β₂, h2⟩ := refFa_classical
  obtain ⟨β₃, h3⟩ := F0_memLp_family hν
  obtain ⟨β₄, h4⟩ := fixedOp_up hν
  obtain ⟨β₅, h5⟩ := fixedOp_down hν
  refine ⟨max (max β₁ β₂) (max β₃ (max β₄ β₅)), fun β₀ hβ₀ β hβ D₀ D => ?_⟩
  simp only [gt_iff_lt, max_lt_iff] at hβ hβ₀
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hβ
  obtain ⟨-, -, c4, c5⟩ := hβ₀
  obtain ⟨m, hm⟩ := h1 β b1.le ν hν D
  obtain ⟨⟨u₁, u₂, cu⟩, v₁, v₂, cv⟩ := h2 β b2.le ν hν
  have e0 : ∀ b, refColAt ν β b = toX2 b (refFaU ν β) (refFaV ν β) := fun b => rfl
  rcases le_total (refA ν β) (refA ν β₀) with h | h
  · obtain ⟨m', hm'⟩ := h5 β₀ c5.le β b5.le D₀ D h ⟨_, m⟩
    have e1 : incl2 h (refColAt ν β (refA ν β)) = refColAt ν β (refA ν β₀) := by
      rw [e0, e0]; exact incl2_toX2_classical D.ha D₀.ha h cu cv
    have e2 : incl2 h (FimiTwo.refF0At ν β (refA ν β)) = FimiTwo.refF0At ν β (refA ν β₀) :=
      incl2_refF0At h (h3 β b3 _ D.ha).1 (h3 β b3 _ D₀.ha).1
    have m2 : refColAt ν β (refA ν β₀) ∈ (ouDomain D₀.ha).prod (ouDomain D₀.ha) := e1 ▸ m'
    refine ⟨m2, ?_⟩
    have e3 : (⟨refColAt ν β (refA ν β₀), m2⟩ : (ouDomain D₀.ha).prod (ouDomain D₀.ha)) = ⟨_, m'⟩ :=
      Subtype.ext e1.symm
    rw [e3, hm', hm, map_add, map_smul, map_smul, e1, e2]
  · have m2 : refColAt ν β (refA ν β₀) ∈ (ouDomain D₀.ha).prod (ouDomain D₀.ha) := by
      rw [e0]; exact toX2_mem_dom D₀.ha cu cv
    refine ⟨m2, ?_⟩
    obtain ⟨m', hm'⟩ := h4 β₀ c4.le β b4.le D₀ D h ⟨_, m2⟩
    have e1 : incl2 h (refColAt ν β (refA ν β₀)) = refColAt ν β (refA ν β) := by
      rw [e0, e0]; exact incl2_toX2_classical D₀.ha D.ha h cu cv
    have e2 : incl2 h (FimiTwo.refF0At ν β (refA ν β₀)) = FimiTwo.refF0At ν β (refA ν β) :=
      incl2_refF0At h (h3 β b3 _ D₀.ha).1 (h3 β b3 _ D.ha).1
    apply incl2_inj h
    have e3 : (⟨_, m'⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) = ⟨refColAt ν β (refA ν β), m⟩ :=
      Subtype.ext e1
    rw [← hm', e3, hm, map_add, map_smul, map_smul, e1, e2]

set_option maxHeartbeats 1000000 in
/-- **The identity `(uc8:LdotFa)`**: for an eigenrow `ψ` of `𝓛` with eigenvalue `λ`,
`ψ(𝓛̇F_a) = (2a − λ)ψ(Ḟ_a) + 2ȧψ(F_a) + 2μ̇ψ(F₀) + 2μψ(Ḟ₀)`. -/
theorem LdotFa_family {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {B : ℝ}
    (hne : ∀ β ≥ B, Nonempty (ProfileCoupledData ν β (refA ν β))) :
    ∃ β₁ : ℝ, ∀ β, β₁ < β → ∀ D : ProfileCoupledData ν β (refA ν β), ∀ z₀ ∈ nonEig D.linOp,
      ∀ (hm : refColAt ν β (refA ν β) ∈ (ouDomain D.ha).prod (ouDomain D.ha))
        (ψ : H2Space (refA ν β) →L[ℂ] ℂ) (lam : ℂ),
        (∀ w : (ouDomain D.ha).prod (ouDomain D.ha), ψ (D.linOp w) = lam * ψ (w : H2Space (refA ν β))) →
        ψ (opDot D (dom0OfDom D.ha ⟨_, hm⟩)) = (((2 * refA ν β : ℝ) : ℂ) - lam) * ψ (refFaDotAt ν β (refA ν β)) +
          ((2 * (β * deriv (refA ν) β) : ℝ) : ℂ) * ψ (refColAt ν β (refA ν β)) +
          ((2 * (β * deriv (refMu ν) β) : ℝ) : ℂ) * ψ (FimiTwo.refF0At ν β (refA ν β)) +
          ((2 * refMu ν β : ℝ) : ℂ) * ψ (refF0DotAt ν β (refA ν β)) := by
  obtain ⟨β₁, h1⟩ := Fa_fixed_family hν
  obtain ⟨β₂, h2⟩ := F0_deriv_family hν
  obtain ⟨_, β₃, -, -, -, -, h3⟩ := scaling_column_C1 hν
  obtain ⟨β₄, ⟨hA, hMu, -⟩, -⟩ := scale_locally_bounded hν
  obtain ⟨β₅, h5⟩ := opDom_C1 hν
  refine ⟨max (max (max (β₁ + 1) β₂) (max β₃ β₄)) (max (max β₅ B) 1), fun β hβ D z₀ hz₀ hm ψ lam hψ => ?_⟩
  simp only [max_lt_iff] at hβ
  obtain ⟨⟨⟨b1', b2⟩, b3, b4⟩, ⟨b5, bB⟩, b6⟩ := hβ
  have b1 : β₁ < β := by linarith
  have hβ0 : 0 < β := by linarith
  have ha0 := D.ha
  -- the curve in the fixed domain
  have hmem : ∀ t, max (β₁ + 1) B ≤ t → ∃ h : refColAt ν t (refA ν β) ∈ (ouDomain D.ha).prod (ouDomain D.ha),
      fixedOp D t ⟨_, h⟩ = ((2 * refA ν t : ℝ) : ℂ) • refColAt ν t (refA ν β) +
          ((2 * refMu ν t : ℝ) : ℂ) • FimiTwo.refF0At ν t (refA ν β) := by
    intro t ht
    obtain ⟨Dt⟩ := hne t ((le_max_right _ _).trans ht)
    exact h1 β b1 t (lt_of_lt_of_le (lt_add_one _) ((le_max_left _ _).trans ht)) D Dt
  classical
  obtain ⟨w, hw⟩ : ∃ w : ℝ → dom0Submodule D.ha, w = fun t => if ht : max (β₁ + 1) B ≤ t then
    dom0OfDom D.ha ⟨_, (hmem t ht).choose⟩ else 0 := ⟨_, rfl⟩
  have hwe : ∀ t (ht : max (β₁ + 1) B ≤ t), w t = dom0OfDom D.ha ⟨_, (hmem t ht).choose⟩ := fun t ht => by
    rw [hw]; exact dite_eq_left ht
  have hnear : ∀ᶠ t in 𝓝 β, max (β₁ + 1) B ≤ t := by
    filter_upwards [lt_mem_nhds (max_lt b1' bB)] with t ht using le_of_lt ht
  obtain ⟨F, hF⟩ : ∃ F : ℝ → H2Space (refA ν β), F = fun t => refColAt ν t (refA ν β) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → H2Space (refA ν β), G = fun t => FimiTwo.refF0At ν t (refA ν β) := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : H2Space (refA ν β), F' = refFaDotAt ν β (refA ν β) := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G' : H2Space (refA ν β), G' = refF0DotAt ν β (refA ν β) := ⟨_, rfl⟩
  have hFb : refColAt ν β (refA ν β) = F β := by rw [hF]
  have hGb : FimiTwo.refF0At ν β (refA ν β) = G β := by rw [hG]
  have hJ : ∀ᶠ t in 𝓝 β, dom0Incl D.ha (w t) = F t := by
    filter_upwards [hnear] with t ht
    rw [hwe t ht, dom0Incl_dom0OfDom, hF]
  obtain ⟨h, hh⟩ : ∃ h : ℝ → H2Space (refA ν β), h = fun t =>
    ((2 * refA ν t : ℝ) : ℂ) • F t + ((2 * refMu ν t : ℝ) : ℂ) • G t := ⟨_, rfl⟩
  have hAw : ∀ᶠ t in 𝓝 β, opDom D t (w t) = h t := by
    filter_upwards [hnear] with t ht
    rw [hwe t ht, opDom_apply, dom0ToDom_dom0OfDom, hh, hF, hG]
    exact (hmem t ht).choose_spec
  -- derivatives in the fixed space
  have dA : HasDerivAt (refA ν) (deriv (refA ν) β) β :=
    ((hA.contDiffAt (Ici_mem_nhds b4)).differentiableAt one_ne_zero).hasDerivAt
  have dM : HasDerivAt (refMu ν) (deriv (refMu ν) β) β :=
    ((hMu.contDiffAt (Ici_mem_nhds b4)).differentiableAt one_ne_zero).hasDerivAt
  have dF : HasDerivAt F ((β⁻¹ : ℝ) • F') β := by rw [hF, hF']; exact (h3 _ ha0 β b3).1
  have dF0 : HasDerivAt G ((β⁻¹ : ℝ) • G') β := by rw [hG, hG']; exact h2 β b2 _ ha0
  have dh : HasDerivAt h (((2 * refA ν β : ℝ) : ℂ) • ((β⁻¹ : ℝ) • F') +
      ((2 * deriv (refA ν) β : ℝ) : ℂ) • F β +
      (((2 * refMu ν β : ℝ) : ℂ) • ((β⁻¹ : ℝ) • G') + ((2 * deriv (refMu ν) β : ℝ) : ℂ) • G β)) β := by
    rw [hh]
    exact (hasDerivAt_ofReal_smul (dA.const_mul 2) dF).add (hasDerivAt_ofReal_smul (dM.const_mul 2) dF0)
  rw [hGb, ← hF', ← hG']
  clear hF hG hF' hG'
  -- the curve is continuous in the graph norm
  have hOp := (h5 β D).2 β b5
  obtain ⟨R, hR⟩ : ∃ R : H2Space (refA ν β) →L[ℂ] dom0Submodule D.ha,
    R = dom0Lift D.ha (D.res z₀) (D.hres.mem z₀ hz₀) := ⟨_, rfl⟩
  have hRi : ∀ x : dom0Submodule D.ha, R (z₀ • dom0Incl D.ha x - opDom D β x) = x := by
    intro x
    apply dom0Incl_injective D.ha
    have e1 : ∀ y, dom0Incl D.ha (R y) = D.res z₀ y := fun y => by
      rw [hR]; exact congrArg (fun T : H2Space (refA ν β) →L[ℂ] H2Space (refA ν β) => T y)
        (dom0Incl_comp_dom0Lift D.ha (D.res z₀) (D.hres.mem z₀ hz₀))
    rw [e1, opDom_self]
    exact D.hres.left z₀ hz₀ (dom0ToDom D.ha x)
  have hq : ContinuousAt (fun t => z₀ • dom0Incl D.ha (w t) - opDom D t (w t)) β := by
    have c1 : ContinuousAt (fun t => z₀ • F t - h t) β := (dF.continuousAt.const_smul z₀).sub dh.continuousAt
    refine c1.congr ?_
    filter_upwards [hJ, hAw] with t q1 q2
    rw [q1, q2]
  have hwc := graph_cont (J := dom0Incl D.ha) hRi hOp.continuousAt hq
  -- the weak form
  have key := weak_deriv (J := dom0Incl D.ha) (ψ := ψ) (lam := lam) hOp hwc hAw dh
    (dF.congr_of_eventuallyEq hJ) (fun x => by rw [opDom_self]; exact hψ (dom0ToDom D.ha x))
  have hw0 : w β = dom0OfDom D.ha ⟨_, hm⟩ := hwe β hnear.self_of_nhds
  rw [hw0] at key
  have e2 : opDot D (dom0OfDom D.ha ⟨_, hm⟩) = ((β : ℝ) : ℂ) •
      physOpDomDeriv canonK canonK' ν D.ha β (dom0OfDom D.ha ⟨_, hm⟩) := rfl
  rw [e2, map_smul, key, hFb]
  have r1 : ∀ (c : ℝ) (y : H2Space (refA ν β)), ψ (c • y) = (c : ℂ) * ψ y := fun c y => by
    have : c • y = (c : ℂ) • y := rfl
    rw [this, map_smul, smul_eq_mul]
  simp only [map_add, map_smul, r1, smul_eq_mul]
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0.ne'
  push_cast
  field_simp
  ring

end ThermoBlowup.Exact
