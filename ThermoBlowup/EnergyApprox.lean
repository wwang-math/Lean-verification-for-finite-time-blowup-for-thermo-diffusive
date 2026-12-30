import ThermoBlowup.EnergyEn12
import ThermoBlowup.ExactFrameDrift

/-!
# The energy estimates of Lemma `uc8:energy` on the whole domain `D(𝓛)`

For `Y ∈ D(𝓛)` and `g = (λ − 𝓛)Y` with `(1 + x)g ∈ X²` (no continuity of `g`, no growth assumption on `Y`) the
estimates `(uc8:en1)`, `(uc8:en2)`, `(uc8:Dbound)` hold: they are proved for sources `h/(1 + x)` with `h` bounded
and continuous, and both sides are continuous in the graph norm and the norm of `(1 + x)g`.
-/

open Set Filter Topology MeasureTheory Metric Real

namespace ThermoBlowup.EnergyDom

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.AgmonScalar

section Functionals

variable {a : ℝ}

/-- The real part on `L²(m)`. -/
noncomputable def reLp (a : ℝ) : HSpace a →L[ℝ] Lp ℝ 2 (ouMeasure a) :=
  Complex.reCLM.compLpL 2 (ouMeasure a)

/-- `∫_0^∞ (Re U)²m`. -/
noncomputable def reSq (U : HSpace a) : ℝ := ‖reLp a U‖ ^ 2

lemma reLp_ae {U : HSpace a} {u : ℝ → ℂ} (h : (U : ℝ → ℂ) =ᵐ[ouMeasure a] u) :
    (reLp a U : ℝ → ℝ) =ᵐ[ouMeasure a] fun x => (u x).re := by
  filter_upwards [Complex.reCLM.coeFn_compLpL (p := 2) (μ := ouMeasure a) U, h] with x h1 h2
  rw [← h2]; exact h1

lemma reSq_eq {U : HSpace a} {u : ℝ → ℂ} (h : (U : ℝ → ℂ) =ᵐ[ouMeasure a] u) :
    reSq U = ∫ x in Ioi (0 : ℝ), (u x).re ^ 2 * gw a x := by
  unfold reSq
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have h1 : ∫ x, inner ℝ ((reLp a U : ℝ → ℝ) x) ((reLp a U : ℝ → ℝ) x) ∂(ouMeasure a) =
      ∫ x, (u x).re ^ 2 ∂(ouMeasure a) := by
    refine integral_congr_ae ?_
    filter_upwards [reLp_ae h] with x hx
    rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [h1, integral_ouMeasure_real]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [ouW_eq_gw]; ring

lemma reSq_int {U : HSpace a} {u : ℝ → ℂ} (h : (U : ℝ → ℂ) =ᵐ[ouMeasure a] u) :
    IntegrableOn (fun x => (u x).re ^ 2 * gw a x) (Ioi 0) := by
  have hm : MemLp (fun x => (u x).re) 2 (ouMeasure a) := (memLp_congr_ae (reLp_ae h)).mp (Lp.memLp _)
  have hm' : MemLp (fun x => (((u x).re : ℝ) : ℂ)) 2 (ouMeasure a) := hm.ofReal
  refine (norm_sq_int hm').1.congr_fun (fun x _ => ?_) measurableSet_Ioi
  dsimp only
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma reSq_nonneg (U : HSpace a) : 0 ≤ reSq U := sq_nonneg _

lemma continuous_reSq : Continuous (reSq (a := a)) := ((reLp a).continuous.norm).pow 2

/-- `∫_0^∞ M|Re U||Re V|m`. -/
noncomputable def reReact (M : Mult) (U V : HSpace a) : ℝ :=
  inner ℝ (|reLp a (M.op U)|) (|reLp a V|)

lemma continuous_reReact (M : Mult) : Continuous fun p : HSpace a × HSpace a => reReact M p.1 p.2 := by
  have habs : Continuous fun f : Lp ℝ 2 (ouMeasure a) => |f| := by
    have h : (fun f : Lp ℝ 2 (ouMeasure a) => |f|) = fun f => f ⊔ -f := rfl
    rw [h]; exact continuous_id.sup continuous_neg
  exact (habs.comp ((reLp a).continuous.comp (M.op.continuous.comp continuous_fst))).inner
    (habs.comp ((reLp a).continuous.comp continuous_snd))

lemma reReact_eq (M : Mult) (hM : ∀ x, 0 ≤ M.f x) {U V : HSpace a} {u v : ℝ → ℂ}
    (hU : (U : ℝ → ℂ) =ᵐ[ouMeasure a] u) (hV : (V : ℝ → ℂ) =ᵐ[ouMeasure a] v) :
    reReact M U V = ∫ x in Ioi (0 : ℝ), M.f x * (|(u x).re| * |(v x).re|) * gw a x := by
  unfold reReact
  rw [L2.inner_def]
  have hMU : (M.op U : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (M.f x : ℂ) * u x := by
    filter_upwards [M.op_ae U, hU] with x h1 h2
    rw [h1, h2]
  have h1 : ∫ x, inner ℝ (((|reLp a (M.op U)| : Lp ℝ 2 (ouMeasure a)) : ℝ → ℝ) x)
      (((|reLp a V| : Lp ℝ 2 (ouMeasure a)) : ℝ → ℝ) x) ∂(ouMeasure a) =
      ∫ x, M.f x * (|(u x).re| * |(v x).re|) ∂(ouMeasure a) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_abs (reLp a (M.op U)), Lp.coeFn_abs (reLp a V), reLp_ae hMU, reLp_ae hV]
      with x k1 k2 k3 k4
    rw [k1, k2, k3, k4, Complex.re_ofReal_mul, abs_mul, abs_of_nonneg (hM x)]
    show |(v x).re| * (M.f x * |(u x).re|) = _
    ring
  rw [h1, integral_ouMeasure_real]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [ouW_eq_gw]; ring

/-- The multiplier `E1_{x > ξ}`. -/
noncomputable def cutMult {E : ℝ → ℝ} (hE : Continuous E) {KE : ℝ} (hEb : ∀ x, 0 ≤ E x ∧ E x ≤ KE) (ξ : ℝ) :
    Mult where
  f := (Ioi ξ).indicator E
  meas := hE.measurable.indicator measurableSet_Ioi
  K := KE
  K0 := (hEb 0).1.trans (hEb 0).2
  bound := fun x => by
    by_cases hx : x ∈ Ioi ξ
    · rw [indicator_of_mem hx, abs_of_nonneg (hEb x).1]; exact (hEb x).2
    · rw [indicator_of_notMem hx, abs_zero]; exact (hEb 0).1.trans (hEb 0).2

lemma cutMult_nonneg {E : ℝ → ℝ} (hE : Continuous E) {KE : ℝ} (hEb : ∀ x, 0 ≤ E x ∧ E x ≤ KE) (ξ x : ℝ) :
    0 ≤ (cutMult hE hEb ξ).f x := indicator_nonneg (fun x _ => (hEb x).1) x

lemma cutMult_int {E : ℝ → ℝ} (hE : Continuous E) {KE : ℝ} (hEb : ∀ x, 0 ≤ E x ∧ E x ≤ KE) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (F : ℝ → ℝ) : ∫ x in Ioi (0 : ℝ), (cutMult hE hEb ξ).f x * F x = ∫ x in Ioi ξ, E x * F x := by
  have h1 : ∀ x, (cutMult hE hEb ξ).f x * F x = (Ioi ξ).indicator (fun x => E x * F x) x := fun x => by
    show (Ioi ξ).indicator E x * F x = _
    by_cases hx : x ∈ Ioi ξ
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  simp_rw [h1]
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, sup_eq_right.mpr hξ]

end Functionals

section Dom

variable {ν β a : ℝ}

/-- The class of `x·û` for `u ∈ D(A₁)`. -/
noncomputable def xLp (ha : 0 < a) (u : ouDomain ha) : HSpace a :=
  (ouRep_moment_L2 ha u).1.toLp fun x : ℝ => (x : ℂ) * ouRep ha (u : HSpace a) x

lemma xLp_ae (ha : 0 < a) (u : ouDomain ha) :
    (xLp ha u : ℝ → ℂ) =ᵐ[ouMeasure a] fun x : ℝ => (x : ℂ) * ouRep ha (u : HSpace a) x :=
  (ouRep_moment_L2 ha u).1.coeFn_toLp

/-- The three estimates of Lemma `uc8:energy` for `(u, v)` with source classes: `Gu, Gv` (source), `Xu, Xv` (source times
`x`), `Wu, Wv` (source times `1 + x`). -/
def EnergyClasses {ha : 0 < a} (M : Mult) (ν P N₀ N₁ lam : ℝ) (U V : ouDomain ha) (Gu Gv Xu Xv Wu Wv : HSpace a)
    (Y : ℝ) : Prop :=
  (lam / 4 * (reSq (U : HSpace a) + reSq (V : HSpace a)) + ν * (reSq (dLp ha U) + reSq (dLp ha V)) ≤
      √(reSq Gu + reSq Gv) * √(reSq (U : HSpace a) + reSq (V : HSpace a)) +
        (N₀ * Y ^ 2 + (ν⁻¹ + 1) * reReact M (U : HSpace a) (V : HSpace a))) ∧
  (lam / 4 * (reSq (xLp ha U) + reSq (xLp ha V)) + ν * (reSq (dilOp ha U) + reSq (dilOp ha V)) ≤
      √(reSq Xu + reSq Xv) * √(reSq (xLp ha U) + reSq (xLp ha V)) +
        (reSq (U : HSpace a) + reSq (V : HSpace a)) +
        (N₀ * Y ^ 2 + (ν⁻¹ + 1) * reReact M (xLp ha U) (xLp ha V))) ∧
  √(reSq (xLp ha U) + reSq (xLp ha V)) + √(reSq (dilOp ha U) + reSq (dilOp ha V)) ≤
    N₁ * (√(reSq Wu + reSq Wv) + √(reSq (U : HSpace a) + reSq (V : HSpace a)) + P * Y)

set_option maxHeartbeats 4000000 in
/-- **The three estimates for continuous sources.** -/
theorem dom_energy_at (D : ProfileCoupledData ν β a) (hν2 : ν < 1) (hEc : Continuous D.prof.E)
    (hFc : Continuous D.prof.F) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ x → D.prof.F x = D.prof.E x * f x) {K P : ℝ}
    (hU : UC8Energy K a ν D.prof.μ P D.prof.E f) (ha1 : 1 ≤ a) (hξ : 0 ≤ 1 + (K * log P - innerC0) / P)
    {lam : ℝ} (hlam : 9 / 10 * a ≤ lam)
    (w : (ouDomain D.ha).prod (ouDomain D.ha)) {g : H2Space a}
    (hw : (lam : ℂ) • (w : H2Space a) - D.linOp w = g) {gu gv : ℝ → ℂ} (cgu : ContinuousOn gu (Ici 0))
    (cgv : ContinuousOn gv (Ici 0)) (hgu : (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] gu)
    (hgv : (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] gv) (mgu : MemLp (fun x => ((1 + x : ℝ) : ℂ) * gu x) 2 (ouMeasure a))
    (mgv : MemLp (fun x => ((1 + x : ℝ) : ℂ) * gv x) 2 (ouMeasure a)) {Ys Ye : ℝ}
    (hYs : ∀ x, 0 ≤ x → |innerC0 + P * (x - 1)| ≤ K * log P →
      |(ouRep D.ha (w : H2Space a).1 x).re| + |(ouRep D.ha (w : H2Space a).2 x).re| ≤ Ys)
    (hYe : √(reSq ((D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (w : H2Space a).1)) ≤ a ^ (1 / 4 : ℝ) * Ye)
    {U1 U2 : ouDomain D.ha} (e1 : (U1 : HSpace a) = (w : H2Space a).1) (e2 : (U2 : HSpace a) = (w : H2Space a).2)
    {Xu Xv Wu Wv : HSpace a} (hXu : (Xu : ℝ → ℂ) =ᵐ[ouMeasure a] fun x : ℝ => (x : ℂ) * gu x)
    (hXv : (Xv : ℝ → ℂ) =ᵐ[ouMeasure a] fun x : ℝ => (x : ℂ) * gv x)
    (hWu : (Wu : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((1 + x : ℝ) : ℂ) * gu x)
    (hWv : (Wv : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((1 + x : ℝ) : ℂ) * gv x) :
    EnergyClasses (cutMult hEc (fun x => ⟨D.prof.hE0 x, D.prof.hEb x⟩) (1 + (K * log P - innerC0) / P)) ν P
      (energyN0 K a) (8 * (1 + (energyN0 K a + 12 * a ^ (1 / 4 : ℝ)))) lam U1 U2 g.1 g.2 Xu Xv Wu Wv (Ys + Ye) := by
  have ha := D.ha
  have hν1 := D.hν1
  have hν0 : 0 < ν := by linarith
  obtain ⟨c1, c2, c3, c4⟩ := BurnRows.coupled_res_classical D.prof ha hν1 hν2 hν0 hEc hFc w (z := (lam : ℂ)) hw
    cgu cgv hgu hgv
  obtain ⟨u, hu⟩ : ∃ u, u = ouRep ha (w : H2Space a).1 := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u, u = ouRepD ha (w : H2Space a).1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ u, u = ouRep ha (w : H2Space a).2 := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ u, u = ouRepD ha (w : H2Space a).2 := ⟨_, rfl⟩
  simp only [← hu, ← hu', ← hv, ← hv'] at c1 c2 c3 c4
  have o1 := ouRep_domain ha U1
  have o2 := ouRep_domain ha U2
  have s1 := ouRep_spec ha (mem_formDomain_of_ouDomain ha U1)
  have s2 := ouRep_spec ha (mem_formDomain_of_ouDomain ha U2)
  have m1 := (ouRepD_L2 ha U1).1
  have m2 := (ouRepD_L2 ha U2).1
  have x1 := (ouRep_moment_L2 ha U1).1
  have x2 := (ouRep_moment_L2 ha U2).1
  have d1 := dilOp_ae ha U1
  have d2 := dilOp_ae ha U2
  have t1 := dLp_ae ha U1
  have t2 := dLp_ae ha U2
  have y1 := xLp_ae ha U1
  have y2 := xLp_ae ha U2
  rw [e1, ← hu] at x1
  rw [e2, ← hv] at x2
  rw [e1, ← hu'] at o1 m1 d1 t1
  rw [e2, ← hv'] at o2 m2 d2 t2
  have s1' : ((U1 : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a] u := by rw [hu, ← e1]; exact s1.2.1
  have s2' : ((U2 : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a] v := by rw [hv, ← e2]; exact s2.2.1
  have y1' : (xLp ha U1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x : ℝ => (x : ℂ) * u x := by rw [hu, ← e1]; exact y1
  have y2' : (xLp ha U2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x : ℝ => (x : ℂ) * v x := by rw [hv, ← e2]; exact y2
  have mu : MemLp u 2 (ouMeasure a) := (memLp_congr_ae s1').mp (Lp.memLp _)
  have mv : MemLp v 2 (ouMeasure a) := (memLp_congr_ae s2').mp (Lp.memLp _)
  have dm1 : MemLp (fun x : ℝ => (x : ℂ) * u' x) 2 (ouMeasure a) := (memLp_congr_ae d1).mp (Lp.memLp _)
  have dm2 : MemLp (fun x : ℝ => (x : ℂ) * v' x) 2 (ouMeasure a) := (memLp_congr_ae d2).mp (Lp.memLp _)
  have cu : ContinuousOn u (Ici 0) := by rw [hu, ← e1]; exact s1.1
  have cv : ContinuousOn v (Ici 0) := by rw [hv, ← e2]; exact s2.1
  have hgw : ∀ x, 0 < gw a x := fun x => gw_pos a x
  obtain ⟨iu, -⟩ := norm_sq_int mu
  obtain ⟨iv, -⟩ := norm_sq_int mv
  obtain ⟨iu', -⟩ := norm_sq_int m1
  obtain ⟨iv', -⟩ := norm_sq_int m2
  obtain ⟨ixu, -⟩ := norm_sq_int x1
  obtain ⟨ixv, -⟩ := norm_sq_int x2
  obtain ⟨idu, -⟩ := norm_sq_int dm1
  obtain ⟨idv, -⟩ := norm_sq_int dm2
  obtain ⟨igu, -⟩ := norm_sq_int mgu
  obtain ⟨igv, -⟩ := norm_sq_int mgv
  have hEb : ∀ x, 0 < x → 0 ≤ D.prof.E x ∧ D.prof.E x ≤ D.prof.KE := fun x _ => ⟨D.prof.hE0 x, D.prof.hEb x⟩
  have cgw : ContinuousOn (gw a) (Ici 0) := (continuous_gw a).continuousOn
  have cu' := o1.1
  have cv' := o2.1
  -- the real parts
  have hL : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => Complex.re_ofReal_mul r z
  have hLs : ∀ z : ℂ, z.re ^ 2 ≤ ‖z‖ ^ 2 := fun z => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2
  have cL : ∀ {h : ℝ → ℂ}, ContinuousOn h (Ici 0) → ContinuousOn (fun x => (h x).re) (Ici 0) := fun hh =>
    Complex.continuous_re.comp_continuousOn hh
  have dL : ∀ {h : ℝ → ℂ} {h' : ℂ} {x : ℝ}, HasDerivAt h h' x → HasDerivAt (fun x => (h x).re) h'.re x := fun hh =>
    comp_hasDerivAt Complex.reCLM hh
  obtain ⟨u2, hu2⟩ : ∃ u2 : ℝ → ℝ, u2 = fun x => ν⁻¹ * (a * x * (u' x).re +
    (lam - D.prof.μ + D.prof.E x) * (u x).re + D.prof.F x * (v x).re - (gu x).re) := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ v2 : ℝ → ℝ, v2 = fun x => a * x * (v' x).re + lam * (v x).re -
    ν⁻¹ * D.prof.E x * (u x).re - ν⁻¹ * D.prof.F x * (v x).re - (gv x).re := ⟨_, rfl⟩
  have cu2 : ContinuousOn u2 (Ici 0) := by
    rw [hu2]
    exact continuousOn_const.mul ((((((continuousOn_const.mul continuousOn_id).mul (cL cu')).add
      ((continuousOn_const.add hEc.continuousOn).mul (cL cu))).add (hFc.continuousOn.mul (cL cv)))).sub
        (cL cgu))
  have cv2 : ContinuousOn v2 (Ici 0) := by
    rw [hv2]
    exact ((((((continuousOn_const.mul continuousOn_id).mul (cL cv')).add (continuousOn_const.mul (cL cv))).sub
      ((continuousOn_const.mul hEc.continuousOn).mul (cL cu))).sub
        ((continuousOn_const.mul hFc.continuousOn).mul (cL cv)))).sub (cL cgv)
  have k1 : ∀ x, 0 < x → HasDerivAt (fun x => (u' x).re) (u2 x) x := fun x hx =>
    (dL (c3 x hx)).congr_deriv (by
      have e : (ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * u' x + ((lam : ℂ) - (D.prof.μ : ℂ) + (D.prof.E x : ℂ)) * u x +
          (D.prof.F x : ℂ) * v x - gu x) = ((ν⁻¹ : ℝ) : ℂ) * (((a * x : ℝ) : ℂ) * u' x +
          ((lam - D.prof.μ + D.prof.E x : ℝ) : ℂ) * u x + (D.prof.F x : ℂ) * v x - gu x) := by
        push_cast; ring
      rw [e, hL, Complex.sub_re, Complex.add_re, Complex.add_re, hL, hL, hL, hu2])
  have k2 : ∀ x, 0 < x → HasDerivAt (fun x => (v' x).re) (v2 x) x := fun x hx =>
    (dL (c4 x hx)).congr_deriv (by
      rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, Complex.add_re, hL, hL, hL, hL, hv2])
  have z1 : (u' 0).re = 0 := by rw [o1.2.1, Complex.zero_re]
  have z2 : (v' 0).re = 0 := by rw [o2.2.1, Complex.zero_re]
  have q1 : ∀ x, 0 < x → lam * (u x).re - (ν * u2 x - a * x * (u' x).re) - D.prof.μ * (u x).re +
      D.prof.E x * ((u x).re + f x * (v x).re) = (gu x).re := fun x hx => by
    rw [hu2]; dsimp only
    have h5 : D.prof.F x = D.prof.E x * f x := hf x hx.le
    rw [h5]; field_simp; ring
  have q2 : ∀ x, 0 < x → lam * (v x).re - (v2 x - a * x * (v' x).re) -
      ν⁻¹ * D.prof.E x * ((u x).re + f x * (v x).re) = (gv x).re := fun x hx => by
    rw [hv2]; dsimp only
    have h5 : D.prof.F x = D.prof.E x * f x := hf x hx.le
    rw [h5]; ring
  have i0 : IntegrableOn (fun x => ((u x).re ^ 2 + (v x).re ^ 2) * gw a x) (Ioi 0) :=
    int_dom (iu.add iv) ((((cL cu).pow 2).add ((cL cv).pow 2)).mul cgw) fun x _ =>
      ⟨mul_nonneg (by positivity) (hgw x).le, by
        simp only [Pi.add_apply]; rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (add_le_add (hLs _) (hLs _)) (hgw x).le⟩
  have i1 : IntegrableOn (fun x => x ^ 2 * ((u x).re ^ 2 + (v x).re ^ 2) * gw a x) (Ioi 0) :=
    int_dom (ixu.add ixv) (((continuousOn_id.pow 2).mul (((cL cu).pow 2).add ((cL cv).pow 2))).mul cgw)
      fun x _ => ⟨mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (hgw x).le, by
        simp only [Pi.add_apply]; rw [← add_mul, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, ← mul_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (hLs _) (hLs _))
          (sq_nonneg _)) (hgw x).le⟩
  have i2 : IntegrableOn (fun x => ((u' x).re ^ 2 + (v' x).re ^ 2) * gw a x) (Ioi 0) :=
    int_dom (iu'.add iv') ((((cL cu').pow 2).add ((cL cv').pow 2)).mul cgw) fun x _ =>
      ⟨mul_nonneg (by positivity) (hgw x).le, by
        simp only [Pi.add_apply]; rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (add_le_add (hLs _) (hLs _)) (hgw x).le⟩
  have i3 : IntegrableOn (fun x => x ^ 2 * ((u' x).re ^ 2 + (v' x).re ^ 2) * gw a x) (Ioi 0) :=
    int_dom (idu.add idv) (((continuousOn_id.pow 2).mul (((cL cu').pow 2).add ((cL cv').pow 2))).mul cgw)
      fun x _ => ⟨mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (hgw x).le, by
        simp only [Pi.add_apply]; rw [← add_mul, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, ← mul_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (hLs _) (hLs _))
          (sq_nonneg _)) (hgw x).le⟩
  have i4 : IntegrableOn (fun x => (1 + x) ^ 2 * ((gu x).re ^ 2 + (gv x).re ^ 2) * gw a x) (Ioi 0) :=
    int_dom (igu.add igv) ((((continuousOn_const.add continuousOn_id).pow 2).mul (((cL cgu).pow 2).add
      ((cL cgv).pow 2))).mul cgw)
      fun x _ => ⟨mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (hgw x).le, by
        simp only [Pi.add_apply]; rw [← add_mul, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, ← mul_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (hLs _) (hLs _))
          (sq_nonneg _)) (hgw x).le⟩
  have hYs' : ∀ x, 0 ≤ x → |innerC0 + P * (x - 1)| ≤ K * log P → |(u x).re| + |(v x).re| ≤ Ys := fun x hx hx' => by
    rw [hu, hv]; exact hYs x hx hx'
  have hSEae : ((D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (w : H2Space a).1 : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((Real.sqrt (D.prof.E x) : ℝ) : ℂ) * u x := by
    filter_upwards [D.prof.SE.op_ae (w : H2Space a).1, s1'] with x h1 h2
    rw [h1, ← e1, h2]; rfl
  have hYe' : √(∫ x in Ioi 0, D.prof.E x * (u x).re ^ 2 * gw a x) ≤ a ^ (1 / 4 : ℝ) * Ye := by
    rw [reSq_eq hSEae] at hYe
    refine le_trans (le_of_eq (congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_))) hYe
    rw [hL, mul_pow, Real.sq_sqrt (D.prof.hE0 x)]
  obtain ⟨hA, hB⟩ := energy_dom_en12 hU ha1 hν0 hν2.le hξ hEb hEc.continuousOn hlam (u := fun x => (u x).re)
    (u1 := fun x => (u' x).re) (u2 := u2) (v := fun x => (v x).re) (v1 := fun x => (v' x).re) (v2 := v2)
    (gu := fun x => (gu x).re) (gv := fun x => (gv x).re) (Ys := Ys) (Ye := Ye)
    (fun x hx => dL (c1 x hx)) k1 (fun x hx => dL (c2 x hx)) k2
    (cL cu) (cL cu') cu2 (cL cv) (cL cv') cv2 (cL cgu) (cL cgv) z1 z2 q1 q2 i0 i1 i2 i3 i4 hYs' hYe'
  have hC := energy_dom_real hU ha1 hν0 hν2.le hEb hEc.continuousOn hlam (u := fun x => (u x).re)
    (u1 := fun x => (u' x).re) (u2 := u2) (v := fun x => (v x).re) (v1 := fun x => (v' x).re) (v2 := v2)
    (gu := fun x => (gu x).re) (gv := fun x => (gv x).re) (Ys := Ys) (Ye := Ye)
    (fun x hx => dL (c1 x hx)) k1 (fun x hx => dL (c2 x hx)) k2
    (cL cu) (cL cu') cu2 (cL cv) (cL cv') cv2 (cL cgu) (cL cgv) z1 z2 q1 q2 i0 i1 i2 i3 i4 hYs' hYe'
  -- the integrals as class functionals
  have spl : ∀ {y z : ℝ → ℂ} {Y Z : HSpace a}, (Y : ℝ → ℂ) =ᵐ[ouMeasure a] y → (Z : ℝ → ℂ) =ᵐ[ouMeasure a] z →
      ∫ x in Ioi (0 : ℝ), ((y x).re ^ 2 + (z x).re ^ 2) * gw a x = reSq Y + reSq Z := by
    intro y z Y Z hy hz
    rw [reSq_eq hy, reSq_eq hz, ← integral_add]
    · exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
    · exact reSq_int hy
    · exact reSq_int hz
  have hx2 : ∀ (r : ℝ) (y z : ℂ), ((r : ℂ) * y).re ^ 2 + ((r : ℂ) * z).re ^ 2 = r ^ 2 * (y.re ^ 2 + z.re ^ 2) :=
    fun r y z => by rw [hL, hL]; ring
  have hx1 : ∀ (r : ℝ) (y : ℂ), ((r : ℂ) * y).re ^ 2 = r ^ 2 * y.re ^ 2 := fun r y => by rw [hL]; ring
  have n1 := spl s1' s2'
  have n2 := spl y1' y2'
  have n3 := spl hgu hgv
  have n4 := spl hXu hXv
  have n5 := spl hWu hWv
  simp only [hx2] at n2 n4 n5
  have n6 := reSq_eq t1
  have n7 := reSq_eq t2
  have n8 := reSq_eq d1
  have n9 := reSq_eq d2
  simp only [hx1] at n8 n9
  have r1 : energyHw a ν K P (fun _ => 1) D.prof.E (fun x => (u x).re) (fun x => (v x).re) = (ν⁻¹ + 1) *
      reReact (cutMult hEc (fun x => ⟨D.prof.hE0 x, D.prof.hEb x⟩) (1 + (K * log P - innerC0) / P))
        (U1 : HSpace a) (U2 : HSpace a) := by
    rw [reReact_eq _ (cutMult_nonneg _ _ _) s1' s2']
    unfold energyHw
    simp only [mul_assoc]
    rw [cutMult_int _ _ hξ]
    simp only [one_mul]
  have r2 : energyHw a ν K P (fun x => x ^ 2) D.prof.E (fun x => (u x).re) (fun x => (v x).re) = (ν⁻¹ + 1) *
      reReact (cutMult hEc (fun x => ⟨D.prof.hE0 x, D.prof.hEb x⟩) (1 + (K * log P - innerC0) / P))
        (xLp ha U1) (xLp ha U2) := by
    rw [reReact_eq _ (cutMult_nonneg _ _ _) y1' y2']
    unfold energyHw
    simp only [mul_assoc]
    rw [cutMult_int _ _ hξ]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [hL, hL, abs_mul, abs_mul]
    calc x ^ 2 * (D.prof.E x * (|(u x).re| * (|(v x).re| * gw a x))) =
          |x| ^ 2 * (D.prof.E x * (|(u x).re| * (|(v x).re| * gw a x))) := by rw [sq_abs]
      _ = _ := by ring
  unfold EnergyClasses
  rw [← n1, ← n2, ← n3, ← n4, ← n5, n6, n7, n8, n9, ← r1, ← r2]
  exact ⟨hA, hB, hC⟩

end Dom

/-! ### Convergence in the graph norm -/

section Graph

variable {a : ℝ}

lemma xLp_sub (ha : 0 < a) (u v : ouDomain ha) : xLp ha (u - v) = xLp ha u - xLp ha v := by
  apply Lp.ext
  have fu := mem_formDomain_of_ouDomain ha u
  have fv := mem_formDomain_of_ouDomain ha v
  have fuv := mem_formDomain_of_ouDomain ha (u - v)
  filter_upwards [xLp_ae ha (u - v), xLp_ae ha u, xLp_ae ha v, Lp.coeFn_sub (xLp ha u) (xLp ha v),
    CentralCol.ae_pos_ouMeasure a] with x h1 h2 h3 h4 hx
  rw [h1, h4, Pi.sub_apply, h2, h3, ← mul_sub]
  congr 1
  exact BurnRows.ouRep_sub_of_mem' ha fu fv fuv hx.le

lemma dLp_sub (ha : 0 < a) (u v : ouDomain ha) : dLp ha (u - v) = dLp ha u - dLp ha v := by
  apply Lp.ext
  have heq : u - v = u + (-1 : ℂ) • v := by rw [neg_one_smul ℂ v, sub_eq_add_neg]
  filter_upwards [dLp_ae ha (u - v), dLp_ae ha u, dLp_ae ha v, Lp.coeFn_sub (dLp ha u) (dLp ha v),
    CentralCol.ae_pos_ouMeasure a] with x h1 h2 h3 h4 hx
  rw [h1, h4, Pi.sub_apply, h2, h3, heq, CentralSp.ouRepD_add_of_ouDomain ha u ((-1 : ℂ) • v) hx.le,
    CentralSp.ouRepD_smul_of_ouDomain ha (-1 : ℂ) v hx.le]
  ring

lemma norm_xLp_sq (ha : 0 < a) (u : ouDomain ha) :
    ‖xLp ha u‖ ^ 2 ≤ (4 + 2 * a) / a ^ 2 * (‖(u : HSpace a)‖ ^ 2 + ‖ouGen ha u‖ ^ 2) := by
  have h1 := CentralSp.moment_sq_le_formNormSq ha u
  have h2 := formNormSq_le_graph_sq ha u
  have e : ‖xLp ha u‖ ^ 2 = ∫ x : ℝ, ‖(x : ℂ) * ouRep ha (u : HSpace a) x‖ ^ 2 ∂(ouMeasure a) := by
    unfold xLp
    rw [← R10.toLpOU_eq_of_memLp (ouRep_moment_L2 ha u).1, FastCol.norm_toLpOU_sq (ouRep_moment_L2 ha u).1]
  rw [e, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h3 := sq_nonneg ‖ouGen ha u‖
  nlinarith

lemma norm_dLp_sq (ha : 0 < a) (u : ouDomain ha) :
    ‖dLp ha u‖ ^ 2 ≤ ‖(u : HSpace a)‖ ^ 2 + ‖ouGen ha u‖ ^ 2 := by
  have h2 := formNormSq_le_graph_sq ha u
  have e : ‖dLp ha u‖ ^ 2 = formNormSq ha (u : HSpace a) := by
    unfold dLp
    rw [← R10.toLpOU_eq_of_memLp (ouRepD_L2 ha u).1, FastCol.norm_toLpOU_sq (ouRepD_L2 ha u).1]
    exact (ouRepD_L2 ha u).2
  rw [e]; exact h2

/-- Convergence in the graph norm. -/
structure GraphTendsto {ha : 0 < a} (U : ℕ → ouDomain ha) (V : ouDomain ha) : Prop where
  val : Tendsto (fun n => (U n : HSpace a)) atTop (𝓝 (V : HSpace a))
  gen : Tendsto (fun n => ouGen ha (U n)) atTop (𝓝 (ouGen ha V))

lemma tendsto_of_sq {E : Type*} [NormedAddCommGroup E] {F : ℕ → E} {G : E} {C : ℝ} {b : ℕ → ℝ}
    (h : ∀ n, ‖F n - G‖ ^ 2 ≤ C * b n) (hb : Tendsto b atTop (𝓝 0)) : Tendsto F atTop (𝓝 G) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun n => √(C * b n)) atTop (𝓝 0) := by
    have := (hb.const_mul C).sqrt
    rwa [mul_zero, Real.sqrt_zero] at this
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => Real.le_sqrt_of_sq_le (h n)) h1

variable {ha : 0 < a} {U : ℕ → ouDomain ha} {V : ouDomain ha}

lemma GraphTendsto.sq (h : GraphTendsto U V) :
    Tendsto (fun n => ‖((U n - V : ouDomain ha) : HSpace a)‖ ^ 2 + ‖ouGen ha (U n - V)‖ ^ 2) atTop (𝓝 0) := by
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp h.val).pow 2
  have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp h.gen).pow 2
  have h3 := h1.add h2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h3
  refine h3.congr fun n => ?_
  have e : ouGen ha (U n - V) = ouGen ha (U n) - ouGen ha V := by
    have heq : U n - V = U n + (-1 : ℂ) • V := by rw [neg_one_smul ℂ V, sub_eq_add_neg]
    rw [heq, ouGen_add, ouGen_smul, neg_one_smul, sub_eq_add_neg]
  rw [e]; rfl

lemma GraphTendsto.x (h : GraphTendsto U V) : Tendsto (fun n => xLp ha (U n)) atTop (𝓝 (xLp ha V)) :=
  tendsto_of_sq (fun n => by rw [← xLp_sub]; exact norm_xLp_sq ha _) h.sq

lemma GraphTendsto.d (h : GraphTendsto U V) : Tendsto (fun n => dLp ha (U n)) atTop (𝓝 (dLp ha V)) :=
  tendsto_of_sq (C := 1) (fun n => by rw [← dLp_sub, one_mul]; exact norm_dLp_sq ha _) h.sq

lemma GraphTendsto.dil (h : GraphTendsto U V) : Tendsto (fun n => dilOp ha (U n)) atTop (𝓝 (dilOp ha V)) := by
  refine tendsto_of_sq (C := (2 / a) ^ 2) (fun n => ?_) h.sq
  rw [← CentralSp.dilOp_sub]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_dilOp_le ha (U n - V)) 2
  rw [mul_pow] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _))

/-- Uniform convergence of the values on compact sets. -/
lemma GraphTendsto.unif (h : GraphTendsto U V) (X : ℝ) : ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ n x, 0 ≤ x → x ≤ X → ‖ouRep ha (U n : HSpace a) x‖ ≤ ‖ouRep ha (V : HSpace a) x‖ + δ n ∧
      |(ouRep ha (U n : HSpace a) x).re| ≤ |(ouRep ha (V : HSpace a) x).re| + δ n := by
  obtain ⟨B, hB⟩ : ∃ B, B = Real.exp (a * (X + 1) ^ 2 / 4) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, s = fun n => ‖((U n - V : ouDomain ha) : HSpace a)‖ ^ 2 + ‖ouGen ha (U n - V)‖ ^ 2 :=
    ⟨_, rfl⟩
  have hs0 : ∀ n, 0 ≤ s n := fun n => by rw [hs]; positivity
  have hsq : Tendsto (fun n => √(s n)) atTop (𝓝 0) := by
    have := h.sq.sqrt; rw [Real.sqrt_zero] at this; rw [hs]; exact this
  refine ⟨fun n => 2 * √2 * (√(s n) + √(s n)) * B, ?_, fun n x hx0 hxX => ?_⟩
  · have := ((hsq.add hsq).const_mul (2 * √2)).mul_const B
    simpa using this
  · have fu := mem_formDomain_of_ouDomain ha (U n)
    have fv := mem_formDomain_of_ouDomain ha V
    have fuv := mem_formDomain_of_ouDomain ha (U n - V)
    have e : ouRep ha (U n : HSpace a) x = ouRep ha (V : HSpace a) x + ouRep ha ((U n - V : ouDomain ha) : HSpace a) x := by
      have h1 : ouRep ha ((U n - V : ouDomain ha) : HSpace a) x =
          ouRep ha (U n : HSpace a) x - ouRep ha (V : HSpace a) x := BurnRows.ouRep_sub_of_mem' ha fu fv fuv hx0
      rw [h1]; ring
    have h2 := norm_ouRep_le ha fuv hx0
    have h3 : ‖((U n - V : ouDomain ha) : HSpace a)‖ ≤ √(s n) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [hs]; exact le_add_of_nonneg_right (sq_nonneg _)
    have h4 : √(formNormSq ha ((U n - V : ouDomain ha) : HSpace a)) ≤ √(s n) := by
      refine Real.sqrt_le_sqrt ?_
      rw [hs]; exact formNormSq_le_graph_sq ha _
    have h5 : Real.exp (a * (x + 1) ^ 2 / 4) ≤ B := by
      rw [hB]
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith) 2) ha.le) (by norm_num))
    have h6 : ‖ouRep ha ((U n - V : ouDomain ha) : HSpace a) x‖ ≤ 2 * √2 * (√(s n) + √(s n)) * B :=
      h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by positivity)) h5
        (Real.exp_pos _).le (by positivity))
    constructor
    · rw [e]; exact (norm_add_le _ _).trans (by linarith)
    · rw [e, Complex.add_re]
      exact (abs_add_le _ _).trans (by linarith [Complex.abs_re_le_norm (ouRep ha ((U n - V : ouDomain ha) : HSpace a) x)])

end Graph

/-! ### Approximation by continuous sources and the estimates on the domain -/

section Approx

variable {ν β a : ℝ}

/-- `1/(1 + |x|)`. -/
noncomputable def invMult : Mult where
  f := fun x => (1 + |x|)⁻¹
  meas := (measurable_const.add measurable_norm).inv
  K := 1
  K0 := zero_le_one
  bound := fun x => by
    have h : 1 ≤ 1 + |x| := le_add_of_nonneg_right (abs_nonneg x)
    rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ h

/-- `|x|/(1 + |x|)`. -/
noncomputable def ratMult : Mult where
  f := fun x => |x| * (1 + |x|)⁻¹
  meas := measurable_norm.mul (measurable_const.add measurable_norm).inv
  K := 1
  K0 := zero_le_one
  bound := fun x => by
    have h : 0 < 1 + |x| := by positivity
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr h.le)), ← div_eq_mul_inv, div_le_one h]
    linarith

lemma invMult_ae {W : HSpace a} {g : ℝ → ℂ} (h : (W : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((1 + x : ℝ) : ℂ) * g x) :
    ((invMult.op : HSpace a →L[ℂ] HSpace a) W : ℝ → ℂ) =ᵐ[ouMeasure a] g := by
  filter_upwards [invMult.op_ae W, h, CentralCol.ae_pos_ouMeasure a] with x h1 h2 hx
  rw [h1, h2]
  show (((1 + |x|)⁻¹ : ℝ) : ℂ) * (((1 + x : ℝ) : ℂ) * g x) = g x
  rw [abs_of_pos hx, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith), Complex.ofReal_one, one_mul]

lemma ratMult_ae {W : HSpace a} {g : ℝ → ℂ} (h : (W : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((1 + x : ℝ) : ℂ) * g x) :
    ((ratMult.op : HSpace a →L[ℂ] HSpace a) W : ℝ → ℂ) =ᵐ[ouMeasure a] fun x : ℝ => (x : ℂ) * g x := by
  filter_upwards [ratMult.op_ae W, h, CentralCol.ae_pos_ouMeasure a] with x h1 h2 hx
  rw [h1, h2]
  show ((|x| * (1 + |x|)⁻¹ : ℝ) : ℂ) * (((1 + x : ℝ) : ℂ) * g x) = (x : ℂ) * g x
  rw [abs_of_pos hx, ← mul_assoc, ← Complex.ofReal_mul, mul_assoc x, inv_mul_cancel₀ (by linarith), mul_one]

/-- An element of `D(A₁)²` as a pair. -/
noncomputable def cmp1 {ha : 0 < a} (w : (ouDomain ha).prod (ouDomain ha)) : ouDomain ha :=
  ⟨(w : H2Space a).1, (Submodule.mem_prod.mp w.2).1⟩

/-- The second component. -/
noncomputable def cmp2 {ha : 0 < a} (w : (ouDomain ha).prod (ouDomain ha)) : ouDomain ha :=
  ⟨(w : H2Space a).2, (Submodule.mem_prod.mp w.2).2⟩

/-- **Density of continuous sources**: `Y ∈ D(𝓛)` with `(1 + x)(λ − 𝓛)Y ∈ X²` is the limit in the graph norm of
`Y_n ∈ D(𝓛)` with continuous `(λ − 𝓛)Y_n`, and `(1 + x)(λ − 𝓛)Y_n → (1 + x)(λ − 𝓛)Y` in `X²`. -/
theorem exists_approx (D : ProfileCoupledData ν β a) {z₀ : ℂ} (hz₀ : z₀ ∈ nonEig D.linOp) {lam : ℝ}
    (Y : (ouDomain D.ha).prod (ouDomain D.ha)) {g : H2Space a}
    (hY : (lam : ℂ) • (Y : H2Space a) - D.linOp Y = g) {Wu Wv : HSpace a}
    (hWu : (Wu : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((1 + x : ℝ) : ℂ) * (g.1 : ℝ → ℂ) x)
    (hWv : (Wv : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((1 + x : ℝ) : ℂ) * (g.2 : ℝ → ℂ) x) :
    ∃ (y : ℕ → (ouDomain D.ha).prod (ouDomain D.ha)) (gn : ℕ → H2Space a) (gu gv : ℕ → ℝ → ℂ) (WU WV : ℕ → HSpace a),
      (∀ n, (lam : ℂ) • (y n : H2Space a) - D.linOp (y n) = gn n) ∧
      (∀ n, ContinuousOn (gu n) (Ici 0) ∧ ContinuousOn (gv n) (Ici 0)) ∧
      (∀ n, ((gn n).1 : ℝ → ℂ) =ᵐ[ouMeasure a] gu n ∧ ((gn n).2 : ℝ → ℂ) =ᵐ[ouMeasure a] gv n) ∧
      (∀ n, (WU n : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((1 + x : ℝ) : ℂ) * gu n x) ∧
      (∀ n, (WV n : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((1 + x : ℝ) : ℂ) * gv n x) ∧
      Tendsto WU atTop (𝓝 Wu) ∧ Tendsto WV atTop (𝓝 Wv) ∧
      GraphTendsto (fun n => cmp1 (y n)) (cmp1 Y) ∧ GraphTendsto (fun n => cmp2 (y n)) (cmp2 Y) := by
  have ha := D.ha
  have : IsFiniteMeasure (ouMeasure a) := isFiniteMeasure_ouMeasure ha
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = z₀ - lam := ⟨_, rfl⟩
  -- the source at `z₀`
  obtain ⟨K1, hK1⟩ : ∃ K1 : HSpace a, K1 = c • ((cmp1 Y : HSpace a) + xLp ha (cmp1 Y)) + Wu := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2 : HSpace a, K2 = c • ((cmp2 Y : HSpace a) + xLp ha (cmp2 Y)) + Wv := ⟨_, rfl⟩
  have hdense : DenseRange (BoundedContinuousFunction.toLp (E := ℂ) 2 (ouMeasure a) ℂ) :=
    BoundedContinuousFunction.toLp_denseRange ℂ (ouMeasure a) ℂ (by norm_num)
  have hseq : ∀ K : HSpace a, ∃ φ : ℕ → BoundedContinuousFunction ℝ ℂ,
      Tendsto (fun n => BoundedContinuousFunction.toLp (E := ℂ) 2 (ouMeasure a) ℂ (φ n)) atTop (𝓝 K) := by
    intro K
    obtain ⟨x, hx1, hx2⟩ := mem_closure_iff_seq_limit.mp (hdense K)
    choose φ hφ using hx1
    exact ⟨φ, hx2.congr fun n => (hφ n).symm⟩
  obtain ⟨φ, hφ⟩ := hseq K1
  obtain ⟨ψ, hψ⟩ := hseq K2
  obtain ⟨F, hF⟩ : ∃ F : ℕ → HSpace a, F = fun n => BoundedContinuousFunction.toLp (E := ℂ) 2 (ouMeasure a) ℂ (φ n) :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → HSpace a, G = fun n => BoundedContinuousFunction.toLp (E := ℂ) 2 (ouMeasure a) ℂ (ψ n) :=
    ⟨_, rfl⟩
  have hFt : Tendsto F atTop (𝓝 K1) := by rw [hF]; exact hφ
  have hGt : Tendsto G atTop (𝓝 K2) := by rw [hG]; exact hψ
  have hFae : ∀ n, (F n : ℝ → ℂ) =ᵐ[ouMeasure a] φ n := fun n => by
    rw [hF]; exact BoundedContinuousFunction.coeFn_toLp 2 (ouMeasure a) ℂ (φ n)
  have hGae : ∀ n, (G n : ℝ → ℂ) =ᵐ[ouMeasure a] ψ n := fun n => by
    rw [hG]; exact BoundedContinuousFunction.coeFn_toLp 2 (ouMeasure a) ℂ (ψ n)
  obtain ⟨J, hJ⟩ : ∃ J : HSpace a →L[ℂ] HSpace a, J = invMult.op := ⟨_, rfl⟩
  obtain ⟨hn, hhn⟩ : ∃ h : ℕ → H2Space a, h = fun n => (J (F n), J (G n)) := ⟨_, rfl⟩
  have hres := D.hres
  obtain ⟨R₀d, hR₀d⟩ : ∃ A, A = dom0Lift D.ha (D.res z₀) (D.hres.mem z₀ hz₀) := ⟨_, rfl⟩
  have hcomp : (dom0Incl D.ha).comp R₀d = D.res z₀ := by rw [hR₀d]; exact dom0Incl_comp_dom0Lift D.ha _ _
  obtain ⟨y, hy⟩ : ∃ y : ℕ → (ouDomain D.ha).prod (ouDomain D.ha), y = fun n => ⟨D.res z₀ (hn n), D.hres.mem z₀ hz₀ _⟩ :=
    ⟨_, rfl⟩
  -- the limit source
  have lim : ∀ (U : ouDomain ha) (γ : ℂ) (w : HSpace a) (W : HSpace a) (h : ℝ → ℂ),
      (w : ℝ → ℂ) =ᵐ[ouMeasure a] h → (W : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => ((1 + x : ℝ) : ℂ) * h x) →
      ((γ • ((U : HSpace a) + xLp ha U) + W : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a]
        fun x => ((1 + x : ℝ) : ℂ) * (γ * ouRep ha (U : HSpace a) x + h x) := by
    intro U γ w W h _ hW
    have su := (ouRep_spec ha (mem_formDomain_of_ouDomain ha U)).2.1
    filter_upwards [Lp.coeFn_add (γ • ((U : HSpace a) + xLp ha U)) W, Lp.coeFn_smul γ ((U : HSpace a) + xLp ha U),
      Lp.coeFn_add (U : HSpace a) (xLp ha U), xLp_ae ha U, su, hW] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, Pi.add_apply, h4, h5, h6, smul_eq_mul]
    push_cast; ring
  have rep_lin : ∀ (U : ouDomain ha) (γ : ℂ) (w : HSpace a) (h : ℝ → ℂ), (w : ℝ → ℂ) =ᵐ[ouMeasure a] h →
      ((γ • (U : HSpace a) + w : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a]
        fun x => γ * ouRep ha (U : HSpace a) x + h x := by
    intro U γ w h hw
    have su := (ouRep_spec ha (mem_formDomain_of_ouDomain ha U)).2.1
    filter_upwards [Lp.coeFn_add (γ • (U : HSpace a)) w, Lp.coeFn_smul γ (U : HSpace a), su, hw] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  obtain ⟨H₀, hH₀⟩ : ∃ H : H2Space a, H = c • (Y : H2Space a) + g := ⟨_, rfl⟩
  have hJ1 : J K1 = H₀.1 := by
    refine Lp.ext ?_
    have h1 := lim (cmp1 Y) c g.1 Wu (g.1 : ℝ → ℂ) (Filter.EventuallyEq.refl _ _) hWu
    rw [← hK1] at h1
    have h2 := invMult_ae h1
    rw [← hJ] at h2
    have h3 : H₀.1 = c • ((cmp1 Y : ouDomain ha) : HSpace a) + g.1 := by rw [hH₀]; rfl
    rw [h3]
    exact h2.trans (rep_lin (cmp1 Y) c g.1 (g.1 : ℝ → ℂ) (Filter.EventuallyEq.refl _ _)).symm
  have hJ2 : J K2 = H₀.2 := by
    refine Lp.ext ?_
    have h1 := lim (cmp2 Y) c g.2 Wv (g.2 : ℝ → ℂ) (Filter.EventuallyEq.refl _ _) hWv
    rw [← hK2] at h1
    have h2 := invMult_ae h1
    rw [← hJ] at h2
    have h3 : H₀.2 = c • ((cmp2 Y : ouDomain ha) : HSpace a) + g.2 := by rw [hH₀]; rfl
    rw [h3]
    exact h2.trans (rep_lin (cmp2 Y) c g.2 (g.2 : ℝ → ℂ) (Filter.EventuallyEq.refl _ _)).symm
  have hhnt : Tendsto hn atTop (𝓝 H₀) := by
    have h1 : Tendsto hn atTop (𝓝 (J K1, J K2)) := by
      rw [hhn]
      exact ((J.continuous.tendsto K1).comp hFt).prodMk_nhds ((J.continuous.tendsto K2).comp hGt)
    rwa [hJ1, hJ2] at h1
  have hYres : D.res z₀ H₀ = (Y : H2Space a) := by
    have h1 := D.hres.left z₀ hz₀ Y
    rw [← h1, hH₀, ← hY, hc]
    congr 1
    module
  -- graph convergence
  have hyd : ∀ n, R₀d (hn n) = dom0OfDom D.ha (y n) := fun n => by
    refine dom0Incl_injective D.ha ?_
    rw [dom0Incl_dom0OfDom, hy]
    exact congrArg (fun T : H2Space a →L[ℂ] H2Space a => T (hn n)) hcomp
  have hYd : R₀d H₀ = dom0OfDom D.ha Y := by
    refine dom0Incl_injective D.ha ?_
    rw [dom0Incl_dom0OfDom, ← hYres]
    exact congrArg (fun T : H2Space a →L[ℂ] H2Space a => T H₀) hcomp
  have hdt : Tendsto (fun n => dom0OfDom D.ha (y n)) atTop (𝓝 (dom0OfDom D.ha Y)) := by
    rw [← hYd]
    exact ((R₀d.continuous.tendsto H₀).comp hhnt).congr hyd
  have hi := ((dom0Incl D.ha).continuous.tendsto _).comp hdt
  have hgn := ((dom0Gen D.ha).continuous.tendsto _).comp hdt
  have g1 : GraphTendsto (fun n => cmp1 (y n)) (cmp1 Y) :=
    ⟨(continuous_fst.tendsto _).comp hi, (continuous_fst.tendsto _).comp hgn⟩
  have g2 : GraphTendsto (fun n => cmp2 (y n)) (cmp2 Y) :=
    ⟨(continuous_snd.tendsto _).comp hi, (continuous_snd.tendsto _).comp hgn⟩
  have hJF : ∀ (F : HSpace a) (φ : BoundedContinuousFunction ℝ ℂ), (F : ℝ → ℂ) =ᵐ[ouMeasure a] φ →
      (J F : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (((1 + |x|)⁻¹ : ℝ) : ℂ) * φ x := by
    intro F φ hF
    rw [hJ]
    filter_upwards [invMult.op_ae F, hF] with x h1 h2
    rw [h1, h2]; rfl
  have hcw : Continuous fun x : ℝ => (((1 + |x|)⁻¹ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_const.add continuous_abs).inv₀ fun x =>
      (add_pos_of_pos_of_nonneg one_pos (abs_nonneg x)).ne')
  have hcU : ∀ (U : ouDomain ha) (φ : BoundedContinuousFunction ℝ ℂ),
      ContinuousOn (fun x => (-c) * ouRep ha (U : HSpace a) x + (((1 + |x|)⁻¹ : ℝ) : ℂ) * φ x) (Ici 0) := fun U φ =>
    (continuousOn_const.mul (ouRep_spec ha (mem_formDomain_of_ouDomain ha U)).1).add
      (hcw.mul φ.continuous).continuousOn
  have hWn : ∀ (U : ouDomain ha) (F : HSpace a) (φ : BoundedContinuousFunction ℝ ℂ), (F : ℝ → ℂ) =ᵐ[ouMeasure a] φ →
      (((-c) • ((U : HSpace a) + xLp ha U) + F : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a]
        fun x => ((1 + x : ℝ) : ℂ) * ((-c) * ouRep ha (U : HSpace a) x + (((1 + |x|)⁻¹ : ℝ) : ℂ) * φ x) := by
    intro U F φ hF
    refine lim U (-c) (J F) F _ (hJF F φ hF) ?_
    filter_upwards [hF, CentralCol.ae_pos_ouMeasure a] with x h1 hx
    rw [h1, abs_of_pos hx, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith), Complex.ofReal_one,
      one_mul]
  refine ⟨y, fun n => (-c) • (y n : H2Space a) + hn n,
    fun n x => (-c) * ouRep ha (cmp1 (y n) : HSpace a) x + (((1 + |x|)⁻¹ : ℝ) : ℂ) * φ n x,
    fun n x => (-c) * ouRep ha (cmp2 (y n) : HSpace a) x + (((1 + |x|)⁻¹ : ℝ) : ℂ) * ψ n x,
    fun n => (-c) • ((cmp1 (y n) : HSpace a) + xLp ha (cmp1 (y n))) + F n,
    fun n => (-c) • ((cmp2 (y n) : HSpace a) + xLp ha (cmp2 (y n))) + G n, fun n => ?_,
    fun n => ⟨hcU _ _, hcU _ _⟩, fun n => ⟨?_, ?_⟩, fun n => hWn _ _ _ (hFae n), fun n => hWn _ _ _ (hGae n),
    ?_, ?_, g1, g2⟩
  · have h1 := D.hres.right z₀ hz₀ (hn n)
    have h2 : (y n : H2Space a) = D.res z₀ (hn n) := by rw [hy]
    have h3 : D.linOp (y n) = z₀ • (y n : H2Space a) - hn n := by
      have h4 : y n = ⟨D.res z₀ (hn n), D.hres.mem z₀ hz₀ (hn n)⟩ := Subtype.ext h2
      have h5 : D.linOp (y n) = D.linOp ⟨D.res z₀ (hn n), D.hres.mem z₀ hz₀ (hn n)⟩ := congrArg _ h4
      rw [h5, h2]
      exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h1).symm
    rw [h3, hc]; module
  · have e : ((-c) • (y n : H2Space a) + hn n).1 = (-c) • (cmp1 (y n) : HSpace a) + J (F n) := by rw [hhn]; rfl
    rw [e]; exact rep_lin _ _ _ _ (hJF _ _ (hFae n))
  · have e : ((-c) • (y n : H2Space a) + hn n).2 = (-c) • (cmp2 (y n) : HSpace a) + J (G n) := by rw [hhn]; rfl
    rw [e]; exact rep_lin _ _ _ _ (hJF _ _ (hGae n))
  · have h1 := ((g1.val.add g1.x).const_smul (-c)).add hFt
    have e : (-c) • ((cmp1 Y : HSpace a) + xLp ha (cmp1 Y)) + K1 = Wu := by rw [hK1]; module
    rw [e] at h1; exact h1
  · have h1 := ((g2.val.add g2.x).const_smul (-c)).add hGt
    have e : (-c) • ((cmp2 Y : HSpace a) + xLp ha (cmp2 Y)) + K2 = Wv := by rw [hK2]; module
    rw [e] at h1; exact h1

end Approx

end ThermoBlowup.EnergyDom
