/-
# Proposition `rc9:Qfree`: the qualitative facts on `D(𝓛) = D(A₁)²`

For `Y = (u, v)` in the domain of the coupled operator (the product of the Hermite domains,
`CoupledOp.lean`), the components have continuous `C¹` representatives with:
* the a priori growth `|ŷ(x)| + |ŷ'(x)| ≤ Ce^{a(x+1)²/4}` (Lemma `rc9:apriori`);
* the Neumann condition `ŷ'(0) = 0`;
* the thermal backward flux `m(x)v'(x) = -∫_x^∞ mA₁v` (`m v' → 0`);
* the fuel backward flux in the natural weight, `νm_ν(x)u'(x) = -∫_x^∞ m_ν(T u - Vu)`
  (`(m_νu')' = ν⁻¹m_νA_νu` is integrable and `m_νu' → 0`), from the domain inclusion
  `D(T_m) ⊂ D(T_ν)` and the agreement of the continuous representatives in the two weights.
These are the facts used in Proposition `rc9:Qfree` in place of the qualitative assumptions (Q),
(Q').
-/
import ThermoBlowup.CoupledBlock

open Real MeasureTheory Set Filter Topology

namespace ThermoBlowup

/-! ### Growth of the derivative representative -/

section Growth

variable {a : ℝ}

lemma SumBound.abs_lim_le {F : Finset ℕ → ℝ → ℝ} {w1 w2 : ℕ → ℝ} (H : SumBound a F w1 w2)
    (ha : 0 ≤ a) {x : ℝ} (hx : 0 ≤ x) :
    |SumBound.lim F x| ≤ √2 * (√(∑' k, w1 k) + √(∑' k, w2 k)) * exp (a * (x + 1) ^ 2 / 4) := by
  have ht := (continuous_abs.tendsto _).comp (H.tendsto_lim ha hx)
  refine le_of_tendsto ht (Eventually.of_forall fun N => ?_)
  refine (H.bound _ x hx).trans ?_
  have e1 : ∑ k ∈ Finset.range N, w1 k ≤ ∑' k, w1 k := H.sum1.sum_le_tsum _ (fun k _ => H.nonneg1 k)
  have e2 : ∑ k ∈ Finset.range N, w2 k ≤ ∑' k, w2 k := H.sum2.sum_le_tsum _ (fun k _ => H.nonneg2 k)
  have hs1 := Real.sqrt_le_sqrt e1
  have hs2 := Real.sqrt_le_sqrt e2
  gcongr

/-- **Lemma `rc9:apriori` for the derivative**: on the Hermite domain,
`|ŷ'(x)| ≤ Ce^{a(x+1)²/4}`. -/
theorem ouRepD_growth (ha : 0 < a) (u : ouDomain ha) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 ≤ x → ‖ouRepD ha u x‖ ≤ C * exp (a * (x + 1) ^ 2 / 4) := by
  have hR := sumBound_re ha u
  have hI := sumBound_im ha u
  set CR := √2 * (√(∑' k : ℕ, 2 * a * k * cRe ha u k ^ 2) +
    √(∑' k : ℕ, a ^ 2 * (2 * k) * (2 * k - 1) * cRe ha u k ^ 2)) with hCR
  set CI := √2 * (√(∑' k : ℕ, 2 * a * k * cIm ha u k ^ 2) +
    √(∑' k : ℕ, a ^ 2 * (2 * k) * (2 * k - 1) * cIm ha u k ^ 2)) with hCI
  refine ⟨CR + CI, by positivity, fun x hx => ?_⟩
  have h1 := hR.abs_lim_le ha.le hx
  have h2 := hI.abs_lim_le ha.le hx
  calc ‖ouRepD ha u x‖ ≤ |SumBound.lim (hSumD a (cRe ha u)) x| +
        |SumBound.lim (hSumD a (cIm ha u)) x| := by
        unfold ouRepD
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ CR * exp (a * (x + 1) ^ 2 / 4) + CI * exp (a * (x + 1) ^ 2 / 4) := add_le_add h1 h2
    _ = (CR + CI) * exp (a * (x + 1) ^ 2 / 4) := by ring

/-- **Lemma `rc9:apriori` for the value**: on the form domain, `|ŷ(x)| ≤ Ce^{a(x+1)²/4}`. -/
theorem ouRep_growth (ha : 0 < a) {u : Lp ℂ 2 (ouMeasure a)} (hu : u ∈ formDomain ha) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 ≤ x → ‖ouRep ha u x‖ ≤ C * exp (a * (x + 1) ^ 2 / 4) :=
  ⟨2 * √2 * (‖u‖ + √(formNormSq ha u)), by positivity, (ouRep_spec ha hu).2.2.1⟩

end Growth

/-! ### Continuous representatives in two Gaussian weights -/

section Agree

/-- Two functions continuous on `[0, ∞)` and a.e. equal on `(0, ∞)` agree on `[0, ∞)`. -/
lemma eqOn_Ici_of_ae {f g : ℝ → ℂ} (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (h : f =ᵐ[volume.restrict (Ioi 0)] g) : ∀ x, 0 ≤ x → f x = g x := by
  have hopen := Measure.eqOn_open_of_ae_eq h isOpen_Ioi (hf.mono Ioi_subset_Ici_self)
    (hg.mono Ioi_subset_Ici_self)
  intro x hx
  rcases eq_or_lt_of_le hx with h0 | hpos
  · subst h0
    have t1 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
      ((hf 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
    have t2 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      ((hg 0 self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
    refine tendsto_nhds_unique (t1.congr' ?_) t2
    filter_upwards [self_mem_nhdsWithin] with y hy using hopen hy
  · exact hopen hpos

variable {a ν : ℝ}

/-- **The continuous representatives in the weights `a` and `b ≥ a` agree**, and so do their
derivatives on `(0, ∞)`. -/
theorem ouRep_incl {b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) (u : ouDomain ha)
    (v : ouDomain hb) (huv : (v : Lp ℂ 2 (ouMeasure b)) = incl hab (u : Lp ℂ 2 (ouMeasure a))) :
    (∀ x, 0 ≤ x → ouRep hb (v : Lp ℂ 2 (ouMeasure b)) x = ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x) ∧
      ∀ x, 0 ≤ x → ouRepD hb v x = ouRepD ha u x := by
  obtain ⟨hcu, hru, -, -⟩ := ouRep_spec ha (mem_formDomain_of_ouDomain ha u)
  obtain ⟨hcv, hrv, -, -⟩ := ouRep_spec hb (mem_formDomain_of_ouDomain hb v)
  have hval : ∀ x, 0 ≤ x → ouRep hb (v : Lp ℂ 2 (ouMeasure b)) x =
      ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x := by
    refine eqOn_Ici_of_ae hcv hcu ?_
    have e1 := (ouMeasure_ac b).ae_le hrv
    have e2 := (ouMeasure_ac a).ae_le hru
    have e3 := (ouMeasure_ac b).ae_le (incl_ae hab (u : Lp ℂ 2 (ouMeasure a)))
    filter_upwards [e1, e2, e3] with x h1 h2 h3
    rw [← h1, ← h2, huv, h3]
  refine ⟨hval, fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx with h0 | hpos
  · subst h0; rw [(ouRep_domain hb v).2.1, (ouRep_domain ha u).2.1]
  · have hdv := (ouRep_domain hb v).2.2.1 x hpos
    have hdu := (ouRep_domain ha u).2.2.1 x hpos
    have hev : ouRep hb (v : Lp ℂ 2 (ouMeasure b)) =ᶠ[𝓝 x] ouRep ha (u : Lp ℂ 2 (ouMeasure a)) := by
      filter_upwards [Ioi_mem_nhds hpos] with y hy using hval y (le_of_lt hy)
    exact hdv.unique (hdu.congr_of_eventuallyEq hev)

end Agree

/-! ### The fuel flux in the natural weight on `D(A₁)` -/

section Flux

variable {a : ℝ} {ν : ℝ} {V : ℝ → ℝ} {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K}
  {hK : ∀ x, |V x| ≤ K}

/-- **The fuel flux formula in the natural weight** (Proposition `rc9:Qfree`): for `u` in the
common Hermite domain, `νm_ν(x)u'(x) = -∫_x^∞ m_ν(T_mu - Vu)` (`m_ν = e^{-ax²/(2ν)}`), i.e.
`(m_νu')' = ν⁻¹m_νA_νu` and `m_νu' → 0`. -/
theorem common_fuel_flux (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {hb : 0 < a / ν} {μ : ℝ}
    {Fn : ouDomain hb} (Hn : FuelHyp hb ν V hV hK0 hK μ Fn) (u : ouDomain ha) {x : ℝ}
    (hx : 0 ≤ x) :
    (ν : ℂ) * ((ouW (a / ν) x : ℂ) * ouRepD ha u x) =
      -∫ t in Ioi x, (ouW (a / ν) t : ℂ) *
        (((commonOp ha hν1 hν2 V hV hK0 hK u : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) t -
          (V t : ℂ) * ((u : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) t) := by
  have hab := a_le_div ha hν1 hν2
  obtain ⟨v, hv, hTv⟩ := common_domain_incl ha hν1 hν2 hV hK0 hK hb hab Hn u
  have hflux := ouRep_backward_flux hb v hx
  rw [(ouRep_incl ha hb hab u v hv).2 x hx] at hflux
  rw [hflux, mul_neg, ← integral_const_mul]
  congr 1
  refine integral_congr_ae ?_
  -- `ν𝒜_bv = T_νv - Vv = ι(T_mu) - Vu` almost everywhere
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hgen : (ν : ℂ) • ouGen hb v = incl hab (commonOp ha hν1 hν2 V hV hK0 hK u) -
      mulOp V hV hK0 hK (v : Lp ℂ 2 (ouMeasure (a / ν))) := by
    rw [← hTv, fuelOp, add_sub_cancel_right]
  have hae : ∀ᵐ t ∂(ouMeasure (a / ν)), (ν : ℂ) * ((ouGen hb v : Lp ℂ 2 (ouMeasure (a / ν))) :
      ℝ → ℂ) t = ((commonOp ha hν1 hν2 V hV hK0 hK u : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) t -
        (V t : ℂ) * ((u : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) t := by
    have e1 := Lp.coeFn_smul (ν : ℂ) (ouGen hb v)
    rw [hgen] at e1
    filter_upwards [e1, Lp.coeFn_sub (incl hab (commonOp ha hν1 hν2 V hV hK0 hK u))
        (mulOp V hV hK0 hK (v : Lp ℂ 2 (ouMeasure (a / ν)))),
      incl_ae hab (commonOp ha hν1 hν2 V hV hK0 hK u),
      mulOp_ae V hV hK0 hK (v : Lp ℂ 2 (ouMeasure (a / ν))),
      (ac_of_le hab).ae_le (Lp.coeFn_smul (ν : ℂ) (u : Lp ℂ 2 (ouMeasure a))),
      incl_ae hab (u : Lp ℂ 2 (ouMeasure a))] with t h1 h2 h3 h4 h5 h6
    rw [Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1, h2, Pi.sub_apply, h3, h4, show ((v : Lp ℂ 2 (ouMeasure (a / ν))) : ℝ → ℂ) t =
      ((u : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) t by rw [hv]; exact h6]
  have hae' := ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hx)
    ((ouMeasure_ac (a / ν)).ae_le hae)
  filter_upwards [hae'] with t ht
  rw [← ht]; ring

/-- **Proposition `rc9:Qfree`, the qualitative facts on `D(𝓛)`**: for `Y = (u, v)` in the product
of the Hermite domains, both components have continuous representatives, differentiable on
`(0, ∞)` with continuous derivatives vanishing at `0` and growing at most like `e^{a(x+1)²/4}`
(together with the values), the thermal backward flux `m(x)v'(x) = -∫_x^∞ mA₁v` holds, and the
fuel backward flux in the natural weight `νm_ν(x)u'(x) = -∫_x^∞ m_ν(Tu - Vu)` holds. -/
theorem rc9_Qfree_domain (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {hb : 0 < a / ν} {μ : ℝ}
    {Fn : ouDomain hb} (Hn : FuelHyp hb ν V hV hK0 hK μ Fn) (u v : ouDomain ha) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 ≤ x →
      ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ + ‖ouRepD ha u x‖ +
        ‖ouRep ha (v : Lp ℂ 2 (ouMeasure a)) x‖ + ‖ouRepD ha v x‖ ≤
          C * exp (a * (x + 1) ^ 2 / 4)) ∧
    ouRepD ha u 0 = 0 ∧ ouRepD ha v 0 = 0 ∧
    (∀ x, 0 ≤ x → (ouW a x : ℂ) * ouRepD ha v x =
      -∫ t in Ioi x, (ouW a t : ℂ) * (ouGen ha v : ℝ → ℂ) t) ∧
    ∀ x, 0 ≤ x → (ν : ℂ) * ((ouW (a / ν) x : ℂ) * ouRepD ha u x) =
      -∫ t in Ioi x, (ouW (a / ν) t : ℂ) *
        (((commonOp ha hν1 hν2 V hV hK0 hK u : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) t -
          (V t : ℂ) * ((u : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) t) := by
  obtain ⟨C1, hC1, h1⟩ := ouRep_growth ha (mem_formDomain_of_ouDomain ha u)
  obtain ⟨C2, hC2, h2⟩ := ouRepD_growth ha u
  obtain ⟨C3, hC3, h3⟩ := ouRep_growth ha (mem_formDomain_of_ouDomain ha v)
  obtain ⟨C4, hC4, h4⟩ := ouRepD_growth ha v
  refine ⟨⟨C1 + C2 + C3 + C4, by positivity, fun x hx => ?_⟩, (ouRep_domain ha u).2.1,
    (ouRep_domain ha v).2.1, fun x hx => ouRep_backward_flux ha v hx,
    fun x hx => common_fuel_flux ha hν1 hν2 Hn u hx⟩
  have := add_le_add (add_le_add (add_le_add (h1 x hx) (h2 x hx)) (h3 x hx)) (h4 x hx)
  linarith

end Flux

end ThermoBlowup
