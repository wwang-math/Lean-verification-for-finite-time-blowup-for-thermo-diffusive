/-
# Theorem `assemblev3:theorem`, Step 4: the parameter bounds on the cold region

At a fixed physical point `ξ ∈ [0, ℓ̂)` of the cold region of the cut `Ẑ = 6 log(β₀e^{1/24})`, the
profile of the matching zero is the cold solution of the cut `Ẑ` at the recut parameters
(`recut_zero`): `w = w(ξ)`, `f = βνU(ξ)`. Along the rescaled curve `r ↦ β₀ + β₀r/4`:

* the cold class solutions are uniformly differentiable in the parameters at fixed `x = ξ/ℓ`
  (`cold_corrections_curve`, with the cut frozen at `β₀`), with
  `|ẇ|_x ≤ |θ̇| + Cβq T + 2|ȧ| d(ξ)` and `|(log U)˙|_x ≤ Ca|ȧ| + Ca|ż| + CqT`;
* passing to fixed `ξ` adds the transport `-(ξℓ̇/ℓ)∂_ξ` (`UDeriv.fixed_xi`), with
  `|ℓ̇|P ≤ (Ẑ + c₀)|ȧ|`, `|w'| ≤ 2P` (`w' = W' - βI`) and `|U'/U| ≤ P` (the Kummer
  log-derivative is nonincreasing, `ColdData.logderiv_anti`, and the edge value is `≈ -P/(z + Ẑ)`);
* the depth is `d(ξ) ≤ P(ℓ - ξ) = |ζ| - Ẑ`, `ζ = c₀ + P_b(ξ - 1) ≤ -Ẑ`.

Hence `|βwd| ≤ C(1 + |ζ|₋)` and `|βfd| ≤ C(1 + |ζ|)f` on the cold region
(`assemblev3:parameter-functions`, Step 4).
-/
import ThermoBlowup.ParamMid
import ThermoBlowup.ColdRegionC1
import ThermoBlowup.RecutZero
import ThermoBlowup.HotC1Edge

open Real Set Filter Topology Metric MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- **The Kummer log-derivative is nonpositive and nonincreasing** on `[0, ℓ]`:
`(e^{-aξ²/(2ν)}U_K')' = -μe^{-aξ²/(2ν)}U_K/ν ≤ 0` gives `U_K' ≤ 0`, and then
`ψ' = (aξψ - μ)/ν - ψ² ≤ 0` for `ψ = U_K'/U_K`. -/
lemma ColdData.logderiv_anti {ν a μ ℓ P CB : ℝ} {UK UK' : ℝ → ℝ}
    (hD : ColdData ν a μ ℓ P CB UK UK') (hμ : 0 < μ) :
    (∀ ξ ∈ Icc 0 ℓ, UK' ξ ≤ 0) ∧ AntitoneOn (fun ξ => UK' ξ / UK ξ) (Icc 0 ℓ) := by
  have hν := hD.hν
  have ha := hD.ha
  have hm : ∀ ξ : ℝ, HasDerivAt (fun ξ => exp (-(a * ξ ^ 2) / (2 * ν)))
      (exp (-(a * ξ ^ 2) / (2 * ν)) * (-(a * (2 * ξ)) / (2 * ν))) ξ := by
    intro ξ
    have h := ((((hasDerivAt_pow 2 ξ).const_mul a).fun_neg).div_const (2 * ν)).exp
    refine h.congr_deriv ?_
    push_cast; ring
  have hg : ∀ ξ ∈ Icc 0 ℓ, HasDerivAt (fun ξ => exp (-(a * ξ ^ 2) / (2 * ν)) * UK' ξ)
      (-(μ * exp (-(a * ξ ^ 2) / (2 * ν)) * UK ξ / ν)) ξ := by
    intro ξ hξ
    have h := (hm ξ).fun_mul (hD.hUK' ξ hξ)
    refine h.congr_deriv ?_
    field_simp
    ring
  have hU'0 : ∀ ξ ∈ Icc 0 ℓ, UK' ξ ≤ 0 := by
    intro ξ hξ
    have h := sub_le_sub_of_hasDerivAt_le (φ := fun ξ => exp (-(a * ξ ^ 2) / (2 * ν)) * UK' ξ)
      (ψ := fun _ => (0 : ℝ)) (φ' := fun ξ => -(μ * exp (-(a * ξ ^ 2) / (2 * ν)) * UK ξ / ν))
      (ψ' := fun _ => 0) hξ.1 (fun t ht => hg t ⟨ht.1, ht.2.trans hξ.2⟩)
      (fun t _ => hasDerivAt_const t 0) (fun t ht => by
        have h1 := hD.pos t ⟨ht.1, ht.2.trans hξ.2⟩
        have h2 : 0 ≤ μ * exp (-(a * t ^ 2) / (2 * ν)) * UK t / ν := by positivity
        linarith)
    have h0 : exp (-(a * (0 : ℝ) ^ 2) / (2 * ν)) * UK' 0 = 0 := by rw [hD.init']; ring
    simp only [h0, sub_zero, sub_self] at h
    by_contra hc
    push Not at hc
    have := mul_pos (exp_pos (-(a * ξ ^ 2) / (2 * ν))) hc
    linarith
  refine ⟨hU'0, ?_⟩
  -- `ψ' ≤ 0`
  have hψ : ∀ ξ ∈ Icc 0 ℓ, HasDerivAt (fun ξ => UK' ξ / UK ξ)
      (((a * ξ * UK' ξ - μ * UK ξ) / ν * UK ξ - UK' ξ * UK' ξ) / UK ξ ^ 2) ξ := fun ξ hξ =>
    (hD.hUK' ξ hξ).div (hD.hUK ξ hξ) (hD.pos ξ hξ).ne'
  have hψle : ∀ ξ ∈ Icc 0 ℓ,
      ((a * ξ * UK' ξ - μ * UK ξ) / ν * UK ξ - UK' ξ * UK' ξ) / UK ξ ^ 2 ≤ 0 := by
    intro ξ hξ
    have hU := hD.pos ξ hξ
    have hU' := hU'0 ξ hξ
    have h1 : a * ξ * UK' ξ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha.le hξ.1) hU'
    have h2 : (a * ξ * UK' ξ - μ * UK ξ) / ν ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hν.le
      have := mul_pos hμ hU
      linarith
    have h3 : (a * ξ * UK' ξ - μ * UK ξ) / ν * UK ξ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2 hU.le
    have h4 : 0 ≤ UK' ξ * UK' ξ := mul_self_nonneg _
    rw [div_le_iff₀ (by positivity), zero_mul]
    linarith
  intro s hs t ht hst
  have h := sub_le_sub_of_hasDerivAt_le (φ := fun ξ => UK' ξ / UK ξ) (ψ := fun _ => (0 : ℝ))
    (φ' := fun ξ => ((a * ξ * UK' ξ - μ * UK ξ) / ν * UK ξ - UK' ξ * UK' ξ) / UK ξ ^ 2)
    (ψ' := fun _ => 0) hst (fun x hx => hψ x ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩)
    (fun x _ => hasDerivAt_const x 0) (fun x hx => hψle x ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩)
  simp only [sub_self] at h
  linarith

/-- **From fixed `x = ξ/ℓ` to fixed `ξ`**: if `g(t, ℓ(t)x)` is uniformly differentiable in `t`
for `x ∈ [0, 1]` (derivative `D`) and continuous in `x`, then at a fixed `ξ ∈ [0, ℓ(t₀))` the map
`t ↦ g(t, ξ)` is differentiable with derivative `D(ξ/ℓ) - ξℓ'g₁/ℓ`, `g₁ = ∂_ξg(t₀, ξ)`. -/
lemma UDeriv.fixed_xi {g : ℝ → ℝ → ℝ} {D : ℝ → ℝ} {ℓ : ℝ → ℝ} {ℓ' g₁ ξ t₀ : ℝ}
    (hU : UDeriv (Icc (0 : ℝ) 1) (fun x t => g t (ℓ t * x)) D t₀)
    (hc : ∀ᶠ t in 𝓝 t₀, ContinuousOn (fun x => g t (ℓ t * x)) (Icc 0 1))
    (hℓ : HasDerivAt ℓ ℓ' t₀) (hξ0 : 0 ≤ ξ) (hξℓ : ξ < ℓ t₀)
    (hg : HasDerivAt (g t₀) g₁ ξ) :
    HasDerivAt (fun t => g t ξ) (D (ξ / ℓ t₀) - ξ * ℓ' * g₁ / ℓ t₀) t₀ := by
  have hℓ0 : 0 < ℓ t₀ := by linarith
  have hℓne : ℓ t₀ ≠ 0 := hℓ0.ne'
  have hx : HasDerivAt (fun t => ξ / ℓ t) (-(ξ * ℓ') / ℓ t₀ ^ 2) t₀ := by
    have h := (hasDerivAt_const t₀ ξ).div hℓ hℓne
    refine h.congr_deriv ?_
    ring
  have hev : ∀ᶠ t in 𝓝 t₀, ξ < ℓ t := hℓ.continuousAt.eventually (eventually_gt_nhds hξℓ)
  have hxs : ∀ᶠ t in 𝓝 t₀, ξ / ℓ t ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hev] with t ht
    have hℓt : 0 < ℓ t := by linarith
    exact ⟨div_nonneg hξ0 hℓt.le, (div_le_one hℓt).mpr ht.le⟩
  have hDc : ContinuousWithinAt D (Icc 0 1) (ξ / ℓ t₀) :=
    (hU.continuousOn hc) _ ⟨div_nonneg hξ0 hℓ0.le, (div_le_one hℓ0).mpr hξℓ.le⟩
  have hgx : HasDerivAt (fun y => g t₀ (ℓ t₀ * y)) (g₁ * ℓ t₀) (ξ / ℓ t₀) := by
    have e : ℓ t₀ * (ξ / ℓ t₀) = ξ := by field_simp
    have h1 : HasDerivAt (g t₀) g₁ (ℓ t₀ * (ξ / ℓ t₀)) := by rw [e]; exact hg
    have h2 : HasDerivAt (fun y => ℓ t₀ * y) (ℓ t₀) (ξ / ℓ t₀) := by
      simpa using (hasDerivAt_id (ξ / ℓ t₀)).const_mul (ℓ t₀)
    exact h1.comp (ξ / ℓ t₀) h2
  have h := hU.hasDerivAt_curve hx hxs hDc hgx
  have heq : (fun t => g t ξ) =ᶠ[𝓝 t₀] fun t => g t (ℓ t * (ξ / ℓ t)) := by
    filter_upwards [hev] with t ht
    have hℓt : ℓ t ≠ 0 := by
      have : 0 < ℓ t := by linarith
      exact this.ne'
    rw [show ℓ t * (ξ / ℓ t) = ξ by field_simp]
  refine (h.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp
  ring

/-- `B(ξ) ≤ 2/P` on `ξ ≤ ℓ`, `P ≥ 1`. -/
lemma kernelB_le_two {P ℓ ξ : ℝ} (hP : 1 ≤ P) (hξ : ξ ≤ ℓ) : kernelB P ℓ ξ ≤ 2 / P := by
  unfold kernelB
  have hP0 : 0 < P := by linarith
  have h1 : exp (-(P * (ℓ - ξ)) / 8) ≤ 1 := by
    rw [exp_le_one_iff]
    have : 0 ≤ P * (ℓ - ξ) := mul_nonneg hP0.le (by linarith)
    linarith
  have h2 : exp (-(P * (ℓ - ξ)) / 8) / P ≤ 1 / P := div_le_div_of_nonneg_right h1 hP0.le
  have h3 : 1 / P ^ 2 ≤ 1 / P := by
    rw [div_le_div_iff₀ (by positivity) hP0]
    nlinarith
  have e : 2 / P = 1 / P + 1 / P := by ring
  linarith

set_option maxHeartbeats 64000000 in
/-- **Theorem `assemblev3:theorem`, Step 4** (`assemblev3:parameter-functions` on the cold region)
for the constructed family: for every sufficiently large `β₀`, uniformly in `ν ∈ [1/2, 1]`, at
every `ξ ∈ [0, ℓ̂)` (the cold region of the cut `Ẑ = 6 log(β₀e^κ)`, `κ ∈ [1/48, 1/24]`), the temperature and
the fuel of the profile at the matching zero are differentiable in `β` at `β₀` at fixed `ξ`, with
`|βẇ| ≤ 200(1 + |ζ|₋)` and `|βḟ| ≤ 2000(1 + |ζ|)f`, `ζ = c₀ + P_b(ξ - 1)`. -/
theorem cold_paramK (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ κc ∈ Icc (1 / 48 : ℝ) (1 / 24), ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ ξ : ℝ, 0 ≤ ξ →
      ξ < aEll (β₀ * exp κc) (fcYK K K' β₀ κc ν) →
      ∃ wd fd : ℝ, HasDerivAt (fun β => asmW K K' β ν (mZero K K' β ν) ξ) wd β₀ ∧
        HasDerivAt (fun β => asmF K K' β ν (mZero K K' β ν) ξ) fd β₀ ∧
        |β₀ * wd| ≤ 200 * (1 + max 0 (-(innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1)))) ∧
        |β₀ * fd| ≤ 2000 * (1 + |innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1)|) *
          asmF K K' β₀ ν (mZero K K' β₀ ν) ξ ∧
        |β₀ * fd| ≤ (1600 * cutZ (β₀ * exp κc) + 10) * asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := by
  obtain ⟨βV, hV⟩ := fixedCut_velocityK hF
  obtain ⟨βR, hR⟩ := recut_zero hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βI, hI⟩ := input_factsF hF
  obtain ⟨Aμ, hAμ, hμc⟩ := hF.mu_curve
  obtain ⟨βE, hE⟩ := hF.cold_region_edge_unif (|innerC0| + 1) (10 ^ 4)
  obtain ⟨Yv, Yv', hYv⟩ := hF.exists_varFamily
  obtain ⟨Ac, hAc4, hcc⟩ := hF.cold_corrections_curve hYv
  set B := max (max (max βV βR) (max βZ βI)) (max (max βE (exp Aμ)) (exp Ac)) with hBdef
  refine ⟨B + 3, fun β₀ hβ₀ κc hκc ν hν ξ hξ0 hξ1 => ?_⟩
  have hκ1 : 1 / 48 ≤ κc := hκc.1
  have hκ2 : κc ≤ 1 / 24 := hκc.2
  have hm1 := le_max_left (max (max βV βR) (max βZ βI)) (max (max βE (exp Aμ)) (exp Ac))
  have hm2 := le_max_right (max (max βV βR) (max βZ βI)) (max (max βE (exp Aμ)) (exp Ac))
  have hBV : βV ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm1
  have hBR : βR ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm1
  have hBZ : βZ ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1
  have hBI : βI ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1
  have hBE : βE ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm2
  have hBμ : exp Aμ ≤ B := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm2
  have hBA : exp Ac ≤ B := le_trans (le_max_right _ _) hm2
  have hb0 : 0 < β₀ := by linarith [exp_pos Aμ]
  set βh := β₀ * exp κc with hβh
  have hβh0 : 0 < βh := mul_pos hb0 (exp_pos _)
  have hlogh : log βh = log β₀ + κc := log_shiftK hb0
  have hlt : β₀ < βh := by
    have : (1 : ℝ) < exp κc := by
      have := Real.add_one_le_exp κc; linarith
    rw [hβh]; exact lt_mul_of_one_lt_right hb0 this
  -- the branch and its velocity
  obtain ⟨v, hv, hvb, hEr, hAb, hWb, hZ100⟩ := hV β₀ (by linarith) κc hκc ν hν
  have hβl : β₀ * exp (-(1 / 24)) < β₀ := by
    have : exp (-(1 / 24)) < (1 : ℝ) := by
      have := Real.exp_lt_exp.mpr (show (-(1 / 24) : ℝ) < 0 by norm_num)
      rwa [Real.exp_zero] at this
    exact mul_lt_of_lt_one_right hb0 this
  have hβ3 : 3 ≤ β₀ := by linarith [exp_pos Aμ]
  have hcond : ∀ β, β₀ - 1 < β → β < βh → β₀ * exp (-(1 / 24)) < β →
      B ≤ β ∧ 0 < β ∧ log βh ≤ log β + 1 / 12 ∧ |log βh - log β| ≤ 1 / 12 := by
    intro β h1 h2 h3
    have hb : 0 < β := by linarith
    have hl0 : 0 < β₀ * exp (-(1 / 24)) := mul_pos hb0 (exp_pos _)
    have hl1 : log (β₀ * exp (-(1 / 24))) < log β := Real.log_lt_log hl0 h3
    rw [Real.log_mul hb0.ne' (exp_pos _).ne', Real.log_exp] at hl1
    have hl2 : log β < log βh := Real.log_lt_log hb h2
    exact ⟨by linarith, hb, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  -- the rescaled curve `r ↦ β₀ + β₀r/4`
  set Bc : ℝ → ℝ := fun r => β₀ + β₀ / 4 * r with hBcdef
  have hBc : HasDerivAt Bc (β₀ / 4) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (β₀ / 4)).const_add β₀
    simpa [hBcdef] using this
  have hBc0 : Bc 0 = β₀ := by simp [hBcdef]
  have hBct : Tendsto Bc (𝓝 0) (𝓝 β₀) := by
    have := hBc.continuousAt.tendsto; rwa [hBc0] at this
  set Y : ℝ → V5 := fun r => rcY K K' (Bc r) βh ν (mZero K K' (Bc r) ν) with hYdef
  have hY : HasDerivAt Y ((β₀ / 4) • v) 0 := by
    have hv' : HasDerivAt (fun β => rcY K K' β βh ν (mZero K K' β ν)) v (Bc 0) := by
      rw [hBc0]; exact hv
    exact hv'.scomp 0 hBc
  obtain ⟨-, -, dz, da, d5⟩ := hasDerivAt_comp5 hY
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at dz da d5
  set zc : ℝ → ℝ := fun r => (Y r).2.2.1 with hzc
  set ac : ℝ → ℝ := fun r => (Y r).2.2.2.1 with hac
  set θc : ℝ → ℝ := fun r => cutZ βh * (Y r).2.2.2.2 with hθc
  have dθ : HasDerivAt θc (cutZ βh * (β₀ / 4 * v.2.2.2.2)) 0 := d5.const_mul (cutZ βh)
  -- the velocity bounds
  have hY0 : Y 0 = fcYK K K' β₀ κc ν := by
    show rcY K K' (Bc 0) βh ν (mZero K K' (Bc 0) ν) = rcY K K' β₀ (β₀ * exp κc) ν
      (mZero K K' β₀ ν)
    rw [hBc0]
  obtain ⟨-, -, c3, c4, c5⟩ := le_dist5 v (fcVaK K K' β₀ κc ν)
  rw [dist_eq_norm] at c3 c4 c5
  have hva3 : (fcVaK K K' β₀ κc ν).2.2.1 = 0 := rfl
  have hva4 : (fcVaK K K' β₀ κc ν).2.2.2.1 = -1 / (β₀ * fcAK K K' β₀ κc ν) := rfl
  rw [hva3, sub_zero] at c3
  have hz' : |β₀ / 4 * v.2.2.1| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have := mul_le_mul_of_nonneg_left (c3.trans hvb) (by positivity : (0 : ℝ) ≤ β₀ / 4)
    linarith
  set A := fcAK K K' β₀ κc ν with hAdef
  have hA0 : A < 0 := by linarith [(abs_le.mp hAb).2]
  have hA49 : 49 / 100 ≤ -A := by linarith [(abs_le.mp hAb).2]
  have hA51 : -A ≤ 51 / 100 := by linarith [(abs_le.mp hAb).1]
  have hAne : A ≠ 0 := hA0.ne
  have ha' : 2 / 5 ≤ β₀ / 4 * v.2.2.2.1 ∧ β₀ / 4 * v.2.2.2.1 ≤ 3 / 5 := by
    have e4 : β₀ * (-1 / (β₀ * A)) = 1 / -A := by field_simp <;> ring
    have hinv1 : 100 / 51 ≤ 1 / -A := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hinv2 : 1 / -A ≤ 100 / 49 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hd4 : |β₀ * v.2.2.2.1 - 1 / -A| ≤ 1 / 8 := by
      rw [← e4, ← hva4, ← mul_sub, abs_mul, abs_of_pos hb0]
      exact (mul_le_mul_of_nonneg_left (c4.trans hvb) hb0.le).trans hEr
    have := abs_le.mp hd4
    constructor <;> linarith
  have hZh0 : 0 < cutZ βh := by linarith
  have hθ' : |cutZ βh * (β₀ / 4 * v.2.2.2.2)| ≤ 2 + cutZ βh / 32 := by
    have hva5 : (fcVaK K K' β₀ κc ν).2.2.2.2 = -(fcWK K K' β₀ κc ν / (β₀ * A)) / cutZ βh := rfl
    have e1 : cutZ βh * (β₀ / 4 * v.2.2.2.2) = cutZ βh * (β₀ / 4) *
        (v.2.2.2.2 - (fcVaK K K' β₀ κc ν).2.2.2.2) + -fcWK K K' β₀ κc ν / (4 * A) := by
      rw [hva5]; field_simp; ring
    rw [e1]
    have h1 : |cutZ βh * (β₀ / 4) * (v.2.2.2.2 - (fcVaK K K' β₀ κc ν).2.2.2.2)| ≤ cutZ βh / 32 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left (c5.trans hvb)
        (by positivity : (0 : ℝ) ≤ cutZ βh * (β₀ / 4))
      have h3 : cutZ βh / 4 * (β₀ * fcErrK K K' β₀ κc ν) ≤ cutZ βh / 4 * (1 / 8) :=
        mul_le_mul_of_nonneg_left hEr (by positivity)
      have e : cutZ βh * (β₀ / 4) * fcErrK K K' β₀ κc ν = cutZ βh / 4 * (β₀ * fcErrK K K' β₀ κc ν) := by
        ring
      linarith
    have h2 : |-fcWK K K' β₀ κc ν / (4 * A)| ≤ 2 := by
      rw [abs_div, abs_neg, abs_of_neg (by linarith : 4 * A < 0), div_le_iff₀ (by linarith)]
      linarith
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ cutZ βh / 32 + 2 := add_le_add h1 h2
      _ = 2 + cutZ βh / 32 := by ring
  -- the points of the rescaled curve near `r = 0`
  have hgood : ∀ᶠ r in 𝓝 (0 : ℝ), β₀ - 1 < Bc r ∧ Bc r < βh ∧ β₀ * exp (-(1 / 24)) < Bc r :=
    hBct.eventually ((eventually_gt_nhds (by linarith : β₀ - 1 < β₀)).and
      ((eventually_lt_nhds hlt).and (eventually_gt_nhds hβl)))
  have hpt : ∀ r, (β₀ - 1 < Bc r ∧ Bc r < βh ∧ β₀ * exp (-(1 / 24)) < Bc r) →
      (∀ x ≥ 0, asmW K K' (Bc r) ν (mZero K K' (Bc r) ν) x = asmWF K K' (Bc r) βh ν (Y r) x ∧
        asmF K K' (Bc r) ν (mZero K K' (Bc r) ν) x = asmFF K K' (Bc r) βh ν (Y r) x) ∧
      ac r ∈ Icc (mAc K K' (Bc r) ν - 1) (mAc K K' (Bc r) ν + 1) ∧
      zc r ∈ Icc (innerC0 - 1) (innerC0 + 1) ∧
      |cutZ βh * (Y r).2.2.2.2 - mThcF K K' (Bc r) βh ν| ≤ 1 ∧
      |cutZ βh - cutZ (Bc r)| ≤ 1 / 2 ∧ B ≤ Bc r ∧ InputFactsF K K' (Bc r) βh ν := by
    rintro r ⟨h1, h2, h3⟩
    obtain ⟨hBβ, hbβ, hlog, habs⟩ := hcond (Bc r) h1 h2 h3
    obtain ⟨hy, hy0⟩ := hZ (Bc r) (hBZ.trans hBβ) ν hν
    obtain ⟨r1, -, r3⟩ := hR (Bc r) (hBR.trans hBβ) βh h2 hlog ν hν _ hy hy0
    have I := hI (Bc r) (hBI.trans hBβ) βh hβh0 habs ν hν
    obtain ⟨-, -, b3, b4, -, b6⟩ := I.box_mem r1
    have hcut : |cutZ βh - cutZ (Bc r)| ≤ 1 / 2 := by
      have e : cutZ βh - cutZ (Bc r) = 6 * (log βh - log (Bc r)) := by unfold cutZ; ring
      rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      linarith
    refine ⟨fun x hx => ?_, b4, b3, b6, hcut, hBβ, I⟩
    obtain ⟨e1, -, e3, -⟩ := r3 x hx
    exact ⟨e3.symm, e1.symm⟩
  have hgood0 := hgood.self_of_nhds
  obtain ⟨hid0, hb4, hb3, -, -, -, I₀⟩ := hpt 0 hgood0
  rw [hBc0] at hb4
  have S₀ := I₀.S
  rw [hBc0] at S₀
  have hac0 : ac 0 = (mZero K K' β₀ ν).2.2.2.1 := by simp [hac, hYdef, hBcdef, rcY]
  have hZge : 6 * 10 ^ 6 ≤ cutZ βh := S₀.Z_ge
  have hZhdef : cutZ βh = 6 * log βh := rfl
  have hlog6 := S₀.hlog
  have hβ6 : (10 : ℝ) ^ 6 ≤ β₀ := hlog6.trans (Real.log_le_self hb0.le)
  have hB1 : 1 ≤ B := by
    have := Real.add_one_le_exp Aμ; linarith
  -- the scales at `r = 0`
  have ha00 : 0 < ac 0 := by linarith [hb4.1, S₀.hac₁, S₀.hlog]
  have ha0big : 10 ^ 6 ≤ ac 0 := by linarith [hb4.1, S₀.hac₁, S₀.hlog]
  have haZ : ac 0 ≤ cutZ βh / 2 := by linarith [hb4.2, S₀.hac₂]
  have hP0 : 0 < Pstar (ac 0) := Pstar_pos ha00
  have hZ7 : cutZ βh ≤ cutZ βh ^ 7 := by
    calc cutZ βh = cutZ βh ^ 1 := (pow_one _).symm
      _ ≤ cutZ βh ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hZβ : cutZ βh ≤ β₀ := by linarith [S₀.hbig]
  have hZ0le : cutZ β₀ ≤ cutZ βh := by
    have := Real.log_le_log hb0 hlt.le
    unfold cutZ; linarith
  have hZ0pos : 0 < cutZ β₀ := by
    have : (10 : ℝ) ^ 6 ≤ log β₀ := hlog6
    unfold cutZ; linarith
  have hP₀big : 100 * ac 0 * cutZ βh ≤ Pstar (ac 0) := by
    have h1 := (S₀.hPwin _ hb4).1
    have h2 := S₀.hPc₁
    have h3 : ac 0 ≤ 2 * mAc K K' β₀ ν := by linarith [hb4.2, S₀.hac₁, S₀.hlog]
    have hmA : 0 ≤ mAc K K' β₀ ν := by linarith [S₀.hac₁, S₀.hlog]
    have h6 : 2 * 10 ^ 28 * cutZ βh * mAc K K' β₀ ν ≤ β₀ * mAc K K' β₀ ν :=
      mul_le_mul_of_nonneg_right (by linarith [S₀.hbig]) hmA
    have h7 : cutZ βh * ac 0 ≤ cutZ βh * (2 * mAc K K' β₀ ν) :=
      mul_le_mul_of_nonneg_left h3 hZh0.le
    have h8 : 0 ≤ cutZ βh * ac 0 := mul_nonneg hZh0.le ha00.le
    linarith
  have hP1 : 1 ≤ Pstar (ac 0) := by
    have : 1 ≤ 100 * ac 0 * cutZ βh := by
      have := mul_le_mul ha0big (show (1 : ℝ) ≤ cutZ βh by linarith) (by norm_num)
        ha00.le
      linarith
    linarith
  -- the cold constants, with the cut frozen at `β₀`
  obtain ⟨CS, hCS⟩ : ∃ CS : ℝ → Fun4, CS = fun r => coldSol K K' ν
      (innerC0 + (cutZ βh - cutZ (Bc r))) (Bc r) (ac r) (zc r + (cutZ βh - cutZ (Bc r)))
      (θc r) := ⟨_, rfl⟩
  have hellC : ∀ r, ellC (innerC0 + (cutZ βh - cutZ (Bc r))) (Bc r) (ac r) =
      ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac r) := by
    intro r; unfold ellC ellZ; ring
  have hcold : ∀ r, (β₀ - 1 < Bc r ∧ Bc r < βh ∧ β₀ * exp (-(1 / 24)) < Bc r) →
      ColdRegionSol K K' ν (innerC0 + (cutZ βh - cutZ (Bc r))) (Bc r) (ac r)
        (zc r + (cutZ βh - cutZ (Bc r))) (θc r) (CS r).1 (CS r).2.1 (CS r).2.2.1 (CS r).2.2.2 ∧
      ColdRegionEdge K K' ν (innerC0 + (cutZ βh - cutZ (Bc r))) (Bc r) (ac r)
        (zc r + (cutZ βh - cutZ (Bc r))) (θc r) (CS r).1 (CS r).2.1 (CS r).2.2.1 (CS r).2.2.2 ∧
      coldQ ν (ac r) (θc r) ≤ 10 ^ 4 / Bc r ^ 6 := by
    intro r hr
    obtain ⟨-, b4, b3, b6, hcut, hBβ, I⟩ := hpt r hr
    have hq : coldQ ν (ac r) (θc r) ≤ 10 ^ 4 / Bc r ^ 6 := I.S.hq _ b4 _ b6
    have hc : |innerC0 + (cutZ βh - cutZ (Bc r))| ≤ |innerC0| + 1 :=
      (abs_add_le _ _).trans (by linarith)
    have h1' : |ac r - mAc K K' (Bc r) ν| ≤ 1 := abs_le.mpr ⟨by linarith [b4.1], by linarith [b4.2]⟩
    have h1 : |ac r - acRoot K K' ν (innerC0 + (cutZ βh - cutZ (Bc r))) (coldA K K') (Bc r)| ≤ 1 := by
      rw [acRoot_congr K K' ν (innerC0 + (cutZ βh - cutZ (Bc r))) innerC0]; exact h1'
    have h2 : |zc r + (cutZ βh - cutZ (Bc r)) - (innerC0 + (cutZ βh - cutZ (Bc r)))| ≤ 1 := by
      rw [add_sub_add_right_eq_sub]; exact abs_le.mpr ⟨by linarith [b3.1], by linarith [b3.2]⟩
    have hspec := coldSol_spec (hE _ hc (Bc r) (hBE.trans hBβ) ν hν (ac r) _ (θc r) h1 h2 hq)
    rw [hCS]
    exact ⟨hspec.1, hspec.2, hq⟩
  have hclass : ∀ r, (β₀ - 1 < Bc r ∧ Bc r < βh ∧ β₀ * exp (-(1 / 24)) < Bc r) →
      ColdClass ν (ac r) (muK K ν (innerC0 + (cutZ βh - cutZ β₀)) (ac r)
          (zc r + (cutZ βh - cutZ β₀)))
        (ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac r)) (Bc r) (θc r)
        (CS r).1 (CS r).2.1 (CS r).2.2.1 (CS r).2.2.2 := by
    intro r hr
    obtain ⟨hS, -, hq⟩ := hcold r hr
    obtain ⟨-, -, -, -, -, hBβ, -⟩ := hpt r hr
    have hb1 : 1 ≤ Bc r := by linarith
    have hq8 : 800 * Bc r * coldQ ν (ac r) (θc r) ≤ 1 := by
      obtain ⟨-, -, -, -, -, -, Ir⟩ := hpt r hr
      have hB6 : (10 : ℝ) ^ 6 ≤ Bc r := Ir.S.hlog.trans (Real.log_le_self (by linarith))
      have h52 : Bc r ^ 2 ≤ Bc r ^ 5 := pow_le_pow_right₀ hb1 (by norm_num)
      have hB12 : (10 : ℝ) ^ 12 ≤ Bc r ^ 2 := by
        have := mul_le_mul hB6 hB6 (by norm_num) (by linarith)
        rw [sq]; linarith
      have k1 : 800 * Bc r * coldQ ν (ac r) (θc r) ≤ 800 * Bc r * (10 ^ 4 / Bc r ^ 6) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      have k2 : 800 * Bc r * (10 ^ 4 / Bc r ^ 6) = 8 * 10 ^ 6 / Bc r ^ 5 := by field_simp; ring
      have k3 : 8 * 10 ^ 6 / Bc r ^ 5 ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    have hcl := hS.toClass hq8
    have e1 : muK K ν (innerC0 + (cutZ βh - cutZ (Bc r))) (ac r) (zc r + (cutZ βh - cutZ (Bc r))) =
        muK K ν (innerC0 + (cutZ βh - cutZ β₀)) (ac r) (zc r + (cutZ βh - cutZ β₀)) := by
      rw [muK_shift, muK_shift]
    have e2 : ellZ (innerC0 + (cutZ βh - cutZ (Bc r))) (cutZ (Bc r)) (ac r) =
        ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac r) := by
      unfold ellZ; ring
    rw [e1, e2] at hcl
    exact hcl

  -- the parameter curve of the cold solutions (the cut frozen at `β₀`)
  have hc := innerC0_bounds
  have hν0 : 0 < ν := by linarith [hν.1]
  have hzc0 : |zc 0 - innerC0| ≤ 1 := abs_le.mpr ⟨by linarith [hb3.1], by linarith [hb3.2]⟩
  have hlogμ : Aμ ≤ log β₀ := by
    rw [← Real.log_exp Aμ]; exact Real.log_le_log (exp_pos _) (by linarith)
  have haμ : Aμ ≤ ac 0 := by linarith [hb4.1, S₀.hac₁, S₀.hlog]
  obtain ⟨μ', hμd, -⟩ := hμc ν hν innerC0 da dz haμ hzc0
  have hμd' : HasDerivAt (fun t => muK K ν (innerC0 + (cutZ βh - cutZ β₀)) (ac t) (zc t + (cutZ βh - cutZ β₀))) μ' 0 :=
    hμd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      simp only; rw [muK_shift])
  have dzt : HasDerivAt (fun r => zc r + (cutZ βh - cutZ β₀)) (β₀ / 4 * v.2.2.1) 0 :=
    dz.add_const _
  have hlogA : Ac < log β₀ := by
    rw [← Real.log_exp Ac]; exact Real.log_lt_log (exp_pos _) (by linarith)
  have hA : Ac < ac 0 := by linarith [hb4.1, S₀.hac₁, S₀.hlog]
  have hz0 : ∀ᶠ t in 𝓝 (0 : ℝ), |zc t + (cutZ βh - cutZ β₀) - (innerC0 + (cutZ βh - cutZ β₀))| ≤ 1 := by
    filter_upwards [hgood] with t ht
    obtain ⟨-, -, b3, -⟩ := hpt t ht
    rw [add_sub_add_right_eq_sub]; exact abs_le.mpr ⟨by linarith [b3.1], by linarith [b3.2]⟩
  have hh0 : 64 < (zc 0 + (cutZ βh - cutZ β₀)) + cutZ β₀ := by linarith [hb3.1]
  have hZc0 : 0 ≤ cutZ β₀ + (innerC0 + (cutZ βh - cutZ β₀)) := by linarith
  have hZc1 : cutZ β₀ + (innerC0 + (cutZ βh - cutZ β₀)) < 7 * ac 0 := by
    have := S₀.hach
    have := S₀.hlogh
    linarith [hb4.1]
  obtain ⟨hS0, hE0, hq0⟩ := hcold 0 hgood0
  rw [hBc0] at hS0 hE0 hq0
  have hq0' : (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) ≤ 10 ^ 4 / β₀ ^ 6 := hq0
  have hqnn : 0 ≤ (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) := by positivity
  have hβ4 : (10 : ℝ) ^ 24 ≤ β₀ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hβ6 4
    norm_num at this ⊢; linarith
  have hqβ2 : β₀ ^ 2 * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) ≤ 1 / 10 ^ 20 := by
    have h1 : β₀ ^ 2 * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) ≤ β₀ ^ 2 * (10 ^ 4 / β₀ ^ 6) :=
      mul_le_mul_of_nonneg_left hq0' (by positivity)
    have h2 : β₀ ^ 2 * (10 ^ 4 / β₀ ^ 6) = 10 ^ 4 / β₀ ^ 4 := by field_simp
    have h3 : (10 : ℝ) ^ 4 / β₀ ^ 4 ≤ 1 / 10 ^ 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hβsq : β₀ ≤ β₀ ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hb0.le (by linarith)
  have hβq : β₀ * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) ≤ 1 / 10 ^ 20 := by
    have := mul_le_mul_of_nonneg_right hβsq hqnn
    linarith
  have hq1 : (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) ≤ 1 / 10 ^ 20 := by
    have := le_mul_of_one_le_left hqnn (show (1 : ℝ) ≤ β₀ ^ 2 by linarith)
    linarith
  have hq20 : 20000 * (1 + Bc 0) * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) < 1 := by rw [hBc0]; linarith
  have hclEv : ∀ᶠ t in 𝓝 (0 : ℝ), ColdClass ν (ac t) (muK K ν (innerC0 + (cutZ βh - cutZ β₀)) (ac t)
      (zc t + (cutZ βh - cutZ β₀))) (ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac t)) (Bc t) (θc t)
      (CS t).1 (CS t).2.1 (CS t).2.2.1 (CS t).2.2.2 := hgood.mono fun r hr => hclass r hr
  have hβ0' : 0 < Bc 0 := by rw [hBc0]; exact hb0
  obtain ⟨-, -, -, Dwf, Dlf, hUw, hUl, hDb⟩ := hcc ν hν (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀)
    (a := ac) (z := fun r => zc r + (cutZ βh - cutZ β₀)) (θ := θc) (β := Bc) (t₀ := 0)
    (a' := β₀ / 4 * v.2.2.2.1) (z' := β₀ / 4 * v.2.2.1) (θ' := cutZ βh * (β₀ / 4 * v.2.2.2.2))
    (β' := β₀ / 4) (μ' := μ') da dzt dθ hBc hμd' hA hz0 hh0 hZc0 hZc1 hβ0' hq20
    (fun r => (CS r).1) (fun r => (CS r).2.1) (fun r => (CS r).2.2.1) (fun r => (CS r).2.2.2)
    hclEv
  -- the cut point along the curve
  have ha04 : 4 ≤ ac 0 := by linarith
  obtain ⟨ℓ', hℓd, hℓb⟩ := hasDerivAt_ellZ (c₀ := (innerC0 + (cutZ βh - cutZ β₀))) (Z := cutZ β₀) da ha04 hZc0
  have hℓ₀e : ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac 0) = aEll βh (fcYK K K' β₀ κc ν) := by
    have e1 : aEll βh (fcYK K K' β₀ κc ν) = 1 - (cutZ βh + innerC0) / Pstar (ac 0) := by
      rw [← hY0]; rfl
    rw [e1]; unfold ellZ; ring
  have hξℓ : ξ < ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac 0) := by rw [hℓ₀e]; exact hξ1
  have hℓev : ∀ᶠ r in 𝓝 (0 : ℝ), ξ < ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac r) :=
    hℓd.continuousAt.eventually (eventually_gt_nhds hξℓ)
  -- continuity in `x` of the pulled-back solutions
  have hcw : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousOn
      (fun x => (CS t).2.2.1 (ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac t) * x)) (Icc 0 1) := by
    filter_upwards [hgood, hℓev] with t ht hξt
    have hcl := hclass t ht
    have hℓt : 0 < ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac t) := by linarith
    intro x hx
    have hx' : ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac t) * x ∈ Icc 0 (ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac t)) :=
      ⟨mul_nonneg hℓt.le hx.1, mul_le_of_le_one_right hℓt.le hx.2⟩
    have h1 := ((hcl.ode _ hx').2.2.1).continuousAt
    have h2 : ContinuousAt (fun x => ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac t) * x) x :=
      (continuous_const.mul continuous_id).continuousAt
    exact (h1.comp h2).continuousWithinAt
  have hcl' : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousOn
      (fun x => log ((CS t).1 (ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac t) * x))) (Icc 0 1) := by
    filter_upwards [hgood, hℓev] with t ht hξt
    obtain ⟨hS, -, -⟩ := hcold t ht
    obtain ⟨hode, -, -, -, -, -, hUb, -⟩ := hS
    rw [hellC t] at hode hUb
    have hℓt : 0 < ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac t) := by linarith
    intro x hx
    have hx' : ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac t) * x ∈ Icc 0 (ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac t)) :=
      ⟨mul_nonneg hℓt.le hx.1, mul_le_of_le_one_right hℓt.le hx.2⟩
    have h1 := ((hode _ hx').1).continuousAt
    have h2 : ContinuousAt (fun x => ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac t) * x) x :=
      (continuous_const.mul continuous_id).continuousAt
    exact ((h1.comp h2).log (hUb _ hx').1.ne').continuousWithinAt
  -- the solution at `r = 0`
  have hellC0 := hellC 0
  rw [hBc0] at hellC0
  obtain ⟨hode0, -, -, -, -, -, hUb0, hw'b0, -⟩ := hS0
  rw [hellC0] at hode0 hUb0 hw'b0
  have hξmem : ξ ∈ Icc 0 (ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac 0)) := ⟨hξ0, hξℓ.le⟩
  obtain ⟨dU0, -, dw0, -⟩ := hode0 ξ hξmem
  obtain ⟨hU0pos, -, -, -, hψ1, hψ2⟩ := hUb0 ξ hξmem
  obtain ⟨hw'e, hI0, hI1⟩ := hw'b0 ξ hξmem
  -- from fixed `x` to fixed `ξ`
  have hWx : HasDerivAt (fun t => (CS t).2.2.1 ξ)
      (Dwf (ξ / ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac 0)) -
        ξ * ℓ' * (CS 0).2.2.2 ξ / ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac 0)) 0 :=
    UDeriv.fixed_xi (g := fun r => (CS r).2.2.1) (ℓ := fun r => ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac r))
      hUw hcw hℓd hξ0 hξℓ dw0
  have hLx : HasDerivAt (fun t => log ((CS t).1 ξ))
      (Dlf (ξ / ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac 0)) -
        ξ * ℓ' * ((CS 0).2.1 ξ / (CS 0).1 ξ) / ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac 0)) 0 :=
    UDeriv.fixed_xi (g := fun r y => log ((CS r).1 y)) (ℓ := fun r => ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac r))
      hUl hcl' hℓd hξ0 hξℓ (dU0.log hU0pos.ne')
  -- the profile is the cold solution near `r = 0`
  have hk1 : ∀ r, ξ < ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac r) → ξ ≤ aEll βh (Y r) := by
    intro r hξr
    have e : aEll βh (Y r) = ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac r) := by
      show 1 - (cutZ βh + innerC0) / Pstar (ac r) = _
      unfold ellZ; ring
    rw [e]; exact hξr.le
  have hidW : ∀ᶠ r in 𝓝 (0 : ℝ), asmW K K' (Bc r) ν (mZero K K' (Bc r) ν) ξ = (CS r).2.2.1 ξ := by
    filter_upwards [hgood, hℓev] with r hr hξr
    rw [((hpt r hr).1 ξ hξ0).1]
    have k1 := hk1 r hξr
    rw [hCS]
    simp only [asmWF, glue3, if_pos k1, cPieceF]
    try rfl
  have hidF : ∀ᶠ r in 𝓝 (0 : ℝ),
      asmF K K' (Bc r) ν (mZero K K' (Bc r) ν) ξ = Bc r * ν * (CS r).1 ξ := by
    filter_upwards [hgood, hℓev] with r hr hξr
    rw [((hpt r hr).1 ξ hξ0).2]
    have k1 := hk1 r hξr
    rw [hCS]
    simp only [asmFF, glue3, if_pos k1, cPieceF]
    try rfl
  have hUpos : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < (CS r).1 ξ := by
    filter_upwards [hgood, hℓev] with r hr hξr
    obtain ⟨hS, -, -⟩ := hcold r hr
    obtain ⟨-, -, -, -, -, -, hUb, -⟩ := hS
    rw [hellC r] at hUb
    exact (hUb ξ ⟨hξ0, hξr.le⟩).1
  set Gw := Dwf (ξ / ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac 0)) -
    ξ * ℓ' * (CS 0).2.2.2 ξ / ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac 0) with hGw
  set Gl := Dlf (ξ / ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac 0)) -
    ξ * ℓ' * ((CS 0).2.1 ξ / (CS 0).1 ξ) / ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac 0) with hGl
  have hUd : HasDerivAt (fun r => (CS r).1 ξ) ((CS 0).1 ξ * Gl) 0 := by
    have h := hLx.exp
    rw [exp_log hU0pos] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hUpos] with r hr
    exact (exp_log hr).symm
  have hFd : HasDerivAt (fun r => Bc r * ν * (CS r).1 ξ)
      (β₀ / 4 * ν * (CS 0).1 ξ + Bc 0 * ν * ((CS 0).1 ξ * Gl)) 0 := (hBc.mul_const ν).mul hUd
  set Gf := β₀ / 4 * ν * (CS 0).1 ξ + Bc 0 * ν * ((CS 0).1 ξ * Gl) with hGf
  have hGwd : HasDerivAt (fun r => asmW K K' (Bc r) ν (mZero K K' (Bc r) ν) ξ) Gw 0 :=
    hWx.congr_of_eventuallyEq hidW
  have hGfd : HasDerivAt (fun r => asmF K K' (Bc r) ν (mZero K K' (Bc r) ν) ξ) Gf 0 :=
    hFd.congr_of_eventuallyEq hidF
  -- back to `β`
  set ρ : ℝ → ℝ := fun β => 4 / β₀ * (β - β₀) with hρdef
  have hρ : HasDerivAt ρ (4 / β₀) β₀ := by
    have := ((hasDerivAt_id β₀).sub_const β₀).const_mul (4 / β₀)
    simpa [hρdef] using this
  have hρ0 : ρ β₀ = 0 := by simp [hρdef]
  have hBρ : ∀ β, Bc (ρ β) = β := fun β => by
    simp only [hBcdef, hρdef]; field_simp; ring
  have hwfin : HasDerivAt (fun β => asmW K K' β ν (mZero K K' β ν) ξ) (Gw * (4 / β₀)) β₀ := by
    have h1 : HasDerivAt (fun r => asmW K K' (Bc r) ν (mZero K K' (Bc r) ν) ξ) Gw (ρ β₀) := by
      rw [hρ0]; exact hGwd
    have h2 := h1.comp β₀ hρ
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun β => ?_)
    simp only [Function.comp_apply, hBρ]
  have hffin : HasDerivAt (fun β => asmF K K' β ν (mZero K K' β ν) ξ) (Gf * (4 / β₀)) β₀ := by
    have h1 : HasDerivAt (fun r => asmF K K' (Bc r) ν (mZero K K' (Bc r) ν) ξ) Gf (ρ β₀) := by
      rw [hρ0]; exact hGfd
    have h2 := h1.comp β₀ hρ
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun β => ?_)
    simp only [Function.comp_apply, hBρ]
  have hf0 : asmF K K' β₀ ν (mZero K K' β₀ ν) ξ = β₀ * ν * (CS 0).1 ξ := by
    have h := hidF.self_of_nhds
    rw [hBc0] at h
    exact h
  -- the bounds of the cold corrections at `x = ξ/ℓ`
  generalize hℓ₀ : ellZ (innerC0 + (cutZ βh - cutZ β₀)) (cutZ β₀) (ac 0) = ℓ₀ at hξℓ hξmem hℓ₀e hWx hLx hGw hGl hI1 hψ2 hw'e hDb hUb0 hode0
  have hℓ0 : 0 < ℓ₀ := by linarith
  have hPℓ : Pstar (ac 0) * ℓ₀ = Pstar (ac 0) - (cutZ βh + innerC0) := by
    rw [← hℓ₀]; unfold ellZ; field_simp; ring
  have hℓ1 : ℓ₀ ≤ 1 := by
    have h1 : 0 ≤ cutZ βh + innerC0 := by linarith
    have h2 : Pstar (ac 0) * ℓ₀ ≤ Pstar (ac 0) * 1 := by linarith
    exact le_of_mul_le_mul_left h2 hP0
  have hx₀ : ξ / ℓ₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hξ0 hℓ0.le, (div_le_one hℓ0).mpr hξℓ.le⟩
  obtain ⟨hD1, hD2⟩ := hDb (ξ / ℓ₀) hx₀
  have hβ4' : |β₀ / 4| / Bc 0 = 1 / 4 := by
    rw [hBc0, abs_of_pos (by positivity)]; field_simp
  rw [hβ4', hBc0] at hD1
  rw [hβ4'] at hD2
  -- the sizes
  have hla : |β₀ / 4 * v.2.2.2.1| ≤ 3 / 5 := abs_le.mpr ⟨by linarith [ha'.1], ha'.2⟩
  have hT : (13100 * ac 0 * |β₀ / 4 * v.2.2.2.1| + 80 * ac 0 * |β₀ / 4 * v.2.2.1| + 4 * |cutZ βh * (β₀ / 4 * v.2.2.2.2)| + 1 / 4) ≤ 4000 * cutZ βh := by
    have h1 : 13100 * ac 0 * |β₀ / 4 * v.2.2.2.1| ≤ 13100 * ac 0 * (3 / 5) :=
      mul_le_mul_of_nonneg_left hla (by positivity)
    have h2 : 80 * ac 0 * |β₀ / 4 * v.2.2.1| ≤ 80 * ac 0 * (1 / 32) :=
      mul_le_mul_of_nonneg_left hz' (by positivity)
    linarith
  have hqZ : (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * cutZ βh ≤ β₀ ^ 2 * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) := by
    have h1 : (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * cutZ βh ≤ (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * β₀ := mul_le_mul_of_nonneg_left hZβ hqnn
    have h2 : (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * β₀ ≤ (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * β₀ ^ 2 := mul_le_mul_of_nonneg_left hβsq hqnn
    linarith
  have hβqZ : β₀ * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * cutZ βh ≤ β₀ ^ 2 * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) := by
    have h1 : β₀ * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * cutZ βh ≤ β₀ * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * β₀ :=
      mul_le_mul_of_nonneg_left hZβ (mul_nonneg hb0.le hqnn)
    linarith
  have hqT : (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * (13100 * ac 0 * |β₀ / 4 * v.2.2.2.1| + 80 * ac 0 * |β₀ / 4 * v.2.2.1| + 4 * |cutZ βh * (β₀ / 4 * v.2.2.2.2)| + 1 / 4) ≤ 1 / 10 ^ 16 := by
    have h1 : (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * (13100 * ac 0 * |β₀ / 4 * v.2.2.2.1| + 80 * ac 0 * |β₀ / 4 * v.2.2.1| + 4 * |cutZ βh * (β₀ / 4 * v.2.2.2.2)| + 1 / 4) ≤ (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * (4000 * cutZ βh) := mul_le_mul_of_nonneg_left hT hqnn
    linarith
  have hβqT : β₀ * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * (13100 * ac 0 * |β₀ / 4 * v.2.2.2.1| + 80 * ac 0 * |β₀ / 4 * v.2.2.1| + 4 * |cutZ βh * (β₀ / 4 * v.2.2.2.2)| + 1 / 4) ≤ 1 / 10 ^ 16 := by
    have h1 : β₀ * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * (13100 * ac 0 * |β₀ / 4 * v.2.2.2.1| + 80 * ac 0 * |β₀ / 4 * v.2.2.1| + 4 * |cutZ βh * (β₀ / 4 * v.2.2.2.2)| + 1 / 4) ≤ β₀ * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * (4000 * cutZ βh) :=
      mul_le_mul_of_nonneg_left hT (mul_nonneg hb0.le hqnn)
    linarith
  -- `|w'(ξ)| ≤ P`
  have hkB : kernelB (Pstar (ac 0)) ℓ₀ ξ ≤ 2 / Pstar (ac 0) := kernelB_le_two hP1 hξℓ.le
  have hI1b : 800 * β₀ * Pstar (ac 0) ^ 2 * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * kernelB (Pstar (ac 0)) ℓ₀ ξ ≤ Pstar (ac 0) := by
    have h1 : 800 * β₀ * Pstar (ac 0) ^ 2 * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * kernelB (Pstar (ac 0)) ℓ₀ ξ ≤
        800 * β₀ * Pstar (ac 0) ^ 2 * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * (2 / Pstar (ac 0)) :=
      mul_le_mul_of_nonneg_left hkB (by positivity)
    have h2 : 800 * β₀ * Pstar (ac 0) ^ 2 * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * (2 / Pstar (ac 0)) =
        1600 * (β₀ * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2))) * Pstar (ac 0) := by field_simp; ring
    have h3 : 1600 * (β₀ * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2))) * Pstar (ac 0) ≤ 1 * Pstar (ac 0) :=
      mul_le_mul_of_nonneg_right (by linarith) hP0.le
    linarith
  have hWd0 : 0 ≤ Wd (ac 0) ξ := Wd_nonneg ha00.le hξ0
  have hWd1 : Wd (ac 0) ξ ≤ Pstar (ac 0) := by
    rw [← Wd_one ha00]; exact Wd_mono ha00.le hξ0 (hξℓ.le.trans hℓ1)
  have hw'P : |(CS 0).2.2.2 ξ| ≤ Pstar (ac 0) := by
    rw [hw'e, abs_le]; constructor <;> linarith
  -- `|U'/U(ξ)| ≤ P`
  have hψb : 800 * Pstar (ac 0) ^ 2 * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * kernelB (Pstar (ac 0)) ℓ₀ ξ ≤ Pstar (ac 0) / 2 := by
    have h1 : 800 * Pstar (ac 0) ^ 2 * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * kernelB (Pstar (ac 0)) ℓ₀ ξ ≤
        800 * Pstar (ac 0) ^ 2 * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * (2 / Pstar (ac 0)) :=
      mul_le_mul_of_nonneg_left hkB (by positivity)
    have h2 : 800 * Pstar (ac 0) ^ 2 * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * (2 / Pstar (ac 0)) = 1600 * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * Pstar (ac 0) := by
      field_simp; ring
    have h3 : 1600 * (exp (θc 0) / (ν * Pstar (ac 0) ^ 2)) * Pstar (ac 0) ≤ 1 / 2 * Pstar (ac 0) :=
      mul_le_mul_of_nonneg_right (by linarith) hP0.le
    linarith
  have hzz : |(zc 0 + (cutZ βh - cutZ β₀)) - (innerC0 + (cutZ βh - cutZ β₀))| ≤ 1 := by rw [add_sub_add_right_eq_sub]; exact hzc0
  obtain ⟨hCD, -, -⟩ := hF.coldDataH_regimeZ (c₀ := (innerC0 + (cutZ βh - cutZ β₀))) (Z := cutZ β₀) (z := (zc 0 + (cutZ βh - cutZ β₀))) hν
    (by linarith) hh0.le hZc0 hZc1.le hzz
  rw [hℓ₀] at hCD
  have hμK0 : 0 < muK K ν (innerC0 + (cutZ βh - cutZ β₀)) (ac 0) (zc 0 + (cutZ βh - cutZ β₀)) := hF.muK_pos hν (by linarith) hzz
  obtain ⟨hUK'0, hψanti⟩ := hCD.logderiv_anti hμK0
  have hℓmem : ℓ₀ ∈ Icc 0 ℓ₀ := ⟨hℓ0.le, le_rfl⟩
  have hψKξ : UKc' K K' ν (innerC0 + (cutZ βh - cutZ β₀)) (ac 0) (zc 0 + (cutZ βh - cutZ β₀)) ξ / UKc K ν (innerC0 + (cutZ βh - cutZ β₀)) (ac 0) (zc 0 + (cutZ βh - cutZ β₀)) ξ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (hUK'0 ξ hξmem) (hCD.pos ξ hξmem).le
  have hψKℓ : UKc' K K' ν (innerC0 + (cutZ βh - cutZ β₀)) (ac 0) (zc 0 + (cutZ βh - cutZ β₀)) ℓ₀ / UKc K ν (innerC0 + (cutZ βh - cutZ β₀)) (ac 0) (zc 0 + (cutZ βh - cutZ β₀)) ℓ₀ ≤
      UKc' K K' ν (innerC0 + (cutZ βh - cutZ β₀)) (ac 0) (zc 0 + (cutZ βh - cutZ β₀)) ξ / UKc K ν (innerC0 + (cutZ βh - cutZ β₀)) (ac 0) (zc 0 + (cutZ βh - cutZ β₀)) ξ :=
    hψanti hξmem hℓmem hξℓ.le
  have hcβ : |(innerC0 + (cutZ βh - cutZ β₀))| + 1000 ≤ log β₀ := by
    have : |(innerC0 + (cutZ βh - cutZ β₀))| ≤ |innerC0| + 1 := (abs_add_le _ _).trans (by
      have : |cutZ βh - cutZ β₀| ≤ 1 := by
        rw [abs_le]; constructor <;> (unfold cutZ; linarith)
      linarith)
    have : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  obtain ⟨-, -, hKe⟩ := hF.kummer_edge_regime (c₀ := (innerC0 + (cutZ βh - cutZ β₀))) (β := β₀) (a := ac 0) (z := (zc 0 + (cutZ βh - cutZ β₀))) hν
    hcβ (by linarith [hb4.1, S₀.hac₁]) hzz
  rw [ellC_eq_ellZ, hℓ₀] at hKe
  have hεK : 80 * ac 0 * cutZ β₀ / Pstar (ac 0) ≤ 1 := by
    rw [div_le_one hP0]
    have : ac 0 * cutZ β₀ ≤ ac 0 * cutZ βh := mul_le_mul_of_nonneg_left hZ0le ha00.le
    linarith
  have hKe' := (abs_le.mp (hKe.trans hεK)).2
  have hh64 : (64 : ℝ) ≤ (zc 0 + (cutZ βh - cutZ β₀)) + cutZ β₀ := hh0.le
  have hPh : 0 < Pstar (ac 0) / ((zc 0 + (cutZ βh - cutZ β₀)) + cutZ β₀) := div_pos hP0 (by linarith)
  have hkk : -UKc' K K' ν (innerC0 + (cutZ βh - cutZ β₀)) (ac 0) (zc 0 + (cutZ βh - cutZ β₀)) ℓ₀ / UKc K ν (innerC0 + (cutZ βh - cutZ β₀)) (ac 0) (zc 0 + (cutZ βh - cutZ β₀)) ℓ₀ ≤
      2 * (Pstar (ac 0) / ((zc 0 + (cutZ βh - cutZ β₀)) + cutZ β₀)) := by
    have : -UKc' K K' ν (innerC0 + (cutZ βh - cutZ β₀)) (ac 0) (zc 0 + (cutZ βh - cutZ β₀)) ℓ₀ / UKc K ν (innerC0 + (cutZ βh - cutZ β₀)) (ac 0) (zc 0 + (cutZ βh - cutZ β₀)) ℓ₀ /
        (Pstar (ac 0) / ((zc 0 + (cutZ βh - cutZ β₀)) + cutZ β₀)) ≤ 2 := by linarith
    rwa [div_le_iff₀ hPh] at this
  have hP64 : Pstar (ac 0) / ((zc 0 + (cutZ βh - cutZ β₀)) + cutZ β₀) ≤ Pstar (ac 0) / 64 :=
    div_le_div_of_nonneg_left hP0.le (by norm_num) hh64
  have hψKℓ' : -(Pstar (ac 0)) ≤ UKc' K K' ν (innerC0 + (cutZ βh - cutZ β₀)) (ac 0) (zc 0 + (cutZ βh - cutZ β₀)) ℓ₀ / UKc K ν (innerC0 + (cutZ βh - cutZ β₀)) (ac 0) (zc 0 + (cutZ βh - cutZ β₀)) ℓ₀ := by
    have e : UKc' K K' ν (innerC0 + (cutZ βh - cutZ β₀)) (ac 0) (zc 0 + (cutZ βh - cutZ β₀)) ℓ₀ / UKc K ν (innerC0 + (cutZ βh - cutZ β₀)) (ac 0) (zc 0 + (cutZ βh - cutZ β₀)) ℓ₀ =
        -(-UKc' K K' ν (innerC0 + (cutZ βh - cutZ β₀)) (ac 0) (zc 0 + (cutZ βh - cutZ β₀)) ℓ₀ / UKc K ν (innerC0 + (cutZ βh - cutZ β₀)) (ac 0) (zc 0 + (cutZ βh - cutZ β₀)) ℓ₀) := by ring
    rw [e]; linarith
  have hψP : |(CS 0).2.1 ξ / (CS 0).1 ξ| ≤ Pstar (ac 0) := by
    rw [abs_le]; constructor <;> linarith
  -- the depth
  have hpb : pbD (ℓ₀ ^ 2 * ac 0) (ξ / ℓ₀) = depth (ac 0) ℓ₀ ξ := by
    rw [pbD_eq_depth, show ℓ₀ ^ 2 * ac 0 = ac 0 * ℓ₀ ^ 2 by ring, ← depth_scale hℓ0,
      show ℓ₀ * (ξ / ℓ₀) = ξ by field_simp]
  rw [hpb] at hD1
  have hdep0 : 0 ≤ depth (ac 0) ℓ₀ ξ := depth_nonneg ha00.le hξmem
  have hdep : depth (ac 0) ℓ₀ ξ ≤ Pstar (ac 0) * (ℓ₀ - ξ) := by
    have := depth_le_of_le_one ha00.le hξ0 hξℓ.le hℓ1
    rwa [Wd_one ha00] at this
  have hζle : innerC0 + Pstar (ac 0) * (ξ - 1) ≤ -cutZ βh := by
    have := mul_lt_mul_of_pos_left hξℓ hP0
    linarith
  -- the transport
  have htr : ∀ g₁ : ℝ, |ξ * ℓ' * g₁ / ℓ₀| ≤ |ℓ'| * |g₁| := by
    intro g₁
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hξ0, abs_of_pos hℓ0, div_le_iff₀ hℓ0]
    have := mul_le_mul_of_nonneg_right hξℓ.le (mul_nonneg (abs_nonneg ℓ') (abs_nonneg g₁))
    linarith
  have hℓP : |ℓ'| * Pstar (ac 0) ≤ (cutZ βh + innerC0) * (3 / 5) := by
    have h1 : (cutZ β₀ + (innerC0 + (cutZ βh - cutZ β₀))) * |β₀ / 4 * v.2.2.2.1| ≤ (cutZ β₀ + (innerC0 + (cutZ βh - cutZ β₀))) * (3 / 5) :=
      mul_le_mul_of_nonneg_left hla hZc0
    have e : cutZ β₀ + (innerC0 + (cutZ βh - cutZ β₀)) = cutZ βh + innerC0 := by ring
    rw [e] at h1
    linarith
  have htw : |ξ * ℓ' * (CS 0).2.2.2 ξ / ℓ₀| ≤ (cutZ βh + innerC0) * (3 / 5) := by
    refine (htr _).trans ?_
    have := mul_le_mul_of_nonneg_left hw'P (abs_nonneg ℓ')
    linarith
  have htl : |ξ * ℓ' * ((CS 0).2.1 ξ / (CS 0).1 ξ) / ℓ₀| ≤ (cutZ βh + innerC0) * (3 / 5) := by
    refine (htr _).trans ?_
    have := mul_le_mul_of_nonneg_left hψP (abs_nonneg ℓ')
    linarith
  -- assembly
  have hdep' : 2 * |β₀ / 4 * v.2.2.2.1| * depth (ac 0) ℓ₀ ξ ≤ 2 * (3 / 5) * depth (ac 0) ℓ₀ ξ :=
    mul_le_mul_of_nonneg_right (by linarith) hdep0
  have hGwb : |Gw| ≤ 18 / 5 + 6 / 5 * -(innerC0 + Pstar (ac 0) * (ξ - 1)) := by
    have h1 := abs_sub (Dwf (ξ / ℓ₀)) (ξ * ℓ' * (CS 0).2.2.2 ξ / ℓ₀)
    rw [hGw]
    linarith
  have hla' : 1300 * ac 0 * |β₀ / 4 * v.2.2.2.1| ≤ 1300 * ac 0 * (3 / 5) :=
    mul_le_mul_of_nonneg_left hla (by positivity)
  have hlz' : 8 * ac 0 * |β₀ / 4 * v.2.2.1| ≤ 8 * ac 0 * (1 / 32) :=
    mul_le_mul_of_nonneg_left hz' (by positivity)
  have hGlb : |Gl| ≤ 392 * cutZ βh + 2 := by
    have h1 := abs_sub (Dlf (ξ / ℓ₀)) (ξ * ℓ' * ((CS 0).2.1 ξ / (CS 0).1 ξ) / ℓ₀)
    rw [hGl]
    linarith
  have hf0pos : 0 < β₀ * ν * (CS 0).1 ξ := by positivity
  refine ⟨Gw * (4 / β₀), Gf * (4 / β₀), hwfin, hffin, ?_, ?_, ?_⟩
  · have e : β₀ * (Gw * (4 / β₀)) = 4 * Gw := by field_simp
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← hac0]
    have hm := le_max_right 0 (-(innerC0 + Pstar (ac 0) * (ξ - 1)))
    linarith
  · have e : β₀ * (Gf * (4 / β₀)) = β₀ * ν * (CS 0).1 ξ * (1 + 4 * Gl) := by
      rw [hGf, hBc0]; field_simp
    rw [e, hf0, ← hac0, abs_mul, abs_of_pos hf0pos]
    have h1 : |1 + 4 * Gl| ≤ 2000 * (1 + |innerC0 + Pstar (ac 0) * (ξ - 1)|) := by
      have h2 := abs_add_le 1 (4 * Gl)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_one] at h2
      have h3 : cutZ βh ≤ |innerC0 + Pstar (ac 0) * (ξ - 1)| := by
        rw [abs_of_neg (by linarith)]; linarith
      linarith
    calc β₀ * ν * (CS 0).1 ξ * |1 + 4 * Gl| = |1 + 4 * Gl| * (β₀ * ν * (CS 0).1 ξ) := by ring
      _ ≤ 2000 * (1 + |innerC0 + Pstar (ac 0) * (ξ - 1)|) * (β₀ * ν * (CS 0).1 ξ) :=
        mul_le_mul_of_nonneg_right h1 hf0pos.le
  · -- the sharp cold bound `|βḟ| ≤ (1600Ẑ + 10)f`
    have e : β₀ * (Gf * (4 / β₀)) = β₀ * ν * (CS 0).1 ξ * (1 + 4 * Gl) := by
      rw [hGf, hBc0]; field_simp
    rw [e, hf0, abs_mul, abs_of_pos hf0pos]
    have h1 : |1 + 4 * Gl| ≤ 1600 * cutZ βh + 10 := by
      have h2 := abs_add_le 1 (4 * Gl)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_one] at h2
      linarith
    calc β₀ * ν * (CS 0).1 ξ * |1 + 4 * Gl| = |1 + 4 * Gl| * (β₀ * ν * (CS 0).1 ξ) := by ring
      _ ≤ (1600 * cutZ βh + 10) * (β₀ * ν * (CS 0).1 ξ) :=
        mul_le_mul_of_nonneg_right h1 hf0pos.le

/-- The case of the cut `β₀e^{1/24}`. -/
theorem cold_param (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ ξ : ℝ, 0 ≤ ξ →
      ξ < aEll (β₀ * exp (1 / 24)) (fcY K K' β₀ ν) →
      ∃ wd fd : ℝ, HasDerivAt (fun β => asmW K K' β ν (mZero K K' β ν) ξ) wd β₀ ∧
        HasDerivAt (fun β => asmF K K' β ν (mZero K K' β ν) ξ) fd β₀ ∧
        |β₀ * wd| ≤ 200 * (1 + max 0 (-(innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1)))) ∧
        |β₀ * fd| ≤ 2000 * (1 + |innerC0 + Pstar (mZero K K' β₀ ν).2.2.2.1 * (ξ - 1)|) *
          asmF K K' β₀ ν (mZero K K' β₀ ν) ξ := by
  obtain ⟨β₁, h⟩ := cold_paramK hF
  refine ⟨β₁, fun β₀ hβ₀ ν hν ξ hξ0 hξ1 => ?_⟩
  obtain ⟨wd, fd, d1, d2, b1, b2, -⟩ := h β₀ hβ₀ (1 / 24) ⟨by norm_num, le_rfl⟩ ν hν ξ hξ0 hξ1
  exact ⟨wd, fd, d1, d2, b1, b2⟩

end ThermoBlowup
