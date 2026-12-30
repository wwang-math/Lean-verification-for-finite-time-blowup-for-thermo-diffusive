/-
# Task F, part 10: traces, multipliers and the point-source energy (Theorem
`nativesectorv4:green`, equation `nativesectorv4:anchored-trace`)

* `trace_local`: on an interval `[s, s + δ] ⊂ [L, ∞)` where `W₀ ≥ m > 0`,
  `|v(t)|² ≤ 2/(δm)∫W₀|v|² + 2δ‖v'‖²`; `trace_far`: `|v(t)|² ≤ (2/√κ₀)(∫W₀|v|² + ‖v'‖²)`
  on the whole half-line (`W₀ ≥ κ₀`).
* `anchored_trace` (**`nativesectorv4:anchored-trace`**): if `W₀ ≥ c_h` on `[h, H]`
  (`L ≤ h`, `h + 1 ≤ H`), then for `L ≤ t ≤ H`, with `ℓ(t) = 1 + (h - t)₊`,
  `|v(t)|² ≤ (6 + 4/c_h) ℓ(t) (‖v'‖² + ∫W₀|v|²)`.
* `Mult`, `mulH`: multiplication by a bounded absolutely continuous real function `ρ` with
  bounded derivative maps `V` into `V` (`mulH_mem`), with `(ρv)(t) = ρ(t)v(t)` (`rep_mulH`).
* `green_energy` (**the point-source energy**): with `m = min(c_ω, c_W)`,
  `‖g_y'‖² + ∫W₀|g_y|² ≤ C_tr ℓ(y)/m²`, `|g_y(y)| ≤ C_tr ℓ(y)/m`, `c_θ|g_y(L)|² ≤ C_tr ℓ(y)/m`,
  and `|G(t, y)| ≤ C_tr √(ℓ(t)ℓ(y))/m` for `t, y ∈ [L, H]` (`kernel_core`).
-/
import ThermoBlowup.SectorGreen3

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal

namespace ThermoBlowup.SectorGreen

namespace Robin

variable {S : Robin}

lemma integrable_W₀_sq (U : Lp ℂ 2 S.μ₂) :
    Integrable (fun t => S.W₀ t * ‖(U : ℝ → ℂ) t‖ ^ 2) S.μ₁ := by
  have hsq : Integrable (fun t => ‖(U : ℝ → ℂ) t‖ ^ 2) S.μ₂ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
  exact (integrable_μ₂_iff _).mp hsq

lemma norm_sq_μ₂ (U : Lp ℂ 2 S.μ₂) :
    ‖U‖ ^ 2 = ∫ t, S.W₀ t * ‖(U : ℝ → ℂ) t‖ ^ 2 ∂S.μ₁ := by
  rw [norm_sq_eq_integral, integral_μ₂]; rfl

lemma ae_gt_L : ∀ᵐ t ∂S.μ₁, S.L < t := by
  rw [μ₁, ae_restrict_iff' measurableSet_Ioi]
  exact ae_of_all _ fun t ht => ht

/-- `|v(t) - v(r)| ≤ √|t - r|‖v'‖` in both orders. -/
lemma norm_rep_sub_le' (v : S.H) {r t : ℝ} (hr : S.L ≤ r) (ht : S.L ≤ t) :
    ‖rep v t - rep v r‖ ≤ √|t - r| * ‖dw v‖ := by
  rcases le_total r t with hrt | htr
  · rw [abs_of_nonneg (sub_nonneg.mpr hrt)]
    exact norm_rep_sub_le v hr hrt
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htr), norm_sub_rev]
    exact norm_rep_sub_le v ht htr

/-- `∫_{(s, s+δ]} |v|² ≤ (1/m) ∫ W₀|v|²` where `W₀ ≥ m`. -/
lemma setIntegral_rep_sq_le {v : S.H} (hv : v ∈ S.V) {s δ m : ℝ} (hs : S.L ≤ s) (hm : 0 < m)
    (hW : ∀ r ∈ Ioc s (s + δ), m ≤ S.W₀ r) :
    ∫ r in Ioc s (s + δ), ‖rep v r‖ ^ 2 ≤ ‖fn v‖ ^ 2 / m := by
  have h1 : ∫ r in Ioc s (s + δ), ‖rep v r‖ ^ 2 =
      ∫ r in Ioc s (s + δ), ‖(fn v : ℝ → ℂ) r‖ ^ 2 := by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have h' := (ae_restrict_iff' measurableSet_Ioi).mp (fn_ae_rep hv)
    filter_upwards [h'] with r hr hrI
    rw [hr (lt_of_le_of_lt hs hrI.1)]
  have hint : Integrable (fun t => S.W₀ t * ‖(fn v : ℝ → ℂ) t‖ ^ 2) S.μ₁ := integrable_W₀_sq _
  have hint' : IntegrableOn (fun t => S.W₀ t * ‖(fn v : ℝ → ℂ) t‖ ^ 2) (Ioc s (s + δ)) := by
    have := hint.restrict (s := Ioc s (s + δ))
    rwa [μ₁_restrict_Ioc' hs] at this
  have hint2 : IntegrableOn (fun t => ‖(fn v : ℝ → ℂ) t‖ ^ 2) (Ioc s (s + δ)) := by
    refine (hint'.const_mul m⁻¹).mono' ?_ ((ae_restrict_iff' measurableSet_Ioc).mpr
      (ae_of_all _ fun r hr => ?_))
    · exact (((Lp.aestronglyMeasurable (fn v)).mono_ac μ₁_ac).norm.pow 2).mono_measure
        (by rw [← μ₁_restrict_Ioc' hs]; exact Measure.restrict_le_self)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_assoc]
      have : 1 ≤ m⁻¹ * S.W₀ r := by
        rw [← div_eq_inv_mul, le_div_iff₀ hm, one_mul]; exact hW r hr
      nlinarith [sq_nonneg ‖(fn v : ℝ → ℂ) r‖]
  have h2 : ∫ r in Ioc s (s + δ), ‖(fn v : ℝ → ℂ) r‖ ^ 2 ≤
      ∫ r in Ioc s (s + δ), m⁻¹ * (S.W₀ r * ‖(fn v : ℝ → ℂ) r‖ ^ 2) := by
    refine setIntegral_mono_on hint2 (hint'.const_mul _) measurableSet_Ioc fun r hr => ?_
    rw [← mul_assoc]
    have : 1 ≤ m⁻¹ * S.W₀ r := by
      rw [← div_eq_inv_mul, le_div_iff₀ hm, one_mul]; exact hW r hr
    nlinarith [sq_nonneg ‖(fn v : ℝ → ℂ) r‖]
  have h3 : ∫ r in Ioc s (s + δ), S.W₀ r * ‖(fn v : ℝ → ℂ) r‖ ^ 2 ≤ ‖fn v‖ ^ 2 := by
    rw [norm_sq_μ₂, ← μ₁_restrict_Ioc' hs]
    exact setIntegral_le_integral hint (ae_of_all _ fun r => mul_nonneg (W₀_pos r).le
      (sq_nonneg _))
  rw [h1, integral_const_mul] at *
  rw [div_eq_inv_mul]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hm.le))

/-- **The local trace**: `|v(t)|² ≤ 2/(δm)∫W₀|v|² + 2δ‖v'‖²` for `t ∈ [s, s + δ]`. -/
theorem trace_local {v : S.H} (hv : v ∈ S.V) {s δ t m : ℝ} (hs : S.L ≤ s) (hδ : 0 < δ)
    (ht : t ∈ Icc s (s + δ)) (hm : 0 < m) (hW : ∀ r ∈ Ioc s (s + δ), m ≤ S.W₀ r) :
    ‖rep v t‖ ^ 2 ≤ 2 / (δ * m) * ‖fn v‖ ^ 2 + 2 * δ * ‖dw v‖ ^ 2 := by
  have hpt : ∀ r ∈ Ioc s (s + δ), ‖rep v t‖ ^ 2 ≤ 2 * ‖rep v r‖ ^ 2 + 2 * δ * ‖dw v‖ ^ 2 := by
    intro r hr
    have h0 : |t - r| ≤ δ := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hr.1, hr.2]
    have h1 : ‖rep v t - rep v r‖ ≤ √δ * ‖dw v‖ :=
      (norm_rep_sub_le' v (hs.trans hr.1.le) (hs.trans ht.1)).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h0) (norm_nonneg _))
    have h2 : ‖rep v t‖ ≤ ‖rep v r‖ + √δ * ‖dw v‖ := by
      calc ‖rep v t‖ = ‖rep v r + (rep v t - rep v r)‖ := by ring_nf
        _ ≤ ‖rep v r‖ + ‖rep v t - rep v r‖ := norm_add_le _ _
        _ ≤ ‖rep v r‖ + √δ * ‖dw v‖ := by linarith
    have h3 : (√δ * ‖dw v‖) ^ 2 = δ * ‖dw v‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hδ.le]
    nlinarith [sq_nonneg (‖rep v r‖ - √δ * ‖dw v‖), norm_nonneg (rep v t),
      norm_nonneg (rep v r), mul_nonneg (Real.sqrt_nonneg δ) (norm_nonneg (dw v))]
  have hcont : ContinuousOn (fun r => ‖rep v r‖ ^ 2) (Icc s (s + δ)) :=
    ((continuousOn_rep v).mono fun r (hr : r ∈ Icc s (s + δ)) =>
      (show S.L ≤ r from hs.trans hr.1)).norm.pow 2
  have hintI : IntegrableOn (fun r => ‖rep v r‖ ^ 2) (Ioc s (s + δ)) :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hfin : volume (Ioc s (s + δ)) ≠ ∞ := by simp [Real.volume_Ioc]
  have hi1 : IntegrableOn (fun r => 2 * ‖rep v r‖ ^ 2) (Ioc s (s + δ)) := hintI.const_mul 2
  have hi2 : IntegrableOn (fun _ : ℝ => 2 * δ * ‖dw v‖ ^ 2) (Ioc s (s + δ)) :=
    integrableOn_const hfin
  have hi3 : IntegrableOn (fun r => 2 * ‖rep v r‖ ^ 2 + 2 * δ * ‖dw v‖ ^ 2) (Ioc s (s + δ)) :=
    hi1.add hi2
  have hmono : ∫ _ in Ioc s (s + δ), ‖rep v t‖ ^ 2 ≤
      ∫ r in Ioc s (s + δ), (2 * ‖rep v r‖ ^ 2 + 2 * δ * ‖dw v‖ ^ 2) :=
    setIntegral_mono_on (integrableOn_const hfin) hi3 measurableSet_Ioc hpt
  have hvol : volume.real (Ioc s (s + δ)) = δ := by
    rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
  rw [setIntegral_const, integral_add hi1 hi2, integral_const_mul, setIntegral_const, hvol,
    smul_eq_mul, smul_eq_mul] at hmono
  have hI := setIntegral_rep_sq_le hv hs hm hW
  rw [div_mul_eq_mul_div, mul_comm (2 : ℝ) (‖fn v‖ ^ 2), mul_div_assoc, div_mul_eq_div_div] at *
  have key : δ * ‖rep v t‖ ^ 2 ≤ δ * (2 * (‖fn v‖ ^ 2 / m) / δ + 2 * δ * ‖dw v‖ ^ 2) := by
    rw [mul_add, mul_div_cancel₀ _ hδ.ne']
    nlinarith
  have := le_of_mul_le_mul_left key hδ
  calc ‖rep v t‖ ^ 2 ≤ 2 * (‖fn v‖ ^ 2 / m) / δ + 2 * δ * ‖dw v‖ ^ 2 := this
    _ = _ := by field_simp

/-- **The far trace** on the whole half-line: `|v(t)|² ≤ (2/√κ₀)(∫W₀|v|² + ‖v'‖²)`. -/
theorem trace_far {v : S.H} (hv : v ∈ S.V) {t : ℝ} (ht : S.L ≤ t) :
    ‖rep v t‖ ^ 2 ≤ 2 / √S.κ₀ * (‖fn v‖ ^ 2 + ‖dw v‖ ^ 2) := by
  have hk := Real.sqrt_pos.mpr S.pos
  have h := trace_local hv (s := t) (δ := (√S.κ₀)⁻¹) (m := S.κ₀) ht (inv_pos.mpr hk)
    ⟨le_rfl, by linarith [inv_pos.mpr hk]⟩ S.pos fun r _ => S.low r
  have e0 : (√S.κ₀)⁻¹ * S.κ₀ = √S.κ₀ := by
    rw [inv_mul_eq_div, div_eq_iff hk.ne', Real.mul_self_sqrt S.pos.le]
  have e1 : 2 / ((√S.κ₀)⁻¹ * S.κ₀) = 2 / √S.κ₀ := by rw [e0]
  have e2 : 2 * (√S.κ₀)⁻¹ = 2 / √S.κ₀ := by ring
  rw [e1, e2] at h
  linarith

/-- The anchor weight `ℓ(t) = 1 + (h - t)₊`. -/
noncomputable def ell0 (h t : ℝ) : ℝ := 1 + max (h - t) 0

lemma one_le_ell0 (h t : ℝ) : 1 ≤ ell0 h t := by
  unfold ell0; linarith [le_max_right (h - t) 0]

/-- **The anchored trace** (`nativesectorv4:anchored-trace`): if `W₀ ≥ c_h` on `[h, H]`, then
`|v(t)|² ≤ (6 + 4/c_h) ℓ(t)(‖v'‖² + ∫W₀|v|²)` for `L ≤ t ≤ H`. -/
theorem anchored_trace {v : S.H} (hv : v ∈ S.V) {h H ch : ℝ} (hLh : S.L ≤ h) (hhH : h + 1 ≤ H)
    (hch : 0 < ch) (hW : ∀ r ∈ Icc h H, ch ≤ S.W₀ r) {t : ℝ} (ht : S.L ≤ t) (htH : t ≤ H) :
    ‖rep v t‖ ^ 2 ≤ (6 + 4 / ch) * ell0 h t * (‖dw v‖ ^ 2 + ‖fn v‖ ^ 2) := by
  have hE : 0 ≤ ‖dw v‖ ^ 2 + ‖fn v‖ ^ 2 := by positivity
  -- the bound on `[h, H]`
  have hloc : ∀ τ ∈ Icc h H, ‖rep v τ‖ ^ 2 ≤ (2 + 2 / ch) * (‖dw v‖ ^ 2 + ‖fn v‖ ^ 2) := by
    intro τ hτ
    set s := min τ (H - 1)
    have hs1 : h ≤ s := le_min hτ.1 (by linarith)
    have hτs : τ ∈ Icc s (s + 1) := by
      refine ⟨min_le_left _ _, ?_⟩
      have : τ - 1 ≤ s := le_min (by linarith) (by linarith [hτ.2])
      linarith
    have hWs : ∀ r ∈ Ioc s (s + 1), ch ≤ S.W₀ r := fun r hr =>
      hW r ⟨hs1.trans hr.1.le, hr.2.trans (by linarith [min_le_right τ (H - 1)])⟩
    have := trace_local hv (hLh.trans hs1) one_pos hτs hch hWs
    have e : 2 / (1 * ch) * ‖fn v‖ ^ 2 + 2 * 1 * ‖dw v‖ ^ 2 ≤
        (2 + 2 / ch) * (‖dw v‖ ^ 2 + ‖fn v‖ ^ 2) := by
      have : 0 ≤ 2 / ch := by positivity
      rw [one_mul, mul_one]
      nlinarith [sq_nonneg ‖dw v‖, sq_nonneg ‖fn v‖]
    linarith
  have hc0 : 0 ≤ 2 / ch := by positivity
  rcases le_total h t with hht | hth
  · have h1 := hloc t ⟨hht, htH⟩
    have h2 : ell0 h t = 1 := by unfold ell0; rw [max_eq_right (by linarith)]; ring
    rw [h2, mul_one]
    have : 0 ≤ (‖dw v‖ ^ 2 + ‖fn v‖ ^ 2) / ch := by positivity
    have e : (6 + 4 / ch) * (‖dw v‖ ^ 2 + ‖fn v‖ ^ 2) - (2 + 2 / ch) * (‖dw v‖ ^ 2 + ‖fn v‖ ^ 2) =
        4 * (‖dw v‖ ^ 2 + ‖fn v‖ ^ 2) + 2 * ((‖dw v‖ ^ 2 + ‖fn v‖ ^ 2) / ch) := by ring
    linarith
  · -- integrate from `t` to the anchor `h`
    have h1 := hloc h ⟨le_rfl, by linarith⟩
    have h2 : ‖rep v h - rep v t‖ ≤ √(h - t) * ‖dw v‖ := norm_rep_sub_le v ht hth
    have h3 : ‖rep v t‖ ≤ ‖rep v h‖ + √(h - t) * ‖dw v‖ := by
      calc ‖rep v t‖ = ‖rep v h - (rep v h - rep v t)‖ := by ring_nf
        _ ≤ ‖rep v h‖ + ‖rep v h - rep v t‖ := norm_sub_le _ _
        _ ≤ _ := by linarith
    have h4 : (√(h - t) * ‖dw v‖) ^ 2 = (h - t) * ‖dw v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    have h5 : ‖rep v t‖ ^ 2 ≤ 2 * ‖rep v h‖ ^ 2 + 2 * ((h - t) * ‖dw v‖ ^ 2) := by
      nlinarith [sq_nonneg (‖rep v h‖ - √(h - t) * ‖dw v‖), norm_nonneg (rep v t),
        norm_nonneg (rep v h), mul_nonneg (Real.sqrt_nonneg (h - t)) (norm_nonneg (dw v))]
    have h6 : ell0 h t = 1 + (h - t) := by unfold ell0; rw [max_eq_left (by linarith)]
    rw [h6]
    set E := ‖dw v‖ ^ 2 + ‖fn v‖ ^ 2 with hEd
    have h7 : (h - t) * ‖dw v‖ ^ 2 ≤ (h - t) * E :=
      mul_le_mul_of_nonneg_left (by rw [hEd]; nlinarith [sq_nonneg ‖fn v‖]) (by linarith)
    have h8 : 0 ≤ (h - t) * E := mul_nonneg (by linarith) hE
    have h9 : 0 ≤ 4 / ch * ((h - t) * E) := by positivity
    have e : (6 + 4 / ch) * (1 + (h - t)) * E - (2 * ((2 + 2 / ch) * E) + 2 * ((h - t) * E)) =
        2 * E + 4 * ((h - t) * E) + 4 / ch * ((h - t) * E) := by ring
    have h10 : ‖rep v t‖ ^ 2 ≤ 2 * ((2 + 2 / ch) * E) + 2 * ((h - t) * E) := by linarith
    linarith

/-! ### Multipliers -/

/-- A bounded absolutely continuous real function `ρ = ρ(L) + ∫_L^· ρ'` with bounded `ρ'`. -/
structure Mult (L : ℝ) where
  m : ℝ → ℝ
  d : ℝ → ℝ
  cont : Continuous m
  meas : Measurable d
  K : ℝ
  bound : ∀ t, |m t| ≤ K
  K' : ℝ
  bound' : ∀ t, |d t| ≤ K'
  ftc : ∀ t, L ≤ t → m t = m L + ∫ s in L..t, d s

lemma memLp_mul_bdd {μ : Measure ℝ} {f : ℝ → ℂ} (hf : MemLp f 2 μ) {m : ℝ → ℝ}
    (hm : Measurable m) {K : ℝ} (hK : ∀ t, |m t| ≤ K) :
    MemLp (fun t => (m t : ℂ) * f t) 2 μ :=
  MemLp.of_le_mul hf ((Complex.measurable_ofReal.comp hm).aestronglyMeasurable.mul
    hf.aestronglyMeasurable)
    (ae_of_all _ fun t => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hK t) (norm_nonneg _))

/-- **Multiplication by `ρ`**: `(ρv)' = ρ'v + ρv'`. -/
noncomputable def mulH (M : Mult S.L) (v : S.H) : S.H :=
  trip (((memLp_mul_bdd (memLp_fn_μ₁ (fn v)) M.meas M.bound').add
      (memLp_mul_bdd (Lp.memLp (dw v)) M.cont.measurable M.bound)).toLp _)
    ((memLp_mul_bdd (Lp.memLp (fn v)) M.cont.measurable M.bound).toLp _)
    ((M.m S.L : ℂ) * bv v)

lemma dw_mulH (M : Mult S.L) (v : S.H) :
    (dw (mulH M v) : ℝ → ℂ) =ᵐ[S.μ₁]
      fun t => (M.d t : ℂ) * (fn v : ℝ → ℂ) t + (M.m t : ℂ) * (dw v : ℝ → ℂ) t := by
  simp only [mulH, dw_mk]
  exact MemLp.coeFn_toLp _

lemma fn_mulH (M : Mult S.L) (v : S.H) :
    (fn (mulH M v) : ℝ → ℂ) =ᵐ[S.μ₂] fun t => (M.m t : ℂ) * (fn v : ℝ → ℂ) t := by
  simp only [mulH, fn_mk]
  exact MemLp.coeFn_toLp _

lemma bv_mulH (M : Mult S.L) (v : S.H) : bv (mulH M v) = (M.m S.L : ℂ) * bv v := rfl

/-- `(ρv)(t) = ρ(t)v(t)`. -/
theorem rep_mulH (M : Mult S.L) {v : S.H} (hv : v ∈ S.V) {t : ℝ} (ht : S.L ≤ t) :
    rep (mulH M v) t = (M.m t : ℂ) * rep v t := by
  have h1 : ∫ r in S.L..t, (dw (mulH M v) : ℝ → ℂ) r =
      ∫ r in S.L..t, ((M.d r : ℂ) * rep v r + (M.m r : ℂ) * (dw v : ℝ → ℂ) r) := by
    rw [intervalIntegral_congr_μ₁ (dw_mulH M v) le_rfl ht]
    refine intervalIntegral_congr_μ₁ ?_ le_rfl ht
    filter_upwards [fn_ae_rep hv] with r hr
    rw [hr]
  have hd : ∀ r, ‖(M.d r : ℂ)‖ ≤ M.K' := fun r => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact M.bound' r
  have hint : IntegrableOn (fun r => (M.d r : ℂ)) (Ioc S.L t) := by
    refine Measure.integrableOn_of_bounded (M := M.K') (by simp [Real.volume_Ioc])
      (Complex.measurable_ofReal.comp M.meas).aestronglyMeasurable (ae_of_all _ hd)
  have hpr := prod_rule (m := fun r => (M.m r : ℂ)) (m' := fun r => (M.d r : ℂ)) (G := rep v)
    (w := (dw v : ℝ → ℂ)) ht
    (fun r hr => by
      rw [M.ftc r hr.1, Complex.ofReal_add, intervalIntegral.integral_ofReal])
    (fun r hr => by rw [rep_L]; rfl) hint (integrableOn_dw (dw v) t)
    (Complex.continuous_ofReal.comp M.cont).continuousOn
    ((continuousOn_rep v).mono fun r hr => hr.1)
  show bv (mulH M v) + ∫ r in S.L..t, (dw (mulH M v) : ℝ → ℂ) r = _
  rw [h1, hpr, bv_mulH, rep_L]
  ring

theorem mulH_mem (M : Mult S.L) {v : S.H} (hv : v ∈ S.V) : mulH M v ∈ S.V := by
  refine mem_V_of_ae ?_
  filter_upwards [μ₁_ac.ae_le (fn_mulH M v), fn_ae_rep hv, ae_gt_L] with t h1 h2 h3
  rw [h1, h2, rep_mulH M hv h3.le]

end Robin

/-! ### The point-source energy -/

namespace Problem

open Robin

variable (P : Problem)

/-- `Re(ω𝔞(g_y, g_y)) = Re(ω g_y(y)) ≤ |g_y(y)|`. -/
lemma re_green_le {y : ℝ} (hy : P.S.L ≤ y) :
    P.cω * ‖dw (P.green y : P.S.H)‖ ^ 2 + P.cW * ‖fn (P.green y : P.S.H)‖ ^ 2 +
      P.cθ * ‖bv (P.green y : P.S.H)‖ ^ 2 ≤ ‖rep (P.green y : P.S.H) y‖ := by
  have h1 := P.re_form_ge (P.green y : P.S.H)
  rw [P.green_spec hy (P.green y)] at h1
  refine h1.trans ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, P.normω, one_mul]

/-- `m = min(c_ω, c_W)`. -/
noncomputable def mE : ℝ := min P.cω P.cW

lemma mE_pos : 0 < P.mE := lt_min P.cω_pos P.cW_pos

/-- **The point-source energy**: `|g_y(y)| ≤ C_tr ℓ(y)/m` and
`‖g_y'‖² + ∫W₀|g_y|² ≤ C_tr ℓ(y)/m²`, `c_θ|g_y(L)|² ≤ C_tr ℓ(y)/m`, where
`C_tr = 6 + 4/c_h`. -/
theorem green_energy {h H ch : ℝ} (hLh : P.S.L ≤ h) (hhH : h + 1 ≤ H) (hch : 0 < ch)
    (hW : ∀ r ∈ Icc h H, ch ≤ P.S.W₀ r) {y : ℝ} (hy : P.S.L ≤ y) (hyH : y ≤ H) :
    ‖rep (P.green y : P.S.H) y‖ ≤ (6 + 4 / ch) * ell0 h y / P.mE ∧
      ‖dw (P.green y : P.S.H)‖ ^ 2 + ‖fn (P.green y : P.S.H)‖ ^ 2 ≤
        (6 + 4 / ch) * ell0 h y / P.mE ^ 2 ∧
      P.cθ * ‖bv (P.green y : P.S.H)‖ ^ 2 ≤ (6 + 4 / ch) * ell0 h y / P.mE := by
  set g : P.S.H := (P.green y : P.S.H)
  set E := ‖dw g‖ ^ 2 + ‖fn g‖ ^ 2 with hEdef
  set X := ‖rep g y‖
  set A := (6 + 4 / ch) * ell0 h y with hA
  have hA0 : 0 ≤ A := by have := one_le_ell0 h y; positivity
  have hE0 : 0 ≤ E := by positivity
  have hX0 : 0 ≤ X := norm_nonneg _
  have hm := P.mE_pos
  have h1 := P.re_green_le hy
  have h2 : P.mE * E ≤ X := by
    have e1 : P.mE * ‖dw g‖ ^ 2 ≤ P.cω * ‖dw g‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have e2 : P.mE * ‖fn g‖ ^ 2 ≤ P.cW * ‖fn g‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have e3 : 0 ≤ P.cθ * ‖bv g‖ ^ 2 := mul_nonneg P.cθ_pos.le (sq_nonneg _)
    rw [hEdef]; nlinarith
  have h3 : X ^ 2 ≤ A * E := anchored_trace (P.green y).2 hLh hhH hch hW hy hyH
  -- `m²E² ≤ X² ≤ AE`
  have hEA : P.mE ^ 2 * E ≤ A := by
    rcases hE0.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact hA0
    · have h4 := mul_le_mul h2 h2 (by positivity) hX0
      have : P.mE ^ 2 * E * E ≤ A * E := by nlinarith
      exact le_of_mul_le_mul_right this hpos
  have hX : X ≤ A / P.mE := by
    rw [le_div_iff₀ hm]
    have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg P.mE)
    have h6 := mul_le_mul_of_nonneg_left hEA hA0
    have : (X * P.mE) ^ 2 ≤ A ^ 2 := by nlinarith
    exact (sq_le_sq₀ (by positivity) hA0).mp this
  refine ⟨hX, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; linarith
  · have e3 : P.cθ * ‖bv g‖ ^ 2 ≤ X := by
      have e1 : 0 ≤ P.cω * ‖dw g‖ ^ 2 := mul_nonneg P.cω_pos.le (sq_nonneg _)
      have e2 : 0 ≤ P.cW * ‖fn g‖ ^ 2 := mul_nonneg P.cW_pos.le (sq_nonneg _)
      linarith
    exact e3.trans hX

/-- **The core bound**: `|G(t, y)| ≤ C_tr √(ℓ(t)ℓ(y))/m` for `t, y ∈ [L, H]`. -/
theorem kernel_core {h H ch : ℝ} (hLh : P.S.L ≤ h) (hhH : h + 1 ≤ H) (hch : 0 < ch)
    (hW : ∀ r ∈ Icc h H, ch ≤ P.S.W₀ r) {t y : ℝ} (ht : P.S.L ≤ t) (htH : t ≤ H)
    (hy : P.S.L ≤ y) (hyH : y ≤ H) :
    ‖P.kernel t y‖ ≤ (6 + 4 / ch) * √(ell0 h t * ell0 h y) / P.mE := by
  obtain ⟨-, hE, -⟩ := P.green_energy hLh hhH hch hW hy hyH
  have h3 := anchored_trace (P.green y).2 hLh hhH hch hW ht htH
  rw [kernel, Complex.norm_conj]
  set X := ‖rep (P.green y : P.S.H) t‖
  set C := 6 + 4 / ch
  have hC : 0 < C := by positivity
  have hm := P.mE_pos
  have hlt := one_le_ell0 h t
  have hly := one_le_ell0 h y
  have hX2 : X ^ 2 ≤ (C * √(ell0 h t * ell0 h y) / P.mE) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc X ^ 2 ≤ C * ell0 h t * (‖dw (P.green y : P.S.H)‖ ^ 2 + ‖fn (P.green y : P.S.H)‖ ^ 2) := h3
      _ ≤ C * ell0 h t * (C * ell0 h y / P.mE ^ 2) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = C ^ 2 * (ell0 h t * ell0 h y) / P.mE ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hX2

end Problem

end ThermoBlowup.SectorGreen
