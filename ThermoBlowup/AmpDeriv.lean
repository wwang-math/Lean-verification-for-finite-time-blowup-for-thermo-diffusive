/-
Copyright (c) 2026. All rights reserved.

# The parameter derivative of a family of steady profiles in the operator domain

Lemma `ampv4:family`, the identity `𝓛Ṡ = -ȧF_a - μ̇F₀`: for a family of classical steady profiles
`S_β = (f_β, w_β)` with parameters `(a(β), μ(β))` whose pointwise parameter derivatives have a
polynomial envelope, the derivative `Ṡ = (∂_βf, ∂_βw)` at `β₀` lies in the domain of the coupled
operator `𝓛` of the profile at `β₀`, and `𝓛Ṡ = -a'(β₀)F_a - μ'(β₀)F₀` (`coupled_param_deriv`).

The proof uses no second derivative of `Ṡ` in `x`: the difference quotients
`q_n = (S_{β_n} - S_{β₀})/(β_n - β₀)` are classical and lie in the domain; `q_n → Ṡ` and
`𝓛q_n → -a'F_a - μ'F₀` in `X²` by dominated convergence (`lp_tendsto_seq_of_dominated`), using
the steady equations at `β_n` to rewrite `𝓛q_n` pointwise; and `𝓛` is closed
(`coupledOp_closed`).
-/
import ThermoBlowup.AmpClassical
import ThermoBlowup.LpDeriv
import ThermoBlowup.RieszProj

open MeasureTheory Set Filter Topology Metric

namespace ThermoBlowup

section SeqDominated

variable {μ : Measure ℝ}

/-- **Sequential `L²` convergence by dominated convergence.** -/
theorem lp_tendsto_seq_of_dominated {G : ℕ → ℝ → ℂ} {G₀ : ℝ → ℂ} {g : ℝ → ℝ}
    (hG : ∀ n, MemLp (G n) 2 μ) (hG₀ : MemLp G₀ 2 μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (G₀ x)))
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖G n x‖ ≤ g x) (hbound₀ : ∀ᵐ x ∂μ, ‖G₀ x‖ ≤ g x)
    (hg : Integrable (fun x => g x ^ 2) μ) :
    Tendsto (fun n => (hG n).toLp (G n)) atTop (𝓝 (hG₀.toLp G₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hid : ∀ n, (hG n).toLp (G n) - hG₀.toLp G₀ =
      ((hG n).sub hG₀).toLp (fun x => G n x - G₀ x) := fun n => by
    rw [← MemLp.toLp_sub]
    rfl
  simp_rw [hid, norm_toLp_eq_sqrt]
  rw [← Real.sqrt_zero]
  refine (Real.continuous_sqrt.tendsto 0).comp ?_
  have hlim' : ∀ᵐ x ∂μ, Tendsto (fun n => ‖G n x - G₀ x‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [hlim] with x hx
    have h := ((hx.sub_const (G₀ x)).norm).pow 2
    simpa using h
  have hbd : ∀ n, ∀ᵐ x ∂μ, ‖‖G n x - G₀ x‖ ^ 2‖ ≤ 4 * g x ^ 2 := by
    intro n
    filter_upwards [hbound n, hbound₀] with x h1 h2
    have hn : ‖G n x - G₀ x‖ ≤ 2 * g x := by
      calc ‖G n x - G₀ x‖ ≤ ‖G n x‖ + ‖G₀ x‖ := norm_sub_le _ _
        _ ≤ g x + g x := add_le_add h1 h2
        _ = 2 * g x := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖G n x - G₀ x‖ ^ 2 ≤ (2 * g x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = 4 * g x ^ 2 := by ring
  have hmeas : ∀ n, AEStronglyMeasurable (fun x => ‖G n x - G₀ x‖ ^ 2) μ :=
    fun n => ((hG n).sub hG₀).aestronglyMeasurable.norm.pow 2
  have := tendsto_integral_of_dominated_convergence (fun x => 4 * g x ^ 2) hmeas
    (hg.const_mul 4) hbd hlim'
  simpa using this

end SeqDominated

section Slopes

/-- Slopes along a sequence converging to `β₀` from outside converge to the derivative. -/
lemma slope_seq_tendsto {g : ℝ → ℝ} {gd β₀ : ℝ} (h : HasDerivAt g gd β₀) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 β₀)) (hne : ∀ n, s n ≠ β₀) :
    Tendsto (fun n => (s n - β₀)⁻¹ * (g (s n) - g β₀)) atTop (𝓝 gd) := by
  have h1 := hasDerivAt_iff_tendsto_slope.mp h
  have h2 : Tendsto s atTop (𝓝[≠] β₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall fun n => hne n⟩
  have h3 := h1.comp h2
  refine h3.congr (fun n => ?_)
  simp only [Function.comp_apply, slope_def_field]
  rw [div_eq_inv_mul]

/-- The mean value bound on a ball. -/
lemma sub_le_of_deriv_le {g gd : ℝ → ℝ} {β₀ δ B : ℝ} (hδ : 0 < δ)
    (hd : ∀ b ∈ ball β₀ δ, HasDerivAt g (gd b) b) (hB : ∀ b ∈ ball β₀ δ, |gd b| ≤ B) {b : ℝ}
    (hb : b ∈ ball β₀ δ) : |g b - g β₀| ≤ B * |b - β₀| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (s := ball β₀ δ)
    (fun y hy => (hd y hy).hasDerivWithinAt) (fun y hy => by
      rw [Real.norm_eq_abs]; exact hB y hy) (convex_ball β₀ δ) (mem_ball_self hδ) hb
  simpa [Real.norm_eq_abs] using h

/-- A difference quotient is at most the bound of the derivative. -/
lemma quot_le_of_deriv_le {g gd : ℝ → ℝ} {β₀ δ B : ℝ} (hδ : 0 < δ)
    (hd : ∀ b ∈ ball β₀ δ, HasDerivAt g (gd b) b) (hB : ∀ b ∈ ball β₀ δ, |gd b| ≤ B) {b : ℝ}
    (hb : b ∈ ball β₀ δ) (hne : b ≠ β₀) : |(b - β₀)⁻¹ * (g b - g β₀)| ≤ B := by
  have h := sub_le_of_deriv_le hδ hd hB hb
  have hpos : 0 < |b - β₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [abs_mul, abs_inv, inv_mul_le_iff₀ hpos]
  linarith

end Slopes

section Closed

variable {a ν : ℝ}

/-- **The coupled operator is closed** (its diagonal blocks are closed and the coupling is
bounded). -/
lemma coupledOp_closed (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    {q : ℕ → (ouDomain ha).prod (ouDomain ha)}
    {x y : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)}
    (hq : Tendsto (fun n => (q n : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) atTop (𝓝 x))
    (hT : Tendsto (fun n => coupledOp ha hν1 hν2 Vm β γ ρ (q n)) atTop (𝓝 y)) :
    ∃ hx : x ∈ (ouDomain ha).prod (ouDomain ha), coupledOp ha hν1 hν2 Vm β γ ρ ⟨x, hx⟩ = y := by
  set C := couplingOp (a := a) β γ ρ with hC
  have hCq : Tendsto (fun n => C (q n : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) atTop
      (𝓝 (C x)) := (C.continuous.tendsto x).comp hq
  have hdiag : Tendsto (fun n => coupledOp ha hν1 hν2 Vm β γ ρ (q n) -
      C (q n : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) atTop (𝓝 (y - C x)) := hT.sub hCq
  have e : ∀ n, coupledOp ha hν1 hν2 Vm β γ ρ (q n) -
      C (q n : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
      (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound
        ⟨(q n : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp (q n).2).1⟩,
       ouGen ha ⟨(q n : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2,
        (Submodule.mem_prod.mp (q n).2).2⟩) := by
    intro n
    show blockOp _ _ _ _ - _ = _
    simp only [blockOp, hC, add_sub_cancel_right]
  simp_rw [e] at hdiag
  have h1 := (continuous_fst.tendsto _).comp hdiag
  have h2 := (continuous_snd.tendsto _).comp hdiag
  have hq1 := (continuous_fst.tendsto _).comp hq
  have hq2 := (continuous_snd.tendsto _).comp hq
  obtain ⟨hx1, e1⟩ := commonOp_closed (u := fun n => (⟨_, (Submodule.mem_prod.mp (q n).2).1⟩ :
    ouDomain ha)) hq1 h1
  obtain ⟨hx2, e2⟩ := ouGen_closed ha (u := fun n => (⟨_, (Submodule.mem_prod.mp (q n).2).2⟩ :
    ouDomain ha)) hq2 h2
  refine ⟨Submodule.mem_prod.mpr ⟨hx1, hx2⟩, ?_⟩
  show blockOp _ _ _ _ = _
  simp only [blockOp]
  rw [show (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound ⟨x.1, _⟩) = (y - C x).1 from e1,
    show ouGen ha ⟨x.2, _⟩ = (y - C x).2 from e2]
  rw [← hC]
  ext <;> simp

end Closed

section SlopeLp

/-- **The `L²` limit of the slopes of a pointwise differentiable family** with a polynomial
envelope of the derivative, along a sequence `s_n → β₀`, `s_n ≠ β₀`. -/
theorem lp_slope_seq {b : ℝ} (hb : 0 < b) {F Fd : ℝ → ℝ → ℝ} {β₀ δ C : ℝ} {k : ℕ} (hδ : 0 < δ)
    (hcont : ∀ β ∈ ball β₀ δ, ContinuousOn (F β) (Ici 0))
    (hd : ∀ x, 0 < x → ∀ β ∈ ball β₀ δ, HasDerivAt (fun β => F β x) (Fd β x) β)
    (henv : ∀ x, 0 < x → ∀ β ∈ ball β₀ δ, |Fd β x| ≤ C * (1 + x) ^ k)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 β₀)) (hne : ∀ n, s n ≠ β₀) (hsb : ∀ n, s n ∈ ball β₀ δ)
    (hF : ∀ β ∈ ball β₀ δ, MemLp (F β) 2 (ouMeasure b)) :
    ∃ hFd : MemLp (fun x => ((Fd β₀ x : ℝ) : ℂ)) 2 (ouMeasure b),
      Tendsto (fun n => (((s n - β₀)⁻¹ : ℝ) : ℂ) • ((memLp_complex (hF (s n) (hsb n))).toLp
        (fun x => ((F (s n) x : ℝ) : ℂ)) - (memLp_complex (hF β₀ (mem_ball_self hδ))).toLp
        (fun x => ((F β₀ x : ℝ) : ℂ)))) atTop (𝓝 (hFd.toLp _)) := by
  have hb₀ : β₀ ∈ ball β₀ δ := mem_ball_self hδ
  -- the slopes
  have hGr : ∀ n, MemLp (fun x => (s n - β₀)⁻¹ * (F (s n) x - F β₀ x)) 2 (ouMeasure b) :=
    fun n => ((hF (s n) (hsb n)).sub (hF β₀ hb₀)).const_mul _
  have hG : ∀ n, MemLp (fun x => (((s n - β₀)⁻¹ * (F (s n) x - F β₀ x) : ℝ) : ℂ)) 2
      (ouMeasure b) := fun n => memLp_complex (hGr n)
  have hlim : ∀ᵐ x ∂(ouMeasure b), Tendsto (fun n => (s n - β₀)⁻¹ * (F (s n) x - F β₀ x))
      atTop (𝓝 (Fd β₀ x)) :=
    ae_ouMeasure_of_pos fun x hx => slope_seq_tendsto (hd x hx β₀ hb₀) hs hne
  have hmeas : AEStronglyMeasurable (Fd β₀) (ouMeasure b) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hGr n).aestronglyMeasurable) hlim
  have hFdr : MemLp (Fd β₀) 2 (ouMeasure b) :=
    memLp_of_poly_growth hb hmeas fun x hx => henv x hx β₀ hb₀
  refine ⟨memLp_complex hFdr, ?_⟩
  have hgm : MemLp (fun x : ℝ => C * (1 + x) ^ k) 2 (ouMeasure b) :=
    memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn (by fun_prop))
      (fun x hx => by
        rw [abs_of_nonneg (by
          have := henv x hx β₀ hb₀
          exact (abs_nonneg _).trans this)])
  have hconv := lp_tendsto_seq_of_dominated (g := fun x => C * (1 + x) ^ k) hG
    (memLp_complex hFdr)
    (by
      filter_upwards [hlim] with x hx
      exact (Complex.continuous_ofReal.tendsto _).comp hx)
    (fun n => ae_ouMeasure_of_pos fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact quot_le_of_deriv_le (g := fun β => F β x) hδ (fun β hβ => hd x hx β hβ)
        (fun β hβ => henv x hx β hβ) (hsb n) (hne n))
    (ae_ouMeasure_of_pos fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact henv x hx β₀ hb₀)
    hgm.integrable_sq
  refine hconv.congr (fun n => ?_)
  apply Lp.ext
  filter_upwards [(hG n).coeFn_toLp,
    Lp.coeFn_smul ((((s n - β₀)⁻¹ : ℝ) : ℂ)) ((memLp_complex (hF (s n) (hsb n))).toLp
      (fun x => ((F (s n) x : ℝ) : ℂ)) - (memLp_complex (hF β₀ hb₀)).toLp
      (fun x => ((F β₀ x : ℝ) : ℂ))),
    Lp.coeFn_sub ((memLp_complex (hF (s n) (hsb n))).toLp (fun x => ((F (s n) x : ℝ) : ℂ)))
      ((memLp_complex (hF β₀ hb₀)).toLp (fun x => ((F β₀ x : ℝ) : ℂ))),
    (memLp_complex (hF (s n) (hsb n))).coeFn_toLp,
    (memLp_complex (hF β₀ hb₀)).coeFn_toLp] with x e1 e2 e3 e4 e5
  rw [e1, e2, Pi.smul_apply, e3, Pi.sub_apply, e4, e5, smul_eq_mul]
  push_cast; ring

end SlopeLp

section ParamDeriv

/-- A polynomially bounded measurable function lies in `L²(m)`. -/
lemma memLp_of_polyBdd {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ} (hg : PolyBdd g)
    (hm : AEStronglyMeasurable g (ouMeasure b)) : MemLp g 2 (ouMeasure b) := by
  obtain ⟨C, k, hC⟩ := hg
  exact memLp_of_poly_growth hb hm hC

/-- The fuel row of `𝓛(S_β - S_{β₀})`, rewritten by the steady equations. -/
lemma param_row_u {ν : ℝ} (hν : ν ≠ 0) {A₀ M₀ Ab Mb E₀ Eb x fb fb' wb f₀ f₀' w₀ V₀ B₀ f2b f2₀ : ℝ}
    (hf2b : f2b = (Ab * x * fb' - (Mb - Eb) * fb) / ν)
    (hf2₀ : f2₀ = (A₀ * x * f₀' - (M₀ - E₀) * f₀) / ν)
    (hV : V₀ = M₀ - E₀) (hB : B₀ = -(E₀ * f₀)) :
    (ν * f2b - A₀ * x * fb' + V₀ * fb + B₀ * wb) - (ν * f2₀ - A₀ * x * f₀' + V₀ * f₀ + B₀ * w₀) =
      (Ab - A₀) * (x * fb') - (Mb - M₀) * fb + (Eb - E₀) * fb - E₀ * f₀ * (wb - w₀) := by
  subst hf2b hf2₀ hV hB
  field_simp
  ring

/-- The thermal row of `𝓛(S_β - S_{β₀})`, rewritten by the steady equations. -/
lemma param_row_v {ν : ℝ} (hν : ν ≠ 0) {A₀ Ab E₀ Eb x fb wb wb' f₀ w₀ w₀' w2b w2₀ C₀ R₀ : ℝ}
    (hw2b : w2b = Ab * x * wb' - 1 / ν * Eb * fb + 2 * Ab)
    (hw2₀ : w2₀ = A₀ * x * w₀' - 1 / ν * E₀ * f₀ + 2 * A₀)
    (hC : C₀ = ν⁻¹ * E₀) (hR : R₀ = ν⁻¹ * (E₀ * f₀)) :
    (w2b - A₀ * x * wb' + C₀ * fb + R₀ * wb) - (w2₀ - A₀ * x * w₀' + C₀ * f₀ + R₀ * w₀) =
      (Ab - A₀) * (x * wb' + 2) - ν⁻¹ * ((Eb - E₀) * fb - E₀ * f₀ * (wb - w₀)) := by
  subst hw2b hw2₀ hC hR
  field_simp
  ring

lemma abs_four_le (p q r t : ℝ) : |p - q + r - t| ≤ |p| + |q| + |r| + |t| := by
  calc |p - q + r - t| ≤ |p - q + r| + |t| := abs_sub _ _
    _ ≤ |p - q| + |r| + |t| := by gcongr; exact abs_add_le _ _
    _ ≤ |p| + |q| + |r| + |t| := by gcongr; exact abs_sub _ _

lemma polyBdd_cpow (C : ℝ) (k : ℕ) : PolyBdd (fun x => C * (1 + x) ^ k) :=
  ⟨|C|, k, fun x hx => by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 + x) ^ k)]⟩

variable {ν : ℝ}

set_option maxHeartbeats 8000000 in
/-- **The parameter derivative of a family of steady profiles** (Lemma `ampv4:family`,
`𝓛Ṡ = -ȧF_a - μ̇F₀`): for classical steady profiles `S_β = (f_β, w_β)` with parameters
`(A(β), M(β))` on a ball about `β₀`, pointwise differentiable in `β` with polynomial envelopes,
`Ṡ = (∂_βf, ∂_βw)(β₀)` lies in `D(𝓛)` and `𝓛Ṡ = -A'(β₀)F_a - M'(β₀)F₀`. -/
theorem coupled_param_deriv (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν : 0 < ν)
    {A M : ℝ → ℝ} {f f' w w' : ℝ → ℝ → ℝ} {β₀ δ : ℝ} (hδ : 0 < δ) (ha0 : 0 < A β₀)
    (hS : ∀ b ∈ ball β₀ δ, SteadyProfile (A b) (M b) ν (f b) (f' b) (w b) (w' b))
    (P : CoupledProfile) (hPμ : P.μ = M β₀) (hPE : ∀ x, 0 < x → P.E x = Real.exp (w β₀ x))
    (hPF : ∀ x, 0 < x → P.F x = Real.exp (w β₀ x) * f β₀ x)
    {Ad Md : ℝ → ℝ} {fd wd : ℝ → ℝ → ℝ}
    (hA : ∀ b ∈ ball β₀ δ, HasDerivAt A (Ad b) b) (hM : ∀ b ∈ ball β₀ δ, HasDerivAt M (Md b) b)
    (hf : ∀ x, 0 < x → ∀ b ∈ ball β₀ δ, HasDerivAt (fun β => f β x) (fd b x) b)
    (hw : ∀ x, 0 < x → ∀ b ∈ ball β₀ δ, HasDerivAt (fun β => w β x) (wd b x) b)
    (hf'c : ∀ x, 0 < x → ContinuousAt (fun β => f' β x) β₀)
    (hw'c : ∀ x, 0 < x → ContinuousAt (fun β => w' β x) β₀)
    {rd : ℝ → ℝ → ℝ}
    (hr : ∀ x, 0 < x → ∀ b ∈ ball β₀ δ, HasDerivAt (fun β => Real.exp (w β x) * f β x) (rd b x) b)
    {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hAd : ∀ b ∈ ball β₀ δ, |Ad b| ≤ C) (hMd : ∀ b ∈ ball β₀ δ, |Md b| ≤ C)
    (hE0 : ∀ x, 0 < x → Real.exp (w β₀ x) ≤ C * (1 + x) ^ k)
    (henv : ∀ x, 0 < x → ∀ b ∈ ball β₀ δ, |f b x| ≤ C * (1 + x) ^ k ∧
      |x * f' b x| ≤ C * (1 + x) ^ k ∧ |x * w' b x| ≤ C * (1 + x) ^ k ∧
      |fd b x| ≤ C * (1 + x) ^ k ∧ |wd b x| ≤ C * (1 + x) ^ k ∧ |rd b x| ≤ C * (1 + x) ^ k) :
    ∃ (hfd : MemLp (fun x => ((fd β₀ x : ℝ) : ℂ)) 2 (ouMeasure (A β₀)))
      (hwd : MemLp (fun x => ((wd β₀ x : ℝ) : ℂ)) 2 (ouMeasure (A β₀)))
      (hD : (hfd.toLp _, hwd.toLp _) ∈ (ouDomain ha0).prod (ouDomain ha0)),
      coupledOp ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) ⟨_, hD⟩ =
        -((Ad β₀ : ℂ) • (((hS β₀ (mem_ball_self hδ)).cnFaU).toH ha0,
          ((hS β₀ (mem_ball_self hδ)).cnFaV).toH ha0)) -
        (Md β₀ : ℂ) • (((hS β₀ (mem_ball_self hδ)).cnF).toH ha0, 0) := by
  have hb₀ : β₀ ∈ ball β₀ δ := mem_ball_self hδ
  have hν0 : ν ≠ 0 := hν.ne'
  set P₀ := hS β₀ hb₀ with hP₀def
  -- the sequence `s_n = β₀ + δ/(n + 2)`
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ → ℝ, s = fun n : ℕ => β₀ + δ / ((n : ℝ) + 2) := ⟨_, rfl⟩
  have hspos : ∀ n : ℕ, 0 < δ / ((n : ℝ) + 2) := fun n => by positivity
  have hsne : ∀ n, s n ≠ β₀ := by
    intro n; rw [hsdef]; have := hspos n; simp only; linarith
  have hsb : ∀ n, s n ∈ ball β₀ δ := by
    intro n
    rw [hsdef, mem_ball, Real.dist_eq]
    simp only [add_sub_cancel_left]
    rw [abs_of_pos (hspos n), div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hs : Tendsto s atTop (𝓝 β₀) := by
    rw [hsdef]
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h2
    simpa using (tendsto_const_nhds (x := β₀)).add h1
  -- the slopes of `f` and `w` converge in `L²`
  obtain ⟨hfd, hftend⟩ := lp_slope_seq ha0 hδ (fun β hβ => (hS β hβ).continuousOn_f) hf
    (fun x hx β hβ => (henv x hx β hβ).2.2.2.1) hs hsne hsb
    (fun β hβ => (hS β hβ).cnF.memLp0 ha0)
  obtain ⟨hwd, hwtend⟩ := lp_slope_seq ha0 hδ (fun β hβ => (hS β hβ).continuousOn_w) hw
    (fun x hx β hβ => (henv x hx β hβ).2.2.2.2.1) hs hsne hsb
    (fun β hβ => (hS β hβ).cnW.memLp0 ha0)
  -- the difference quotients in the domain
  set Sn : ℕ → (ouDomain ha0).prod (ouDomain ha0) := fun n =>
    ⟨((hS (s n) (hsb n)).cnF.toH ha0, (hS (s n) (hsb n)).cnW.toH ha0),
      Submodule.mem_prod.mpr ⟨(hS (s n) (hsb n)).cnF.mem_ouDomain ha0,
        (hS (s n) (hsb n)).cnW.mem_ouDomain ha0⟩⟩ with hSndef
  set S0 : (ouDomain ha0).prod (ouDomain ha0) :=
    ⟨(P₀.cnF.toH ha0, P₀.cnW.toH ha0),
      Submodule.mem_prod.mpr ⟨P₀.cnF.mem_ouDomain ha0, P₀.cnW.mem_ouDomain ha0⟩⟩ with hS0def
  set q : ℕ → (ouDomain ha0).prod (ouDomain ha0) := fun n =>
    (((s n - β₀)⁻¹ : ℝ) : ℂ) • (Sn n - S0) with hqdef
  have hq : Tendsto (fun n => (q n : Lp ℂ 2 (ouMeasure (A β₀)) × Lp ℂ 2 (ouMeasure (A β₀))))
      atTop (𝓝 (hfd.toLp _, hwd.toLp _)) := by
    refine (hftend.prodMk_nhds hwtend).congr (fun n => ?_)
    rfl
  -- the classical rows
  have hUr : ∀ b (hb : b ∈ ball β₀ δ), MemLp (fun x => ν * SteadyProfile.f2 (A b) (M b) ν (f b)
      (f' b) (w b) x - A β₀ * x * f' b x + P.Vm.f x * f b x + P.Bm.f x * w b x) 2
      (ouMeasure (A β₀)) := fun b hb =>
    ((hS b hb).cnF.memLpT ha0 P.Vm.meas P.Vm.bound ν).add
      ((hS b hb).cnW.memLpV ha0 P.Bm.meas P.Bm.bound)
  have hVr : ∀ b (hb : b ∈ ball β₀ δ), MemLp (fun x => SteadyProfile.w2 (A b) ν (f b) (w b)
      (w' b) x - A β₀ * x * w' b x + (P.Cm hν).f x * f b x + (P.Rm hν).f x * w b x) 2
      (ouMeasure (A β₀)) := fun b hb =>
    (((hS b hb).cnW.memLpOU ha0).add ((hS b hb).cnF.memLpV ha0 (P.Cm hν).meas
      (P.Cm hν).bound)).add ((hS b hb).cnW.memLpV ha0 (P.Rm hν).meas (P.Rm hν).bound)
  have hop : ∀ b (hb : b ∈ ball β₀ δ),
      coupledOp ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)
        ⟨((hS b hb).cnF.toH ha0, (hS b hb).cnW.toH ha0),
          Submodule.mem_prod.mpr ⟨(hS b hb).cnF.mem_ouDomain ha0,
            (hS b hb).cnW.mem_ouDomain ha0⟩⟩ =
        ((memLp_complex (hUr b hb)).toLp _, (memLp_complex (hVr b hb)).toLp _) :=
    fun b hb => coupledOp_classical ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (hS b hb).cnF
      (hS b hb).cnW (memLp_complex (hUr b hb)) (memLp_complex (hVr b hb))
  -- the explicit quotients
  set Cp : ℝ → ℝ := fun x => C * (1 + x) ^ k with hCpdef
  have hCp0 : ∀ x, 0 < x → 0 ≤ Cp x := fun x hx => by
    rw [hCpdef]; have := hx.le; positivity
  set uq : ℕ → ℝ → ℝ := fun n x => (s n - β₀)⁻¹ * ((A (s n) - A β₀) * (x * f' (s n) x) -
    (M (s n) - M β₀) * f (s n) x + (Real.exp (w (s n) x) - Real.exp (w β₀ x)) * f (s n) x -
    Real.exp (w β₀ x) * f β₀ x * (w (s n) x - w β₀ x)) with huqdef
  set vq : ℕ → ℝ → ℝ := fun n x => (s n - β₀)⁻¹ * ((A (s n) - A β₀) * (x * w' (s n) x + 2) -
    ν⁻¹ * ((Real.exp (w (s n) x) - Real.exp (w β₀ x)) * f (s n) x -
      Real.exp (w β₀ x) * f β₀ x * (w (s n) x - w β₀ x))) with hvqdef
  have huq_ae : ∀ n, ∀ x, 0 < x → (s n - β₀)⁻¹ * ((ν * SteadyProfile.f2 (A (s n)) (M (s n)) ν
      (f (s n)) (f' (s n)) (w (s n)) x - A β₀ * x * f' (s n) x + P.Vm.f x * f (s n) x +
      P.Bm.f x * w (s n) x) - (ν * SteadyProfile.f2 (A β₀) (M β₀) ν (f β₀) (f' β₀) (w β₀) x -
      A β₀ * x * f' β₀ x + P.Vm.f x * f β₀ x + P.Bm.f x * w β₀ x)) = uq n x := by
    intro n x hx
    rw [huqdef]
    simp only
    congr 1
    exact param_row_u hν0 rfl rfl (by show P.μ - P.E x = _; rw [hPμ, hPE x hx])
      (by show -P.F x = _; rw [hPF x hx])
  have hvq_ae : ∀ n, ∀ x, 0 < x → (s n - β₀)⁻¹ * ((SteadyProfile.w2 (A (s n)) ν (f (s n))
      (w (s n)) (w' (s n)) x - A β₀ * x * w' (s n) x + (P.Cm hν).f x * f (s n) x +
      (P.Rm hν).f x * w (s n) x) - (SteadyProfile.w2 (A β₀) ν (f β₀) (w β₀) (w' β₀) x -
      A β₀ * x * w' β₀ x + (P.Cm hν).f x * f β₀ x + (P.Rm hν).f x * w β₀ x)) = vq n x := by
    intro n x hx
    rw [hvqdef]
    simp only
    congr 1
    exact param_row_v hν0 rfl rfl (by show ν⁻¹ * P.E x = _; rw [hPE x hx])
      (by show ν⁻¹ * P.F x = _; rw [hPF x hx])
  have hGu : ∀ n, MemLp (fun x => ((uq n x : ℝ) : ℂ)) 2 (ouMeasure (A β₀)) := fun n =>
    (memLp_complex (((hUr (s n) (hsb n)).sub (hUr β₀ hb₀)).const_mul ((s n - β₀)⁻¹))).ae_eq
      (ae_ouMeasure_of_pos fun x hx => by
        simp only [Pi.sub_apply]
        rw [huq_ae n x hx])
  have hGv : ∀ n, MemLp (fun x => ((vq n x : ℝ) : ℂ)) 2 (ouMeasure (A β₀)) := fun n =>
    (memLp_complex (((hVr (s n) (hsb n)).sub (hVr β₀ hb₀)).const_mul ((s n - β₀)⁻¹))).ae_eq
      (ae_ouMeasure_of_pos fun x hx => by
        simp only [Pi.sub_apply]
        rw [hvq_ae n x hx])
  have hTq : ∀ n, coupledOp ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (q n) =
      ((hGu n).toLp _, (hGv n).toLp _) := by
    intro n
    have hlin : coupledOp ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (q n) =
        (((s n - β₀)⁻¹ : ℝ) : ℂ) • (coupledOp ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (Sn n) -
          coupledOp ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) S0) := by
      show coupledLin ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (q n) = _
      rw [hqdef]
      simp only [map_smul, map_sub]
      rfl
    rw [hlin, show coupledOp ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (Sn n) = _ from
      hop (s n) (hsb n), show coupledOp ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) S0 = _ from
      hop β₀ hb₀]
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.fst_sub]
      apply Lp.ext
      filter_upwards [(hGu n).coeFn_toLp,
        Lp.coeFn_smul ((((s n - β₀)⁻¹ : ℝ) : ℂ)) ((memLp_complex (hUr (s n) (hsb n))).toLp _ -
          (memLp_complex (hUr β₀ hb₀)).toLp _),
        Lp.coeFn_sub ((memLp_complex (hUr (s n) (hsb n))).toLp _)
          ((memLp_complex (hUr β₀ hb₀)).toLp _),
        (memLp_complex (hUr (s n) (hsb n))).coeFn_toLp, (memLp_complex (hUr β₀ hb₀)).coeFn_toLp,
        ae_ouMeasure_of_pos (b := A β₀) (fun x hx => hx)] with x e1 e2 e3 e4 e5 hx
      rw [e1, e2, Pi.smul_apply, e3, Pi.sub_apply, e4, e5, ← huq_ae n x hx, smul_eq_mul]
      push_cast; ring
    · simp only [Prod.smul_snd, Prod.snd_sub]
      apply Lp.ext
      filter_upwards [(hGv n).coeFn_toLp,
        Lp.coeFn_smul ((((s n - β₀)⁻¹ : ℝ) : ℂ)) ((memLp_complex (hVr (s n) (hsb n))).toLp _ -
          (memLp_complex (hVr β₀ hb₀)).toLp _),
        Lp.coeFn_sub ((memLp_complex (hVr (s n) (hsb n))).toLp _)
          ((memLp_complex (hVr β₀ hb₀)).toLp _),
        (memLp_complex (hVr (s n) (hsb n))).coeFn_toLp, (memLp_complex (hVr β₀ hb₀)).coeFn_toLp,
        ae_ouMeasure_of_pos (b := A β₀) (fun x hx => hx)] with x e1 e2 e3 e4 e5 hx
      rw [e1, e2, Pi.smul_apply, e3, Pi.sub_apply, e4, e5, ← hvq_ae n x hx, smul_eq_mul]
      push_cast; ring
  -- the limits
  have hul : MemLp (fun x => -Ad β₀ * -(x * f' β₀ x) - Md β₀ * f β₀ x) 2 (ouMeasure (A β₀)) :=
    ((P₀.cnFaU.memLp0 ha0).const_mul (-Ad β₀)).sub ((P₀.cnF.memLp0 ha0).const_mul (Md β₀))
  have hvl : MemLp (fun x => -Ad β₀ * (-(x * w' β₀ x) - 2)) 2 (ouMeasure (A β₀)) :=
    (P₀.cnFaV.memLp0 ha0).const_mul (-Ad β₀)
  -- pointwise convergence
  have hlimu : ∀ x, 0 < x → Tendsto (fun n => uq n x) atTop
      (𝓝 (-Ad β₀ * -(x * f' β₀ x) - Md β₀ * f β₀ x)) := by
    intro x hx
    have T1 := slope_seq_tendsto (hA β₀ hb₀) hs hsne
    have T2 : Tendsto (fun n => x * f' (s n) x) atTop (𝓝 (x * f' β₀ x)) :=
      ((hf'c x hx).tendsto.comp hs).const_mul x
    have T3 := slope_seq_tendsto (hM β₀ hb₀) hs hsne
    have T4 : Tendsto (fun n => f (s n) x) atTop (𝓝 (f β₀ x)) :=
      (hf x hx β₀ hb₀).continuousAt.tendsto.comp hs
    have T5 := slope_seq_tendsto ((hw x hx β₀ hb₀).exp) hs hsne
    have T6 := slope_seq_tendsto (hw x hx β₀ hb₀) hs hsne
    have T := (((T1.mul T2).sub (T3.mul T4)).add (T5.mul T4)).sub
      (T6.const_mul (Real.exp (w β₀ x) * f β₀ x))
    convert T using 1
    · funext n; simp only [huqdef]; ring
    · ring
  have hlimv : ∀ x, 0 < x → Tendsto (fun n => vq n x) atTop
      (𝓝 (-Ad β₀ * (-(x * w' β₀ x) - 2))) := by
    intro x hx
    have T1 := slope_seq_tendsto (hA β₀ hb₀) hs hsne
    have T2 : Tendsto (fun n => x * w' (s n) x + 2) atTop (𝓝 (x * w' β₀ x + 2)) :=
      (((hw'c x hx).tendsto.comp hs).const_mul x).add_const 2
    have T4 : Tendsto (fun n => f (s n) x) atTop (𝓝 (f β₀ x)) :=
      (hf x hx β₀ hb₀).continuousAt.tendsto.comp hs
    have T5 := slope_seq_tendsto ((hw x hx β₀ hb₀).exp) hs hsne
    have T6 := slope_seq_tendsto (hw x hx β₀ hb₀) hs hsne
    have T := (T1.mul T2).sub (((T5.mul T4).sub
      (T6.const_mul (Real.exp (w β₀ x) * f β₀ x))).const_mul ν⁻¹)
    convert T using 1
    · funext n; simp only [hvqdef]; ring
    · ring
  -- the envelopes
  set gu : ℝ → ℝ := fun x => C * Cp x + C * Cp x + (Cp x + Cp x * Cp x) + Cp x * Cp x * Cp x
    with hgudef
  set gv : ℝ → ℝ := fun x => C * (Cp x + 2) + 2 * ((Cp x + Cp x * Cp x) + Cp x * Cp x * Cp x)
    with hgvdef
  have hpCp : PolyBdd Cp := polyBdd_cpow C k
  have hgu_int : Integrable (fun x => gu x ^ 2) (ouMeasure (A β₀)) :=
    (memLp_of_polyBdd ha0 (((((PolyBdd.const C).mul hpCp).add ((PolyBdd.const C).mul hpCp)).add
      (hpCp.add (hpCp.mul hpCp))).add ((hpCp.mul hpCp).mul hpCp))
      (aestronglyMeasurable_ouMeasure_of_continuousOn (by simp only [hCpdef]; fun_prop))).integrable_sq
  have hgv_int : Integrable (fun x => gv x ^ 2) (ouMeasure (A β₀)) :=
    (memLp_of_polyBdd ha0 (((PolyBdd.const C).mul (hpCp.add (PolyBdd.const 2))).add
      ((PolyBdd.const 2).mul ((hpCp.add (hpCp.mul hpCp)).add ((hpCp.mul hpCp).mul hpCp))))
      (aestronglyMeasurable_ouMeasure_of_continuousOn (by simp only [hCpdef]; fun_prop))).integrable_sq
  -- the bounds on the quotients
  have hE5 : ∀ x, 0 < x → ∀ n, |((s n - β₀)⁻¹ * (Real.exp (w (s n) x) - Real.exp (w β₀ x))) *
      f (s n) x| ≤ Cp x + Cp x * Cp x := by
    intro x hx n
    have h1 := quot_le_of_deriv_le (g := fun β => Real.exp (w β x) * f β x) hδ
      (fun β hβ => hr x hx β hβ) (fun β hβ => (henv x hx β hβ).2.2.2.2.2) (hsb n) (hsne n)
    have h2 := quot_le_of_deriv_le (g := fun β => f β x) hδ (fun β hβ => hf x hx β hβ)
      (fun β hβ => (henv x hx β hβ).2.2.2.1) (hsb n) (hsne n)
    have e : ((s n - β₀)⁻¹ * (Real.exp (w (s n) x) - Real.exp (w β₀ x))) * f (s n) x =
        (s n - β₀)⁻¹ * (Real.exp (w (s n) x) * f (s n) x - Real.exp (w β₀ x) * f β₀ x) -
          Real.exp (w β₀ x) * ((s n - β₀)⁻¹ * (f (s n) x - f β₀ x)) := by ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add h1 ?_)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hE0 x hx) h2 (abs_nonneg _) (hCp0 x hx)
  have hK : ∀ x, 0 < x → |Real.exp (w β₀ x) * f β₀ x| ≤ Cp x * Cp x := by
    intro x hx
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hE0 x hx) (henv x hx β₀ hb₀).1 (abs_nonneg _) (hCp0 x hx)
  have hbu : ∀ n, ∀ x, 0 < x → |uq n x| ≤ gu x := by
    intro n x hx
    have q1 := quot_le_of_deriv_le hδ hA hAd (hsb n) (hsne n)
    have q3 := quot_le_of_deriv_le hδ hM hMd (hsb n) (hsne n)
    have q6 := quot_le_of_deriv_le (g := fun β => w β x) hδ (fun β hβ => hw x hx β hβ)
      (fun β hβ => (henv x hx β hβ).2.2.2.2.1) (hsb n) (hsne n)
    obtain ⟨e1, e2, -, -, -, -⟩ := henv x hx (s n) (hsb n)
    have e : uq n x = ((s n - β₀)⁻¹ * (A (s n) - A β₀)) * (x * f' (s n) x) -
        ((s n - β₀)⁻¹ * (M (s n) - M β₀)) * f (s n) x +
        ((s n - β₀)⁻¹ * (Real.exp (w (s n) x) - Real.exp (w β₀ x))) * f (s n) x -
        (Real.exp (w β₀ x) * f β₀ x) * ((s n - β₀)⁻¹ * (w (s n) x - w β₀ x)) := by
      simp only [huqdef]; ring
    rw [e]
    refine (abs_four_le _ _ _ _).trans ?_
    have hc := hCp0 x hx
    have p1 : |((s n - β₀)⁻¹ * (A (s n) - A β₀)) * (x * f' (s n) x)| ≤ C * Cp x := by
      rw [abs_mul]; exact mul_le_mul q1 e2 (abs_nonneg _) hC
    have p2 : |((s n - β₀)⁻¹ * (M (s n) - M β₀)) * f (s n) x| ≤ C * Cp x := by
      rw [abs_mul]; exact mul_le_mul q3 e1 (abs_nonneg _) hC
    have p3 := hE5 x hx n
    have p4 : |(Real.exp (w β₀ x) * f β₀ x) * ((s n - β₀)⁻¹ * (w (s n) x - w β₀ x))| ≤
        Cp x * Cp x * Cp x := by
      rw [abs_mul]; exact mul_le_mul (hK x hx) q6 (abs_nonneg _) (by positivity)
    show _ ≤ C * Cp x + C * Cp x + (Cp x + Cp x * Cp x) + Cp x * Cp x * Cp x
    linarith
  have hbv : ∀ n, ∀ x, 0 < x → |vq n x| ≤ gv x := by
    intro n x hx
    have q1 := quot_le_of_deriv_le hδ hA hAd (hsb n) (hsne n)
    have q6 := quot_le_of_deriv_le (g := fun β => w β x) hδ (fun β hβ => hw x hx β hβ)
      (fun β hβ => (henv x hx β hβ).2.2.2.2.1) (hsb n) (hsne n)
    obtain ⟨e1, -, e3, -, -, -⟩ := henv x hx (s n) (hsb n)
    have hc := hCp0 x hx
    have e : vq n x = ((s n - β₀)⁻¹ * (A (s n) - A β₀)) * (x * w' (s n) x + 2) -
        ν⁻¹ * (((s n - β₀)⁻¹ * (Real.exp (w (s n) x) - Real.exp (w β₀ x))) * f (s n) x -
        (Real.exp (w β₀ x) * f β₀ x) * ((s n - β₀)⁻¹ * (w (s n) x - w β₀ x))) := by
      simp only [hvqdef]; ring
    rw [e]
    have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν (by norm_num)]; linarith
    have hνi0 : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν.le
    have a1 : |x * w' (s n) x + 2| ≤ Cp x + 2 := (abs_add_le _ _).trans (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact add_le_add e3 le_rfl)
    have p1 : |((s n - β₀)⁻¹ * (A (s n) - A β₀)) * (x * w' (s n) x + 2)| ≤ C * (Cp x + 2) := by
      rw [abs_mul]; exact mul_le_mul q1 a1 (abs_nonneg _) hC
    have p3 := hE5 x hx n
    have p4 : |(Real.exp (w β₀ x) * f β₀ x) * ((s n - β₀)⁻¹ * (w (s n) x - w β₀ x))| ≤
        Cp x * Cp x * Cp x := by
      rw [abs_mul]; exact mul_le_mul (hK x hx) q6 (abs_nonneg _) (by positivity)
    have hin : |((s n - β₀)⁻¹ * (Real.exp (w (s n) x) - Real.exp (w β₀ x))) * f (s n) x -
        (Real.exp (w β₀ x) * f β₀ x) * ((s n - β₀)⁻¹ * (w (s n) x - w β₀ x))| ≤
        (Cp x + Cp x * Cp x) + Cp x * Cp x * Cp x :=
      (abs_sub _ _).trans (add_le_add p3 p4)
    have hin0 : 0 ≤ (Cp x + Cp x * Cp x) + Cp x * Cp x * Cp x := by positivity
    have p5 : |ν⁻¹ * (((s n - β₀)⁻¹ * (Real.exp (w (s n) x) - Real.exp (w β₀ x))) * f (s n) x -
        (Real.exp (w β₀ x) * f β₀ x) * ((s n - β₀)⁻¹ * (w (s n) x - w β₀ x)))| ≤
        2 * ((Cp x + Cp x * Cp x) + Cp x * Cp x * Cp x) := by
      rw [abs_mul, abs_of_nonneg hνi0]
      exact mul_le_mul hνi hin (abs_nonneg _) (by norm_num)
    refine (abs_sub _ _).trans ?_
    show _ ≤ C * (Cp x + 2) + 2 * ((Cp x + Cp x * Cp x) + Cp x * Cp x * Cp x)
    linarith
  -- the convergence of the images
  have hTu := lp_tendsto_seq_of_dominated (g := gu) hGu (memLp_complex hul)
    (ae_ouMeasure_of_pos fun x hx => (Complex.continuous_ofReal.tendsto _).comp (hlimu x hx))
    (fun n => ae_ouMeasure_of_pos fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hbu n x hx)
    (ae_ouMeasure_of_pos fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hc := hCp0 x hx
      have q1 : |Ad β₀| ≤ C := hAd β₀ hb₀
      have q3 : |Md β₀| ≤ C := hMd β₀ hb₀
      obtain ⟨e1, e2, -, -, -, -⟩ := henv x hx β₀ hb₀
      have b1 : |-Ad β₀ * -(x * f' β₀ x)| ≤ C * Cp x := by
        rw [abs_mul, abs_neg, abs_neg]; exact mul_le_mul q1 e2 (abs_nonneg _) hC
      have b2 : |Md β₀ * f β₀ x| ≤ C * Cp x := by
        rw [abs_mul]; exact mul_le_mul q3 e1 (abs_nonneg _) hC
      have : 0 ≤ Cp x * Cp x * Cp x := by positivity
      have : 0 ≤ Cp x + Cp x * Cp x := by positivity
      refine (abs_sub _ _).trans ?_
      show _ ≤ C * Cp x + C * Cp x + (Cp x + Cp x * Cp x) + Cp x * Cp x * Cp x
      linarith)
    hgu_int
  have hTv := lp_tendsto_seq_of_dominated (g := gv) hGv (memLp_complex hvl)
    (ae_ouMeasure_of_pos fun x hx => (Complex.continuous_ofReal.tendsto _).comp (hlimv x hx))
    (fun n => ae_ouMeasure_of_pos fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hbv n x hx)
    (ae_ouMeasure_of_pos fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hc := hCp0 x hx
      have q1 : |Ad β₀| ≤ C := hAd β₀ hb₀
      obtain ⟨-, -, e3, -, -, -⟩ := henv x hx β₀ hb₀
      have a1 : |-(x * w' β₀ x) - 2| ≤ Cp x + 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact add_le_add e3 le_rfl
      have b1 : |-Ad β₀ * (-(x * w' β₀ x) - 2)| ≤ C * (Cp x + 2) := by
        rw [abs_mul, abs_neg]; exact mul_le_mul q1 a1 (abs_nonneg _) hC
      have : 0 ≤ Cp x * Cp x * Cp x := by positivity
      have : 0 ≤ Cp x + Cp x * Cp x := by positivity
      show _ ≤ C * (Cp x + 2) + 2 * ((Cp x + Cp x * Cp x) + Cp x * Cp x * Cp x)
      linarith)
    hgv_int
  have hT : Tendsto (fun n => coupledOp ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (q n)) atTop
      (𝓝 ((memLp_complex hul).toLp _, (memLp_complex hvl).toLp _)) := by
    simp_rw [hTq]
    exact hTu.prodMk_nhds hTv
  obtain ⟨hx, hxeq⟩ := coupledOp_closed ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) hq hT
  refine ⟨hfd, hwd, hx, ?_⟩
  rw [hxeq]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, Prod.fst_neg, Prod.smul_fst]
    apply Lp.ext
    filter_upwards [(memLp_complex hul).coeFn_toLp,
      Lp.coeFn_sub (-((Ad β₀ : ℂ) • P₀.cnFaU.toH ha0)) ((Md β₀ : ℂ) • P₀.cnF.toH ha0),
      Lp.coeFn_neg ((Ad β₀ : ℂ) • P₀.cnFaU.toH ha0),
      Lp.coeFn_smul (Ad β₀ : ℂ) (P₀.cnFaU.toH ha0), Lp.coeFn_smul (Md β₀ : ℂ) (P₀.cnF.toH ha0),
      (memLp_complex (P₀.cnFaU.memLp0 ha0)).coeFn_toLp,
      (memLp_complex (P₀.cnF.memLp0 ha0)).coeFn_toLp] with x e1 e2 e3 e4 e5 e6 e7
    rw [e1, e2, Pi.sub_apply, e3, Pi.neg_apply, e4, e5, Pi.smul_apply, Pi.smul_apply]
    have e6' : ((P₀.cnFaU.toH ha0 : Lp ℂ 2 (ouMeasure (A β₀))) : ℝ → ℂ) x =
        ((-(x * f' β₀ x) : ℝ) : ℂ) := e6
    have e7' : ((P₀.cnF.toH ha0 : Lp ℂ 2 (ouMeasure (A β₀))) : ℝ → ℂ) x = ((f β₀ x : ℝ) : ℂ) := e7
    rw [e6', e7', smul_eq_mul, smul_eq_mul]
    push_cast; ring
  · simp only [Prod.snd_sub, Prod.snd_neg, Prod.smul_snd, smul_zero, sub_zero]
    apply Lp.ext
    filter_upwards [(memLp_complex hvl).coeFn_toLp,
      Lp.coeFn_neg ((Ad β₀ : ℂ) • P₀.cnFaV.toH ha0),
      Lp.coeFn_smul (Ad β₀ : ℂ) (P₀.cnFaV.toH ha0),
      (memLp_complex (P₀.cnFaV.memLp0 ha0)).coeFn_toLp] with x e1 e2 e3 e4
    rw [e1, e2, Pi.neg_apply, e3, Pi.smul_apply]
    have e4' : ((P₀.cnFaV.toH ha0 : Lp ℂ 2 (ouMeasure (A β₀))) : ℝ → ℂ) x =
        ((-(x * w' β₀ x) - 2 : ℝ) : ℂ) := e4
    rw [e4', smul_eq_mul]
    push_cast; ring

end ParamDeriv

section GIdentity

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {D : Submodule ℂ E}

/-- **The family column identity** (Lemma `ampv4:family`): from `𝓛Ṡ = -A'F_a - M'F₀` and
`𝓛F_a = 2AF_a + 2MF₀`, the combination `G = β₀Ṡ + cF_a` with `2Ac = β₀A'` satisfies
`𝓛G = (2Mc - β₀M')F₀ = β₀(MA'/A - M')F₀`. -/
theorem family_G_identity (L : D →ₗ[ℂ] E) {Sd Fa : D} {F0 : E} {A M Ad Md β₀ c : ℂ}
    (hc : 2 * A * c = β₀ * Ad) (hS : L Sd = -(Ad • (Fa : E)) - Md • F0)
    (hF : L Fa = (2 * A) • (Fa : E) + (2 * M) • F0) :
    L (β₀ • Sd + c • Fa) = (2 * M * c - β₀ * Md) • F0 := by
  rw [map_add, map_smul, map_smul, hS, hF]
  linear_combination (norm := module) hc • (Fa : E)

end GIdentity

end ThermoBlowup
