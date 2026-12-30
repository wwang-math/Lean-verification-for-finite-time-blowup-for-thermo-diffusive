/-
Copyright (c) 2026. All rights reserved.

# Track W (Wave 2) — Module W15: Theorem `geompairv4:theorem`

Full unconditional formalization on the constructed family `ColdFamily K K'` of:
- **Theorem `geompairv4:theorem`** (`geompairv4_theorem_family`, `paper.txt` lines 16914–17030,
  equations `geompairv4:bounds` and `geompairv4:reconstruction`):
  1. **Amplitude pairing with `D F_a`** (`geompairv4_DFa_family`):
     using the adjoint decomposition `ψ_amp = c H₀ + J` of `AmpAdjFinal.ampadjv4_theorem_family`
     (`|c| ≤ N(a)`, global bound `|J(x)| ≤ N(a) μ P (1 + x)` for all `x ≥ 0`) together with the
     absolutely convergent variation integrals of `GeomVariation.variation_family` and the exact
     Hermite dilation identity `dilOp_toH_eq_dilH`, proves `‖ψ_amp (D F_a)‖ ≤ C (a + 1)^D μ P_b`.
  2. **Amplitude pairing with `D G`** (`geompairv4_DG_family`):
     using the exact spectral reconstruction `G = ψ_amp(G) φ_amp + (γ / λ_s) ψ_s(F₀) φ_s + γ 𝒯 F₀`
     (`geompairv4:reconstruction`), the sharp central drift bounds `|ψ_amp(D φ_s)| + |ψ_amp(D φ_amp)| ≤ N(a) μ`
     (`CentralSp.amp_drift_pairing_at`), the fixed-low reduced-inverse bound `‖𝒯‖ ≤ 32 K_F (a + 1)^16`
     (`FLFamily.fixedlow_resolvent_family`, `redInv_norm_le`), and the bounded adjoint dilation extension
     `ψ_amp ∘ D = ψ_{amp,D}` (`Wave2_W14.central_rows_real_and_Dstar_family`), proves
     `‖ψ_amp (D G)‖ ≤ C (a + 1)^D μ P_b`.
  3. **Strong `X²` differentiability of `F_a` and exact identity `Ḟ_a = D Ṡ = D G - (ȧ / (2 a)) D F_a`**
     (`coupled_param_deriv_seq`, `geompairv4_Fa_deriv_family`):
     for every sequence `s n → β₀` (`s n ≠ β₀`), the difference quotients `q_n = (S_{s n} - S_{β₀})/(s n - β₀)`
     satisfy `q_n → Ṡ` and `𝓛 q_n → 𝓛 Ṡ` in `X²` (`AmpDeriv` dominated convergence), hence
     `dom0OfDom ha₀ (q_n) → dom0OfDom ha₀ Ṡ` in the graph domain `𝒟₀` via the lifted resolvent
     `dom0Lift ha₀ (R₀ z₀)`, and applying the bounded dilation `-dom0Dil ha₀ : 𝒟₀ →L[ℂ] X²` yields
     `HasDerivAt Fa_fn (-dom0Dil ha₀ (dom0OfDom ha₀ Sdot)) β₀` without differentiating the
     reconstruction or using second parameter derivatives.
  4. **Combined geometric amplitude pairings and weak-row bound (`geompairv4_theorem_family`)**:
     `‖ψ_amp (D F_a)‖ + ‖ψ_amp (β₀ • deriv Fa_fn β₀)‖ ≤ C (a₀ + 1)^D μ P_b` (and `≤ 2 C (a₀ + 1)^D μ Ps`)
     and `‖ψ_s (β₀ • deriv Fa_fn β₀)‖ = ‖ψ_{s,D} (β₀ • Sdot)‖ ≤ C (a₀ + 1)^D P_b`
     (and `≤ 2 C (a₀ + 1)^D Ps`).
-/
import ThermoBlowup.Wave2_W14
import ThermoBlowup.GeomVariation

open Real Complex MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.Wave2

/-! ### Section 1: Exact Hermite Dilation Identities on Classical Neumann Functions -/

section ClassicalDil

variable {a b μ ν : ℝ} {φ φ₁ φ₂ f f' w w' : ℝ → ℝ}

/-- For any `ClassicalNeumann` function `h`, the Hermite dilation operator `dilOp` coincides with
the classical `L²` function `h.dilH` (`x ↦ x φ₁(x)`). -/
lemma dilOp_toH_eq_dilH (hb : 0 < b) (h : ClassicalNeumann φ φ₁ φ₂) :
    dilOp hb ⟨h.toH hb, h.mem_ouDomain hb⟩ = h.dilH hb := by
  apply (hermiteBasis hb).repr.injective
  apply lp.ext
  funext n
  rw [repr_dilOp, h.repr_dilH]
  simp only [dilCoeff]

/-- `D = -x ∂_x` applied to the fuel component `-x f'` of `F_a` equals `x (x f')'` a.e. -/
lemma neg_dilOp_cnFaU_ae (ha : 0 < a) (hS : SteadyProfile a μ ν f f' w w') :
    ((-dilOp ha ⟨hS.cnFaU.toH ha, hS.cnFaU.mem_ouDomain ha⟩ : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ)
      =ᵐ[ouMeasure a] fun x => ((x * deriv (fun t => t * f' t) x : ℝ) : ℂ) := by
  rw [dilOp_toH_eq_dilH ha hS.cnFaU]
  filter_upwards [Lp.coeFn_neg (hS.cnFaU.dilH ha),
    (memLp_complex (hS.cnFaU.memLpX1 ha)).coeFn_toLp,
    ae_ouMeasure_of_pos (b := a) (fun x hx => hx)] with x hneg hlp hx
  have hd : HasDerivAt (fun t => t * f' t) (1 * f' x + x * SteadyProfile.f2 a μ ν f f' w x) x :=
    (hasDerivAt_id' x).mul (hS.hasDerivAt_f' hx.le)
  have hdv : deriv (fun t => t * f' t) x = f' x + x * SteadyProfile.f2 a μ ν f f' w x := by
    rw [hd.deriv]; ring
  rw [hneg, Pi.neg_apply, ClassicalNeumann.dilH, hlp, hdv]
  push_cast
  ring

/-- `D = -x ∂_x` applied to the thermal component `-x w' - 2` of `F_a` equals `x (x w' + 2)'` a.e. -/
lemma neg_dilOp_cnFaV_ae (ha : 0 < a) (hS : SteadyProfile a μ ν f f' w w') :
    ((-dilOp ha ⟨hS.cnFaV.toH ha, hS.cnFaV.mem_ouDomain ha⟩ : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ)
      =ᵐ[ouMeasure a] fun x => ((x * deriv (fun t => t * w' t + 2) x : ℝ) : ℂ) := by
  rw [dilOp_toH_eq_dilH ha hS.cnFaV]
  filter_upwards [Lp.coeFn_neg (hS.cnFaV.dilH ha),
    (memLp_complex (hS.cnFaV.memLpX1 ha)).coeFn_toLp,
    ae_ouMeasure_of_pos (b := a) (fun x hx => hx)] with x hneg hlp hx
  have hd : HasDerivAt (fun t => t * w' t + 2) (1 * w' x + x * SteadyProfile.w2 a ν f w w' x) x :=
    ((hasDerivAt_id' x).mul (hS.hasDerivAt_w' hx.le)).add_const 2
  have hdv : deriv (fun t => t * w' t + 2) x = w' x + x * SteadyProfile.w2 a ν f w w' x := by
    rw [hd.deriv]; ring
  rw [hneg, Pi.neg_apply, ClassicalNeumann.dilH, hlp, hdv]
  push_cast
  ring

/-- Exact cancellation of the constant `-2`: for ANY two steady profiles `hS₁, hS₀` embedded into a
fixed base space `L²(m_{a₀})²`, `F_a(1) - F_a(0) = -dom0Dil ha₀ (dom0OfDom ha₀ (S₁ - S₀))`. -/
lemma Fa_sub_eq_neg_dom0Dil {a₀ a₁ μ₁ a₂ μ₂ : ℝ} {f₁ f₁' w₁ w₁' f₂ f₂' w₂ w₂' : ℝ → ℝ}
    (ha₀ : 0 < a₀)
    (hS₁ : SteadyProfile a₁ μ₁ ν f₁ f₁' w₁ w₁')
    (hS₂ : SteadyProfile a₂ μ₂ ν f₂ f₂' w₂ w₂') :
    let S₁ : (ouDomain ha₀).prod (ouDomain ha₀) :=
      ⟨(hS₁.cnF.toH ha₀, hS₁.cnW.toH ha₀),
        Submodule.mem_prod.mpr ⟨hS₁.cnF.mem_ouDomain ha₀, hS₁.cnW.mem_ouDomain ha₀⟩⟩
    let S₂ : (ouDomain ha₀).prod (ouDomain ha₀) :=
      ⟨(hS₂.cnF.toH ha₀, hS₂.cnW.toH ha₀),
        Submodule.mem_prod.mpr ⟨hS₂.cnF.mem_ouDomain ha₀, hS₂.cnW.mem_ouDomain ha₀⟩⟩
    ((hS₁.cnFaU.toH ha₀, hS₁.cnFaV.toH ha₀) :
        Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) -
      (hS₂.cnFaU.toH ha₀, hS₂.cnFaV.toH ha₀) =
      -dom0Dil ha₀ (dom0OfDom ha₀ (S₁ - S₂)) := by
  intro S₁ S₂
  have hsub_dom : dom0OfDom ha₀ (S₁ - S₂) = dom0OfDom ha₀ S₁ - dom0OfDom ha₀ S₂ :=
    dom0Incl_injective ha₀ (by
      rw [dom0Incl_dom0OfDom, map_sub, dom0Incl_dom0OfDom, dom0Incl_dom0OfDom]; rfl)
  rw [hsub_dom, (dom0Dil ha₀).map_sub, neg_sub]
  have hd1 : dom0Dil ha₀ (dom0OfDom ha₀ S₁) = (hS₁.cnF.dilH ha₀, hS₁.cnW.dilH ha₀) :=
    Prod.ext (dilOp_toH_eq_dilH ha₀ hS₁.cnF) (dilOp_toH_eq_dilH ha₀ hS₁.cnW)
  have hd2 : dom0Dil ha₀ (dom0OfDom ha₀ S₂) = (hS₂.cnF.dilH ha₀, hS₂.cnW.dilH ha₀) :=
    Prod.ext (dilOp_toH_eq_dilH ha₀ hS₂.cnF) (dilOp_toH_eq_dilH ha₀ hS₂.cnW)
  rw [hd1, hd2]
  refine Prod.ext ?_ ?_
  · apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hS₁.cnFaU.toH ha₀) (hS₂.cnFaU.toH ha₀),
      (memLp_complex (hS₁.cnFaU.memLp0 ha₀)).coeFn_toLp,
      (memLp_complex (hS₂.cnFaU.memLp0 ha₀)).coeFn_toLp,
      Lp.coeFn_sub (hS₂.cnF.dilH ha₀) (hS₁.cnF.dilH ha₀),
      (memLp_complex (hS₂.cnF.memLpX1 ha₀)).coeFn_toLp,
      (memLp_complex (hS₁.cnF.memLpX1 ha₀)).coeFn_toLp] with x h1 h2 h3 h4 h5 h6
    change ((hS₁.cnFaU.toH ha₀ - hS₂.cnFaU.toH ha₀ : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x =
      ((hS₂.cnF.dilH ha₀ - hS₁.cnF.dilH ha₀ : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x
    rw [h1, Pi.sub_apply, h4, Pi.sub_apply]
    unfold ClassicalNeumann.toH ClassicalNeumann.dilH
    rw [h2, h3, h5, h6]
    push_cast; ring
  · apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hS₁.cnFaV.toH ha₀) (hS₂.cnFaV.toH ha₀),
      (memLp_complex (hS₁.cnFaV.memLp0 ha₀)).coeFn_toLp,
      (memLp_complex (hS₂.cnFaV.memLp0 ha₀)).coeFn_toLp,
      Lp.coeFn_sub (hS₂.cnW.dilH ha₀) (hS₁.cnW.dilH ha₀),
      (memLp_complex (hS₂.cnW.memLpX1 ha₀)).coeFn_toLp,
      (memLp_complex (hS₁.cnW.memLpX1 ha₀)).coeFn_toLp] with x h1 h2 h3 h4 h5 h6
    change ((hS₁.cnFaV.toH ha₀ - hS₂.cnFaV.toH ha₀ : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x =
      ((hS₂.cnW.dilH ha₀ - hS₁.cnW.dilH ha₀ : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) x
    rw [h1, Pi.sub_apply, h4, Pi.sub_apply]
    unfold ClassicalNeumann.toH ClassicalNeumann.dilH
    rw [h2, h3, h5, h6]
    push_cast; ring

/-- Reusable `L²(ouMeasure a)` inner-product bound for real-represented functions against an
integrable positive majorant `B` on `(0, ∞)`. -/
lemma norm_inner_ouMeasure_le (_ha : 0 < a) {U V : Lp ℂ 2 (ouMeasure a)} {u v B : ℝ → ℝ}
    (hU : (U : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (u x : ℂ))
    (hV : (V : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (v x : ℂ))
    (hB_int : IntegrableOn B (Ioi 0))
    (hpt : ∀ x, 0 < x → gw a x * |u x| * |v x| ≤ B x) :
    ‖inner ℂ U V‖ ≤ ∫ x in Ioi 0, B x := by
  have h1 : ‖inner ℂ U V‖ ≤ ∫ x, ‖inner ℂ (U x) (V x)‖ ∂(ouMeasure a) := by
    rw [L2.inner_def]
    exact norm_integral_le_integral_norm _
  have hae : (fun x => ‖inner ℂ (U x) (V x)‖) =ᵐ[ouMeasure a] fun x => |u x| * |v x| := by
    filter_upwards [hU, hV] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, Complex.conj_ofReal, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  have hint_ou : Integrable (fun x => |u x| * |v x|) (ouMeasure a) :=
    (L2.integrable_inner (𝕜 := ℂ) U V).norm.congr hae
  have hint_set : IntegrableOn (fun x => ouW a x * (|u x| * |v x|)) (Ioi 0) := by
    unfold ouMeasure at hint_ou
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hint_ou
    exact hint_ou.congr (ae_of_all _ fun x => by
      simp [ENNReal.toReal_ofReal (ouW_pos a x).le, mul_comm])
  calc ‖inner ℂ U V‖
      ≤ ∫ x, ‖inner ℂ (U x) (V x)‖ ∂(ouMeasure a) := h1
    _ = ∫ x, (|u x| * |v x|) ∂(ouMeasure a) := integral_congr_ae hae
    _ = ∫ x in Ioi 0, ouW a x * (|u x| * |v x|) := integral_ouMeasure_real a _
    _ ≤ ∫ x in Ioi 0, B x := setIntegral_mono_on hint_set hB_int measurableSet_Ioi fun x hx => by
          rw [ouW_eq_gw, ← mul_assoc]
          exact hpt x hx

end ClassicalDil

/-! ### Section 2: Strong `X²` Differentiability of `F_a` via Resolvent-Lifted Graph Convergence -/

section StrongFaDeriv

variable {ν : ℝ}

/-- Resolvent graph-domain identity: if `R₀` is a resolvent of `L₀` at `z₀ ∈ nonEig L₀`, then
`dom0OfDom ha₀ w = dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀) (z₀ • w - L₀ w)` for every `w ∈ (ouDomain ha₀)²`. -/
lemma dom0OfDom_eq_dom0Lift_res {a₀ : ℝ} (ha₀ : 0 < a₀)
    {L₀ : (ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    {R₀ : ℂ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    (HR₀ : IsResolventOn L₀ (nonEig L₀) R₀) {z₀ : ℂ} (hz₀ : z₀ ∈ nonEig L₀)
    (w : (ouDomain ha₀).prod (ouDomain ha₀)) :
    dom0OfDom ha₀ w =
      dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀)
        (z₀ • (w : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) - L₀ w) := by
  apply dom0Incl_injective ha₀
  rw [dom0Incl_dom0OfDom]
  have h1 : dom0Incl ha₀ (dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀)
      (z₀ • (w : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) - L₀ w)) =
      R₀ z₀ (z₀ • (w : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) - L₀ w) :=
    congrArg (fun T : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) =>
      T (z₀ • (w : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) - L₀ w))
      (dom0Incl_comp_dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀))
  rw [h1, HR₀.left z₀ hz₀ w]

set_option maxHeartbeats 2800000 in
/-- **Arbitrary-sequence difference-quotient convergence in `X²` and `𝓛`-graph norm**, adapting
`AmpDeriv.coupled_param_deriv` from one fixed sequence `β₀ + δ/(n+2)` to ANY sequence `s n → β₀`
(`s n ≠ β₀`, `s n ∈ ball β₀ δ`). Together with `dom0OfDom_eq_dom0Lift_res` and `Fa_sub_eq_neg_dom0Dil`,
this yields strong `X²` differentiability of `t ↦ F_a(t)` at `β₀` with `F_a'(β₀) = D Ṡ`. -/
lemma coupled_param_deriv_seq (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν : 0 < ν)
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
      |fd b x| ≤ C * (1 + x) ^ k ∧ |wd b x| ≤ C * (1 + x) ^ k ∧ |rd b x| ≤ C * (1 + x) ^ k)
    {hfd : MemLp (fun x => ((fd β₀ x : ℝ) : ℂ)) 2 (ouMeasure (A β₀))}
    {hwd : MemLp (fun x => ((wd β₀ x : ℝ) : ℂ)) 2 (ouMeasure (A β₀))}
    {hD : (hfd.toLp _, hwd.toLp _) ∈ (ouDomain ha0).prod (ouDomain ha0)}
    (hLS : coupledOp ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) ⟨_, hD⟩ =
      -((Ad β₀ : ℂ) • (((hS β₀ (mem_ball_self hδ)).cnFaU).toH ha0,
        ((hS β₀ (mem_ball_self hδ)).cnFaV).toH ha0)) -
      (Md β₀ : ℂ) • (((hS β₀ (mem_ball_self hδ)).cnF).toH ha0, 0))
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 β₀)) (hsne : ∀ n, s n ≠ β₀)
    (hsb : ∀ n, s n ∈ ball β₀ δ) :
    let P₀ := hS β₀ (mem_ball_self hδ)
    let Sn : ℕ → (ouDomain ha0).prod (ouDomain ha0) := fun n =>
      ⟨((hS (s n) (hsb n)).cnF.toH ha0, (hS (s n) (hsb n)).cnW.toH ha0),
        Submodule.mem_prod.mpr ⟨(hS (s n) (hsb n)).cnF.mem_ouDomain ha0,
          (hS (s n) (hsb n)).cnW.mem_ouDomain ha0⟩⟩
    let S0 : (ouDomain ha0).prod (ouDomain ha0) :=
      ⟨(P₀.cnF.toH ha0, P₀.cnW.toH ha0),
        Submodule.mem_prod.mpr ⟨P₀.cnF.mem_ouDomain ha0, P₀.cnW.mem_ouDomain ha0⟩⟩
    let q : ℕ → (ouDomain ha0).prod (ouDomain ha0) := fun n =>
      (((s n - β₀)⁻¹ : ℝ) : ℂ) • (Sn n - S0)
    Tendsto (fun n => (q n : Lp ℂ 2 (ouMeasure (A β₀)) × Lp ℂ 2 (ouMeasure (A β₀))))
      atTop (𝓝 (hfd.toLp _, hwd.toLp _)) ∧
    Tendsto (fun n => coupledOp ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (q n))
      atTop (𝓝 (coupledOp ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) ⟨_, hD⟩)) := by
  have hb₀ : β₀ ∈ ball β₀ δ := mem_ball_self hδ
  have hν0 : ν ≠ 0 := hν.ne'
  let P₀ := hS β₀ hb₀
  obtain ⟨hfd', hftend⟩ := lp_slope_seq ha0 hδ (fun β hβ => (hS β hβ).continuousOn_f) hf
    (fun x hx β hβ => (henv x hx β hβ).2.2.2.1) hs hsne hsb
    (fun β hβ => (hS β hβ).cnF.memLp0 ha0)
  obtain ⟨hwd', hwtend⟩ := lp_slope_seq ha0 hδ (fun β hβ => (hS β hβ).continuousOn_w) hw
    (fun x hx β hβ => (henv x hx β hβ).2.2.2.2.1) hs hsne hsb
    (fun β hβ => (hS β hβ).cnW.memLp0 ha0)
  let Sn : ℕ → (ouDomain ha0).prod (ouDomain ha0) := fun n =>
    ⟨((hS (s n) (hsb n)).cnF.toH ha0, (hS (s n) (hsb n)).cnW.toH ha0),
      Submodule.mem_prod.mpr ⟨(hS (s n) (hsb n)).cnF.mem_ouDomain ha0,
        (hS (s n) (hsb n)).cnW.mem_ouDomain ha0⟩⟩
  let S0 : (ouDomain ha0).prod (ouDomain ha0) :=
    ⟨(P₀.cnF.toH ha0, P₀.cnW.toH ha0),
      Submodule.mem_prod.mpr ⟨P₀.cnF.mem_ouDomain ha0, P₀.cnW.mem_ouDomain ha0⟩⟩
  let q : ℕ → (ouDomain ha0).prod (ouDomain ha0) := fun n =>
    (((s n - β₀)⁻¹ : ℝ) : ℂ) • (Sn n - S0)
  have hq : Tendsto (fun n => (q n : Lp ℂ 2 (ouMeasure (A β₀)) × Lp ℂ 2 (ouMeasure (A β₀))))
      atTop (𝓝 (hfd.toLp _, hwd.toLp _)) := by
    refine (hftend.prodMk_nhds hwtend).congr (fun n => rfl)
  -- Classical rows at `b ∈ ball β₀ δ`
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
  let Cp : ℝ → ℝ := fun x => C * (1 + x) ^ k
  have hCp0 : ∀ x, 0 < x → 0 ≤ Cp x := fun x hx => by
    dsimp only [Cp]; have := hx.le; positivity
  let uq : ℕ → ℝ → ℝ := fun n x => (s n - β₀)⁻¹ * ((A (s n) - A β₀) * (x * f' (s n) x) -
    (M (s n) - M β₀) * f (s n) x + (Real.exp (w (s n) x) - Real.exp (w β₀ x)) * f (s n) x -
    Real.exp (w β₀ x) * f β₀ x * (w (s n) x - w β₀ x))
  let vq : ℕ → ℝ → ℝ := fun n x => (s n - β₀)⁻¹ * ((A (s n) - A β₀) * (x * w' (s n) x + 2) -
    ν⁻¹ * ((Real.exp (w (s n) x) - Real.exp (w β₀ x)) * f (s n) x -
      Real.exp (w β₀ x) * f β₀ x * (w (s n) x - w β₀ x)))
  have huq_ae : ∀ n, ∀ x, 0 < x → (s n - β₀)⁻¹ * ((ν * SteadyProfile.f2 (A (s n)) (M (s n)) ν
      (f (s n)) (f' (s n)) (w (s n)) x - A β₀ * x * f' (s n) x + P.Vm.f x * f (s n) x +
      P.Bm.f x * w (s n) x) - (ν * SteadyProfile.f2 (A β₀) (M β₀) ν (f β₀) (f' β₀) (w β₀) x -
      A β₀ * x * f' β₀ x + P.Vm.f x * f β₀ x + P.Bm.f x * w β₀ x)) = uq n x := by
    intro n x hx; dsimp only [uq]; congr 1
    exact param_row_u hν0 rfl rfl (by show P.μ - P.E x = _; rw [hPμ, hPE x hx])
      (by show -P.F x = _; rw [hPF x hx])
  have hvq_ae : ∀ n, ∀ x, 0 < x → (s n - β₀)⁻¹ * ((SteadyProfile.w2 (A (s n)) ν (f (s n))
      (w (s n)) (w' (s n)) x - A β₀ * x * w' (s n) x + (P.Cm hν).f x * f (s n) x +
      (P.Rm hν).f x * w (s n) x) - (SteadyProfile.w2 (A β₀) ν (f β₀) (w β₀) (w' β₀) x -
      A β₀ * x * w' β₀ x + (P.Cm hν).f x * f β₀ x + (P.Rm hν).f x * w β₀ x)) = vq n x := by
    intro n x hx; dsimp only [vq]; congr 1
    exact param_row_v hν0 rfl rfl (by show ν⁻¹ * P.E x = _; rw [hPE x hx])
      (by show ν⁻¹ * P.F x = _; rw [hPF x hx])
  have hGu : ∀ n, MemLp (fun x => ((uq n x : ℝ) : ℂ)) 2 (ouMeasure (A β₀)) := fun n =>
    (memLp_complex (((hUr (s n) (hsb n)).sub (hUr β₀ hb₀)).const_mul ((s n - β₀)⁻¹))).ae_eq
      (ae_ouMeasure_of_pos fun x hx => by simp only [Pi.sub_apply]; rw [huq_ae n x hx])
  have hGv : ∀ n, MemLp (fun x => ((vq n x : ℝ) : ℂ)) 2 (ouMeasure (A β₀)) := fun n =>
    (memLp_complex (((hVr (s n) (hsb n)).sub (hVr β₀ hb₀)).const_mul ((s n - β₀)⁻¹))).ae_eq
      (ae_ouMeasure_of_pos fun x hx => by simp only [Pi.sub_apply]; rw [hvq_ae n x hx])
  have hTq : ∀ n, coupledOp ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (q n) =
      ((hGu n).toLp _, (hGv n).toLp _) := by
    intro n
    have hlin : coupledOp ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (q n) =
        (((s n - β₀)⁻¹ : ℝ) : ℂ) • (coupledOp ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (Sn n) -
          coupledOp ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) S0) := by
      show coupledLin ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (q n) = _
      dsimp only [q]; simp only [map_smul, map_sub]; rfl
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
  have hul : MemLp (fun x => -Ad β₀ * -(x * f' β₀ x) - Md β₀ * f β₀ x) 2 (ouMeasure (A β₀)) :=
    ((P₀.cnFaU.memLp0 ha0).const_mul (-Ad β₀)).sub ((P₀.cnF.memLp0 ha0).const_mul (Md β₀))
  have hvl : MemLp (fun x => -Ad β₀ * (-(x * w' β₀ x) - 2)) 2 (ouMeasure (A β₀)) :=
    (P₀.cnFaV.memLp0 ha0).const_mul (-Ad β₀)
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
    exact (T.congr fun n => by dsimp only [uq]; ring).mono_right
      (le_of_eq (congrArg 𝓝 (by ring)))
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
    exact (T.congr fun n => by dsimp only [vq]; ring).mono_right
      (le_of_eq (congrArg 𝓝 (by ring)))
  let gu : ℝ → ℝ := fun x => C * Cp x + C * Cp x + (Cp x + Cp x * Cp x) + Cp x * Cp x * Cp x
  let gv : ℝ → ℝ := fun x => C * (Cp x + 2) + 2 * ((Cp x + Cp x * Cp x) + Cp x * Cp x * Cp x)
  have hpCp : PolyBdd Cp := polyBdd_cpow C k
  have hgu_int : Integrable (fun x => gu x ^ 2) (ouMeasure (A β₀)) :=
    (memLp_of_polyBdd ha0 (((((PolyBdd.const C).mul hpCp).add ((PolyBdd.const C).mul hpCp)).add
      (hpCp.add (hpCp.mul hpCp))).add ((hpCp.mul hpCp).mul hpCp))
      (aestronglyMeasurable_ouMeasure_of_continuousOn (by dsimp only [gu, Cp]; fun_prop))).integrable_sq
  have hgv_int : Integrable (fun x => gv x ^ 2) (ouMeasure (A β₀)) :=
    (memLp_of_polyBdd ha0 (((PolyBdd.const C).mul (hpCp.add (PolyBdd.const 2))).add
      ((PolyBdd.const 2).mul ((hpCp.add (hpCp.mul hpCp)).add ((hpCp.mul hpCp).mul hpCp))))
      (aestronglyMeasurable_ouMeasure_of_continuousOn (by dsimp only [gv, Cp]; fun_prop))).integrable_sq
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
      dsimp only [uq]; ring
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
    obtain ⟨-, -, e3, -, -, -⟩ := henv x hx (s n) (hsb n)
    have hc := hCp0 x hx
    have e : vq n x = ((s n - β₀)⁻¹ * (A (s n) - A β₀)) * (x * w' (s n) x + 2) -
        ν⁻¹ * (((s n - β₀)⁻¹ * (Real.exp (w (s n) x) - Real.exp (w β₀ x))) * f (s n) x -
        (Real.exp (w β₀ x) * f β₀ x) * ((s n - β₀)⁻¹ * (w (s n) x - w β₀ x))) := by
      dsimp only [vq]; ring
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
    have p5 : |ν⁻¹ * (((s n - β₀)⁻¹ * (Real.exp (w (s n) x) - Real.exp (w β₀ x))) * f (s n) x -
        (Real.exp (w β₀ x) * f β₀ x) * ((s n - β₀)⁻¹ * (w (s n) x - w β₀ x)))| ≤
        2 * ((Cp x + Cp x * Cp x) + Cp x * Cp x * Cp x) := by
      rw [abs_mul, abs_of_nonneg hνi0]
      exact mul_le_mul hνi hin (abs_nonneg _) (by norm_num)
    refine (abs_sub _ _).trans ?_
    show _ ≤ C * (Cp x + 2) + 2 * ((Cp x + Cp x * Cp x) + Cp x * Cp x * Cp x)
    linarith
  have hTu := lp_tendsto_seq_of_dominated (g := gu) hGu (memLp_complex hul)
    (ae_ouMeasure_of_pos fun x hx => (Complex.continuous_ofReal.tendsto _).comp (hlimu x hx))
    (fun n => ae_ouMeasure_of_pos fun x hx => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hbu n x hx)
    (ae_ouMeasure_of_pos fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hc := hCp0 x hx; have q1 : |Ad β₀| ≤ C := hAd β₀ hb₀; have q3 : |Md β₀| ≤ C := hMd β₀ hb₀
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
    (fun n => ae_ouMeasure_of_pos fun x hx => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hbv n x hx)
    (ae_ouMeasure_of_pos fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hc := hCp0 x hx; have q1 : |Ad β₀| ≤ C := hAd β₀ hb₀
      obtain ⟨-, -, e3, -, -, -⟩ := henv x hx β₀ hb₀
      have a1 : |-(x * w' β₀ x) - 2| ≤ Cp x + 2 :=
        (abs_sub _ _).trans (by rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; exact add_le_add e3 le_rfl)
      have b1 : |-Ad β₀ * (-(x * w' β₀ x) - 2)| ≤ C * (Cp x + 2) := by
        rw [abs_mul, abs_neg]; exact mul_le_mul q1 a1 (abs_nonneg _) hC
      have : 0 ≤ Cp x * Cp x * Cp x := by positivity
      have : 0 ≤ Cp x + Cp x * Cp x := by positivity
      show _ ≤ C * (Cp x + 2) + 2 * ((Cp x + Cp x * Cp x) + Cp x * Cp x * Cp x)
      linarith)
    hgv_int
  have hlim_eq : ((memLp_complex hul).toLp _, (memLp_complex hvl).toLp _) =
      coupledOp ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) ⟨_, hD⟩ := by
    rw [hLS]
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
      rw [e6', e7', smul_eq_mul, smul_eq_mul]; push_cast; ring
    · simp only [Prod.snd_sub, Prod.snd_neg, Prod.smul_snd, smul_zero, sub_zero]
      apply Lp.ext
      filter_upwards [(memLp_complex hvl).coeFn_toLp,
        Lp.coeFn_neg ((Ad β₀ : ℂ) • P₀.cnFaV.toH ha0),
        Lp.coeFn_smul (Ad β₀ : ℂ) (P₀.cnFaV.toH ha0),
        (memLp_complex (P₀.cnFaV.memLp0 ha0)).coeFn_toLp] with x e1 e2 e3 e4
      rw [e1, e2, Pi.neg_apply, e3, Pi.smul_apply]
      have e4' : ((P₀.cnFaV.toH ha0 : Lp ℂ 2 (ouMeasure (A β₀))) : ℝ → ℂ) x =
          ((-(x * w' β₀ x) - 2 : ℝ) : ℂ) := e4
      rw [e4', smul_eq_mul]; push_cast; ring
  refine ⟨hq, ?_⟩
  have hT_eq : (fun n => coupledOp ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (q n)) =
      fun n => ((hGu n).toLp _, (hGv n).toLp _) := funext hTq
  change Tendsto (fun n => coupledOp ha0 hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) (q n)) atTop _
  rw [hT_eq, ← hlim_eq]
  exact hTu.prodMk_nhds hTv

/-- Lift arbitrary-sequence `q_n → Ṡ`, `𝓛 q_n → 𝓛 Ṡ` via `dom0Lift ha₀ (R₀ z₀)` and `-dom0Dil ha₀`
to strong `X²` differentiability `HasDerivAt Fa_fn (-dom0Dil ha₀ (dom0OfDom ha₀ Sdot)) β₀`. -/
lemma hasDerivAt_Fa_of_seq_conv {a₀ β₀ δ : ℝ} (hδ : 0 < δ) (ha₀ : 0 < a₀)
    {L₀ : (ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    {R₀ : ℂ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    (HR₀ : IsResolventOn L₀ (nonEig L₀) R₀) {z₀ : ℂ} (hz₀ : z₀ ∈ nonEig L₀)
    {Fa_fn : ℝ → Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)}
    {S_dom : ∀ b, b ∈ ball β₀ δ → (ouDomain ha₀).prod (ouDomain ha₀)}
    {Sdot : (ouDomain ha₀).prod (ouDomain ha₀)}
    (hFa_sub : ∀ b (hb : b ∈ ball β₀ δ),
      Fa_fn b - Fa_fn β₀ = -dom0Dil ha₀ (dom0OfDom ha₀ (S_dom b hb - S_dom β₀ (mem_ball_self hδ))))
    (hseq : ∀ (s : ℕ → ℝ) (_hs : Tendsto s atTop (𝓝 β₀)) (_hsne : ∀ n, s n ≠ β₀)
      (hsb : ∀ n, s n ∈ ball β₀ δ),
      let q : ℕ → (ouDomain ha₀).prod (ouDomain ha₀) := fun n =>
        (((s n - β₀)⁻¹ : ℝ) : ℂ) • (S_dom (s n) (hsb n) - S_dom β₀ (mem_ball_self hδ))
      Tendsto (fun n => (q n : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))) atTop (𝓝 (Sdot : _)) ∧
      Tendsto (fun n => L₀ (q n)) atTop (𝓝 (L₀ Sdot))) :
    HasDerivAt Fa_fn (-dom0Dil ha₀ (dom0OfDom ha₀ Sdot)) β₀ := by
  rw [hasDerivAt_iff_tendsto_slope, Filter.tendsto_iff_seq_tendsto]
  intro s hs
  rw [tendsto_nhdsWithin_iff] at hs
  obtain ⟨hs_lim, hs_ne_ev⟩ := hs
  have hs_ball_ev : ∀ᶠ n in atTop, s n ∈ ball β₀ δ :=
    hs_lim.eventually (isOpen_ball.mem_nhds (mem_ball_self hδ))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hs_ne_ev.and hs_ball_ev)
  let s' : ℕ → ℝ := fun k => s (k + N)
  have hs'_lim : Tendsto s' atTop (𝓝 β₀) := hs_lim.comp (tendsto_add_atTop_nat N)
  have hs'_ne : ∀ k, s' k ≠ β₀ := fun k => (hN (k + N) (Nat.le_add_left N k)).1
  have hs'_ball : ∀ k, s' k ∈ ball β₀ δ := fun k => (hN (k + N) (Nat.le_add_left N k)).2
  obtain ⟨hq, hLq⟩ := hseq s' hs'_lim hs'_ne hs'_ball
  let q : ℕ → (ouDomain ha₀).prod (ouDomain ha₀) := fun k =>
    (((s' k - β₀)⁻¹ : ℝ) : ℂ) • (S_dom (s' k) (hs'_ball k) - S_dom β₀ (mem_ball_self hδ))
  let T_op : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) :=
    (-dom0Dil ha₀).comp (dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀))
  have hRHS : Tendsto (fun k => z₀ • (q k : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) - L₀ (q k))
      atTop (𝓝 (z₀ • (Sdot : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) - L₀ Sdot)) :=
    (hq.const_smul z₀).sub hLq
  have hT_lim : Tendsto (fun k => T_op (z₀ • (q k : _) - L₀ (q k))) atTop
      (𝓝 (T_op (z₀ • (Sdot : _) - L₀ Sdot))) :=
    (T_op.continuous.tendsto _).comp hRHS
  have hT_target : T_op (z₀ • (Sdot : _) - L₀ Sdot) = -dom0Dil ha₀ (dom0OfDom ha₀ Sdot) := by
    change -dom0Dil ha₀ (dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀) (z₀ • (Sdot : _) - L₀ Sdot)) = _
    rw [← dom0OfDom_eq_dom0Lift_res ha₀ HR₀ hz₀ Sdot]
  have hT_k : ∀ k, T_op (z₀ • (q k : _) - L₀ (q k)) = slope Fa_fn β₀ (s' k) := fun k => by
    change -dom0Dil ha₀ (dom0Lift ha₀ (R₀ z₀) (HR₀.mem z₀ hz₀) (z₀ • (q k : _) - L₀ (q k))) = _
    rw [← dom0OfDom_eq_dom0Lift_res ha₀ HR₀ hz₀ (q k)]
    have hq_dom : dom0OfDom ha₀ (q k) =
        (((s' k - β₀)⁻¹ : ℝ) : ℂ) • dom0OfDom ha₀ (S_dom (s' k) (hs'_ball k) - S_dom β₀ (mem_ball_self hδ)) :=
      dom0Incl_injective ha₀ (by rw [dom0Incl_dom0OfDom, map_smul, dom0Incl_dom0OfDom]; rfl)
    rw [hq_dom, (dom0Dil ha₀).map_smul, ← smul_neg, ← hFa_sub (s' k) (hs'_ball k)]
    rw [slope_def_module, ← IsScalarTower.algebraMap_smul ℂ ((s' k - β₀)⁻¹ : ℝ), Complex.coe_algebraMap]
  rw [hT_target] at hT_lim
  have hshift : Tendsto (fun k => slope Fa_fn β₀ (s (k + N))) atTop
      (𝓝 (-dom0Dil ha₀ (dom0OfDom ha₀ Sdot))) :=
    hT_lim.congr hT_k
  exact (tendsto_add_atTop_iff_nat N).mp hshift

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 2800000 in
/-- **Strong `X²` differentiability of `t ↦ F_a(t)` and `P_b`-scaled bounds on `β₀ • Ṡ`, `F_a`, `F₀`, `G`**
for the constructed family (`ColdFamily K K'`). Proved with ZERO second parameter derivatives via
`coupled_param_deriv_seq`, `hasDerivAt_Fa_of_seq_conv`, and `AmpNormal`'s `F0_family`/`Fa_family`/`param_functions`. -/
lemma geompairv4_Fa_deriv_family (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ (C_Sd C_Fa C_F0 C_G : ℝ), 0 ≤ C_Sd ∧ 0 ≤ C_Fa ∧ 0 ≤ C_F0 ∧ 0 ≤ C_G ∧
      ∃ β_Fa : ℝ, ∀ β₀ ≥ β_Fa,
        ∃ (ha₀ : 0 < (mZero K K' β₀ ν).2.2.2.1)
          (hS₀ : SteadyProfile (famA K K' ν β₀) (famMu K K' ν β₀) ν
            (asmF K K' β₀ ν (mZero K K' β₀ ν)) (asmF' K K' β₀ ν (mZero K K' β₀ ν))
            (asmW K K' β₀ ν (mZero K K' β₀ ν)) (asmW' K K' β₀ ν (mZero K K' β₀ ν)))
          (Fa_fn : ℝ → Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)),
          let a₀ := (mZero K K' β₀ ν).2.2.2.1
          let P_b := Pstar a₀
          let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
          let Fa₀ : (ouDomain ha₀).prod (ouDomain ha₀) :=
            ⟨(hS₀.cnFaU.toH ha₀, hS₀.cnFaV.toH ha₀),
              Submodule.mem_prod.mpr ⟨hS₀.cnFaU.mem_ouDomain ha₀, hS₀.cnFaV.mem_ouDomain ha₀⟩⟩
          0 < β₀ ∧ 3 ≤ a₀ ∧ 0 < famMu K K' ν β₀ ∧
          0 ≤ β₀ * deriv (famA K K' ν) β₀ / (2 * a₀) ∧
          β₀ * deriv (famA K K' ν) β₀ / (2 * a₀) ≤ 1 ∧
          |β₀ * (famMu K K' ν β₀ * deriv (famA K K' ν) β₀ / a₀ - deriv (famMu K K' ν) β₀)| ≤
            6 * famMu K K' ν β₀ ∧
          Fa_fn β₀ = (Fa₀ : H₀) ∧
          (∀ b ∈ ball β₀ (β₀ / 2),
            ∃ hSb : SteadyProfile (famA K K' ν b) (famMu K K' ν b) ν
              (asmF K K' b ν (mZero K K' b ν)) (asmF' K K' b ν (mZero K K' b ν))
              (asmW K K' b ν (mZero K K' b ν)) (asmW' K K' b ν (mZero K K' b ν)),
              Fa_fn b = (hSb.cnFaU.toH ha₀, hSb.cnFaV.toH ha₀)) ∧
          ‖(Fa₀ : H₀)‖ ≤ C_Fa * P_b ∧
          ‖((hS₀.cnF.toH ha₀, (0 : Lp ℂ 2 (ouMeasure a₀))) : H₀)‖ ≤ C_F0 * (a₀ + 1) * P_b ∧
          ∀ P : CoupledProfile,
            P.E = profE K K' β₀ ν (mZero K K' β₀ ν) →
            (∀ x, P.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x *
              asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) →
            P.μ = famMu K K' ν β₀ →
            ∃ (hfd : MemLp (fun x => ((deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ : ℝ) :
                ℂ)) 2 (ouMeasure a₀))
              (hwd : MemLp (fun x => ((deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ : ℝ) :
                ℂ)) 2 (ouMeasure a₀))
              (Sdot G : (ouDomain ha₀).prod (ouDomain ha₀)),
              (Sdot : H₀) = (hfd.toLp _, hwd.toLp _) ∧
              (G : H₀) = (β₀ : ℂ) • (Sdot : H₀) +
                ((β₀ * deriv (famA K K' ν) β₀ / (2 * a₀) : ℝ) : ℂ) • (Fa₀ : H₀) ∧
              coupledOp ha₀ hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
                  (P.Rm (ν := ν) (by linarith)) G =
                ((β₀ * (famMu K K' ν β₀ * deriv (famA K K' ν) β₀ / a₀ -
                  deriv (famMu K K' ν) β₀) : ℝ) : ℂ) •
                  (hS₀.cnF.toH ha₀, (0 : Lp ℂ 2 (ouMeasure a₀))) ∧
              HasDerivAt Fa_fn (-dom0Dil ha₀ (dom0OfDom ha₀ Sdot)) β₀ ∧
              ‖(β₀ : ℂ) • (Sdot : H₀)‖ ≤ C_Sd * (a₀ + 1) * P_b ∧
              ‖(G : H₀)‖ ≤ C_G * (a₀ + 1) * P_b := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hμ₀ : (0 : ℝ) < (1 - ν) / 400 := by
    have : 0 < 1 - ν := by linarith
    positivity
  obtain ⟨βS, hSt⟩ := steady_profile_family hF
  obtain ⟨βP, hβP0, hP⟩ := fam_point hF
  obtain ⟨βW, hW⟩ := param_functions hF
  obtain ⟨βf, -, hf'd⟩ := flux_f_param_deriv hF
  obtain ⟨βw, -, hw'd⟩ := flux_w_param_deriv hF
  obtain ⟨CF, hCF0, βF, hFa⟩ := Fa_family hF
  obtain ⟨C₀, hC₀0, β₅, hF0⟩ := F0_family hF
  obtain ⟨βU, hU⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hAf⟩ := asm_facts hF
  obtain ⟨_, _, β_fl, hfl⟩ :=
    fixedlow_resolvent_family hF hν1 hν2 hμ₀ le_rfl (ρ := 1 / 32) (by norm_num) le_rfl
  let M_gw : ℝ := ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x
  have hMgw0 : 0 ≤ M_gw := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 4) (gw_pos 1 x).le
  obtain ⟨C_Sd, hCSd_def⟩ : ∃ x : ℝ, x = C₀ + 650 * Real.sqrt M_gw := ⟨_, rfl⟩
  obtain ⟨C_G, hCG_def⟩ : ∃ x : ℝ, x = C_Sd + CF := ⟨_, rfl⟩
  have hCSd0 : 0 ≤ C_Sd := by rw [hCSd_def]; positivity
  have hCG0 : 0 ≤ C_G := by rw [hCG_def]; positivity
  let βs : ℝ := max (max (max βS βP) (max βW βf)) (max (max βw βF) βU)
  let β_Fa : ℝ := max (2 * βs + 2) (max (max β₅ βZ) (max βA β_fl))
  refine ⟨C_Sd, CF, C₀, C_G, hCSd0, hCF0, hC₀0, hCG0, β_Fa, fun β₀ hβ₀ => ?_⟩
  have hβs2 : 2 * βs + 2 ≤ β₀ := (le_max_left _ _).trans hβ₀
  have hβ_rest : max (max β₅ βZ) (max βA β_fl) ≤ β₀ := (le_max_right _ _).trans hβ₀
  have hβ₅ : β₅ ≤ β₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hβ_rest)
  have hβZ : βZ ≤ β₀ := (le_max_right _ _).trans ((le_max_left _ _).trans hβ_rest)
  have hβA : βA ≤ β₀ := (le_max_left _ _).trans ((le_max_right _ _).trans hβ_rest)
  have hβ_fl : β_fl ≤ β₀ := (le_max_right _ _).trans ((le_max_right _ _).trans hβ_rest)
  have hβs_P : βP ≤ βs := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hβ₀0 : 0 < β₀ := by linarith only [hβP0, hβs_P, hβs2]
  have hδ : 0 < β₀ / 2 := by positivity
  have hball : ∀ b ∈ ball β₀ (β₀ / 2), βs ≤ b ∧ β₀ / 2 ≤ b ∧ b ≤ 2 * β₀ := by
    intro b hb; rw [mem_ball, Real.dist_eq, abs_lt] at hb
    refine ⟨by linarith, by linarith, by linarith⟩
  have hge : ∀ b, βs ≤ b → βS ≤ b ∧ βP ≤ b ∧ βW ≤ b ∧ βF ≤ b ∧ βU ≤ b := fun b hb => by
    have h1 : max (max βS βP) (max βW βf) ≤ b := (le_max_left _ _).trans hb
    have h2 : max (max βw βF) βU ≤ b := (le_max_right _ _).trans hb
    exact ⟨(le_max_left _ _).trans ((le_max_left _ _).trans h1),
      (le_max_right _ _).trans ((le_max_left _ _).trans h1),
      (le_max_left _ _).trans ((le_max_right _ _).trans h1),
      (le_max_right _ _).trans ((le_max_left _ _).trans h2),
      (le_max_right _ _).trans h2⟩
  have hβ₀s : βs ≤ β₀ := by linarith
  have hβf : βf ≤ β₀ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hβ₀s
  have hβw : βw ≤ β₀ := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ₀s
  obtain ⟨hgS, hgP, hgW, hgF, hgU⟩ := hge β₀ hβ₀s
  have hS₀ := hSt β₀ hgS ν hνI
  obtain ⟨ha5, ha3, hAd₀, hAl, hAu, hMd₀, hMb, hM0, hM6, _, _, _, _, _, _, _, _, _, _⟩ :=
    hP β₀ hgP ν hνI
  have ha₀ : 0 < famA K K' ν β₀ := by linarith
  have ha3' : 3 ≤ famA K K' ν β₀ := by linarith
  have ha1 : 1 ≤ famA K K' ν β₀ := by linarith
  obtain ⟨hy, hy0⟩ := hZ β₀ hβZ ν hνI
  have FA := hAf β₀ hβA ν hνI _ hy hy0
  have hP1 : 1 ≤ Pstar (famA K K' ν β₀) := by
    show 1 ≤ Pstar (mZero K K' β₀ ν).2.2.2.1; linarith [FA.hPb]
  -- Define `Fa_fn` on `ℝ` via `Classical.propDecidable` on `ball β₀ (β₀ / 2)`
  classical
  let Fa₀_vec : Lp ℂ 2 (ouMeasure (famA K K' ν β₀)) ×
      Lp ℂ 2 (ouMeasure (famA K K' ν β₀)) :=
    (hS₀.cnFaU.toH ha₀, hS₀.cnFaV.toH ha₀)
  let Fa_fn : ℝ → Lp ℂ 2 (ouMeasure (famA K K' ν β₀)) ×
      Lp ℂ 2 (ouMeasure (famA K K' ν β₀)) :=
    fun b => if hb : b ∈ ball β₀ (β₀ / 2) then
      let hSb := hSt b (hge b (hball b hb).1).1 ν hνI
      (hSb.cnFaU.toH ha₀, hSb.cnFaV.toH ha₀)
    else Fa₀_vec
  have hFa_at : Fa_fn β₀ = Fa₀_vec := by
    have hβ₀_mem : β₀ ∈ ball β₀ (β₀ / 2) := mem_ball_self hδ
    dsimp only [Fa_fn]
    split_ifs
    rfl
  have hFa_ball : ∀ b ∈ ball β₀ (β₀ / 2),
      ∃ hSb : SteadyProfile (famA K K' ν b) (famMu K K' ν b) ν
        (asmF K K' b ν (mZero K K' b ν)) (asmF' K K' b ν (mZero K K' b ν))
        (asmW K K' b ν (mZero K K' b ν)) (asmW' K K' b ν (mZero K K' b ν)),
        Fa_fn b = (hSb.cnFaU.toH ha₀, hSb.cnFaV.toH ha₀) := fun b hb =>
    ⟨hSt b (hge b (hball b hb).1).1 ν hνI, by
      dsimp only [Fa_fn]
      split_ifs
      rfl⟩
  -- Coefficient bounds `0 ≤ β₀ ȧ / (2 a₀) ≤ 1` and `|γ| ≤ 6 μ`
  have hc0 : 0 ≤ β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) :=
    div_nonneg (by linarith) (by positivity)
  have hc1 : β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hγ_bd : |β₀ * (famMu K K' ν β₀ * deriv (famA K K' ν) β₀ / famA K K' ν β₀ -
      deriv (famMu K K' ν) β₀)| ≤ 6 * famMu K K' ν β₀ := by
    have e : β₀ * (famMu K K' ν β₀ * deriv (famA K K' ν) β₀ / famA K K' ν β₀ -
        deriv (famMu K K' ν) β₀) =
        famMu K K' ν β₀ * (β₀ * deriv (famA K K' ν) β₀) / famA K K' ν β₀ -
          β₀ * deriv (famMu K K' ν) β₀ := by field_simp [ha₀.ne']
    rw [e]
    have h1 : famMu K K' ν β₀ * (β₀ * deriv (famA K K' ν) β₀) / famA K K' ν β₀ ≤
        famMu K K' ν β₀ := by rw [div_le_iff₀ ha₀]; nlinarith
    have h2 : 0 ≤ famMu K K' ν β₀ * (β₀ * deriv (famA K K' ν) β₀) / famA K K' ν β₀ :=
      div_nonneg (by nlinarith) ha₀.le
    have h3 := abs_sub (famMu K K' ν β₀ * (β₀ * deriv (famA K K' ν) β₀) / famA K K' ν β₀)
      (β₀ * deriv (famMu K K' ν) β₀)
    rw [abs_of_nonneg h2] at h3; linarith
  -- `‖Fa₀‖ ≤ CF * P_b` and `‖F₀‖ ≤ C₀ * (a₀ + 1) * P_b`
  obtain ⟨-, hFi, hFb⟩ := hFa β₀ hgF ν hνI
  have hFi' : IntegrableOn (fun x => ((x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x) ^ 2 +
      (x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x + 2) ^ 2) * gw (famA K K' ν β₀) x) (Ioi 0) := hFi
  have hFb' : Real.sqrt (∫ x in Ioi 0, ((x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x) ^ 2 +
      (x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x + 2) ^ 2) * gw (famA K K' ν β₀) x) ≤
      CF * Pstar (famA K K' ν β₀) := hFb
  have hFa_norm : ‖Fa₀_vec‖ ≤ CF * Pstar (famA K K' ν β₀) := by
    refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
    · rw [toH_norm_eq ha₀ hS₀.cnFaU]
      refine (Real.sqrt_le_sqrt (integral_mono_of_nonneg
        (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (gw_pos _ x).le) hFi'
        (ae_of_all _ fun x => mul_le_mul_of_nonneg_right
          (by nlinarith [sq_nonneg (x * asmW' K K' β₀ ν (mZero K K' β₀ ν) x + 2)])
          (gw_pos _ x).le))).trans hFb'
    · rw [toH_norm_eq ha₀ hS₀.cnFaV]
      refine (Real.sqrt_le_sqrt (integral_mono_of_nonneg
        (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (gw_pos _ x).le) hFi'
        (ae_of_all _ fun x => mul_le_mul_of_nonneg_right
          (by nlinarith [sq_nonneg (x * asmF' K K' β₀ ν (mZero K K' β₀ ν) x)])
          (gw_pos _ x).le))).trans hFb'
  obtain ⟨-, -, hF0b⟩ := hF0 β₀ hβ₅ ν hνI
  have hF0b' : Real.sqrt (∫ x in Ioi 0, asmF K K' β₀ ν (mZero K K' β₀ ν) x ^ 2 *
        gw (famA K K' ν β₀) x) +
      Real.sqrt (∫ x in Ioi 0, (β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
        gw (famA K K' ν β₀) x) ≤
      C₀ * (1 + famA K K' ν β₀) * Pstar (famA K K' ν β₀) := hF0b
  have hF0_norm : ‖((hS₀.cnF.toH ha₀, (0 : Lp ℂ 2 (ouMeasure (famA K K' ν β₀)))) :
      Lp ℂ 2 (ouMeasure (famA K K' ν β₀)) × Lp ℂ 2 (ouMeasure (famA K K' ν β₀)))‖ ≤
      C₀ * (famA K K' ν β₀ + 1) * Pstar (famA K K' ν β₀) := by
    refine norm_prod_le_iff.mpr ⟨?_, by rw [norm_zero]; positivity⟩
    rw [toH_norm_eq ha₀ hS₀.cnF]
    have hnn := Real.sqrt_nonneg (∫ x in Ioi 0,
      (β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀) ^ 2 * gw (famA K K' ν β₀) x)
    have hcomm : C₀ * (1 + famA K K' ν β₀) * Pstar (famA K K' ν β₀) =
        C₀ * (famA K K' ν β₀ + 1) * Pstar (famA K K' ν β₀) := by ring
    linarith only [hF0b', hnn, hcomm]
  -- Fixed-low resolvent sphere check at `z₀ = (1/32 * a₀ : ℂ)`
  obtain ⟨_, P_fl, _, _, R_fl, _, hPE_fl, hPμ_fl, _, hPF_fl, _, _, HR_fl, _, _, hS_fl, _⟩ :=
    hfl β₀ hβ_fl
  refine ⟨ha₀, hS₀, Fa_fn, hβ₀0, ha3', hM0, hc0, hc1, hγ_bd, hFa_at, hFa_ball,
    hFa_norm, hF0_norm, fun P hPE hPF hPμ => ?_⟩
  have hPE' : ∀ x, 0 < x → P.E x = Real.exp (asmW K K' β₀ ν (mZero K K' β₀ ν) x) := fun x hx => by
    rw [hPE]; unfold profE; rw [max_eq_left hx.le]
  have hPF' : ∀ x, 0 < x → P.F x = Real.exp (asmW K K' β₀ ν (mZero K K' β₀ ν) x) *
      asmF K K' β₀ ν (mZero K K' β₀ ν) x := fun x hx => by
    rw [hPF]; unfold profE; rw [max_eq_left hx.le]
  -- Opaque uniform polynomial envelope on `ball β₀ (β₀ / 2)` (instant kernel `whnf`!)
  obtain ⟨Amax, hAmax⟩ : ∃ x : ℝ, x = 3 * Real.log (2 * β₀) := ⟨_, rfl⟩
  obtain ⟨Pmax, hPmax⟩ : ∃ x : ℝ, x = 4 * Amax * Real.exp Amax := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ x : ℝ, x = 9 / 4 + Pmax := ⟨_, rfl⟩
  obtain ⟨-, -, KE, hEK, -⟩ := hU β₀ hgU ν hνI
  have hAm0 : 0 ≤ Amax := by
    rw [hAmax]
    have : 1 ≤ 2 * β₀ := by linarith only [hβP0, hβs_P, hβs2]
    have := Real.log_nonneg this; positivity
  have hPm0 : 0 ≤ Pmax := by rw [hPmax]; positivity
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have hC0 := innerC0_bounds
  obtain ⟨C, hCdef⟩ : ∃ x : ℝ, x = (Pmax + 4) + 30 * Pmax + (30 * Pmax + 2) +
      20000 * Q * (Pmax + 4) / β₀ + 400 * Q / β₀ +
      ν * (20400 * Q * Real.exp (2 * Amax) * (Pmax + 4)) / β₀ + |KE| +
      22 / (5 * β₀) + 10 ^ 6 * Amax ^ 6 / β₀ := ⟨_, rfl⟩
  have ht1 : 0 ≤ Pmax + 4 := by positivity
  have ht2 : 0 ≤ 30 * Pmax := by positivity
  have ht3 : 0 ≤ 30 * Pmax + 2 := by positivity
  have ht4 : 0 ≤ 20000 * Q * (Pmax + 4) / β₀ := by positivity
  have ht5 : 0 ≤ 400 * Q / β₀ := by positivity
  have ht6 : 0 ≤ ν * (20400 * Q * Real.exp (2 * Amax) * (Pmax + 4)) / β₀ := by positivity
  have ht7 : 0 ≤ |KE| := by positivity
  have ht8 : 0 ≤ 22 / (5 * β₀) := by positivity
  have ht9 : 0 ≤ 10 ^ 6 * Amax ^ 6 / β₀ := by positivity
  have hCnn : 0 ≤ C := by linarith only [hCdef, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9]
  have hC_ge_P4 : Pmax + 4 ≤ C := by linarith only [hCdef, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9]
  have hC_ge_30P : 30 * Pmax ≤ C := by linarith only [hCdef, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9]
  have hC_ge_30P2 : 30 * Pmax + 2 ≤ C := by linarith only [hCdef, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9]
  have hC_ge_df : 20000 * Q * (Pmax + 4) / β₀ ≤ C := by linarith only [hCdef, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9]
  have hC_ge_dw : 400 * Q / β₀ ≤ C := by linarith only [hCdef, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9]
  have hC_ge_dr : ν * (20400 * Q * Real.exp (2 * Amax) * (Pmax + 4)) / β₀ ≤ C := by
    linarith only [hCdef, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9]
  have hC_ge_KE : |KE| ≤ C := by linarith only [hCdef, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9]
  have hC_ge_da : 22 / (5 * β₀) ≤ C := by linarith only [hCdef, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9]
  have hC_ge_dm : 10 ^ 6 * Amax ^ 6 / β₀ ≤ C := by linarith only [hCdef, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9]
  have hfacts : ∀ b ∈ ball β₀ (β₀ / 2), ∀ x, 0 < x →
      famA K K' ν b ≤ Amax ∧ 0 ≤ famA K K' ν b ∧ Pstar (famA K K' ν b) ≤ Pmax ∧
      1 + |innerC0 + Pstar (famA K K' ν b) * (x - 1)| ≤ Q * (1 + x) := by
    intro b hb x hx
    obtain ⟨hbs, hb2, hb2'⟩ := hball b hb
    obtain ⟨-, hgPb, -, -, -⟩ := hge b hbs
    obtain ⟨ha5b, ha3b, -, -, -, -, -, -, -, -, -, -, -, hPs0b, hPsb, -, -, -, -⟩ :=
      hP b hgPb ν hνI
    have hb0 : 0 < b := by linarith only [hb2, hβ₀0]
    have hlog : Real.log b ≤ Real.log (2 * β₀) := Real.log_le_log hb0 hb2'
    have hA : famA K K' ν b ≤ Amax := by rw [hAmax]; linarith only [ha3b, hlog]
    have hA0 : 0 ≤ famA K K' ν b := by linarith only [ha5b]
    have hPb : Pstar (famA K K' ν b) ≤ Pmax := by
      rw [hPmax]; exact hPsb.trans (four_a_exp_mono hA0 hA)
    refine ⟨hA, hA0, hPb, ?_⟩
    have hx1 : |x - 1| ≤ 1 + x := by rw [abs_le]; constructor <;> linarith only [hx]
    have hc : |innerC0| ≤ 5 / 4 := by rw [abs_le]; constructor <;> linarith only [hC0.1, hC0.2]
    have h1 : |innerC0 + Pstar (famA K K' ν b) * (x - 1)| ≤ 5 / 4 + Pmax * (1 + x) :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos hPs0b]
        exact add_le_add hc (mul_le_mul hPb hx1 (abs_nonneg _) hPm0))
    rw [hQ]; nlinarith only [h1, hx]
  have henv : ∀ x, 0 < x → ∀ b ∈ ball β₀ (β₀ / 2),
      |asmF K K' b ν (mZero K K' b ν) x| ≤ C * (1 + x) ^ 2 ∧
      |x * asmF' K K' b ν (mZero K K' b ν) x| ≤ C * (1 + x) ^ 2 ∧
      |x * asmW' K K' b ν (mZero K K' b ν) x| ≤ C * (1 + x) ^ 2 ∧
      |deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) b| ≤ C * (1 + x) ^ 2 ∧
      |deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) b| ≤ C * (1 + x) ^ 2 ∧
      |ν * deriv (fun β => profR K K' ν β x) b| ≤ C * (1 + x) ^ 2 := by
    intro x hx b hb
    obtain ⟨hbs, hb2, -⟩ := hball b hb
    obtain ⟨-, hgPb, hgWb, hgFb, -⟩ := hge b hbs
    obtain ⟨hA, hA0, hPb, hζ⟩ := hfacts b hb x hx
    obtain ⟨-, -, -, -, -, -, -, -, -, hRb, hFdb, hFbb, hRbb, hPs0b, hPsb, -, -, -, -⟩ :=
      hP b hgPb ν hνI
    obtain ⟨hpt, -, -⟩ := hFa b hgFb ν hνI
    obtain ⟨wd', _, _, hwd', -, -, hbw, -, -⟩ := hW b hgWb ν hνI x hx.le
    have hx1 : (1 : ℝ) ≤ 1 + x := by linarith only [hx]
    have hx2 : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [hx]
    have h4e : 4 * famA K K' ν b * Real.exp (famA K K' ν b) ≤ Pmax := by
      rw [hPmax]; exact four_a_exp_mono hA0 hA
    obtain ⟨hf0, hfle⟩ := hFbb x hx.le
    have hfle' : profF K K' ν b x ≤ (Pmax + 4) * (1 + x) := by nlinarith only [hfle, h4e, hx, hPm0]
    obtain ⟨hr0, hrle⟩ := hRbb x hx.le
    have hrle' : profR K K' ν b x ≤ Real.exp (2 * Amax) * ((Pmax + 4) * (1 + x)) :=
      hrle.trans (mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hA]))
        (by nlinarith only [h4e, hx, hPm0]) (by positivity) (by positivity))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show |profF K K' ν b x| ≤ C * (1 + x) ^ 2
      rw [abs_of_pos hf0]
      exact (hfle'.trans (mul_le_mul_of_nonneg_left hx2 (by positivity))).trans
        (mul_le_mul_of_nonneg_right hC_ge_P4 (sq_nonneg _))
    · calc |x * asmF' K K' b ν (mZero K K' b ν) x| ≤ 30 * Pstar (famA K K' ν b) * (1 + x) :=
            (hpt x hx.le).1
        _ ≤ 30 * Pmax * (1 + x) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hPb (by norm_num)) hx2 (by linarith only [hx]) (by positivity)
        _ ≤ C * (1 + x) ^ 2 := mul_le_mul_of_nonneg_right hC_ge_30P (sq_nonneg _)
    · have h1 : |x * asmW' K K' b ν (mZero K K' b ν) x + 2| ≤
          30 * Pstar (famA K K' ν b) * (1 + x) := (hpt x hx.le).2
      have h2 : |x * asmW' K K' b ν (mZero K K' b ν) x| ≤
          |x * asmW' K K' b ν (mZero K K' b ν) x + 2| + 2 := by
        have := abs_sub (x * asmW' K K' b ν (mZero K K' b ν) x + 2) 2
        rw [add_sub_cancel_right, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this; exact this
      have h3 : 30 * Pstar (famA K K' ν b) * (1 + x) ≤ 30 * Pmax * (1 + x) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPb (by norm_num)) hx2 (by linarith only [hx]) (by positivity)
      calc |x * asmW' K K' b ν (mZero K K' b ν) x| ≤ 30 * Pmax * (1 + x) ^ 2 + 2 := by linarith only [h1, h2, h3]
        _ ≤ (30 * Pmax + 2) * (1 + x) ^ 2 := by nlinarith only [hx1, hx2]
        _ ≤ C * (1 + x) ^ 2 := mul_le_mul_of_nonneg_right hC_ge_30P2 (sq_nonneg _)
    · have h1 := abs_le_of_mul_le' hβ₀0 hb2 (hFdb x hx.le).2
      have h2 : 10000 * (1 + |innerC0 + Pstar (famA K K' ν b) * (x - 1)|) * profF K K' ν b x ≤
          10000 * (Q * (1 + x)) * ((Pmax + 4) * (1 + x)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hζ (by norm_num)) hfle' hf0.le (by positivity)
      calc |deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) b| ≤
            2 * (10000 * (Q * (1 + x)) * ((Pmax + 4) * (1 + x))) / β₀ :=
              h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hβ₀0.le)
        _ = 20000 * Q * (Pmax + 4) / β₀ * (1 + x) ^ 2 := by ring
        _ ≤ C * (1 + x) ^ 2 := mul_le_mul_of_nonneg_right hC_ge_df (sq_nonneg _)
    · rw [hwd'.deriv]
      have hmx : max 0 (-(innerC0 + Pstar (famA K K' ν b) * (x - 1))) ≤
          |innerC0 + Pstar (famA K K' ν b) * (x - 1)| :=
        max_le (abs_nonneg _) (by linarith only [neg_abs_le (innerC0 + Pstar (famA K K' ν b) * (x - 1))])
      have hbw0 : |b * wd'| ≤ 200 * (1 + max 0 (-(innerC0 + Pstar (famA K K' ν b) * (x - 1)))) := hbw
      have hbw' : |b * wd'| ≤ 200 * (Q * (1 + x)) := hbw0.trans (by linarith only [hmx, hζ])
      have h1 := abs_le_of_mul_le' hβ₀0 hb2 hbw'
      calc |wd'| ≤ 2 * (200 * (Q * (1 + x))) / β₀ := h1
        _ = 400 * Q / β₀ * (1 + x) := by ring
        _ ≤ 400 * Q / β₀ * (1 + x) ^ 2 := mul_le_mul_of_nonneg_left hx2 (by positivity)
        _ ≤ C * (1 + x) ^ 2 := mul_le_mul_of_nonneg_right hC_ge_dw (sq_nonneg _)
    · have h1 := abs_le_of_mul_le' hβ₀0 hb2 (hRb x hx.le).2
      have h2 : 10200 * (1 + |innerC0 + Pstar (famA K K' ν b) * (x - 1)|) * profR K K' ν b x ≤
          10200 * (Q * (1 + x)) * (Real.exp (2 * Amax) * ((Pmax + 4) * (1 + x))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hζ (by norm_num)) hrle' hr0 (by positivity)
      rw [abs_mul, abs_of_pos hν0]
      calc ν * |deriv (fun β => profR K K' ν β x) b| ≤
            ν * (2 * (10200 * (Q * (1 + x)) * (Real.exp (2 * Amax) * ((Pmax + 4) * (1 + x)))) / β₀) :=
              mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2 (by norm_num)) hβ₀0.le)) hν0.le
        _ = ν * (20400 * Q * Real.exp (2 * Amax) * (Pmax + 4)) / β₀ * (1 + x) ^ 2 := by ring
        _ ≤ C * (1 + x) ^ 2 := mul_le_mul_of_nonneg_right hC_ge_dr (sq_nonneg _)
  have hAd_ball : ∀ b ∈ ball β₀ (β₀ / 2), |deriv (famA K K' ν) b| ≤ C := fun b hb => by
    obtain ⟨-, -, -, hl, hu, -⟩ := hP b (hge b (hball b hb).1).2.1 ν hνI
    obtain ⟨-, hb2, -⟩ := hball b hb
    have hb0 : 0 < b := by linarith only [hb2, hβ₀0]
    have hd0 : 0 < deriv (famA K K' ν) b := by
      by_contra h; rw [not_lt] at h; nlinarith only [h, hl, hb0]
    rw [abs_of_pos hd0]
    have h1 : deriv (famA K K' ν) b ≤ 22 / (5 * β₀) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hu, hb2, hd0]
    exact h1.trans hC_ge_da
  have hMd_ball : ∀ b ∈ ball β₀ (β₀ / 2), |deriv (famMu K K' ν) b| ≤ C := fun b hb => by
    obtain ⟨-, _, -, -, -, -, hMbb, _, hM6b, -⟩ := hP b (hge b (hball b hb).1).2.1 ν hνI
    obtain ⟨-, hb2, -⟩ := hball b hb
    obtain ⟨hA, hA0, -, -⟩ := hfacts b hb 1 one_pos
    have h1 := abs_le_of_mul_le' hβ₀0 hb2 hMbb
    have h2 : famMu K K' ν b ≤ 10 ^ 5 * Amax ^ 6 :=
      hM6b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA0 hA 6) (by norm_num))
    have h3 : 2 * (5 * famMu K K' ν b) / β₀ ≤ 10 ^ 6 * Amax ^ 6 / β₀ := by
      rw [div_le_div_iff_of_pos_right hβ₀0]; linarith only [h2]
    exact (h1.trans h3).trans hC_ge_dm
  have hE0_bd : ∀ x, 0 < x → Real.exp (asmW K K' β₀ ν (mZero K K' β₀ ν) x) ≤ C * (1 + x) ^ 2 := fun x hx => by
    have h := hEK x; unfold profE at h; rw [max_eq_left hx.le] at h
    have hx2 : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith only [hx])
    exact ((h.trans (le_abs_self _)).trans hC_ge_KE).trans (le_mul_of_one_le_right hCnn hx2)
  have hA_d : ∀ b ∈ ball β₀ (β₀ / 2), HasDerivAt (famA K K' ν) (deriv (famA K K' ν) b) b := fun b hb =>
    (hP b (hge b (hball b hb).1).2.1 ν hνI).2.2.1
  have hM_d : ∀ b ∈ ball β₀ (β₀ / 2), HasDerivAt (famMu K K' ν) (deriv (famMu K K' ν) b) b := fun b hb =>
    (hP b (hge b (hball b hb).1).2.1 ν hνI).2.2.2.2.2.1
  have hf_d : ∀ x, 0 < x → ∀ b ∈ ball β₀ (β₀ / 2),
      HasDerivAt (fun β => asmF K K' β ν (mZero K K' β ν) x)
        (deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) b) b := fun x hx b hb =>
    ((hP b (hge b (hball b hb).1).2.1 ν hνI).2.2.2.2.2.2.2.2.2.2.1 x hx.le).1
  have hw_d : ∀ x, 0 < x → ∀ b ∈ ball β₀ (β₀ / 2),
      HasDerivAt (fun β => asmW K K' β ν (mZero K K' β ν) x)
        (deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) b) b := fun x hx b hb => by
    obtain ⟨_, _, _, hwd', _⟩ := hW b (hge b (hball b hb).1).2.2.1 ν hνI x hx.le
    exact hwd'.differentiableAt.hasDerivAt
  have hr_d : ∀ x, 0 < x → ∀ b ∈ ball β₀ (β₀ / 2),
      HasDerivAt (fun β => Real.exp (asmW K K' β ν (mZero K K' β ν) x) *
        asmF K K' β ν (mZero K K' β ν) x) (ν * deriv (fun β => profR K K' ν β x) b) b := fun x hx b hb => by
    have hR' := ((hP b (hge b (hball b hb).1).2.1 ν hνI).2.2.2.2.2.2.2.2.2.1 x hx.le).1
    refine (hR'.const_mul ν).congr_of_eventuallyEq (Eventually.of_forall fun β => ?_)
    show Real.exp (asmW K K' β ν (mZero K K' β ν) x) * asmF K K' β ν (mZero K K' β ν) x =
      ν * (1 / ν * Real.exp (asmW K K' β ν (mZero K K' β ν) x) * asmF K K' β ν (mZero K K' β ν) x)
    field_simp [hν0.ne']
  -- Domain membership & operator identity for `Sdot` via `coupled_param_deriv`
  obtain ⟨hfd, hwd, hD, hLSdot⟩ := coupled_param_deriv hν1 hν2.le hν0 (A := famA K K' ν)
    (M := famMu K K' ν) (f := fun β => asmF K K' β ν (mZero K K' β ν))
    (f' := fun β => asmF' K K' β ν (mZero K K' β ν))
    (w := fun β => asmW K K' β ν (mZero K K' β ν))
    (w' := fun β => asmW' K K' β ν (mZero K K' β ν)) hδ ha₀
    (fun b hb => hSt b (hge b (hball b hb).1).1 ν hνI) P hPμ hPE' hPF'
    hA_d hM_d hf_d hw_d
    (fun x hx => (hf'd β₀ hβf ν hνI x hx.le).continuousAt)
    (fun x hx => (hw'd β₀ hβw ν hνI x hx.le).continuousAt)
    hr_d hCnn hAd_ball hMd_ball hE0_bd henv
  let Sdot : (ouDomain ha₀).prod (ouDomain ha₀) := ⟨(hfd.toLp _, hwd.toLp _), hD⟩
  let Fa₀ : (ouDomain ha₀).prod (ouDomain ha₀) :=
    ⟨(hS₀.cnFaU.toH ha₀, hS₀.cnFaV.toH ha₀),
      Submodule.mem_prod.mpr ⟨hS₀.cnFaU.mem_ouDomain ha₀, hS₀.cnFaV.mem_ouDomain ha₀⟩⟩
  let G : (ouDomain ha₀).prod (ouDomain ha₀) :=
    (β₀ : ℂ) • Sdot + ((β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) : ℝ) : ℂ) • Fa₀
  have hLFa := coupledOp_Fa ha₀ hν1 hν2.le hν0 hS₀ P hPμ hPE' hPF'
  have hLG : coupledOp ha₀ hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) G =
      ((β₀ * (famMu K K' ν β₀ * deriv (famA K K' ν) β₀ / famA K K' ν β₀ -
        deriv (famMu K K' ν) β₀) : ℝ) : ℂ) •
        (hS₀.cnF.toH ha₀, (0 : Lp ℂ 2 (ouMeasure (famA K K' ν β₀)))) := by
    let L := coupledLin ha₀ hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)
    have hA0C : (famA K K' ν β₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₀.ne'
    have hid := family_G_identity L (Sd := Sdot) (Fa := Fa₀) (F0 := (hS₀.cnF.toH ha₀, 0))
      (A := (famA K K' ν β₀ : ℂ)) (M := (famMu K K' ν β₀ : ℂ))
      (Ad := ((deriv (famA K K' ν) β₀ : ℝ) : ℂ)) (Md := ((deriv (famMu K K' ν) β₀ : ℝ) : ℂ))
      (β₀ := (β₀ : ℂ)) (c := ((β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) : ℝ) : ℂ))
      (by push_cast; field_simp [hA0C]) hLSdot hLFa
    show L G = _
    rw [show G = (β₀ : ℂ) • Sdot +
      ((β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) : ℝ) : ℂ) • Fa₀ from rfl, hid]
    congr 1; push_cast; field_simp [hA0C]
  -- Align fixed-low resolvent to `P` so `z₀ = (1 / 32 * a₀ : ℂ) ∈ nonEig L_P`
  have hL_fl : coupledLin ha₀ hν1 hν2.le P_fl.Vm P_fl.Bm (P_fl.Cm hν0) (P_fl.Rm hν0) =
      coupledLin ha₀ hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) :=
    LinearMap.ext fun U =>
      CentralSp.coupledOp_eq_of_eq_EFmu ha₀ hν1 hν2.le (hPE_fl.trans hPE.symm)
        (fun x => (hPF_fl x).trans (hPF x).symm) (hPμ_fl.trans hPμ.symm) U
  have HR_P : IsResolventOn (coupledLin ha₀ hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0))
      (nonEig (coupledLin ha₀ hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0))) R_fl :=
    hL_fl ▸ HR_fl
  let z₀ : ℂ := ((1 / 32 * famA K K' ν β₀ : ℝ) : ℂ)
  have hz₀ : z₀ ∈ nonEig (coupledLin ha₀ hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)) := by
    rw [← hL_fl]
    apply hS_fl
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rfl
  -- Strong `X²` derivative `HasDerivAt Fa_fn (-dom0Dil ha₀ (dom0OfDom ha₀ Sdot)) β₀`
  let S_dom : ∀ b, b ∈ ball β₀ (β₀ / 2) → (ouDomain ha₀).prod (ouDomain ha₀) := fun b hb =>
    let hSb := hSt b (hge b (hball b hb).1).1 ν hνI
    ⟨(hSb.cnF.toH ha₀, hSb.cnW.toH ha₀),
      Submodule.mem_prod.mpr ⟨hSb.cnF.mem_ouDomain ha₀, hSb.cnW.mem_ouDomain ha₀⟩⟩
  have hFa_hd : HasDerivAt Fa_fn (-dom0Dil ha₀ (dom0OfDom ha₀ Sdot)) β₀ :=
    hasDerivAt_Fa_of_seq_conv hδ ha₀ HR_P hz₀ (S_dom := S_dom) (Sdot := Sdot)
      (fun b hb => by
        have hβ₀_mem : β₀ ∈ ball β₀ (β₀ / 2) := mem_ball_self hδ
        dsimp only [Fa_fn]
        split_ifs
        exact Fa_sub_eq_neg_dom0Dil ha₀ (hSt b (hge b (hball b hb).1).1 ν hνI)
          (hSt β₀ (hge β₀ (hball β₀ hβ₀_mem).1).1 ν hνI))
      (fun s hs hsne hsb =>
        coupled_param_deriv_seq hν1 hν2.le hν0 hδ ha₀
          (fun b hb => hSt b (hge b (hball b hb).1).1 ν hνI) P hPμ hPE' hPF'
          hA_d hM_d hf_d hw_d
          (fun x hx => (hf'd β₀ hβf ν hνI x hx.le).continuousAt)
          (fun x hx => (hw'd β₀ hβw ν hνI x hx.le).continuousAt)
          hr_d hCnn hAd_ball hMd_ball hE0_bd henv hLSdot hs hsne hsb)
  -- Sharp `P_b`-scaled bounds for `β₀ • Sdot` and `G` (`AmpNormal.lean` lines 305–365)
  have hn1 : β₀ * ‖hfd.toLp _‖ ≤ C₀ * (1 + famA K K' ν β₀) * Pstar (famA K K' ν β₀) := by
    rw [norm_toLp_real_gw hfd]
    have e : ∫ x in Ioi 0, (β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
        gw (famA K K' ν β₀) x = β₀ ^ 2 * ∫ x in Ioi 0,
        deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ ^ 2 * gw (famA K K' ν β₀) x := by
      rw [← MeasureTheory.integral_const_mul]; congr 1; funext x; ring
    have e2 : β₀ * Real.sqrt (∫ x in Ioi 0,
        deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀ ^ 2 * gw (famA K K' ν β₀) x) =
        Real.sqrt (∫ x in Ioi 0, (β₀ * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
          gw (famA K K' ν β₀) x) := by
      rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hβ₀0.le]
    rw [e2]
    have hnn := Real.sqrt_nonneg (∫ x in Ioi 0,
      asmF K K' β₀ ν (mZero K K' β₀ ν) x ^ 2 * gw (famA K K' ν β₀) x)
    linarith only [hF0b', hnn]
  have hwpt : ∀ x, 0 < x → |β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀| ≤
      200 * (9 / 4 + Pstar (famA K K' ν β₀)) := fun x hx => by
    obtain ⟨wd, -, -, hwd', -, -, hbw, -, -⟩ := hW β₀ hgW ν hνI x hx.le
    rw [hwd'.deriv]
    have hbw0 : |β₀ * wd| ≤
        200 * (1 + max 0 (-(innerC0 + Pstar (famA K K' ν β₀) * (x - 1)))) := hbw
    have h1 : max 0 (-(innerC0 + Pstar (famA K K' ν β₀) * (x - 1))) ≤
        5 / 4 + Pstar (famA K K' ν β₀) :=
      max_le (by linarith only [hP1]) (by nlinarith only [hC0.1, hP1, hx])
    linarith only [hbw0, h1]
  have hn2 : β₀ * ‖hwd.toLp _‖ ≤ 200 * (9 / 4 + Pstar (famA K K' ν β₀)) * Real.sqrt M_gw := by
    rw [norm_toLp_real_gw hwd]
    have e : β₀ * Real.sqrt (∫ x in Ioi 0,
        deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ ^ 2 * gw (famA K K' ν β₀) x) =
        Real.sqrt (∫ x in Ioi 0, (β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
          gw (famA K K' ν β₀) x) := by
      have e1 : ∫ x in Ioi 0, (β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
          gw (famA K K' ν β₀) x = β₀ ^ 2 * ∫ x in Ioi 0,
          deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀ ^ 2 * gw (famA K K' ν β₀) x := by
        rw [← MeasureTheory.integral_const_mul]; congr 1; funext x; ring
      rw [e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hβ₀0.le]
    rw [e]
    have h1 := integral_sq_gw_le_const ha₀ hwpt
    have h2 := integral_gw_le ha1
    have hB : 0 ≤ 200 * (9 / 4 + Pstar (famA K K' ν β₀)) := by linarith
    calc Real.sqrt (∫ x in Ioi 0, (β₀ * deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β₀) ^ 2 *
          gw (famA K K' ν β₀) x)
        ≤ Real.sqrt ((200 * (9 / 4 + Pstar (famA K K' ν β₀))) ^ 2 * M_gw) :=
          Real.sqrt_le_sqrt (h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)))
      _ = 200 * (9 / 4 + Pstar (famA K K' ν β₀)) * Real.sqrt M_gw := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB]
  have hSdot_bd : ‖(β₀ : ℂ) • (Sdot : Lp ℂ 2 (ouMeasure (famA K K' ν β₀)) ×
      Lp ℂ 2 (ouMeasure (famA K K' ν β₀)))‖ ≤
      C_Sd * (famA K K' ν β₀ + 1) * Pstar (famA K K' ν β₀) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ₀0]
    have h2' : 200 * (9 / 4 + Pstar (famA K K' ν β₀)) * Real.sqrt M_gw ≤
        650 * Real.sqrt M_gw * (famA K K' ν β₀ + 1) * Pstar (famA K K' ν β₀) := by
      have hsq : 0 ≤ Real.sqrt M_gw := Real.sqrt_nonneg M_gw
      have h94 : 200 * (9 / 4 + Pstar (famA K K' ν β₀)) ≤ 650 * Pstar (famA K K' ν β₀) := by linarith
      have ha1' : (1 : ℝ) ≤ famA K K' ν β₀ + 1 := by linarith
      calc 200 * (9 / 4 + Pstar (famA K K' ν β₀)) * Real.sqrt M_gw
          ≤ (650 * Pstar (famA K K' ν β₀)) * Real.sqrt M_gw := mul_le_mul_of_nonneg_right h94 hsq
        _ = 650 * Real.sqrt M_gw * 1 * Pstar (famA K K' ν β₀) := by ring
        _ ≤ 650 * Real.sqrt M_gw * (famA K K' ν β₀ + 1) * Pstar (famA K K' ν β₀) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha1' (by positivity))
              (by linarith only [hP1])
    have h1' : C₀ * (1 + famA K K' ν β₀) * Pstar (famA K K' ν β₀) =
        C₀ * (famA K K' ν β₀ + 1) * Pstar (famA K K' ν β₀) := by ring
    rw [Prod.norm_def, mul_max_of_nonneg _ _ hβ₀0.le]
    refine max_le ?_ ?_
    · calc β₀ * ‖hfd.toLp _‖ ≤ C₀ * (famA K K' ν β₀ + 1) * Pstar (famA K K' ν β₀) := by linarith
        _ ≤ C_Sd * (famA K K' ν β₀ + 1) * Pstar (famA K K' ν β₀) := by
            rw [hCSd_def]; have : 0 ≤ 650 * Real.sqrt M_gw * (famA K K' ν β₀ + 1) *
              Pstar (famA K K' ν β₀) := by positivity
            linarith
    · calc β₀ * ‖hwd.toLp _‖ ≤ 650 * Real.sqrt M_gw * (famA K K' ν β₀ + 1) *
            Pstar (famA K K' ν β₀) := hn2.trans h2'
        _ ≤ C_Sd * (famA K K' ν β₀ + 1) * Pstar (famA K K' ν β₀) := by
            rw [hCSd_def]; have : 0 ≤ C₀ * (famA K K' ν β₀ + 1) *
              Pstar (famA K K' ν β₀) := by positivity
            linarith
  have hG_bd : ‖(G : Lp ℂ 2 (ouMeasure (famA K K' ν β₀)) ×
      Lp ℂ 2 (ouMeasure (famA K K' ν β₀)))‖ ≤
      C_G * (famA K K' ν β₀ + 1) * Pstar (famA K K' ν β₀) := by
    calc ‖(G : _)‖
        ≤ ‖(β₀ : ℂ) • (Sdot : _)‖ +
            ‖((β₀ * deriv (famA K K' ν) β₀ / (2 * famA K K' ν β₀) : ℝ) : ℂ) • Fa₀_vec‖ :=
          norm_add_le _ _
      _ ≤ C_Sd * (famA K K' ν β₀ + 1) * Pstar (famA K K' ν β₀) +
            1 * (CF * Pstar (famA K K' ν β₀)) := by
          refine add_le_add hSdot_bd ?_
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
          exact mul_le_mul hc1 hFa_norm (norm_nonneg _) zero_le_one
      _ ≤ C_G * (famA K K' ν β₀ + 1) * Pstar (famA K K' ν β₀) := by
          rw [hCG_def]
          have : CF * Pstar (famA K K' ν β₀) ≤ CF * (famA K K' ν β₀ + 1) * Pstar (famA K K' ν β₀) := by
            have h1 : CF * 1 ≤ CF * (famA K K' ν β₀ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith only [ha1]) hCF0
            rw [mul_one] at h1
            exact mul_le_mul_of_nonneg_right h1 (by linarith only [hP1])
          linarith
  exact ⟨hfd, hwd, Sdot, G, rfl, rfl, hLG, hFa_hd, hSdot_bd, hG_bd⟩

end StrongFaDeriv

/-! ### Section 3: Part 1 (`|ψ_amp (D F_a)| ≤ N(a) μ P_b`) and Central Drift Pairings -/

section AmpPairings

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 800000 in
/-- Atomic-`a` Part 1 engine: combining the adjoint decomposition `ψ_amp = c H₀ + J`
(`AmpAdjFinal.ampadjv4_theorem_family`, global pointwise bound `|J(x)| ≤ N_J μ Pd (1 + x)` for all
`x ≥ 0`) with the variation integrals of `GeomVariation.variation_family` yields
`‖ψ_amp (D F_a)‖ ≤ C₁ * (a + 1)^k₁ * μ * P_b`. -/
lemma geompairv4_DFa_at {a ν β₀ μ P_b Pd c Kp C_var : ℝ}
    (ha : 0 < a) (_ha1 : 1 ≤ a) (_hν0 : 0 < ν) (hμ0 : 0 ≤ μ) (hPb0 : 0 ≤ P_b)
    (hPd0 : 0 ≤ Pd) (hKp0 : 0 ≤ Kp) (hCvar0 : 0 ≤ C_var)
    (hc_nn : 0 ≤ c) (hc_hi : c ≤ Kp * (a + 1) ^ 65)
    (hPd_Pb : Pd ≤ 120 * a ^ 2 * P_b)
    {f f' w w' : ℝ → ℝ} (hS : SteadyProfile a μ ν f f' w w')
    (hf0_eq : f 0 = β₀ * ν) (hf_pos : ∀ x, 0 ≤ x → 0 < f x)
    {ψA : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ}
    {h₀ Ju Jv : Lp ℂ 2 (ouMeasure a)} {ju jv : ℝ → ℝ}
    (hψ_dec : ∀ g, ψA g = ((c : ℝ) : ℂ) * inner ℂ h₀ g.1 + (inner ℂ Ju g.1 + inner ℂ Jv g.2))
    (hh0_ae : (h₀ : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((gw (a / ν) x / gw a x * (f x / (β₀ * ν)) : ℝ) : ℂ))
    (hJu_ae : (Ju : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (ju x : ℂ))
    (hJv_ae : (Jv : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (jv x : ℂ))
    (hJu_glob : ∀ x ≥ 0, |ju x| ≤ Kp * (a + 1) ^ 260 * μ * Pd * (1 + x))
    (hJv_glob : ∀ x ≥ 0, |jv x| ≤ Kp * (a + 1) ^ 260 * μ * Pd * (1 + x))
    (hvar1_int : IntegrableOn (fun x => (1 + x) * gw a x *
      (|x * deriv (fun t => t * f' t) x| + |x * deriv (fun t => t * w' t + 2) x|)) (Ioi 0))
    (hvar1_bd : ∫ x in Ioi 0, (1 + x) * gw a x *
      (|x * deriv (fun t => t * f' t) x| + |x * deriv (fun t => t * w' t + 2) x|) ≤
      C_var * (a + 1) ^ 10)
    (hvar2_int : IntegrableOn (fun x => gw (a / ν) x * (f x / f 0) *
      |x * deriv (fun t => t * f' t) x|) (Ioi 0))
    (hvar2_bd : ∫ x in Ioi 0, gw (a / ν) x * (f x / f 0) *
      |x * deriv (fun t => t * f' t) x| ≤ C_var * (a + 1) ^ 12 * μ * P_b) :
    let Fa : (ouDomain ha).prod (ouDomain ha) :=
      ⟨(hS.cnFaU.toH ha, hS.cnFaV.toH ha),
        Submodule.mem_prod.mpr ⟨hS.cnFaU.mem_ouDomain ha, hS.cnFaV.mem_ouDomain ha⟩⟩
    ‖ψA (-dom0Dil ha (dom0OfDom ha Fa))‖ ≤
      (Kp * C_var * (1 + 240)) * (a + 1) ^ 272 * μ * P_b := by
  intro Fa
  let DFa := -dom0Dil ha (dom0OfDom ha Fa)
  have hDFa1 : (DFa.1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((x * deriv (fun t => t * f' t) x : ℝ) : ℂ) :=
    neg_dilOp_cnFaU_ae ha hS
  have hDFa2 : (DFa.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((x * deriv (fun t => t * w' t + 2) x : ℝ) : ℂ) :=
    neg_dilOp_cnFaV_ae ha hS
  have hf0_pos : 0 < f 0 := hf_pos 0 le_rfl
  -- Term 1: `‖inner ℂ h₀ DFa.1‖ ≤ C_var (a + 1)^12 μ P_b`
  have hH0_bd : ‖inner ℂ h₀ DFa.1‖ ≤ C_var * (a + 1) ^ 12 * μ * P_b := by
    refine (norm_inner_ouMeasure_le ha hh0_ae hDFa1 hvar2_int fun x hx => ?_).trans hvar2_bd
    have hgw_pos : 0 < gw a x := gw_pos a x
    have hgwν_pos : 0 < gw (a / ν) x := gw_pos (a / ν) x
    have hfx_pos : 0 < f x := hf_pos x hx.le
    rw [← hf0_eq, abs_of_pos (mul_pos (div_pos hgwν_pos hgw_pos) (div_pos hfx_pos hf0_pos))]
    have e : gw a x * (gw (a / ν) x / gw a x * (f x / f 0)) *
        |x * deriv (fun t => t * f' t) x| =
        gw (a / ν) x * (f x / f 0) * |x * deriv (fun t => t * f' t) x| := by
      field_simp [hgw_pos.ne']
    rw [e]
  -- Term 2 & 3: `‖inner ℂ Ju DFa.1‖, ‖inner ℂ Jv DFa.2‖ ≤ Kp (a + 1)^260 μ Pd * C_var (a + 1)^10`
  let M_J : ℝ := Kp * (a + 1) ^ 260 * μ * Pd
  have hMJ0 : 0 ≤ M_J := by dsimp only [M_J]; positivity
  have hB_int : IntegrableOn (fun x => M_J * ((1 + x) * gw a x *
      (|x * deriv (fun t => t * f' t) x| + |x * deriv (fun t => t * w' t + 2) x|))) (Ioi 0) :=
    hvar1_int.const_mul M_J
  have hJu_bd : ‖inner ℂ Ju DFa.1‖ ≤ M_J * (C_var * (a + 1) ^ 10) := by
    refine (norm_inner_ouMeasure_le ha hJu_ae hDFa1 hB_int fun x hx => ?_).trans ?_
    · have h1 := hJu_glob x hx.le
      have hgw_nn : 0 ≤ gw a x := (gw_pos a x).le
      have h1x_nn : 0 ≤ 1 + x := by linarith
      calc gw a x * |ju x| * |x * deriv (fun t => t * f' t) x|
          ≤ gw a x * (M_J * (1 + x)) * |x * deriv (fun t => t * f' t) x| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hgw_nn) (abs_nonneg _)
        _ = M_J * ((1 + x) * gw a x * |x * deriv (fun t => t * f' t) x|) := by ring
        _ ≤ M_J * ((1 + x) * gw a x *
              (|x * deriv (fun t => t * f' t) x| + |x * deriv (fun t => t * w' t + 2) x|)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)) hMJ0
    · rw [MeasureTheory.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hvar1_bd hMJ0
  have hJv_bd : ‖inner ℂ Jv DFa.2‖ ≤ M_J * (C_var * (a + 1) ^ 10) := by
    refine (norm_inner_ouMeasure_le ha hJv_ae hDFa2 hB_int fun x hx => ?_).trans ?_
    · have h1 := hJv_glob x hx.le
      have hgw_nn : 0 ≤ gw a x := (gw_pos a x).le
      have h1x_nn : 0 ≤ 1 + x := by linarith
      calc gw a x * |jv x| * |x * deriv (fun t => t * w' t + 2) x|
          ≤ gw a x * (M_J * (1 + x)) * |x * deriv (fun t => t * w' t + 2) x| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hgw_nn) (abs_nonneg _)
        _ = M_J * ((1 + x) * gw a x * |x * deriv (fun t => t * w' t + 2) x|) := by ring
        _ ≤ M_J * ((1 + x) * gw a x *
              (|x * deriv (fun t => t * f' t) x| + |x * deriv (fun t => t * w' t + 2) x|)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (by positivity)) hMJ0
    · rw [MeasureTheory.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hvar1_bd hMJ0
  -- Combine all three terms using `Pd ≤ 120 (a + 1)^2 P_b` and `(a + 1)^77 ≤ (a + 1)^272`
  have ha1' : 1 ≤ a + 1 := by linarith
  have hp77 : (a + 1) ^ 77 ≤ (a + 1) ^ 272 := pow_le_pow_right₀ ha1' (by norm_num)
  have ha2_le : a ^ 2 ≤ (a + 1) ^ 2 := pow_le_pow_left₀ ha.le (by linarith) 2
  have hPd_le : Pd ≤ 120 * (a + 1) ^ 2 * P_b :=
    hPd_Pb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha2_le (by norm_num)) hPb0)
  have hMJ_bd : M_J * (C_var * (a + 1) ^ 10) ≤ 120 * (Kp * C_var) * (a + 1) ^ 272 * μ * P_b := by
    calc M_J * (C_var * (a + 1) ^ 10)
        = Kp * C_var * (a + 1) ^ 270 * μ * Pd := by
          dsimp only [M_J]
          have hp : (a + 1) ^ 260 * (a + 1) ^ 10 = (a + 1) ^ 270 := (pow_add (a + 1) 260 10).symm
          generalize (a + 1) ^ 260 = P260 at hp ⊢
          generalize (a + 1) ^ 10 = P10 at hp ⊢
          generalize (a + 1) ^ 270 = P270 at hp ⊢
          rw [← hp]; ring
      _ ≤ Kp * C_var * (a + 1) ^ 270 * μ * (120 * (a + 1) ^ 2 * P_b) :=
          mul_le_mul_of_nonneg_left hPd_le (by positivity)
      _ = 120 * (Kp * C_var) * (a + 1) ^ 272 * μ * P_b := by
          have hp : (a + 1) ^ 270 * (a + 1) ^ 2 = (a + 1) ^ 272 := (pow_add (a + 1) 270 2).symm
          generalize (a + 1) ^ 270 = P270 at hp ⊢
          generalize (a + 1) ^ 2 = P2 at hp ⊢
          generalize (a + 1) ^ 272 = P272 at hp ⊢
          rw [← hp]; ring
  have hT1_bd : c * ‖inner ℂ h₀ DFa.1‖ ≤ Kp * C_var * (a + 1) ^ 272 * μ * P_b :=
    calc c * ‖inner ℂ h₀ DFa.1‖
        ≤ (Kp * (a + 1) ^ 65) * (C_var * (a + 1) ^ 12 * μ * P_b) :=
          mul_le_mul hc_hi hH0_bd (norm_nonneg _) (by positivity)
      _ = Kp * C_var * (a + 1) ^ 77 * μ * P_b := by
          have hp : (a + 1) ^ 65 * (a + 1) ^ 12 = (a + 1) ^ 77 := (pow_add (a + 1) 65 12).symm
          generalize (a + 1) ^ 65 = P65 at hp ⊢
          generalize (a + 1) ^ 12 = P12 at hp ⊢
          generalize (a + 1) ^ 77 = P77 at hp ⊢
          rw [← hp]; ring
      _ ≤ Kp * C_var * (a + 1) ^ 272 * μ * P_b :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp77 (by positivity)) hμ0) hPb0
  rw [hψ_dec DFa]
  calc ‖((c : ℝ) : ℂ) * inner ℂ h₀ DFa.1 + (inner ℂ Ju DFa.1 + inner ℂ Jv DFa.2)‖
      ≤ ‖((c : ℝ) : ℂ) * inner ℂ h₀ DFa.1‖ + (‖inner ℂ Ju DFa.1‖ + ‖inner ℂ Jv DFa.2‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ = c * ‖inner ℂ h₀ DFa.1‖ + (‖inner ℂ Ju DFa.1‖ + ‖inner ℂ Jv DFa.2‖) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc_nn]
    _ ≤ Kp * C_var * (a + 1) ^ 272 * μ * P_b +
          (120 * (Kp * C_var) * (a + 1) ^ 272 * μ * P_b +
            120 * (Kp * C_var) * (a + 1) ^ 272 * μ * P_b) :=
        add_le_add hT1_bd (add_le_add (hJu_bd.trans hMJ_bd) (hJv_bd.trans hMJ_bd))
    _ = (Kp * C_var * (1 + 240)) * (a + 1) ^ 272 * μ * P_b := by
        generalize (a + 1) ^ 272 = P272; ring

set_option maxHeartbeats 2800000 in
/-- **Unified amplitude-row pairings for ANY aligned base central data** on `ColdFamily K K'`:
delivers simultaneously:
1. Part 1 (`‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀))‖ ≤ C_DFa * (a₀ + 1)^272 * Pr₀.μ * P_b`),
2. Central drift pairings (`‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ φS₀))‖ ≤ C_dr * (a₀ + 1)^291 * Pr₀.μ`
   and `‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ φA₀))‖ ≤ C_dr * (a₀ + 1)^291 * Pr₀.μ`),
3. Sharp central eigenvalue lower bound `1 / (4 * P_b) ≤ |lamS₀|` and `Pr₀.μ * P_b ≤ C_μP * (a₀ + 1)^9`,
4. Fixed-low resolvent `R₀` on `sphere 0 (1 / 32 * a₀)` with `‖R₀ z‖ ≤ KF * (a₀ + 1)^16 / ‖z‖` and
   exact central projection splitting `rieszP R₀ 0 (1 / 32 * a₀) g = ψS₀ g • φS₀ + ψA₀ g • φA₀`. -/
lemma geompairv4_amp_pairings_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_DFa C_dr KF : ℝ), 0 ≤ C_DFa ∧ 0 ≤ C_dr ∧ 0 ≤ KF ∧ ∃ β_ap : ℝ, ∀ β₀ ≥ β_ap,
      ∀ (ha₀ : 0 < (mZero K K' β₀ ν).2.2.2.1) (Pr₀ : CoupledProfile)
        (hS₀ : SteadyProfile (famA K K' ν β₀) (famMu K K' ν β₀) ν
          (asmF K K' β₀ ν (mZero K K' β₀ ν)) (asmF' K K' β₀ ν (mZero K K' β₀ ν))
          (asmW K K' β₀ ν (mZero K K' β₀ ν)) (asmW' K K' β₀ ν (mZero K K' β₀ ν)))
        (lamS₀ lamA₀ : ℝ)
        (φS₀ φA₀ : (ouDomain ha₀).prod (ouDomain ha₀))
        (ψS₀ ψA₀ : (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] ℂ),
        let a₀ := (mZero K K' β₀ ν).2.2.2.1
        let P_b := Pstar a₀
        let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
        let L₀ := coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
          (Pr₀.Cm (lt_of_lt_of_le (by norm_num) hν1))
          (Pr₀.Rm (lt_of_lt_of_le (by norm_num) hν1))
        let Fa₀ : (ouDomain ha₀).prod (ouDomain ha₀) :=
          ⟨(hS₀.cnFaU.toH ha₀, hS₀.cnFaV.toH ha₀),
            Submodule.mem_prod.mpr ⟨hS₀.cnFaU.mem_ouDomain ha₀, hS₀.cnFaV.mem_ouDomain ha₀⟩⟩
        800 ≤ a₀ →
        Pr₀.E = profE K K' β₀ ν (mZero K K' β₀ ν) →
        Pr₀.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 →
        (∀ x, Pr₀.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x *
          asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) →
        0 < Pr₀.μ → lamS₀ < 0 → |lamS₀| ≤ 1 → 0 < lamA₀ → |lamA₀| ≤ 1 → lamS₀ ≠ lamA₀ →
        L₀ φS₀ = (lamS₀ : ℂ) • (φS₀ : H₀) →
        ‖(φS₀ : H₀).1‖ ^ 2 + ‖(φS₀ : H₀).2‖ ^ 2 = 1 → star (φS₀ : H₀) = φS₀ →
        L₀ φA₀ = (lamA₀ : ℂ) • (φA₀ : H₀) →
        ouRep ha₀ (φA₀ : H₀).1 0 = 1 → star (φA₀ : H₀) = φA₀ →
        ψS₀ (φS₀ : H₀) = 1 → ψS₀ (φA₀ : H₀) = 0 →
        ψA₀ (φS₀ : H₀) = 0 → ψA₀ (φA₀ : H₀) = 1 →
        (∀ U : (ouDomain ha₀).prod (ouDomain ha₀), ψS₀ (L₀ U) = (lamS₀ : ℂ) * ψS₀ (U : H₀)) →
        (∀ U : (ouDomain ha₀).prod (ouDomain ha₀), ψA₀ (L₀ U) = (lamA₀ : ℂ) * ψA₀ (U : H₀)) →
        ∃ (R₀ : ℂ → H₀ →L[ℂ] H₀) (Ps : ℝ),
          0 < Ps ∧ 0 < P_b ∧ Ps ≤ 2 * P_b ∧ P_b ≤ 2 * Ps ∧
          IsResolventOn L₀ (nonEig L₀) R₀ ∧
          IsOpen (nonEig L₀) ∧
          DifferentiableOn ℂ R₀ (nonEig L₀) ∧
          sphere (0 : ℂ) (1 / 32 * a₀) ⊆ nonEig L₀ ∧
          (∀ z ∈ sphere (0 : ℂ) (1 / 32 * a₀), ‖R₀ z‖ ≤ KF * (a₀ + 1) ^ 16 / ‖z‖) ∧
          (∀ g : H₀, rieszP R₀ 0 (1 / 32 * a₀) g = ψS₀ g • (φS₀ : H₀) + ψA₀ g • (φA₀ : H₀)) ∧
          1 / (4 * P_b) ≤ |lamS₀| ∧
          Pr₀.μ * P_b ≤ 14400 * 10 ^ 5 * 480 * (a₀ + 1) ^ 9 ∧
          ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀))‖ ≤ C_DFa * (a₀ + 1) ^ 272 * Pr₀.μ * P_b ∧
          ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ φS₀))‖ ≤ C_dr * (a₀ + 1) ^ 291 * Pr₀.μ ∧
          ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ φA₀))‖ ≤ C_dr * (a₀ + 1) ^ 291 * Pr₀.μ := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hμ₀ : (0 : ℝ) < (1 - ν) / 400 := by
    have : 0 < 1 - ν := by linarith
    positivity
  have hρ0 : (0 : ℝ) < 1 / 32 := by norm_num
  obtain ⟨_, _, Kp, _, _, _, hKp0, _, hamp_all⟩ := ampadjv4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨β_amp, hamp⟩ := hamp_all (1 / 2) (by norm_num)
  obtain ⟨C_var, hCvar0, β_var_g, hvar_g⟩ := variation_family hF
  obtain ⟨β_f0, hf0_fam⟩ := mZero_f0 hF
  obtain ⟨_, C_h, C_tv2, _, C_v1, C_nat, _, _, _, _, hCh0, hCtv20, _, hCv10, hCnat0, _, _, _,
    β_var, hvar⟩ := CentralSp.centralspacev4_variation_family hF hν1 hν2 hN₀ (r := 1 / 4)
    (by norm_num) le_rfl (R_end := 2) two_pos (J := 1) zero_le_one (Hexp := 3) (by norm_num)
    (q := 2) (by norm_num)
  obtain ⟨KF, hKF0, β_fl, hfl⟩ := fixedlow_resolvent_family hF hν1 hν2 hμ₀ le_rfl hρ0 le_rfl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, β_bl, hbl⟩ :=
    BurnRows.burnlowv4_theorem_family hF hν1 hν2 hρ0 le_rfl (M := 0) le_rfl
      tentBump_continuous tentBump_support tentBump_integral_ne_zero
  obtain ⟨A_v, hA_v⟩ := CentralSp.variation_scale_thresholds hν1 hν2 (C₁ := 0) (C₂ := 0) (C₃ := 0)
    le_rfl le_rfl le_rfl
  obtain ⟨β_rat, hrat_ev⟩ := scale_error_eventually (δ := 1 / 2) (by norm_num)
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ hρ0 le_rfl (ε := 1 / 2) (by norm_num)
  obtain ⟨β_aA, hβ_aA⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF hνI).eventually_ge_atTop (max (max A_v (24 * N₀ + 1)) 800))
  obtain ⟨C_DFa, hCDFa_def⟩ : ∃ x : ℝ, x = Kp * C_var * (1 + 240) := ⟨_, rfl⟩
  obtain ⟨C_dr, hCdr_def⟩ : ∃ x : ℝ, x =
      Kp * (C_nat + 6 * 10 ^ 5 * 14400 * C_tv2 + 10 ^ 5 * (27 * C_h)) +
      Kp * (C_tv2 + 2160 * C_tv2 + 27 * C_h + 14400 * C_v1) := ⟨_, rfl⟩
  have hCDFa0 : 0 ≤ C_DFa := by rw [hCDFa_def]; positivity
  have hCdr0 : 0 ≤ C_dr := by rw [hCdr_def]; positivity
  let β_ap : ℝ :=
    max (max (max β_amp β_var_g) (max β_f0 β_var))
      (max (max β_fl β_bl) (max (max β_rat β_pk) β_aA))
  refine ⟨C_DFa, C_dr, KF, hCDFa0, hCdr0, hKF0, β_ap,
    fun β₀ hβ₀ ha₀ Pr₀ hS₀ lamS₀ lamA₀ φS₀ φA₀ ψS₀ ψA₀ ha800 hPE₀ hPμ₀ hPF₀ hPμ₀_pos
      hlamS₀_neg hlamS₀_le1 hlamA₀_pos hlamA₀_le1 hlam_ne
      hφS₀_eig hφS₀_hilb hφS₀_star hφA₀_eig hφA₀_0 hφA₀_star
      hψS₀_1 hψS₀_A hψA₀_S hψA₀_1 hψS₀_eig hψA₀_eig => ?_⟩
  have h1m : max (max β_amp β_var_g) (max β_f0 β_var) ≤ β₀ := (le_max_left _ _).trans hβ₀
  have h2m : max (max β_fl β_bl) (max (max β_rat β_pk) β_aA) ≤ β₀ := (le_max_right _ _).trans hβ₀
  have hβ_amp : β_amp ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h1m
  have hβ_varg : β_var_g ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h1m
  have hβ_f0 : β_f0 ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans h1m
  have hβ_var : β_var ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans h1m
  have hβ_fl : β_fl ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h2m
  have hβ_bl : β_bl ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h2m
  have hβ_rat : β_rat ≤ β₀ := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans h2m
  have hβ_pk : β_pk ≤ β₀ := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans h2m
  have hβ_aA' : β_aA ≤ β₀ := (le_max_right _ _).trans ((le_max_right _ _).trans h2m)
  let a₀ : ℝ := (mZero K K' β₀ ν).2.2.2.1
  let P_b : ℝ := Pstar a₀
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  let L₀ := coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0)
  let r₀ : ℝ := (1 / 32 : ℝ) * a₀
  have hr₀ : 0 < r₀ := by positivity
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [ha800]
  have ha1_a : 1 ≤ a₀ := by linarith only [ha800]
  have hPb0 : 0 < P_b := (Pstar_bounds ha1_a).1.trans_lt' (by positivity)
  have ha_Av : A_v ≤ a₀ := (le_max_left _ _).trans ((le_max_left _ _).trans (hβ_aA β₀ hβ_aA'))
  have ha_24N : 24 * N₀ + 1 ≤ a₀ := (le_max_right _ _).trans ((le_max_left _ _).trans (hβ_aA β₀ hβ_aA'))
  -- Unpack upstream witnesses at `β₀`
  obtain ⟨_, Pr_am, lamA_am, φA_am, ψA_am, wu_am, wv_am, h₀_am, J_am, Pd,
    D_am, _, _, _, _, Hpd, hh0_ae, hψ_dec, hJ_dec, hJu_ae, hJv_ae, _, hJ_Icc2,
    _, hc_hi, hJu_cold, hwv_cold, hJu_hot, hwv_hot, _, hlamA_am_div, hlamA_am_pos, hc_pos, _⟩ :=
    hamp β₀ hβ_amp
  obtain ⟨hvar1_int, hvar1_bd, hvar2_int, hvar2_bd⟩ := hvar_g β₀ hβ_varg ν hν1 hν2
  have hf0_eq : asmF K K' β₀ ν (mZero K K' β₀ ν) 0 = β₀ * ν := hf0_fam β₀ hβ_f0 ν hνI
  obtain ⟨_, Pr_v, _, Ps_v, lamS_v, lamA_v, φS_v, φA_v, _, hPE_v, hPμ_v, hPF_v, _, _, _, _,
    hDir_v, _, hlamS_v_neg, hlamS_v_le1, _, hφS_v_eig, hφS_v_norm, hφS_v_star, _, hlamA_v_lt,
    hφA_v_eig, hφA_v_0, _, _, _, hxh1, hxh2, hS_tv2, _, hA_tv2, _, hS_tvv, hA_tvv,
    hS_nat, hA_nat, hS_hotu', hA_hotu'⟩ := hvar β₀ hβ_var
  obtain ⟨_, Pr_fl, _, _, R_fl, _, hPE_fl, hPμ_fl, hPμ_fl_in, hPF_fl, _, _, HR_fl, hRd_fl, hU_fl, hS_fl, hR_bd_fl⟩ :=
    hfl β₀ hβ_fl
  obtain ⟨_, Pr_bl, R_bl, _, _, projS_bl, projA_bl, hPE_bl, hPμ_bl, hPF_bl, HR_bl, _, _, _, _,
    hprojC_bl, hfrS_bl, hfrA_bl, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hbl β₀ hβ_bl
  obtain ⟨_, Pr_pk, _, Ps_pk, lamS_pk, _, hPE_pk, hPμ_pk, hPF_pk, hPs_pk0, hrat_pk, _,
    ⟨φS_pk, hφS_pk_ne, hφS_pk_eig⟩, hlamS_pk_neg, hlamS_pk_asymp, _, _, _, _, _, _, hra_pk, _, _, _,
    _, hlamS_pk_in, _, _⟩ := hpk β₀ hβ_pk
  -- Operator equality across profiles
  have hL_eq_of : ∀ (Q : CoupledProfile), Q.E = profE K K' β₀ ν (mZero K K' β₀ ν) →
      Q.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 →
      (∀ x, Q.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x * asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) →
      coupledLin ha₀ hν1 hν2.le Q.Vm Q.Bm (Q.Cm hν0) (Q.Rm hν0) = L₀ := fun Q hQE hQμ hQF =>
    LinearMap.ext fun U =>
      CentralSp.coupledOp_eq_of_eq_EFmu ha₀ hν1 hν2.le (hQE.trans hPE₀.symm)
        (fun x => (hQF x).trans (hPF₀ x).symm) (hQμ.trans hPμ₀.symm) U
  have hL_fl : coupledLin ha₀ hν1 hν2.le Pr_fl.Vm Pr_fl.Bm (Pr_fl.Cm hν0) (Pr_fl.Rm hν0) = L₀ :=
    hL_eq_of Pr_fl hPE_fl hPμ_fl hPF_fl
  have hL_bl : coupledLin ha₀ hν1 hν2.le Pr_bl.Vm Pr_bl.Bm (Pr_bl.Cm hν0) (Pr_bl.Rm hν0) = L₀ :=
    hL_eq_of Pr_bl hPE_bl hPμ_bl hPF_bl
  have hL_am : coupledLin ha₀ hν1 hν2.le Pr_am.Vm Pr_am.Bm (Pr_am.Cm hν0) (Pr_am.Rm hν0) = L₀ :=
    hL_eq_of Pr_am D_am.hPE D_am.hPμ D_am.hPF
  have hL_v : coupledLin ha₀ hν1 hν2.le Pr_v.Vm Pr_v.Bm (Pr_v.Cm hν0) (Pr_v.Rm hν0) = L₀ :=
    hL_eq_of Pr_v hPE_v hPμ_v hPF_v
  have hL_pk : coupledLin ha₀ hν1 hν2.le Pr_pk.Vm Pr_pk.Bm (Pr_pk.Cm hν0) (Pr_pk.Rm hν0) = L₀ :=
    hL_eq_of Pr_pk hPE_pk hPμ_pk hPF_pk
  have HR₀ : IsResolventOn L₀ (nonEig L₀) R_fl := hL_fl ▸ HR_fl
  have hU₀ : IsOpen (nonEig L₀) := hL_fl ▸ hU_fl
  have hRd₀ : DifferentiableOn ℂ R_fl (nonEig L₀) := hL_fl ▸ hRd_fl
  have hS0 : sphere (0 : ℂ) r₀ ⊆ nonEig L₀ := hL_fl ▸ hS_fl
  have hRc0 : ContinuousOn R_fl (sphere (0 : ℂ) r₀) := hRd₀.continuousOn.mono hS0
  have hR_bl_eq : ∀ z ∈ sphere (0 : ℂ) r₀, R_bl z = R_fl z := fun z hz =>
    (hL_bl ▸ HR_bl).eq_of_isResolventOn HR₀ (hS0 hz)
  -- Central projection splitting `rieszP R_fl 0 r₀ g = ψS₀ g • φS₀ + ψA₀ g • φA₀` & alignment
  have hP0_split : ∀ g : H₀, rieszP R_fl 0 r₀ g = ψS₀ g • (φS₀ : H₀) + ψA₀ g • (φA₀ : H₀) := by
    have hprojC_eq : rieszP R_fl 0 r₀ = projS_bl + projA_bl := by
      rw [← hprojC_bl]
      unfold rieszP cInt
      congr 1
      exact circleIntegral.integral_congr hr₀.le fun ζ hζ => by rw [hR_bl_eq ζ hζ]
    have hsub : LinearMap.range (rieszP R_fl 0 r₀ : H₀ →ₗ[ℂ] H₀) ≤
        LinearMap.range (projS_bl : H₀ →ₗ[ℂ] H₀) ⊔ LinearMap.range (projA_bl : H₀ →ₗ[ℂ] H₀) := by
      rintro _ ⟨g, rfl⟩
      rw [hprojC_eq]
      exact Submodule.add_mem_sup ⟨g, rfl⟩ ⟨g, rfl⟩
    have hfdS : FiniteDimensional ℂ (LinearMap.range (projS_bl : H₀ →ₗ[ℂ] H₀)) :=
      Module.finite_of_finrank_pos (by omega)
    have hfdA : FiniteDimensional ℂ (LinearMap.range (projA_bl : H₀ →ₗ[ℂ] H₀)) :=
      Module.finite_of_finrank_pos (by omega)
    have hfd_r : Module.Finite ℂ (LinearMap.range (rieszP R_fl 0 r₀ : H₀ →ₗ[ℂ] H₀)) :=
      Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)
    have hfr_le : Module.finrank ℂ (LinearMap.range (rieszP R_fl 0 r₀ : H₀ →ₗ[ℂ] H₀)) ≤ 2 := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range (projS_bl : H₀ →ₗ[ℂ] H₀))
        (LinearMap.range (projA_bl : H₀ →ₗ[ℂ] H₀))
      calc Module.finrank ℂ (LinearMap.range (rieszP R_fl 0 r₀ : H₀ →ₗ[ℂ] H₀))
          ≤ Module.finrank ℂ (↥(LinearMap.range (projS_bl : H₀ →ₗ[ℂ] H₀) ⊔
              LinearMap.range (projA_bl : H₀ →ₗ[ℂ] H₀))) := Submodule.finrank_mono hsub
        _ ≤ Module.finrank ℂ (LinearMap.range (projS_bl : H₀ →ₗ[ℂ] H₀)) +
            Module.finrank ℂ (LinearMap.range (projA_bl : H₀ →ₗ[ℂ] H₀)) := by omega
        _ = 2 := by omega
    have hφS_in : rieszP R_fl 0 r₀ (φS₀ : H₀) = (φS₀ : H₀) :=
      rieszP_eigen_in HR₀ hr₀.le hS0 hRc0 φS₀ hφS₀_eig
        (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; dsimp only [r₀]; linarith only [hlamS₀_le1, ha800])
    have hφA_in : rieszP R_fl 0 r₀ (φA₀ : H₀) = (φA₀ : H₀) :=
      rieszP_eigen_in HR₀ hr₀.le hS0 hRc0 φA₀ hφA₀_eig
        (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; dsimp only [r₀]; linarith only [hlamA₀_le1, ha800])
    have hrange_eq : LinearMap.range (rieszP R_fl 0 r₀ : H₀ →ₗ[ℂ] H₀) =
        Submodule.span ℂ {(φS₀ : H₀), (φA₀ : H₀)} := by
      have hle : Submodule.span ℂ {(φS₀ : H₀), (φA₀ : H₀)} ≤
          LinearMap.range (rieszP R_fl 0 r₀ : H₀ →ₗ[ℂ] H₀) :=
        Submodule.span_le.mpr (by
          rintro v (rfl | rfl)
          · exact ⟨(φS₀ : H₀), hφS_in⟩
          · exact ⟨(φA₀ : H₀), hφA_in⟩)
      have hli : LinearIndependent ℂ ![(φS₀ : H₀), (φA₀ : H₀)] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h1 := congrArg ψS₀ hc; have h2 := congrArg ψA₀ hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
          map_zero, hψS₀_1, hψS₀_A, hψA₀_S, hψA₀_1, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h1 h2
        intro i; fin_cases i; exact h1; exact h2
      have hsp : Submodule.span ℂ {(φS₀ : H₀), (φA₀ : H₀)} =
          Submodule.span ℂ (Set.range ![(φS₀ : H₀), (φA₀ : H₀)]) := by
        congr 1; ext x; simp; tauto
      have hfr_sp : Module.finrank ℂ (Submodule.span ℂ {(φS₀ : H₀), (φA₀ : H₀)}) = 2 := by
        rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
      exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm
    have hψ_vanish : ∀ (ψ : H₀ →L[ℂ] ℂ) (lam : ℝ), |lam| < r₀ →
        (∀ U : (ouDomain ha₀).prod (ouDomain ha₀), ψ (L₀ U) = (lam : ℂ) * ψ (U : H₀)) →
        ∀ g : H₀, ψ (g - rieszP R_fl 0 r₀ g) = 0 := fun ψ lam hlam hψe g => by
      have hdist : dist (lam : ℂ) 0 < r₀ := by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlam
      obtain ⟨hD_c, hT_c⟩ := cauchyRes_T HR₀ hr₀ hS0 hRc0 hdist g
      rw [← hT_c, map_sub, map_smul, hψe ⟨cauchyRes R_fl 0 r₀ (lam : ℂ) g, hD_c⟩, smul_eq_mul, sub_self]
    intro g
    have hmem : rieszP R_fl 0 r₀ g ∈ Submodule.span ℂ {(φS₀ : H₀), (φA₀ : H₀)} :=
      hrange_eq ▸ ⟨g, rfl⟩
    rw [Submodule.mem_span_pair] at hmem
    obtain ⟨c1, c2, hcomb⟩ := hmem
    have hc1 : ψS₀ g = c1 := by
      have h0 := hψ_vanish ψS₀ lamS₀ (by dsimp only [r₀]; linarith only [hlamS₀_le1, ha800]) hψS₀_eig g
      rw [map_sub, sub_eq_zero] at h0
      rw [h0, ← hcomb, map_add, map_smul, map_smul, hψS₀_1, hψS₀_A, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
    have hc2 : ψA₀ g = c2 := by
      have h0 := hψ_vanish ψA₀ lamA₀ (by dsimp only [r₀]; linarith only [hlamA₀_le1, ha800]) hψA₀_eig g
      rw [map_sub, sub_eq_zero] at h0
      rw [h0, ← hcomb, map_add, map_smul, map_smul, hψA₀_S, hψA₀_1, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add]
    rw [hc1, hc2, hcomb]
  -- Helper: classify any eigenpair inside `|lam| < r₀`
  have heig_class : ∀ (U : (ouDomain ha₀).prod (ouDomain ha₀)) (lam : ℝ),
      (U : H₀) ≠ 0 → L₀ U = (lam : ℂ) • (U : H₀) → |lam| < r₀ →
      (lam = lamS₀ ∧ (U : H₀) = ψS₀ (U : H₀) • (φS₀ : H₀)) ∨
      (lam = lamA₀ ∧ (U : H₀) = ψA₀ (U : H₀) • (φA₀ : H₀)) := fun U lam hne heig hlt => by
    have hfix : (U : H₀) = ψS₀ (U : H₀) • (φS₀ : H₀) + ψA₀ (U : H₀) • (φA₀ : H₀) := by
      rw [← hP0_split (U : H₀)]
      exact (rieszP_eigen_in HR₀ hr₀.le hS0 hRc0 U heig
        (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlt)).symm
    have hS_eq : ((lam : ℂ) - (lamS₀ : ℂ)) * ψS₀ (U : H₀) = 0 := by
      have h1 := hψS₀_eig U; rw [heig, map_smul, smul_eq_mul] at h1; linear_combination h1
    have hA_eq : ((lam : ℂ) - (lamA₀ : ℂ)) * ψA₀ (U : H₀) = 0 := by
      have h1 := hψA₀_eig U; rw [heig, map_smul, smul_eq_mul] at h1; linear_combination h1
    rcases mul_eq_zero.mp hS_eq with hls | hs0
    · left
      have hlam_eq : lam = lamS₀ := Complex.ofReal_injective (sub_eq_zero.mp hls)
      have ha0 : ψA₀ (U : H₀) = 0 := (mul_eq_zero.mp hA_eq).resolve_left
        (sub_ne_zero.mpr (by rw [hlam_eq]; exact Complex.ofReal_injective.ne hlam_ne))
      rw [ha0, zero_smul, add_zero] at hfix
      exact ⟨hlam_eq, hfix⟩
    · right
      rw [hs0, zero_smul, zero_add] at hfix
      have ha_ne : ψA₀ (U : H₀) ≠ 0 := fun h0 => hne (by rw [hfix, h0, zero_smul])
      have hlam_eq : lam = lamA₀ := Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hA_eq).resolve_right ha_ne))
      exact ⟨hlam_eq, hfix⟩
  -- Align `ψA_am = ψA₀` (and `φA_am = φA₀`, `lamA_am = lamA₀`)
  have hμ_le_1 : famMu K K' ν β₀ ≤ 1 := by
    have h1 : Pr_fl.μ ≤ (1 - ν) / 400 := hPμ_fl_in.2
    have h2 : Pr_fl.μ = famMu K K' ν β₀ := hPμ_fl
    linarith only [h1, h2, hν1]
  have hφA_am_ne : (φA_am : H₀) ≠ 0 := fun h0 => by
    have := D_am.hφ0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha₀ le_rfl] at this; exact zero_ne_one this
  have hμ0_fam : 0 < famMu K K' ν β₀ := by
    have hμe : Pr₀.μ = famMu K K' ν β₀ := hPμ₀
    rwa [← hμe]
  have hlamA_am_lt : |lamA_am| < r₀ := by
    have h1 := (abs_le.mp hlamA_am_div).2
    have hνinv : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν1]
    have h2 : lamA_am ≤ (ν⁻¹ + 1 / 2) * famMu K K' ν β₀ := by
      have := (div_le_iff₀ hμ0_fam).mp (by linarith only [h1] : lamA_am / famMu K K' ν β₀ ≤ ν⁻¹ + 1 / 2)
      exact this
    rw [abs_of_pos hlamA_am_pos]
    dsimp only [r₀]; nlinarith only [h2, hνinv, hμ_le_1, hμ0_fam, ha800]
  have hlamA_am_eq : lamA_am = lamA₀ ∧ φA_am = φA₀ := by
    rcases heig_class φA_am lamA_am hφA_am_ne
      (by rw [← hL_am]; exact D_am.hφe) hlamA_am_lt with ⟨h, _⟩ | ⟨h, hvec⟩
    · exfalso; linarith only [h, hlamA_am_pos, hlamS₀_neg]
    · have h1 := congrArg (fun p : H₀ => ouRep ha₀ p.1 0) hvec
      have hfm := mem_formDomain_of_ouDomain ha₀ ⟨(φA₀ : H₀).1, (Submodule.mem_prod.mp φA₀.2).1⟩
      rw [D_am.hφ0, Prod.smul_fst, ouRep_smul_of_mem ha₀ _ hfm (smul_mem_formDomain ha₀ _ hfm) le_rfl,
        hφA₀_0, mul_one] at h1
      rw [← h1, one_smul] at hvec
      exact ⟨h, Subtype.ext hvec⟩
  have hψA_am_eq : ψA_am = ψA₀ := by
    apply ContinuousLinearMap.ext
    intro g
    have hψA_am_eig : ∀ U : (ouDomain ha₀).prod (ouDomain ha₀),
        ψA_am (L₀ U) = (lamA₀ : ℂ) * ψA_am (U : H₀) := fun U => by
      rw [← hL_am, ← hlamA_am_eq.1]; exact D_am.hψe U
    have hψA_am_S : ψA_am (φS₀ : H₀) = 0 := by
      have h1 := hψA_am_eig φS₀; rw [hφS₀_eig, map_smul, smul_eq_mul] at h1
      have h2 : ((lamS₀ : ℂ) - (lamA₀ : ℂ)) * ψA_am (φS₀ : H₀) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hlam_ne))
    have hψA_am_A : ψA_am (φA₀ : H₀) = 1 := by rw [← hlamA_am_eq.2]; exact D_am.hψ1
    have hdist : dist (lamA₀ : ℂ) 0 < r₀ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; dsimp only [r₀]; linarith only [hlamA₀_le1, ha800]
    obtain ⟨hD_c, hT_c⟩ := cauchyRes_T HR₀ hr₀ hS0 hRc0 hdist g
    have hvan : ψA_am (g - rieszP R_fl 0 r₀ g) = 0 := by
      rw [← hT_c, map_sub, map_smul, hψA_am_eig ⟨cauchyRes R_fl 0 r₀ (lamA₀ : ℂ) g, hD_c⟩, smul_eq_mul, sub_self]
    rw [map_sub, sub_eq_zero] at hvan
    rw [hvan, hP0_split g, map_add, map_smul, map_smul, hψA_am_S, hψA_am_A, smul_eq_mul, smul_eq_mul,
      mul_zero, mul_one, zero_add]
  -- Align `Ps_pk` scale ratios, `lamS_pk = lamS₀`, `1 / (4 P_b) ≤ |lamS₀|`, and `Pr₀.μ * P_b ≤ N(a₀)`
  have hrat_half : |Ps_pk / P_b - 1| ≤ 1 / 2 := hrat_pk.trans (hrat_ev β₀ hβ_rat)
  have hPs_le_2Pb : Ps_pk ≤ 2 * P_b := by
    have h := (abs_le.mp hrat_half).2; rw [div_sub_one hPb0.ne', div_le_iff₀ hPb0] at h
    dsimp only [P_b] at h ⊢; linarith only [h, hPb0]
  have hPb_le_2Ps : P_b ≤ 2 * Ps_pk := by
    have h := (abs_le.mp hrat_half).1; rw [div_sub_one hPb0.ne', le_div_iff₀ hPb0] at h
    dsimp only [P_b] at h ⊢; linarith only [h, hPb0]
  have hlamS_pk_eq : lamS_pk = lamS₀ := by
    rcases heig_class φS_pk lamS_pk hφS_pk_ne
      (by rw [← hL_pk]; exact hφS_pk_eig) hlamS_pk_in with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exfalso; linarith only [h, hlamS_pk_neg, hlamA₀_pos]
  have hlamS₀_lo : a₀ ^ 4 / (2 * (1 - ν) * Ps_pk) ≤ |lamS₀| := by
    have h1ν : 0 < 1 - ν := by linarith only [hν2]
    have h1 := (abs_le.mp hlamS_pk_asymp).2; rw [hlamS_pk_eq] at h1
    have h2 : 1 / 2 ≤ (-lamS₀) * ((1 - ν) * Ps_pk / a₀ ^ 4) := by linarith only [h1]
    rw [abs_of_neg hlamS₀_neg]
    have h3 : a₀ ^ 4 / (2 * (1 - ν) * Ps_pk) = (1 / 2) / ((1 - ν) * Ps_pk / a₀ ^ 4) := by
      field_simp [h1ν.ne', hPs_pk0.ne', ha₀.ne']
    rw [h3, div_le_iff₀ (by positivity)]; linarith only [h2]
  have hlamS₀_Pb : 1 / (4 * P_b) ≤ |lamS₀| := by
    have h1ν : 0 < 1 - ν := by linarith only [hν2]
    have h1ν_le : 2 * (1 - ν) ≤ 1 := by linarith only [hν1]
    have ha4 : (1 : ℝ) ≤ a₀ ^ 4 := one_le_pow₀ (by linarith only [ha800])
    have hden : 2 * (1 - ν) * Ps_pk ≤ 2 * P_b := by nlinarith only [h1ν_le, hPs_le_2Pb, hPs_pk0]
    calc 1 / (4 * P_b) ≤ 1 / (2 * P_b) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hPb0])
      _ ≤ 1 / (2 * (1 - ν) * Ps_pk) := div_le_div_of_nonneg_left zero_le_one (by positivity) hden
      _ ≤ a₀ ^ 4 / (2 * (1 - ν) * Ps_pk) := div_le_div_of_nonneg_right ha4 (by positivity)
      _ ≤ |lamS₀| := hlamS₀_lo
  have hPd_Pb : Pd ≤ 120 * a₀ ^ 2 * P_b := by
    have hsq : (1 : ℝ) ≤ Real.sqrt a₀ := Real.one_le_sqrt.mpr (by linarith only [ha800])
    have hexp_le : Real.exp (a₀ / 2) ≤ P_b := by
      calc Real.exp (a₀ / 2) = 1 * Real.exp (a₀ / 2) := (one_mul _).symm
        _ ≤ Real.sqrt a₀ * Real.exp (a₀ / 2) := mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
        _ ≤ P_b := (Pstar_bounds ha1_a).1
    have h1 : Pd = Pd * Real.exp (-(a₀ / 2)) * Real.exp (a₀ / 2) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [h1]
    exact mul_le_mul Hpd.hm1.2 hexp_le (Real.exp_pos _).le (by positivity)
  have hPd_big : 160801 ≤ Pd := P_large Hpd.ha Hpd.hPa.1
  have hPd0 : 0 < Pd := by linarith only [hPd_big]
  have hμP_0 : Pr₀.μ * P_b ≤ 14400 * 10 ^ 5 * 480 * (a₀ + 1) ^ 9 := by
    have hPb_Pd : P_b ≤ 120 * Real.sqrt a₀ * 4 * a₀ * Pd := by
      have hPu : P_b ≤ 4 * a₀ * Real.exp (a₀ / 2) * Real.sqrt a₀ := by
        have h1 := (Pstar_bounds ha1_a).2
        have ha2 : 4 * Real.sqrt a₀ ≤ 4 * a₀ * Real.sqrt a₀ := by nlinarith only [ha800, Real.sqrt_nonneg a₀]
        calc P_b ≤ 4 * Real.sqrt a₀ * Real.exp (a₀ / 2) := h1
          _ ≤ (4 * a₀ * Real.sqrt a₀) * Real.exp (a₀ / 2) := mul_le_mul_of_nonneg_right ha2 (Real.exp_pos _).le
          _ = 4 * a₀ * Real.exp (a₀ / 2) * Real.sqrt a₀ := by ring
      have h1 : Real.exp (a₀ / 2) ≤ 120 * Pd := by
        have h2 := Hpd.hm1.1
        have h3 : (1 / 120 : ℝ) * Real.exp (a₀ / 2) ≤ Pd * Real.exp (-(a₀ / 2)) * Real.exp (a₀ / 2) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h3
        linarith only [h3]
      calc P_b ≤ 4 * a₀ * Real.exp (a₀ / 2) * Real.sqrt a₀ := hPu
        _ ≤ 4 * a₀ * (120 * Pd) * Real.sqrt a₀ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (Real.sqrt_nonneg _)
        _ = 120 * Real.sqrt a₀ * 4 * a₀ * Pd := by ring
    have hμ_Pd : Pr₀.μ * Pd ≤ 10 ^ 5 * a₀ ^ 6 := by
      have hμ_eq : Pr₀.μ = famMu K K' ν β₀ := hPμ₀
      have h1 : famMu K K' ν β₀ ≤ 10 ^ 5 * a₀ ^ 6 * Pd ^ (-(1 / ν)) := Hpd.hμ.2
      have hL1 : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
      have hP1 : 1 ≤ Pd := by linarith only [hPd_big]
      have hP1v : Pd ^ (-(1 / ν)) ≤ Pd ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hL1])
      rw [Real.rpow_neg_one] at hP1v
      have h2 : Pr₀.μ ≤ 10 ^ 5 * a₀ ^ 6 * Pd⁻¹ := by
        rw [hμ_eq]; exact h1.trans (mul_le_mul_of_nonneg_left hP1v (by positivity))
      calc Pr₀.μ * Pd ≤ (10 ^ 5 * a₀ ^ 6 * Pd⁻¹) * Pd := mul_le_mul_of_nonneg_right h2 hPd0.le
        _ = 10 ^ 5 * a₀ ^ 6 := by field_simp [hPd0.ne']
    have hsq_le : Real.sqrt a₀ ≤ a₀ + 1 :=
      (Real.sqrt_le_left (by positivity)).mpr (by nlinarith only [ha800])
    have ha7 : a₀ * a₀ ^ 6 * Real.sqrt a₀ ≤ (a₀ + 1) ^ 9 := by
      have ha1_le : a₀ ≤ a₀ + 1 := by linarith only [ha800]
      calc a₀ * a₀ ^ 6 * Real.sqrt a₀
          ≤ (a₀ + 1) * (a₀ + 1) ^ 6 * (a₀ + 1) :=
            mul_le_mul (mul_le_mul ha1_le (pow_le_pow_left₀ ha₀.le ha1_le 6) (by positivity) (by positivity))
              hsq_le (Real.sqrt_nonneg _) (by positivity)
        _ = (a₀ + 1) ^ 8 := by ring
        _ ≤ (a₀ + 1) ^ 9 := pow_le_pow_right₀ ha1 (by norm_num)
    calc Pr₀.μ * P_b
        ≤ Pr₀.μ * (120 * Real.sqrt a₀ * 4 * a₀ * Pd) := mul_le_mul_of_nonneg_left hPb_Pd hPμ₀_pos.le
      _ = 480 * a₀ * Real.sqrt a₀ * (Pr₀.μ * Pd) := by ring
      _ ≤ 480 * a₀ * Real.sqrt a₀ * (10 ^ 5 * a₀ ^ 6) := mul_le_mul_of_nonneg_left hμ_Pd (by positivity)
      _ = 10 ^ 5 * 480 * (a₀ * a₀ ^ 6 * Real.sqrt a₀) := by ring
      _ ≤ 10 ^ 5 * 480 * (a₀ + 1) ^ 9 := mul_le_mul_of_nonneg_left ha7 (by positivity)
      _ ≤ 14400 * 10 ^ 5 * 480 * (a₀ + 1) ^ 9 := by nlinarith only [pow_nonneg (show 0 ≤ a₀ + 1 by positivity) 9]
  -- Part 1: `‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀))‖ ≤ C_DFa * (a₀ + 1)^272 * Pr₀.μ * P_b`
  have hDFa_bd : ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ ⟨(hS₀.cnFaU.toH ha₀, hS₀.cnFaV.toH ha₀),
      Submodule.mem_prod.mpr ⟨hS₀.cnFaU.mem_ouDomain ha₀, hS₀.cnFaV.mem_ouDomain ha₀⟩⟩))‖ ≤
      C_DFa * (a₀ + 1) ^ 272 * Pr₀.μ * P_b := by
    have hxc_le1 : stripX Pd (-(100 * Real.log Pd)) ≤ 1 := (xi_minus_le_one Hpd).1
    have hJu_glob : ∀ x ≥ 0,
        |(ouRep ha₀ (wu_am : Lp ℂ 2 (ouMeasure a₀)) x).re -
          (ouRep ha₀ (wu_am : Lp ℂ 2 (ouMeasure a₀)) 0).re *
            (asmF K K' β₀ ν (mZero K K' β₀ ν) x / asmF K K' β₀ ν (mZero K K' β₀ ν) 0) /
            hRat a₀ ν x| ≤ Kp * (a₀ + 1) ^ 260 * Pr₀.μ * Pd * (1 + x) := fun x hx => by
      have hμe : Pr₀.μ = famMu K K' ν β₀ := hPμ₀
      rw [hμe]
      by_cases hx2 : x ≤ 2
      · exact (hJ_Icc2 x ⟨hx, hx2⟩).1.trans (le_mul_of_one_le_right (by positivity) (by linarith only [hx]))
      · exact hJu_hot x (by linarith only [hxc_le1, hx2])
    have hJv_glob : ∀ x ≥ 0, |(ouRep ha₀ (wv_am : Lp ℂ 2 (ouMeasure a₀)) x).re| ≤
        Kp * (a₀ + 1) ^ 260 * Pr₀.μ * Pd * (1 + x) := fun x hx => by
      have hμe : Pr₀.μ = famMu K K' ν β₀ := hPμ₀
      rw [hμe]
      by_cases hx2 : x ≤ 2
      · exact (hJ_Icc2 x ⟨hx, hx2⟩).2.trans (le_mul_of_one_le_right (by positivity) (by linarith only [hx]))
      · exact hwv_hot x (by linarith only [hxc_le1, hx2])
    have hψ_dec' : ∀ g : H₀, ψA₀ g =
        (((ouRep ha₀ (wu_am : Lp ℂ 2 (ouMeasure a₀)) 0).re : ℝ) : ℂ) * inner ℂ h₀_am g.1 +
        (inner ℂ ((wu_am : Lp ℂ 2 (ouMeasure a₀)) -
          (((ouRep ha₀ (wu_am : Lp ℂ 2 (ouMeasure a₀)) 0).re : ℝ) : ℂ) • h₀_am) g.1 +
          inner ℂ (wv_am : Lp ℂ 2 (ouMeasure a₀)) g.2) := fun g => by
      rw [← hψA_am_eq, hψ_dec g, hJ_dec g]
    have hS₀' : SteadyProfile a₀ Pr₀.μ ν
        (asmF K K' β₀ ν (mZero K K' β₀ ν)) (asmF' K K' β₀ ν (mZero K K' β₀ ν))
        (asmW K K' β₀ ν (mZero K K' β₀ ν)) (asmW' K K' β₀ ν (mZero K K' β₀ ν)) := by
      have hμ_eq : Pr₀.μ = famMu K K' ν β₀ := hPμ₀
      rw [hμ_eq]
      exact hS₀
    have hres := geompairv4_DFa_at ha₀ (by linarith only [ha800]) hν0 hPμ₀_pos.le hPb0.le hPd0.le
      hKp0 hCvar0 hc_pos.le hc_hi hPd_Pb hS₀' hf0_eq (fun x hx => (Hpd.henv x hx).1)
      hψ_dec' hh0_ae hJu_ae hJv_ae hJu_glob hJv_glob hvar1_int hvar1_bd
      hvar2_int (by rwa [hPμ₀])
    have hFa_dom_eq : (⟨(hS₀'.cnFaU.toH ha₀, hS₀'.cnFaV.toH ha₀),
        Submodule.mem_prod.mpr ⟨hS₀'.cnFaU.mem_ouDomain ha₀, hS₀'.cnFaV.mem_ouDomain ha₀⟩⟩ :
        (ouDomain ha₀).prod (ouDomain ha₀)) =
        ⟨(hS₀.cnFaU.toH ha₀, hS₀.cnFaV.toH ha₀),
        Submodule.mem_prod.mpr ⟨hS₀.cnFaU.mem_ouDomain ha₀, hS₀.cnFaV.mem_ouDomain ha₀⟩⟩ := by
      apply Subtype.ext; apply Prod.ext <;> rfl
    rw [hFa_dom_eq] at hres
    rw [hCDFa_def]
    exact hres
  -- Align `φS_v, φA_v` from `centralspacev4_variation_family` with `φS₀, φA₀`, then apply `amp_drift_pairing_at`
  have hφS_v_ne : (φS_v : H₀) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hφS_v_norm; exact zero_ne_one hφS_v_norm
  have hφS_v_eq : ∃ s : ℝ, 1 ≤ |s| ∧ s ≠ 0 ∧ (φS_v : H₀) = (s : ℂ) • (φS₀ : H₀) := by
    rcases heig_class φS_v lamS_v hφS_v_ne
      (by rw [← hL_v]; exact hφS_v_eig)
      (by dsimp only [r₀]; linarith only [hlamS_v_le1, ha800]) with ⟨_, hvec⟩ | ⟨h, _⟩
    · have hc_re : (ψS₀ (φS_v : H₀)).im = 0 := by
        have hst := congrArg star hvec
        rw [hφS_v_star, Prod_Lp_star_smul, hφS₀_star] at hst
        have h2 := congrArg ψS₀ (hvec.symm.trans hst)
        rw [map_smul, map_smul, hψS₀_1, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h2
        have him := congrArg Complex.im h2
        simp only [Complex.conj_im] at him; linarith only [him]
      let s : ℝ := (ψS₀ (φS_v : H₀)).re
      have hsC : (s : ℂ) = ψS₀ (φS_v : H₀) := Complex.ext rfl hc_re.symm
      rw [← hsC] at hvec
      have hφS₀_le1 : ‖(φS₀ : H₀)‖ ≤ 1 := by
        rw [Prod.norm_def]
        refine max_le ?_ ?_
        · nlinarith only [hφS₀_hilb, sq_nonneg ‖(φS₀ : H₀).2‖, norm_nonneg (φS₀ : H₀).1]
        · nlinarith only [hφS₀_hilb, sq_nonneg ‖(φS₀ : H₀).1‖, norm_nonneg (φS₀ : H₀).2]
      have h1 : 1 = |s| * ‖(φS₀ : H₀)‖ := by
        have := congrArg norm hvec; rw [hφS_v_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs] at this; exact this
      have hs_lo : 1 ≤ |s| := by nlinarith only [h1, hφS₀_le1, abs_nonneg s, norm_nonneg (φS₀ : H₀)]
      exact ⟨s, hs_lo, abs_pos.mp (by linarith only [hs_lo]), hvec⟩
    · exfalso; linarith only [h, hlamS_v_neg, hlamA₀_pos]
  have hra_lt_lamS₀ : 2 * a₀ * N₀ / kumG (a₀ / 2) < |lamS₀| := by
    have h1ν : 0 < 1 - ν := by linarith only [hν2]
    have h1ν_le : 2 * (1 - ν) ≤ 1 := by linarith only [hν1]
    have hN0_pos : 0 < N₀ := by linarith only [hN₀, four_le_pocketN0]
    have ha2_gt : 12 * N₀ < a₀ ^ 2 := by nlinarith only [ha_24N, ha800, hN0_pos]
    have hnum : 12 * N₀ * a₀ ^ 2 < a₀ ^ 4 := by
      calc 12 * N₀ * a₀ ^ 2 < a₀ ^ 2 * a₀ ^ 2 := mul_lt_mul_of_pos_right ha2_gt (by positivity)
        _ = a₀ ^ 4 := by ring
    have hden : 2 * (1 - ν) * Ps_pk ≤ Ps_pk := by nlinarith only [h1ν_le, hPs_pk0]
    have hmid : 12 * N₀ * a₀ ^ 2 / Ps_pk < a₀ ^ 4 / (2 * (1 - ν) * Ps_pk) :=
      (div_lt_div_of_pos_right hnum hPs_pk0).trans_le (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    exact (hra_pk.trans_lt hmid).trans_le hlamS₀_lo
  have hφA_v_eq : φA_v = φA₀ := by
    have hne : (φA_v : H₀) ≠ 0 := fun h0 => by
      have := hφA_v_0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha₀ le_rfl] at this; exact zero_ne_one this
    have hlt : |lamA_v| < r₀ :=
      hlamA_v_lt.trans (hra_lt_lamS₀.trans (by dsimp only [r₀]; linarith only [hlamS₀_le1, ha800]))
    rcases heig_class φA_v lamA_v hne
      (by rw [← hL_v]; exact hφA_v_eig) hlt with ⟨h, _⟩ | ⟨_, hvec⟩
    · exfalso; rw [h] at hlamA_v_lt; linarith only [hlamA_v_lt, hra_lt_lamS₀]
    · have h1 := congrArg (fun p : H₀ => ouRep ha₀ p.1 0) hvec
      have hfm := mem_formDomain_of_ouDomain ha₀ ⟨(φA₀ : H₀).1, (Submodule.mem_prod.mp φA₀.2).1⟩
      rw [hφA_v_0, Prod.smul_fst, ouRep_smul_of_mem ha₀ _ hfm (smul_mem_formDomain ha₀ _ hfm) le_rfl,
        hφA₀_0, mul_one] at h1
      rw [← h1, one_smul] at hvec; exact Subtype.ext hvec
  -- Sharp central drift pairings via `CentralSp.amp_drift_pairing_at` + `Wave2_W8.amp_drift_poly_collapse`
  obtain ⟨hPs_xc_a, _, _, _, hPs_mu⟩ := hA_v a₀ ha_Av Ps_v hDir_v.hPa.1 hDir_v.hPa.2
  obtain ⟨hPd_xc_a', _, _, _, _⟩ := hA_v a₀ ha_Av Pd Hpd.hPa.1 Hpd.hPa.2
  have hPd_xc_a : a₀ * (200 * Real.log Pd + 4) ≤ Pd := hPd_xc_a'.trans (by nlinarith only [hν2, hPd_big])
  have hp130 : (a₀ + 1) ^ 130 ≤ (a₀ + 1) ^ 260 := pow_le_pow_right₀ ha1 (by norm_num)
  have hμv_pos : 0 < Pr_v.μ := by rw [hPμ_v, ← hPμ₀]; exact hPμ₀_pos
  have hJu_cold' : ∀ x ∈ Icc 0 (stripX Pd (-(100 * Real.log Pd))),
      gw a₀ x * |(ouRep ha₀ (wu_am : Lp ℂ 2 (ouMeasure a₀)) x).re -
          (ouRep ha₀ (wu_am : Lp ℂ 2 (ouMeasure a₀)) 0).re *
            (asmF K K' β₀ ν (mZero K K' β₀ ν) x / asmF K K' β₀ ν (mZero K K' β₀ ν) 0) /
            hRat a₀ ν x| ≤ Kp * (a₀ + 1) ^ 260 * Pr_v.μ := fun x hx => by
    have hμv_eq : Pr_v.μ = famMu K K' ν β₀ := hPμ_v
    rw [hμv_eq]
    exact (hJu_cold x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp130 hKp0) hμ0_fam.le)
  have h3cube : (3 : ℝ) ^ ((2 : ℝ) + 1) = 27 := by
    rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hrep_ψA₀ : ∀ g : H₀, ψA₀ g = inner ℂ (wu_am : Lp ℂ 2 (ouMeasure a₀)) g.1 +
      inner ℂ (wv_am : Lp ℂ 2 (ouMeasure a₀)) g.2 := fun g => by rw [← hψA_am_eq]; exact D_am.hrep g
  have hPdrS := CentralSp.amp_drift_pairing_at
    (N_c := Kp * (a₀ + 1) ^ 65) (N_J := Kp * (a₀ + 1) ^ 260)
    (N_tv := C_tv2 * (a₀ + 1) ^ 28) (N_nat := C_nat * (a₀ + 1) ^ 35)
    (N_hot := 27 * C_h * (a₀ + 1) ^ 22) (N_v := C_v1 * (a₀ + 1) ^ 29)
    ha₀ ha800 hν1 hν2 hDir_v Hpd.hm1.2 hPd_big hPd_xc_a hPs_xc_a hPs_mu hμv_pos
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (xi_minus_facts hDir_v).1 (xi_minus_le_one hDir_v).1
    (xi_minus_facts Hpd).1 (xi_minus_le_one Hpd).1 hxh1 hxh2
    ψA₀ wu_am wv_am hrep_ψA₀ D_am.hwu D_am.hwv rfl ⟨hc_pos.le, hc_hi⟩
    hJu_cold' (fun x hx => by rw [hPμ_v]; exact hJu_hot x hx)
    (fun x hx => by rw [hPμ_v]; exact hwv_cold x hx)
    (fun x hx => by rw [hPμ_v]; exact hwv_hot x hx)
    φS_v hS_nat hS_tv2 ⟨hS_hotu'.1, by rw [← h3cube]; exact hS_hotu'.2⟩ hS_tvv
  have hPdrA := CentralSp.amp_drift_pairing_at
    (N_c := Kp * (a₀ + 1) ^ 65) (N_J := Kp * (a₀ + 1) ^ 260)
    (N_tv := C_tv2 * (a₀ + 1) ^ 28) (N_nat := C_nat * (a₀ + 1) ^ 35)
    (N_hot := 27 * C_h * (a₀ + 1) ^ 22) (N_v := C_v1 * (a₀ + 1) ^ 29)
    ha₀ ha800 hν1 hν2 hDir_v Hpd.hm1.2 hPd_big hPd_xc_a hPs_xc_a hPs_mu hμv_pos
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (xi_minus_facts hDir_v).1 (xi_minus_le_one hDir_v).1
    (xi_minus_facts Hpd).1 (xi_minus_le_one Hpd).1 hxh1 hxh2
    ψA₀ wu_am wv_am hrep_ψA₀ D_am.hwu D_am.hwv rfl ⟨hc_pos.le, hc_hi⟩
    hJu_cold' (fun x hx => by rw [hPμ_v]; exact hJu_hot x hx)
    (fun x hx => by rw [hPμ_v]; exact hwv_cold x hx)
    (fun x hx => by rw [hPμ_v]; exact hwv_hot x hx)
    φA_v hA_nat hA_tv2 ⟨hA_hotu'.1, by rw [← h3cube]; exact hA_hotu'.2⟩ hA_tvv
  have hBdr := amp_drift_poly_collapse ha₀ hKp0 hCnat0 hCtv20 hCh0 hCv10
  have hdrS_bd : ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ φS₀))‖ ≤ C_dr * (a₀ + 1) ^ 291 * Pr₀.μ := by
    obtain ⟨s, hs_lo, _, hvec⟩ := hφS_v_eq
    have hsc : dom0OfDom ha₀ φS_v = (s : ℂ) • dom0OfDom ha₀ φS₀ :=
      dom0Incl_injective ha₀ (by rw [dom0Incl_dom0OfDom, map_smul, dom0Incl_dom0OfDom, hvec])
    have h1 : ‖ψA₀ (dom0Dil ha₀ (dom0OfDom ha₀ φS_v))‖ ≤ C_dr * (a₀ + 1) ^ 291 * Pr₀.μ := by
      rw [hPμ₀, ← hPμ_v, hCdr_def]
      exact hPdrS.2.2.2.trans (mul_le_mul_of_nonneg_right hBdr hμv_pos.le)
    rw [hsc, (dom0Dil ha₀).map_smul, ψA₀.map_smul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs] at h1
    rw [map_neg, norm_neg]
    exact (le_mul_of_one_le_left (norm_nonneg _) hs_lo).trans h1
  have hdrA_bd : ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ φA₀))‖ ≤ C_dr * (a₀ + 1) ^ 291 * Pr₀.μ := by
    rw [map_neg, norm_neg, ← hφA_v_eq, hPμ₀, ← hPμ_v, hCdr_def]
    exact hPdrA.2.2.2.trans (mul_le_mul_of_nonneg_right hBdr hμv_pos.le)
  exact ⟨R_fl, Ps_pk, hPs_pk0, hPb0, hPs_le_2Pb, hPb_le_2Ps, HR₀, hU₀, hRd₀, hS0, hR_bd_fl,
    hP0_split, hlamS₀_Pb, hμP_0, hDFa_bd, hdrS_bd, hdrA_bd⟩

end AmpPairings

/-! ### Section 4: Part 2 — Spectral Reconstruction Bound `|ψ_amp (D G)| ≤ N(a) μ P_b` -/

section SpectralDG

set_option maxHeartbeats 800000 in
/-- **Atomic-`a₀` Part 2 (`geompairv4:reconstruction`)**: given `L₀ G = γ F₀`, `|γ| ≤ 6 μ`,
`rieszP R₀ 0 r₀ g = ψS₀ g • φS₀ + ψA₀ g • φA₀`, the fixed-low resolvent sphere bound, the central
drift pairings `|ψA₀ (D φS₀)|, |ψA₀ (D φA₀)| ≤ N(a₀) μ`, and the bounded adjoint dilation extension
`ψA₀ ∘ D = ψA_D`, proves `‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ G))‖ ≤ C_DG * (a₀ + 1)^D_DG * μ * P_b`
without differentiating the reconstruction! -/
lemma geompairv4_DG_at {a₀ μ P_b γ Kw KN C_F0 C_G C_dr K_adj KF : ℝ} {k_adj : ℕ}
    (ha₀ : 0 < a₀) (ha800 : 800 ≤ a₀) (hμ0 : 0 ≤ μ) (hPb0 : 0 < P_b)
    (hKw0 : 0 ≤ Kw) (hKN0 : 0 ≤ KN) (hCF00 : 0 ≤ C_F0) (hCG0 : 0 ≤ C_G)
    (hCdr0 : 0 ≤ C_dr) (hKadj0 : 0 ≤ K_adj) (hKF0 : 0 ≤ KF)
    {L₀ : (ouDomain ha₀).prod (ouDomain ha₀) →ₗ[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    {R₀ : ℂ → (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))}
    (HR₀ : IsResolventOn L₀ (nonEig L₀) R₀)
    (hU₀ : IsOpen (nonEig L₀)) (hRd₀ : DifferentiableOn ℂ R₀ (nonEig L₀))
    (hS0 : sphere (0 : ℂ) (1 / 32 * a₀) ⊆ nonEig L₀)
    (hR_bd : ∀ z ∈ sphere (0 : ℂ) (1 / 32 * a₀), ‖R₀ z‖ ≤ KF * (a₀ + 1) ^ 16 / ‖z‖)
    {lamS₀ : ℝ} (hlamS₀_ne : lamS₀ ≠ 0) (hlamS₀_Pb : 1 / (4 * P_b) ≤ |lamS₀|)
    {φS₀ φA₀ G : (ouDomain ha₀).prod (ouDomain ha₀)}
    {F₀ : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)}
    {ψS₀ ψA₀ ψA_D : (Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)) →L[ℂ] ℂ}
    (hP0_split : ∀ g, rieszP R₀ 0 (1 / 32 * a₀) g = ψS₀ g • (φS₀ : _) + ψA₀ g • (φA₀ : _))
    (hψS₀_eig : ∀ U : (ouDomain ha₀).prod (ouDomain ha₀), ψS₀ (L₀ U) = (lamS₀ : ℂ) * ψS₀ (U : _))
    (hLG : L₀ G = (γ : ℂ) • F₀) (hγ_bd : |γ| ≤ 6 * μ)
    (hψS₀_n : ‖ψS₀‖ ≤ Real.sqrt 2 * Kw * (a₀ + 1) ^ 18)
    (hψA₀_n : ‖ψA₀‖ ≤ KN * (a₀ + 1) ^ 19)
    (hF0_n : ‖F₀‖ ≤ C_F0 * (a₀ + 1) * P_b)
    (hG_n : ‖(G : Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀))‖ ≤ C_G * (a₀ + 1) * P_b)
    (hμP : μ * P_b ≤ 14400 * 10 ^ 5 * 480 * (a₀ + 1) ^ 9)
    (hdrS : ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ φS₀))‖ ≤ C_dr * (a₀ + 1) ^ 291 * μ)
    (hdrA : ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ φA₀))‖ ≤ C_dr * (a₀ + 1) ^ 291 * μ)
    (hψAD_n : ‖ψA_D‖ ≤ K_adj * (a₀ + 1) ^ k_adj)
    (hψAD_eq : ∀ U₁ U₂ : ouDomain ha₀, ψA₀ (-dilOp ha₀ U₁, -dilOp ha₀ U₂) = ψA_D (U₁, U₂)) :
    ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ G))‖ ≤
      (24 * Real.sqrt 2 * Kw * C_F0 * C_dr * (14400 * 10 ^ 5 * 480) +
        KN * C_G * C_dr + 192 * K_adj * KF * C_F0) *
        (a₀ + 1) ^ (max 319 (k_adj + 17)) * μ * P_b := by
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  let r₀ : ℝ := 1 / 32 * a₀
  have hr₀ : 0 < r₀ := by positivity
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [ha800]
  -- Exact spectral reconstruction `(geompairv4:reconstruction)` in `dom0Submodule ha₀`
  obtain ⟨h𝒯_right, h𝒯_left, _, _⟩ := redInv_package HR₀ hU₀ hRd₀ hr₀ hS0
  obtain ⟨hTF_mem, _⟩ := h𝒯_right F₀
  let TF_dom : (ouDomain ha₀).prod (ouDomain ha₀) := ⟨redInv R₀ r₀ F₀, hTF_mem⟩
  have hψSG_eq : ψS₀ (G : H₀) = ((γ : ℂ) / (lamS₀ : ℂ)) * ψS₀ F₀ := by
    have h1 := hψS₀_eig G
    rw [hLG, map_smul, smul_eq_mul] at h1
    have hlsC : (lamS₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlamS₀_ne
    rw [div_mul_eq_mul_div, eq_div_iff hlsC]
    linear_combination -h1
  have hG_rec_H : (G : H₀) =
      (((γ : ℂ) / (lamS₀ : ℂ)) * ψS₀ F₀) • (φS₀ : H₀) +
      ψA₀ (G : H₀) • (φA₀ : H₀) + (γ : ℂ) • (TF_dom : H₀) := by
    have h1 := h𝒯_left G
    rw [hLG, map_smul] at h1
    have h2 : (G : H₀) = rieszP R₀ 0 r₀ (G : H₀) + (γ : ℂ) • (TF_dom : H₀) := by
      change (G : H₀) = rieszP R₀ 0 r₀ (G : H₀) + (γ : ℂ) • redInv R₀ r₀ F₀
      rw [h1]; abel
    nth_rw 1 [h2]
    rw [hP0_split (G : H₀), hψSG_eq]
  have hG_rec_dom : dom0OfDom ha₀ G =
      (((γ : ℂ) / (lamS₀ : ℂ)) * ψS₀ F₀) • dom0OfDom ha₀ φS₀ +
      ψA₀ (G : H₀) • dom0OfDom ha₀ φA₀ + (γ : ℂ) • dom0OfDom ha₀ TF_dom :=
    dom0Incl_injective ha₀ (by
      simp only [dom0Incl_dom0OfDom, map_add, map_smul]
      exact hG_rec_H)
  -- Apply `ψA₀ ∘ (-dom0Dil ha₀)` linearly
  have hpair_eq : ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ G)) =
      (((γ : ℂ) / (lamS₀ : ℂ)) * ψS₀ F₀) * ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ φS₀)) +
      ψA₀ (G : H₀) * ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ φA₀)) +
      (γ : ℂ) * ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ TF_dom)) := by
    rw [hG_rec_dom, map_add, map_add, map_smul, map_smul, map_smul, neg_add, neg_add,
      ← smul_neg, ← smul_neg, ← smul_neg, map_add, map_add, map_smul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
  -- Reduced-inverse norm bound `‖redInv R₀ r₀‖ ≤ 32 * KF * (a₀ + 1)^16`
  have h𝒯_norm : ‖redInv R₀ r₀‖ ≤ 32 * KF * (a₀ + 1) ^ 16 := by
    have h1 := redInv_norm_le hr₀ hR_bd
    have h2 : KF * (a₀ + 1) ^ 16 / r₀ = 32 * KF * (a₀ + 1) ^ 16 / a₀ := by
      dsimp only [r₀]; field_simp [ha₀.ne']
    rw [h2] at h1
    exact h1.trans (div_le_self (by positivity) (by linarith only [ha800]))
  -- Adjoint graph identity on `TF_dom`: `ψA₀ (-dom0Dil (dom0OfDom TF_dom)) = ψA_D (redInv R₀ r₀ F₀)`
  have hTF_adj : ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ TF_dom)) = ψA_D (redInv R₀ r₀ F₀) := by
    let u₁ : ouDomain ha₀ := ⟨(TF_dom : H₀).1, (Submodule.mem_prod.mp TF_dom.2).1⟩
    let u₂ : ouDomain ha₀ := ⟨(TF_dom : H₀).2, (Submodule.mem_prod.mp TF_dom.2).2⟩
    have h1 : -dom0Dil ha₀ (dom0OfDom ha₀ TF_dom) = (-dilOp ha₀ u₁, -dilOp ha₀ u₂) := rfl
    rw [h1, hψAD_eq u₁ u₂]
  -- Bound each of the three terms
  have hinv_lamS : |lamS₀|⁻¹ ≤ 4 * P_b := by
    have hpos : 0 < 1 / (4 * P_b) := by positivity
    have h1 := inv_anti₀ hpos hlamS₀_Pb
    simpa only [one_div, inv_inv] using h1
  let D_out : ℕ := max 319 (k_adj + 17)
  have hp319 : (a₀ + 1) ^ 319 ≤ (a₀ + 1) ^ D_out := pow_le_pow_right₀ ha1 (le_max_left _ _)
  have hp311 : (a₀ + 1) ^ 311 ≤ (a₀ + 1) ^ D_out :=
    (pow_le_pow_right₀ ha1 (by norm_num)).trans hp319
  have hp_adj : (a₀ + 1) ^ (k_adj + 17) ≤ (a₀ + 1) ^ D_out := pow_le_pow_right₀ ha1 (le_max_right _ _)
  have hT1 : ‖(((γ : ℂ) / (lamS₀ : ℂ)) * ψS₀ F₀) * ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ φS₀))‖ ≤
      (24 * Real.sqrt 2 * Kw * C_F0 * C_dr * (14400 * 10 ^ 5 * 480)) * (a₀ + 1) ^ D_out * μ * P_b := by
    rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, div_eq_mul_inv]
    have hψSF : ‖ψS₀ F₀‖ ≤ Real.sqrt 2 * Kw * (a₀ + 1) ^ 18 * (C_F0 * (a₀ + 1) * P_b) :=
      (ψS₀.le_opNorm F₀).trans (mul_le_mul hψS₀_n hF0_n (norm_nonneg _) (by positivity))
    calc |γ| * |lamS₀|⁻¹ * ‖ψS₀ F₀‖ * ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ φS₀))‖
        ≤ (6 * μ) * (4 * P_b) * (Real.sqrt 2 * Kw * (a₀ + 1) ^ 18 * (C_F0 * (a₀ + 1) * P_b)) *
            (C_dr * (a₀ + 1) ^ 291 * μ) :=
          mul_le_mul (mul_le_mul (mul_le_mul hγ_bd hinv_lamS (inv_nonneg.mpr (abs_nonneg _)) (by positivity))
            hψSF (norm_nonneg _) (by positivity)) hdrS (norm_nonneg _) (by positivity)
      _ = 24 * Real.sqrt 2 * Kw * C_F0 * C_dr * (a₀ + 1) ^ 310 * (μ * P_b) * (μ * P_b) := by
          have hp : (a₀ + 1) ^ 18 * (a₀ + 1) * (a₀ + 1) ^ 291 = (a₀ + 1) ^ 310 := by
            rw [← pow_succ, ← pow_add]
          generalize (a₀ + 1) ^ 18 = P18 at hp ⊢
          generalize (a₀ + 1) ^ 291 = P291 at hp ⊢
          generalize (a₀ + 1) ^ 310 = P310 at hp ⊢
          rw [← hp]; ring
      _ ≤ 24 * Real.sqrt 2 * Kw * C_F0 * C_dr * (a₀ + 1) ^ 310 *
            (14400 * 10 ^ 5 * 480 * (a₀ + 1) ^ 9) * (μ * P_b) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμP (by positivity)) (by positivity)
      _ = (24 * Real.sqrt 2 * Kw * C_F0 * C_dr * (14400 * 10 ^ 5 * 480)) * (a₀ + 1) ^ 319 * μ * P_b := by
          have hp : (a₀ + 1) ^ 310 * (a₀ + 1) ^ 9 = (a₀ + 1) ^ 319 := (pow_add (a₀ + 1) 310 9).symm
          generalize (a₀ + 1) ^ 310 = P310 at hp ⊢
          generalize (a₀ + 1) ^ 9 = P9 at hp ⊢
          generalize (a₀ + 1) ^ 319 = P319 at hp ⊢
          rw [← hp]; ring
      _ ≤ (24 * Real.sqrt 2 * Kw * C_F0 * C_dr * (14400 * 10 ^ 5 * 480)) * (a₀ + 1) ^ D_out * μ * P_b :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp319 (by positivity)) hμ0) hPb0.le
  have hT2 : ‖ψA₀ (G : H₀) * ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ φA₀))‖ ≤
      (KN * C_G * C_dr) * (a₀ + 1) ^ D_out * μ * P_b := by
    rw [norm_mul]
    have hψAG : ‖ψA₀ (G : H₀)‖ ≤ KN * (a₀ + 1) ^ 19 * (C_G * (a₀ + 1) * P_b) :=
      (ψA₀.le_opNorm (G : H₀)).trans (mul_le_mul hψA₀_n hG_n (norm_nonneg _) (by positivity))
    calc ‖ψA₀ (G : H₀)‖ * ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ φA₀))‖
        ≤ (KN * (a₀ + 1) ^ 19 * (C_G * (a₀ + 1) * P_b)) * (C_dr * (a₀ + 1) ^ 291 * μ) :=
          mul_le_mul hψAG hdrA (norm_nonneg _) (by positivity)
      _ = (KN * C_G * C_dr) * (a₀ + 1) ^ 311 * μ * P_b := by
          have hp : (a₀ + 1) ^ 19 * (a₀ + 1) * (a₀ + 1) ^ 291 = (a₀ + 1) ^ 311 := by
            rw [← pow_succ, ← pow_add]
          generalize (a₀ + 1) ^ 19 = P19 at hp ⊢
          generalize (a₀ + 1) ^ 291 = P291 at hp ⊢
          generalize (a₀ + 1) ^ 311 = P311 at hp ⊢
          rw [← hp]; ring
      _ ≤ (KN * C_G * C_dr) * (a₀ + 1) ^ D_out * μ * P_b :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp311 (by positivity)) hμ0) hPb0.le
  have hT3 : ‖(γ : ℂ) * ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ TF_dom))‖ ≤
      (192 * K_adj * KF * C_F0) * (a₀ + 1) ^ D_out * μ * P_b := by
    rw [hTF_adj, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hTF : ‖ψA_D (redInv R₀ r₀ F₀)‖ ≤
        (K_adj * (a₀ + 1) ^ k_adj) * (32 * KF * (a₀ + 1) ^ 16 * (C_F0 * (a₀ + 1) * P_b)) :=
      (ψA_D.le_opNorm _).trans (mul_le_mul hψAD_n
        ((redInv R₀ r₀).le_opNorm F₀ |>.trans (mul_le_mul h𝒯_norm hF0_n (norm_nonneg _) (by positivity)))
        (norm_nonneg _) (by positivity))
    calc |γ| * ‖ψA_D (redInv R₀ r₀ F₀)‖
        ≤ (6 * μ) * ((K_adj * (a₀ + 1) ^ k_adj) * (32 * KF * (a₀ + 1) ^ 16 * (C_F0 * (a₀ + 1) * P_b))) :=
          mul_le_mul hγ_bd hTF (norm_nonneg _) (by positivity)
      _ = (192 * K_adj * KF * C_F0) * ((a₀ + 1) ^ k_adj * (a₀ + 1) ^ 17) * μ * P_b := by
          have hp : (a₀ + 1) ^ 16 * (a₀ + 1) = (a₀ + 1) ^ 17 := (pow_succ (a₀ + 1) 16).symm
          generalize (a₀ + 1) ^ k_adj = Pk
          generalize (a₀ + 1) ^ 16 = P16 at hp ⊢
          generalize (a₀ + 1) ^ 17 = P17 at hp ⊢
          rw [← hp]; ring
      _ = (192 * K_adj * KF * C_F0) * (a₀ + 1) ^ (k_adj + 17) * μ * P_b := by rw [← pow_add]
      _ ≤ (192 * K_adj * KF * C_F0) * (a₀ + 1) ^ D_out * μ * P_b :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp_adj (by positivity)) hμ0) hPb0.le
  rw [hpair_eq]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  linarith only [hT1, hT2, hT3]

end SpectralDG

/-! ### Section 5: Theorem `geompairv4:theorem` (`paper.txt` lines 16914–17030) -/

section GeomPairTheorem

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 2400000 in
/-- **Theorem `geompairv4:theorem`** (`paper.txt` lines 16914–17030, equations `(geompairv4:bounds)`
and `(geompairv4:reconstruction)`) — **100% unconditional for `ColdFamily K K'`**:
For fixed `ν ∈ [1/2, 1)` and `N₀ ≥ pocketN0`, there exist constants `C > 0`, `D : ℕ`, and `β_min`
such that for all `β₀ ≥ β_min`, at the actual central eigenpairs `(λ_s, φ_s, ψ_s)` and
`(λ_amp, φ_amp, ψ_amp)` and steady geometric column `F_a(β) = (-x f_β', -x w_β' - 2)` embedded
in the fixed base Gaussian space `X² = L²(m_{a₀})²`:
1. `t ↦ F_a(t)` is strongly differentiable at `β₀` in `X²` with exact geometric derivative
   `HasDerivAt Fa_fn (D Ṡ) β₀` (`D = -dom0Dil ha₀`), and
   `β₀ • deriv Fa_fn β₀ = D (β₀ • Ṡ) = D G - (β₀ ȧ / (2 a₀)) • D F_a`
   (using only first parameter derivatives of the family — no second derivatives of `G`, its
   normalization, or the spectral projections).
2. **Amplitude geometric pairings (`geompairv4:bounds`, part 1)**:
   `‖ψ_amp (D F_a)‖ + ‖ψ_amp (β₀ • deriv Fa_fn β₀)‖ ≤ C * (a₀ + 1)^D * μ₀ * P_b`
   (and `≤ 2 * C * (a₀ + 1)^D * μ₀ * Ps`), with individual bounds on both `D F_a` and `D G`.
3. **Weak-row geometric pairing (`geompairv4:bounds`, part 2)**:
   `‖ψ_s (β₀ • deriv Fa_fn β₀)‖ ≤ C * (a₀ + 1)^D * P_b` (and `≤ 2 * C * (a₀ + 1)^D * Ps`),
   via the adjoint-domain identity `ψ_s (D (β₀ • Ṡ)) = ψ_{s,D} (β₀ • Ṡ)`. -/
theorem geompairv4_theorem_family (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
      ∃ (ha₀ : 0 < (mZero K K' β₀ ν).2.2.2.1) (Pr₀ : CoupledProfile)
        (hS₀ : SteadyProfile (famA K K' ν β₀) (famMu K K' ν β₀) ν
          (asmF K K' β₀ ν (mZero K K' β₀ ν)) (asmF' K K' β₀ ν (mZero K K' β₀ ν))
          (asmW K K' β₀ ν (mZero K K' β₀ ν)) (asmW' K K' β₀ ν (mZero K K' β₀ ν)))
        (Ps lamS₀ lamA₀ : ℝ)
        (φS₀ φA₀ Sdot G : (ouDomain ha₀).prod (ouDomain ha₀))
        (ψS₀ ψA₀ : (Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)) →L[ℂ] ℂ)
        (Fa_fn : ℝ → Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β₀ ν).2.2.2.1)),
        let a₀ := (mZero K K' β₀ ν).2.2.2.1
        let P_b := Pstar a₀
        let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
        let L₀ := coupledLin ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm
          (Pr₀.Cm (lt_of_lt_of_le (by norm_num) hν1))
          (Pr₀.Rm (lt_of_lt_of_le (by norm_num) hν1))
        let Fa₀ : (ouDomain ha₀).prod (ouDomain ha₀) :=
          ⟨(hS₀.cnFaU.toH ha₀, hS₀.cnFaV.toH ha₀),
            Submodule.mem_prod.mpr ⟨hS₀.cnFaU.mem_ouDomain ha₀, hS₀.cnFaV.mem_ouDomain ha₀⟩⟩
        0 < β₀ ∧ 0 < Ps ∧ 0 < P_b ∧ Ps ≤ 2 * P_b ∧ P_b ≤ 2 * Ps ∧
        -- Actual central profile and eigenpair properties
        Pr₀.E = profE K K' β₀ ν (mZero K K' β₀ ν) ∧
        Pr₀.μ = mMu K ν a₀ (mZero K K' β₀ ν).2.2.1 ∧
        (∀ x, Pr₀.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x *
          asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) ∧
        0 < Pr₀.μ ∧ lamS₀ < 0 ∧ 0 < lamA₀ ∧ lamS₀ ≠ lamA₀ ∧
        L₀ φS₀ = (lamS₀ : ℂ) • (φS₀ : H₀) ∧
        ‖(φS₀ : H₀).1‖ ^ 2 + ‖(φS₀ : H₀).2‖ ^ 2 = 1 ∧ star (φS₀ : H₀) = φS₀ ∧
        L₀ φA₀ = (lamA₀ : ℂ) • (φA₀ : H₀) ∧
        ouRep ha₀ (φA₀ : H₀).1 0 = 1 ∧ star (φA₀ : H₀) = φA₀ ∧
        ψS₀ (φS₀ : H₀) = 1 ∧ ψS₀ (φA₀ : H₀) = 0 ∧
        ψA₀ (φS₀ : H₀) = 0 ∧ ψA₀ (φA₀ : H₀) = 1 ∧
        (∀ U : (ouDomain ha₀).prod (ouDomain ha₀), ψS₀ (L₀ U) = (lamS₀ : ℂ) * ψS₀ (U : H₀)) ∧
        (∀ U : (ouDomain ha₀).prod (ouDomain ha₀), ψA₀ (L₀ U) = (lamA₀ : ℂ) * ψA₀ (U : H₀)) ∧
        -- Family column `G`, geometric column map `Fa_fn`, and strong `X²` differentiability
        Fa_fn β₀ = (Fa₀ : H₀) ∧
        (∀ b ∈ ball β₀ (β₀ / 2),
          ∃ hSb : SteadyProfile (famA K K' ν b) (famMu K K' ν b) ν
            (asmF K K' b ν (mZero K K' b ν)) (asmF' K K' b ν (mZero K K' b ν))
            (asmW K K' b ν (mZero K K' b ν)) (asmW' K K' b ν (mZero K K' b ν)),
            Fa_fn b = (hSb.cnFaU.toH ha₀, hSb.cnFaV.toH ha₀)) ∧
        (G : H₀) = (β₀ : ℂ) • (Sdot : H₀) +
          ((β₀ * deriv (famA K K' ν) β₀ / (2 * a₀) : ℝ) : ℂ) • (Fa₀ : H₀) ∧
        HasDerivAt Fa_fn (-dom0Dil ha₀ (dom0OfDom ha₀ Sdot)) β₀ ∧
        β₀ • deriv Fa_fn β₀ = -dom0Dil ha₀ (dom0OfDom ha₀ ((β₀ : ℂ) • Sdot)) ∧
        β₀ • deriv Fa_fn β₀ =
          -dom0Dil ha₀ (dom0OfDom ha₀ G) -
            ((β₀ * deriv (famA K K' ν) β₀ / (2 * a₀) : ℝ) : ℂ) •
              (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀)) ∧
        -- Equation `(geompairv4:bounds)`: amplitude pairings and weak-row bound (`P_b` and `Ps`)
        ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀))‖ ≤ C * (a₀ + 1) ^ D * Pr₀.μ * P_b ∧
        ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ G))‖ ≤ C * (a₀ + 1) ^ D * Pr₀.μ * P_b ∧
        ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀))‖ + ‖ψA₀ (β₀ • deriv Fa_fn β₀)‖ ≤
          C * (a₀ + 1) ^ D * Pr₀.μ * P_b ∧
        ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀))‖ + ‖ψA₀ (β₀ • deriv Fa_fn β₀)‖ ≤
          2 * C * (a₀ + 1) ^ D * Pr₀.μ * Ps ∧
        ‖ψS₀ (β₀ • deriv Fa_fn β₀)‖ ≤ C * (a₀ + 1) ^ D * P_b ∧
        ‖ψS₀ (β₀ • deriv Fa_fn β₀)‖ ≤ 2 * C * (a₀ + 1) ^ D * Ps := by
  -- Gather ONLY 4 modular upstream bundles (fast kernel `whnf`!)
  obtain ⟨_, _, _, _, Kw, KN, _, _, _, _, _, _, _, _, _, hKw0, hKN0, _, β_wg, hwg⟩ :=
    weakgaugev4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨K_adj, k_adj, hKadj0, β_adj, hadj⟩ :=
    central_rows_real_and_Dstar_family hF hν1 hν2 hN₀
  obtain ⟨C_Sd, C_Fa, C_F0, C_G, hCSd0, _, hCF00, hCG0, β_Fa, hFa_fam⟩ :=
    geompairv4_Fa_deriv_family hF hν1 hν2
  obtain ⟨C_DFa, C_dr, KF, hCDFa0, hCdr0, hKF0, β_ap, hap⟩ :=
    geompairv4_amp_pairings_family hF hν1 hν2 hN₀
  obtain ⟨C_DG, hCDG_def⟩ : ∃ x : ℝ, x =
      24 * Real.sqrt 2 * Kw * C_F0 * C_dr * (14400 * 10 ^ 5 * 480) +
        KN * C_G * C_dr + 192 * K_adj * KF * C_F0 := ⟨_, rfl⟩
  obtain ⟨C, hC_def⟩ : ∃ x : ℝ, x = max (2 * C_DFa + C_DG) (K_adj * C_Sd) + 1 := ⟨_, rfl⟩
  obtain ⟨D, hD_def⟩ : ∃ k : ℕ, k = max 319 (k_adj + 17) := ⟨_, rfl⟩
  have hCDG0 : 0 ≤ C_DG := by rw [hCDG_def]; positivity
  have hC0 : 0 < C := by rw [hC_def]; positivity
  let β_min : ℝ := max (max β_wg β_adj) (max β_Fa β_ap)
  refine ⟨C, D, hC0, β_min, fun β₀ hβ₀ => ?_⟩
  have hβ_wg : β_wg ≤ β₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hβ₀)
  have hβ_adj : β_adj ≤ β₀ := (le_max_right _ _).trans ((le_max_left _ _).trans hβ₀)
  have hβ_Fa : β_Fa ≤ β₀ := (le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)
  have hβ_ap : β_ap ≤ β₀ := (le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)
  obtain ⟨ha₀, Pr₀, _, _, _, _, _, ψ_s_phys, lamS₀, lamA₀, φS₀, φA₀, ψA₀,
    _, ha800, hPE₀, hPμ₀, hPF₀, _, _, hPμ₀_pos, hPμ₀_le1,
    hlamS₀_neg, hlamS₀_le1, hlamA₀_pos, hlamA₀_le1, hlam_ne, _, _,
    hφS₀_eig, hφS₀_hilb, hφS₀_star, _, _, hφA₀_eig, hφA₀_0, hφA₀_star,
    hψS₀_1, hψS₀_A, hψA₀_S, hψA₀_1, hψS₀_n, hψA₀_n, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hψS₀_eig, hψA₀_eig⟩ :=
    hwg β₀ hβ_wg
  let ψS₀ := ψ_s_phys β₀
  obtain ⟨_, _, ψS_D, ψA_D, hψSD_n, hψAD_n, hψSD_eq, hψAD_eq⟩ :=
    hadj β₀ hβ_adj ha₀ Pr₀ lamS₀ lamA₀ φS₀ φA₀ ψS₀ ψA₀
      ha800 hPE₀ hPμ₀ hPF₀ hPμ₀_le1 hlamS₀_neg hlamS₀_le1 hlamA₀_pos hlamA₀_le1 hlam_ne
      hφS₀_eig hφS₀_hilb hφS₀_star hφA₀_eig hφA₀_0 hφA₀_star
      hψS₀_1 hψS₀_A hψA₀_S hψA₀_1 hψS₀_eig hψA₀_eig
  obtain ⟨_, hS₀, Fa_fn, hβ₀0, _, _, hc0, hc1, hγ_bd, hFa_at, hFa_ball, _, hF0_n, hFa_P⟩ :=
    hFa_fam β₀ hβ_Fa
  obtain ⟨_, _, Sdot, G, _, hG_eq, hLG, hFa_hd, hSdot_bd, hG_bd⟩ :=
    hFa_P Pr₀ hPE₀ hPF₀ hPμ₀
  obtain ⟨R₀, Ps, hPs0, hPb0, hPs_le_2Pb, hPb_le_2Ps, HR₀, hU₀, hRd₀, hS0, hR_bd,
    hP0_split, hlamS₀_Pb, hμP_0, hDFa_bd, hdrS, hdrA⟩ :=
    hap β₀ hβ_ap ha₀ Pr₀ hS₀ lamS₀ lamA₀ φS₀ φA₀ ψS₀ ψA₀
      ha800 hPE₀ hPμ₀ hPF₀ hPμ₀_pos hlamS₀_neg hlamS₀_le1 hlamA₀_pos hlamA₀_le1 hlam_ne
      hφS₀_eig hφS₀_hilb hφS₀_star hφA₀_eig hφA₀_0 hφA₀_star
      hψS₀_1 hψS₀_A hψA₀_S hψA₀_1 hψS₀_eig hψA₀_eig
  let a₀ : ℝ := (mZero K K' β₀ ν).2.2.2.1
  let P_b : ℝ := Pstar a₀
  let H₀ := Lp ℂ 2 (ouMeasure a₀) × Lp ℂ 2 (ouMeasure a₀)
  let Fa₀ : (ouDomain ha₀).prod (ouDomain ha₀) :=
    ⟨(hS₀.cnFaU.toH ha₀, hS₀.cnFaV.toH ha₀),
      Submodule.mem_prod.mpr ⟨hS₀.cnFaU.mem_ouDomain ha₀, hS₀.cnFaV.mem_ouDomain ha₀⟩⟩
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [ha800]
  -- Exact physical derivative identities for `β₀ • deriv Fa_fn β₀`
  have hβFa_eq1 : β₀ • deriv Fa_fn β₀ = -dom0Dil ha₀ (dom0OfDom ha₀ ((β₀ : ℂ) • Sdot)) := by
    rw [hFa_hd.deriv]
    have hsc : dom0OfDom ha₀ ((β₀ : ℂ) • Sdot) = (β₀ : ℂ) • dom0OfDom ha₀ Sdot :=
      dom0Incl_injective ha₀ (by rw [dom0Incl_dom0OfDom, map_smul, dom0Incl_dom0OfDom]; rfl)
    rw [hsc, (dom0Dil ha₀).map_smul, ← smul_neg,
      ← IsScalarTower.algebraMap_smul ℂ β₀ (-dom0Dil ha₀ (dom0OfDom ha₀ Sdot)), Complex.coe_algebraMap]
  have hβFa_eq2 : β₀ • deriv Fa_fn β₀ =
      -dom0Dil ha₀ (dom0OfDom ha₀ G) -
        ((β₀ * deriv (famA K K' ν) β₀ / (2 * a₀) : ℝ) : ℂ) •
          (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀)) := by
    rw [hβFa_eq1]
    have hdom_eq : dom0OfDom ha₀ ((β₀ : ℂ) • Sdot) =
        dom0OfDom ha₀ G - ((β₀ * deriv (famA K K' ν) β₀ / (2 * a₀) : ℝ) : ℂ) • dom0OfDom ha₀ Fa₀ :=
      dom0Incl_injective ha₀ (by
        simp only [dom0Incl_dom0OfDom, map_sub, map_smul]
        change (β₀ : ℂ) • (Sdot : H₀) = (G : H₀) - _
        rw [hG_eq]; abel)
    rw [hdom_eq, (dom0Dil ha₀).map_sub, (dom0Dil ha₀).map_smul, neg_sub, smul_neg,
      sub_neg_eq_add, sub_eq_add_neg, add_comm]
  -- Part 2 bound: `‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ G))‖ ≤ C_DG * (a₀ + 1)^D * Pr₀.μ * P_b`
  have hγ_bd' : |β₀ * (famMu K K' ν β₀ * deriv (famA K K' ν) β₀ / a₀ - deriv (famMu K K' ν) β₀)| ≤
      6 * Pr₀.μ := by
    have hμe : Pr₀.μ = famMu K K' ν β₀ := hPμ₀
    rw [hμe]
    exact hγ_bd
  have hDG_raw : ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ G))‖ ≤ C_DG * (a₀ + 1) ^ D * Pr₀.μ * P_b := by
    rw [hCDG_def, hD_def]
    exact geompairv4_DG_at ha₀ ha800 hPμ₀_pos.le hPb0 hKw0 hKN0 hCF00 hCG0 hCdr0 hKadj0 hKF0
      HR₀ hU₀ hRd₀ hS0 hR_bd hlamS₀_neg.ne hlamS₀_Pb hP0_split hψS₀_eig hLG
      hγ_bd' hψS₀_n hψA₀_n hF0_n hG_bd hμP_0 hdrS hdrA hψAD_n hψAD_eq
  -- Collect all bounds into `(C, D)`
  have hp272 : (a₀ + 1) ^ 272 ≤ (a₀ + 1) ^ D := by
    rw [hD_def]; exact (pow_le_pow_right₀ ha1 (by norm_num)).trans (pow_le_pow_right₀ ha1 (le_max_left _ _))
  have hp_w : (a₀ + 1) ^ (k_adj + 1) ≤ (a₀ + 1) ^ D := by
    rw [hD_def]; exact (pow_le_pow_right₀ ha1 (by omega)).trans (pow_le_pow_right₀ ha1 (le_max_right _ _))
  have hDFa_D : ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀))‖ ≤ C_DFa * (a₀ + 1) ^ D * Pr₀.μ * P_b :=
    hDFa_bd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp272 hCDFa0) hPμ₀_pos.le) hPb0.le)
  have hC_ge1 : 2 * C_DFa + C_DG ≤ C := by rw [hC_def]; linarith only [le_max_left (2 * C_DFa + C_DG) (K_adj * C_Sd)]
  have hC_ge2 : K_adj * C_Sd ≤ C := by rw [hC_def]; linarith only [le_max_right (2 * C_DFa + C_DG) (K_adj * C_Sd)]
  have hDFa_C : ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀))‖ ≤ C * (a₀ + 1) ^ D * Pr₀.μ * P_b :=
    hDFa_D.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hC_ge1, hCDFa0, hCDG0]) (by positivity)) hPμ₀_pos.le) hPb0.le)
  have hDG_C : ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ G))‖ ≤ C * (a₀ + 1) ^ D * Pr₀.μ * P_b :=
    hDG_raw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hC_ge1, hCDFa0, hCDG0]) (by positivity)) hPμ₀_pos.le) hPb0.le)
  have hamp_sum_Pb : ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀))‖ + ‖ψA₀ (β₀ • deriv Fa_fn β₀)‖ ≤
      C * (a₀ + 1) ^ D * Pr₀.μ * P_b := by
    have hdot_le : ‖ψA₀ (β₀ • deriv Fa_fn β₀)‖ ≤ (C_DG + C_DFa) * (a₀ + 1) ^ D * Pr₀.μ * P_b := by
      rw [hβFa_eq2, map_sub, map_smul, smul_eq_mul]
      calc ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ G)) -
              ((β₀ * deriv (famA K K' ν) β₀ / (2 * a₀) : ℝ) : ℂ) *
                ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀))‖
          ≤ ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ G))‖ +
              |β₀ * deriv (famA K K' ν) β₀ / (2 * a₀)| * ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀))‖ := by
            refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ C_DG * (a₀ + 1) ^ D * Pr₀.μ * P_b + 1 * (C_DFa * (a₀ + 1) ^ D * Pr₀.μ * P_b) := by
            refine add_le_add hDG_raw ?_
            rw [abs_of_nonneg hc0]
            exact mul_le_mul hc1 hDFa_D (norm_nonneg _) zero_le_one
        _ = (C_DG + C_DFa) * (a₀ + 1) ^ D * Pr₀.μ * P_b := by ring
    calc ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀))‖ + ‖ψA₀ (β₀ • deriv Fa_fn β₀)‖
        ≤ C_DFa * (a₀ + 1) ^ D * Pr₀.μ * P_b + (C_DG + C_DFa) * (a₀ + 1) ^ D * Pr₀.μ * P_b :=
          add_le_add hDFa_D hdot_le
      _ = (2 * C_DFa + C_DG) * (a₀ + 1) ^ D * Pr₀.μ * P_b := by ring
      _ ≤ C * (a₀ + 1) ^ D * Pr₀.μ * P_b :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_ge1 (by positivity)) hPμ₀_pos.le) hPb0.le
  -- Weak-row bound via adjoint-domain identity `ψS₀ (D (β₀ • Sdot)) = ψS_D (β₀ • Sdot)`
  have hweak_Pb : ‖ψS₀ (β₀ • deriv Fa_fn β₀)‖ ≤ C * (a₀ + 1) ^ D * P_b := by
    rw [hβFa_eq1]
    let βS := (β₀ : ℂ) • Sdot
    let u₁ : ouDomain ha₀ := ⟨(βS : H₀).1, (Submodule.mem_prod.mp βS.2).1⟩
    let u₂ : ouDomain ha₀ := ⟨(βS : H₀).2, (Submodule.mem_prod.mp βS.2).2⟩
    have h1 : -dom0Dil ha₀ (dom0OfDom ha₀ βS) = (-dilOp ha₀ u₁, -dilOp ha₀ u₂) := rfl
    rw [h1, hψSD_eq u₁ u₂]
    have h2 : ((u₁, u₂) : H₀) = (β₀ : ℂ) • (Sdot : H₀) := rfl
    rw [h2]
    calc ‖ψS_D ((β₀ : ℂ) • (Sdot : H₀))‖
        ≤ ‖ψS_D‖ * ‖(β₀ : ℂ) • (Sdot : H₀)‖ := ψS_D.le_opNorm _
      _ ≤ (K_adj * (a₀ + 1) ^ k_adj) * (C_Sd * (a₀ + 1) * P_b) :=
          mul_le_mul hψSD_n hSdot_bd (norm_nonneg _) (by positivity)
      _ = (K_adj * C_Sd) * ((a₀ + 1) ^ k_adj * (a₀ + 1)) * P_b := by ring
      _ = (K_adj * C_Sd) * (a₀ + 1) ^ (k_adj + 1) * P_b := by rw [← pow_succ]
      _ ≤ C * (a₀ + 1) ^ D * P_b :=
          mul_le_mul_of_nonneg_right (mul_le_mul hC_ge2 hp_w (by positivity) hC0.le) hPb0.le
  have hamp_sum_Ps : ‖ψA₀ (-dom0Dil ha₀ (dom0OfDom ha₀ Fa₀))‖ + ‖ψA₀ (β₀ • deriv Fa_fn β₀)‖ ≤
      2 * C * (a₀ + 1) ^ D * Pr₀.μ * Ps :=
    hamp_sum_Pb.trans (by
      have hnn : 0 ≤ C * (a₀ + 1) ^ D * Pr₀.μ := by positivity
      calc C * (a₀ + 1) ^ D * Pr₀.μ * P_b
          ≤ C * (a₀ + 1) ^ D * Pr₀.μ * (2 * Ps) := mul_le_mul_of_nonneg_left hPb_le_2Ps hnn
        _ = 2 * C * (a₀ + 1) ^ D * Pr₀.μ * Ps := by ring)
  have hweak_Ps : ‖ψS₀ (β₀ • deriv Fa_fn β₀)‖ ≤ 2 * C * (a₀ + 1) ^ D * Ps :=
    hweak_Pb.trans (by
      have hnn : 0 ≤ C * (a₀ + 1) ^ D := by positivity
      calc C * (a₀ + 1) ^ D * P_b
          ≤ C * (a₀ + 1) ^ D * (2 * Ps) := mul_le_mul_of_nonneg_left hPb_le_2Ps hnn
        _ = 2 * C * (a₀ + 1) ^ D * Ps := by ring)
  exact ⟨ha₀, Pr₀, hS₀, Ps, lamS₀, lamA₀, φS₀, φA₀, Sdot, G, ψS₀, ψA₀, Fa_fn,
    hβ₀0, hPs0, hPb0, hPs_le_2Pb, hPb_le_2Ps,
    hPE₀, hPμ₀, hPF₀, hPμ₀_pos, hlamS₀_neg, hlamA₀_pos, hlam_ne,
    hφS₀_eig, hφS₀_hilb, hφS₀_star, hφA₀_eig, hφA₀_0, hφA₀_star,
    hψS₀_1, hψS₀_A, hψA₀_S, hψA₀_1, hψS₀_eig, hψA₀_eig,
    hFa_at, hFa_ball, hG_eq, hFa_hd, hβFa_eq1, hβFa_eq2,
    hDFa_C, hDG_C, hamp_sum_Pb, hamp_sum_Ps, hweak_Pb, hweak_Ps⟩

end GeomPairTheorem

end ThermoBlowup.Wave2
