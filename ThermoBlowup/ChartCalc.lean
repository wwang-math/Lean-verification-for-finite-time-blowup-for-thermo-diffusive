import ThermoBlowup.ExactField
import Mathlib.Analysis.Calculus.FDeriv.Partial

/-!
# `C¹` dependence on the chart variables

The functions of Proposition `rc9:chart`(a) depend on a parameter `θ` (continuously) and on the chart variables `p ∈ E`
(as `C¹` functions whose derivative is continuous in `(θ, p)`).

* `SC1 Ω f f'`: `f(θ, p)` with values in a Banach space, `f' = ∂_pf`, both continuous on `Ω ⊂ Θ × E`;
* `XC1 Ω g g'`: the same for fields `g(θ, p, x)`, `x ≥ 0`, with continuity in all variables;
* `XC1.toLp`: a field with locally uniform polynomial bounds is `SC1` with values in `L²(e^{−bx²/2}dx)`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.ChartC1

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes ThermoBlowup.Reg
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol

variable {Θ : Type*} [TopologicalSpace Θ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### Functions of `(θ, p)` -/

/-- `f(θ, p)` is continuous on `Ω`, differentiable in `p` with derivative `f'`, and `f'` is continuous on `Ω`. -/
structure SC1 (Ω : Set (Θ × E)) (f : Θ → E → F) (f' : Θ → E → E →L[ℝ] F) : Prop where
  cont : ContinuousOn (fun q : Θ × E => f q.1 q.2) Ω
  der : ∀ q ∈ Ω, HasFDerivAt (f q.1) (f' q.1 q.2) q.2
  contD : ContinuousOn (fun q : Θ × E => f' q.1 q.2) Ω

/-- `C¹` on an open set: differentiable with a continuous derivative. -/
lemma contDiffOn_one_iff_open {f : E → F} {V : Set E} (hV : IsOpen V) :
    ContDiffOn ℝ 1 f V ↔ DifferentiableOn ℝ f V ∧ ContinuousOn (fderiv ℝ f) V := by
  have h := contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (f := f) (n := 0) hV
  rw [zero_add] at h
  rw [h, contDiffOn_zero]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun h0 => absurd h0 (by simp), h.2⟩⟩

/-- The sections of `Ω` over `θ` are open. -/
def SecOpen (Ω : Set (Θ × E)) : Prop := ∀ q ∈ Ω, ∀ᶠ p in 𝓝 q.2, (q.1, p) ∈ Ω

namespace SC1

variable {Ω : Set (Θ × E)}

lemma mono {Ω' : Set (Θ × E)} {f : Θ → E → F} {f' : Θ → E → E →L[ℝ] F} (h : SC1 Ω f f') (hs : Ω' ⊆ Ω) :
    SC1 Ω' f f' := ⟨h.cont.mono hs, fun q hq => h.der q (hs hq), h.contD.mono hs⟩

lemma add {f g : Θ → E → F} {f' g' : Θ → E → E →L[ℝ] F} (hf : SC1 Ω f f') (hg : SC1 Ω g g') :
    SC1 Ω (fun θ p => f θ p + g θ p) (fun θ p => f' θ p + g' θ p) :=
  ⟨hf.cont.add hg.cont, fun q hq => (hf.der q hq).fun_add (hg.der q hq), hf.contD.add hg.contD⟩

lemma sub {f g : Θ → E → F} {f' g' : Θ → E → E →L[ℝ] F} (hf : SC1 Ω f f') (hg : SC1 Ω g g') :
    SC1 Ω (fun θ p => f θ p - g θ p) (fun θ p => f' θ p - g' θ p) :=
  ⟨hf.cont.sub hg.cont, fun q hq => (hf.der q hq).fun_sub (hg.der q hq), hf.contD.sub hg.contD⟩

lemma mul {f g : Θ → E → ℝ} {f' g' : Θ → E → E →L[ℝ] ℝ} (hf : SC1 Ω f f') (hg : SC1 Ω g g') :
    SC1 Ω (fun θ p => f θ p * g θ p) (fun θ p => f θ p • g' θ p + g θ p • f' θ p) :=
  ⟨hf.cont.mul hg.cont, fun q hq => (hf.der q hq).mul (hg.der q hq),
    (hf.cont.smul hg.contD).add (hg.cont.smul hf.contD)⟩

lemma const (c : F) : SC1 Ω (fun _ _ => c) (fun _ _ => 0) :=
  ⟨continuousOn_const, fun q _ => hasFDerivAt_const c q.2, continuousOn_const⟩

/-- A `C¹` function of `p` alone. -/
lemma of_contDiffOn {f : E → F} {V : Set E} (hV : IsOpen V) (hf : ContDiffOn ℝ 1 f V) (hΩ : ∀ q ∈ Ω, q.2 ∈ V) :
    SC1 Ω (fun _ p => f p) (fun _ p => fderiv ℝ f p) := by
  have h1 := (contDiffOn_one_iff_open hV).mp hf
  refine ⟨hf.continuousOn.comp continuousOn_snd hΩ, fun q hq => ?_, h1.2.comp continuousOn_snd hΩ⟩
  exact ((h1.1 q.2 (hΩ q hq)).differentiableAt (hV.mem_nhds (hΩ q hq))).hasFDerivAt

/-- Composition with a continuous linear map. -/
lemma clm (L : F →L[ℝ] G) {f : Θ → E → F} {f' : Θ → E → E →L[ℝ] F} (hf : SC1 Ω f f') :
    SC1 Ω (fun θ p => L (f θ p)) (fun θ p => L.comp (f' θ p)) :=
  ⟨L.continuous.comp_continuousOn hf.cont, fun q hq => L.hasFDerivAt.comp q.2 (hf.der q hq),
    (ContinuousLinearMap.compL ℝ E F G L).continuous.comp_continuousOn hf.contD⟩

/-- Application of an operator-valued to a vector-valued function. -/
lemma clm_apply {f : Θ → E → F →L[ℝ] G} {f' : Θ → E → E →L[ℝ] F →L[ℝ] G} {u : Θ → E → F}
    {u' : Θ → E → E →L[ℝ] F} (hf : SC1 Ω f f') (hu : SC1 Ω u u') :
    SC1 Ω (fun θ p => f θ p (u θ p)) (fun θ p => (f θ p).comp (u' θ p) + (f' θ p).flip (u θ p)) := by
  refine ⟨hf.cont.clm_apply hu.cont, fun q hq => (hf.der q hq).clm_apply (hu.der q hq), ?_⟩
  refine ContinuousOn.add (hf.cont.clm_comp hu.contD) ?_
  exact ((ContinuousLinearMap.flipₗᵢ ℝ E F G).continuous.comp_continuousOn hf.contD).clm_apply hu.cont

/-- Pairs. -/
lemma prodMk {f : Θ → E → F} {f' : Θ → E → E →L[ℝ] F} {g : Θ → E → G} {g' : Θ → E → E →L[ℝ] G}
    (hf : SC1 Ω f f') (hg : SC1 Ω g g') : SC1 Ω (fun θ p => (f θ p, g θ p)) (fun θ p => (f' θ p).prod (g' θ p)) := by
  refine ⟨hf.cont.prodMk hg.cont, fun q hq => (hf.der q hq).prodMk (hg.der q hq), ?_⟩
  exact (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E) (F := F) (G := G) ℝ).continuous.comp_continuousOn
    (hf.contD.prodMk hg.contD)

/-- The property is local and does not see changes of the function that keep it near each point of `Ω`. -/
lemma of_local {f : Θ → E → F}
    (h : ∀ q₀ ∈ Ω, ∃ (U : Set (Θ × E)) (g : Θ → E → F) (g' : Θ → E → E →L[ℝ] F), U ∈ 𝓝[Ω] q₀ ∧ SecOpen (U ∩ Ω) ∧
      SC1 (U ∩ Ω) g g' ∧ ∀ q ∈ U ∩ Ω, f q.1 q.2 = g q.1 q.2) :
    SC1 Ω f (fun θ p => fderiv ℝ (f θ) p) := by
  have key : ∀ q₀ ∈ Ω, ∃ (U : Set (Θ × E)) (g : Θ → E → F) (g' : Θ → E → E →L[ℝ] F), U ∈ 𝓝[Ω] q₀ ∧ q₀ ∈ U ∩ Ω ∧
      SC1 (U ∩ Ω) g g' ∧ (∀ q ∈ U ∩ Ω, f q.1 q.2 = g q.1 q.2) ∧
      ∀ q ∈ U ∩ Ω, HasFDerivAt (f q.1) (g' q.1 q.2) q.2 := by
    intro q₀ h₀
    obtain ⟨U, g, g', hU, hsU, hg, he⟩ := h q₀ h₀
    refine ⟨U, g, g', hU, ⟨mem_of_mem_nhdsWithin h₀ hU, h₀⟩, hg, he, fun q hq => ?_⟩
    refine (hg.der q hq).congr_of_eventuallyEq ?_
    filter_upwards [hsU q hq] with p hp
    exact he (q.1, p) hp
  refine ⟨fun q₀ h₀ => ?_, fun q₀ h₀ => ?_, fun q₀ h₀ => ?_⟩
  · obtain ⟨U, g, g', hU, hm, hg, he, -⟩ := key q₀ h₀
    have h1 : ContinuousWithinAt (fun q : Θ × E => g q.1 q.2) Ω q₀ :=
      (hg.cont q₀ hm).mono_of_mem_nhdsWithin (inter_mem hU self_mem_nhdsWithin)
    refine h1.congr_of_eventuallyEq ?_ (he q₀ hm)
    filter_upwards [hU, self_mem_nhdsWithin] with q a b
    exact he q ⟨a, b⟩
  · obtain ⟨U, g, g', hU, hm, hg, he, hd⟩ := key q₀ h₀
    exact (hd q₀ hm).differentiableAt.hasFDerivAt
  · obtain ⟨U, g, g', hU, hm, hg, he, hd⟩ := key q₀ h₀
    have h1 : ContinuousWithinAt (fun q : Θ × E => g' q.1 q.2) Ω q₀ :=
      (hg.contD q₀ hm).mono_of_mem_nhdsWithin (inter_mem hU self_mem_nhdsWithin)
    refine h1.congr_of_eventuallyEq ?_ (hd q₀ hm).fderiv
    filter_upwards [hU, self_mem_nhdsWithin] with q a b
    exact (hd q ⟨a, b⟩).fderiv

/-- The three conclusions used in `rc9:chart`. -/
lemma concl {f : Θ → E → F} {f' : Θ → E → E →L[ℝ] F} (hs : SecOpen Ω) (h : SC1 Ω f f') :
    ContinuousOn (fun q : Θ × E => f q.1 q.2) Ω ∧ ContinuousOn (fun q : Θ × E => fderiv ℝ (f q.1) q.2) Ω ∧
      ∀ θ : Θ, ContDiffOn ℝ 1 (f θ) {p | (θ, p) ∈ Ω} := by
  have e : ∀ q ∈ Ω, fderiv ℝ (f q.1) q.2 = f' q.1 q.2 := fun q hq => (h.der q hq).fderiv
  refine ⟨h.cont, h.contD.congr e, fun θ => ?_⟩
  have hO : IsOpen {p | (θ, p) ∈ Ω} := isOpen_iff_mem_nhds.mpr fun p hp => hs (θ, p) hp
  refine (contDiffOn_one_iff_open hO).mpr
    ⟨fun p hp => (h.der (θ, p) hp).differentiableAt.differentiableWithinAt, ?_⟩
  refine ContinuousOn.congr ?_ fun p hp => e (θ, p) hp
  exact h.contD.comp (f := fun p : E => (θ, p)) (by fun_prop) fun p hp => hp

end SC1

/-! ### Fields `g(θ, p, x)` -/

/-- A field that is continuous in `(θ, p, x)`, `x ≥ 0`, together with its derivative in `p`. -/
structure XC1 (Ω : Set (Θ × E)) (g : Θ → E → ℝ → ℝ) (g' : Θ → E → ℝ → E →L[ℝ] ℝ) : Prop where
  cont : ContinuousOn (fun q : (Θ × E) × ℝ => g q.1.1 q.1.2 q.2) (Ω ×ˢ Ici 0)
  der : ∀ q ∈ Ω, ∀ x, 0 ≤ x → HasFDerivAt (fun p => g q.1 p x) (g' q.1 q.2 x) q.2
  contD : ContinuousOn (fun q : (Θ × E) × ℝ => g' q.1.1 q.1.2 q.2) (Ω ×ˢ Ici 0)

/-- Locally uniform polynomial bounds in `x` for a field and its derivative. -/
def LocPoly (Ω : Set (Θ × E)) (g : Θ → E → ℝ → ℝ) (g' : Θ → E → ℝ → E →L[ℝ] ℝ) : Prop :=
  ∀ q₀ ∈ Ω, ∃ (A : ℝ) (k : ℕ), 0 ≤ A ∧ ∀ᶠ q in 𝓝[Ω] q₀, ∀ x, 0 ≤ x →
    |g q.1 q.2 x| ≤ A * (1 + x) ^ k ∧ ‖g' q.1 q.2 x‖ ≤ A * (1 + x) ^ k

lemma mapsFst' (Ω : Set (Θ × E)) : MapsTo (Prod.fst : (Θ × E) × ℝ → Θ × E) (Ω ×ˢ Ici (0 : ℝ)) Ω := fun _ hq => hq.1

namespace XC1

variable {Ω : Set (Θ × E)} {g h : Θ → E → ℝ → ℝ} {g' h' : Θ → E → ℝ → E →L[ℝ] ℝ}

lemma add (hg : XC1 Ω g g') (hh : XC1 Ω h h') :
    XC1 Ω (fun θ p x => g θ p x + h θ p x) (fun θ p x => g' θ p x + h' θ p x) :=
  ⟨hg.cont.add hh.cont, fun q hq x hx => (hg.der q hq x hx).fun_add (hh.der q hq x hx), hg.contD.add hh.contD⟩

lemma sub (hg : XC1 Ω g g') (hh : XC1 Ω h h') :
    XC1 Ω (fun θ p x => g θ p x - h θ p x) (fun θ p x => g' θ p x - h' θ p x) :=
  ⟨hg.cont.sub hh.cont, fun q hq x hx => (hg.der q hq x hx).fun_sub (hh.der q hq x hx), hg.contD.sub hh.contD⟩

lemma mul (hg : XC1 Ω g g') (hh : XC1 Ω h h') :
    XC1 Ω (fun θ p x => g θ p x * h θ p x) (fun θ p x => g θ p x • h' θ p x + h θ p x • g' θ p x) :=
  ⟨hg.cont.mul hh.cont, fun q hq x hx => (hg.der q hq x hx).mul (hh.der q hq x hx),
    (hg.cont.smul hh.contD).add (hh.cont.smul hg.contD)⟩

/-- Functions of `(θ, p)` only. -/
lemma scalar {f : Θ → E → ℝ} {f' : Θ → E → E →L[ℝ] ℝ} (hf : SC1 Ω f f') :
    XC1 Ω (fun θ p _ => f θ p) (fun θ p _ => f' θ p) :=
  ⟨hf.cont.comp continuousOn_fst (mapsFst' Ω), fun q hq _ _ => hf.der q hq,
    hf.contD.comp continuousOn_fst (mapsFst' Ω)⟩

/-- Profile functions of `(β, x)` with `β = β(p)`. -/
lemma param {β₁ : ℝ} {φ : ℝ → ℝ → ℝ} (hφ : JointC1 β₁ φ) {b : Θ → E → ℝ} {b' : Θ → E → E →L[ℝ] ℝ}
    (hb : SC1 Ω b b') (hβ : ∀ q ∈ Ω, β₁ < b q.1 q.2) :
    XC1 Ω (fun θ p x => φ (b θ p) x) (fun θ p x => deriv (fun r => φ r x) (b θ p) • b' θ p) := by
  have hm : MapsTo (fun q : (Θ × E) × ℝ => (b q.1.1 q.1.2, q.2)) (Ω ×ˢ Ici 0) (Ioi β₁ ×ˢ Ici 0) :=
    fun q hq => ⟨hβ q.1 hq.1, hq.2⟩
  have hc : ContinuousOn (fun q : (Θ × E) × ℝ => (b q.1.1 q.1.2, q.2)) (Ω ×ˢ Ici 0) :=
    (hb.cont.comp continuousOn_fst (mapsFst' Ω)).prodMk continuousOn_snd
  refine ⟨hφ.1.comp hc hm, fun q hq x hx => ?_, (hφ.2.2.comp hc hm).smul
    (hb.contD.comp continuousOn_fst (mapsFst' Ω))⟩
  exact (hφ.2.1 (b q.1 q.2) (hβ q hq) x hx).comp_hasFDerivAt (f := b q.1) q.2 (hb.der q hq)

/-- `χ(λ(p)x)` for a `C¹` function `χ`. -/
lemma cut {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {l : Θ → E → ℝ} {l' : Θ → E → E →L[ℝ] ℝ} (hl : SC1 Ω l l') :
    XC1 Ω (fun θ p x => χ (l θ p * x)) (fun θ p x => deriv χ (l θ p * x) • (x • l' θ p)) := by
  have hc : ContinuousOn (fun q : (Θ × E) × ℝ => l q.1.1 q.1.2 * q.2) (Ω ×ˢ Ici 0) :=
    (hl.cont.comp continuousOn_fst (mapsFst' Ω)).mul continuousOn_snd
  refine ⟨hχ.continuous.comp_continuousOn hc, fun q hq x _ => ?_,
    ((hχ.continuous_deriv le_rfl).comp_continuousOn hc).smul
      (continuousOn_snd.smul (hl.contD.comp continuousOn_fst (mapsFst' Ω)))⟩
  have h1 : HasFDerivAt (fun p => l q.1 p * x) (x • l' q.1 q.2) q.2 := (hl.der q hq).mul_const x
  exact ((hχ.differentiable one_ne_zero _).hasDerivAt).comp_hasFDerivAt (f := fun p => l q.1 p * x) q.2 h1

/-- The derivative of a field applied to a fixed vector is continuous in `(θ, p, x)`. -/
lemma cont_apply (hg : XC1 Ω g g') (e : E) :
    ContinuousOn (fun q : (Θ × E) × ℝ => g' q.1.1 q.1.2 q.2 e) (Ω ×ˢ Ici 0) :=
  hg.contD.clm_apply continuousOn_const

lemma sect {f : Θ → E → ℝ → ℝ} (hf : ContinuousOn (fun q : (Θ × E) × ℝ => f q.1.1 q.1.2 q.2) (Ω ×ˢ Ici 0))
    {q : Θ × E} (hq : q ∈ Ω) : ContinuousOn (f q.1 q.2) (Ici 0) :=
  hf.comp (f := fun x : ℝ => (q, x)) (by fun_prop) fun _ hx => ⟨hq, hx⟩

end XC1

namespace LocPoly

variable {Ω : Set (Θ × E)} {g h : Θ → E → ℝ → ℝ} {g' h' : Θ → E → ℝ → E →L[ℝ] ℝ}

lemma add (hg : LocPoly Ω g g') (hh : LocPoly Ω h h') :
    LocPoly Ω (fun θ p x => g θ p x + h θ p x) (fun θ p x => g' θ p x + h' θ p x) := by
  intro q₀ h₀
  obtain ⟨A, k, hA, h1⟩ := hg q₀ h₀
  obtain ⟨B, m, hB, h2⟩ := hh q₀ h₀
  refine ⟨A + B, k + m, by linarith, ?_⟩
  filter_upwards [h1, h2] with q a b x hx
  have hx1 : (1 : ℝ) ≤ 1 + x := by linarith
  have p1 : (1 + x) ^ k ≤ (1 + x) ^ (k + m) := pow_le_pow_right₀ hx1 (Nat.le_add_right _ _)
  have p2 : (1 + x) ^ m ≤ (1 + x) ^ (k + m) := pow_le_pow_right₀ hx1 (Nat.le_add_left _ _)
  have q1 := mul_le_mul_of_nonneg_left p1 hA
  have q2 := mul_le_mul_of_nonneg_left p2 hB
  constructor
  · have := abs_add_le (g q.1 q.2 x) (h q.1 q.2 x)
    linarith [(a x hx).1, (b x hx).1]
  · have := norm_add_le (g' q.1 q.2 x) (h' q.1 q.2 x)
    linarith [(a x hx).2, (b x hx).2]

lemma sub (hg : LocPoly Ω g g') (hh : LocPoly Ω h h') :
    LocPoly Ω (fun θ p x => g θ p x - h θ p x) (fun θ p x => g' θ p x - h' θ p x) := by
  have h1 : LocPoly Ω (fun θ p x => -h θ p x) (fun θ p x => -h' θ p x) := fun q₀ h₀ => by
    obtain ⟨A, k, hA, h1⟩ := hh q₀ h₀
    refine ⟨A, k, hA, ?_⟩
    filter_upwards [h1] with q a x hx
    rw [abs_neg, norm_neg]; exact a x hx
  have := hg.add h1
  simpa only [sub_eq_add_neg] using this

lemma mul (hg : LocPoly Ω g g') (hh : LocPoly Ω h h') :
    LocPoly Ω (fun θ p x => g θ p x * h θ p x) (fun θ p x => g θ p x • h' θ p x + h θ p x • g' θ p x) := by
  intro q₀ h₀
  obtain ⟨A, k, hA, h1⟩ := hg q₀ h₀
  obtain ⟨B, m, hB, h2⟩ := hh q₀ h₀
  refine ⟨2 * (A * B), k + m, by positivity, ?_⟩
  filter_upwards [h1, h2] with q a b x hx
  have h0 : (0 : ℝ) ≤ 1 + x := by linarith
  have e : A * (1 + x) ^ k * (B * (1 + x) ^ m) = A * B * (1 + x) ^ (k + m) := by rw [pow_add]; ring
  have hp : 0 ≤ A * B * (1 + x) ^ (k + m) := by positivity
  obtain ⟨a1, a2⟩ := a x hx
  obtain ⟨b1, b2⟩ := b x hx
  constructor
  · rw [abs_mul]
    have := mul_le_mul a1 b1 (abs_nonneg _) (by positivity)
    linarith
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have c1 := mul_le_mul a1 b2 (norm_nonneg _) (by positivity)
    have c2 := mul_le_mul b1 a2 (norm_nonneg _) (by positivity)
    have e' : B * (1 + x) ^ m * (A * (1 + x) ^ k) = A * B * (1 + x) ^ (k + m) := by rw [pow_add]; ring
    linarith

lemma scalar {f : Θ → E → ℝ} {f' : Θ → E → E →L[ℝ] ℝ} (hf : SC1 Ω f f') :
    LocPoly Ω (fun θ p _ => f θ p) (fun θ p _ => f' θ p) := by
  intro q₀ h₀
  refine ⟨max (|f q₀.1 q₀.2| + 1) (‖f' q₀.1 q₀.2‖ + 1), 0, le_max_of_le_left (by positivity), ?_⟩
  filter_upwards [(hf.cont q₀ h₀).abs.eventually (gt_mem_nhds (lt_add_one _)),
    (hf.contD q₀ h₀).norm.eventually (gt_mem_nhds (lt_add_one _))] with q a b x _
  rw [pow_zero, mul_one]
  exact ⟨a.le.trans (le_max_left _ _), b.le.trans (le_max_right _ _)⟩

/-- A field that vanishes for `x > X₀` near each point is bounded near each point. -/
lemma of_support (hg : XC1 Ω g g')
    (hsupp : ∀ q₀ ∈ Ω, ∃ X₀ : ℝ, ∀ᶠ q in 𝓝[Ω] q₀, ∀ x, X₀ < x → g q.1 q.2 x = 0 ∧ g' q.1 q.2 x = 0) :
    LocPoly Ω g g' := by
  intro q₀ h₀
  obtain ⟨X₀, hX⟩ := hsupp q₀ h₀
  have hK : IsCompact (Icc (0 : ℝ) (max X₀ 0)) := isCompact_Icc
  -- a bound near each point of the compact set
  have bd : ∀ {f : (Θ × E) × ℝ → ℝ}, ContinuousOn f (Ω ×ˢ Ici 0) →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ q in 𝓝[Ω] q₀, ∀ x ∈ Icc (0 : ℝ) (max X₀ 0), ‖f (q, x)‖ ≤ B := by
    intro f hf
    have h1 : ∀ x ∈ Icc (0 : ℝ) (max X₀ 0), ∃ B : ℝ, ∃ V ∈ 𝓝[Icc (0 : ℝ) (max X₀ 0)] x, ∀ᶠ q in 𝓝[Ω] q₀,
        ∀ z ∈ V, ‖f (q, z)‖ ≤ B := by
      intro x hx
      have h2 := (hf (q₀, x) ⟨h₀, hx.1⟩).norm.eventually (gt_mem_nhds (lt_add_one _))
      rw [nhdsWithin_prod_eq] at h2
      obtain ⟨U, hU, V, hV, hUV⟩ := Filter.eventually_prod_iff.mp h2
      refine ⟨‖f (q₀, x)‖ + 1, {z | V z}, nhdsWithin_mono x (fun z (hz : z ∈ Icc (0 : ℝ) (max X₀ 0)) => hz.1) hV, ?_⟩
      filter_upwards [hU] with q hq z hz
      exact (hUV hq hz).le
    obtain ⟨B, hB⟩ := hK.induction_on
      (p := fun s => ∃ B : ℝ, ∀ᶠ q in 𝓝[Ω] q₀, ∀ z ∈ s, ‖f (q, z)‖ ≤ B)
      ⟨0, Eventually.of_forall fun q z hz => absurd hz (notMem_empty z)⟩
      (fun s t hst ⟨B, hB⟩ => ⟨B, hB.mono fun q hq z hz => hq z (hst hz)⟩)
      (fun s t ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨max B B', by
        filter_upwards [hB, hB'] with q a b z hz
        rcases hz with hz | hz
        · exact (a z hz).trans (le_max_left _ _)
        · exact (b z hz).trans (le_max_right _ _)⟩)
      (fun x hx => by
        obtain ⟨B, V, hV, h3⟩ := h1 x hx
        exact ⟨V, hV, B, h3⟩)
    exact ⟨|B|, abs_nonneg _, hB.mono fun q hq x hx => (hq x hx).trans (le_abs_self B)⟩
  obtain ⟨A, hA, h1⟩ := bd hg.cont
  obtain ⟨B, hB, h2⟩ := bd hg.contD.norm
  refine ⟨max A B, 0, le_max_of_le_left hA, ?_⟩
  filter_upwards [h1, h2, hX] with q a b c x hx
  rw [pow_zero, mul_one]
  rcases le_or_gt x X₀ with hx1 | hx1
  · have hx2 : x ∈ Icc (0 : ℝ) (max X₀ 0) := ⟨hx, hx1.trans (le_max_left _ _)⟩
    refine ⟨(a x hx2).trans (le_max_left _ _), ?_⟩
    have := b x hx2
    rw [norm_norm] at this
    exact this.trans (le_max_right _ _)
  · rw [(c x hx1).1, (c x hx1).2, abs_zero, norm_zero]
    exact ⟨le_max_of_le_left hA, le_max_of_le_left hA⟩

end LocPoly

/-! ### Fields as elements of the Gaussian spaces -/

/-- **Dominated convergence in `L²(e^{−bx²/2}dx)`** along a countably generated filter. -/
theorem tendsto_toLpOU {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {b : ℝ} (hb : 0 < b) {f : ι → ℝ → ℝ}
    {f₀ : ℝ → ℝ} {A : ℝ} {k : ℕ} (hm : ∀ᶠ i in l, ContinuousOn (f i) (Ici 0)) (hm0 : ContinuousOn f₀ (Ici 0))
    (hbd : ∀ᶠ i in l, ∀ x, 0 < x → |f i x| ≤ A * (1 + x) ^ k) (hbd0 : ∀ x, 0 < x → |f₀ x| ≤ A * (1 + x) ^ k)
    (hlim : ∀ x, 0 < x → Tendsto (fun i => f i x) l (𝓝 (f₀ x))) :
    Tendsto (fun i => R10.toLpOU b (fun x => (f i x : ℂ))) l (𝓝 (R10.toLpOU b (fun x => (f₀ x : ℂ)))) := by
  have mem : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ici 0) → (∀ x, 0 < x → |g x| ≤ A * (1 + x) ^ k) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure b) := fun hg hg2 =>
    memLp_complex (memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn hg) hg2)
  have m0 := mem hm0 hbd0
  have hA : 0 ≤ A := by
    have h1 := (abs_nonneg _).trans (hbd0 1 one_pos)
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  have hg : Integrable (fun x => 4 * (A * (1 + |x|) ^ k) ^ 2) (ouMeasure b) := by
    have h1 : MemLp (fun x : ℝ => A * (1 + |x|) ^ k) 2 (ouMeasure b) :=
      memLp_of_poly_growth hb (by fun_prop) (C := A) (k := k) fun x hx => by
        rw [abs_of_pos hx, abs_of_nonneg (by positivity)]
    exact h1.integrable_sq.const_mul 4
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have e : (fun i => ‖R10.toLpOU b (fun x => (f i x : ℂ)) - R10.toLpOU b (fun x => (f₀ x : ℂ))‖) =ᶠ[l]
      fun i => Real.sqrt (∫ x, ‖(f i x : ℂ) - (f₀ x : ℂ)‖ ^ 2 ∂(ouMeasure b)) := by
    filter_upwards [hm, hbd] with i a1 a2
    have mi := mem a1 a2
    rw [R10.toLpOU_eq_of_memLp mi, R10.toLpOU_eq_of_memLp m0, ← MemLp.toLp_sub, norm_toLp_eq_sqrt]
    rfl
  refine Tendsto.congr' e.symm ?_
  rw [← Real.sqrt_zero]
  refine (Real.continuous_sqrt.tendsto 0).comp ?_
  have hmeas : ∀ᶠ i in l, AEStronglyMeasurable (fun x => ‖(f i x : ℂ) - (f₀ x : ℂ)‖ ^ 2) (ouMeasure b) := by
    filter_upwards [hm, hbd] with i a1 a2
    exact ((mem a1 a2).sub m0).aestronglyMeasurable.norm.pow 2
  have hdom : ∀ᶠ i in l, ∀ᵐ x ∂(ouMeasure b), ‖‖(f i x : ℂ) - (f₀ x : ℂ)‖ ^ 2‖ ≤ 4 * (A * (1 + |x|) ^ k) ^ 2 := by
    filter_upwards [hbd] with i a2
    filter_upwards [ae_pos_ouMeasure b] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hx]
    have h1 : ‖(f i x : ℂ) - (f₀ x : ℂ)‖ ≤ 2 * (A * (1 + x) ^ k) := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [a2 x hx, hbd0 x hx]
    calc ‖(f i x : ℂ) - (f₀ x : ℂ)‖ ^ 2 ≤ (2 * (A * (1 + x) ^ k)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = 4 * (A * (1 + x) ^ k) ^ 2 := by ring
  have hpt : ∀ᵐ x ∂(ouMeasure b), Tendsto (fun i => ‖(f i x : ℂ) - (f₀ x : ℂ)‖ ^ 2) l (𝓝 0) := by
    filter_upwards [ae_pos_ouMeasure b] with x hx
    have h1 : Tendsto (fun i => ((f i x : ℝ) : ℂ)) l (𝓝 ((f₀ x : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp (hlim x hx)
    have h2 := ((h1.sub_const ((f₀ x : ℝ) : ℂ)).norm).pow 2
    simpa using h2
  have := tendsto_integral_filter_of_dominated_convergence (fun x => 4 * (A * (1 + |x|) ^ k) ^ 2) hmeas hdom hg hpt
  simpa using this

/-- Fréchet differentiability from derivatives along lines with a continuous derivative. -/
lemma hasFDerivAt_of_line {Γ : E → F} {D : E → E →L[ℝ] F} {p : E}
    (hl : ∀ᶠ p' in 𝓝 p, ∀ e : E, HasDerivAt (fun t : ℝ => Γ (p' + t • e)) (D p' e) 0) (hc : ContinuousAt D p) :
    HasFDerivAt Γ (D p) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.mp (hl.and (Metric.tendsto_nhds.mp hc ε hε))
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with v hv
  rw [mem_ball, dist_zero_right] at hv
  -- the segment
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, dist (p + t • v) p < δ := by
    intro t ht
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) ht.2) hv
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => Γ (p + t • v) - t • D p v)
      (D (p + t • v) v - D p v) (Icc 0 1) t := by
    intro t ht
    have h2 := (h1 (hseg t ht)).1 v
    have h3 : HasDerivAt (fun r : ℝ => Γ (p + r • v)) (D (p + t • v) v) t := by
      have h4 : HasDerivAt (fun r : ℝ => r - t) 1 t := (hasDerivAt_id t).sub_const t
      have h2' : HasDerivAt (fun s : ℝ => Γ (p + t • v + s • v)) (D (p + t • v) v) (t - t) := by rwa [sub_self]
      have h5 := HasDerivAt.scomp (h := fun r : ℝ => r - t) t h2' h4
      rw [one_smul] at h5
      refine h5.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      show Γ (p + r • v) = Γ (p + t • v + (r - t) • v)
      congr 1; rw [sub_smul]; abel
    have h6 : HasDerivAt (fun r : ℝ => r • D p v) (D p v) t := by
      simpa using (hasDerivAt_id t).smul_const (D p v)
    exact (h3.sub h6).hasDerivWithinAt
  have hbd : ∀ t ∈ Ico (0 : ℝ) 1, ‖D (p + t • v) v - D p v‖ ≤ ε * ‖v‖ := by
    intro t ht
    have h2 := (h1 (hseg t ⟨ht.1, ht.2.le⟩)).2
    rw [dist_eq_norm] at h2
    rw [← sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h2.le (norm_nonneg _))
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' hder hbd
  simpa [sub_right_comm] using key

section ToLp

variable {Ω : Set (Θ × E)} {g : Θ → E → ℝ → ℝ} {g' : Θ → E → ℝ → E →L[ℝ] ℝ}

/-- The square integrability of the values of a field with polynomial bounds. -/
lemma memLp_of_locPoly (hg : XC1 Ω g g') (hG : LocPoly Ω g g') {b : ℝ} (hb : 0 < b) {q : Θ × E} (hq : q ∈ Ω) :
    MemLp (fun x => (g q.1 q.2 x : ℂ)) 2 (ouMeasure b) ∧
      ∀ e : E, MemLp (fun x => (g' q.1 q.2 x e : ℂ)) 2 (ouMeasure b) := by
  obtain ⟨A, k, hA, h1⟩ := hG q hq
  have h2 := h1.self_of_nhdsWithin hq
  refine ⟨memLp_complex (memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn
    (XC1.sect hg.cont hq)) fun x hx => (h2 x hx.le).1), fun e => ?_⟩
  refine memLp_complex (memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn
    (XC1.sect (f := fun θ p x => g' θ p x e) (hg.cont_apply e) hq)) (C := A * ‖e‖) (k := k) fun x hx => ?_)
  have h3 := (g' q.1 q.2 x).le_opNorm e
  rw [Real.norm_eq_abs] at h3
  refine h3.trans ?_
  calc ‖g' q.1 q.2 x‖ * ‖e‖ ≤ A * (1 + x) ^ k * ‖e‖ :=
        mul_le_mul_of_nonneg_right (h2 x hx.le).2 (norm_nonneg _)
    _ = A * ‖e‖ * (1 + x) ^ k := by ring

/-- The class of `x ↦ g(x)(ce + w)`. -/
lemma toLpOU_add_smul_apply {b : ℝ} {f : ℝ → E →L[ℝ] ℝ}
    (hm : ∀ e : E, MemLp (fun x => (f x e : ℂ)) 2 (ouMeasure b)) (c : ℝ) (v w : E) :
    R10.toLpOU b (fun x => (f x (c • v + w) : ℂ)) =
      c • R10.toLpOU b (fun x => (f x v : ℂ)) + R10.toLpOU b (fun x => (f x w : ℂ)) := by
  have e1 : (fun x => (f x (c • v + w) : ℂ)) =
      (fun x => (c : ℂ) * (f x v : ℂ)) + fun x => (f x w : ℂ) := by
    funext x; rw [map_add, map_smul, smul_eq_mul, Pi.add_apply]; push_cast; ring
  have m1 : MemLp (fun x => (c : ℂ) * (f x v : ℂ)) 2 (ouMeasure b) := (hm v).const_mul _
  have e2 : c • R10.toLpOU b (fun x => (f x v : ℂ)) = (c : ℂ) • R10.toLpOU b (fun x => (f x v : ℂ)) :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) c _
  rw [e1, e2, ← toLpOU_smul' (c : ℂ) (hm v), R10.toLpOU_eq_of_memLp m1, R10.toLpOU_eq_of_memLp (hm w),
    R10.toLpOU_eq_of_memLp (m1.add (hm w))]
  exact MemLp.toLp_add m1 (hm w)

/-- The class of `x ↦ g(x)(e)` is linear in `e`. -/
lemma toLpOU_basis_sum {n : ℕ} (B : Module.Basis (Fin n) ℝ E) {b : ℝ} {f : ℝ → E →L[ℝ] ℝ}
    (hm : ∀ e : E, MemLp (fun x => (f x e : ℂ)) 2 (ouMeasure b)) (e : E) :
    ∑ i, (B.coord i e) • R10.toLpOU b (fun x => (f x (B i) : ℂ)) = R10.toLpOU b (fun x => (f x e : ℂ)) := by
  classical
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : E → Lp ℂ 2 (ouMeasure b), Λ = fun v => R10.toLpOU b (fun x => (f x v : ℂ)) := ⟨_, rfl⟩
  have h0 : Λ 0 = 0 := by
    have h := toLpOU_add_smul_apply hm 1 0 0
    have h' : Λ (((1 : ℝ) • (0 : E)) + 0) = (1 : ℝ) • Λ 0 + Λ 0 := by rw [hΛ]; exact h
    rw [smul_zero, add_zero, one_smul] at h'
    exact left_eq_add.mp h'
  have h1 : ∀ (c : ℝ) (v w : E), Λ (c • v + w) = c • Λ v + Λ w := fun c v w => by
    rw [hΛ]; exact toLpOU_add_smul_apply hm c v w
  have h2 : ∀ s : Finset (Fin n), Λ (∑ i ∈ s, B.coord i e • B i) = ∑ i ∈ s, (B.coord i e) • Λ (B i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, h0]
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, h1, ih]
  have h3 : ∑ i, B.coord i e • B i = e := B.sum_repr e
  have h4 := h2 Finset.univ
  rw [h3, hΛ] at h4
  exact h4.symm

variable [FirstCountableTopology Θ] [FiniteDimensional ℝ E]

/-- **A field with locally uniform polynomial bounds is a `C¹` function with values in `L²(e^{−bx²/2}dx)`**,
continuous in the parameter together with its derivative; the derivative is taken pointwise. -/
theorem XC1.toLp (hs : SecOpen Ω) (hg : XC1 Ω g g') (hG : LocPoly Ω g g') {b : ℝ} (hb : 0 < b) :
    ∃ D : Θ → E → E →L[ℝ] Lp ℂ 2 (ouMeasure b),
      SC1 Ω (fun θ p => R10.toLpOU b (fun x => (g θ p x : ℂ))) D ∧
      ∀ q ∈ Ω, ∀ e, D q.1 q.2 e = R10.toLpOU b (fun x => (g' q.1 q.2 x e : ℂ)) := by
  obtain ⟨B, hB⟩ : ∃ B, B = Module.finBasis ℝ E := ⟨_, rfl⟩
  have hc : ContinuousOn (fun q : Θ × E => R10.toLpOU b (fun x => (g q.1 q.2 x : ℂ))) Ω := by
    intro q₀ h₀
    obtain ⟨A, k, hA, h1⟩ := hG q₀ h₀
    refine tendsto_toLpOU hb (A := A) (k := k) ?_ (XC1.sect hg.cont h₀) ?_
      (fun x hx => (h1.self_of_nhdsWithin h₀ x hx.le).1) fun x hx => ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq using XC1.sect hg.cont hq
    · filter_upwards [h1] with q hq x hx using (hq x hx.le).1
    · exact (hg.cont.comp (f := fun q : Θ × E => (q, x)) (by fun_prop) fun q hq => ⟨hq, hx.le⟩) q₀ h₀
  have hc' : ∀ e : E, ContinuousOn (fun q : Θ × E => R10.toLpOU b (fun x => (g' q.1 q.2 x e : ℂ))) Ω := by
    intro e q₀ h₀
    obtain ⟨A, k, hA, h1⟩ := hG q₀ h₀
    have h2 : ∀ q : Θ × E, (∀ x, 0 ≤ x → |g q.1 q.2 x| ≤ A * (1 + x) ^ k ∧ ‖g' q.1 q.2 x‖ ≤ A * (1 + x) ^ k) →
        ∀ x, 0 < x → |g' q.1 q.2 x e| ≤ A * ‖e‖ * (1 + x) ^ k := by
      intro q h x hx
      have h3 := (g' q.1 q.2 x).le_opNorm e
      rw [Real.norm_eq_abs] at h3
      refine h3.trans ?_
      calc ‖g' q.1 q.2 x‖ * ‖e‖ ≤ A * (1 + x) ^ k * ‖e‖ :=
            mul_le_mul_of_nonneg_right (h x hx.le).2 (norm_nonneg _)
        _ = A * ‖e‖ * (1 + x) ^ k := by ring
    refine tendsto_toLpOU hb (A := A * ‖e‖) (k := k) ?_ (XC1.sect (f := fun θ p x => g' θ p x e)
      (hg.cont_apply e) h₀) ?_ (h2 q₀ (h1.self_of_nhdsWithin h₀)) fun x hx => ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq using
        XC1.sect (f := fun θ p x => g' θ p x e) (hg.cont_apply e) hq
    · filter_upwards [h1] with q hq using h2 q hq
    · exact ((hg.cont_apply e).comp (f := fun q : Θ × E => (q, x)) (by fun_prop) fun q hq => ⟨hq, hx.le⟩) q₀ h₀
  -- the derivative as an operator
  obtain ⟨D, hD⟩ : ∃ D : Θ → E → E →L[ℝ] Lp ℂ 2 (ouMeasure b), D = fun θ p =>
      ∑ i, (LinearMap.toContinuousLinearMap (B.coord i)).smulRight (R10.toLpOU b (fun x => (g' θ p x (B i) : ℂ))) :=
    ⟨_, rfl⟩
  have hDa : ∀ q ∈ Ω, ∀ e, D q.1 q.2 e = R10.toLpOU b (fun x => (g' q.1 q.2 x e : ℂ)) := by
    intro q hq e
    have hm := (memLp_of_locPoly hg hG hb hq).2
    rw [← toLpOU_basis_sum B hm e, hD]
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap']
  have hDc : ContinuousOn (fun q : Θ × E => D q.1 q.2) Ω := by
    rw [hD]
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (ContinuousLinearMap.smulRightL ℝ E (Lp ℂ 2 (ouMeasure b))
      (LinearMap.toContinuousLinearMap (B.coord i))).continuous.comp_continuousOn (hc' (B i))
  refine ⟨D, ⟨hc, fun q hq => ?_, hDc⟩, hDa⟩
  have hO : {p | (q.1, p) ∈ Ω} ∈ 𝓝 q.2 := hs q hq
  have hsec : ContinuousOn (fun p : E => (q.1, p)) {p | (q.1, p) ∈ Ω} := by fun_prop
  refine hasFDerivAt_of_line (D := D q.1) ?_ ((hDc.comp hsec fun p hp => hp).continuousAt hO)
  filter_upwards [hO] with p hp e
  rw [hDa (q.1, p) hp e]
  -- the line through `p` in direction `e`
  obtain ⟨A, k, hA, h1⟩ := hG (q.1, p) hp
  have hline : Tendsto (fun t : ℝ => ((q.1, p + t • e) : Θ × E)) (𝓝 0) (𝓝[Ω] (q.1, p)) := by
    have h3 : ContinuousAt (fun t : ℝ => p + t • e) 0 := by fun_prop
    have h4 : Tendsto (fun t : ℝ => p + t • e) (𝓝 0) (𝓝 p) := by simpa [ContinuousAt] using h3
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds h4, h4.eventually (hs (q.1, p) hp)⟩
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff.mp
    ((hline.eventually h1).and (hline.eventually self_mem_nhdsWithin))
  have hbl : ∀ t ∈ ball (0 : ℝ) δ, (q.1, p + t • e) ∈ Ω := fun t ht => (h5 (mem_ball.mp ht)).2
  have hAe : A ≤ A * (1 + ‖e‖) := le_mul_of_one_le_right hA (by linarith [norm_nonneg e])
  have hAe' : A * ‖e‖ ≤ A * (1 + ‖e‖) := mul_le_mul_of_nonneg_left (by linarith) hA
  have key := toLpOU_C1 hb (k := k) (f := fun t x => g q.1 (p + t • e) x)
    (fd := fun t x => g' q.1 (p + t • e) x e) (β₀ := 0) (δ := δ) (A := A * (1 + ‖e‖))
    (fun t ht => XC1.sect hg.cont (hbl t ht))
    (fun t ht => XC1.sect (f := fun θ p x => g' θ p x e) (hg.cont_apply e) (hbl t ht))
    (fun t ht x hx => ((h5 (mem_ball.mp ht)).1 x hx.le).1.trans
      (mul_le_mul_of_nonneg_right hAe (by positivity)))
    (fun t ht x hx => ?_) (fun t ht x hx => ?_) (fun t ht x hx => ?_) 0 (mem_ball_self hδ)
  · have h6 := key.1
    simp only [zero_smul, add_zero] at h6
    exact h6
  · have h3 := (g' q.1 (p + t • e) x).le_opNorm e
    rw [Real.norm_eq_abs] at h3
    refine h3.trans ?_
    calc ‖g' q.1 (p + t • e) x‖ * ‖e‖ ≤ A * (1 + x) ^ k * ‖e‖ :=
          mul_le_mul_of_nonneg_right ((h5 (mem_ball.mp ht)).1 x hx.le).2 (norm_nonneg _)
      _ = A * ‖e‖ * (1 + x) ^ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAe' (by positivity)
  · have h6 : HasDerivAt (fun r : ℝ => p + r • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add p
    exact (hg.der (q.1, p + t • e) (hbl t ht) x hx.le).comp_hasDerivAt (f := fun r : ℝ => p + r • e) t h6
  · have h7 : ContinuousOn (fun r : ℝ => g' q.1 (p + r • e) x e) (ball 0 δ) :=
      (hg.cont_apply e).comp (f := fun r : ℝ => ((q.1, p + r • e), x)) (by fun_prop)
        fun r hr => ⟨hbl r hr, hx.le⟩
    exact h7.continuousAt (isOpen_ball.mem_nhds ht)

end ToLp

end ThermoBlowup.ChartC1
