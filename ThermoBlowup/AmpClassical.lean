/-
Copyright (c) 2026. All rights reserved.

# The dilation column of a classical steady profile (Lemma `ampv4:family`, first identity)

For a classical steady profile `(f, w)` of
`νf'' - axf' + (μ - e^w)f = 0`, `w'' - axw' + ν⁻¹e^wf - 2a = 0` on `[0, ∞)` with
`f'(0) = w'(0) = 0` and polynomial growth (`SteadyProfile`):
* `f`, `w` and the dilation column `F_a = DS - 2J_T = (-xf', -xw' - 2)` are classical Neumann
  functions (`SteadyProfile.cnF`, `cnW`, `cnFaU`, `cnFaV`);
* the coupled operator acts on classical pairs by the classical expression
  (`coupledOp_classical`);
* `𝓛F_a = 2aF_a + 2μF₀` with `F₀ = (f, 0)` (`coupledOp_Fa`), from the pointwise identities
  `dilation_u`, `dilation_v` (the commutator `[∂², D] = 2∂²` and the chain rule for `e^w`).
-/
import ThermoBlowup.FuelCommonProfile
import ThermoBlowup.Assembly
import ThermoBlowup.CoupledOp

open MeasureTheory Set Filter Topology Real

namespace ThermoBlowup

/-! ### Polynomially bounded functions on `(0, ∞)` -/

/-- `|g(x)| ≤ C(1 + x)^k` for `x > 0`. -/
def PolyBdd (g : ℝ → ℝ) : Prop := ∃ C : ℝ, ∃ k : ℕ, ∀ x, 0 < x → |g x| ≤ C * (1 + x) ^ k

namespace PolyBdd

lemma mono_pow {C : ℝ} {k m : ℕ} (hkm : k ≤ m) (hC : 0 ≤ C) {x : ℝ} (hx : 0 < x) :
    C * (1 + x) ^ k ≤ C * (1 + x) ^ m :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hkm) hC

lemma normalize {g : ℝ → ℝ} (h : PolyBdd g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ x, 0 < x → |g x| ≤ C * (1 + x) ^ k := by
  obtain ⟨C, k, hC⟩ := h
  refine ⟨|C|, abs_nonneg _, k, fun x hx => (hC x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (by linarith) k)

lemma const (c : ℝ) : PolyBdd (fun _ => c) := ⟨|c|, 0, fun x _ => by simp⟩

lemma id' : PolyBdd (fun x => x) :=
  ⟨1, 1, fun x hx => by rw [abs_of_pos hx, pow_one, one_mul]; linarith⟩

lemma add {g h : ℝ → ℝ} (hg : PolyBdd g) (hh : PolyBdd h) : PolyBdd (fun x => g x + h x) := by
  obtain ⟨C₁, hC₁, k₁, h₁⟩ := hg.normalize
  obtain ⟨C₂, hC₂, k₂, h₂⟩ := hh.normalize
  refine ⟨C₁ + C₂, max k₁ k₂, fun x hx => ?_⟩
  have e1 := mono_pow (le_max_left k₁ k₂) hC₁ hx
  have e2 := mono_pow (le_max_right k₁ k₂) hC₂ hx
  calc |g x + h x| ≤ |g x| + |h x| := abs_add_le _ _
    _ ≤ C₁ * (1 + x) ^ max k₁ k₂ + C₂ * (1 + x) ^ max k₁ k₂ :=
        add_le_add ((h₁ x hx).trans e1) ((h₂ x hx).trans e2)
    _ = (C₁ + C₂) * (1 + x) ^ max k₁ k₂ := by ring

lemma neg {g : ℝ → ℝ} (hg : PolyBdd g) : PolyBdd (fun x => -g x) := by
  obtain ⟨C, k, h⟩ := hg
  exact ⟨C, k, fun x hx => by rw [abs_neg]; exact h x hx⟩

lemma sub {g h : ℝ → ℝ} (hg : PolyBdd g) (hh : PolyBdd h) : PolyBdd (fun x => g x - h x) := by
  have := hg.add hh.neg
  simpa [sub_eq_add_neg] using this

lemma mul {g h : ℝ → ℝ} (hg : PolyBdd g) (hh : PolyBdd h) : PolyBdd (fun x => g x * h x) := by
  obtain ⟨C₁, hC₁, k₁, h₁⟩ := hg.normalize
  obtain ⟨C₂, hC₂, k₂, h₂⟩ := hh.normalize
  refine ⟨C₁ * C₂, k₁ + k₂, fun x hx => ?_⟩
  rw [abs_mul, pow_add]
  calc |g x| * |h x| ≤ (C₁ * (1 + x) ^ k₁) * (C₂ * (1 + x) ^ k₂) :=
        mul_le_mul (h₁ x hx) (h₂ x hx) (abs_nonneg _) (by positivity)
    _ = C₁ * C₂ * ((1 + x) ^ k₁ * (1 + x) ^ k₂) := by ring

lemma const_mul (c : ℝ) {g : ℝ → ℝ} (hg : PolyBdd g) : PolyBdd (fun x => c * g x) :=
  (const c).mul hg

lemma x_mul {g : ℝ → ℝ} (hg : PolyBdd g) : PolyBdd (fun x => x * g x) := id'.mul hg

lemma div_const {g : ℝ → ℝ} (hg : PolyBdd g) (c : ℝ) : PolyBdd (fun x => g x / c) := by
  have := (const c⁻¹).mul hg
  simpa [div_eq_inv_mul] using this

end PolyBdd

/-! ### The coupled operator on classical pairs -/

section CoupledClassical

variable {a ν : ℝ}

/-- **The coupled operator on a pair of classical Neumann functions** is the classical
expression `(νφ'' - axφ' + Vφ + Bψ, ψ'' - axψ' + Cφ + Rψ)`. -/
theorem coupledOp_classical (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ : Mult)
    {φ φ₁ φ₂ ψ ψ₁ ψ₂ : ℝ → ℝ} (hφ : ClassicalNeumann φ φ₁ φ₂) (hψ : ClassicalNeumann ψ ψ₁ ψ₂)
    (hU : MemLp (fun x => ((ν * φ₂ x - a * x * φ₁ x + Vm.f x * φ x + β.f x * ψ x : ℝ) : ℂ)) 2
      (ouMeasure a))
    (hV : MemLp (fun x => ((ψ₂ x - a * x * ψ₁ x + γ.f x * φ x + ρ.f x * ψ x : ℝ) : ℂ)) 2
      (ouMeasure a)) :
    coupledOp ha hν1 hν2 Vm β γ ρ ⟨(hφ.toH ha, hψ.toH ha),
      Submodule.mem_prod.mpr ⟨hφ.mem_ouDomain ha, hψ.mem_ouDomain ha⟩⟩ =
      (hU.toLp _, hV.toLp _) := by
  have h1 := commonOp_classical_toLp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound hφ
  have h2 := hψ.ouGen_eq ha
  refine Prod.ext ?_ ?_
  · show commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound ⟨hφ.toH ha, hφ.mem_ouDomain ha⟩ +
      β.op (hψ.toH ha) = hU.toLp _
    rw [h1]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add ((memLp_complex (hφ.memLpT ha Vm.meas Vm.bound ν)).toLp _)
        (β.op (hψ.toH ha) : Lp ℂ 2 (ouMeasure a)),
      (memLp_complex (hφ.memLpT ha Vm.meas Vm.bound ν)).coeFn_toLp,
      mulOp_ae β.f β.meas β.K0 β.bound (hψ.toH ha),
      (memLp_complex (hψ.memLp0 ha)).coeFn_toLp, hU.coeFn_toLp] with x e1 e2 e3 e4 e5
    rw [e1, Pi.add_apply, e2, e5]
    have e3' : ((β.op (hψ.toH ha) : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x =
        (β.f x : ℂ) * ((ψ x : ℝ) : ℂ) := by
      rw [show (β.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) =
        mulOp β.f β.meas β.K0 β.bound from rfl, e3]
      congr 1
    rw [e3']
    push_cast; ring
  · show ouGen ha ⟨hψ.toH ha, hψ.mem_ouDomain ha⟩ + (γ.op (hφ.toH ha) + ρ.op (hψ.toH ha)) =
      hV.toLp _
    rw [h2]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (hψ.ouH ha) (γ.op (hφ.toH ha) + ρ.op (hψ.toH ha)),
      Lp.coeFn_add (γ.op (hφ.toH ha) : Lp ℂ 2 (ouMeasure a)) (ρ.op (hψ.toH ha)),
      (memLp_complex (hψ.memLpOU ha)).coeFn_toLp,
      mulOp_ae γ.f γ.meas γ.K0 γ.bound (hφ.toH ha),
      mulOp_ae ρ.f ρ.meas ρ.K0 ρ.bound (hψ.toH ha),
      (memLp_complex (hφ.memLp0 ha)).coeFn_toLp,
      (memLp_complex (hψ.memLp0 ha)).coeFn_toLp, hV.coeFn_toLp] with x e1 e2 e3 e4 e5 e6 e7 e8
    rw [e1, Pi.add_apply, e2, Pi.add_apply, e8]
    have e3' : ((hψ.ouH ha : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x =
        ((ψ₂ x - a * x * ψ₁ x : ℝ) : ℂ) := e3
    have e4' : ((γ.op (hφ.toH ha) : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x =
        (γ.f x : ℂ) * ((φ x : ℝ) : ℂ) := by
      rw [show (γ.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) =
        mulOp γ.f γ.meas γ.K0 γ.bound from rfl, e4]
      congr 1
    have e5' : ((ρ.op (hψ.toH ha) : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x =
        (ρ.f x : ℂ) * ((ψ x : ℝ) : ℂ) := by
      rw [show (ρ.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) =
        mulOp ρ.f ρ.meas ρ.K0 ρ.bound from rfl, e5]
      congr 1
    rw [e3', e4', e5']
    push_cast; ring

end CoupledClassical

/-! ### Classical steady profiles -/

/-- **A classical steady profile** `(f, w)` of `νf'' - axf' + (μ - e^w)f = 0`,
`w'' - axw' + ν⁻¹e^wf - 2a = 0` on `[0, ∞)` with Neumann data and polynomial growth. -/
structure SteadyProfile (a μ ν : ℝ) (f f' w w' : ℝ → ℝ) : Prop where
  ode : ∀ ξ, 0 ≤ ξ → PhysODE a μ ν f f' w w' ξ
  nf : f' 0 = 0
  nw : w' 0 = 0
  pf : PolyBdd f
  pf' : PolyBdd f'
  pw : PolyBdd w
  pw' : PolyBdd w'
  pE : PolyBdd (fun x => Real.exp (w x))

namespace SteadyProfile

variable {a μ ν : ℝ} {f f' w w' : ℝ → ℝ}

/-- `f'' = (axf' - (μ - e^w)f)/ν`. -/
noncomputable def f2 (a μ ν : ℝ) (f f' w : ℝ → ℝ) (x : ℝ) : ℝ :=
  (a * x * f' x - (μ - Real.exp (w x)) * f x) / ν

/-- `w'' = axw' - ν⁻¹e^wf + 2a`. -/
noncomputable def w2 (a ν : ℝ) (f w w' : ℝ → ℝ) (x : ℝ) : ℝ :=
  a * x * w' x - 1 / ν * Real.exp (w x) * f x + 2 * a

/-- `f''' = (af' + axf'' + e^ww'f - (μ - e^w)f')/ν`. -/
noncomputable def f3 (a μ ν : ℝ) (f f' w w' : ℝ → ℝ) (x : ℝ) : ℝ :=
  (a * f' x + a * x * f2 a μ ν f f' w x + Real.exp (w x) * w' x * f x -
    (μ - Real.exp (w x)) * f' x) / ν

/-- `w''' = aw' + axw'' - ν⁻¹(e^ww'f + e^wf')`. -/
noncomputable def w3 (a ν : ℝ) (f f' w w' : ℝ → ℝ) (x : ℝ) : ℝ :=
  a * w' x + a * x * w2 a ν f w w' x -
    1 / ν * (Real.exp (w x) * w' x * f x + Real.exp (w x) * f' x)

lemma hasDerivAt_f (h : SteadyProfile a μ ν f f' w w') {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt f (f' x) x := (h.ode x hx).1

lemma hasDerivAt_f' (h : SteadyProfile a μ ν f f' w w') {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt f' (f2 a μ ν f f' w x) x := (h.ode x hx).2.1

lemma hasDerivAt_w (h : SteadyProfile a μ ν f f' w w') {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt w (w' x) x := (h.ode x hx).2.2.1

lemma hasDerivAt_w' (h : SteadyProfile a μ ν f f' w w') {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt w' (w2 a ν f w w' x) x := (h.ode x hx).2.2.2

lemma hasDerivAt_f2 (h : SteadyProfile a μ ν f f' w w') {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (f2 a μ ν f f' w) (f3 a μ ν f f' w w' x) x := by
  have hf := h.hasDerivAt_f hx
  have hf' := h.hasDerivAt_f' hx
  have hw := h.hasDerivAt_w hx
  have hE := hw.exp
  have hlin : HasDerivAt (fun t => a * t) a x := by simpa using (hasDerivAt_id x).const_mul a
  have h1 := (hlin.mul hf')
  have h2 := ((hasDerivAt_const x μ).sub hE).mul hf
  have h3 := (h1.sub h2).div_const ν
  refine h3.congr_deriv ?_
  simp only [f3, f2, Pi.sub_apply]
  ring

lemma hasDerivAt_w2 (h : SteadyProfile a μ ν f f' w w') {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (w2 a ν f w w') (w3 a ν f f' w w' x) x := by
  have hf := h.hasDerivAt_f hx
  have hw := h.hasDerivAt_w hx
  have hw' := h.hasDerivAt_w' hx
  have hE := hw.exp
  have hlin : HasDerivAt (fun t => a * t) a x := by simpa using (hasDerivAt_id x).const_mul a
  have h1 := hlin.mul hw'
  have h2 := (hE.const_mul (1 / ν)).mul hf
  have h3 := (h1.sub h2).add_const (2 * a)
  refine h3.congr_deriv ?_
  simp only [w3, w2]
  ring

lemma continuousOn_f (h : SteadyProfile a μ ν f f' w w') : ContinuousOn f (Ici 0) :=
  fun x hx => (h.hasDerivAt_f hx).continuousAt.continuousWithinAt

lemma continuousOn_f' (h : SteadyProfile a μ ν f f' w w') : ContinuousOn f' (Ici 0) :=
  fun x hx => (h.hasDerivAt_f' hx).continuousAt.continuousWithinAt

lemma continuousOn_w (h : SteadyProfile a μ ν f f' w w') : ContinuousOn w (Ici 0) :=
  fun x hx => (h.hasDerivAt_w hx).continuousAt.continuousWithinAt

lemma continuousOn_w' (h : SteadyProfile a μ ν f f' w w') : ContinuousOn w' (Ici 0) :=
  fun x hx => (h.hasDerivAt_w' hx).continuousAt.continuousWithinAt

lemma continuousOn_f2 (h : SteadyProfile a μ ν f f' w w') :
    ContinuousOn (f2 a μ ν f f' w) (Ici 0) :=
  fun x hx => (h.hasDerivAt_f2 hx).continuousAt.continuousWithinAt

lemma continuousOn_w2 (h : SteadyProfile a μ ν f f' w w') :
    ContinuousOn (w2 a ν f w w') (Ici 0) :=
  fun x hx => (h.hasDerivAt_w2 hx).continuousAt.continuousWithinAt

lemma continuousOn_E (h : SteadyProfile a μ ν f f' w w') :
    ContinuousOn (fun x => Real.exp (w x)) (Ici 0) :=
  h.continuousOn_w.rexp

lemma continuousOn_f3 (h : SteadyProfile a μ ν f f' w w') :
    ContinuousOn (f3 a μ ν f f' w w') (Ici 0) := by
  show ContinuousOn (fun x => (a * f' x + a * x * f2 a μ ν f f' w x + Real.exp (w x) * w' x * f x -
    (μ - Real.exp (w x)) * f' x) / ν) (Ici 0)
  have hx : ContinuousOn (fun x : ℝ => x) (Ici 0) := continuousOn_id
  exact ((((continuousOn_const.mul h.continuousOn_f').add
    ((continuousOn_const.mul hx).mul h.continuousOn_f2)).add
    ((h.continuousOn_E.mul h.continuousOn_w').mul h.continuousOn_f)).sub
    ((continuousOn_const.sub h.continuousOn_E).mul h.continuousOn_f')).div_const ν

lemma continuousOn_w3 (h : SteadyProfile a μ ν f f' w w') :
    ContinuousOn (w3 a ν f f' w w') (Ici 0) := by
  show ContinuousOn (fun x => a * w' x + a * x * w2 a ν f w w' x -
    1 / ν * (Real.exp (w x) * w' x * f x + Real.exp (w x) * f' x)) (Ici 0)
  have hx : ContinuousOn (fun x : ℝ => x) (Ici 0) := continuousOn_id
  exact ((continuousOn_const.mul h.continuousOn_w').add
    ((continuousOn_const.mul hx).mul h.continuousOn_w2)).sub
    (continuousOn_const.mul (((h.continuousOn_E.mul h.continuousOn_w').mul h.continuousOn_f).add
      (h.continuousOn_E.mul h.continuousOn_f')))

lemma polyBdd_f2 (h : SteadyProfile a μ ν f f' w w') : PolyBdd (f2 a μ ν f f' w) := by
  show PolyBdd (fun x => (a * x * f' x - (μ - Real.exp (w x)) * f x) / ν)
  exact ((((PolyBdd.const a).mul PolyBdd.id').mul h.pf').sub
    (((PolyBdd.const μ).sub h.pE).mul h.pf)).div_const ν

lemma polyBdd_w2 (h : SteadyProfile a μ ν f f' w w') : PolyBdd (w2 a ν f w w') := by
  show PolyBdd (fun x => a * x * w' x - 1 / ν * Real.exp (w x) * f x + 2 * a)
  exact ((((PolyBdd.const a).mul PolyBdd.id').mul h.pw').sub
    (((PolyBdd.const (1 / ν)).mul h.pE).mul h.pf)).add (PolyBdd.const _)

lemma polyBdd_f3 (h : SteadyProfile a μ ν f f' w w') : PolyBdd (f3 a μ ν f f' w w') := by
  show PolyBdd (fun x => (a * f' x + a * x * f2 a μ ν f f' w x + Real.exp (w x) * w' x * f x -
    (μ - Real.exp (w x)) * f' x) / ν)
  exact (((((PolyBdd.const a).mul h.pf').add
    (((PolyBdd.const a).mul PolyBdd.id').mul h.polyBdd_f2)).add
    ((h.pE.mul h.pw').mul h.pf)).sub (((PolyBdd.const μ).sub h.pE).mul h.pf')).div_const ν

lemma polyBdd_w3 (h : SteadyProfile a μ ν f f' w w') : PolyBdd (w3 a ν f f' w w') := by
  show PolyBdd (fun x => a * w' x + a * x * w2 a ν f w w' x -
    1 / ν * (Real.exp (w x) * w' x * f x + Real.exp (w x) * f' x))
  exact (((PolyBdd.const a).mul h.pw').add
    (((PolyBdd.const a).mul PolyBdd.id').mul h.polyBdd_w2)).sub
    ((PolyBdd.const (1 / ν)).mul (((h.pE.mul h.pw').mul h.pf).add (h.pE.mul h.pf')))

/-- The growth clause of `ClassicalNeumann` from three polynomial bounds. -/
lemma growth_of_polyBdd {φ φ₁ φ₂ : ℝ → ℝ} (h0 : PolyBdd φ) (h1 : PolyBdd φ₁) (h2 : PolyBdd φ₂) :
    ∃ C : ℝ, ∃ k : ℕ, ∀ x, 0 < x →
      |φ x| ≤ C * (1 + x) ^ k ∧ |φ₁ x| ≤ C * (1 + x) ^ k ∧ |φ₂ x| ≤ C * (1 + x) ^ k := by
  obtain ⟨C₀, hC₀, k₀, b₀⟩ := h0.normalize
  obtain ⟨C₁, hC₁, k₁, b₁⟩ := h1.normalize
  obtain ⟨C₂, hC₂, k₂, b₂⟩ := h2.normalize
  refine ⟨C₀ + C₁ + C₂, k₀ + k₁ + k₂, fun x hx => ?_⟩
  have hx1 : (1 : ℝ) ≤ 1 + x := by linarith
  have p0 : (1 + x) ^ k₀ ≤ (1 + x) ^ (k₀ + k₁ + k₂) := pow_le_pow_right₀ hx1 (by omega)
  have p1 : (1 + x) ^ k₁ ≤ (1 + x) ^ (k₀ + k₁ + k₂) := pow_le_pow_right₀ hx1 (by omega)
  have p2 : (1 + x) ^ k₂ ≤ (1 + x) ^ (k₀ + k₁ + k₂) := pow_le_pow_right₀ hx1 (by omega)
  have q : 0 ≤ (1 + x) ^ (k₀ + k₁ + k₂) := by positivity
  refine ⟨(b₀ x hx).trans ?_, (b₁ x hx).trans ?_, (b₂ x hx).trans ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left p0 hC₀, mul_nonneg hC₁ q, mul_nonneg hC₂ q]
  · nlinarith [mul_le_mul_of_nonneg_left p1 hC₁, mul_nonneg hC₀ q, mul_nonneg hC₂ q]
  · nlinarith [mul_le_mul_of_nonneg_left p2 hC₂, mul_nonneg hC₀ q, mul_nonneg hC₁ q]

/-- **The fuel is a classical Neumann function.** -/
theorem cnF (h : SteadyProfile a μ ν f f' w w') : ClassicalNeumann f f' (f2 a μ ν f f' w) where
  deriv1 := fun x hx => h.hasDerivAt_f hx.le
  deriv2 := fun x hx => h.hasDerivAt_f' hx.le
  cont0 := h.continuousOn_f
  cont1 := h.continuousOn_f'
  cont2 := h.continuousOn_f2
  neumann := h.nf
  growth := growth_of_polyBdd h.pf h.pf' h.polyBdd_f2

/-- **The temperature is a classical Neumann function.** -/
theorem cnW (h : SteadyProfile a μ ν f f' w w') : ClassicalNeumann w w' (w2 a ν f w w') where
  deriv1 := fun x hx => h.hasDerivAt_w hx.le
  deriv2 := fun x hx => h.hasDerivAt_w' hx.le
  cont0 := h.continuousOn_w
  cont1 := h.continuousOn_w'
  cont2 := h.continuousOn_w2
  neumann := h.nw
  growth := growth_of_polyBdd h.pw h.pw' h.polyBdd_w2

/-- **The fuel component `-xf'` of the dilation column is a classical Neumann function.** -/
theorem cnFaU (h : SteadyProfile a μ ν f f' w w') :
    ClassicalNeumann (fun x => -(x * f' x)) (fun x => -(f' x + x * f2 a μ ν f f' w x))
      (fun x => -(2 * f2 a μ ν f f' w x + x * f3 a μ ν f f' w w' x)) where
  deriv1 := fun x hx => by
    have h1 : HasDerivAt (fun t => t * f' t) (1 * f' x + x * f2 a μ ν f f' w x) x :=
      (hasDerivAt_id' x).mul (h.hasDerivAt_f' hx.le)
    exact h1.neg.congr_deriv (by ring)
  deriv2 := fun x hx => by
    have h1 : HasDerivAt (fun t => t * f2 a μ ν f f' w t)
        (1 * f2 a μ ν f f' w x + x * f3 a μ ν f f' w w' x) x :=
      (hasDerivAt_id' x).mul (h.hasDerivAt_f2 hx.le)
    exact ((h.hasDerivAt_f' hx.le).add h1).neg.congr_deriv (by ring)
  cont0 := (continuousOn_id.mul h.continuousOn_f').neg
  cont1 := (h.continuousOn_f'.add (continuousOn_id.mul h.continuousOn_f2)).neg
  cont2 := ((continuousOn_const.mul h.continuousOn_f2).add
    (continuousOn_id.mul h.continuousOn_f3)).neg
  neumann := by simp [h.nf]
  growth := growth_of_polyBdd (PolyBdd.id'.mul h.pf').neg (h.pf'.add (PolyBdd.id'.mul
    h.polyBdd_f2)).neg (((PolyBdd.const 2).mul h.polyBdd_f2).add (PolyBdd.id'.mul
    h.polyBdd_f3)).neg

/-- **The temperature component `-xw' - 2` of the dilation column is a classical Neumann
function.** -/
theorem cnFaV (h : SteadyProfile a μ ν f f' w w') :
    ClassicalNeumann (fun x => -(x * w' x) - 2) (fun x => -(w' x + x * w2 a ν f w w' x))
      (fun x => -(2 * w2 a ν f w w' x + x * w3 a ν f f' w w' x)) where
  deriv1 := fun x hx => by
    have h1 : HasDerivAt (fun t => t * w' t) (1 * w' x + x * w2 a ν f w w' x) x :=
      (hasDerivAt_id' x).mul (h.hasDerivAt_w' hx.le)
    exact (h1.neg.sub_const 2).congr_deriv (by ring)
  deriv2 := fun x hx => by
    have h1 : HasDerivAt (fun t => t * w2 a ν f w w' t)
        (1 * w2 a ν f w w' x + x * w3 a ν f f' w w' x) x :=
      (hasDerivAt_id' x).mul (h.hasDerivAt_w2 hx.le)
    exact ((h.hasDerivAt_w' hx.le).add h1).neg.congr_deriv (by ring)
  cont0 := (continuousOn_id.mul h.continuousOn_w').neg.sub continuousOn_const
  cont1 := (h.continuousOn_w'.add (continuousOn_id.mul h.continuousOn_w2)).neg
  cont2 := ((continuousOn_const.mul h.continuousOn_w2).add
    (continuousOn_id.mul h.continuousOn_w3)).neg
  neumann := by simp [h.nw]
  growth := growth_of_polyBdd ((PolyBdd.id'.mul h.pw').neg.sub (PolyBdd.const 2))
    (h.pw'.add (PolyBdd.id'.mul h.polyBdd_w2)).neg
    (((PolyBdd.const 2).mul h.polyBdd_w2).add (PolyBdd.id'.mul h.polyBdd_w3)).neg

/-- **The dilation identity, fuel row** (pointwise):
`ν(-xf')'' - ax(-xf')' + (μ - E)(-xf') - Ef(-xw' - 2) = 2a(-xf') + 2μf`. -/
lemma dilation_u (hν : ν ≠ 0) (x : ℝ) :
    ν * -(2 * f2 a μ ν f f' w x + x * f3 a μ ν f f' w w' x) -
        a * x * -(f' x + x * f2 a μ ν f f' w x) + (μ - Real.exp (w x)) * -(x * f' x) +
        -(Real.exp (w x) * f x) * (-(x * w' x) - 2) =
      2 * a * -(x * f' x) + 2 * μ * f x := by
  unfold f3 f2
  field_simp
  ring

/-- **The dilation identity, thermal row** (pointwise):
`(-xw' - 2)'' - ax(-xw' - 2)' + ν⁻¹E(-xf') + ν⁻¹Ef(-xw' - 2) = 2a(-xw' - 2)`. -/
lemma dilation_v (hν : ν ≠ 0) (x : ℝ) :
    -(2 * w2 a ν f w w' x + x * w3 a ν f f' w w' x) - a * x * -(w' x + x * w2 a ν f w w' x) +
        ν⁻¹ * Real.exp (w x) * -(x * f' x) + ν⁻¹ * (Real.exp (w x) * f x) * (-(x * w' x) - 2) =
      2 * a * (-(x * w' x) - 2) := by
  unfold w3 w2
  field_simp
  ring

end SteadyProfile

/-! ### `𝓛F_a = 2aF_a + 2μF₀` -/

section Dilation

variable {a μ ν : ℝ} {f f' w w' : ℝ → ℝ}

/-- **The dilation column of a classical steady profile** (Lemma `ampv4:family`, the identity
`𝓛F_a = 2aF_a + 2μF₀`): if the coupled profile `P` has `E = e^w`, `F = e^wf` on `(0, ∞)` and
fuel constant `μ`, then the coupled operator maps `F_a = (-xf', -xw' - 2)` to
`2aF_a + 2μF₀`, `F₀ = (f, 0)`. -/
theorem coupledOp_Fa (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν : 0 < ν)
    (h : SteadyProfile a μ ν f f' w w') (P : CoupledProfile) (hPμ : P.μ = μ)
    (hPE : ∀ x, 0 < x → P.E x = Real.exp (w x)) (hPF : ∀ x, 0 < x → P.F x = Real.exp (w x) * f x) :
    coupledOp ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) ⟨((h.cnFaU).toH ha, (h.cnFaV).toH ha),
      Submodule.mem_prod.mpr ⟨(h.cnFaU).mem_ouDomain ha, (h.cnFaV).mem_ouDomain ha⟩⟩ =
      (2 * a : ℂ) • ((h.cnFaU).toH ha, (h.cnFaV).toH ha) + (2 * μ : ℂ) • ((h.cnF).toH ha, 0) := by
  have hU : MemLp (fun x => ((ν * -(2 * SteadyProfile.f2 a μ ν f f' w x +
      x * SteadyProfile.f3 a μ ν f f' w w' x) - a * x * -(f' x + x * SteadyProfile.f2 a μ ν f f' w x) +
      P.Vm.f x * -(x * f' x) + P.Bm.f x * (-(x * w' x) - 2) : ℝ) : ℂ)) 2 (ouMeasure a) :=
    memLp_complex (((h.cnFaU).memLpT ha P.Vm.meas P.Vm.bound ν).add
      ((h.cnFaV).memLpV ha P.Bm.meas P.Bm.bound))
  have hV : MemLp (fun x => ((-(2 * SteadyProfile.w2 a ν f w w' x +
      x * SteadyProfile.w3 a ν f f' w w' x) - a * x * -(w' x + x * SteadyProfile.w2 a ν f w w' x) +
      (P.Cm hν).f x * -(x * f' x) + (P.Rm hν).f x * (-(x * w' x) - 2) : ℝ) : ℂ)) 2
      (ouMeasure a) :=
    memLp_complex ((((h.cnFaV).memLpOU ha).add
      ((h.cnFaU).memLpV ha (P.Cm hν).meas (P.Cm hν).bound)).add
      ((h.cnFaV).memLpV ha (P.Rm hν).meas (P.Rm hν).bound))
  rw [coupledOp_classical ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) h.cnFaU h.cnFaV hU hV]
  have hν0 : ν ≠ 0 := hν.ne'
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst]
    apply Lp.ext
    filter_upwards [hU.coeFn_toLp,
      Lp.coeFn_add ((2 * a : ℂ) • (h.cnFaU).toH ha) ((2 * μ : ℂ) • (h.cnF).toH ha),
      Lp.coeFn_smul (2 * a : ℂ) ((h.cnFaU).toH ha), Lp.coeFn_smul (2 * μ : ℂ) ((h.cnF).toH ha),
      (memLp_complex ((h.cnFaU).memLp0 ha)).coeFn_toLp,
      (memLp_complex ((h.cnF).memLp0 ha)).coeFn_toLp,
      ae_ouMeasure_of_pos (b := a) (fun x hx => hx)] with x e1 e2 e3 e4 e5 e6 hx
    rw [e1, e2, Pi.add_apply, e3, e4, Pi.smul_apply, Pi.smul_apply]
    have e5' : ((h.cnFaU.toH ha : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = ((-(x * f' x) : ℝ) : ℂ) := e5
    have e6' : ((h.cnF.toH ha : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x = ((f x : ℝ) : ℂ) := e6
    rw [e5', e6']
    have hV1 : P.Vm.f x = μ - Real.exp (w x) := by
      show P.μ - P.E x = _
      rw [hPμ, hPE x hx]
    have hB1 : P.Bm.f x = -(Real.exp (w x) * f x) := by
      show -P.F x = _
      rw [hPF x hx]
    simp only [smul_eq_mul]
    rw [hV1, hB1, SteadyProfile.dilation_u (a := a) (μ := μ) (f := f) (f' := f') (w := w)
      (w' := w') hν0 x]
    push_cast; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]
    apply Lp.ext
    filter_upwards [hV.coeFn_toLp, Lp.coeFn_smul (2 * a : ℂ) ((h.cnFaV).toH ha),
      (memLp_complex ((h.cnFaV).memLp0 ha)).coeFn_toLp,
      ae_ouMeasure_of_pos (b := a) (fun x hx => hx)] with x e1 e2 e3 hx
    rw [e1, e2, Pi.smul_apply]
    have e3' : ((h.cnFaV.toH ha : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) x =
        ((-(x * w' x) - 2 : ℝ) : ℂ) := e3
    rw [e3']
    have hC1 : (P.Cm hν).f x = ν⁻¹ * Real.exp (w x) := by
      show ν⁻¹ * P.E x = _
      rw [hPE x hx]
    have hR1 : (P.Rm hν).f x = ν⁻¹ * (Real.exp (w x) * f x) := by
      show ν⁻¹ * P.F x = _
      rw [hPF x hx]
    simp only [smul_eq_mul]
    rw [hC1, hR1, SteadyProfile.dilation_v (a := a) (f := f) (f' := f') (w := w)
      (w' := w') hν0 x]
    push_cast; ring

end Dilation

end ThermoBlowup
