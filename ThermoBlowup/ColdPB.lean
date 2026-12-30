/-
# The pulled-back cold system (Theorem `coldregv3:theorem`, Step 4)

For the parameter derivatives the paper pulls the cold-region functions back to the fixed
interval `[0, 1]` by `ξ = ℓx`. With `c = (c₀, c₁, c₂, c₃) = (ℓ², ℓ²a, ℓ²μ, ℓ²β)` the
boundary problem `coldregv3:bvp` and the Kummer equation become, for `x ∈ [0, 1]`,
```
u_K'' = (c₁ x u_K' - c₂ u_K)/ν,          u'' = (c₁ x u' - c₂ u + c₀ e^w u)/ν,
w''   = c₁ x w' - c₃ e^w u + 2c₁,
```
with `u_K(0) = u(0) = 1`, `u_K'(0) = u'(0) = w'(0) = 0` (`PBSol`). This file proves the integral
representations that Step 4 differentiates:
* `PBSol.wronskian`: `m(u_K u' - u_K' u) = (c₀/ν)∫₀^x m e^w u_K u`, `m = e^{-c₁x²/(2ν)}`;
* `PBSol.psi_eq`: the pulled-back `coldregv3:psi-exact`,
  `Ψ = u'/u - u_K'/u_K = (c₀/ν)∫₀^x exp(c₁(x² - s²)/(2ν) + w(s) + log u_K(s) + log u(s)
  - log u_K(x) - log u(x)) ds`;
* `PBSol.chi_eq`: `χ = log u - log u_K = ∫₀^x Ψ`;
* `PBSol.temp_eq`: `w' = W_c(x) - c₃∫₀^x exp(c₁(x² - s²)/2 + w(s) + log u(s)) ds`, with the free
  flux `W_c(x) = 2c₁∫₀^x e^{c₁(x² - s²)/2}` (the pulled-back `W'`);
* `PBSol.phi_eq`: `w(x) = w(1) - D_c(x) + c₃∫_x^1∫₀^σ exp(…)`, with the pulled-back depth
  `D_c(x) = ∫_x^1 W_c`.
-/
import ThermoBlowup.UnifDeriv
import ThermoBlowup.ColdRegionBVP

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-- The pulled-back cold system on `[0, 1]`, with right derivatives. -/
structure PBSol (ν c₀ c₁ c₂ c₃ : ℝ) (uK uK1 u u1 w w1 : ℝ → ℝ) : Prop where
  cuK : ContinuousOn uK (Icc 0 1)
  cuK1 : ContinuousOn uK1 (Icc 0 1)
  cu : ContinuousOn u (Icc 0 1)
  cu1 : ContinuousOn u1 (Icc 0 1)
  cw : ContinuousOn w (Icc 0 1)
  cw1 : ContinuousOn w1 (Icc 0 1)
  huK : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt uK (uK1 x) (Ici x) x
  huK1 : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt uK1 ((c₁ * x * uK1 x - c₂ * uK x) / ν) (Ici x) x
  hu : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt u (u1 x) (Ici x) x
  hu1 : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt u1
    ((c₁ * x * u1 x - c₂ * u x + c₀ * exp (w x) * u x) / ν) (Ici x) x
  hw : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt w (w1 x) (Ici x) x
  hw1 : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt w1 (c₁ * x * w1 x - c₃ * exp (w x) * u x + 2 * c₁)
    (Ici x) x
  uK0 : uK 0 = 1
  uK10 : uK1 0 = 0
  u0 : u 0 = 1
  u10 : u1 0 = 0
  w10 : w1 0 = 0

/-- The fundamental theorem of calculus with right derivatives on `[0, x] ⊆ [0, 1]`. -/
lemma ftc_right01 {f f' : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hf : ContinuousOn f (Icc 0 1)) (hf' : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Ici s) s)
    (hc : ContinuousOn f' (Icc 0 1)) : ∫ s in (0 : ℝ)..x, f' s = f x - f 0 := by
  have hsub : Icc 0 x ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hx.2
  apply integral_eq_sub_of_hasDeriv_right_of_le hx.1 (hf.mono hsub)
  · intro s hs
    exact (hf' s ⟨hs.1.le, hs.2.trans_le hx.2⟩).mono Ioi_subset_Ici_self
  · exact (hc.mono (by rw [uIcc_of_le hx.1]; exact hsub)).intervalIntegrable

/-- The pulled-back free flux `W_c(x) = 2c₁∫₀^x e^{c₁(x² - s²)/2} ds`. -/
noncomputable def pbW (c₁ x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, 2 * c₁ * exp (c₁ * (x ^ 2 - s ^ 2) / 2)

/-- The pulled-back depth `D_c(x) = ∫_x^1 W_c`. -/
noncomputable def pbD (c₁ x : ℝ) : ℝ := ∫ σ in x..1, pbW c₁ σ

lemma pbW_eq (c₁ x : ℝ) :
    pbW c₁ x = exp (c₁ * x ^ 2 / 2) * ∫ s in (0 : ℝ)..x, exp (-(c₁ * s ^ 2) / 2) * (2 * c₁) := by
  unfold pbW
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext s
  rw [show c₁ * (x ^ 2 - s ^ 2) / 2 = c₁ * x ^ 2 / 2 + -(c₁ * s ^ 2) / 2 by ring, exp_add]
  ring

lemma continuous_pbW (c₁ : ℝ) : Continuous (pbW c₁) := by
  have : pbW c₁ = fun x => exp (c₁ * x ^ 2 / 2) *
      ∫ s in (0 : ℝ)..x, exp (-(c₁ * s ^ 2) / 2) * (2 * c₁) := funext (pbW_eq c₁)
  rw [this]
  exact (by fun_prop : Continuous fun x : ℝ => exp (c₁ * x ^ 2 / 2)).mul
    (continuous_primitive (fun a b => (by fun_prop : Continuous fun s : ℝ =>
      exp (-(c₁ * s ^ 2) / 2) * (2 * c₁)).intervalIntegrable a b) 0)

/-- Pulling the `σ`-dependent Gaussian factor out of the inner integral. -/
lemma pb_inner_eq (c₁ : ℝ) (F : ℝ → ℝ) (σ : ℝ) :
    ∫ s in (0 : ℝ)..σ, exp (c₁ * (σ ^ 2 - s ^ 2) / 2 + F s) =
      exp (c₁ * σ ^ 2 / 2) * ∫ s in (0 : ℝ)..σ, exp (-(c₁ * s ^ 2) / 2 + F s) := by
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext s
  rw [← exp_add]; ring_nf

/-- The inner integral is continuous on `[0, 1]` when `F` is. -/
lemma continuousOn_pb_inner (c₁ : ℝ) {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1)) :
    ContinuousOn (fun σ => ∫ s in (0 : ℝ)..σ, exp (c₁ * (σ ^ 2 - s ^ 2) / 2 + F s)) (Icc 0 1) := by
  have e : (fun σ => ∫ s in (0 : ℝ)..σ, exp (c₁ * (σ ^ 2 - s ^ 2) / 2 + F s)) =
      fun σ => exp (c₁ * σ ^ 2 / 2) * ∫ s in (0 : ℝ)..σ, exp (-(c₁ * s ^ 2) / 2 + F s) :=
    funext (pb_inner_eq c₁ F)
  rw [e]
  have hg : ContinuousOn (fun s => exp (-(c₁ * s ^ 2) / 2 + F s)) (Icc 0 1) :=
    ((by fun_prop : Continuous fun s : ℝ => -(c₁ * s ^ 2) / 2).continuousOn.add hF).rexp
  have hi : IntegrableOn (fun s => exp (-(c₁ * s ^ 2) / 2 + F s)) (uIcc 0 1) volume := by
    rw [uIcc_of_le zero_le_one]; exact hg.integrableOn_Icc
  have hp := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := 1) hi
  rw [uIcc_of_le zero_le_one] at hp
  exact (by fun_prop : Continuous fun σ : ℝ => exp (c₁ * σ ^ 2 / 2)).continuousOn.mul hp

namespace PBSol

variable {ν c₀ c₁ c₂ c₃ : ℝ} {uK uK1 u u1 w w1 : ℝ → ℝ}

/-- **The Wronskian identity** `m(u_K u' - u_K' u) = (c₀/ν)∫₀^x m e^w u_K u`. -/
lemma wronskian (h : PBSol ν c₀ c₁ c₂ c₃ uK uK1 u u1 w w1) (hν : ν ≠ 0) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    exp (-(c₁ * x ^ 2) / (2 * ν)) * (uK x * u1 x - uK1 x * u x) =
      c₀ / ν * ∫ s in (0 : ℝ)..x, exp (-(c₁ * s ^ 2) / (2 * ν)) * exp (w s) * uK s * u s := by
  have hm : ∀ s, HasDerivAt (fun s => exp (-(c₁ * s ^ 2) / (2 * ν)))
      (exp (-(c₁ * s ^ 2) / (2 * ν)) * (-(c₁ * (2 * s)) / (2 * ν))) s := fun s => by
    have := ((hasDerivAt_pow 2 s).const_mul c₁).neg.div_const (2 * ν) |>.exp
    convert this using 1; simp
  have hcont : ContinuousOn (fun s => exp (-(c₁ * s ^ 2) / (2 * ν)) *
      (uK s * u1 s - uK1 s * u s)) (Icc 0 1) :=
    (by fun_prop : Continuous fun s : ℝ => exp (-(c₁ * s ^ 2) / (2 * ν))).continuousOn.mul
      ((h.cuK.mul h.cu1).sub (h.cuK1.mul h.cu))
  have hd : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun s => exp (-(c₁ * s ^ 2) / (2 * ν)) *
      (uK s * u1 s - uK1 s * u s))
      (c₀ / ν * (exp (-(c₁ * s ^ 2) / (2 * ν)) * exp (w s) * uK s * u s)) (Ici s) s := by
    intro s hs
    have := (hm s).hasDerivWithinAt.mul (((h.huK s hs).mul (h.hu1 s hs)).sub
      ((h.huK1 s hs).mul (h.hu s hs)))
    refine this.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply]
    field_simp
    ring
  have hc' : ContinuousOn (fun s => c₀ / ν * (exp (-(c₁ * s ^ 2) / (2 * ν)) * exp (w s) *
      uK s * u s)) (Icc 0 1) :=
    continuousOn_const.mul (((((by fun_prop : Continuous fun s : ℝ =>
      exp (-(c₁ * s ^ 2) / (2 * ν))).continuousOn).mul h.cw.rexp).mul h.cuK).mul h.cu)
  have := ftc_right01 hx hcont hd hc'
  rw [intervalIntegral.integral_const_mul] at this
  rw [this, h.uK0, h.u10, h.uK10, h.u0]
  ring

/-- **The temperature flux identity** `e^{-c₁x²/2} w' = ∫₀^x e^{-c₁s²/2}(2c₁ - c₃ e^w u)`. -/
lemma temp (h : PBSol ν c₀ c₁ c₂ c₃ uK uK1 u u1 w w1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    exp (-(c₁ * x ^ 2) / 2) * w1 x =
      ∫ s in (0 : ℝ)..x, exp (-(c₁ * s ^ 2) / 2) * (2 * c₁ - c₃ * exp (w s) * u s) := by
  have hm : ∀ s, HasDerivAt (fun s => exp (-(c₁ * s ^ 2) / 2))
      (exp (-(c₁ * s ^ 2) / 2) * (-(c₁ * (2 * s)) / 2)) s := fun s => by
    have := ((hasDerivAt_pow 2 s).const_mul c₁).neg.div_const 2 |>.exp
    convert this using 1; simp
  have hcont : ContinuousOn (fun s => exp (-(c₁ * s ^ 2) / 2) * w1 s) (Icc 0 1) :=
    (by fun_prop : Continuous fun s : ℝ => exp (-(c₁ * s ^ 2) / 2)).continuousOn.mul h.cw1
  have hd : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun s => exp (-(c₁ * s ^ 2) / 2) * w1 s)
      (exp (-(c₁ * s ^ 2) / 2) * (2 * c₁ - c₃ * exp (w s) * u s)) (Ici s) s := by
    intro s hs
    have := (hm s).hasDerivWithinAt.mul (h.hw1 s hs)
    refine this.congr_deriv ?_
    ring
  have hc' : ContinuousOn (fun s => exp (-(c₁ * s ^ 2) / 2) * (2 * c₁ - c₃ * exp (w s) * u s))
      (Icc 0 1) :=
    (by fun_prop : Continuous fun s : ℝ => exp (-(c₁ * s ^ 2) / 2)).continuousOn.mul
      (continuousOn_const.sub ((continuousOn_const.mul h.cw.rexp).mul h.cu))
  have := ftc_right01 hx hcont hd hc'
  rw [this, h.w10]
  ring

/-- **The pulled-back `coldregv3:psi-exact`.** -/
lemma psi_eq (h : PBSol ν c₀ c₁ c₂ c₃ uK uK1 u u1 w w1) (hν : ν ≠ 0)
    (huKp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < uK x) (hup : ∀ x ∈ Icc (0 : ℝ) 1, 0 < u x) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    u1 x / u x - uK1 x / uK x = c₀ / ν * ∫ s in (0 : ℝ)..x,
      exp (c₁ * (x ^ 2 - s ^ 2) / (2 * ν) + w s + log (uK s) + log (u s) - log (uK x) -
        log (u x)) := by
  have hW := h.wronskian hν hx
  have hK := huKp x hx
  have hu := hup x hx
  have hint : ∀ s ∈ uIcc 0 x, exp (c₁ * (x ^ 2 - s ^ 2) / (2 * ν) + w s + log (uK s) +
      log (u s) - log (uK x) - log (u x)) = exp (c₁ * x ^ 2 / (2 * ν)) / (uK x * u x) *
      (exp (-(c₁ * s ^ 2) / (2 * ν)) * exp (w s) * uK s * u s) := by
    intro s hs
    rw [uIcc_of_le hx.1] at hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hx.2⟩
    rw [exp_sub, exp_sub, exp_add, exp_add, exp_add, exp_log (huKp s hs'), exp_log (hup s hs'),
      exp_log hK, exp_log hu,
      show c₁ * (x ^ 2 - s ^ 2) / (2 * ν) = c₁ * x ^ 2 / (2 * ν) + -(c₁ * s ^ 2) / (2 * ν) by
        ring, exp_add]
    field_simp
  rw [intervalIntegral.integral_congr hint, intervalIntegral.integral_const_mul]
  have hm : exp (c₁ * x ^ 2 / (2 * ν)) * exp (-(c₁ * x ^ 2) / (2 * ν)) = 1 := by
    rw [← exp_add]; ring_nf; simp
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ s in (0 : ℝ)..x, exp (-(c₁ * s ^ 2) / (2 * ν)) * exp (w s) *
      uK s * u s := ⟨_, rfl⟩
  rw [← hI] at hW ⊢
  have e : c₀ / ν * (exp (c₁ * x ^ 2 / (2 * ν)) / (uK x * u x) * I) =
      exp (c₁ * x ^ 2 / (2 * ν)) / (uK x * u x) * (c₀ / ν * I) := by ring
  rw [e, ← hW]
  have e2 : exp (c₁ * x ^ 2 / (2 * ν)) / (uK x * u x) *
      (exp (-(c₁ * x ^ 2) / (2 * ν)) * (uK x * u1 x - uK1 x * u x)) =
      (exp (c₁ * x ^ 2 / (2 * ν)) * exp (-(c₁ * x ^ 2) / (2 * ν))) *
        ((uK x * u1 x - uK1 x * u x) / (uK x * u x)) := by ring
  rw [e2, hm, one_mul]
  field_simp

/-- `χ = log u - log u_K = ∫₀^x Ψ`. -/
lemma chi_eq (h : PBSol ν c₀ c₁ c₂ c₃ uK uK1 u u1 w w1)
    (huKp : ∀ x ∈ Icc (0 : ℝ) 1, 0 < uK x) (hup : ∀ x ∈ Icc (0 : ℝ) 1, 0 < u x) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    log (u x) - log (uK x) = ∫ s in (0 : ℝ)..x, (u1 s / u s - uK1 s / uK s) := by
  have hcont : ContinuousOn (fun s => log (u s) - log (uK s)) (Icc 0 1) :=
    (h.cu.log fun s hs => (hup s hs).ne').sub (h.cuK.log fun s hs => (huKp s hs).ne')
  have hd : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun s => log (u s) - log (uK s))
      (u1 s / u s - uK1 s / uK s) (Ici s) s := by
    intro s hs
    have hs' := Ico_subset_Icc_self hs
    exact ((h.hu s hs).log (hup s hs').ne').sub ((h.huK s hs).log (huKp s hs').ne')
  have hc' : ContinuousOn (fun s => u1 s / u s - uK1 s / uK s) (Icc 0 1) :=
    (h.cu1.div h.cu fun s hs => (hup s hs).ne').sub (h.cuK1.div h.cuK fun s hs => (huKp s hs).ne')
  rw [ftc_right01 hx hcont hd hc', h.u0, h.uK0, log_one]; ring

/-- **The temperature flux** `w'(x) = W_c(x) - c₃∫₀^x exp(c₁(x² - s²)/2 + w(s) + log u(s)) ds`. -/
lemma temp_eq (h : PBSol ν c₀ c₁ c₂ c₃ uK uK1 u u1 w w1) (hup : ∀ x ∈ Icc (0 : ℝ) 1, 0 < u x)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    w1 x = pbW c₁ x - c₃ * ∫ s in (0 : ℝ)..x,
      exp (c₁ * (x ^ 2 - s ^ 2) / 2 + w s + log (u s)) := by
  have hT := h.temp hx
  have hsub : uIcc 0 x ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
  have hint : ∀ s ∈ uIcc 0 x, exp (c₁ * (x ^ 2 - s ^ 2) / 2 + w s + log (u s)) =
      exp (c₁ * x ^ 2 / 2) * (exp (-(c₁ * s ^ 2) / 2) * exp (w s) * u s) := by
    intro s hs
    rw [exp_add, exp_add, exp_log (hup s (hsub hs)),
      show c₁ * (x ^ 2 - s ^ 2) / 2 = c₁ * x ^ 2 / 2 + -(c₁ * s ^ 2) / 2 by ring, exp_add]
    ring
  rw [intervalIntegral.integral_congr hint, intervalIntegral.integral_const_mul, pbW_eq]
  have hm : exp (c₁ * x ^ 2 / 2) * exp (-(c₁ * x ^ 2) / 2) = 1 := by
    rw [← exp_add]; ring_nf; simp
  have i1 : IntervalIntegrable (fun s => exp (-(c₁ * s ^ 2) / 2) * (2 * c₁)) volume 0 x :=
    (by fun_prop : Continuous fun s : ℝ => exp (-(c₁ * s ^ 2) / 2) * (2 * c₁)).intervalIntegrable
      _ _
  have i2 : IntervalIntegrable (fun s => exp (-(c₁ * s ^ 2) / 2) * exp (w s) * u s) volume 0 x :=
    (((((by fun_prop : Continuous fun s : ℝ => exp (-(c₁ * s ^ 2) / 2)).continuousOn).mul
      h.cw.rexp).mul h.cu).mono hsub).intervalIntegrable
  have hT' : exp (-(c₁ * x ^ 2) / 2) * w1 x = (∫ s in (0 : ℝ)..x, exp (-(c₁ * s ^ 2) / 2) *
      (2 * c₁)) - c₃ * ∫ s in (0 : ℝ)..x, exp (-(c₁ * s ^ 2) / 2) * exp (w s) * u s := by
    rw [hT, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1
      (i2.const_mul c₃)]
    congr 1; funext s; ring
  have e : w1 x = exp (c₁ * x ^ 2 / 2) * (exp (-(c₁ * x ^ 2) / 2) * w1 x) := by
    rw [← mul_assoc, hm, one_mul]
  rw [e, hT']
  ring

/-- **The temperature in the class form**
`w(x) = w(1) - D_c(x) + c₃∫_x^1∫₀^σ exp(c₁(σ² - s²)/2 + w(s) + log u(s)) ds dσ`. -/
lemma phi_eq (h : PBSol ν c₀ c₁ c₂ c₃ uK uK1 u u1 w w1) (hup : ∀ x ∈ Icc (0 : ℝ) 1, 0 < u x)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    w x = w 1 - pbD c₁ x + c₃ * ∫ σ in x..1, ∫ s in (0 : ℝ)..σ,
      exp (c₁ * (σ ^ 2 - s ^ 2) / 2 + w s + log (u s)) := by
  have hsub : Icc x 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hx.1 le_rfl
  -- `w(1) - w(x) = ∫_x^1 w'`
  have hftc : ∫ σ in x..1, w1 σ = w 1 - w x := by
    apply integral_eq_sub_of_hasDeriv_right_of_le hx.2 (h.cw.mono hsub)
    · intro s hs
      exact (h.hw s ⟨hx.1.trans hs.1.le, hs.2⟩).mono Ioi_subset_Ici_self
    · exact (h.cw1.mono (by rw [uIcc_of_le hx.2]; exact hsub)).intervalIntegrable
  have hcongr : ∀ σ ∈ uIcc x 1, w1 σ = pbW c₁ σ - c₃ * ∫ s in (0 : ℝ)..σ,
      exp (c₁ * (σ ^ 2 - s ^ 2) / 2 + w s + log (u s)) := by
    intro σ hσ
    rw [uIcc_of_le hx.2] at hσ
    exact h.temp_eq hup (hsub hσ)
  rw [intervalIntegral.integral_congr hcongr] at hftc
  have i1 : IntervalIntegrable (pbW c₁) volume x 1 := (continuous_pbW c₁).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun σ => ∫ s in (0 : ℝ)..σ,
      exp (c₁ * (σ ^ 2 - s ^ 2) / 2 + w s + log (u s))) volume x 1 := by
    have hF : ContinuousOn (fun s => w s + log (u s)) (Icc 0 1) :=
      h.cw.add (h.cu.log fun s hs => (hup s hs).ne')
    have e : (fun σ => ∫ s in (0 : ℝ)..σ, exp (c₁ * (σ ^ 2 - s ^ 2) / 2 + w s + log (u s))) =
        fun σ => ∫ s in (0 : ℝ)..σ,
          exp (c₁ * (σ ^ 2 - s ^ 2) / 2 + (fun s => w s + log (u s)) s) := by
      funext σ; congr 1; funext s; simp only [add_assoc]
    rw [e]
    exact ((continuousOn_pb_inner c₁ hF).mono hsub).intervalIntegrable_of_Icc hx.2
  rw [intervalIntegral.integral_sub i1 (i2.const_mul c₃), intervalIntegral.integral_const_mul]
    at hftc
  unfold pbD
  linarith

end PBSol

end ThermoBlowup
