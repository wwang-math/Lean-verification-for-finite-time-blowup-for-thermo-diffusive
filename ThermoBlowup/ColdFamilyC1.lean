/-
# The cold solution depends differentiably on its parameters (Theorem `coldregv3:theorem`, Step 4)

The paper proves the `C¹` dependence of the cold solution with the implicit function theorem in
`C([0, 1])`. Here it is obtained by shooting in the initial value `ω = w(0)`:
* the augmented initial-value problem (`ColdShoot.lean`) gives a family of solutions
  `y(x; ω, t)` with a Fréchet derivative and a remainder uniform in `x` (`ode_family_frechet`);
* along `ω` at fixed parameters, the Step 4 bootstrap (`PBHyp.step4`) shows
  `∂_ω w(1) ≥ 4/7` (`omega_deriv_pos`): the linearized problem is a small perturbation of
  `w_ω ≡ 1`;
* for `t` near `t₀` the intermediate value theorem produces a shooting value with
  `w(1; ω, t) = θ(t)`, which by uniqueness in the class is the class solution; this gives the
  continuity of `ω*(t) = w_t(0)`, then its differentiability (`hasDerivAt_implicit`), and finally
  the uniform differentiability of the pulled-back class solutions along the curve
  (`cold_family_PBHyp`), i.e. the hypothesis `PBHyp` of the Step 4 estimates.
-/
import ThermoBlowup.ColdShoot

open Real Set Filter Topology Metric

namespace ThermoBlowup

set_option maxHeartbeats 1000000 in
/-- **The shooting derivative is positive.** Along `s ↦ ω₀ + s` at fixed coefficients, with the
class bounds, kernel estimates and smallness of Step 4 at `s = 0`, the derivative of `w(1)` is at
least `4/7`. -/
theorem omega_deriv_pos {ν c₀ c₁ c₂ c₃ ω₀ X₀ : ℝ} (hν : 0 < ν) (hX₀ : 1 ≤ X₀)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₃ : 0 < c₃) {Ys : ℝ → ℝ → CS}
    (hsol : ∀ᶠ s in 𝓝 (0 : ℝ), ContinuousOn (fun x => Ys x s) (Icc 0 X₀) ∧
      (∀ x ∈ Ico 0 X₀, HasDerivWithinAt (fun x => Ys x s) (coldAug ν x (Ys x s)) (Ici x) x) ∧
      Ys 0 s = ((1, 0, 1, 0, ω₀ + s, 0), (c₀, c₁, c₂, c₃)))
    {m : ℝ} (hm : 0 < m)
    (hpos : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, m ≤ (Ys x s).1.1 ∧ m ≤ (Ys x s).1.2.2.1)
    {Du Dw : ℝ → ℝ}
    (hu : UDeriv (Icc 0 1) (fun x s => (Ys x s).1.2.2.1) Du 0)
    (hw : UDeriv (Icc 0 1) (fun x s => (Ys x s).1.2.2.2.2.1) Dw 0)
    {A : ℝ} (hA0 : 0 ≤ A) (hDub : ∀ x ∈ Icc (0 : ℝ) 1, |Du x| ≤ A) (hmA : m⁻¹ ≤ A)
    {β₀ β₁ : ℝ} {Bk Bk₀ : ℝ → ℝ}
    (hw0 : ∀ s ∈ Icc (0 : ℝ) 1, (Ys s 0).1.2.2.2.2.1 ≤ (Ys 1 0).1.2.2.2.2.1 + 1 - pbD c₁ s)
    (hu2 : ∀ s ∈ Icc (0 : ℝ) 1, (Ys s 0).1.2.2.1 ≤ 2)
    (hmono : MonotoneOn (fun s => (Ys s 0).1.2.2.1 / (Ys s 0).1.1) (Icc 0 1))
    (hK2 : ∀ x ∈ Icc (0 : ℝ) 1, c₀ / ν * ∫ s in (0 : ℝ)..x, ((Ys s 0).1.1 / (Ys x 0).1.1) ^ 2 *
      exp (c₁ * (x ^ 2 - s ^ 2) / (2 * ν)) * exp (-pbD c₁ s / 2) ≤ Bk x)
    (cBk : ContinuousOn Bk (Icc 0 1)) (hBk : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ Bk x)
    (hβ₁ : ∫ x in (0 : ℝ)..1, Bk x ≤ β₁)
    (hK0 : ∀ σ ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..σ, exp (c₁ * (σ ^ 2 - s ^ 2) / 2) *
      exp (-pbD c₁ s / 2) ≤ Bk₀ σ)
    (cBk₀ : ContinuousOn Bk₀ (Icc 0 1)) (hBk₀ : ∀ σ ∈ Icc (0 : ℝ) 1, 0 ≤ Bk₀ σ)
    (hβ₀ : ∫ σ in (0 : ℝ)..1, Bk₀ σ ≤ β₀)
    (hε₁ : exp ((Ys 1 0).1.2.2.2.2.1 + 1) * β₁ ≤ 1 / 16)
    (hε₂ : 2 * exp ((Ys 1 0).1.2.2.2.2.1 + 1) * c₃ * β₀ ≤ 1 / 16) :
    4 / 7 ≤ Dw 1 := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsol0 := hsol.self_of_nhds
  -- the Kummer block does not depend on `s`
  have hK : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, (Ys x s).1.1 = (Ys x 0).1.1 := by
    filter_upwards [hsol] with s hs x hx
    have := kummer_block_eq hν (by linarith) hs.1 hs.2.1 hsol0.1 hsol0.2.1
      (by rw [hs.2.2, hsol0.2.2]) (by rw [hs.2.2, hsol0.2.2]) (by rw [hs.2.2, hsol0.2.2])
      x ⟨hx.1, hx.2.trans hX₀⟩
    exact this.1
  -- the hypotheses of Step 4 along the curve
  have hPB : ∀ᶠ s in 𝓝 (0 : ℝ), PBSol ν c₀ c₁ c₂ c₃ (fun x => (Ys x s).1.1) (fun x => (Ys x s).1.2.1)
      (fun x => (Ys x s).1.2.2.1) (fun x => (Ys x s).1.2.2.2.1) (fun x => (Ys x s).1.2.2.2.2.1)
      (fun x => (Ys x s).1.2.2.2.2.2) := by
    filter_upwards [hsol] with s hs
    have h0 : (Ys 0 s).1.1 = 1 ∧ (Ys 0 s).1.2.1 = 0 ∧ (Ys 0 s).1.2.2.1 = 1 ∧
        (Ys 0 s).1.2.2.2.1 = 0 ∧ (Ys 0 s).1.2.2.2.2.2 = 0 := by
      rw [hs.2.2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have := (pbSol_of_aug hX₀ hs.1 hs.2.1 h0).2
    rw [hs.2.2] at this
    exact this
  have hL : UDeriv (Icc 0 1) (fun x s => log (Ys x s).1.1) (fun _ => 0) 0 := by
    refine (UDeriv.const (fun x => log (Ys x 0).1.1)).congr ?_
    filter_upwards [hK] with s hs x hx
    rw [hs x hx]
  have hl : UDeriv (Icc 0 1) (fun x s => log (Ys x s).1.2.2.1)
      (fun x => ((Ys x 0).1.2.2.1)⁻¹ * Du x) 0 :=
    hu.logComp hm hA0 (hpos.mono fun s hs x hx => (hs x hx).2) hDub hmA
  have H : PBHyp ν 0 (fun _ => c₀) (fun _ => c₁) (fun _ => c₂) (fun _ => c₃)
      (fun x s => (Ys x s).1.1) (fun x s => (Ys x s).1.2.1) (fun x s => (Ys x s).1.2.2.1)
      (fun x s => (Ys x s).1.2.2.2.1) (fun x s => (Ys x s).1.2.2.2.2.1)
      (fun x s => (Ys x s).1.2.2.2.2.2) 0 0 0 (fun _ => 0)
      (fun x => ((Ys x 0).1.2.2.1)⁻¹ * Du x) Dw :=
    ⟨hν, hPB, hpos.mono fun s hs x hx => ⟨hm.trans_le (hs x hx).1, hm.trans_le (hs x hx).2⟩,
      hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, hL, hl, hw⟩
  have h4 := H.step4 (KL := 0) (Hd := 0) (T := 4 * |Dw 1|) hc₀ hc₁ hc₃ hw0 hu2 hmono
    (fun _ _ => by simp) hK2 cBk hBk hβ₁ hK0 cBk₀ hBk₀ hβ₀ hε₁ hε₂ (by simp)
    (by simp; ring) 0 hI0
  -- `Dw(0) = 1`
  have hDw0 : Dw 0 = 1 := by
    have h1 := hw.hasDerivAt hI0
    have h2 : (fun s => (Ys 0 s).1.2.2.2.2.1) =ᶠ[𝓝 0] fun s => ω₀ + s := by
      filter_upwards [hsol] with s hs
      rw [hs.2.2]
    have h3 : HasDerivAt (fun s => ω₀ + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add ω₀
    exact h1.unique (h3.congr_of_eventuallyEq h2)
  have h5 := h4.2
  rw [hDw0, zero_mul, add_zero] at h5
  have h6 : 3 * (2 * exp ((Ys 1 0).1.2.2.2.2.1 + 1) * c₃ * β₀) * (4 * |Dw 1|) ≤ 3 / 4 * |Dw 1| := by
    have := mul_le_mul_of_nonneg_right hε₂ (by positivity : (0 : ℝ) ≤ 12 * |Dw 1|)
    nlinarith [abs_nonneg (Dw 1)]
  have h7 := h5.trans h6
  rcases le_or_gt 0 (Dw 1) with hD | hD
  · rw [abs_of_nonneg hD] at h7
    have := le_abs_self (1 - Dw 1)
    linarith
  · rw [abs_of_neg hD] at h7
    have := abs_nonneg (1 - Dw 1)
    have : 1 - Dw 1 ≤ |1 - Dw 1| := le_abs_self _
    linarith

/-! ### Projections of the augmented state -/

/-- `Y ↦ u_K`. -/
noncomputable def prK : CS →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ × ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ × ℝ))

/-- `Y ↦ u`. -/
noncomputable def prU : CS →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ × ℝ))))

/-- `Y ↦ w`. -/
noncomputable def prW : CS →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ × ℝ)).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ × ℝ))))))

lemma prK_apply (Y : CS) : prK Y = Y.1.1 := rfl
lemma prU_apply (Y : CS) : prU Y = Y.1.2.2.1 := rfl
lemma prW_apply (Y : CS) : prW Y = Y.1.2.2.2.2.1 := rfl

/-- The three components are bounded by the norm. -/
lemma abs_comp_le (V : CS) : |V.1.1| ≤ ‖V‖ ∧ |V.1.2.2.1| ≤ ‖V‖ ∧ |V.1.2.2.2.2.1| ≤ ‖V‖ ∧
    ‖V.2‖ ≤ ‖V‖ := by
  have h1 := norm_fst_le V
  have h2 := norm_fst_le V.1
  have h3 := norm_snd_le V.1
  have h4 := norm_snd_le V.1.2
  have h5 := norm_fst_le V.1.2.2
  have h6 := norm_snd_le V.1.2.2
  have h7 := norm_snd_le V.1.2.2.2
  have h8 := norm_fst_le V.1.2.2.2.2
  have h9 := norm_snd_le V
  simp only [Real.norm_eq_abs] at h2 h5 h8
  exact ⟨by linarith, by linarith, by linarith, h9⟩

/-- The norm of the initial-value difference. -/
lemma norm_y0_sub (ω ω' : ℝ) (κ κ' : ℝ × ℝ × ℝ × ℝ) :
    ‖((((1 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ), ω, (0 : ℝ)), κ) : CS) - ((1, 0, 1, 0, ω', 0), κ')‖ ≤
      |ω - ω'| + ‖κ - κ'‖ := by
  have e : ((((1 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ), ω, (0 : ℝ)), κ) : CS) - ((1, 0, 1, 0, ω', 0), κ') =
      (((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ω - ω', (0 : ℝ)), κ - κ') := by
    ext <;> simp
  rw [e, Prod.norm_def, Prod.norm_def, Prod.norm_def, Prod.norm_def, Prod.norm_def, Prod.norm_def]
  simp only [norm_zero, Real.norm_eq_abs]
  have h1 : 0 ≤ ‖κ - κ'‖ := norm_nonneg _
  have h2 : 0 ≤ |ω - ω'| := abs_nonneg _
  apply max_le
  · have h3 : (0 : ℝ) ≤ |ω - ω'| + ‖κ - κ'‖ := by linarith
    have h4 : |ω - ω'| ≤ |ω - ω'| + ‖κ - κ'‖ := by linarith
    exact max_le h3 (max_le h3 (max_le h3 (max_le h3 (max_le h4 h3))))
  · linarith

set_option maxHeartbeats 8000000 in
/-- **The cold class solutions are uniformly differentiable along curves of parameters**
(Theorem `coldregv3:theorem`, Step 4, "`C¹` dependence of the fixed point"). Let
`t ↦ (a, μ, ℓ, β, θ)` be differentiable at `t₀`, with the Kummer data `ColdData`, the smallness
of `cold_bvp` and class solutions `(U_t, w_t)` for `t` near `t₀`. Assume at `t₀` the margin
`φ ≤ 1/2`, `0 < U ≤ 2`, the monotonicity of `U/U_K`, and the pulled-back kernel estimates with
the smallness of Step 4. Then the pulled-back family satisfies `PBHyp` (so `PBHyp.step4`
applies), with `Dw(1) = θ'`. -/
theorem cold_family_PBHyp {ν CB t₀ : ℝ} (hν : 0 < ν)
    {a μ ℓ β θ P : ℝ → ℝ} {a' μ' ℓ' β' θ' : ℝ}
    (ha : HasDerivAt a a' t₀) (hμ : HasDerivAt μ μ' t₀) (hℓd : HasDerivAt ℓ ℓ' t₀)
    (hβd : HasDerivAt β β' t₀) (hθ : HasDerivAt θ θ' t₀)
    {UK UK' U U' w w' : ℝ → ℝ → ℝ}
    (hD : ∀ᶠ t in 𝓝 t₀, ColdData ν (a t) (μ t) (ℓ t) (P t) CB (UK t) (UK' t))
    (hβ : ∀ᶠ t in 𝓝 t₀, 0 < β t)
    (hS : ∀ᶠ t in 𝓝 t₀, 9 * exp (θ t + 1) * CB / (ν * P t ^ 2) ≤ 1 / 2 ∧
      27 * β t * exp (θ t + 1) * CB / P t ^ 2 ≤ 1 / 2)
    (hcl : ∀ᶠ t in 𝓝 t₀, ColdClass ν (a t) (μ t) (ℓ t) (β t) (θ t) (U t) (U' t) (w t) (w' t))
    (hφ₀ : ∀ ξ ∈ Icc 0 (ℓ t₀), w t₀ ξ - (θ t₀ - depth (a t₀) (ℓ t₀) ξ) ≤ 1 / 2)
    (hU₀ : ∀ ξ ∈ Icc 0 (ℓ t₀), 0 < U t₀ ξ ∧ U t₀ ξ ≤ 2)
    (hmono₀ : MonotoneOn (fun ξ => U t₀ ξ / UK t₀ ξ) (Icc 0 (ℓ t₀)))
    {β₀ β₁ : ℝ} {Bk Bk₀ : ℝ → ℝ}
    (hK2 : ∀ x ∈ Icc (0 : ℝ) 1, ℓ t₀ ^ 2 / ν * ∫ s in (0 : ℝ)..x,
      (UK t₀ (ℓ t₀ * s) / UK t₀ (ℓ t₀ * x)) ^ 2 *
        exp (ℓ t₀ ^ 2 * a t₀ * (x ^ 2 - s ^ 2) / (2 * ν)) *
          exp (-pbD (ℓ t₀ ^ 2 * a t₀) s / 2) ≤ Bk x)
    (cBk : ContinuousOn Bk (Icc 0 1)) (hBk : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ Bk x)
    (hβ₁ : ∫ x in (0 : ℝ)..1, Bk x ≤ β₁)
    (hK0 : ∀ σ ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..σ,
      exp (ℓ t₀ ^ 2 * a t₀ * (σ ^ 2 - s ^ 2) / 2) * exp (-pbD (ℓ t₀ ^ 2 * a t₀) s / 2) ≤ Bk₀ σ)
    (cBk₀ : ContinuousOn Bk₀ (Icc 0 1)) (hBk₀ : ∀ σ ∈ Icc (0 : ℝ) 1, 0 ≤ Bk₀ σ)
    (hβ₀ : ∫ σ in (0 : ℝ)..1, Bk₀ σ ≤ β₀)
    (hε₁ : exp (θ t₀ + 1) * β₁ ≤ 1 / 16)
    (hε₂ : 2 * exp (θ t₀ + 1) * (ℓ t₀ ^ 2 * β t₀) * β₀ ≤ 1 / 16) :
    ∃ DL Dl Dw : ℝ → ℝ, PBHyp ν t₀ (fun t => ℓ t ^ 2) (fun t => ℓ t ^ 2 * a t)
      (fun t => ℓ t ^ 2 * μ t) (fun t => ℓ t ^ 2 * β t)
      (fun x t => UK t (ℓ t * x)) (fun x t => ℓ t * UK' t (ℓ t * x)) (fun x t => U t (ℓ t * x))
      (fun x t => ℓ t * U' t (ℓ t * x)) (fun x t => w t (ℓ t * x))
      (fun x t => ℓ t * w' t (ℓ t * x))
      (2 * ℓ t₀ * ℓ') (2 * ℓ t₀ * ℓ' * a t₀ + ℓ t₀ ^ 2 * a') (2 * ℓ t₀ * ℓ' * β t₀ + ℓ t₀ ^ 2 * β')
      DL Dl Dw ∧ Dw 1 = θ' := by
  have hD₀ := hD.self_of_nhds
  have hcl₀ := hcl.self_of_nhds
  have hℓ0 : 0 < ℓ t₀ := hD₀.hℓ
  have ha0 : 0 < a t₀ := hD₀.ha
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  ------------------------------------------------------------------
  -- A. the pulled-back base and its extension
  have hpb : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt
      (pbState (ℓ t) (a t) (μ t) (β t) (UK t) (UK' t) (U t) (U' t) (w t) (w' t))
      (coldAug ν x (pbState (ℓ t) (a t) (μ t) (β t) (UK t) (UK' t) (U t) (U' t) (w t) (w' t) x))
      x := by
    filter_upwards [hD, hcl] with t h1 h2 x hx
    exact aug_of_phys hν.ne' h1.hℓ h1.hUK h1.hUK' h2.ode hx
  have hbase := hpb.self_of_nhds
  obtain ⟨δ, hδ, Y₁, hY₁e, hY₁c, hY₁d⟩ := ode_extend_right zero_le_one (continuous_coldAug ν)
    (hasFDerivAt_coldAug ν) (continuous_coldD ν)
    (fun x hx => (hbase x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hbase x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
  have hX : (1 : ℝ) < 1 + δ := by linarith
  have hIX : Icc (0 : ℝ) 1 ⊆ Icc 0 (1 + δ) := Icc_subset_Icc le_rfl hX.le
  ------------------------------------------------------------------
  -- B. the coefficients and the family
  have hℓ2 : HasDerivAt (fun t => ℓ t ^ 2) (2 * ℓ t₀ * ℓ') t₀ := by
    have := hℓd.pow 2; refine this.congr_deriv ?_; simp
  have hc₁ : HasDerivAt (fun t => ℓ t ^ 2 * a t) (2 * ℓ t₀ * ℓ' * a t₀ + ℓ t₀ ^ 2 * a') t₀ :=
    hℓ2.mul ha
  have hc₂ : HasDerivAt (fun t => ℓ t ^ 2 * μ t) (2 * ℓ t₀ * ℓ' * μ t₀ + ℓ t₀ ^ 2 * μ') t₀ :=
    hℓ2.mul hμ
  have hc₃ : HasDerivAt (fun t => ℓ t ^ 2 * β t) (2 * ℓ t₀ * ℓ' * β t₀ + ℓ t₀ ^ 2 * β') t₀ :=
    hℓ2.mul hβd
  have hκd := hℓ2.prodMk (hc₁.prodMk (hc₂.prodMk hc₃))
  have hκc : ContinuousAt (fun t => ((ℓ t ^ 2, ℓ t ^ 2 * a t, ℓ t ^ 2 * μ t, ℓ t ^ 2 * β t) :
      ℝ × ℝ × ℝ × ℝ)) t₀ := hκd.continuousAt
  have hy0d : DifferentiableAt ℝ (fun r : ℝ × ℝ => ((((1 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ), r.1,
      (0 : ℝ)), (ℓ r.2 ^ 2, ℓ r.2 ^ 2 * a r.2, ℓ r.2 ^ 2 * μ r.2, ℓ r.2 ^ 2 * β r.2)) : CS))
      (w t₀ 0, t₀) := by
    have h1 : DifferentiableAt ℝ (fun r : ℝ × ℝ =>
        ((ℓ r.2 ^ 2, ℓ r.2 ^ 2 * a r.2, ℓ r.2 ^ 2 * μ r.2, ℓ r.2 ^ 2 * β r.2) :
          ℝ × ℝ × ℝ × ℝ)) (w t₀ 0, t₀) :=
      DifferentiableAt.comp (g := fun t => ((ℓ t ^ 2, ℓ t ^ 2 * a t, ℓ t ^ 2 * μ t,
        ℓ t ^ 2 * β t) : ℝ × ℝ × ℝ × ℝ)) (f := fun r : ℝ × ℝ => r.2) (w t₀ 0, t₀)
        hκd.differentiableAt differentiableAt_snd
    have h2 : DifferentiableAt ℝ (fun r : ℝ × ℝ => r.1) (w t₀ 0, t₀) := differentiableAt_fst
    exact ((differentiableAt_const (1 : ℝ)).prodMk ((differentiableAt_const (0 : ℝ)).prodMk
      ((differentiableAt_const (1 : ℝ)).prodMk ((differentiableAt_const (0 : ℝ)).prodMk
        (h2.prodMk (differentiableAt_const (0 : ℝ))))))).prodMk h1
  have hY₁0 : Y₁ 0 = ((((1 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ), w t₀ 0, (0 : ℝ)),
      (ℓ t₀ ^ 2, ℓ t₀ ^ 2 * a t₀, ℓ t₀ ^ 2 * μ t₀, ℓ t₀ ^ 2 * β t₀)) : CS) := by
    rw [hY₁e 0 hI0]
    simp only [pbState, mul_zero]
    rw [hD₀.init, hD₀.init', hcl₀.U0, hcl₀.U'0, hcl₀.w'0, mul_zero]
  obtain ⟨ρ, hρ, Kc, hKc, y, J, hy, hyb, hylip, hJf, hJc, hunif⟩ := ode_family_frechet
    (by linarith : (0 : ℝ) ≤ 1 + δ) (continuous_coldAug ν) (hasFDerivAt_coldAug ν)
    (continuous_coldD ν) hY₁c hY₁d hy0d.hasFDerivAt hY₁0.symm
  ------------------------------------------------------------------
  -- C. the base on `[0, 1]`, bounds, margins
  have hyb' : ∀ x ∈ Icc (0 : ℝ) 1, y x (w t₀ 0, t₀) =
      pbState (ℓ t₀) (a t₀) (μ t₀) (β t₀) (UK t₀) (UK' t₀) (U t₀) (U' t₀) (w t₀) (w' t₀) x :=
    fun x hx => by rw [hyb x (hIX hx), hY₁e x hx]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hJc
  have hJb : ∀ x ∈ Icc (0 : ℝ) (1 + δ), ‖J x‖ ≤ |M| :=
    fun x hx => (hM x hx).trans (le_abs_self M)
  have hM0 : (0 : ℝ) ≤ |M| := abs_nonneg M
  have hℓx : ∀ x ∈ Icc (0 : ℝ) 1, ℓ t₀ * x ∈ Icc 0 (ℓ t₀) := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  obtain ⟨m₀, hm₀, hm₀b⟩ : ∃ m₀ > 0, ∀ x ∈ Icc (0 : ℝ) 1,
      m₀ ≤ UK t₀ (ℓ t₀ * x) ∧ m₀ ≤ U t₀ (ℓ t₀ * x) := by
    have hcK : ContinuousOn (fun x => UK t₀ (ℓ t₀ * x)) (Icc 0 1) :=
      hD₀.continuousOn_UK.comp (continuousOn_const.mul continuousOn_id) hℓx
    have hcU0 : ContinuousOn (U t₀) (Icc 0 (ℓ t₀)) :=
      fun ξ hξ => ((hcl₀.ode ξ hξ).1).continuousAt.continuousWithinAt
    have hcU : ContinuousOn (fun x => U t₀ (ℓ t₀ * x)) (Icc 0 1) :=
      hcU0.comp (continuousOn_const.mul continuousOn_id) hℓx
    obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, hI0⟩ (hcK.inf hcU)
    refine ⟨min (UK t₀ (ℓ t₀ * xm)) (U t₀ (ℓ t₀ * xm)),
      lt_min (hD₀.pos _ (hℓx xm hxm)) (hU₀ _ (hℓx xm hxm)).1, fun x hx => ?_⟩
    have : min (UK t₀ (ℓ t₀ * xm)) (U t₀ (ℓ t₀ * xm)) ≤
        min (UK t₀ (ℓ t₀ * x)) (U t₀ (ℓ t₀ * x)) := hmin hx
    exact ⟨this.trans (min_le_left _ _), this.trans (min_le_right _ _)⟩
  -- the distance to the base
  have hclose : ∀ r ∈ ball (w t₀ 0, t₀) ρ, ∀ x ∈ Icc (0 : ℝ) 1,
      ‖y x r - y x (w t₀ 0, t₀)‖ ≤ Kc * (|r.1 - w t₀ 0| + ‖((ℓ r.2 ^ 2, ℓ r.2 ^ 2 * a r.2,
        ℓ r.2 ^ 2 * μ r.2, ℓ r.2 ^ 2 * β r.2) : ℝ × ℝ × ℝ × ℝ) -
        (ℓ t₀ ^ 2, ℓ t₀ ^ 2 * a t₀, ℓ t₀ ^ 2 * μ t₀, ℓ t₀ ^ 2 * β t₀)‖) := by
    intro r hr x hx
    refine (hylip r hr _ (mem_ball_self hρ) x (hIX hx)).trans
      (mul_le_mul_of_nonneg_left ?_ hKc)
    exact norm_y0_sub _ _ _ _
  ------------------------------------------------------------------
  -- D. the shooting derivative along `ω`
  have hγω : HasDerivAt (fun s : ℝ => ((w t₀ 0 + s, t₀) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_add (w t₀ 0)).prodMk (hasDerivAt_const (0 : ℝ) t₀)
    simpa using this
  have hγω0 : ((w t₀ 0 + 0, t₀) : ℝ × ℝ) = (w t₀ 0, t₀) := by simp
  have hballω : ∀ᶠ s in 𝓝 (0 : ℝ), ((w t₀ 0 + s, t₀) : ℝ × ℝ) ∈ ball (w t₀ 0, t₀) ρ := by
    have : Tendsto (fun s : ℝ => ((w t₀ 0 + s, t₀) : ℝ × ℝ)) (𝓝 0) (𝓝 (w t₀ 0, t₀)) := by
      rw [← hγω0]; exact hγω.continuousAt.tendsto
    exact this.eventually (ball_mem_nhds _ hρ)
  have hUω := (UDeriv.of_fderiv_uniform hM0 hunif hJb hγω hγω0 prU).mono hIX
  have hWω := (UDeriv.of_fderiv_uniform hM0 hunif hJb hγω hγω0 prW).mono hIX
  have hDw1 : 4 / 7 ≤ prW (J 1 (1, 0)) := by
    have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), Kc * |s| ≤ m₀ / 2 := by
      have : Tendsto (fun s : ℝ => Kc * |s|) (𝓝 0) (𝓝 (Kc * |0|)) :=
        (continuous_const.mul continuous_abs).tendsto 0
      rw [abs_zero, mul_zero] at this
      exact this.eventually (ge_mem_nhds (by linarith))
    refine omega_deriv_pos (X₀ := 1 + δ) (Ys := fun x s => y x (w t₀ 0 + s, t₀))
      (ω₀ := w t₀ 0) (c₀ := ℓ t₀ ^ 2) (c₁ := ℓ t₀ ^ 2 * a t₀) (c₂ := ℓ t₀ ^ 2 * μ t₀)
      (c₃ := ℓ t₀ ^ 2 * β t₀) hν hX.le
      (by positivity) (mul_pos (pow_pos hℓ0 2) ha0) (mul_pos (pow_pos hℓ0 2) hβ.self_of_nhds)
      ?_ (m := m₀ / 2) (by positivity) ?_ (hUω.congr (Eventually.of_forall fun s x _ =>
        prU_apply _)) (hWω.congr (Eventually.of_forall fun s x _ => prW_apply _))
      (A := max (|M| * ‖((1, 0) : ℝ × ℝ)‖) (m₀ / 2)⁻¹) (le_max_of_le_right (by positivity))
      ?_ (le_max_right _ _) ?_ ?_ ?_ ?_ cBk hBk hβ₁ ?_ cBk₀ hBk₀ hβ₀ ?_ ?_
    · filter_upwards [hballω] with s hs
      obtain ⟨h1, h2, h3⟩ := hy _ hs
      exact ⟨h2, h3, h1⟩
    · filter_upwards [hballω, hsmall] with s hs hsm x hx
      have h1 := hclose _ hs x hx
      simp only [sub_self, norm_zero, add_zero, add_sub_cancel_left] at h1
      obtain ⟨c1, c2, -, -⟩ := abs_comp_le (y x (w t₀ 0 + s, t₀) - y x (w t₀ 0, t₀))
      rw [hyb' x hx] at c1 c2 h1
      simp only [Prod.fst_sub, Prod.snd_sub, pbState] at c1 c2
      have e1 := (abs_le.mp (c1.trans (h1.trans hsm))).1
      have e2 := (abs_le.mp (c2.trans (h1.trans hsm))).1
      constructor <;> linarith [(hm₀b x hx).1, (hm₀b x hx).2]
    · intro x hx
      refine (abs_comp_le _).2.1.trans ?_ |>.trans (le_max_left _ _)
      exact ((J x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hJb x (hIX hx))
        (norm_nonneg _))
    · intro s hs
      simp only [hγω0]
      rw [hyb' s hs, hyb' 1 hI1]
      simp only [pbState, mul_one]
      rw [hcl₀.wℓ]
      have h1 := hφ₀ (ℓ t₀ * s) (hℓx s hs)
      rw [depth_scale hℓ0, ← pbD_eq_depth, mul_comm (a t₀)] at h1
      linarith
    · intro s hs
      rw [hγω0, hyb' s hs]
      exact (hU₀ _ (hℓx s hs)).2
    · intro s hs r hr hsr
      simp only [hγω0]
      rw [hyb' s hs, hyb' r hr]
      simp only [pbState]
      exact hmono₀ (hℓx s hs) (hℓx r hr) (mul_le_mul_of_nonneg_left hsr hℓ0.le)
    · intro x hx
      simp only [hγω0]
      refine le_of_eq_of_le ?_ (hK2 x hx)
      rw [hyb' x hx]
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hx.1] at hs
      simp only [pbState, hyb' s ⟨hs.1, hs.2.trans hx.2⟩]
    · exact hK0
    · simp only [hγω0]
      rw [hyb' 1 hI1]
      simp only [pbState, mul_one]
      rw [hcl₀.wℓ]; exact hε₁
    · simp only [hγω0]
      rw [hyb' 1 hI1]
      simp only [pbState, mul_one]
      rw [hcl₀.wℓ]; exact hε₂
  ------------------------------------------------------------------
  -- E. the shooting function `G(ω, t) = w(1)` and its linearization
  have hGd : HasFDerivAt (fun r : ℝ × ℝ => (y 1 r).1.2.2.2.2.1) (prW.comp (J 1))
      (w t₀ 0, t₀) := prW.hasFDerivAt.comp (w t₀ 0, t₀) (hJf 1 (hIX hI1))
  have hG0 : (y 1 (w t₀ 0, t₀)).1.2.2.2.2.1 = θ t₀ := by
    rw [hyb' 1 hI1]; simp only [pbState, mul_one]; exact hcl₀.wℓ
  obtain ⟨g, hgdef⟩ : ∃ g, prW (J 1 (1, 0)) = g := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, prW (J 1 (0, 1)) = B := ⟨_, rfl⟩
  have hg : 0 < g := by rw [← hgdef]; linarith
  have hJ1 : ∀ v : ℝ × ℝ, prW (J 1 v) = v.1 * g + v.2 * B := by
    intro v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul, hgdef, hBdef]
  obtain ⟨ε₁, hε₁0, hε₁⟩ := Metric.eventually_nhds_iff.mp (hunif (g / 4) (by positivity))
  -- the base inequality for the margin of `φ`
  have hbaseφ : ∀ x ∈ Icc (0 : ℝ) 1,
      w t₀ (ℓ t₀ * x) - θ t₀ + pbD (ℓ t₀ ^ 2 * a t₀) x ≤ 1 / 2 := by
    intro x hx
    have h1 := hφ₀ (ℓ t₀ * x) (hℓx x hx)
    rw [depth_scale hℓ0, ← pbD_eq_depth, mul_comm (a t₀)] at h1
    linarith
  -- closeness to the base gives the margins
  have hnear : ∀ r : ℝ × ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ‖y x r - y x (w t₀ 0, t₀)‖ ≤ m₀ / 2 →
      m₀ / 2 ≤ (y x r).1.1 ∧ m₀ / 2 ≤ (y x r).1.2.2.1 := by
    intro r x hx h
    obtain ⟨c1, c2, -, -⟩ := abs_comp_le (y x r - y x (w t₀ 0, t₀))
    rw [hyb' x hx] at c1 c2 h
    simp only [Prod.fst_sub, Prod.snd_sub, pbState] at c1 c2
    have e1 := (abs_le.mp (c1.trans h)).1
    have e2 := (abs_le.mp (c2.trans h)).1
    constructor <;> linarith [(hm₀b x hx).1, (hm₀b x hx).2]
  have hnearw : ∀ r : ℝ × ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ‖y x r - y x (w t₀ 0, t₀)‖ ≤ 1 / 8 →
      |(y x r).1.2.2.2.2.1 - w t₀ (ℓ t₀ * x)| ≤ 1 / 8 := by
    intro r x hx h
    obtain ⟨-, -, c3, -⟩ := abs_comp_le (y x r - y x (w t₀ 0, t₀))
    rw [hyb' x hx] at c3 h
    simp only [Prod.fst_sub, Prod.snd_sub, pbState] at c3
    exact c3.trans h
  -- the constants of the pulled-back depth
  have hc10 : 0 < ℓ t₀ ^ 2 * a t₀ := mul_pos (pow_pos hℓ0 2) ha0
  obtain ⟨L, hLdef⟩ : ∃ L, (2 / (ℓ t₀ ^ 2 * a t₀) + 1 / 2) *
      (4 * (ℓ t₀ ^ 2 * a t₀) * exp (2 * (ℓ t₀ ^ 2 * a t₀))) = L := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [← hLdef]; positivity
  ------------------------------------------------------------------
  -- F. existence and identification for `t` near `t₀`
  have hkey : ∀ ε > 0, ε ≤ ε₁ / 2 → ε ≤ ρ / 2 → (Kc + 1) * ε ≤ m₀ / 4 →
      (Kc + 1) * ε ≤ 1 / 16 → ∀ᶠ t in 𝓝 t₀, |w t 0 - w t₀ 0| ≤ ε ∧
        (∀ x ∈ Icc (0 : ℝ) 1, y x (w t 0, t) =
          pbState (ℓ t) (a t) (μ t) (β t) (UK t) (UK' t) (U t) (U' t) (w t) (w' t) x) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, m₀ / 2 ≤ (y x (w t 0, t)).1.1 ∧
          m₀ / 2 ≤ (y x (w t 0, t)).1.2.2.1) := by
    intro ε hε hε1 hε2 hε3 hε4
    have hθc : ContinuousAt θ t₀ := hθ.continuousAt
    have hℓc : ContinuousAt ℓ t₀ := hℓd.continuousAt
    have hac : ContinuousAt a t₀ := ha.continuousAt
    have hμc : ContinuousAt μ t₀ := hμ.continuousAt
    have hβc : ContinuousAt β t₀ := hβd.continuousAt
    have ev1 : ∀ᶠ t in 𝓝 t₀, |t - t₀| < ε := by
      filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
      rwa [mem_ball, Real.dist_eq] at ht
    have ev2 : ∀ᶠ t in 𝓝 t₀, |t - t₀| * |B| + |θ t - θ t₀| < ε * g / 4 := by
      have hc : ContinuousAt (fun t => |t - t₀| * |B| + |θ t - θ t₀|) t₀ := by fun_prop
      refine Tendsto.eventually_lt_const ?_ hc.tendsto
      simp only [sub_self, abs_zero, zero_mul, add_zero]; positivity
    have hκ' : ContinuousAt (fun t => Kc * ‖((ℓ t ^ 2, ℓ t ^ 2 * a t, ℓ t ^ 2 * μ t,
        ℓ t ^ 2 * β t) : ℝ × ℝ × ℝ × ℝ) - (ℓ t₀ ^ 2, ℓ t₀ ^ 2 * a t₀, ℓ t₀ ^ 2 * μ t₀,
        ℓ t₀ ^ 2 * β t₀)‖) t₀ := by fun_prop
    have ev3 : ∀ᶠ t in 𝓝 t₀, Kc * ‖((ℓ t ^ 2, ℓ t ^ 2 * a t, ℓ t ^ 2 * μ t,
        ℓ t ^ 2 * β t) : ℝ × ℝ × ℝ × ℝ) - (ℓ t₀ ^ 2, ℓ t₀ ^ 2 * a t₀, ℓ t₀ ^ 2 * μ t₀,
        ℓ t₀ ^ 2 * β t₀)‖ < min (m₀ / 4) (1 / 16) := by
      refine Tendsto.eventually_lt_const ?_ hκ'.tendsto
      simp only [sub_self, norm_zero, mul_zero]
      exact lt_min (by positivity) (by norm_num)
    have hc₁c : ContinuousAt (fun t => |ℓ t ^ 2 * a t - ℓ t₀ ^ 2 * a t₀|) t₀ := by fun_prop
    have ev4 : ∀ᶠ t in 𝓝 t₀, |ℓ t ^ 2 * a t - ℓ t₀ ^ 2 * a t₀| <
        min (ℓ t₀ ^ 2 * a t₀ / 2) (1 / (4 * (L + 1))) := by
      refine Tendsto.eventually_lt_const ?_ hc₁c.tendsto
      simp only [sub_self, abs_zero]
      exact lt_min (by positivity) (by positivity)
    filter_upwards [hD, hβ, hS, hcl, hpb, ev1, ev2, ev3, ev4] with t hDt hβt hSt hclt hpbt
      ht1 ht2 ht3 ht4
    -- the points of the segment
    have hdist : ∀ ω, |ω - w t₀ 0| ≤ ε → dist ((ω, t) : ℝ × ℝ) (w t₀ 0, t₀) ≤ ε := by
      intro ω hω
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_le hω ht1.le
    have hball : ∀ ω, |ω - w t₀ 0| ≤ ε → ((ω, t) : ℝ × ℝ) ∈ ball (w t₀ 0, t₀) ρ :=
      fun ω hω => mem_ball.mpr ((hdist ω hω).trans_lt (by linarith))
    -- the linearization along the segment
    have hlin : ∀ ω, |ω - w t₀ 0| ≤ ε →
        |(y 1 (ω, t)).1.2.2.2.2.1 - θ t₀ - ((ω - w t₀ 0) * g + (t - t₀) * B)| ≤ g / 4 * ε := by
      intro ω hω
      have h := hε₁ ((hdist ω hω).trans_lt (by linarith)) 1 (hIX hI1)
      have hn : ‖((ω, t) : ℝ × ℝ) - (w t₀ 0, t₀)‖ ≤ ε := by
        rw [← dist_eq_norm]; exact hdist ω hω
      have hp := (abs_comp_le (y 1 (ω, t) - y 1 (w t₀ 0, t₀) -
        J 1 (((ω, t) : ℝ × ℝ) - (w t₀ 0, t₀)))).2.2.1
      have e : (y 1 (ω, t) - y 1 (w t₀ 0, t₀) - J 1 (((ω, t) : ℝ × ℝ) - (w t₀ 0, t₀))).1.2.2.2.2.1
          = (y 1 (ω, t)).1.2.2.2.2.1 - θ t₀ - ((ω - w t₀ 0) * g + (t - t₀) * B) := by
        have := hJ1 (((ω, t) : ℝ × ℝ) - (w t₀ 0, t₀))
        rw [prW_apply] at this
        simp only [Prod.fst_sub, Prod.snd_sub] at this ⊢
        rw [hG0, this]
      rw [e] at hp
      exact hp.trans (h.trans (mul_le_mul_of_nonneg_left hn (by positivity)))
    -- the intermediate value theorem
    have hcont : ContinuousOn (fun ω => (y 1 (ω, t)).1.2.2.2.2.1)
        (Icc (w t₀ 0 - ε) (w t₀ 0 + ε)) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := ⟨Kc, hKc⟩) fun ω hω ω' hω' => ?_).continuousOn
      rw [Real.dist_eq, Real.dist_eq]
      have h1 : |ω - w t₀ 0| ≤ ε := abs_le.mpr ⟨by linarith [hω.1], by linarith [hω.2]⟩
      have h2 : |ω' - w t₀ 0| ≤ ε := abs_le.mpr ⟨by linarith [hω'.1], by linarith [hω'.2]⟩
      have h3 := hylip _ (hball ω h1) _ (hball ω' h2) 1 (hIX hI1)
      have h4 := (abs_comp_le (y 1 (ω, t) - y 1 (ω', t))).2.2.1
      simp only [Prod.fst_sub, Prod.snd_sub] at h4
      refine h4.trans (h3.trans (mul_le_mul_of_nonneg_left ?_ hKc))
      refine (norm_y0_sub _ _ _ _).trans ?_
      simp
    have hlow : (y 1 (w t₀ 0 - ε, t)).1.2.2.2.2.1 < θ t := by
      have h := hlin (w t₀ 0 - ε) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε])
      have h1 := (abs_le.mp h).2
      have h2 : (t - t₀) * B ≤ |t - t₀| * |B| := by rw [← abs_mul]; exact le_abs_self _
      have h3 : θ t₀ - θ t ≤ |θ t - θ t₀| := by rw [abs_sub_comm]; exact le_abs_self _
      nlinarith
    have hhigh : θ t < (y 1 (w t₀ 0 + ε, t)).1.2.2.2.2.1 := by
      have h := hlin (w t₀ 0 + ε) (by rw [add_sub_cancel_left, abs_of_pos hε])
      have h1 := (abs_le.mp h).1
      have h2 : -(|t - t₀| * |B|) ≤ (t - t₀) * B := by rw [← abs_mul]; exact neg_abs_le _
      have h3 : θ t - θ t₀ ≤ |θ t - θ t₀| := le_abs_self _
      nlinarith
    obtain ⟨ωh, hωh, hfωh⟩ := intermediate_value_Icc (by linarith : w t₀ 0 - ε ≤ w t₀ 0 + ε)
      hcont ⟨hlow.le, hhigh.le⟩
    have hθh : (y 1 (ωh, t)).1.2.2.2.2.1 = θ t := hfωh
    have hωhε : |ωh - w t₀ 0| ≤ ε := abs_le.mpr ⟨by linarith [hωh.1], by linarith [hωh.2]⟩
    have hrb := hball ωh hωhε
    obtain ⟨hy0r, hYc, hYd⟩ := hy _ hrb
    -- the distance to the base
    have hdist' : ∀ x ∈ Icc (0 : ℝ) 1, ‖y x (ωh, t) - y x (w t₀ 0, t₀)‖ ≤ min (m₀ / 2) (1 / 8) := by
      intro x hx
      have h := hclose _ hrb x hx
      dsimp only at h
      refine h.trans ?_
      have hKε : Kc * |ωh - w t₀ 0| ≤ min (m₀ / 4) (1 / 16) := by
        refine (mul_le_mul_of_nonneg_left hωhε hKc).trans (le_min ?_ ?_) <;> nlinarith
      rw [mul_add]
      have := ht3.le
      have h5 : min (m₀ / 4) (1 / 16) + min (m₀ / 4) (1 / 16) ≤ min (m₀ / 2) (1 / 8) := by
        refine le_min ?_ ?_
        · linarith [min_le_left (m₀ / 4) (1 / 16)]
        · linarith [min_le_right (m₀ / 4) (1 / 16)]
      linarith
    have h0 : (y 0 (ωh, t)).1.1 = 1 ∧ (y 0 (ωh, t)).1.2.1 = 0 ∧ (y 0 (ωh, t)).1.2.2.1 = 1 ∧
        (y 0 (ωh, t)).1.2.2.2.1 = 0 ∧ (y 0 (ωh, t)).1.2.2.2.2.2 = 0 := by
      rw [hy0r]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hupos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < (y x (ωh, t)).1.2.2.1 := fun x hx =>
      lt_of_lt_of_le (by positivity) (hnear _ x hx ((hdist' x hx).trans (min_le_left _ _))).2
    have hφ : ∀ x ∈ Icc (0 : ℝ) 1, (y x (ωh, t)).1.2.2.2.2.1 - (y 1 (ωh, t)).1.2.2.2.2.1 +
        pbD (ℓ t ^ 2 * a t) x ≤ 1 := by
      intro x hx
      have e1 := abs_le.mp (hnearw _ x hx ((hdist' x hx).trans (min_le_right _ _)))
      have e2 := abs_le.mp (hnearw _ 1 hI1 ((hdist' 1 hI1).trans (min_le_right _ _)))
      rw [mul_one, hcl₀.wℓ] at e2
      have hc1m : ℓ t ^ 2 * a t ∈ Icc (ℓ t₀ ^ 2 * a t₀ / 2) (2 * (ℓ t₀ ^ 2 * a t₀)) := by
        have := (abs_lt.mp (ht4.trans_le (min_le_left _ _)))
        constructor <;> linarith
      have hlip := pbD_lip hc10 hc1m hx
      rw [hLdef] at hlip
      have hL4 : L * |ℓ t ^ 2 * a t - ℓ t₀ ^ 2 * a t₀| ≤ 1 / 4 := by
        have h4 := ht4.le.trans (min_le_right _ _)
        calc L * |ℓ t ^ 2 * a t - ℓ t₀ ^ 2 * a t₀| ≤ (L + 1) * (1 / (4 * (L + 1))) :=
              mul_le_mul (by linarith) h4 (abs_nonneg _) (by linarith)
          _ = 1 / 4 := by field_simp
      have := (abs_le.mp hlip).2
      linarith [hbaseφ x hx]
    have hclt' : ColdClass ν (a t) (μ t) (ℓ t) (β t) ((y 1 (ωh, t)).1.2.2.2.2.1) (U t) (U' t)
        (w t) (w' t) := by rw [hθh]; exact hclt
    have hid := ident_of_aug (Y := fun x => y x (ωh, t)) hDt hβt hX hYc hYd h0
      (by rw [hy0r]) hupos hφ (by rw [hθh]; exact hSt.1) (by rw [hθh]; exact hSt.2) hclt'
    have hωheq : w t 0 = ωh := by
      have := (hid 0 hI0).2.2.1
      rw [mul_zero, hy0r] at this
      exact this
    have hZc : ContinuousOn (pbState (ℓ t) (a t) (μ t) (β t) (UK t) (UK' t) (U t) (U' t) (w t)
        (w' t)) (Icc 0 1) := fun x hx => (hpbt x hx).continuousAt.continuousWithinAt
    have hk := kummer_block_eq hν zero_le_one (hYc.mono hIX)
      (fun x hx => hYd x ⟨hx.1, hx.2.trans hX⟩) hZc
      (fun x hx => (hpbt x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (by rw [hy0r]; rfl) (by rw [hy0r]; simp only [pbState, mul_zero]; rw [hDt.init])
      (by rw [hy0r]; simp only [pbState, mul_zero]; rw [hDt.init', mul_zero])
    have hconst := (pbSol_of_aug hX.le hYc hYd h0).1
    have hfull : ∀ x ∈ Icc (0 : ℝ) 1, y x (ωh, t) =
        pbState (ℓ t) (a t) (μ t) (β t) (UK t) (UK' t) (U t) (U' t) (w t) (w' t) x := by
      intro x hx
      obtain ⟨e1, e2, e3, e4⟩ := hid x hx
      obtain ⟨k1, k2⟩ := hk x hx
      have e5 := hconst x (hIX hx)
      rw [hy0r] at e5
      exact Prod.ext (Prod.ext k1 (Prod.ext k2 (Prod.ext e1.symm (Prod.ext e2.symm
        (Prod.ext e3.symm e4.symm))))) e5
    subst hωheq
    exact ⟨hωhε, hfull, fun x hx => hnear _ x hx ((hdist' x hx).trans (min_le_left _ _))⟩
  ------------------------------------------------------------------
  -- G. continuity and differentiability of `ω*(t) = w_t(0)`
  have hK1 : 0 < Kc + 1 := by linarith
  obtain ⟨ε₀, hε₀, hε₀1, hε₀2, hε₀3, hε₀4⟩ : ∃ ε₀ > 0, ε₀ ≤ ε₁ / 2 ∧ ε₀ ≤ ρ / 2 ∧
      (Kc + 1) * ε₀ ≤ m₀ / 4 ∧ (Kc + 1) * ε₀ ≤ 1 / 16 := by
    refine ⟨min (min (ε₁ / 2) (ρ / 2)) (min (m₀ / (4 * (Kc + 1))) (1 / (16 * (Kc + 1)))),
      lt_min (lt_min (by linarith) (by linarith))
        (lt_min (div_pos hm₀ (by linarith)) (div_pos one_pos (by linarith))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    · calc (Kc + 1) * _ ≤ (Kc + 1) * (m₀ / (4 * (Kc + 1))) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hK1.le
        _ = m₀ / 4 := by field_simp
    · calc (Kc + 1) * _ ≤ (Kc + 1) * (1 / (16 * (Kc + 1))) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hK1.le
        _ = 1 / 16 := by field_simp
  have hkey0 := hkey ε₀ hε₀ hε₀1 hε₀2 hε₀3 hε₀4
  have hωc : ContinuousAt (fun t => w t 0) t₀ := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro e he
    have hε : 0 < min (e / 2) ε₀ := lt_min (by positivity) hε₀
    have hm : min (e / 2) ε₀ ≤ ε₀ := min_le_right _ _
    filter_upwards [hkey (min (e / 2) ε₀) hε (hm.trans hε₀1) (hm.trans hε₀2)
      ((mul_le_mul_of_nonneg_left hm hK1.le).trans hε₀3)
      ((mul_le_mul_of_nonneg_left hm hK1.le).trans hε₀4)] with t ht
    rw [Real.dist_eq]
    calc |w t 0 - w t₀ 0| ≤ min (e / 2) ε₀ := ht.1
      _ ≤ e / 2 := min_le_left _ _
      _ < e := by linarith
  have heq : ∀ᶠ t in 𝓝 t₀, (fun r : ℝ × ℝ => (y 1 r).1.2.2.2.2.1) (w t 0, t) = θ t := by
    filter_upwards [hkey0, hcl] with t ht hclt
    show (y 1 (w t 0, t)).1.2.2.2.2.1 = θ t
    rw [ht.2.1 1 hI1]; simp only [pbState, mul_one]; exact hclt.wℓ
  have hGω : (prW.comp (J 1)) (1, 0) ≠ 0 := by
    rw [ContinuousLinearMap.comp_apply, hgdef]; exact hg.ne'
  have hω' := hasDerivAt_implicit hGd hGω hωc rfl hθ heq
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hgdef, hBdef] at hω'
  have hγ : HasDerivAt (fun t => ((w t 0, t) : ℝ × ℝ)) (((θ' - B) / g, 1) : ℝ × ℝ) t₀ :=
    hω'.prodMk (hasDerivAt_id' t₀)
  ------------------------------------------------------------------
  -- H. the uniform derivatives and the hypotheses of Step 4
  have hUDK := (UDeriv.of_fderiv_uniform hM0 hunif hJb hγ rfl prK).mono hIX
  have hUDU := (UDeriv.of_fderiv_uniform hM0 hunif hJb hγ rfl prU).mono hIX
  have hUDW := (UDeriv.of_fderiv_uniform hM0 hunif hJb hγ rfl prW).mono hIX
  have hA0 : 0 ≤ max (|M| * ‖(((θ' - B) / g, 1) : ℝ × ℝ)‖) (m₀ / 2)⁻¹ :=
    le_max_of_le_right (by positivity)
  have hJbd : ∀ x ∈ Icc (0 : ℝ) 1, ‖J x (((θ' - B) / g, 1) : ℝ × ℝ)‖ ≤
      max (|M| * ‖(((θ' - B) / g, 1) : ℝ × ℝ)‖) (m₀ / 2)⁻¹ := fun x hx =>
    (((J x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hJb x (hIX hx))
      (norm_nonneg _))).trans (le_max_left _ _)
  have hL := (hUDK.logComp (m := m₀ / 2) (by positivity) hA0
    (by filter_upwards [hkey0] with t ht x hx; exact (ht.2.2 x hx).1)
    (fun x hx => ((abs_comp_le _).1).trans (hJbd x hx)) (le_max_right _ _)).congr
    (g := fun x t => log (UK t (ℓ t * x)))
    (by filter_upwards [hkey0] with t ht x hx; rw [prK_apply, ht.2.1 x hx]; try rfl)
  have hl := (hUDU.logComp (m := m₀ / 2) (by positivity) hA0
    (by filter_upwards [hkey0] with t ht x hx; exact (ht.2.2 x hx).2)
    (fun x hx => ((abs_comp_le _).2.1).trans (hJbd x hx)) (le_max_right _ _)).congr
    (g := fun x t => log (U t (ℓ t * x)))
    (by filter_upwards [hkey0] with t ht x hx; rw [prU_apply, ht.2.1 x hx]; try rfl)
  have hw := hUDW.congr (g := fun x t => w t (ℓ t * x))
    (by filter_upwards [hkey0] with t ht x hx; rw [prW_apply, ht.2.1 x hx]; rfl)
  have hsol : ∀ᶠ t in 𝓝 t₀, PBSol ν (ℓ t ^ 2) (ℓ t ^ 2 * a t) (ℓ t ^ 2 * μ t) (ℓ t ^ 2 * β t)
      (fun x => UK t (ℓ t * x)) (fun x => ℓ t * UK' t (ℓ t * x)) (fun x => U t (ℓ t * x))
      (fun x => ℓ t * U' t (ℓ t * x)) (fun x => w t (ℓ t * x))
      (fun x => ℓ t * w' t (ℓ t * x)) := by
    filter_upwards [hpb, hD, hcl] with t hpbt hDt hclt
    have h0 : (pbState (ℓ t) (a t) (μ t) (β t) (UK t) (UK' t) (U t) (U' t) (w t) (w' t) 0).1.1
          = 1 ∧
        (pbState (ℓ t) (a t) (μ t) (β t) (UK t) (UK' t) (U t) (U' t) (w t) (w' t) 0).1.2.1
          = 0 ∧
        (pbState (ℓ t) (a t) (μ t) (β t) (UK t) (UK' t) (U t) (U' t) (w t) (w' t) 0).1.2.2.1
          = 1 ∧
        (pbState (ℓ t) (a t) (μ t) (β t) (UK t) (UK' t) (U t) (U' t) (w t) (w' t) 0).1.2.2.2.1
          = 0 ∧
        (pbState (ℓ t) (a t) (μ t) (β t) (UK t) (UK' t) (U t) (U' t) (w t) (w' t) 0).1.2.2.2.2.2
          = 0 := by
      simp only [pbState, mul_zero]
      rw [hDt.init, hDt.init', hclt.U0, hclt.U'0, hclt.w'0, mul_zero]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact (pbSol_of_aug le_rfl (fun x hx => (hpbt x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hpbt x (Ico_subset_Icc_self hx)).hasDerivWithinAt) h0).2
  have hpos : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ Icc (0 : ℝ) 1, 0 < UK t (ℓ t * x) ∧ 0 < U t (ℓ t * x) := by
    filter_upwards [hkey0] with t ht x hx
    have b := ht.2.2 x hx
    rw [ht.2.1 x hx] at b
    simp only [pbState] at b
    exact ⟨by linarith [b.1], by linarith [b.2]⟩
  refine ⟨_, _, _, ⟨hν, hsol, hpos, hℓ2, hc₁, hc₃, hL, hl, hw⟩, ?_⟩
  show prW (J 1 (((θ' - B) / g, 1) : ℝ × ℝ)) = θ'
  rw [hJ1]
  field_simp
  ring

end ThermoBlowup
