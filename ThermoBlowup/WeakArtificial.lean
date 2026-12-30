import ThermoBlowup.UpperBridge

/-!
# The weak row drift and the artificial operator: `weakdriftv4:density`, `weakdriftv4:pairings`,
`artificialv4:impulse`, `artificialv4:fullkernel`

* Lemma `weakdriftv4:density`: `volterra_flux_form` (`V = ∫_0^x I/(dm)`, `I = ∫_0^x mF` give
  `dmV' = I` and `I' = mF`, i.e. `(dmV')' = mF`).
* Theorem `weakdriftv4:pairings`: `weak_pairing_chain` (`∫m|pDu| ≤ N/P`).
* Lemma `artificialv4:impulse`: `impulse_k_ode` (`k' = -ϖk + ϖce^{-at}`, `k(0) = 0`),
  `impulse_W_identity` (equation `artificialv4:W`), `regularized_exponential`
  (`∫_0^∞e^{-a(t+u)}e^{-λu}du = e^{-at}/(λ + a)`).
* Corollary `artificialv4:fullkernel`: `rate_change_k`, `rate_change_v`,
  `artificial_resolvent_split` (`R_𝒜 = R_Q + Π/(z + a)`).
-/

open Real Set MeasureTheory

namespace ThermoBlowup

/-! ### Lemma `weakdriftv4:density` -/

/-- **Lemma `weakdriftv4:density`, the cold Volterra operator.** With `I(t) = ∫_0^tmF` and
`V(x) = ∫_0^x I(t)/(dm(t))dt` (`m > 0` continuous, `d ≠ 0`): `I' = mF`, `V' = I/(dm)`, so
`dmV' = I` and `(dmV')' = mF`. -/
theorem volterra_flux_form {m F : ℝ → ℝ} {d x : ℝ} (hd : d ≠ 0) (hm : Continuous m)
    (hF : Continuous F) (hpos : ∀ t, 0 < m t) :
    HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, m s * F s) (m x * F x) x ∧
      HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, (∫ s in (0 : ℝ)..t, m s * F s) / (d * m t))
        ((∫ s in (0 : ℝ)..x, m s * F s) / (d * m x)) x ∧
      d * m x * ((∫ s in (0 : ℝ)..x, m s * F s) / (d * m x)) = ∫ s in (0 : ℝ)..x, m s * F s := by
  have cmF : Continuous fun s => m s * F s := hm.mul hF
  have cI : Continuous fun t => ∫ s in (0 : ℝ)..t, m s * F s :=
    continuous_iff_continuousAt.mpr fun t =>
      (cmF.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
  have hden : ∀ t, d * m t ≠ 0 := fun t => mul_ne_zero hd (hpos t).ne'
  have cQ : Continuous fun t => (∫ s in (0 : ℝ)..t, m s * F s) / (d * m t) :=
    cI.div (continuous_const.mul hm) hden
  refine ⟨cmF.integral_hasStrictDerivAt 0 x |>.hasDerivAt, cQ.integral_hasStrictDerivAt 0 x |>.hasDerivAt, ?_⟩
  have hmx : m x ≠ 0 := (hpos x).ne'
  field_simp

/-! ### Theorem `weakdriftv4:pairings` -/

/-- **Theorem `weakdriftv4:pairings`, equation `weakdriftv4:result`.** If
`I ≤ NJ₁ + (N/P)J₂`, `J₁ ≤ N₁μ`, `J₂ ≤ N₂` and `μ ≤ N₃/P` (`N ≥ 0`, `P > 0`), then
`I ≤ (NN₁N₃ + NN₂)/P`. -/
theorem weak_pairing_chain {I J1 J2 N N1 N2 N3 μ P : ℝ} (hP : 0 < P) (hN : 0 ≤ N) (hN1 : 0 ≤ N1)
    (hI : I ≤ N * J1 + N / P * J2) (hJ1 : J1 ≤ N1 * μ) (hJ2 : J2 ≤ N2) (hμ : μ ≤ N3 / P) :
    I ≤ (N * N1 * N3 + N * N2) / P := by
  have h1 : N * J1 ≤ N * (N1 * (N3 / P)) := by
    apply mul_le_mul_of_nonneg_left _ hN
    exact hJ1.trans (mul_le_mul_of_nonneg_left hμ hN1)
  have h2 : N / P * J2 ≤ N / P * N2 := mul_le_mul_of_nonneg_left hJ2 (by positivity)
  have e : N * (N1 * (N3 / P)) + N / P * N2 = (N * N1 * N3 + N * N2) / P := by ring
  linarith

/-! ### Lemma `artificialv4:impulse` -/

/-- **Lemma `artificialv4:impulse`, equation `artificialv4:k`.** For `ϖ ≠ a`,
`k(t) = (ϖc/(ϖ - a))(e^{-at} - e^{-ϖt})` satisfies `k' = -ϖk + ϖce^{-at}` and `k(0) = 0`. -/
theorem impulse_k_ode {ϖ a c t : ℝ} (hne : ϖ - a ≠ 0) :
    HasDerivAt (fun t => ϖ * c / (ϖ - a) * (Real.exp (-(a * t)) - Real.exp (-(ϖ * t))))
      (-ϖ * (ϖ * c / (ϖ - a) * (Real.exp (-(a * t)) - Real.exp (-(ϖ * t)))) +
        ϖ * c * Real.exp (-(a * t))) t ∧
      ϖ * c / (ϖ - a) * (Real.exp (-(a * 0)) - Real.exp (-(ϖ * 0))) = 0 := by
  constructor
  · have h1 : HasDerivAt (fun t => Real.exp (-(a * t))) (Real.exp (-(a * t)) * (-(a * 1))) t :=
      ((hasDerivAt_id' t).const_mul a).neg.exp
    have h2 : HasDerivAt (fun t => Real.exp (-(ϖ * t))) (Real.exp (-(ϖ * t)) * (-(ϖ * 1))) t :=
      ((hasDerivAt_id' t).const_mul ϖ).neg.exp
    refine ((h1.sub h2).const_mul (ϖ * c / (ϖ - a))).congr_deriv ?_
    field_simp
    ring
  · simp

section Impulse

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- **Lemma `artificialv4:impulse`, equation `artificialv4:W`.** With `φ = χ + cF_a`,
`R(t) = e^{-at}φ` and `k` as above: `R(t) - k(t)F_a = e^{-at}χ + (c/(ϖ - a))(ϖe^{-ϖt} - ae^{-at})F_a`. -/
theorem impulse_W_identity (χ F : X) {ϖ a c ea eϖ : ℝ} (hne : ϖ - a ≠ 0) :
    ea • (χ + c • F) - (ϖ * c / (ϖ - a) * (ea - eϖ)) • F =
      ea • χ + (c / (ϖ - a) * (ϖ * eϖ - a * ea)) • F := by
  have e : ea * c - ϖ * c / (ϖ - a) * (ea - eϖ) = c / (ϖ - a) * (ϖ * eϖ - a * ea) := by
    field_simp
    ring
  rw [smul_add, smul_smul, add_sub_assoc, ← sub_smul, e]

end Impulse

/-- **Lemma `artificialv4:impulse`, equation `artificialv4:regW`.** For `λ + a > 0`:
`∫_0^∞e^{-a(t+u)}e^{-λu}du = e^{-at}/(λ + a)`. -/
theorem regularized_exponential {a lam t : ℝ} (h : 0 < lam + a) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(a * (t + u))) * Real.exp (-(lam * u)) =
      Real.exp (-(a * t)) / (lam + a) := by
  have e : (fun u : ℝ => Real.exp (-(a * (t + u))) * Real.exp (-(lam * u))) =
      fun u => Real.exp (-(a * t)) * Real.exp (-(lam + a) * u) := by
    funext u; rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [e, integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  have hne : lam + a ≠ 0 := h.ne'
  field_simp

/-! ### Corollary `artificialv4:fullkernel` -/

/-- **Corollary `artificialv4:fullkernel`, changing the filter rate.** With `k_P = (P/(z + P))ℓR`,
`v_P = zk_P` and `k_ϖ = (ϖ/(z + ϖ))ℓR`: `k_ϖ - k_P = ((ϖ - P)/(P(z + ϖ)))v_P`. -/
theorem rate_change_k {z P ϖ lR : ℂ} (hP : P ≠ 0) (h1 : z + P ≠ 0) (h2 : z + ϖ ≠ 0) :
    ϖ / (z + ϖ) * lR - P / (z + P) * lR = (ϖ - P) / (P * (z + ϖ)) * (z * (P / (z + P) * lR)) := by
  field_simp
  ring

/-- **Corollary `artificialv4:fullkernel`.** `v_ϖ - v_P = ((ϖ - P)/P)(1 - ϖ/(z + ϖ))v_P`. -/
theorem rate_change_v {z P ϖ lR : ℂ} (hP : P ≠ 0) (h1 : z + P ≠ 0) (h2 : z + ϖ ≠ 0) :
    z * (ϖ / (z + ϖ) * lR) - z * (P / (z + P) * lR) =
      (ϖ - P) / P * (1 - ϖ / (z + ϖ)) * (z * (P / (z + P) * lR)) := by
  field_simp
  ring

/-- **Corollary `artificialv4:fullkernel`, `R_𝒜 = R_Q + Π/(z + a)`.** If `R_Q(z - 𝒜) = Q`,
`Π(z - 𝒜) = (z + a)Π`, `Q + Π = 1` and `z + a ≠ 0`, then `(R_Q + (z + a)⁻¹Π)(z - 𝒜) = 1`. -/
theorem artificial_resolvent_split {A : Type*} [Ring A] [Algebra ℂ A] {RQ Q Pi M : A} {z a : ℂ}
    (hza : z + a ≠ 0) (hRQ : RQ * M = Q) (hPi : Pi * M = (z + a) • Pi) (hQP : Q + Pi = 1) :
    (RQ + (z + a)⁻¹ • Pi) * M = 1 := by
  rw [add_mul, hRQ, smul_mul_assoc, hPi, smul_smul, inv_mul_cancel₀ hza, one_smul, hQP]

end ThermoBlowup
