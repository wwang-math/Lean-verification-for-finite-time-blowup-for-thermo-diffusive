import ThermoBlowup.HotFuelGrad

/-!
# The hot strip: `hotstripv5:comparison`, `hotstripv5:smalltrace`, `hotstripv5:referenceinitial`

* Theorem `hotstripv5:comparison`: `cut_velocity` (`d_L = P(x - 1) + c₀ - k_L log P` has
  `(d_L)_s = ℓ_s(P(x - 1) - k_L)` with `ℓ_s = (log P)_s`), `edge_barrier_residual`
  (`𝒫B/B = e - σd_s - νσ²P² ∓ σa_effxP + 𝒜 - ε` for `B = Kβe^{-σd}`), `transient_residual`
  (`𝒫T₀ = (𝒜 - ε - γP²)T₀` for `T₀ = A₀e^{-γ𝓘}` with `𝓘_s = P²`), `residual_absorb`.
* Corollary `hotstripv5:smalltrace`: `interior_barrier_small`
  (`2Kβe^{-σd} ≤ ½P^{-J}` once `d ≥ d_*log P`, `σd_* ≥ J + 2`), `prepared_monotone`
  (`P^Je^{-γ𝓘}` is nonincreasing when `J|ℓ_s| ≤ γP²`).
* Corollary `hotstripv5:referenceinitial`: `reference_initial_ratio`.
-/

open Real Set

namespace ThermoBlowup

/-! ### Theorem `hotstripv5:comparison` -/

/-- **Theorem `hotstripv5:comparison`, the cut velocities.** At a fixed chart point `x`,
`d_L(s) = P(s)(x - 1) + c₀ - k_L log P(s)` has `(d_L)_s = (P_s/P)(P(x - 1) - k_L)`. -/
theorem cut_velocity {P : ℝ → ℝ} {Pd x c₀ kL s : ℝ} (hP : HasDerivAt P Pd s) (hP0 : 0 < P s) :
    HasDerivAt (fun s => P s * (x - 1) + c₀ - kL * Real.log (P s))
      (Pd / P s * (P s * (x - 1) - kL)) s := by
  have h := ((hP.mul_const (x - 1)).add_const c₀).sub ((hP.log hP0.ne').const_mul kL)
  refine h.congr_deriv ?_
  field_simp

/-- **Theorem `hotstripv5:comparison`, the edge barriers.** For `B = K(s)e^{-σd(s,x)}` with
`K_s = eK`, `d_s`, `d_x = P` (`d_xx = 0`): `𝒫B = B·(e - σd_s - νσ²P² - σa_effxP + 𝒜 - ε)`, where
`𝒫 = ∂_s - ν∂_x² + a_effx∂_x + 𝒜 - ε`. Here `B_s = B(e - σd_s)`, `B_x = -σPB`, `B_xx = σ²P²B`. -/
theorem edge_barrier_residual {B Bs Bx Bxx e σ ds P ν aeff x A ε : ℝ}
    (hBs : Bs = B * (e - σ * ds)) (hBx : Bx = -(σ * P) * B) (hBxx : Bxx = σ ^ 2 * P ^ 2 * B) :
    Bs - ν * Bxx + aeff * x * Bx + (A - ε) * B =
      B * (e - σ * ds - ν * σ ^ 2 * P ^ 2 - σ * aeff * x * P + A - ε) := by
  rw [hBs, hBx, hBxx]; ring

/-- **Theorem `hotstripv5:comparison`, the transient.** For `T₀ = A₀e^{-γ𝓘(s)}` with
`𝓘_s = P²`: `∂_sT₀ = -γP²T₀`, so `𝒫T₀ = (𝒜 - ε - γP²)T₀`. -/
theorem transient_residual {I : ℝ → ℝ} {P A₀ γ s : ℝ} (hI : HasDerivAt I (P ^ 2) s) :
    HasDerivAt (fun s => A₀ * Real.exp (-(γ * I s)))
      (-(γ * P ^ 2) * (A₀ * Real.exp (-(γ * I s)))) s := by
  have h := ((hI.const_mul γ).neg.exp).const_mul A₀
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-- **Theorem `hotstripv5:comparison`, absorption.** If the adverse terms satisfy
`|e - σd_s ∓ σa_effxP - ε| ≤ (c_A/2)P²` and `𝒜 - νσ²P² ≥ c_AP²`, then the residual of each barrier
is `≥ (c_A/2)P²`. -/
theorem residual_absorb {adverse A νσP cA P : ℝ} (hadv : |adverse| ≤ cA / 2 * P ^ 2)
    (hA : cA * P ^ 2 ≤ A - νσP) : cA / 2 * P ^ 2 ≤ adverse - νσP + A := by
  have := neg_abs_le adverse
  linarith

/-! ### Corollary `hotstripv5:smalltrace` -/

/-- **Corollary `hotstripv5:smalltrace`, equation `hotstripv5:interior`.** If
`d_L, d_R ≥ d_*log P`, `σd_* ≥ J + 2`, `P ≥ 1` and `2Kβ ≤ ½P²`, then
`Kβ(e^{-σd_L} + e^{-σd_R}) ≤ ½P^{-J}`. -/
theorem interior_barrier_small {K β σ dL dR dstar J P : ℝ} (hP : 1 ≤ P) (hσ : 0 ≤ σ)
    (hKβ0 : 0 ≤ K * β) (hdL : dstar * Real.log P ≤ dL) (hdR : dstar * Real.log P ≤ dR)
    (hσd : J + 2 ≤ σ * dstar) (hKβ : 2 * (K * β) ≤ 1 / 2 * P ^ (2 : ℝ)) :
    K * β * (Real.exp (-(σ * dL)) + Real.exp (-(σ * dR))) ≤ 1 / 2 * P ^ (-J) := by
  have hP0 : 0 < P := by linarith
  have hlog : 0 ≤ Real.log P := Real.log_nonneg hP
  have hbound : ∀ d, dstar * Real.log P ≤ d → Real.exp (-(σ * d)) ≤ P ^ (-(J + 2)) := by
    intro d hd
    rw [Real.rpow_def_of_pos hP0]
    apply Real.exp_le_exp.mpr
    have h1 : σ * (dstar * Real.log P) ≤ σ * d := mul_le_mul_of_nonneg_left hd hσ
    have h2 : (J + 2) * Real.log P ≤ σ * dstar * Real.log P :=
      mul_le_mul_of_nonneg_right hσd hlog
    nlinarith
  have hsum : Real.exp (-(σ * dL)) + Real.exp (-(σ * dR)) ≤ 2 * P ^ (-(J + 2)) := by
    linarith [hbound dL hdL, hbound dR hdR]
  have e : P ^ (-(J + 2)) * P ^ (2 : ℝ) = P ^ (-J) := by
    rw [← Real.rpow_add hP0]; ring_nf
  calc K * β * (Real.exp (-(σ * dL)) + Real.exp (-(σ * dR))) ≤ K * β * (2 * P ^ (-(J + 2))) :=
        mul_le_mul_of_nonneg_left hsum hKβ0
    _ = 2 * (K * β) * P ^ (-(J + 2)) := by ring
    _ ≤ 1 / 2 * P ^ (2 : ℝ) * P ^ (-(J + 2)) :=
        mul_le_mul_of_nonneg_right hKβ (Real.rpow_nonneg hP0.le _)
    _ = 1 / 2 * P ^ (-J) := by rw [← e]; ring

/-- **Corollary `hotstripv5:smalltrace`, the prepared case.** `P^Je^{-γ𝓘}` has derivative
`P^Je^{-γ𝓘}(Jℓ_s - γP²) ≤ 0` when `𝓘_s = P²`, `P_s = ℓ_sP` and `J|ℓ_s| ≤ γP²`. -/
theorem prepared_monotone {P I : ℝ → ℝ} {Pd J γ s : ℝ} (hP : HasDerivAt P Pd s) (hP0 : 0 < P s)
    (hI : HasDerivAt I (P s ^ 2) s) (hJ0 : 0 ≤ J) (hJ : J * |Pd / P s| ≤ γ * P s ^ 2) :
    HasDerivAt (fun s => P s ^ J * Real.exp (-(γ * I s)))
      (P s ^ J * Real.exp (-(γ * I s)) * (J * (Pd / P s) - γ * P s ^ 2)) s ∧
      P s ^ J * Real.exp (-(γ * I s)) * (J * (Pd / P s) - γ * P s ^ 2) ≤ 0 := by
  constructor
  · have h1 : HasDerivAt (fun s => P s ^ J) (Pd * J * P s ^ (J - 1)) s :=
      hP.rpow_const (Or.inl hP0.ne')
    have h2 : HasDerivAt (fun s => Real.exp (-(γ * I s))) (Real.exp (-(γ * I s)) * -(γ * P s ^ 2)) s :=
      (hI.const_mul γ).neg.exp
    refine (h1.mul h2).congr_deriv ?_
    rw [Real.rpow_sub_one hP0.ne']
    field_simp
    ring
  · have hpos : 0 ≤ P s ^ J * Real.exp (-(γ * I s)) :=
      mul_nonneg (Real.rpow_nonneg hP0.le _) (Real.exp_pos _).le
    have h3 : J * (Pd / P s) ≤ γ * P s ^ 2 := by
      have h4 : J * (Pd / P s) ≤ J * |Pd / P s| := mul_le_mul_of_nonneg_left (le_abs_self _) hJ0
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos hpos (by linarith)

/-! ### Corollary `hotstripv5:referenceinitial` -/

/-- **Corollary `hotstripv5:referenceinitial`.** If `f ≤ Ce^{-c_*P(x-1)}`,
`P(x - 1) = d_L + k_L log P - c₀`, `0 < σ ≤ c_*` and `d_L ≥ 0`, then
`N f/(Kβe^{-σd_L}) ≤ (CNe^{c_*c₀}/(Kβ))P^{-c_*k_L}`. -/
theorem reference_initial_ratio {f C cs P x dL kL c₀ N K β σ : ℝ} (hP : 0 < P)
    (hf : f ≤ C * Real.exp (-(cs * (P * (x - 1))))) (hd : P * (x - 1) = dL + kL * Real.log P - c₀)
    (hσ : σ ≤ cs) (hdL : 0 ≤ dL) (hN : 0 ≤ N) (hKβ : 0 < K * β) (hC : 0 ≤ C) :
    N * f / (K * β * Real.exp (-(σ * dL))) ≤
      C * N * Real.exp (cs * c₀) / (K * β) * P ^ (-(cs * kL)) := by
  have hE := Real.exp_pos (-(σ * dL))
  have hK0 : K ≠ 0 := (mul_ne_zero_iff.mp hKβ.ne').1
  have hβ0 : β ≠ 0 := (mul_ne_zero_iff.mp hKβ.ne').2
  rw [div_le_iff₀ (by positivity)]
  have h1 : N * f ≤ N * (C * Real.exp (-(cs * (P * (x - 1))))) := mul_le_mul_of_nonneg_left hf hN
  have h2 : Real.exp (-(cs * (P * (x - 1)))) =
      Real.exp (cs * c₀) * P ^ (-(cs * kL)) * Real.exp (-(cs * dL)) := by
    rw [hd, Real.rpow_def_of_pos hP, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have h3 : Real.exp (-(cs * dL)) ≤ Real.exp (-(σ * dL)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [h2] at h1
  have hP' : 0 ≤ P ^ (-(cs * kL)) := Real.rpow_nonneg hP.le _
  calc N * f ≤ N * (C * (Real.exp (cs * c₀) * P ^ (-(cs * kL)) * Real.exp (-(cs * dL)))) := h1
    _ ≤ N * (C * (Real.exp (cs * c₀) * P ^ (-(cs * kL)) * Real.exp (-(σ * dL)))) := by
        apply mul_le_mul_of_nonneg_left _ hN
        apply mul_le_mul_of_nonneg_left _ hC
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = C * N * Real.exp (cs * c₀) / (K * β) * P ^ (-(cs * kL)) *
          (K * β * Real.exp (-(σ * dL))) := by field_simp

end ThermoBlowup
