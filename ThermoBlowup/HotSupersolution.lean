import ThermoBlowup.PairImpulse

/-!
# The strict hot fuel supersolution and the burning exponent:
`hotfuelv5:material`, `fimiv7:cutprepared`

* `k_rho_bound`, `k_rho_lt` (Lemma `hotfuelv5:material`): for `ρ > 1` and `H ≥ 0`,
  `(ρ - 1)(1 - H)H^{ρ-1} ≤ k_ρ := (1 - 1/ρ)^ρ` (weighted AM–GM), and `k_ρ < e⁻¹`.
* `material_decay`: from the exact identity
  `𝓜 log E₀ = (W_h)_s + B_s{(ρ - 1)(1 - H)H^{ρ-1} - 1} + H^{ρ-1}ℰ_h` with `B_s ≥ 2a - δ₃`,
  `|(W_h)_s| ≤ δ₁`, `|H^{ρ-1}ℰ_h| ≤ δ₂`: `𝓜 log E₀ ≤ -2(1 - k_ρ)a + δ₁ + δ₂ + δ₃(1 - k_ρ)`.
* `material_barrier_log`: `𝓜 log F̄ ≥ {2(1 - k_ρ) - k_f}a - (errors)`, using `𝓜 log x = a_eff`.
* `material_brace`: the brace is positive for `k_f = 1/2`.
* `exp_second_deriv`, `material_operator`, `material_super`: for `F̄ = e^ℓ`,
  `F̄_xx = F̄(ℓ_xx + ℓ_x²)`, so `(∂_s - ν∂_x² + a_eff x∂_x - ε)F̄ = F̄[𝓜ℓ - ν(ℓ_xx + ℓ_x²) - ε]`;
  with `|ℓ_xx + ℓ_x²| ≤ C` and `a` large this is `≥ c_ρaF̄`, `c_ρ = {2(1 - k_ρ) - k_f}/2`.
* `burn_exponent` (Lemma `fimiv7:cutprepared`): if `0 ≤ T ≤ (1 - 1/ρ)Θ` with `Θ^ρ = B`, then
  `λ²e^{T^ρ} = e^{W_h - B}e^{T^ρ} ≤ e^{W_h - B(1 - (1 - 1/ρ)^ρ)}`.

> **Lemma `hotfuelv5:material`.** Let `k_f = 1/2` and
> `F̄ = C_*aδ²P_b^{-J}E₀⁻¹(b_h/x)^{k_f}` on `[b_h, X_e]`. There is a fixed `c_ρ > 0` such that,
> after increasing the initial threshold, `(∂_s - ν∂_x² + a_eff x∂_x - ε)F̄ ≥ c_ρaF̄`.

> **Lemma `fimiv7:cutprepared`.** Under (H2), for every fixed `H'` there is a choice of the cut
> and suppression orders with `‖ℐ_cut‖_𝒢 ≤ P^{-H'}`. (The burning factor on the annulus is
> `λ²e^{T_Y^ρ} ≤ e^{-B(1-(1-ρ⁻¹)^ρ)+O_R(a)}`.)
-/

namespace ThermoBlowup

/-- **Lemma `hotfuelv5:material`, the constant `k_ρ`.** For `ρ > 1` and `H ≥ 0`,
`(ρ - 1)(1 - H)H^{ρ-1} ≤ (1 - 1/ρ)^ρ`. -/
theorem k_rho_bound {ρ H : ℝ} (hρ : 1 < ρ) (hH : 0 ≤ H) :
    (ρ - 1) * (1 - H) * H ^ (ρ - 1) ≤ (1 - 1 / ρ) ^ ρ := by
  have hρ0 : 0 < ρ := by linarith
  have hbase : (ρ - 1) / ρ = 1 - 1 / ρ := by rw [sub_div, div_self hρ0.ne']
  have hk : 0 ≤ (1 - 1 / ρ) ^ ρ :=
    Real.rpow_nonneg (by rw [← hbase]; exact div_nonneg (by linarith) hρ0.le) _
  rcases le_or_gt 1 H with h1 | h1
  · have h2 : (ρ - 1) * (1 - H) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h3 : (ρ - 1) * (1 - H) * H ^ (ρ - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h2 (Real.rpow_nonneg hH _)
    linarith
  · have hp₂ : 0 ≤ (ρ - 1) * (1 - H) := mul_nonneg (by linarith) (by linarith)
    have hw₁ : 0 ≤ (ρ - 1) / ρ := div_nonneg (by linarith) hρ0.le
    have hw₂ : 0 ≤ 1 / ρ := by positivity
    have hw : (ρ - 1) / ρ + 1 / ρ = 1 := by
      rw [← add_div, sub_add_cancel, div_self hρ0.ne']
    have amgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hH hp₂ hw
    have hrhs : (ρ - 1) / ρ * H + 1 / ρ * ((ρ - 1) * (1 - H)) = (ρ - 1) / ρ := by ring
    rw [hrhs] at amgm
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg hH _) (Real.rpow_nonneg hp₂ _)) amgm hρ0.le
    rw [Real.mul_rpow (Real.rpow_nonneg hH _) (Real.rpow_nonneg hp₂ _), ← Real.rpow_mul hH,
      ← Real.rpow_mul hp₂, div_mul_cancel₀ (ρ - 1) hρ0.ne', one_div_mul_cancel hρ0.ne',
      Real.rpow_one, hbase] at hpow
    linarith

/-- **Lemma `hotfuelv5:material`, `k_ρ < e⁻¹`.** For `ρ > 1`, `(1 - 1/ρ)^ρ < e⁻¹`. -/
theorem k_rho_lt {ρ : ℝ} (hρ : 1 < ρ) : (1 - 1 / ρ) ^ ρ < Real.exp (-1) := by
  have hρ0 : 0 < ρ := by linarith
  have hx : 0 < 1 - 1 / ρ := by rw [sub_pos, div_lt_one hρ0]; exact hρ
  have hx1 : 1 - 1 / ρ ≠ 1 := by
    intro h
    have h2 : 1 / ρ = 0 := by linarith
    exact (one_div_pos.mpr hρ0).ne' h2
  rw [Real.rpow_def_of_pos hx]
  apply Real.exp_lt_exp.mpr
  have hlog := Real.log_lt_sub_one_of_pos hx hx1
  have h2 : Real.log (1 - 1 / ρ) * ρ < (1 - 1 / ρ - 1) * ρ := mul_lt_mul_of_pos_right hlog hρ0
  have e : (1 - 1 / ρ - 1) * ρ = -1 := by
    rw [sub_sub_cancel_left, neg_mul, one_div_mul_cancel hρ0.ne']
  linarith

/-- **Lemma `hotfuelv5:material`, equation `hotfuelv5:materialdecay`.** If
`𝓜 log E₀ = (W_h)_s + B_s(G - 1) + ℰ` with `G ≤ k_ρ ≤ 1`, `B_s ≥ max(0, 2a - δ₃)`,
`|(W_h)_s| ≤ δ₁` and `|ℰ| ≤ δ₂`, then `𝓜 log E₀ ≤ -2(1 - k_ρ)a + δ₁ + δ₂ + δ₃(1 - k_ρ)`. -/
theorem material_decay {Mlog Wd Bs G HE a kρ δ₁ δ₂ δ₃ : ℝ}
    (hid : Mlog = Wd + Bs * (G - 1) + HE) (hG : G ≤ kρ) (hk : kρ ≤ 1)
    (hBs : 2 * a - δ₃ ≤ Bs) (hBs0 : 0 ≤ Bs) (hW : |Wd| ≤ δ₁) (hE : |HE| ≤ δ₂) :
    Mlog ≤ -(2 * (1 - kρ) * a) + δ₁ + δ₂ + δ₃ * (1 - kρ) := by
  have h1 : Bs * (G - 1) ≤ Bs * (kρ - 1) := mul_le_mul_of_nonneg_left (by linarith) hBs0
  have h2 : Bs * (kρ - 1) ≤ (2 * a - δ₃) * (kρ - 1) :=
    mul_le_mul_of_nonpos_right hBs (by linarith)
  have h3 : Wd ≤ δ₁ := le_trans (le_abs_self _) hW
  have h4 : HE ≤ δ₂ := le_trans (le_abs_self _) hE
  rw [hid]
  nlinarith

/-- **Lemma `hotfuelv5:material`, the barrier.** With `log F̄ = log(C_*aδ²P^{-J}b_h^{k_f}) - log E₀
- k_f log x` and `𝓜 log x = a_eff`: if the prefactor has `𝓜`-derivative `≥ -o₂`,
`𝓜 log E₀ ≤ -2(1 - k_ρ)a + o₁` and `a_eff ≤ a + o₃`, then
`𝓜 log F̄ ≥ {2(1 - k_ρ) - k_f}a - (o₁ + o₂ + k_fo₃)`. -/
theorem material_barrier_log {MlogF MlogE Dpref aeff kf kρ a o₁ o₂ o₃ : ℝ}
    (hid : MlogF = Dpref - MlogE - kf * aeff) (hE : MlogE ≤ -(2 * (1 - kρ) * a) + o₁)
    (hD : -o₂ ≤ Dpref) (haeff : aeff ≤ a + o₃) (hkf : 0 ≤ kf) :
    (2 * (1 - kρ) - kf) * a - (o₁ + o₂ + kf * o₃) ≤ MlogF := by
  have h1 : kf * aeff ≤ kf * (a + o₃) := mul_le_mul_of_nonneg_left haeff hkf
  rw [hid]
  nlinarith

/-- **Lemma `hotfuelv5:material`, the brace.** For `ρ > 1` and `k_f = 1/2`,
`2(1 - k_ρ) - k_f > 1/2`. -/
theorem material_brace {ρ : ℝ} (hρ : 1 < ρ) : 1 / 2 < 2 * (1 - (1 - 1 / ρ) ^ ρ) - 1 / 2 := by
  have h1 := k_rho_lt hρ
  have h2 : Real.exp (-1) < 1 / 2 := by
    have h3 : 2 < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  linarith

/-- **Lemma `hotfuelv5:material`, the second derivative of `e^ℓ`.** If `ℓ' = ℓ_x` everywhere and
`ℓ_x` has derivative `ℓ_xx` at `x`, then `(e^ℓℓ_x)' = e^ℓ(ℓ_xx + ℓ_x²)` at `x`. -/
theorem exp_second_deriv {ℓ ℓ' ℓ'' : ℝ → ℝ} {x : ℝ} (h1 : HasDerivAt ℓ (ℓ' x) x)
    (h2 : HasDerivAt ℓ' (ℓ'' x) x) :
    HasDerivAt (fun y => Real.exp (ℓ y) * ℓ' y) (Real.exp (ℓ x) * (ℓ'' x + ℓ' x ^ 2)) x := by
  convert h1.exp.mul h2 using 1
  ring

/-- **Lemma `hotfuelv5:material`, the operator on `F̄ = e^ℓ`.** If `F_s = Fℓ_s`, `F_x = Fℓ_x` and
`F_xx = F(ℓ_xx + ℓ_x²)`, then
`F_s - νF_xx + a_eff xF_x - εF = F[(ℓ_s + a_eff xℓ_x) - ν(ℓ_xx + ℓ_x²) - ε]`. -/
theorem material_operator {F Fs Fx Fxx ls lx lxx ν aeff x ε : ℝ} (hs : Fs = F * ls)
    (hx : Fx = F * lx) (hxx : Fxx = F * (lxx + lx ^ 2)) :
    Fs - ν * Fxx + aeff * x * Fx - ε * F = F * ((ls + aeff * x * lx) - ν * (lxx + lx ^ 2) - ε) := by
  rw [hs, hx, hxx]
  ring

/-- **Lemma `hotfuelv5:material`, equation `hotfuelv5:super`.** If
`𝓜ℓ ≥ βa - o`, `|ℓ_xx + ℓ_x²| ≤ C`, `0 ≤ ν ≤ 1`, `ε ≤ o` and `2(2o + C) ≤ βa` (the threshold),
then `𝓜ℓ - ν(ℓ_xx + ℓ_x²) - ε ≥ (β/2)a`; multiplied by `F̄ > 0` this is
`(∂_s - ν∂_x² + a_eff x∂_x - ε)F̄ ≥ c_ρaF̄` with `c_ρ = β/2`. -/
theorem material_super {Mℓ ν lxx lx2 ε C a β o : ℝ} (hν : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hM : β * a - o ≤ Mℓ) (hC : |lxx + lx2| ≤ C) (hε : ε ≤ o) (ha : 2 * (2 * o + C) ≤ β * a) :
    β / 2 * a ≤ Mℓ - ν * (lxx + lx2) - ε := by
  have h1 : ν * (lxx + lx2) ≤ C := by
    have h2 : ν * (lxx + lx2) ≤ ν * |lxx + lx2| := mul_le_mul_of_nonneg_left (le_abs_self _) hν
    have h3 : ν * |lxx + lx2| ≤ 1 * |lxx + lx2| := mul_le_mul_of_nonneg_right hν1 (abs_nonneg _)
    linarith
  linarith

/-- **Lemma `fimiv7:cutprepared`, the burning exponent.** If `0 ≤ T ≤ (1 - 1/ρ)Θ`, `Θ ≥ 0` and
`Θ^ρ = B` with `ρ > 1`, then `e^{W_h - B}e^{T^ρ} ≤ e^{W_h - B(1 - (1 - 1/ρ)^ρ)}`; since
`(1 - 1/ρ)^ρ < 1`, this is `λ²e^{T^ρ} ≤ e^{-B(1-(1-ρ⁻¹)^ρ)+W_h}`. -/
theorem burn_exponent {T Θ ρ B Wh : ℝ} (hρ : 1 < ρ) (hT : 0 ≤ T) (hΘ : 0 ≤ Θ)
    (hTΘ : T ≤ (1 - 1 / ρ) * Θ) (hB : Θ ^ ρ = B) :
    Real.exp (Wh - B) * Real.exp (T ^ ρ) ≤ Real.exp (Wh - B * (1 - (1 - 1 / ρ) ^ ρ)) := by
  have hρ0 : 0 < ρ := by linarith
  have hc : 0 ≤ 1 - 1 / ρ := by
    rw [sub_nonneg, div_le_one hρ0]; exact hρ.le
  have h1 : T ^ ρ ≤ ((1 - 1 / ρ) * Θ) ^ ρ := Real.rpow_le_rpow hT hTΘ hρ0.le
  rw [Real.mul_rpow hc hΘ, hB] at h1
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

end ThermoBlowup
