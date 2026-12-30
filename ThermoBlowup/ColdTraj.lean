import ThermoBlowup.HotInitial

/-!
# The raw cold-trajectory equations: `coldtrajv5:raw`, `coldtrajv5:scalarcut`, `coldgradv5:strip`

* Lemma `coldtrajv5:raw`: `reaction_exponent_identity` (`λ²e^{T^ρ} = Ee^{v + Q_B(y_h + v)}` for
  `T = Θ + (y_h + v)/q ≥ 0`, `qΘ = ρB`, `Θ^ρ = B`, `λ² = e^{𝒲 - B + 2h}`, `y_h = w₀ - 𝒲 - 2h`), and
  `fuel_cap_chain` (`0 ≤ f + u ≤ F_*β/(K_-L)`).
* Lemma `coldtrajv5:scalarcut`: `scalar_cut_chain` (`y_h ≥ -B + 2log P_b + log c - 2log((C + 1)R)`,
  the exact cancellation of the anchor and phase).
* Lemma `coldgradv5:strip`: `rpow_second_order` (`|(1 + t)^ρ - 1 - ρt| ≤ Kt²` for `|t| ≤ 1/2`)
  and `QB_bound` (`|Q_B(z)| ≤ Kz²/(ρ²B)`).
-/

open Real Set

namespace ThermoBlowup

/-! ### Lemma `coldtrajv5:raw` -/

/-- **Lemma `coldtrajv5:raw`, the reaction exponent.** If `Θ > 0`, `B = Θ^ρ`, `qΘ = ρB`,
`T = Θ + (y + v)/q ≥ 0`, `λ² = e^{𝒲 - B + 2h}` and `y = w₀ - 𝒲 - 2h`, then
`λ²e^{T^ρ} = e^{w₀}e^{v + Q_B(y + v)}` with `Q_B(z) = B[(1 + z/(ρB))^ρ - 1] - z`. -/
theorem reaction_exponent_identity {Θ ρ B q T y v W h w₀ lam2 : ℝ} (hΘ : 0 < Θ) (hρ : 0 < ρ)
    (hB : B = Θ ^ ρ) (hq : q * Θ = ρ * B) (hT : T = Θ + (y + v) / q) (hT0 : 0 ≤ T)
    (hlam : lam2 = Real.exp (W - B + 2 * h)) (hy : y = w₀ - W - 2 * h) :
    lam2 * Real.exp (T ^ ρ) =
      Real.exp w₀ * Real.exp (v + (B * ((1 + (y + v) / (ρ * B)) ^ ρ - 1) - (y + v))) := by
  have hB0 : 0 < B := by rw [hB]; exact Real.rpow_pos_of_pos hΘ ρ
  have hq0 : q = ρ * B / Θ := by field_simp; linarith
  have hT' : T = Θ * (1 + (y + v) / (ρ * B)) := by
    rw [hT, hq0]; field_simp
  have h1 : 0 ≤ 1 + (y + v) / (ρ * B) := by
    have := hT0
    rw [hT'] at this
    exact nonneg_of_mul_nonneg_right (by linarith) hΘ
  have hTρ : T ^ ρ = B * (1 + (y + v) / (ρ * B)) ^ ρ := by
    rw [hT', Real.mul_rpow hΘ.le h1, hB]
  rw [hlam, hTρ, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [hy]
  ring

/-- **Lemma `coldtrajv5:raw`, the fuel cap.** If `F = (L/q)(f + u) ≤ F_*` (`L, q > 0`),
`β = Kq` and `K ≥ K_- > 0`, then `f + u ≤ (F_*/(LK_-))β`. -/
theorem fuel_cap_chain {F L q fu Fstar β K Km : ℝ} (hL : 0 < L) (hq : 0 < q) (hKm : 0 < Km)
    (hK : Km ≤ K) (hβ : β = K * q) (hF : F = L / q * fu) (hcap : F ≤ Fstar) (hFs : 0 ≤ Fstar) :
    fu ≤ Fstar / (L * Km) * β := by
  have h1 : fu ≤ Fstar * q / L := by
    rw [hF] at hcap
    rw [le_div_iff₀ hL]
    have := mul_le_mul_of_nonneg_left hcap hq.le
    field_simp at this
    linarith
  have h2 : Fstar * q / L ≤ Fstar / (L * Km) * β := by
    rw [hβ, div_le_iff₀ hL]
    have : Fstar * q ≤ Fstar / (L * Km) * (K * q) * L := by
      rw [show Fstar / (L * Km) * (K * q) * L = Fstar * q * (K / Km) by field_simp]
      have : 1 ≤ K / Km := (one_le_div hKm).mpr hK
      nlinarith [mul_nonneg hFs hq.le]
    linarith
  linarith

/-! ### Lemma `coldtrajv5:scalarcut` -/

/-- **Lemma `coldtrajv5:scalarcut`, equation `coldtrajv5:refvalid`.** If
`w₀ ≥ 2log P + log c - 2log(1 + x)`, `1 + x ≤ (C + 1)Ξ`, `Ξ = R/λ` with
`log λ = (𝒲 - B)/2 + h`, then `y_h = w₀ - 𝒲 - 2h ≥ -B + 2log P + log c - 2log((C + 1)R)`. -/
theorem scalar_cut_chain {w₀ P c x C Ξ R lamb W B h : ℝ} (hx : 0 < 1 + x) (hC : 0 < C + 1)
    (hR : 0 < R) (hl : 0 < lamb) (hw : 2 * Real.log P + Real.log c - 2 * Real.log (1 + x) ≤ w₀)
    (hxΞ : 1 + x ≤ (C + 1) * Ξ) (hΞ : Ξ = R / lamb) (hlog : Real.log lamb = (W - B) / 2 + h) :
    -B + 2 * Real.log P + Real.log c - 2 * Real.log ((C + 1) * R) ≤ w₀ - W - 2 * h := by
  have hΞ0 : 0 < Ξ := by rw [hΞ]; positivity
  have h1 : Real.log (1 + x) ≤ Real.log ((C + 1) * Ξ) := Real.log_le_log hx hxΞ
  have h2 : Real.log ((C + 1) * Ξ) = Real.log ((C + 1) * R) - Real.log lamb := by
    rw [hΞ, ← mul_div_assoc, Real.log_div (by positivity) hl.ne']
  linarith

/-! ### Lemma `coldgradv5:strip` -/

/-- **Lemma `coldgradv5:strip`, the second-order bound.** For `ρ ≥ 1` and `|t| ≤ 1/2`,
`|(1 + t)^ρ - 1 - ρt| ≤ ρ(ρ - 1)M t²` with `M = (1/2)^{ρ-2} + (3/2)^{ρ-2}`. -/
theorem rpow_second_order {ρ t : ℝ} (hρ : 1 ≤ ρ) (ht : |t| ≤ 1 / 2) :
    |(1 + t) ^ ρ - 1 - ρ * t| ≤
      ρ * (ρ - 1) * ((1 / 2 : ℝ) ^ (ρ - 2) + (3 / 2 : ℝ) ^ (ρ - 2)) * t ^ 2 := by
  set M := (1 / 2 : ℝ) ^ (ρ - 2) + (3 / 2 : ℝ) ^ (ρ - 2) with hM
  have hM0 : 0 ≤ M := by positivity
  have hρ0 : 0 < ρ := by linarith
  have hpow : ∀ s : ℝ, |s| ≤ 1 / 2 → (1 + s) ^ (ρ - 2) ≤ M := by
    intro s hs
    rw [abs_le] at hs
    have hs0 : 0 < 1 + s := by linarith
    rcases le_total 0 (ρ - 2) with h | h
    · have := Real.rpow_le_rpow hs0.le (by linarith : 1 + s ≤ 3 / 2) h
      have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (ρ - 2)
      linarith
    · have := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith : (1 / 2 : ℝ) ≤ 1 + s) h
      have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (ρ - 2)
      linarith
  -- first derivative `φ'(s) = ρ(1 + s)^{ρ-1} - ρ`, second `φ''(s) = ρ(ρ - 1)(1 + s)^{ρ-2}`
  have hd1 : ∀ s : ℝ, |s| ≤ 1 / 2 → HasDerivAt (fun s => (1 + s) ^ ρ - 1 - ρ * s)
      (ρ * (1 + s) ^ (ρ - 1) - ρ) s := by
    intro s hs
    have hs0 : 0 < 1 + s := by rw [abs_le] at hs; linarith
    have h := (((hasDerivAt_id' s).const_add 1).rpow_const (p := ρ) (Or.inl hs0.ne')).sub_const 1
      |>.sub ((hasDerivAt_id' s).const_mul ρ)
    refine h.congr_deriv ?_
    ring
  have hd2 : ∀ s : ℝ, |s| ≤ 1 / 2 → HasDerivAt (fun s => ρ * (1 + s) ^ (ρ - 1) - ρ)
      (ρ * (ρ - 1) * (1 + s) ^ (ρ - 2)) s := by
    intro s hs
    have hs0 : 0 < 1 + s := by rw [abs_le] at hs; linarith
    have h := ((((hasDerivAt_id' s).const_add 1).rpow_const (p := ρ - 1)
      (Or.inl hs0.ne')).const_mul ρ).sub_const ρ
    refine h.congr_deriv ?_
    rw [show ρ - 1 - 1 = ρ - 2 by ring]
    ring
  have hseg : ∀ s ∈ uIcc 0 t, |s| ≤ 1 / 2 := by
    intro s hs
    rw [mem_uIcc] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_le]; rw [abs_le] at ht; constructor <;> linarith
    · rw [abs_le]; rw [abs_le] at ht; constructor <;> linarith
  -- `|φ'(s)| ≤ ρ(ρ - 1)M|s|` on the segment
  have hφ' : ∀ s ∈ uIcc 0 t, |ρ * (1 + s) ^ (ρ - 1) - ρ| ≤ ρ * (ρ - 1) * M * |s| := by
    intro s hs
    have hsb := hseg s hs
    have hconv := (convex_uIcc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => ρ * (1 + s) ^ (ρ - 1) - ρ) (f' := fun s => ρ * (ρ - 1) * (1 + s) ^ (ρ - 2))
      (C := ρ * (ρ - 1) * M)
      (fun r hr => (hd2 r (by
        rw [mem_uIcc] at hr; rw [abs_le]; rw [abs_le] at hsb
        rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith)).hasDerivWithinAt)
      (fun r hr => by
        have hrb : |r| ≤ 1 / 2 := by
          rw [mem_uIcc] at hr; rw [abs_le]; rw [abs_le] at hsb
          rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
        have hr0 : 0 < 1 + r := by rw [abs_le] at hrb; linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (by
          have := Real.rpow_nonneg hr0.le (ρ - 2)
          have h3 : 0 ≤ ρ * (ρ - 1) := mul_nonneg hρ0.le (by linarith)
          positivity)]
        exact mul_le_mul_of_nonneg_left (hpow r hrb) (mul_nonneg hρ0.le (by linarith)))
      (left_mem_uIcc) (right_mem_uIcc)
    simp only [add_zero, Real.one_rpow, mul_one, sub_self, sub_zero, Real.norm_eq_abs] at hconv
    simpa using hconv
  have hconv := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => (1 + s) ^ ρ - 1 - ρ * s) (f' := fun s => ρ * (1 + s) ^ (ρ - 1) - ρ)
    (C := ρ * (ρ - 1) * M * |t|)
    (fun s hs => (hd1 s (hseg s hs)).hasDerivWithinAt)
    (fun s hs => by
      rw [Real.norm_eq_abs]
      refine (hφ' s hs).trans (mul_le_mul_of_nonneg_left ?_ (by
        have := mul_nonneg hρ0.le (by linarith : (0 : ℝ) ≤ ρ - 1); positivity))
      rw [mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith)
    (left_mem_uIcc) (right_mem_uIcc)
  simp only [add_zero, Real.one_rpow, mul_zero, sub_self, sub_zero, Real.norm_eq_abs] at hconv
  calc |(1 + t) ^ ρ - 1 - ρ * t| ≤ ρ * (ρ - 1) * M * |t| * |t| := hconv
    _ = ρ * (ρ - 1) * M * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- **Lemma `coldgradv5:strip`, `|Q_B(z)| ≤ Kz²/(ρ²B)`.** For `ρ ≥ 1`, `B > 0` and
`|z| ≤ ρB/2`, with `K = ρ(ρ - 1)M`. -/
theorem QB_bound {ρ B z : ℝ} (hρ : 1 ≤ ρ) (hB : 0 < B) (hz : |z| ≤ ρ * B / 2) :
    |B * ((1 + z / (ρ * B)) ^ ρ - 1) - z| ≤
      ρ * (ρ - 1) * ((1 / 2 : ℝ) ^ (ρ - 2) + (3 / 2 : ℝ) ^ (ρ - 2)) * z ^ 2 / (ρ ^ 2 * B) := by
  have hρ0 : 0 < ρ := by linarith
  have ht : |z / (ρ * B)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (mul_pos hρ0 hB : 0 < ρ * B), div_le_iff₀ (mul_pos hρ0 hB)]
    linarith
  have h := rpow_second_order hρ ht
  have e : B * ((1 + z / (ρ * B)) ^ ρ - 1) - z = B * ((1 + z / (ρ * B)) ^ ρ - 1 - ρ * (z / (ρ * B))) := by
    field_simp
  rw [e, abs_mul, abs_of_pos hB]
  calc B * |(1 + z / (ρ * B)) ^ ρ - 1 - ρ * (z / (ρ * B))|
      ≤ B * (ρ * (ρ - 1) * ((1 / 2 : ℝ) ^ (ρ - 2) + (3 / 2 : ℝ) ^ (ρ - 2)) * (z / (ρ * B)) ^ 2) :=
        mul_le_mul_of_nonneg_left h hB.le
    _ = ρ * (ρ - 1) * ((1 / 2 : ℝ) ^ (ρ - 2) + (3 / 2 : ℝ) ^ (ρ - 2)) * z ^ 2 / (ρ ^ 2 * B) := by
        field_simp

end ThermoBlowup
