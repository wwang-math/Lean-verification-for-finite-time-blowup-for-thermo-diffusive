/-
Copyright (c) 2026. All rights reserved.

**Lemma `directv4:lem:cold` (the cold fuel row) for the constructed family**, at every strip
width `M ≥ 100`.

> Assume `|λ - μ| ≤ C₀μ` with `C₀ ≤ N₀(a)`. Then
> `sup_{[0,ξ₋]}|Ψ| ≤ (1 + 12eC₀)(Ca^{1/4} + N(a)P^{L+2-M})‖ψ‖`.

* `coldI_tail_le`, `coldK_one_le_four`: the Gaussian tail `∫_0^t m_ν ≤ 2∫_0^r m_ν` (`aLr² ≥ 1`)
  and `𝒦1(X) ≤ 4𝒦U(X)` when `U ≥ ½` on `[0, r]` (the paper's `𝒦(ξ₋) ≤ 4∫_0^{a^{-1/2}}k(ξ₋, s) ds`).
* `mu_coldK_le_sharpM`: `μ𝒦(ξ₋) ≤ 6` through the reference fuel `U₀ = f/f(0)`
  (`U₀ = 1 - μ𝒦U₀ + 𝒦(EU₀)`, `0 < U₀ ≤ 1`, `U₀ ≥ ½` on `[0, a^{-1/2}]`, `𝒦(EU₀)(ξ₋) ≤ ½`).
* `actual_cold_sharpM`, `actual_cold_sharp_row`: the actual row with the centre interval
  `[0, a^{-1/2}]` (`w ≥ e^{-3/2}` there), homogeneous in `‖ψ‖`.
* `cold_sharp_conditions`, `cold_centre_const`, `cold_G_le`, `cold_C0mu_le`: the regime.
* `directv4_cold_family`: the statement with `C = 2e^{3/4}` and `N(a) = 864000C_q`.
-/
import ThermoBlowup.AlphaSharpM
import ThermoBlowup.ActualB14M

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- **The Gaussian tail**: `∫_0^t m_ν ≤ 2∫_0^r m_ν` for `t ≥ r` once `aLr² ≥ 1`
(`∫_r^t m_ν ≤ ∫_r^t (s/r)m_ν ≤ m_ν(r)/(aLr) ≤ r m_ν(r) ≤ ∫_0^r m_ν`). -/
lemma coldI_tail_le {a L r t : ℝ} (hb : 0 < a * L) (hr : 0 < r) (hbr : 1 ≤ a * L * r ^ 2)
    (hrt : r ≤ t) : coldI a L t ≤ 2 * coldI a L r := by
  have hsplit : coldI a L t = coldI a L r + ∫ s in r..t, gw (a * L) s := by
    unfold coldI
    rw [intervalIntegral.integral_add_adjacent_intervals
      ((continuous_gw _).intervalIntegrable _ _) ((continuous_gw _).intervalIntegrable _ _)]
  have hci : Continuous fun s => s / r * gw (a * L) s :=
    (continuous_id.div_const r).mul (continuous_gw _)
  have hle : ∫ s in r..t, gw (a * L) s ≤ ∫ s in r..t, s / r * gw (a * L) s := by
    refine intervalIntegral.integral_mono_on hrt ((continuous_gw _).intervalIntegrable _ _)
      (hci.intervalIntegrable _ _) fun s hs => ?_
    have h1 : 1 ≤ s / r := by rw [le_div_iff₀ hr]; linarith [hs.1]
    have h2 := (gw_pos (a * L) s).le
    have := mul_le_mul_of_nonneg_right h1 h2
    linarith
  have hftc : ∫ s in r..t, s / r * gw (a * L) s =
      gw (a * L) r / (a * L * r) - gw (a * L) t / (a * L * r) := by
    have hd : ∀ s ∈ uIcc r t, HasDerivAt (fun s => -(gw (a * L) s / (a * L * r)))
        (s / r * gw (a * L) s) s := by
      intro s _
      have := ((hasDerivAt_gw (a * L) s).div_const (a * L * r)).neg
      convert this using 1
      have hb0 := hb.ne'
      have hr0 := hr.ne'
      field_simp
      rw [eq_div_iff hb0]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hci.intervalIntegrable _ _)]
    ring
  have hhead : r * gw (a * L) r ≤ coldI a L r := by
    unfold coldI
    have := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => gw (a * L) r)
      (g := gw (a * L)) hr.le intervalIntegrable_const
      ((continuous_gw (a * L)).intervalIntegrable 0 r) fun s hs => gw_le_gw hb.le hs.1 hs.2
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  have hcmp : gw (a * L) r / (a * L * r) ≤ r * gw (a * L) r := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := gw_pos (a * L) r
    have := mul_le_mul_of_nonneg_right hbr h1.le
    nlinarith
  have h3 : 0 ≤ gw (a * L) t / (a * L * r) := by have := gw_pos (a * L) t; positivity
  linarith

/-- **`𝒦1(X) ≤ 4𝒦U(X)`** when `U ≥ 0` on `[0, X]`, `U ≥ ½` on `[0, r]`, `r ≤ X` and `aLr² ≥ 1`
(the paper: `𝒦(ξ₋) ≤ 4∫_0^{a^{-1/2}}k(ξ₋, s) ds`). -/
lemma coldK_one_le_four {a L X r : ℝ} (hb : 0 < a * L) (hL : 0 ≤ L) (hr : 0 < r)
    (hbr : 1 ≤ a * L * r ^ 2) (hrX : r ≤ X) {U : ℝ → ℝ} (hU : Continuous U)
    (hU0 : ∀ s ∈ Icc 0 X, 0 ≤ U s) (hU2 : ∀ s ∈ Icc 0 r, 1 / 2 ≤ U s) :
    coldK a L (fun _ => 1) X ≤ 4 * coldK a L U X := by
  have hX : 0 ≤ X := hr.le.trans hrX
  have hcU : Continuous fun s => gw (a * L) s * U s := (continuous_gw _).mul hU
  have hch : Continuous fun s => gw (a * L) s * (1 / 2 : ℝ) := (continuous_gw _).mul continuous_const
  have hin : ∀ t ∈ Icc 0 X, ∫ s in (0 : ℝ)..t, gw (a * L) s * 1 ≤
      4 * ∫ s in (0 : ℝ)..t, gw (a * L) s * U s := by
    intro t ht
    have e1 : ∫ s in (0 : ℝ)..t, gw (a * L) s * 1 = coldI a L t := by simp only [mul_one, coldI]
    rw [e1]
    rcases le_or_gt t r with htr | htr
    · have h1 : ∫ s in (0 : ℝ)..t, gw (a * L) s * (1 / 2 : ℝ) ≤
          ∫ s in (0 : ℝ)..t, gw (a * L) s * U s :=
        intervalIntegral.integral_mono_on ht.1 (hch.intervalIntegrable _ _)
          (hcU.intervalIntegrable _ _) fun s hs =>
            mul_le_mul_of_nonneg_left (hU2 s ⟨hs.1, hs.2.trans htr⟩) (gw_pos _ _).le
      have e2 : ∫ s in (0 : ℝ)..t, gw (a * L) s * (1 / 2 : ℝ) = coldI a L t / 2 := by
        rw [intervalIntegral.integral_mul_const]; unfold coldI; ring
      have h0 : 0 ≤ ∫ s in (0 : ℝ)..t, gw (a * L) s * U s :=
        intervalIntegral.integral_nonneg ht.1 fun s hs =>
          mul_nonneg (gw_pos _ _).le (hU0 s ⟨hs.1, hs.2.trans ht.2⟩)
      linarith
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcU.intervalIntegrable (μ := volume) 0 r) (hcU.intervalIntegrable r t)
      have h1 : ∫ s in (0 : ℝ)..r, gw (a * L) s * (1 / 2 : ℝ) ≤
          ∫ s in (0 : ℝ)..r, gw (a * L) s * U s :=
        intervalIntegral.integral_mono_on hr.le (hch.intervalIntegrable _ _)
          (hcU.intervalIntegrable _ _) fun s hs =>
            mul_le_mul_of_nonneg_left (hU2 s hs) (gw_pos _ _).le
      have e2 : ∫ s in (0 : ℝ)..r, gw (a * L) s * (1 / 2 : ℝ) = coldI a L r / 2 := by
        rw [intervalIntegral.integral_mul_const]; unfold coldI; ring
      have h2 : 0 ≤ ∫ s in r..t, gw (a * L) s * U s :=
        intervalIntegral.integral_nonneg htr.le fun s hs =>
          mul_nonneg (gw_pos _ _).le (hU0 s ⟨hr.le.trans hs.1, hs.2.trans ht.2⟩)
      have htail := coldI_tail_le hb hr hbr htr.le
      linarith
  simp only [coldK]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hX
    ((continuous_coldIntegrand (a := a) (L := L) (Φ := fun _ => (1 : ℝ))
      continuous_const).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_coldIntegrand (a := a) (L := L) hU)).intervalIntegrable _ _)
    fun t ht => ?_
  have hw : 0 ≤ L * expSq (a * L / 2) t := mul_nonneg hL (expSq_pos _ _).le
  have := mul_le_mul_of_nonneg_left (hin t ht) hw
  linarith

variable {Mc : ℝ}

section ColdSharp

variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

set_option maxHeartbeats 1000000 in
/-- **`μ𝒦(ξ₋) ≤ 6`** (the paper's `μ𝒦(ξ₋) ≤ 12`), through the reference fuel `U₀ = f/f(0)`:
`U₀ = 1 - μ𝒦U₀ + 𝒦(EU₀)`, `0 < U₀ ≤ 1` on `[0, ξ₋]`, `U₀ ≥ 1 - μ𝒦1(r) ≥ ½` on `[0, r]`
(`r = a^{-1/2}`), `𝒦(EU₀)(ξ₋) ≤ E_c𝒦1(ξ₋) ≤ ½`, and `𝒦1(ξ₋) ≤ 4𝒦U₀(ξ₋)`. -/
theorem mu_coldK_le_sharpM (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f')
    (hEK : Cq * P ^ 2 * exp (-(Mc * log P)) *
      coldK a ν⁻¹ (fun _ => 1) (stripX P (-(Mc * log P))) ≤ 1 / 2)
    (hμr : μ * coldK a ν⁻¹ (fun _ => 1) (1 / √a) ≤ 1 / 2)
    (hrX : 1 / √a ≤ stripX P (-(Mc * log P))) :
    μ * coldK a ν⁻¹ (fun _ => 1) (stripX P (-(Mc * log P))) ≤ 6 := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hL1 : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith [H.hν2]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  obtain ⟨hX0, -⟩ := xi_minus_factsM (Mc := Mc) H
  set X := stripX P (-(Mc * log P)) with hXdef
  set Ec := Cq * P ^ 2 * exp (-(Mc * log P)) with hEcdef
  have hf0 : 0 < f 0 := (H.henv 0 le_rfl).1
  set U : ℝ → ℝ := fun s => f (max s 0) / f 0 with hUdef
  have hUc : Continuous U := (continuous_ext0 H.hfc).div_const _
  have hEc' : Continuous fun s => E (max s 0) := continuous_ext0 H.hEc
  have hEUc : Continuous fun s => E (max s 0) * U s := hEc'.mul hUc
  have hμUc : Continuous fun s => μ * U s := continuous_const.mul hUc
  -- the reference fuel
  have hrep : ∀ ξ, 0 ≤ ξ → U ξ = 1 + coldK a ν⁻¹ (fun s => E (max s 0) * U s) ξ -
      μ * coldK a ν⁻¹ U ξ := by
    intro ξ hξ
    have h := fuel_volterraM H hξ
    have e1 : (fun s => (E (max s 0) - μ) * f (max s 0)) =
        fun s => f 0 * (E (max s 0) * U s - μ * U s) := by
      funext s; simp only [hUdef]; field_simp
    rw [e1, coldK_const_mul] at h
    have hsub := coldK_sub (a := a) (L := ν⁻¹) hEUc hμUc ξ
    rw [hsub, coldK_const_mul] at h
    have hU : U ξ = f ξ / f 0 := by simp only [hUdef, max_eq_left hξ]
    rw [hU, h]
    field_simp
    ring
  -- `0 < U ≤ 1` on `[0, X]`
  have hUpos : ∀ s ∈ Icc 0 X, 0 < U s := fun s hs => by
    simp only [hUdef, max_eq_left hs.1]
    exact div_pos (H.henv s hs.1).1 hf0
  have hUle : ∀ s ∈ Icc 0 X, U s ≤ 1 := fun s hs => by
    simp only [hUdef, max_eq_left hs.1]
    rw [div_le_one hf0]
    exact H.hfcold s hs
  have hEU0 : ∀ s ∈ Icc 0 X, 0 ≤ E (max s 0) * U s := fun s hs => by
    rw [max_eq_left hs.1]
    exact mul_nonneg (H.hE s hs.1).1 (hUpos s hs).le
  have hEUle : ∀ s ∈ Icc 0 X, E (max s 0) * U s ≤ Ec * 1 := fun s hs => by
    rw [max_eq_left hs.1]
    have h1 := H.hH4 s hs
    have h2 := (H.hE s hs.1).1
    have := mul_le_mul h1 (hUle s hs) (hUpos s hs).le (by linarith)
    linarith
  -- `𝒦(EU)(X) ≤ ½`
  have hKEU : coldK a ν⁻¹ (fun s => E (max s 0) * U s) X ≤ 1 / 2 := by
    have := coldK_mono (a := a) hL0.le hX0 hEUc continuous_const hEUle
    rw [coldK_const_mul] at this
    linarith
  -- `U ≥ ½` on `[0, r]`
  have hr0 : 0 < 1 / √a := by positivity
  have hU2 : ∀ s ∈ Icc 0 (1 / √a), 1 / 2 ≤ U s := by
    intro s hs
    have hsX : s ∈ Icc 0 X := ⟨hs.1, hs.2.trans hrX⟩
    have h1 := hrep s hs.1
    have h2 : 0 ≤ coldK a ν⁻¹ (fun s => E (max s 0) * U s) s :=
      coldK_nonneg hL0.le hs.1 fun t ht => hEU0 t ⟨ht.1, ht.2.trans hsX.2⟩
    have h3 : coldK a ν⁻¹ U s ≤ coldK a ν⁻¹ (fun _ => 1) s :=
      coldK_mono hL0.le hs.1 hUc continuous_const fun t ht => hUle t ⟨ht.1, ht.2.trans hsX.2⟩
    have h4 : coldK a ν⁻¹ (fun _ => 1) s ≤ coldK a ν⁻¹ (fun _ => 1) (1 / √a) :=
      coldK_one_mono hL0.le hs.1 hs.2
    have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) hμ0
    linarith
  -- `𝒦1(X) ≤ 4𝒦U(X)`
  have hbr : 1 ≤ a * ν⁻¹ * (1 / √a) ^ 2 := by
    have e : a * ν⁻¹ * (1 / √a) ^ 2 = ν⁻¹ := by
      rw [div_pow, Real.sq_sqrt ha0.le]; field_simp
    rw [e]; exact hL1
  have h4 := coldK_one_le_four (mul_pos ha0 hL0) hL0.le hr0 hbr hrX hUc
    (fun s hs => (hUpos s hs).le) hU2
  -- `μ𝒦U(X) ≤ 3/2`
  have h5 : μ * coldK a ν⁻¹ U X ≤ 3 / 2 := by
    have h1 := hrep X hX0
    have h2 := hUpos X ⟨hX0, le_rfl⟩
    linarith
  have := mul_le_mul_of_nonneg_left h4 hμ0
  linarith

set_option maxHeartbeats 1000000 in
/-- **Lemma `directv4:lem:cold` (sharp) for the actual row**: with `μ𝒦(ξ₋) ≤ 6` and the centre interval
`[0, a^{-1/2}]`, `|Ψ| ≤ (1 + 12eC₀)(2N/√(e^{-3/2}a^{-1/2}) + 5G)` on `[0, ξ₋]`. -/
theorem actual_cold_sharpM (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') {Np : ℝ} (hNp : 0 ≤ Np)
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hℓ : |lam - μ| ≤ C₀ * μ) (hC₀μ : C₀ * μ ≤ 1)
    (hEK : Cq * P ^ 2 * exp (-(Mc * log P)) *
      coldK a ν⁻¹ (fun _ => 1) (stripX P (-(Mc * log P))) ≤ 1 / 2)
    (hμr : μ * coldK a ν⁻¹ (fun _ => 1) (1 / √a) ≤ 1 / 2)
    (hrX' : 1 / √a ≤ stripX P (-(Mc * log P))) :
    ∀ ξ ∈ Icc 0 (stripX P (-(Mc * log P))), |psiT a ν u ξ| ≤
      (1 + 12 * exp 1 * C₀) * (2 * Np / √(exp (-(3 / 2)) * (1 / √a)) +
        5 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1 * (Cq * P ^ 2 * exp (-(Mc * log P))) *
          (1 + ν⁻¹) * (1 + Np ^ 2))) := by
  have hMcpos : 0 < Mc := by linarith [H.hMc]
  have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg (by linarith [P_large H.ha H.hPa.1]))
  have hZ20M : 100 ≤ Mc * log P := H.cut_ge
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have ha2 : 2 ≤ a := by linarith [H.ha]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hL1 : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith [H.hν2]
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  obtain ⟨hX1, hrX⟩ := xi_minus_le_oneM (Mc := Mc) H
  obtain ⟨hX0, -⟩ := xi_minus_factsM (Mc := Mc) H
  set X := stripX P (-(Mc * log P)) with hXdef
  set Ec := Cq * P ^ 2 * exp (-(Mc * log P)) with hEcdef
  have hEc : ∀ x ∈ Icc 0 X, 0 ≤ E x ∧ E x ≤ Ec := fun x hx =>
    ⟨(H.hE x hx.1).1, H.hH4 x hx⟩
  have hEc0 : 0 ≤ Ec := le_trans (hEc 0 ⟨le_rfl, hX0⟩).1 (hEc 0 ⟨le_rfl, hX0⟩).2
  have hℓ1 : |lam - μ| ≤ 1 := hℓ.trans hC₀μ
  -- the Volterra equation in the form `Ψ = Ψ(0) + ℓ𝒦Ψ - g`
  set g : ℝ → ℝ := coldK a ν⁻¹ (fun s => hRat a ν s * E (max s 0) *
    (-u (max s 0) + ν⁻¹ * v (max s 0))) with hgdef
  have hgc : Continuous fun s => hRat a ν s * E (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0)) :=
    ((continuous_hRat a ν).mul (continuous_ext0 H.hEc)).mul
      ((continuous_ext0 R.cu).neg.add (continuous_const.mul (continuous_ext0 R.cv)))
  have heq : ∀ ξ ∈ Icc 0 X, psiT a ν u ξ =
      psiT a ν u 0 + (lam - μ) * coldK a ν⁻¹ (psiT a ν u) ξ - g ξ := by
    intro ξ hξ
    have h := R.psi_volterra hν0 H.hEc hξ.1
    have hsplit : coldK a ν⁻¹ (fun s => (lam - μ) * psiT a ν u s - hRat a ν s * E (max s 0) *
        (-u (max s 0) + ν⁻¹ * v (max s 0))) ξ =
        (lam - μ) * coldK a ν⁻¹ (psiT a ν u) ξ - g ξ := by
      rw [← coldK_const_mul]
      exact coldK_sub (Φ := fun s => (lam - μ) * psiT a ν u s)
        (Ψ := fun s => hRat a ν s * E (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0)))
        (continuous_const.mul (continuous_psiT R.cu)) hgc ξ
    rw [hsplit] at h
    linarith
  -- the forcing
  obtain ⟨hIu, hIu2⟩ := integral_gw_abs_le ha2 R.cu hu hu2
  obtain ⟨hIv, hIv2⟩ := integral_gw_abs_le ha2 R.cv hv hv2
  set G := ν⁻¹ * expSq (a * ν⁻¹ / 2) 1 * Ec * (1 + ν⁻¹) * (1 + Np ^ 2) with hGdef
  have hG : ∀ ξ ∈ Icc 0 X, |g ξ| ≤ G := by
    intro ξ hξ
    have hξ1 : ξ ≤ 1 := hξ.2.trans hX1
    have h := cold_forcing_bound (a := a) (L := ν⁻¹) ha0.le hL0.le hξ.1 hgc
    have hcongr : ∫ s in (0 : ℝ)..ξ, gw (a * ν⁻¹) s *
        |hRat a ν s * E (max s 0) * (-u (max s 0) + ν⁻¹ * v (max s 0))| =
        ∫ s in (0 : ℝ)..ξ, gw a s * E s * |-u s + ν⁻¹ * v s| := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs0 : 0 ≤ s := by rw [uIcc_of_le hξ.1] at hs; exact hs.1
      simp only [max_eq_left hs0]
      rw [abs_mul, abs_mul, abs_of_pos (hRat_pos a ν s), abs_of_nonneg (H.hE s hs0).1,
        gw_eq_mul_hRat a ν s]
      ring
    have hbound : ∫ s in (0 : ℝ)..ξ, gw a s * E s * |-u s + ν⁻¹ * v s| ≤
        Ec * ((1 + ν⁻¹) * (1 + Np ^ 2)) := by
      have hc1 : ContinuousOn (fun s => gw a s * |u s|) (Ici 0) :=
        (continuous_gw a).continuousOn.mul R.cu.abs
      have hc2 : ContinuousOn (fun s => gw a s * |v s|) (Ici 0) :=
        (continuous_gw a).continuousOn.mul R.cv.abs
      have hc3 : ContinuousOn (fun s => gw a s * E s * |-u s + ν⁻¹ * v s|) (Ici 0) :=
        ((continuous_gw a).continuousOn.mul H.hEc).mul
          (R.cu.neg.add (continuousOn_const.mul R.cv)).abs
      have hii : ∀ {h : ℝ → ℝ}, ContinuousOn h (Ici 0) → IntervalIntegrable h volume 0 ξ :=
        fun hh => (hh.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hξ.1
      have hIoi : ∀ {h : ℝ → ℝ}, IntegrableOn h (Ioi 0) → (∀ x, 0 ≤ h x) →
          ∫ x in (0 : ℝ)..ξ, h x ≤ ∫ x in Ioi 0, h x := fun hI hh => by
        rw [intervalIntegral.integral_of_le hξ.1]
        exact setIntegral_mono_set hI (Filter.Eventually.of_forall hh)
          (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
      have k1 := (hIoi hIu fun x => mul_nonneg (gw_pos a x).le (abs_nonneg _)).trans hIu2
      have k2 := (hIoi hIv fun x => mul_nonneg (gw_pos a x).le (abs_nonneg _)).trans hIv2
      calc ∫ s in (0 : ℝ)..ξ, gw a s * E s * |-u s + ν⁻¹ * v s| ≤
            ∫ s in (0 : ℝ)..ξ, Ec * (gw a s * |u s| + ν⁻¹ * (gw a s * |v s|)) := by
            refine intervalIntegral.integral_mono_on hξ.1 (hii hc3)
              (((hii hc1).add ((hii hc2).const_mul _)).const_mul _) fun s hs => ?_
            obtain ⟨hE0, hE1⟩ := hEc s ⟨hs.1, hs.2.trans hξ.2⟩
            have hς : |-u s + ν⁻¹ * v s| ≤ |u s| + ν⁻¹ * |v s| := by
              have := abs_add_le (-u s) (ν⁻¹ * v s)
              rwa [abs_neg, abs_mul, abs_of_pos hL0] at this
            have hg := (gw_pos a s).le
            have := mul_le_mul hE1 hς (abs_nonneg _) hEc0
            calc gw a s * E s * |-u s + ν⁻¹ * v s| = gw a s * (E s * |-u s + ν⁻¹ * v s|) := by
                  ring
              _ ≤ gw a s * (Ec * (|u s| + ν⁻¹ * |v s|)) :=
                  mul_le_mul_of_nonneg_left (le_trans
                    (mul_le_mul_of_nonneg_right hE1 (abs_nonneg _)) (by nlinarith)) hg
              _ = Ec * (gw a s * |u s| + ν⁻¹ * (gw a s * |v s|)) := by ring
        _ = Ec * ((∫ s in (0 : ℝ)..ξ, gw a s * |u s|) +
              ν⁻¹ * ∫ s in (0 : ℝ)..ξ, gw a s * |v s|) := by
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add (hii hc1) ((hii hc2).const_mul _),
              intervalIntegral.integral_const_mul]
        _ ≤ Ec * ((1 + ν⁻¹) * (1 + Np ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ hEc0
            have k3 := mul_le_mul_of_nonneg_left k2 hL0.le
            nlinarith [sq_nonneg Np]
    have hexp : expSq (a * ν⁻¹ / 2) ξ ≤ expSq (a * ν⁻¹ / 2) 1 :=
      expSq_le_expSq (by positivity) hξ.1 hξ1
    rw [hcongr] at h
    calc |g ξ| ≤ ξ * (ν⁻¹ * expSq (a * ν⁻¹ / 2) ξ) *
          ∫ s in (0 : ℝ)..ξ, gw a s * E s * |-u s + ν⁻¹ * v s| := h
      _ ≤ 1 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1) * (Ec * ((1 + ν⁻¹) * (1 + Np ^ 2))) := by
          have hI0 : 0 ≤ ∫ s in (0 : ℝ)..ξ, gw a s * E s * |-u s + ν⁻¹ * v s| :=
            intervalIntegral.integral_nonneg hξ.1 fun s hs => by
              have := (H.hE s hs.1).1
              have := gw_pos a s
              positivity
          have he0 := expSq_pos (a * ν⁻¹ / 2) ξ
          have he1 := expSq_pos (a * ν⁻¹ / 2) 1
          have k1 : ξ * (ν⁻¹ * expSq (a * ν⁻¹ / 2) ξ) ≤ 1 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1) :=
            mul_le_mul hξ1 (mul_le_mul_of_nonneg_left hexp hL0.le) (by positivity) zero_le_one
          exact mul_le_mul k1 hbound hI0 (by positivity)
      _ = G := by rw [hGdef]; ring
  -- the weight `w = m_ν²/m` and the centre interval `[0, a^{-1/2}]`
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha0
  have hr0 : 0 < 1 / √a := by positivity
  have hr2 : (1 / √a) ^ 2 = 1 / a := by rw [div_pow, Real.sq_sqrt ha0.le, one_pow]
  have hwlow : ∀ x ∈ Icc 0 (1 / √a), exp (-(3 / 2)) ≤ gw (a * (2 * ν⁻¹ - 1)) x := by
    intro x hx
    unfold gw
    apply exp_le_exp.mpr
    have hx2 : x ^ 2 ≤ (1 / √a) ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
    rw [hr2] at hx2
    have h1 : a * (2 * ν⁻¹ - 1) * x ^ 2 ≤ a * 3 * (1 / a) := by
      have : 0 ≤ a * (2 * ν⁻¹ - 1) := mul_nonneg ha0.le (by linarith)
      calc a * (2 * ν⁻¹ - 1) * x ^ 2 ≤ a * (2 * ν⁻¹ - 1) * (1 / a) :=
            mul_le_mul_of_nonneg_left hx2 this
        _ ≤ a * 3 * (1 / a) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) ha0.le)
              (by positivity)
    have h2 : a * 3 * (1 / a) = 3 := by field_simp
    linarith
  have hL2' : ∫ x in (0 : ℝ)..(1 / √a), gw (a * (2 * ν⁻¹ - 1)) x * psiT a ν u x ^ 2 ≤ Np ^ 2 := by
    have hcongr : ∫ x in (0 : ℝ)..(1 / √a), gw (a * (2 * ν⁻¹ - 1)) x * psiT a ν u x ^ 2 =
        ∫ x in (0 : ℝ)..(1 / √a), gw a x * u x ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs0 : 0 ≤ s := by rw [uIcc_of_le hr0.le] at hs; exact hs.1
      simp only [psiT_of_nonneg hs0]
      unfold gw hRat expSq
      have e : exp (-(a * (2 * ν⁻¹ - 1) * s ^ 2) / 2) * (exp (a * (ν⁻¹ - 1) / 2 * s ^ 2)) ^ 2 =
          exp (-(a * s ^ 2) / 2) := by
        rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
      calc exp (-(a * (2 * ν⁻¹ - 1) * s ^ 2) / 2) * (exp (a * (ν⁻¹ - 1) / 2 * s ^ 2) * u s) ^ 2 =
            (exp (-(a * (2 * ν⁻¹ - 1) * s ^ 2) / 2) * (exp (a * (ν⁻¹ - 1) / 2 * s ^ 2)) ^ 2) *
              u s ^ 2 := by ring
        _ = exp (-(a * s ^ 2) / 2) * u s ^ 2 := by rw [e]
    rw [hcongr, intervalIntegral.integral_of_le hr0.le]
    exact (setIntegral_mono_set hu (Filter.Eventually.of_forall fun x =>
      mul_nonneg (gw_pos a x).le (sq_nonneg _))
      (Filter.Eventually.of_forall Ioc_subset_Ioi_self)).trans hu2
  -- the smallness near the centre
  have hK1 := coldK_one_le (a := a) (L := ν⁻¹) ha0.le hL0.le hr0.le
  have hKr : coldK a ν⁻¹ (fun _ => 1) (1 / √a) ≤ 6 / a := by
    have he : expSq (a * ν⁻¹ / 2) (1 / √a) ≤ 3 := by
      unfold expSq
      rw [hr2]
      have h1 : a * ν⁻¹ / 2 * (1 / a) ≤ 1 := by
        have e : a * ν⁻¹ / 2 * (1 / a) = ν⁻¹ / 2 := by field_simp
        rw [e]; linarith
      have := exp_le_exp.mpr h1
      have := Real.exp_one_lt_d9
      linarith
    calc coldK a ν⁻¹ (fun _ => 1) (1 / √a) ≤ (1 / √a) ^ 2 * ν⁻¹ * expSq (a * ν⁻¹ / 2) (1 / √a) := hK1
      _ ≤ (1 / a) * 2 * 3 := by
          rw [hr2]
          have := expSq_pos (a * ν⁻¹ / 2) (1 / √a)
          gcongr
      _ = 6 / a := by ring
  have hKr0 : 0 ≤ coldK a ν⁻¹ (fun _ => 1) (1 / √a) :=
    coldK_nonneg hL0.le hr0.le fun _ _ => zero_le_one
  have hsmall : |lam - μ| * coldK a ν⁻¹ (fun _ => 1) (1 / √a) *
      (1 + |lam - μ| * expSq (|lam - μ| * ν⁻¹ / 4) (1 / √a) * coldK a ν⁻¹ (fun _ => 1) (1 / √a)) ≤
        1 / 4 := by
    have he : expSq (|lam - μ| * ν⁻¹ / 4) (1 / √a) ≤ 3 := by
      unfold expSq
      rw [hr2]
      have h1 : |lam - μ| * ν⁻¹ / 4 * (1 / a) ≤ 1 := by
        have : |lam - μ| * ν⁻¹ / 4 ≤ 1 := by
          have := mul_le_mul hℓ1 hL2 hL0.le zero_le_one
          linarith
        have h2 : 1 / a ≤ 1 := by rw [div_le_one ha0]; linarith
        calc |lam - μ| * ν⁻¹ / 4 * (1 / a) ≤ 1 * 1 := by
              apply mul_le_mul this h2 (by positivity) zero_le_one
          _ = 1 := by ring
      have := exp_le_exp.mpr h1
      have := Real.exp_one_lt_d9
      linarith
    have ha6 : 6 / a ≤ 1 / 10 := by
      rw [div_le_iff₀ ha0]; linarith [H.ha]
    have hK' : coldK a ν⁻¹ (fun _ => 1) (1 / √a) ≤ 1 / 10 := hKr.trans ha6
    have hℓ0 := abs_nonneg (lam - μ)
    have i1 : |lam - μ| * expSq (|lam - μ| * ν⁻¹ / 4) (1 / √a) *
        coldK a ν⁻¹ (fun _ => 1) (1 / √a) ≤ 1 * 3 * (1 / 10) := by
      have := expSq_pos (|lam - μ| * ν⁻¹ / 4) (1 / √a)
      gcongr
    have i2 : |lam - μ| * coldK a ν⁻¹ (fun _ => 1) (1 / √a) ≤ 1 * (1 / 10) := by gcongr
    have i3 : 0 ≤ 1 + |lam - μ| * expSq (|lam - μ| * ν⁻¹ / 4) (1 / √a) *
        coldK a ν⁻¹ (fun _ => 1) (1 / √a) := by
      have := expSq_pos (|lam - μ| * ν⁻¹ / 4) (1 / √a)
      positivity
    have i4 := mul_le_mul i2 (show 1 + |lam - μ| * expSq (|lam - μ| * ν⁻¹ / 4) (1 / √a) *
        coldK a ν⁻¹ (fun _ => 1) (1 / √a) ≤ 1 + 1 * 3 * (1 / 10) by linarith) i3 (by norm_num)
    have i5 : (1 * (1 / 10) : ℝ) * (1 + 1 * 3 * (1 / 10)) ≤ 1 / 4 := by norm_num
    linarith
  have hbz : |lam - μ| * ν⁻¹ * X ^ 2 / 4 ≤ 1 := by
    have hX2 : X ^ 2 ≤ 1 := pow_le_one₀ hX0 hX1
    have h1 : |lam - μ| * ν⁻¹ ≤ 1 * 2 := mul_le_mul hℓ1 hL2 hL0.le zero_le_one
    have h2 : |lam - μ| * ν⁻¹ * X ^ 2 ≤ 2 * 1 :=
      mul_le_mul (by linarith) hX2 (sq_nonneg _) (by norm_num)
    linarith
  have hμK : μ * coldK a ν⁻¹ (fun _ => 1) X ≤ 12 :=
    (mu_coldK_le_sharpM (Mc := Mc) H hEK hμr hrX').trans (by norm_num)
  have hmain := cold_row_bound ha0 hL0 hr0 hrX' (exp_pos (-(3 / 2))) hNp hC₀
    hμ0 (continuous_psiT R.cu) (continuous_gw _) heq hG hℓ hbz hμK hsmall hwlow hL2'
  intro ξ hξ
  exact hmain ξ hξ

/-- The smallness conditions of the sharp cold lemma in the regime of Theorem `directv4:thm:B`:
`E_c𝒦1(ξ₋) ≤ ½`, `μ𝒦1(a^{-1/2}) ≤ ½` and `a^{-1/2} ≤ ξ₋`. -/
theorem cold_sharp_conditions (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') {K : ℝ}
    (hMc : 100 ≤ Mc) (hK0 : 0 ≤ K) (hCq : 0 ≤ Cq) (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) :
    Cq * P ^ 2 * exp (-(Mc * log P)) *
        coldK a ν⁻¹ (fun _ => 1) (stripX P (-(Mc * log P))) ≤ 1 / 2 ∧
      μ * coldK a ν⁻¹ (fun _ => 1) (1 / √a) ≤ 1 / 2 ∧
      1 / √a ≤ stripX P (-(Mc * log P)) := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  obtain ⟨hX1, -⟩ := xi_minus_le_oneM (Mc := Mc) H
  obtain ⟨hX0, -⟩ := xi_minus_factsM (Mc := Mc) H
  have hD := thmBD_ge hMc hK0 hCq
  have hA12 : 1 ≤ (a + 1) ^ 12 := one_le_pow₀ (by linarith)
  have hDP : thmBD Mc K Cq ≤ P := le_trans (le_mul_of_one_le_right (by linarith) hA12) hPbig
  refine ⟨?_, ?_, ?_⟩
  · -- `𝒦1(ξ₋) ≤ 28800P²`
    set X := stripX P (-(Mc * log P)) with hXdef
    have hK := coldK_one_le (a := a) (L := ν⁻¹) ha0.le hL0.le hX0
    have he : expSq (a * ν⁻¹ / 2) X ≤ exp (a / 2) ^ ν⁻¹ := by
      have hX2 : X ^ 2 ≤ 1 := pow_le_one₀ hX0 hX1
      unfold expSq
      rw [← Real.exp_mul]
      apply exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hX2 (by positivity : (0 : ℝ) ≤ a * ν⁻¹ / 2)
      nlinarith
    have hratio : exp (a / 2) / P ≤ 120 := by
      have h := H.hm1.1
      rw [div_le_iff₀ hP0]
      have e : exp (a / 2) * (P * exp (-(a / 2))) = P := by
        rw [mul_comm P, ← mul_assoc, ← exp_add]; simp
      nlinarith [exp_pos (a / 2)]
    have hpow : (exp (a / 2) / P) ^ ν⁻¹ ≤ 14400 := by
      calc (exp (a / 2) / P) ^ ν⁻¹ ≤ 120 ^ ν⁻¹ :=
            Real.rpow_le_rpow (by positivity) hratio (by positivity)
        _ ≤ 120 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hL2
        _ = 14400 := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have hPL : P ^ ν⁻¹ ≤ P ^ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le hP1 hL2
      rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    have hsplit : exp (a / 2) ^ ν⁻¹ = (exp (a / 2) / P) ^ ν⁻¹ * P ^ ν⁻¹ := by
      rw [Real.div_rpow (by positivity) hP0.le]
      field_simp
    have hE2 : exp (a / 2) ^ ν⁻¹ ≤ 14400 * P ^ 2 := by
      rw [hsplit]
      exact mul_le_mul hpow hPL (by positivity) (by norm_num)
    have hK1 : coldK a ν⁻¹ (fun _ => 1) X ≤ 28800 * P ^ 2 := by
      refine hK.trans ?_
      have hX2 : X ^ 2 ≤ 1 := pow_le_one₀ hX0 hX1
      have he0 := expSq_pos (a * ν⁻¹ / 2) X
      calc X ^ 2 * ν⁻¹ * expSq (a * ν⁻¹ / 2) X ≤ 1 * 2 * (14400 * P ^ 2) := by
            apply mul_le_mul (mul_le_mul hX2 hL2 hL0.le zero_le_one) (he.trans hE2) he0.le
              (by norm_num)
        _ = 28800 * P ^ 2 := by ring
    have hK0' : 0 ≤ coldK a ν⁻¹ (fun _ => 1) X := coldK_nonneg hL0.le hX0 fun _ _ => zero_le_one
    obtain ⟨hZ7, -⟩ := expZ_le hMc hP1
    have hE0 : 0 ≤ Cq * P ^ 2 * exp (-(Mc * log P)) := by positivity
    have h1 : Cq * P ^ 2 * exp (-(Mc * log P)) * coldK a ν⁻¹ (fun _ => 1) X ≤
        Cq * P ^ 2 * (1 / P ^ 7) * (28800 * P ^ 2) := by
      apply mul_le_mul _ hK1 hK0' (by positivity)
      exact mul_le_mul_of_nonneg_left hZ7 (by positivity)
    have h2 : Cq * P ^ 2 * (1 / P ^ 7) * (28800 * P ^ 2) = 28800 * Cq / P ^ 3 := by
      field_simp
    rw [h2] at h1
    -- `10³²C_q ≤ P`
    obtain ⟨hQ1, -, -, -, -, -, -, hQ8, -⟩ := thmBQ_facts hMc hK0 hCq
    have hCqP : 10 ^ 32 * Cq ≤ P := by
      have : 100 * Cq ≤ thmBQ Mc K Cq := le_trans (mul_le_mul_of_nonneg_right hMc hCq) hQ8
      have e : thmBD Mc K Cq = 10 ^ 30 * thmBQ Mc K Cq := rfl
      linarith
    have hP3 : P ≤ P ^ 3 := by
      calc P = P ^ 1 := (pow_one P).symm
        _ ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
    have h3 : 28800 * Cq / P ^ 3 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  · -- `μ𝒦1(a^{-1/2}) ≤ 6·10⁵a⁵/P ≤ ½`
    have hsa : 0 < √a := Real.sqrt_pos.mpr ha0
    have hr0 : 0 < 1 / √a := by positivity
    have hr2 : (1 / √a) ^ 2 = 1 / a := by rw [div_pow, Real.sq_sqrt ha0.le, one_pow]
    have hK1 := coldK_one_le (a := a) (L := ν⁻¹) ha0.le hL0.le hr0.le
    have hKr : coldK a ν⁻¹ (fun _ => 1) (1 / √a) ≤ 6 / a := by
      have he : expSq (a * ν⁻¹ / 2) (1 / √a) ≤ 3 := by
        unfold expSq
        rw [hr2]
        have h1 : a * ν⁻¹ / 2 * (1 / a) ≤ 1 := by
          have e : a * ν⁻¹ / 2 * (1 / a) = ν⁻¹ / 2 := by field_simp
          rw [e]; linarith
        have := exp_le_exp.mpr h1
        have := Real.exp_one_lt_d9
        linarith
      calc coldK a ν⁻¹ (fun _ => 1) (1 / √a) ≤
            (1 / √a) ^ 2 * ν⁻¹ * expSq (a * ν⁻¹ / 2) (1 / √a) := hK1
        _ ≤ (1 / a) * 2 * 3 := by
            rw [hr2]
            have := expSq_pos (a * ν⁻¹ / 2) (1 / √a)
            gcongr
        _ = 6 / a := by ring
    have hμ := mu_le_of_hypM H
    have hKr0 : 0 ≤ coldK a ν⁻¹ (fun _ => 1) (1 / √a) :=
      coldK_nonneg hL0.le hr0.le fun _ _ => zero_le_one
    have h1 : μ * coldK a ν⁻¹ (fun _ => 1) (1 / √a) ≤ (10 ^ 5 * a ^ 6 / P) * (6 / a) :=
      mul_le_mul hμ hKr hKr0 (by positivity)
    have h2 : (10 ^ 5 * a ^ 6 / P) * (6 / a) = 6 * 10 ^ 5 * a ^ 5 / P := by
      field_simp
    rw [h2] at h1
    have h5 : a ^ 5 ≤ (a + 1) ^ 12 := by
      calc a ^ 5 ≤ (a + 1) ^ 5 := pow_le_pow_left₀ ha0.le (by linarith) 5
        _ ≤ (a + 1) ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h6 : 10 ^ 30 * (a + 1) ^ 12 ≤ P :=
      le_trans (mul_le_mul_of_nonneg_right hD (by positivity)) hPbig
    have h3 : 6 * 10 ^ 5 * a ^ 5 / P ≤ 1 / 2 := by
      rw [div_le_iff₀ hP0]
      have : 0 ≤ (a + 1) ^ 12 := by positivity
      linarith
    linarith
  · -- `a^{-1/2} ≤ 1/2 ≤ ξ₋`
    have hc := innerC0_bounds
    have hZP := H.hcut
    have hMcpos : 0 < Mc := by linarith
    have hZnn : 0 ≤ Mc * log P := mul_nonneg hMcpos.le (Real.log_nonneg hP1)
    have h1 : -(1 / 2) ≤ (-(Mc * log P) - innerC0) / P := by
      rw [le_div_iff₀ hP0]; linarith
    have hs2 : 2 ≤ √a := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith [H.ha])
    have h2 : 1 / √a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hs2
    unfold stripX
    linarith

set_option maxHeartbeats 1000000 in
/-- **Lemma `directv4:lem:cold` (sharp) for a row** (`‖ψ_u‖, ‖ψ_v‖ ≤ N_p`): on `[0, ξ₋]`,
`|Ψ| ≤ (1 + 12eC₀)(2/√(e^{-3/2}a^{-1/2}) + 5G₁)N_p` with `G₁ = Le^{aL/2}E_c(1 + L)·2`. -/
theorem actual_cold_sharp_row (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f')
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0)) {Np : ℝ} (hNp : 0 < Np)
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hℓ : |lam - μ| ≤ C₀ * μ) (hC₀μ : C₀ * μ ≤ 1)
    {K : ℝ} (hMc : 100 ≤ Mc) (hK0 : 0 ≤ K) (hCq : 0 ≤ Cq) (hPbig : thmBD Mc K Cq * (a + 1) ^ 12 ≤ P) :
    ∀ ξ ∈ Icc 0 (stripX P (-(Mc * log P))), |psiT a ν u ξ| ≤
      (1 + 12 * exp 1 * C₀) * (2 * 1 / √(exp (-(3 / 2)) * (1 / √a)) +
        5 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1 * (Cq * P ^ 2 * exp (-(Mc * log P))) *
          (1 + ν⁻¹) * (1 + 1 ^ 2))) * Np := by
  obtain ⟨hEK, hμr, hrX'⟩ := cold_sharp_conditions H hMc hK0 hCq hPbig
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = Np⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; exact inv_pos.mpr hNp
  have hcN : c * Np = 1 := by rw [hcdef]; exact inv_mul_cancel₀ hNp.ne'
  have hu' := integrableOn_scale_sq hu c
  have hv' := integrableOn_scale_sq hv c
  have hu2' : ∫ x in Ioi 0, gw a x * (c * u x) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [integral_scale_sq, one_pow]
    calc c ^ 2 * ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ c ^ 2 * Np ^ 2 :=
          mul_le_mul_of_nonneg_left hu2 (sq_nonneg c)
      _ = (c * Np) ^ 2 := by ring
      _ = 1 := by rw [hcN, one_pow]
  have hv2' : ∫ x in Ioi 0, gw a x * (c * v x) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [integral_scale_sq, one_pow]
    calc c ^ 2 * ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ c ^ 2 * Np ^ 2 :=
          mul_le_mul_of_nonneg_left hv2 (sq_nonneg c)
      _ = (c * Np) ^ 2 := by ring
      _ = 1 := by rw [hcN, one_pow]
  have hmain := actual_cold_sharpM (R.smul c) H zero_le_one hu' hu2' hv' hv2' hC₀ hℓ hC₀μ hEK
    hμr hrX'
  intro ξ hξ
  have h := hmain ξ hξ
  have hps : psiT a ν (fun x => c * u x) ξ = c * psiT a ν u ξ := by unfold psiT; ring
  rw [hps, abs_mul, abs_of_pos hc0] at h
  have hdiv : ∀ x y : ℝ, c * x ≤ c * y → x ≤ y := fun x y hxy => le_of_mul_le_mul_left hxy hc0
  apply hdiv
  refine h.trans (le_of_eq ?_)
  linear_combination (-((1 + 12 * exp 1 * C₀) * (2 * 1 / √(exp (-(3 / 2)) * (1 / √a)) +
        5 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1 * (Cq * P ^ 2 * exp (-(Mc * log P))) *
          (1 + ν⁻¹) * (1 + 1 ^ 2))))) * hcN

/-- `2/√(e^{-3/2}a^{-1/2}) = 2e^{3/4}a^{1/4}`. -/
lemma cold_centre_const {a : ℝ} (ha : 0 < a) :
    2 * 1 / √(exp (-(3 / 2)) * (1 / √a)) = 2 * exp (3 / 4) * a ^ ((1 : ℝ) / 4) := by
  have h1 : √(exp (-(3 / 2))) = exp (-(3 / 4)) := by
    rw [← Real.exp_half]; congr 1; ring
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have h2 : √(√a) = a ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le]
    norm_num
  have h3 : √(1 / √a) = 1 / a ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_div' 1 hsa.le, Real.sqrt_one, h2]
  have ha4 : 0 < a ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos ha _
  rw [Real.sqrt_mul (exp_pos _).le, h1, h3, Real.exp_neg]
  field_simp

/-- The forcing constant of the sharp cold lemma: `5G₁ ≤ 864000C_qP^{L+2-M}`. -/
lemma cold_G_le (H : DirectHypM Mc a ν μ P innerC0 Cq E F f f') (hCq : 0 ≤ Cq) :
    5 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1 * (Cq * P ^ 2 * exp (-(Mc * log P))) *
      (1 + ν⁻¹) * (1 + 1 ^ 2)) ≤ 864000 * Cq * P ^ (ν⁻¹ + 2 - Mc) := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith [H.hν1]
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have he : expSq (a * ν⁻¹ / 2) 1 = exp (a / 2) ^ ν⁻¹ := by
    unfold expSq; rw [← Real.exp_mul]; congr 1; ring
  have hratio : exp (a / 2) / P ≤ 120 := by
    have h := H.hm1.1
    rw [div_le_iff₀ hP0]
    have e : exp (a / 2) * (P * exp (-(a / 2))) = P := by
      rw [mul_comm P, ← mul_assoc, ← exp_add]; simp
    nlinarith [exp_pos (a / 2)]
  have hpow : (exp (a / 2) / P) ^ ν⁻¹ ≤ 14400 := by
    calc (exp (a / 2) / P) ^ ν⁻¹ ≤ 120 ^ ν⁻¹ :=
          Real.rpow_le_rpow (by positivity) hratio (by positivity)
      _ ≤ 120 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hL2
      _ = 14400 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hsplit : exp (a / 2) ^ ν⁻¹ = (exp (a / 2) / P) ^ ν⁻¹ * P ^ ν⁻¹ := by
    rw [Real.div_rpow (by positivity) hP0.le]
    field_simp
  have hPL0 : 0 ≤ P ^ ν⁻¹ := (Real.rpow_pos_of_pos hP0 _).le
  have hE : exp (a / 2) ^ ν⁻¹ ≤ 14400 * P ^ ν⁻¹ := by
    rw [hsplit]; exact mul_le_mul_of_nonneg_right hpow hPL0
  have hrp : P ^ ν⁻¹ * (P ^ 2 * exp (-(Mc * log P))) = P ^ (ν⁻¹ + 2 - Mc) := by
    rw [rpow_two_sub_eq hP0, ← Real.rpow_add hP0]; congr 1; ring
  have hZ0 : 0 ≤ P ^ 2 * exp (-(Mc * log P)) := by positivity
  have hc : 5 * ν⁻¹ * (1 + ν⁻¹) * 2 ≤ 60 := by nlinarith
  have hc0 : 0 ≤ 5 * ν⁻¹ * (1 + ν⁻¹) * 2 := by positivity
  have e1 : 5 * (ν⁻¹ * expSq (a * ν⁻¹ / 2) 1 * (Cq * P ^ 2 * exp (-(Mc * log P))) *
      (1 + ν⁻¹) * (1 + 1 ^ 2)) = (5 * ν⁻¹ * (1 + ν⁻¹) * 2) * Cq * exp (a / 2) ^ ν⁻¹ *
        (P ^ 2 * exp (-(Mc * log P))) := by rw [he]; ring
  rw [e1]
  have k1 : (5 * ν⁻¹ * (1 + ν⁻¹) * 2) * Cq * exp (a / 2) ^ ν⁻¹ ≤ 60 * Cq * (14400 * P ^ ν⁻¹) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hc hCq) hE (by positivity) (by positivity)
  calc (5 * ν⁻¹ * (1 + ν⁻¹) * 2) * Cq * exp (a / 2) ^ ν⁻¹ * (P ^ 2 * exp (-(Mc * log P))) ≤
        60 * Cq * (14400 * P ^ ν⁻¹) * (P ^ 2 * exp (-(Mc * log P))) :=
        mul_le_mul_of_nonneg_right k1 hZ0
    _ = 864000 * Cq * (P ^ ν⁻¹ * (P ^ 2 * exp (-(Mc * log P)))) := by ring
    _ = 864000 * Cq * P ^ (ν⁻¹ + 2 - Mc) := by rw [hrp]

/-- `C₀μ ≤ 1` from `C₀ ≤ K₀(a + 1)^{k₀}`, `μ ≤ 10⁵a⁶/P` and `10⁵K₀(a + 1)^{k₀+6} ≤ P`. -/
lemma cold_C0mu_le {C₀ μ K₀ a P : ℝ} {k₀ : ℕ} (hC₀ : 0 ≤ C₀) (hC₀K : C₀ ≤ K₀ * (a + 1) ^ k₀)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ 10 ^ 5 * a ^ 6 / P) (ha : 0 ≤ a) (hP : 0 < P)
    (hD : 10 ^ 5 * K₀ * (a + 1) ^ (k₀ + 6) ≤ P) : C₀ * μ ≤ 1 := by
  have hK : 0 ≤ K₀ * (a + 1) ^ k₀ := hC₀.trans hC₀K
  have h1 : C₀ * μ ≤ K₀ * (a + 1) ^ k₀ * (10 ^ 5 * a ^ 6 / P) := mul_le_mul hC₀K hμ hμ0 hK
  have h6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ ha (by linarith) 6
  have h2 : K₀ * (a + 1) ^ k₀ * (10 ^ 5 * a ^ 6 / P) ≤
      K₀ * (a + 1) ^ k₀ * (10 ^ 5 * (a + 1) ^ 6 / P) := by
    apply mul_le_mul_of_nonneg_left _ hK
    apply div_le_div_of_nonneg_right _ hP.le
    linarith
  have h3 : K₀ * (a + 1) ^ k₀ * (10 ^ 5 * (a + 1) ^ 6 / P) = 10 ^ 5 * K₀ * (a + 1) ^ (k₀ + 6) / P := by
    rw [pow_add]; ring
  have h4 : 10 ^ 5 * K₀ * (a + 1) ^ (k₀ + 6) / P ≤ 1 := by rw [div_le_one hP]; exact hD
  linarith

end ColdSharp

section ColdFamily

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 2000000 in
/-- **Lemma `directv4:lem:cold` for the constructed family** at every strip width `M ≥ 100`: for
fixed `ν ∈ [1/2, 1)` there is `N_c` such that for every polynomial `N₀(a) = K₀(a + 1)^{k₀}` and all
large `β`, with the true scale `P`, every nonzero Hyp-E row with `|λ - μ| ≤ C₀μ`, `0 ≤ C₀ ≤ N₀(a)`,
satisfies on `[0, ξ₋]`, with `Ψ = hψ_u` (`h = e^{a(L-1)ξ²/2}`, `L = 1/ν`):
`|Ψ| ≤ (1 + 12eC₀)(2e^{3/4}a^{1/4} + N_cP^{L+2-M})‖ψ‖`. -/
theorem directv4_cold_family (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {M : ℝ} (hM : 100 ≤ M) :
    ∃ Nc : ℝ, 0 ≤ Nc ∧ ∀ (K₀ : ℝ) (k₀ : ℕ), ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ P : ℝ, 0 < P ∧
      (∀ x, 0 ≤ x → rowE K K' ν β x ≤ ν * P ^ 2 / 2) ∧
      (∃ ξm, 0 ≤ ξm ∧ rowE K K' ν β ξm = ν * P ^ 2 / 2) ∧
      ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lam : ℝ)
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        HypERow K K' ν β hν1 hν2 ha Pr lam ψ → ψ ≠ 0 →
        ∃ wu wv : ouDomain ha, RowDensities ha ψ wu wv ∧
          ∀ C₀ : ℝ, 0 ≤ C₀ → C₀ ≤ K₀ * ((mZero K K' β ν).2.2.2.1 + 1) ^ k₀ →
            |lam - famMu K K' ν β| ≤ C₀ * famMu K K' ν β →
            ∀ ξ ∈ Icc 0 (1 + (-(M * log P) - innerC0) / P),
              |psiT (mZero K K' β ν).2.2.2.1 ν (rowRe ha wu) ξ| ≤
                (1 + 12 * exp 1 * C₀) * (2 * exp (3 / 4) * (mZero K K' β ν).2.2.2.1 ^ ((1 : ℝ) / 4) +
                  Nc * P ^ (ν⁻¹ + 2 - M)) * ‖ψ‖ := by
  obtain ⟨Cq, hCq, Ksv, hKsv0, -, hS⟩ := thmB_family_setup_unif hF hν1 hν2 hM
  refine ⟨864000 * Cq, by positivity, fun K₀ k₀ => ?_⟩
  obtain ⟨β₀, hS'⟩ := hS (10 ^ 5 * K₀) (k₀ + 6)
  refine ⟨β₀, fun β hβ => ?_⟩
  obtain ⟨P, H, hscale, hPbig, -, -, hD1, hrows⟩ := hS' β hβ
  have hP0 : 0 < P := lt_of_lt_of_le (exp_pos _) H.hPa.1
  refine ⟨P, hP0, fun x hx => (H.hE x hx).2, hscale, fun ha Pr lam ψ hrow hψ => ?_⟩
  obtain ⟨wu, wv, hrep, R, -, hIu, hIv, hu2, hv2, -⟩ := hrows ha Pr lam ψ hrow
  have hNp : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  refine ⟨wu, wv, hrep, fun C₀ hC₀ hC₀K hℓ ξ hξ => ?_⟩
  have hμ0 : 0 ≤ famMu K K' ν β := le_trans (by positivity) H.hμ.1
  have hC₀μ := cold_C0mu_le hC₀ hC₀K hμ0 (mu_le_of_hypM H) ha.le hP0 hD1
  have hmain := actual_cold_sharp_row R H hIu hIv hNp hu2 hv2 hC₀ hℓ hC₀μ hM hKsv0 hCq.le hPbig ξ hξ
  rw [cold_centre_const ha] at hmain
  refine hmain.trans ?_
  have hG := cold_G_le H hCq.le
  have h1 : 0 ≤ 1 + 12 * exp 1 * C₀ := by positivity
  gcongr

end ColdFamily

end ThermoBlowup
