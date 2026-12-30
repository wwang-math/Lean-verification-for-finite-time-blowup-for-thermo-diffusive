/-
Copyright (c) 2026. All rights reserved.

Corollary `directv4:cor:239` for the actual amplitude row, part 3: the three pieces of
`∫_0^∞ mEς²` (Theorem `directv4:thm:B`(a) for the actual row).

* cold `[0, ξ₋]`: `E ≤ E_c` and `ς² ≤ (1 + L)²(ψ_u² + ψ_v²)` give `≤ E_c(1 + L)²·2N²`
  (`burn_cold`);
* strip `[ξ₋, ξ₊]`: `|ς| ≤ Σ̄`, `E ≤ νP²/2`, `m ≤ 3m(1)/2` give `≤ (3m(1)/2)(νP²/2)Σ̄²(ξ₊ - ξ₋)`
  (`burn_strip`);
* hot `[ξ₊, ∞)`: `actual_hot_piece` with `A₊ ≤ Σ̄`, `K_h ≤ k_SS̄ + k_GΣ̄`.

`actual_burning` adds them for the actual row under the hypotheses of `actual_direct_inputs`.
-/
import ThermoBlowup.ActualB25

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup

section Pieces

/-- **The cold piece**: `∫_0^{ξ₋} mEς² ≤ E_c(1 + L)²·2N²`. -/
lemma burn_cold {a L Ec Np ξm : ℝ} {E u v : ℝ → ℝ} (hL : 0 ≤ L) (hEc0 : 0 ≤ Ec)
    (hEcont : ContinuousOn E (Ici 0)) (hucont : ContinuousOn u (Ici 0))
    (hvcont : ContinuousOn v (Ici 0))
    (hE0 : ∀ x ∈ Ioc 0 ξm, 0 ≤ E x) (hE : ∀ x ∈ Ioc 0 ξm, E x ≤ Ec)
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2) :
    IntegrableOn (fun x => gw a x * E x * (-u x + L * v x) ^ 2) (Ioc 0 ξm) ∧
      ∫ x in Ioc 0 ξm, gw a x * E x * (-u x + L * v x) ^ 2 ≤ Ec * (1 + L) ^ 2 * (2 * Np ^ 2) := by
  have hsub : Ioc 0 ξm ⊆ Ioi (0 : ℝ) := fun x hx => hx.1
  have hsubI : Ioc 0 ξm ⊆ Ici (0 : ℝ) := fun x hx => le_of_lt hx.1
  have hgc : Continuous (gw a) := by unfold gw; fun_prop
  have hfc : ContinuousOn (fun x => gw a x * E x * (-u x + L * v x) ^ 2) (Ici 0) :=
    (hgc.continuousOn.mul hEcont).mul ((hucont.neg.add (continuousOn_const.mul hvcont)).pow 2)
  set g : ℝ → ℝ := fun x => Ec * (1 + L) ^ 2 * (gw a x * u x ^ 2 + gw a x * v x ^ 2) with hg
  have hgi : IntegrableOn g (Ioi 0) := (hu.add hv).const_mul _
  have hbound : ∀ x ∈ Ioc 0 ξm, gw a x * E x * (-u x + L * v x) ^ 2 ≤ g x := by
    intro x hx
    have h1 := sigma_sq_le (u := u x) (v := v x) hL
    have hgx := gw_pos a x
    have h2 : E x * (-u x + L * v x) ^ 2 ≤ Ec * ((1 + L) ^ 2 * (u x ^ 2 + v x ^ 2)) :=
      mul_le_mul (hE x hx) h1 (sq_nonneg _) hEc0
    have h3 := mul_le_mul_of_nonneg_left h2 hgx.le
    simp only [hg]
    calc gw a x * E x * (-u x + L * v x) ^ 2 = gw a x * (E x * (-u x + L * v x) ^ 2) := by ring
      _ ≤ gw a x * (Ec * ((1 + L) ^ 2 * (u x ^ 2 + v x ^ 2))) := h3
      _ = _ := by ring
  have hnn : ∀ x ∈ Ioc 0 ξm, 0 ≤ gw a x * E x * (-u x + L * v x) ^ 2 := fun x hx => by
    have := gw_pos a x
    have := hE0 x hx
    positivity
  have hint : IntegrableOn (fun x => gw a x * E x * (-u x + L * v x) ^ 2) (Ioc 0 ξm) := by
    refine (hgi.mono_set hsub).mono' ((hfc.mono hsubI).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn x hx)]
    exact hbound x hx
  refine ⟨hint, ?_⟩
  have h1 : ∫ x in Ioc 0 ξm, gw a x * E x * (-u x + L * v x) ^ 2 ≤ ∫ x in Ioc 0 ξm, g x :=
    setIntegral_mono_on hint (hgi.mono_set hsub) measurableSet_Ioc hbound
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    have := gw_pos a x
    simp only [hg]; positivity
  have h2 : ∫ x in Ioc 0 ξm, g x ≤ ∫ x in Ioi 0, g x :=
    setIntegral_mono_set hgi (Eventually.of_forall hg0)
      (Eventually.of_forall fun x hx => hsub hx)
  have h3 : ∫ x in Ioi 0, g x = Ec * (1 + L) ^ 2 * ((∫ x in Ioi 0, gw a x * u x ^ 2) +
      ∫ x in Ioi 0, gw a x * v x ^ 2) := by
    simp only [hg]
    rw [integral_const_mul, integral_add hu hv]
  have hc0 : 0 ≤ Ec * (1 + L) ^ 2 := by positivity
  have h4 : Ec * (1 + L) ^ 2 * ((∫ x in Ioi 0, gw a x * u x ^ 2) +
      ∫ x in Ioi 0, gw a x * v x ^ 2) ≤ Ec * (1 + L) ^ 2 * (2 * Np ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0
  linarith

/-- **The strip piece**: `∫_{ξ₋}^{ξ₊} mEς² ≤ G·B·Σ̄²(ξ₊ - ξ₋)` when `m ≤ G`, `0 ≤ E ≤ B` and
`|ς| ≤ Σ̄` there. -/
lemma burn_strip {a L G B Sg ξm ξp : ℝ} {E u v : ℝ → ℝ} (hξ : ξm ≤ ξp) (hξm : 0 ≤ ξm)
    (hEcont : ContinuousOn E (Ici 0)) (hucont : ContinuousOn u (Ici 0))
    (hvcont : ContinuousOn v (Ici 0)) (hB : 0 ≤ B)
    (hE0 : ∀ x ∈ Icc ξm ξp, 0 ≤ E x) (hE : ∀ x ∈ Icc ξm ξp, E x ≤ B)
    (hG : ∀ x ∈ Icc ξm ξp, gw a x ≤ G) (hS : ∀ x ∈ Icc ξm ξp, |-u x + L * v x| ≤ Sg) :
    IntegrableOn (fun x => gw a x * E x * (-u x + L * v x) ^ 2) (Ioc ξm ξp) ∧
      ∫ x in Ioc ξm ξp, gw a x * E x * (-u x + L * v x) ^ 2 ≤ G * B * Sg ^ 2 * (ξp - ξm) := by
  have hsubI : Icc ξm ξp ⊆ Ici (0 : ℝ) := fun x hx => le_trans hξm hx.1
  have hgc : Continuous (gw a) := by unfold gw; fun_prop
  have hfc : ContinuousOn (fun x => gw a x * E x * (-u x + L * v x) ^ 2) (Icc ξm ξp) :=
    ((hgc.continuousOn.mul hEcont).mul ((hucont.neg.add (continuousOn_const.mul hvcont)).pow 2)).mono
      hsubI
  have hintI : IntegrableOn (fun x => gw a x * E x * (-u x + L * v x) ^ 2) (Icc ξm ξp) :=
    hfc.integrableOn_compact isCompact_Icc
  have hint := hintI.mono_set Ioc_subset_Icc_self
  refine ⟨hint, ?_⟩
  have hbound : ∀ x ∈ Ioc ξm ξp, gw a x * E x * (-u x + L * v x) ^ 2 ≤ G * B * Sg ^ 2 := by
    intro x hx
    have hx' : x ∈ Icc ξm ξp := Ioc_subset_Icc_self hx
    have hgx := gw_pos a x
    have hS2 : (-u x + L * v x) ^ 2 ≤ Sg ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hS x hx') 2
    have h1 : gw a x * E x ≤ G * B := mul_le_mul (hG x hx') (hE x hx') (hE0 x hx')
      (le_trans hgx.le (hG x hx'))
    exact mul_le_mul h1 hS2 (sq_nonneg _) (mul_nonneg (le_trans hgx.le (hG x hx')) hB)
  have h1 := setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioc hbound
  have h2 : ∫ x in Ioc ξm ξp, G * B * Sg ^ 2 = G * B * Sg ^ 2 * (ξp - ξm) := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hξ, smul_eq_mul]
    ring
  linarith

/-- **The splitting** `∫_0^∞ = ∫_0^{ξ₋} + ∫_{ξ₋}^{ξ₊} + ∫_{ξ₊}^∞`. -/
lemma burn_split {g : ℝ → ℝ} {ξm ξp : ℝ} (hξm : 0 ≤ ξm) (hξ : ξm ≤ ξp)
    (h1 : IntegrableOn g (Ioc 0 ξm)) (h2 : IntegrableOn g (Ioc ξm ξp))
    (h3 : IntegrableOn g (Ioi ξp)) :
    IntegrableOn g (Ioi 0) ∧
      ∫ x in Ioi 0, g x =
        (∫ x in Ioc 0 ξm, g x) + (∫ x in Ioc ξm ξp, g x) + ∫ x in Ioi ξp, g x := by
  have e1 : Ioc ξm ξp ∪ Ioi ξp = Ioi ξm := Ioc_union_Ioi_eq_Ioi hξ
  have e2 : Ioc 0 ξm ∪ Ioi ξm = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hξm
  have d1 : Disjoint (Ioc ξm ξp) (Ioi ξp) :=
    Set.disjoint_left.mpr fun x hx hx' => absurd hx.2 (not_le.mpr hx')
  have d2 : Disjoint (Ioc 0 ξm) (Ioi ξm) :=
    Set.disjoint_left.mpr fun x hx hx' => absurd hx.2 (not_le.mpr hx')
  have i1 : IntegrableOn g (Ioi ξm) := by rw [← e1]; exact h2.union h3
  have i2 : IntegrableOn g (Ioi 0) := by rw [← e2]; exact h1.union i1
  refine ⟨i2, ?_⟩
  rw [← e2, setIntegral_union d2 measurableSet_Ioi h1 i1, ← e1,
    setIntegral_union d1 measurableSet_Ioi h2 h3]
  ring

end Pieces


section Burning

variable {a ν lam μ P Cq : ℝ} {E F f f' u u' v v' : ℝ → ℝ}

/-- `(A₊² + K_h²P) ≤ Σ̄² + K̄²P` from `0 ≤ A₊ ≤ Σ̄`, `0 ≤ K_h ≤ K̄`. -/
lemma hot_factor_mono {Ap Sg Kh Kb P : ℝ} (hAp : 0 ≤ Ap) (hApS : Ap ≤ Sg) (hKh : 0 ≤ Kh)
    (hKb : Kh ≤ Kb) (hP : 0 ≤ P) : Ap ^ 2 + Kh ^ 2 * P ≤ Sg ^ 2 + Kb ^ 2 * P := by
  have h1 : Ap ^ 2 ≤ Sg ^ 2 := pow_le_pow_left₀ hAp hApS 2
  have h2 : Kh ^ 2 ≤ Kb ^ 2 := pow_le_pow_left₀ hKh hKb 2
  have h3 := mul_le_mul_of_nonneg_right h2 hP
  linarith

/-- **Theorem `directv4:thm:B`(a) for the actual row, explicit form**: under the hypotheses of
`actual_direct_inputs` (and `40a ≤ P`),
`∫_0^∞ mEς² ≤ E_c(1 + L)²·2N² + (3m(1)/2)(νP²/2)Σ̄²(2Z/P) + c_hN₀(Σ̄² + (k_SS̄ + k_GΣ̄)²P)`. -/
theorem actual_burning (R : RowODE a ν lam μ E F u u' v v')
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') (G : RowGrowth a ν u u' v v') {Np : ℝ}
    (hNp : 0 ≤ Np)
    (hu : IntegrableOn (fun x => gw a x * u x ^ 2) (Ioi 0))
    (hu2 : ∫ x in Ioi 0, gw a x * u x ^ 2 ≤ Np ^ 2)
    (hv : IntegrableOn (fun x => gw a x * v x ^ 2) (Ioi 0))
    (hv2 : ∫ x in Ioi 0, gw a x * v x ^ 2 ≤ Np ^ 2)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (Z Rt : ℝ) (ς ς' r : ℝ → ℝ), 20 ≤ Z →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς (ς' η) η) →
      (∀ η ∈ Icc (-Z) Z, HasDerivAt ς' (stripQ η * ς η + r η) η) →
      (∀ η ∈ Icc (-Z) Z, |r η| ≤ Rt) →
      ∀ η ∈ Icc (-Z) Z,
        |ς η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1 η| ≤
            K * (1 + η ^ 2) * (Rt + |ς Z| + |ς' Z|) ∧
        |ς' η - (ς 20 * fundY2' 20 - ς' 20 * fundY2 20) * fundY1' η| ≤
            K * (1 + |η|) * (Rt + |ς Z| + |ς' Z|))
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hℓ : |lam - μ| ≤ C₀ * μ) (hC₀μ : C₀ * μ ≤ 1)
    (hlam : |lam| ≤ a / 16) (hμ1 : μ ≤ 1)
    (hcond : ν⁻¹ / 16 + ν⁻¹ * μ / a ≤ (ν⁻¹ - 1) * (a / 2 - 1))
    (hcond2 : |ν⁻¹ - 2| ≤ a * (ν⁻¹ - 1))
    (hcond3 : ν⁻¹ ≤ a ^ 2 * (ν⁻¹ - 1))
    (hcond4 : 20 + 5 * |ν⁻¹ - 2| * a ≤ a ^ 2 * (ν⁻¹ - 1) / 8)
    (hfsmall : 23 * exp (-((100 * log P - 20) / 50)) ≤ 1 / 2)
    (hc : 2 * (100 * log P) * (Cq * a ^ 6 / P * (1 + 100 * log P) *
      (1 / 2 + (6 + |innerC0| + 100 * log P) + Cq * a ^ 6 / P * (1 + 100 * log P))) ≤ 1 / 16)
    (hCV : (Cplus + 2 * (6 + |innerC0|) * exp (-innerC0)) * exp (-(100 * log P / √2)) ≤ 1 / 16)
    (has : a * clSt P ≤ 1 / 6) (hP5 : 5 * a ^ 2 ≤ 12 * P ^ 2) (hPa : 80 * a ≤ 3 * P)
    (hα₁ : clα₁ a ν P ≤ 1 / 4)
    (hθ : 36 * clKap P K * clα₂ a ν P Cq + 17 * clKap P K * clα₃ P + clα₄ P K ≤ 1 / 2)
    (hα23 : 4 * clα₂ a ν P Cq + 2 * clα₃ P ≤ 1)
    (hθv : clCsg a ν P * clC2 a ν P K lam + clThv a ν P lam ≤ 1 / 2)
    (hP40 : 40 * a ≤ P) :
    IntegrableOn (fun x => gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2) (Ioi 0) ∧
      ∫ x in Ioi 0, gw a x * E x * (-u x + ν⁻¹ * v x) ^ 2 ≤
        Cq * P ^ 2 * exp (-(100 * log P)) * (1 + ν⁻¹) ^ 2 * (2 * Np ^ 2) +
        3 / 2 * gw a 1 * (ν * P ^ 2 / 2) * clSgB a ν P Cq lam μ C₀ Np K ^ 2 *
          (200 * log P / P) +
        (3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν) * (240 * a ^ 2 * (1 + clM10) + 2) *
          (clSgB a ν P Cq lam μ C₀ Np K ^ 2 +
            (clKhS a ν P * clSvB a ν P Cq lam μ C₀ Np K +
              clKhG a ν P * clSgB a ν P Cq lam μ C₀ Np K) ^ 2 * P) := by
  have hν0 : 0 < ν := by linarith [H.hν1]
  have ha0 : 0 < a := by linarith [H.ha]
  have hL0 : 0 < ν⁻¹ := inv_pos.mpr hν0
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  obtain ⟨hm0, hmp⟩ := xi_minus_facts H
  obtain ⟨hξ1, hξ2, hηξ⟩ := xi_plus_facts H
  obtain ⟨hDI1, hDI2, -⟩ := actual_direct_inputs R H G hNp hu hu2 hv hv2 hK0 hK hC₀ hℓ hC₀μ
    hlam hμ1 hcond hcond2 hcond3 hcond4 hfsmall hc hCV has hP5 hPa hα₁ hθ hα23 hθv
  set SvB := clSvB a ν P Cq lam μ C₀ Np K with hSvBdef
  set SgB := clSgB a ν P Cq lam μ C₀ Np K with hSgBdef
  have hSgB1 : ∀ η ∈ Icc (-(100 * log P)) (100 * log P), |stripS ν u v P η| ≤ SgB := fun η hη =>
    le_trans (by linarith [abs_nonneg (stripS' ν u' v' P η)]) (hDI2 η hη)
  have hSvB0 : 0 ≤ SvB := by
    have h := hDI1 (stripX P (-(100 * log P))) le_rfl
    have h1 : 0 < 1 + (stripX P (-(100 * log P))) := by linarith
    by_contra hneg
    push_neg at hneg
    have : SvB * (1 + (stripX P (-(100 * log P)))) < 0 := mul_neg_of_neg_of_pos hneg h1
    linarith [abs_nonneg (v (stripX P (-(100 * log P))))]
  have hZ : (100 * log P) ∈ Icc (-(100 * log P)) (100 * log P) := by
    have := one_le_log_of_large hPl
    exact ⟨by linarith, le_rfl⟩
  have hSgB0 : 0 ≤ SgB := le_trans (abs_nonneg _) (hSgB1 _ hZ)
  have hςs := strip_sigma_xi H hSgB1
  -- the cold piece
  have hEc0 : 0 ≤ Cq * P ^ 2 * exp (-(100 * log P)) := by
    have := H.hH4 0 ⟨le_rfl, hm0⟩
    have := (H.hE 0 le_rfl).1
    linarith
  obtain ⟨i1, b1⟩ := burn_cold (L := ν⁻¹) (Np := Np) (ξm := (stripX P (-(100 * log P)))) hL0.le hEc0 H.hEc R.cu R.cv
    (fun x hx => (H.hE x hx.1.le).1) (fun x hx => H.hH4 x ⟨hx.1.le, hx.2⟩) hu hu2 hv hv2
  -- the strip piece
  obtain ⟨i2, b2⟩ := burn_strip (a := a) (L := ν⁻¹) (G := 3 / 2 * gw a 1) (B := ν * P ^ 2 / 2)
    (Sg := SgB) hmp hm0 H.hEc R.cu R.cv (by positivity)
    (fun x hx => (H.hE x (le_trans hm0 hx.1)).1) (fun x hx => (H.hE x (le_trans hm0 hx.1)).2)
    (fun x hx => (strip_gw_bounds H has hx).2) hςs
  have hlen : (stripX P (100 * log P)) - (stripX P (-(100 * log P))) = 200 * log P / P := by
    unfold stripX; field_simp; ring
  rw [hlen] at b2
  -- the hot piece
  have hS : ∀ t ≥ (stripX P (100 * log P)), |v t| ≤ SvB * (1 + t) := fun t ht => hDI1 t (le_trans hmp ht)
  obtain ⟨i3, b3⟩ := actual_hot_piece R H G hSvB0 hS rfl rfl hlam hμ1 hcond hcond2 hcond3 hcond4
    hfsmall hPa hP40
  have hApS : |-u (stripX P (100 * log P)) + ν⁻¹ * v (stripX P (100 * log P))| ≤ SgB := hςs (stripX P (100 * log P)) ⟨hmp, le_rfl⟩
  have hKh := Kh_le (S := SvB) (Sg := SgB) (Ap := |-u (stripX P (100 * log P)) + ν⁻¹ * v (stripX P (100 * log P))|) ha0 H.hν1 H.hν2 hP0
    hSvB0 hApS (Φ := (|-u (stripX P (100 * log P)) + ν⁻¹ * v (stripX P (100 * log P))| + 18 * ν⁻¹ * SvB) *
      (575 * ν * P * exp (-((100 * log P - 20) / 50))) +
      (|-u (stripX P (100 * log P)) + ν⁻¹ * v (stripX P (100 * log P))| + 6 * ν⁻¹ * SvB) * exp (-(P / 50)) / (2 * a)) (by
        simp only [clRho, clTau])
  have hKh0 : 0 ≤ 4 / (1 / 400 * P ^ 2) * ((3 * ν⁻¹ * (ν⁻¹ - 1) / 16 + ν⁻¹ * 3) * a ^ 2 * SvB +
      ν⁻¹ * (ν⁻¹ - 1) * a * ((|-u (stripX P (100 * log P)) + ν⁻¹ * v (stripX P (100 * log P))| + 18 * ν⁻¹ * SvB) *
        (575 * ν * P * exp (-((100 * log P - 20) / 50))) +
        (|-u (stripX P (100 * log P)) + ν⁻¹ * v (stripX P (100 * log P))| + 6 * ν⁻¹ * SvB) * exp (-(P / 50)) / (2 * a))) := by
    have hL1 : 1 ≤ ν⁻¹ := by rw [le_inv_comm₀ one_pos hν0, inv_one]; linarith [H.hν2]
    have : 0 ≤ ν⁻¹ - 1 := by linarith
    positivity
  have hfac := hot_factor_mono (abs_nonneg _) hApS hKh0 hKh hP0.le
  have hc0 : 0 ≤ (3 * ν / 2 * (20 + 2 * 3 ^ 10 + 1) + ν) * (240 * a ^ 2 * (1 + clM10) + 2) := by
    have := clM10_nonneg
    positivity
  have b3' := b3.trans (mul_le_mul_of_nonneg_left hfac hc0)
  -- the splitting
  obtain ⟨hint, hsplit⟩ := burn_split hm0 hmp i1 i2 i3
  refine ⟨hint, ?_⟩
  rw [hsplit]
  linarith

end Burning

end ThermoBlowup
