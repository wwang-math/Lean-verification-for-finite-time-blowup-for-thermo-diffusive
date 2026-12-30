/-
Copyright (c) 2026. All rights reserved.
-/
import ThermoBlowup.AmpPointwise
import ThermoBlowup.GeomVariation

/-!
# Lemma `uc8:pairings` for the constructed family: the drift pairings

* `ouRep_im_zero`, `norm_ouRep_eq`: a real density has a real continuous representative.
* `inner_real_le`: `|⟨w, g⟩| ≤ ∫_0^∞ D` whenever `m|ŵ|‖g‖ ≤ D` on `(0, ∞)`.
* `P_big_of_hyp`, `cut_weights`: the weights at the cold cut `x_c = x(−100 log P)`:
  `0 < x_c ≤ 1`, `Pm(x_c) ≤ 360a²`, `m_ν(x_c) ≤ 8·10⁵(120a²)²μ`, `μ ≤ 3·10¹³a⁸m_ν(x_c)`.
* `ext_moment`: `∫_{x_c}^∞(1 + x)^k e^{−bx²/2} ≤ 2e^{−bx_c²/2}M_k` for `b ≥ 1`, `0 ≤ x_c ≤ 1`.
* `piecewise_integral`: integral of a function constant on `(0, X]`.
* `amp_T9_core`: the amplitude-row pairing `|ψ_amp(g)| ≤ 10¹⁴(1 + M₅)K_d(a + 1)²⁶²μPG` for a
  field `g` satisfying the three inequalities of `(uc8:T9)` with `C_GΔ` replaced by `G`.
-/

open MeasureTheory Set Real Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace ThermoBlowup

/-! ### Real densities -/

section RealDensity

variable {a : ℝ}

/-- A real density (`w̄ = w`) has a real continuous representative on `[0, ∞)`. -/
lemma ouRep_im_zero (ha : 0 < a) {w : Lp ℂ 2 (ouMeasure a)} (hw : w ∈ formDomain ha)
    (hwr : star w = w) {x : ℝ} (hx : 0 ≤ x) : (ouRep ha w x).im = 0 := by
  have h := ouRep_star ha hw hx
  rw [hwr] at h
  have h2 := congrArg Complex.im h
  rw [Complex.conj_im] at h2
  linarith

lemma norm_ouRep_eq (ha : 0 < a) {w : Lp ℂ 2 (ouMeasure a)} (hw : w ∈ formDomain ha)
    (hwr : star w = w) {x : ℝ} (hx : 0 ≤ x) : ‖ouRep ha w x‖ = |(ouRep ha w x).re| := by
  have him := ouRep_im_zero ha hw hwr hx
  have e : ouRep ha w x = ((ouRep ha w x).re : ℂ) := Complex.ext (by simp) (by simp [him])
  conv_lhs => rw [e]
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- **Pairing with a real density**: `|⟨w, g⟩| ≤ ∫_0^∞ D` whenever `m|Re ŵ|‖g‖ ≤ D` on `(0, ∞)`
for a representative `g` of the field and an integrable `D`. -/
lemma inner_real_le (ha : 0 < a) {w : Lp ℂ 2 (ouMeasure a)} (hw : w ∈ formDomain ha)
    (hwr : star w = w) {g : Lp ℂ 2 (ouMeasure a)} {gf : ℝ → ℂ}
    (hg : (g : ℝ → ℂ) =ᵐ[ouMeasure a] gf) {D : ℝ → ℝ} (hD : IntegrableOn D (Ioi 0))
    (hle : ∀ x, 0 < x → gw a x * (|(ouRep ha w x).re| * ‖gf x‖) ≤ D x) :
    ‖inner ℂ w g‖ ≤ ∫ x in Ioi 0, D x := by
  rw [MeasureTheory.L2.inner_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_ouMeasure]
  have hae := (ouRep_spec ha hw).2.1
  have h1 : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), (w : ℝ → ℂ) x = ouRep ha w x :=
    (ouMeasure_ac a).ae_le hae
  have h2 : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), (g : ℝ → ℂ) x = gf x :=
    (ouMeasure_ac a).ae_le hg
  have h3 : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), x ∈ Ioi (0 : ℝ) :=
    ae_restrict_mem measurableSet_Ioi
  refine integral_mono_of_nonneg
    (ae_of_all _ fun x => smul_nonneg (ouW_pos a x).le (norm_nonneg _)) hD ?_
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  have hx0 : (0 : ℝ) < x := hx3
  have hgw : ouW a x = gw a x := by rw [ouW_eq_exp]; rfl
  rw [hx1, hx2, smul_eq_mul, RCLike.inner_apply, norm_mul, RCLike.norm_conj,
    norm_ouRep_eq ha hw hwr hx0.le, hgw]
  calc _ = gw a x * (|(ouRep ha w x).re| * ‖gf x‖) := by ring
    _ ≤ D x := hle x hx0

end RealDensity

/-! ### Weights at the cold cut -/

/-- `101(a + 1)² ≤ P` under `DirectHyp` (`P ≥ e^{a/3}`, `a ≥ 400`). -/
lemma P_big_of_hyp {a ν μ P c₀ Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHyp a ν μ P c₀ Cq E F f f') : 101 * (a + 1) ^ 2 ≤ P := by
  have ha := H.ha
  have hs : 1 + a / 18 ≤ exp (a / 18) := by linarith [Real.add_one_le_exp (a / 18)]
  have he : exp (a / 3) = exp (a / 18) ^ 6 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨s, hsdef⟩ : ∃ s, s = 1 + a / 18 := ⟨_, rfl⟩
  rw [← hsdef] at hs
  have hs23 : 23 ≤ s := by rw [hsdef]; linarith
  have h1 : (a + 1) ^ 2 ≤ 324 * s ^ 2 := by
    have h18 : a + 1 ≤ 18 * s := by rw [hsdef]; linarith
    have h0 : 0 ≤ a + 1 := by linarith
    have := pow_le_pow_left₀ h0 h18 2
    nlinarith
  have h2 : 32724 * s ^ 2 ≤ s ^ 6 := by
    have hs2 : 529 ≤ s ^ 2 := by nlinarith
    have hs4 : 32724 ≤ s ^ 4 := by
      have e : s ^ 4 = s ^ 2 * s ^ 2 := by ring
      rw [e]; nlinarith
    have e : s ^ 6 = s ^ 4 * s ^ 2 := by ring
    rw [e]
    have : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith
  have h3 : s ^ 6 ≤ exp (a / 18) ^ 6 := pow_le_pow_left₀ (by linarith) hs 6
  calc 101 * (a + 1) ^ 2 ≤ 101 * (324 * s ^ 2) := by linarith
    _ ≤ s ^ 6 := by linarith
    _ ≤ exp (a / 18) ^ 6 := h3
    _ = exp (a / 3) := he.symm
    _ ≤ P := H.hPa.1

/-- `m/h = m_ν`: `e^{−ax²/2}/e^{a(ν⁻¹−1)x²/2} = e^{−(a/ν)x²/2}`. -/
lemma gw_div_hRat (a ν x : ℝ) : gw a x / hRat a ν x = gw (a / ν) x := by
  unfold gw hRat expSq
  rw [← Real.exp_sub]
  congr 1
  rw [div_eq_mul_inv]
  ring

/-- **The weights at the cold cut** `x_c = x(−100 log P)` under `DirectHyp`:
`0 < x_c ≤ 1`, `Pm(x_c) ≤ 360a²`, `m_ν(x_c) ≤ 8·10⁵(120a²)²μ` and `μ ≤ 3·10¹³a⁸m_ν(x_c)`. -/
lemma cut_weights {a ν μ P Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') :
    0 < stripX P (-(100 * log P)) ∧ stripX P (-(100 * log P)) ≤ 1 ∧
    P * gw a (stripX P (-(100 * log P))) ≤ 360 * a ^ 2 ∧
    gw (a / ν) (stripX P (-(100 * log P))) ≤ 8 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * μ ∧
    μ ≤ 3 * 10 ^ 13 * a ^ 8 * gw (a / ν) (stripX P (-(100 * log P))) := by
  have hbig := P_big_of_hyp H
  obtain ⟨hxc0, hxc1, hxh1, -, -, hstrip⟩ := strip_facts H hbig
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have ha1 : 1 ≤ a := by linarith [H.ha]
  have ha0 : 0 ≤ a := by linarith
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hc := innerC0_bounds
  have hlogP : log P ≤ a := (Real.log_le_iff_le_exp hP0).2 H.hPa.2
  have hl1 := one_le_log_of_large hPl
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  refine ⟨hxc0, hxc1, ?_, ?_, ?_⟩
  · have hm := (hstrip _ ⟨le_rfl, le_trans hxc1 hxh1⟩).1
    rw [le_div_iff₀ hP0] at hm
    linarith
  · -- `x_c = 1 − δ` with `aδ ≤ 1`
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = (100 * log P + innerC0) / P := ⟨_, rfl⟩
    have hxcd : stripX P (-(100 * log P)) = 1 - δ := by unfold stripX; rw [hδ]; ring
    have hδ0 : 0 ≤ δ := by rw [hδ]; exact div_nonneg (by linarith [hc.1]) hP0.le
    have haδ : a * δ ≤ 1 := by
      rw [hδ, ← mul_div_assoc, div_le_one hP0]
      have : a * (100 * log P + innerC0) ≤ a * (100 * a + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [hc.2]) ha0
      nlinarith
    rw [hxcd]
    have hx2 : 1 - 2 * δ ≤ (1 - δ) ^ 2 := by nlinarith [sq_nonneg δ]
    have hL2 : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith [H.hν1]
    have hexp : gw (a / ν) (1 - δ) ≤ exp 2 * exp (-(a / ν / 2)) := by
      unfold gw
      rw [← exp_add]
      apply exp_le_exp.mpr
      have h1 : a / ν * (1 - 2 * δ) ≤ a / ν * (1 - δ) ^ 2 :=
        mul_le_mul_of_nonneg_left hx2 (by positivity)
      have h2 : a / ν * δ ≤ 2 := by
        have e : a / ν * δ = (1 / ν) * (a * δ) := by ring
        rw [e]
        have := mul_le_mul hL2 haδ (mul_nonneg ha0 hδ0) (by norm_num : (0 : ℝ) ≤ 2)
        linarith
      have e : -(a / ν * (1 - δ) ^ 2) / 2 = -(a / ν * (1 - δ) ^ 2 / 2) := by ring
      nlinarith
    have hng := natural_gauss_le ha1 H.hν1 H.hν2.le hP0 H.hμ.1 H.hm1.2
    have he2 : exp 2 ≤ 8 := by
      have h := Real.exp_one_lt_d9
      have e : exp 2 = exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [e]
      have : exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 := pow_le_pow_left₀ (exp_pos 1).le h.le 2
      nlinarith
    calc gw (a / ν) (1 - δ) ≤ exp 2 * exp (-(a / ν / 2)) := hexp
      _ ≤ 8 * (10 ^ 5 * (120 * a ^ 2) ^ 2 * μ) :=
          mul_le_mul he2 hng (exp_pos _).le (by norm_num)
      _ = 8 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * μ := by ring
  · -- `μe^{a/(2ν)} ≤ 2.4·10¹³a⁸` and `m_ν(x_c) ≥ m_ν(1) = e^{−a/(2ν)}`
    have hcr := cold_ratio_le ha1 H.hν1 H.hν2.le hP0 H.hμ.2 H.hm1.1 H.hm1.2 hμ0
    have hea : exp (a / 2) ≤ 120 * P := by
      have e : P * exp (-(a / 2)) * exp (a / 2) = P := by rw [mul_assoc, ← exp_add]; simp
      have := mul_le_mul_of_nonneg_right H.hm1.1 (exp_pos (a / 2)).le
      rw [e] at this; linarith
    have hsplit : exp (a / ν / 2) * P = P * exp (a * (1 / ν - 1) / 2) * exp (a / 2) := by
      rw [mul_assoc, ← exp_add]
      have : a * (1 / ν - 1) / 2 + a / 2 = a / ν / 2 := by field_simp; ring
      rw [this]; ring
    have hμe : μ * exp (a / ν / 2) ≤ 2.4 * 10 ^ 13 * a ^ 8 := by
      have h1 : μ * exp (a / ν / 2) * P ≤ 2 * 10 ^ 11 * a ^ 8 * (120 * P) := by
        rw [mul_assoc, hsplit]
        have e : μ * (P * exp (a * (1 / ν - 1) / 2) * exp (a / 2)) =
            μ * P * exp (a * (1 / ν - 1) / 2) * exp (a / 2) := by ring
        rw [e]
        exact mul_le_mul hcr hea (exp_pos _).le (by positivity)
      have e : 2 * 10 ^ 11 * a ^ 8 * (120 * P) = 2.4 * 10 ^ 13 * a ^ 8 * P := by ring
      rw [e] at h1
      exact le_of_mul_le_mul_right h1 hP0
    have hg1 : gw (a / ν) 1 ≤ gw (a / ν) (stripX P (-(100 * log P))) :=
      gw_anti_x (by positivity) hxc0.le hxc1
    have hg1e : gw (a / ν) 1 = exp (-(a / ν / 2)) := by unfold gw; congr 1; ring
    rw [hg1e] at hg1
    have hμ' : μ = μ * exp (a / ν / 2) * exp (-(a / ν / 2)) := by
      rw [mul_assoc, ← exp_add]; simp
    rw [hμ']
    calc μ * exp (a / ν / 2) * exp (-(a / ν / 2)) ≤
        2.4 * 10 ^ 13 * a ^ 8 * gw (a / ν) (stripX P (-(100 * log P))) :=
          mul_le_mul hμe hg1 (exp_pos _).le (by positivity)
      _ ≤ 3 * 10 ^ 13 * a ^ 8 * gw (a / ν) (stripX P (-(100 * log P))) := by
          have := gw_pos (a / ν) (stripX P (-(100 * log P)))
          have : 0 ≤ a ^ 8 := by positivity
          nlinarith

/-- **Exterior Gaussian moments**: for `b ≥ 1` and `0 ≤ X ≤ 1`,
`∫_X^∞(1 + x)^k e^{−bx²/2} ≤ 2e^{−bX²/2}∫_0^∞(1 + x)^k e^{−x²/2}`. -/
lemma ext_moment {b X : ℝ} (hb : 1 ≤ b) (hX : 0 ≤ X) (hX1 : X ≤ 1) (k : ℕ) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ k * gw b x) (Ioi X) ∧
    ∫ x in Ioi X, (1 + x) ^ k * gw b x ≤
      2 * gw b X * ∫ x in Ioi (0 : ℝ), (1 + x) ^ k * gw 1 x := by
  have hI1 : IntegrableOn (fun x : ℝ => (1 + x) ^ k * gw 1 x) (Ioi 0) := by
    have h := integrableOn_poly_gw' (r := (k : ℝ)) (b := 1) (by positivity) (by norm_num)
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only
    rw [Real.rpow_natCast]
  have hsub : Ioi X ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hX
  have hIb : IntegrableOn (fun x : ℝ => (1 + x) ^ k * gw b x) (Ioi X) := by
    have h := integrableOn_poly_gw' (r := (k : ℝ)) (b := b) (by positivity) (by linarith)
    refine (h.mono_set hsub).congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only
    rw [Real.rpow_natCast]
  refine ⟨hIb, ?_⟩
  have hc : exp (-((b - 1) * X ^ 2) / 2) ≤ 2 * gw b X := by
    have e : exp (-((b - 1) * X ^ 2) / 2) = gw b X * exp (X ^ 2 / 2) := by
      unfold gw; rw [← exp_add]; congr 1; ring
    rw [e]
    have hX2 : X ^ 2 / 2 ≤ 1 / 2 := by
      have : X ^ 2 ≤ 1 := by nlinarith
      linarith
    have h12 : exp (X ^ 2 / 2) ≤ 2 := by
      have := exp_le_exp.mpr hX2
      have h2 : exp (1 / 2 : ℝ) ≤ 2 := by
        have := Real.exp_one_lt_d9
        have e : exp (1 : ℝ) = exp (1 / 2) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [exp_pos (1 / 2 : ℝ)]
      linarith
    have := gw_pos b X
    nlinarith
  have hmono : ∫ x in Ioi X, (1 + x) ^ k * gw b x ≤
      ∫ x in Ioi X, exp (-((b - 1) * X ^ 2) / 2) * ((1 + x) ^ k * gw 1 x) := by
    apply setIntegral_mono_on hIb ((hI1.mono_set hsub).const_mul _) measurableSet_Ioi
    intro x hx
    have hxX : X ≤ x := le_of_lt hx
    have h1 := gw_tail_le hb hX hxX
    have hp : 0 ≤ (1 + x) ^ k := pow_nonneg (by linarith) k
    calc (1 + x) ^ k * gw b x ≤ (1 + x) ^ k * (exp (-((b - 1) * X ^ 2) / 2) * gw 1 x) :=
          mul_le_mul_of_nonneg_left h1 hp
      _ = exp (-((b - 1) * X ^ 2) / 2) * ((1 + x) ^ k * gw 1 x) := by ring
  rw [integral_const_mul] at hmono
  have hsub_int : ∫ x in Ioi X, (1 + x) ^ k * gw 1 x ≤ ∫ x in Ioi (0 : ℝ), (1 + x) ^ k * gw 1 x := by
    apply setIntegral_mono_set hI1
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
      have : 0 < 1 + x := by linarith [mem_Ioi.mp hx]
      exact mul_nonneg (pow_nonneg this.le k) (gw_pos 1 x).le
    · exact Eventually.of_forall (fun x hx => hsub hx)
  have hM0 : 0 ≤ ∫ x in Ioi X, (1 + x) ^ k * gw 1 x :=
    setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) k) (gw_pos 1 x).le
  calc ∫ x in Ioi X, (1 + x) ^ k * gw b x
      ≤ exp (-((b - 1) * X ^ 2) / 2) * ∫ x in Ioi X, (1 + x) ^ k * gw 1 x := hmono
    _ ≤ 2 * gw b X * ∫ x in Ioi (0 : ℝ), (1 + x) ^ k * gw 1 x :=
        mul_le_mul hc hsub_int hM0 (by have := gw_pos b X; positivity)

/-- **Integral of a function constant on `(0, X]`**. -/
lemma piecewise_integral {X c : ℝ} {T : ℝ → ℝ} (hX : 0 ≤ X) (hT : IntegrableOn T (Ioi X)) :
    IntegrableOn (fun x => if x ≤ X then c else T x) (Ioi 0) ∧
    ∫ x in Ioi 0, (if x ≤ X then c else T x) = c * X + ∫ x in Ioi X, T x := by
  have hU : Ioc 0 X ∪ Ioi X = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hX
  have h1 : IntegrableOn (fun x => if x ≤ X then c else T x) (Ioc 0 X) := by
    have hc : IntegrableOn (fun _ : ℝ => c) (Ioc 0 X) := by
      refine integrableOn_const ?_
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    exact hc.congr_fun (fun x hx => (if_pos hx.2).symm) measurableSet_Ioc
  have h2 : IntegrableOn (fun x => if x ≤ X then c else T x) (Ioi X) :=
    hT.congr_fun (fun x hx => (if_neg (not_le.2 hx)).symm) measurableSet_Ioi
  refine ⟨hU ▸ h1.union h2, ?_⟩
  rw [← hU, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2]
  congr 1
  · rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx => if_pos hx.2), integral_const,
      measureReal_restrict_apply_univ, Real.volume_real_Ioc, smul_eq_mul]
    rw [max_eq_left (by linarith)]; ring
  · exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => if_neg (not_le.2 hx))

/-! ### The amplitude row against a `(T9)` field -/

/-- Pointwise cold bound for the amplitude fuel density: `m|ψ_u||g_u| ≤ GμP(B₁/m_ν(X) + 2B₅)`. -/
lemma amp_cold_u_pt {m mν mνX h r uu u0 B1 B5 GμP gn : ℝ} (hm : 0 < m) (hmν : 0 < mν)
    (hmνX : 0 < mνX) (hmX : mνX ≤ mν) (hh : 0 < h) (hmh : m / h = mν) (hr0 : 0 ≤ r)
    (hr2 : r ≤ 2) (hJ : m * |uu - u0 * r / h| ≤ B1) (hu0 : |u0| ≤ B5) (hG : 0 ≤ GμP)
    (hg : gn ≤ GμP / mν) (hgn : 0 ≤ gn) (hB1 : 0 ≤ B1) :
    m * (|uu| * gn) ≤ GμP * (B1 / mνX + 2 * B5) := by
  have hB5 : 0 ≤ B5 := le_trans (abs_nonneg _) hu0
  have habs : |u0 * r / h| = |u0| * r / h := by
    rw [abs_div, abs_mul, abs_of_nonneg hr0, abs_of_pos hh]
  have h1 : |uu| ≤ |uu - u0 * r / h| + |u0| * r / h := by
    calc |uu| = |(uu - u0 * r / h) + u0 * r / h| := by ring_nf
      _ ≤ |uu - u0 * r / h| + |u0 * r / h| := abs_add_le _ _
      _ = _ := by rw [habs]
  have h2 : m * |uu| ≤ B1 + 2 * B5 * mν := by
    have e : m * (|u0| * r / h) = |u0| * r * (m / h) := by field_simp
    have h3 : m * (|u0| * r / h) ≤ 2 * B5 * mν := by
      rw [e, hmh]
      have : |u0| * r ≤ B5 * 2 := mul_le_mul hu0 hr2 hr0 hB5
      nlinarith
    calc m * |uu| ≤ m * (|uu - u0 * r / h| + |u0| * r / h) := mul_le_mul_of_nonneg_left h1 hm.le
      _ = m * |uu - u0 * r / h| + m * (|u0| * r / h) := by ring
      _ ≤ B1 + 2 * B5 * mν := by linarith
  have h3 : m * (|uu| * gn) ≤ (B1 + 2 * B5 * mν) * (GμP / mν) := by
    rw [← mul_assoc]
    exact mul_le_mul h2 hg hgn (by linarith [mul_nonneg hm.le (abs_nonneg uu)])
  have h4 : (B1 + 2 * B5 * mν) * (GμP / mν) = GμP * (B1 / mν + 2 * B5) := by
    field_simp
  have h5 : B1 / mν ≤ B1 / mνX := div_le_div_of_nonneg_left hB1 hmνX hmX
  rw [h4] at h3
  calc m * (|uu| * gn) ≤ GμP * (B1 / mν + 2 * B5) := h3
    _ ≤ GμP * (B1 / mνX + 2 * B5) := mul_le_mul_of_nonneg_left (by linarith) hG

/-- Pointwise hot bound for the amplitude fuel density:
`m|ψ_u||g_u| ≤ GP(B₂(1 + y)⁵m + B₅(1 + y)⁵m_ν)`. -/
lemma amp_hot_u_pt {m mν h r uu u0 B2 B5 GP gn y : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hmh : m / h = mν) (hr0 : 0 ≤ r) (hry : r ≤ 1 + y) (hy : 0 ≤ y)
    (hJ : |uu - u0 * r / h| ≤ B2 * (1 + y)) (hu0 : |u0| ≤ B5) (hG : 0 ≤ GP)
    (hg : gn ≤ GP * (1 + y) ^ 4) (hgn : 0 ≤ gn) :
    m * (|uu| * gn) ≤ GP * (B2 * ((1 + y) ^ 5 * m) + B5 * ((1 + y) ^ 5 * mν)) := by
  have hB5 : 0 ≤ B5 := le_trans (abs_nonneg _) hu0
  have hmν : 0 ≤ mν := by rw [← hmh]; positivity
  have habs : |u0 * r / h| = |u0| * r / h := by
    rw [abs_div, abs_mul, abs_of_nonneg hr0, abs_of_pos hh]
  have h1 : |uu| ≤ |uu - u0 * r / h| + |u0| * r / h := by
    calc |uu| = |(uu - u0 * r / h) + u0 * r / h| := by ring_nf
      _ ≤ |uu - u0 * r / h| + |u0 * r / h| := abs_add_le _ _
      _ = _ := by rw [habs]
  have h2 : m * |uu| ≤ m * (B2 * (1 + y)) + B5 * (1 + y) * mν := by
    have e : m * (|u0| * r / h) = |u0| * r * (m / h) := by field_simp
    have h3 : m * (|u0| * r / h) ≤ B5 * (1 + y) * mν := by
      rw [e, hmh]
      have : |u0| * r ≤ B5 * (1 + y) := mul_le_mul hu0 hry hr0 hB5
      exact mul_le_mul_of_nonneg_right this hmν
    calc m * |uu| ≤ m * (|uu - u0 * r / h| + |u0| * r / h) := mul_le_mul_of_nonneg_left h1 hm.le
      _ = m * |uu - u0 * r / h| + m * (|u0| * r / h) := by ring
      _ ≤ m * (B2 * (1 + y)) + B5 * (1 + y) * mν := by
          have := mul_le_mul_of_nonneg_left hJ hm.le
          linarith
  have h3 : m * (|uu| * gn) ≤ (m * (B2 * (1 + y)) + B5 * (1 + y) * mν) * (GP * (1 + y) ^ 4) := by
    rw [← mul_assoc]
    exact mul_le_mul h2 hg hgn (by linarith [mul_nonneg hm.le (abs_nonneg uu)])
  calc m * (|uu| * gn) ≤ (m * (B2 * (1 + y)) + B5 * (1 + y) * mν) * (GP * (1 + y) ^ 4) := h3
    _ = GP * (B2 * ((1 + y) ^ 5 * m) + B5 * ((1 + y) ^ 5 * mν)) := by ring

/-- Pointwise cold bound for the temperature density: `m|ψ_v||g_v| ≤ 2B₃G`. -/
lemma amp_cold_v_pt {m x vv B3 G gn : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hv : |vv| ≤ B3) (hG : 0 ≤ G) (hg : gn ≤ G * (1 + x ^ 2 / m)) (hgn : 0 ≤ gn) :
    m * (|vv| * gn) ≤ 2 * B3 * G := by
  have hB3 : 0 ≤ B3 := le_trans (abs_nonneg _) hv
  have h1 : m * (|vv| * gn) ≤ m * (B3 * (G * (1 + x ^ 2 / m))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hv hg hgn hB3) hm.le
  have e : m * (B3 * (G * (1 + x ^ 2 / m))) = B3 * G * (m + x ^ 2) := by field_simp
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have h2 : B3 * G * (m + x ^ 2) ≤ B3 * G * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hB3 hG)
  linarith

/-- Pointwise hot bound for the temperature density: `m|ψ_v||g_v| ≤ GPB₄(1 + y)⁵m`. -/
lemma amp_hot_v_pt {m y vv B4 GP gn : ℝ} (hm : 0 < m) (hy : 0 ≤ y)
    (hv : |vv| ≤ B4 * (1 + y)) (hG : 0 ≤ GP) (hg : gn ≤ GP * (1 + y) ^ 4) (hgn : 0 ≤ gn) :
    m * (|vv| * gn) ≤ GP * B4 * ((1 + y) ^ 5 * m) := by
  have hB4 : 0 ≤ B4 * (1 + y) := le_trans (abs_nonneg _) hv
  have h1 : m * (|vv| * gn) ≤ m * (B4 * (1 + y) * (GP * (1 + y) ^ 4)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hv hg hgn hB4) hm.le
  calc m * (|vv| * gn) ≤ m * (B4 * (1 + y) * (GP * (1 + y) ^ 4)) := h1
    _ = GP * B4 * ((1 + y) ^ 5 * m) := by ring

/-- The final arithmetic of `amp_T9_core`. -/
lemma amp_T9_arith {a Kd μ P G M X mX mνX : ℝ} (ha : 0 ≤ a) (hKd : 0 ≤ Kd) (hμ : 0 ≤ μ)
    (hP : 0 ≤ P) (hG : 0 ≤ G) (hM : 0 ≤ M) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hmX : 0 ≤ mX)
    (hmνX : 0 < mνX) (hPm : P * mX ≤ 360 * a ^ 2)
    (hmν : mνX ≤ 8 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * μ) (hμm : μ ≤ 3 * 10 ^ 13 * a ^ 8 * mνX) :
    G * (μ * P) * (Kd * (a + 1) ^ 130 * μ / mνX + 2 * (Kd * (a + 1) ^ 65)) * X +
      G * P * (Kd * (a + 1) ^ 260 * (μ * P) * (2 * mX * M) +
        Kd * (a + 1) ^ 65 * (2 * mνX * M)) +
      (2 * (Kd * (a + 1) ^ 260 * (μ * P)) * G * X +
        G * P * (Kd * (a + 1) ^ 260 * (μ * P)) * (2 * mX * M)) ≤
      10 ^ 14 * (1 + M) * Kd * (a + 1) ^ 262 * (μ * P) * G := by
  obtain ⟨A, hA⟩ : ∃ A, A = a + 1 := ⟨_, rfl⟩
  rw [← hA]
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have haA : a ≤ A := by rw [hA]; linarith
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = A ^ 262 := ⟨_, rfl⟩
  rw [← hY]
  have hYmono : ∀ k ≤ 262, A ^ k ≤ Y := fun k hk => by
    rw [hY]; exact pow_le_pow_right₀ hA1 hk
  have hap : ∀ j : ℕ, a ^ j ≤ A ^ j := fun j => pow_le_pow_left₀ ha haA j
  have hY138 : a ^ 8 * A ^ 130 ≤ Y := by
    calc a ^ 8 * A ^ 130 ≤ A ^ 8 * A ^ 130 :=
          mul_le_mul_of_nonneg_right (hap 8) (pow_nonneg hA0 _)
      _ = A ^ 138 := by ring
      _ ≤ Y := hYmono 138 (by norm_num)
  have hY65 : A ^ 65 ≤ Y := hYmono 65 (by norm_num)
  have hY260 : A ^ 260 ≤ Y := hYmono 260 (by norm_num)
  have hY262 : a ^ 2 * A ^ 260 ≤ Y := by
    calc a ^ 2 * A ^ 260 ≤ A ^ 2 * A ^ 260 :=
          mul_le_mul_of_nonneg_right (hap 2) (pow_nonneg hA0 _)
      _ = A ^ 262 := by ring
      _ ≤ Y := hYmono 262 le_rfl
  have hY69 : a ^ 4 * A ^ 65 ≤ Y := by
    calc a ^ 4 * A ^ 65 ≤ A ^ 4 * A ^ 65 :=
          mul_le_mul_of_nonneg_right (hap 4) (pow_nonneg hA0 _)
      _ = A ^ 69 := by ring
      _ ≤ Y := hYmono 69 (by norm_num)
  have hQ : 0 ≤ Kd * (μ * P) * G := by positivity
  have hA65 : 0 ≤ A ^ 65 := pow_nonneg hA0 _
  have hA130 : 0 ≤ A ^ 130 := pow_nonneg hA0 _
  have hA260 : 0 ≤ A ^ 260 := pow_nonneg hA0 _
  -- term 1
  have hr : μ / mνX ≤ 3 * 10 ^ 13 * a ^ 8 := by rw [div_le_iff₀ hmνX]; linarith
  have t1 : G * (μ * P) * (Kd * A ^ 130 * μ / mνX) * X ≤ 3 * 10 ^ 13 * (Kd * (μ * P) * G * Y) := by
    have e : G * (μ * P) * (Kd * A ^ 130 * μ / mνX) * X =
        (Kd * (μ * P) * G) * (A ^ 130 * (μ / mνX)) * X := by ring
    rw [e]
    have h1 : A ^ 130 * (μ / mνX) ≤ 3 * 10 ^ 13 * Y := by
      calc A ^ 130 * (μ / mνX) ≤ A ^ 130 * (3 * 10 ^ 13 * a ^ 8) :=
            mul_le_mul_of_nonneg_left hr hA130
        _ = 3 * 10 ^ 13 * (a ^ 8 * A ^ 130) := by ring
        _ ≤ 3 * 10 ^ 13 * Y := by linarith
    have h0 : 0 ≤ A ^ 130 * (μ / mνX) := mul_nonneg hA130 (div_nonneg hμ hmνX.le)
    calc Kd * (μ * P) * G * (A ^ 130 * (μ / mνX)) * X ≤
        Kd * (μ * P) * G * (A ^ 130 * (μ / mνX)) * 1 :=
          mul_le_mul_of_nonneg_left hX1 (mul_nonneg hQ h0)
      _ ≤ Kd * (μ * P) * G * (3 * 10 ^ 13 * Y) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left h1 hQ
      _ = 3 * 10 ^ 13 * (Kd * (μ * P) * G * Y) := by ring
  -- term 2
  have t2 : G * (μ * P) * (2 * (Kd * A ^ 65)) * X ≤ 2 * (Kd * (μ * P) * G * Y) := by
    have e : G * (μ * P) * (2 * (Kd * A ^ 65)) * X = 2 * (Kd * (μ * P) * G) * A ^ 65 * X := by ring
    rw [e]
    have h0 : 0 ≤ 2 * (Kd * (μ * P) * G) * A ^ 65 := by positivity
    calc 2 * (Kd * (μ * P) * G) * A ^ 65 * X ≤ 2 * (Kd * (μ * P) * G) * A ^ 65 * 1 :=
          mul_le_mul_of_nonneg_left hX1 h0
      _ ≤ 2 * (Kd * (μ * P) * G) * Y := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hY65 (by positivity)
      _ = 2 * (Kd * (μ * P) * G * Y) := by ring
  -- term 3 and term 6
  have t3 : G * P * (Kd * A ^ 260 * (μ * P) * (2 * mX * M)) ≤
      720 * M * (Kd * (μ * P) * G * Y) := by
    have e : G * P * (Kd * A ^ 260 * (μ * P) * (2 * mX * M)) =
        2 * M * (Kd * (μ * P) * G) * A ^ 260 * (P * mX) := by ring
    rw [e]
    have h0 : 0 ≤ 2 * M * (Kd * (μ * P) * G) * A ^ 260 := by positivity
    calc 2 * M * (Kd * (μ * P) * G) * A ^ 260 * (P * mX) ≤
        2 * M * (Kd * (μ * P) * G) * A ^ 260 * (360 * a ^ 2) := mul_le_mul_of_nonneg_left hPm h0
      _ = 720 * M * (Kd * (μ * P) * G) * (a ^ 2 * A ^ 260) := by ring
      _ ≤ 720 * M * (Kd * (μ * P) * G) * Y :=
          mul_le_mul_of_nonneg_left hY262 (by positivity)
      _ = 720 * M * (Kd * (μ * P) * G * Y) := by ring
  -- term 4
  have t4 : G * P * (Kd * A ^ 65 * (2 * mνX * M)) ≤
      2.304 * 10 ^ 10 * M * (Kd * (μ * P) * G * Y) := by
    have e : G * P * (Kd * A ^ 65 * (2 * mνX * M)) = 2 * M * (Kd * P * G) * A ^ 65 * mνX := by ring
    rw [e]
    have h0 : 0 ≤ 2 * M * (Kd * P * G) * A ^ 65 := by positivity
    calc 2 * M * (Kd * P * G) * A ^ 65 * mνX ≤
        2 * M * (Kd * P * G) * A ^ 65 * (8 * 10 ^ 5 * (120 * a ^ 2) ^ 2 * μ) :=
          mul_le_mul_of_nonneg_left hmν h0
      _ = 2.304 * 10 ^ 10 * M * (Kd * (μ * P) * G) * (a ^ 4 * A ^ 65) := by ring
      _ ≤ 2.304 * 10 ^ 10 * M * (Kd * (μ * P) * G) * Y :=
          mul_le_mul_of_nonneg_left hY69 (by positivity)
      _ = 2.304 * 10 ^ 10 * M * (Kd * (μ * P) * G * Y) := by ring
  -- term 5
  have t5 : 2 * (Kd * A ^ 260 * (μ * P)) * G * X ≤ 2 * (Kd * (μ * P) * G * Y) := by
    have e : 2 * (Kd * A ^ 260 * (μ * P)) * G * X = 2 * (Kd * (μ * P) * G) * A ^ 260 * X := by ring
    rw [e]
    have h0 : 0 ≤ 2 * (Kd * (μ * P) * G) * A ^ 260 := by positivity
    calc 2 * (Kd * (μ * P) * G) * A ^ 260 * X ≤ 2 * (Kd * (μ * P) * G) * A ^ 260 * 1 :=
          mul_le_mul_of_nonneg_left hX1 h0
      _ ≤ 2 * (Kd * (μ * P) * G) * Y := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hY260 (by positivity)
      _ = 2 * (Kd * (μ * P) * G * Y) := by ring
  have t6 : G * P * (Kd * A ^ 260 * (μ * P)) * (2 * mX * M) ≤
      720 * M * (Kd * (μ * P) * G * Y) := by
    have e : G * P * (Kd * A ^ 260 * (μ * P)) * (2 * mX * M) =
        G * P * (Kd * A ^ 260 * (μ * P) * (2 * mX * M)) := by ring
    rw [e]; exact t3
  have hsplit : G * (μ * P) * (Kd * A ^ 130 * μ / mνX + 2 * (Kd * A ^ 65)) * X =
      G * (μ * P) * (Kd * A ^ 130 * μ / mνX) * X + G * (μ * P) * (2 * (Kd * A ^ 65)) * X := by
    ring
  have hsplit2 : G * P * (Kd * A ^ 260 * (μ * P) * (2 * mX * M) + Kd * A ^ 65 * (2 * mνX * M)) =
      G * P * (Kd * A ^ 260 * (μ * P) * (2 * mX * M)) + G * P * (Kd * A ^ 65 * (2 * mνX * M)) := by
    ring
  rw [hsplit, hsplit2]
  have hfin : 3 * 10 ^ 13 * (Kd * (μ * P) * G * Y) + 2 * (Kd * (μ * P) * G * Y) +
      720 * M * (Kd * (μ * P) * G * Y) + 2.304 * 10 ^ 10 * M * (Kd * (μ * P) * G * Y) +
      2 * (Kd * (μ * P) * G * Y) + 720 * M * (Kd * (μ * P) * G * Y) ≤
      10 ^ 14 * (1 + M) * Kd * Y * (μ * P) * G := by
    have hQY : 0 ≤ Kd * (μ * P) * G * Y := mul_nonneg hQ (by rw [hY]; positivity)
    have e : 10 ^ 14 * (1 + M) * Kd * Y * (μ * P) * G = 10 ^ 14 * (1 + M) * (Kd * (μ * P) * G * Y) := by
      ring
    rw [e]
    nlinarith
  linarith

section AmpT9

variable {a ν μ P Cq : ℝ} {E F f f' : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **The amplitude-row pairing with abstract bounds**: if `m|J_u| ≤ B₁`, `|ψ_v| ≤ B₃` on
`[0, x_c]`, `|J_u| ≤ B₂(1 + x)` beyond `x_c`, `|ψ_v| ≤ B₄(1 + x)` on `[x_c, ∞)`,
`|ψ_u(0)| ≤ B₅` (`J_u = ψ_u − ψ_u(0)h⁻¹f/f(0)`), then for a `(T9)` field `g`
`|ψ(g)| ≤ GμP(B₁/m_ν(x_c) + 2B₅)x_c + GP(2B₂m(x_c) + 2B₅m_ν(x_c))M₅ + 2B₃Gx_c + 2GPB₄m(x_c)M₅`. -/
theorem amp_T9_gen (H : DirectHyp a ν μ P innerC0 Cq E F f f') (ha : 0 < a)
    {wu wv : Lp ℂ 2 (ouMeasure a)} (hwu : wu ∈ formDomain ha) (hwv : wv ∈ formDomain ha)
    (hwur : star wu = wu) (hwvr : star wv = wv) {B1 B2 B3 B4 B5 : ℝ}
    (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hB4 : 0 ≤ B4)
    (p1 : ∀ x ∈ Icc 0 (stripX P (-(100 * log P))),
      gw a x * |(ouRep ha wu x).re - (ouRep ha wu 0).re * (f x / f 0) / hRat a ν x| ≤ B1)
    (p2 : ∀ x, stripX P (-(100 * log P)) < x →
      |(ouRep ha wu x).re - (ouRep ha wu 0).re * (f x / f 0) / hRat a ν x| ≤ B2 * (1 + x))
    (p3 : ∀ x ∈ Icc 0 (stripX P (-(100 * log P))), |(ouRep ha wv x).re| ≤ B3)
    (p4 : ∀ x ≥ stripX P (-(100 * log P)), |(ouRep ha wv x).re| ≤ B4 * (1 + x))
    (p5 : |(ouRep ha wu 0).re| ≤ B5)
    {g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} {gu gv : ℝ → ℂ}
    (hgu : (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] gu) (hgv : (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] gv)
    {G : ℝ} (hG : 0 ≤ G)
    (t1 : ∀ x ∈ Icc 0 (stripX P (-(100 * log P))), ‖gu x‖ ≤ G * (μ * P) / gw (a / ν) x)
    (t2 : ∀ x ∈ Icc 0 (stripX P (-(100 * log P))), ‖gv x‖ ≤ G * (1 + x ^ 2 / gw a x))
    (t3 : ∀ x, stripX P (-(100 * log P)) < x → ‖gu x‖ ≤ G * P * (1 + x) ^ 4)
    (t4 : ∀ x, stripX P (-(100 * log P)) < x → ‖gv x‖ ≤ G * P * (1 + x) ^ 4) :
    ‖inner ℂ wu g.1 + inner ℂ wv g.2‖ ≤
      G * (μ * P) * (B1 / gw (a / ν) (stripX P (-(100 * log P))) + 2 * B5) *
          stripX P (-(100 * log P)) +
        G * P * (B2 * (2 * gw a (stripX P (-(100 * log P))) *
            ∫ x in Ioi (0 : ℝ), (1 + x) ^ 5 * gw 1 x) +
          B5 * (2 * gw (a / ν) (stripX P (-(100 * log P))) *
            ∫ x in Ioi (0 : ℝ), (1 + x) ^ 5 * gw 1 x)) +
      (2 * B3 * G * stripX P (-(100 * log P)) +
        G * P * B4 * (2 * gw a (stripX P (-(100 * log P))) *
          ∫ x in Ioi (0 : ℝ), (1 + x) ^ 5 * gw 1 x)) := by
  obtain ⟨hX0, hX1, -, -, -⟩ := cut_weights H
  obtain ⟨X, hXdef⟩ : ∃ X, X = stripX P (-(100 * log P)) := ⟨_, rfl⟩
  rw [← hXdef] at hX0 hX1 p1 p2 p3 p4 t1 t2 t3 t4 ⊢
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have ha1 : 1 ≤ a := by linarith [H.ha]
  have hν0 : 0 < ν := by linarith [H.hν1]
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  have haν : 1 ≤ a / ν := by
    rw [le_div_iff₀ hν0]; nlinarith [H.hν2]
  obtain ⟨M, hMdef⟩ : ∃ M, M = ∫ x in Ioi (0 : ℝ), (1 + x) ^ 5 * gw 1 x := ⟨_, rfl⟩
  rw [← hMdef]
  obtain ⟨hIa, hIa_le⟩ := ext_moment ha1 hX0.le hX1 5
  obtain ⟨hIν, hIν_le⟩ := ext_moment haν hX0.le hX1 5
  rw [← hMdef] at hIa_le hIν_le
  have hmνX0 : 0 < gw (a / ν) X := gw_pos (a / ν) X
  have hB5 : 0 ≤ B5 := le_trans (abs_nonneg _) p5
  have hGμP : 0 ≤ G * (μ * P) := by positivity
  have hGP : 0 ≤ G * P := by positivity
  -- the fuel pairing
  obtain ⟨cu, hcu⟩ : ∃ c, c = G * (μ * P) * (B1 / gw (a / ν) X + 2 * B5) := ⟨_, rfl⟩
  rw [← hcu]
  obtain ⟨Tu, hTu⟩ : ∃ T : ℝ → ℝ, T = fun x => G * P * B2 * ((1 + x) ^ 5 * gw a x) +
      G * P * B5 * ((1 + x) ^ 5 * gw (a / ν) x) := ⟨_, rfl⟩
  have hTu_int : IntegrableOn Tu (Ioi X) := by
    rw [hTu]; exact (hIa.const_mul _).add (hIν.const_mul _)
  obtain ⟨hDu_int, hDu_eq⟩ := piecewise_integral (c := cu) hX0.le hTu_int
  have hu_le := inner_real_le ha hwu hwur hgu hDu_int (fun x hx => by
    have hx0 : 0 ≤ x := hx.le
    obtain ⟨hr0, hr1⟩ := f_ratio_le H hx0
    have hh : 0 < hRat a ν x := expSq_pos _ _
    have hmh : gw a x / hRat a ν x = gw (a / ν) x := gw_div_hRat a ν x
    split_ifs with hxX
    · have hxI : x ∈ Icc 0 X := ⟨hx0, hxX⟩
      rw [hcu]
      exact amp_cold_u_pt (gw_pos a x) (gw_pos _ x) hmνX0
        (gw_anti_x (by linarith) hx0 hxX) hh hmh hr0 (by linarith) (p1 x hxI) p5 hGμP
        (t1 x hxI) (norm_nonneg _) hB1
    · have hxX' : X < x := lt_of_not_ge hxX
      have h := amp_hot_u_pt (gw_pos a x) hh hmh hr0 hr1 hx0 (p2 x hxX') p5 hGP (t3 x hxX')
        (norm_nonneg _)
      rw [hTu]
      calc _ ≤ _ := h
        _ = _ := by ring)
  -- the temperature pairing
  obtain ⟨Tv, hTv⟩ : ∃ T : ℝ → ℝ, T = fun x => G * P * B4 * ((1 + x) ^ 5 * gw a x) :=
    ⟨_, rfl⟩
  have hTv_int : IntegrableOn Tv (Ioi X) := by rw [hTv]; exact hIa.const_mul _
  obtain ⟨hDv_int, hDv_eq⟩ := piecewise_integral (c := 2 * B3 * G) hX0.le hTv_int
  have hv_le := inner_real_le ha hwv hwvr hgv hDv_int (fun x hx => by
    have hx0 : 0 ≤ x := hx.le
    split_ifs with hxX
    · have hxI : x ∈ Icc 0 X := ⟨hx0, hxX⟩
      have hm1 : gw a x ≤ 1 := by
        unfold gw; rw [exp_le_one_iff]
        have : 0 ≤ a * x ^ 2 := by positivity
        linarith
      exact amp_cold_v_pt (gw_pos a x) hm1 hx0 (le_trans hxX hX1) (p3 x hxI) hG (t2 x hxI)
        (norm_nonneg _)
    · have hxX' : X < x := lt_of_not_ge hxX
      have h := amp_hot_v_pt (gw_pos a x) hx0 (p4 x hxX'.le) hGP (t4 x hxX') (norm_nonneg _)
      rw [hTv]
      exact h)
  -- the integrals
  have hIu : ∫ x in Ioi X, Tu x ≤ G * P * (B2 * (2 * gw a X * M) + B5 * (2 * gw (a / ν) X * M)) := by
    rw [hTu]
    rw [integral_add (hIa.const_mul _) (hIν.const_mul _), integral_const_mul,
      integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left hIa_le (by positivity : 0 ≤ G * P * B2)
    have h2 := mul_le_mul_of_nonneg_left hIν_le (by positivity : 0 ≤ G * P * B5)
    calc _ ≤ G * P * B2 * (2 * gw a X * M) + G * P * B5 * (2 * gw (a / ν) X * M) :=
          add_le_add h1 h2
      _ = _ := by ring
  have hIv : ∫ x in Ioi X, Tv x ≤ G * P * B4 * (2 * gw a X * M) := by
    rw [hTv, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hIa_le (by positivity)
  refine (norm_add_le _ _).trans ?_
  rw [hDu_eq] at hu_le
  rw [hDv_eq] at hv_le
  linarith

/-- **Lemma `uc8:pairings`, `(uc8:pairD)` for the amplitude row**: with the pointwise bounds of
`ampadjv4:theorem` (`m|J_u| ≤ K_d(a + 1)¹³⁰μ`, `|ψ_v| ≤ K_d(a + 1)²⁶⁰μP` on `[0, x_c]`;
`|J_u|, |ψ_v| ≤ K_d(a + 1)²⁶⁰μP(1 + x)` beyond `x_c`; `|ψ_u(0)| ≤ K_d(a + 1)⁶⁵`), every field
`g` satisfying the three inequalities of `(uc8:T9)` with `C_GΔ` replaced by `G` has
`|ψ_amp(g)| ≤ 10¹⁴(1 + M₅)K_d(a + 1)²⁶²μPG`, `M₅ = ∫_0^∞(1 + x)⁵e^{−x²/2}`. -/
theorem amp_T9_core (H : DirectHyp a ν μ P innerC0 Cq E F f f') (ha : 0 < a)
    {wu wv : Lp ℂ 2 (ouMeasure a)} (hwu : wu ∈ formDomain ha) (hwv : wv ∈ formDomain ha)
    (hwur : star wu = wu) (hwvr : star wv = wv) {Kd : ℝ} (hKd : 0 ≤ Kd)
    (p1 : ∀ x ∈ Icc 0 (stripX P (-(100 * log P))),
      gw a x * |(ouRep ha wu x).re - (ouRep ha wu 0).re * (f x / f 0) / hRat a ν x| ≤
        Kd * (a + 1) ^ 130 * μ)
    (p2 : ∀ x, stripX P (-(100 * log P)) < x →
      |(ouRep ha wu x).re - (ouRep ha wu 0).re * (f x / f 0) / hRat a ν x| ≤
        Kd * (a + 1) ^ 260 * (μ * P) * (1 + x))
    (p3 : ∀ x ∈ Icc 0 (stripX P (-(100 * log P))),
      |(ouRep ha wv x).re| ≤ Kd * (a + 1) ^ 260 * (μ * P))
    (p4 : ∀ x ≥ stripX P (-(100 * log P)),
      |(ouRep ha wv x).re| ≤ Kd * (a + 1) ^ 260 * (μ * P) * (1 + x))
    (p5 : |(ouRep ha wu 0).re| ≤ Kd * (a + 1) ^ 65)
    {g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} {gu gv : ℝ → ℂ}
    (hgu : (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] gu) (hgv : (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] gv)
    {G : ℝ} (hG : 0 ≤ G)
    (t1 : ∀ x ∈ Icc 0 (stripX P (-(100 * log P))), ‖gu x‖ ≤ G * (μ * P) / gw (a / ν) x)
    (t2 : ∀ x ∈ Icc 0 (stripX P (-(100 * log P))), ‖gv x‖ ≤ G * (1 + x ^ 2 / gw a x))
    (t3 : ∀ x, stripX P (-(100 * log P)) < x → ‖gu x‖ ≤ G * P * (1 + x) ^ 4)
    (t4 : ∀ x, stripX P (-(100 * log P)) < x → ‖gv x‖ ≤ G * P * (1 + x) ^ 4) :
    ‖inner ℂ wu g.1 + inner ℂ wv g.2‖ ≤
      10 ^ 14 * (1 + ∫ x in Ioi (0 : ℝ), (1 + x) ^ 5 * gw 1 x) * Kd * (a + 1) ^ 262 *
        (μ * P) * G := by
  obtain ⟨hX0, hX1, hPm, hmν, hμm⟩ := cut_weights H
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  have hA0 : 0 ≤ a + 1 := by linarith
  have hM0 : 0 ≤ ∫ x in Ioi (0 : ℝ), (1 + x) ^ 5 * gw 1 x :=
    setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 5) (gw_pos 1 x).le
  have hB1 : 0 ≤ Kd * (a + 1) ^ 130 * μ := mul_nonneg (mul_nonneg hKd (pow_nonneg hA0 _)) hμ0
  have hB2 : 0 ≤ Kd * (a + 1) ^ 260 * (μ * P) :=
    mul_nonneg (mul_nonneg hKd (pow_nonneg hA0 _)) (mul_nonneg hμ0 hP0.le)
  exact le_trans (amp_T9_gen H ha hwu hwv hwur hwvr hB1 hB2 hB2 p1 p2 p3 p4 p5 hgu hgv hG
    t1 t2 t3 t4) (amp_T9_arith ha.le hKd hμ0 hP0.le hG hM0 hX0.le hX1
      (gw_pos a _).le (gw_pos _ _) hPm hmν hμm)

end AmpT9

/-! ### The weak row against a `(T9)` field -/

/-- `m·e^{−a(ν⁻¹−1)x²/2} = m_ν`. -/
lemma gw_mul_ratio (a ν x : ℝ) : gw a x * gw (a * (ν⁻¹ - 1)) x = gw (a / ν) x := by
  unfold gw
  rw [← exp_add]
  congr 1
  rw [div_eq_mul_inv]
  ring

/-- Pointwise cold bound for the weak fuel density: `m|p_u||g_u| ≤ NGμP(1 + 1/(Pm_ν(X)))`. -/
lemma weak_cold_u_pt {m mν mνX r uu N GμP gn P : ℝ} (hm : 0 < m) (hmν : 0 < mν) (hmνX : 0 < mνX)
    (hmX : mνX ≤ mν) (hmr : m * r = mν) (hP : 0 < P) (hN : 0 ≤ N)
    (hu : |uu| ≤ N * (r + 1 / (P * m))) (hG : 0 ≤ GμP) (hg : gn ≤ GμP / mν) (hgn : 0 ≤ gn) :
    m * (|uu| * gn) ≤ N * GμP * (1 + 1 / (P * mνX)) := by
  have h1 : m * |uu| ≤ N * (mν + 1 / P) := by
    have e : m * (N * (r + 1 / (P * m))) = N * (mν + 1 / P) := by
      rw [← hmr]; field_simp
    rw [← e]; exact mul_le_mul_of_nonneg_left hu hm.le
  have h2 : m * (|uu| * gn) ≤ N * (mν + 1 / P) * (GμP / mν) := by
    rw [← mul_assoc]
    exact mul_le_mul h1 hg hgn (by positivity)
  have e : N * (mν + 1 / P) * (GμP / mν) = N * GμP * (1 + 1 / (P * mν)) := by
    field_simp
  rw [e] at h2
  have h3 : 1 / (P * mν) ≤ 1 / (P * mνX) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hmX hP.le)
  calc m * (|uu| * gn) ≤ N * GμP * (1 + 1 / (P * mν)) := h2
    _ ≤ N * GμP * (1 + 1 / (P * mνX)) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hN hG)

/-- Pointwise exterior bound: `m|p||g| ≤ NGP(1 + y)⁹m`. -/
lemma weak_ext_pt {m y uu N GP gn : ℝ} (hm : 0 < m) (hy : 0 ≤ y)
    (hu : |uu| ≤ N * (1 + y) ^ 5) (hG : 0 ≤ GP) (hg : gn ≤ GP * (1 + y) ^ 4) (hgn : 0 ≤ gn) :
    m * (|uu| * gn) ≤ N * GP * ((1 + y) ^ 9 * m) := by
  have hN : 0 ≤ N * (1 + y) ^ 5 := le_trans (abs_nonneg _) hu
  have h1 : m * (|uu| * gn) ≤ m * (N * (1 + y) ^ 5 * (GP * (1 + y) ^ 4)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hu hg hgn hN) hm.le
  calc m * (|uu| * gn) ≤ m * (N * (1 + y) ^ 5 * (GP * (1 + y) ^ 4)) := h1
    _ = N * GP * ((1 + y) ^ 9 * m) := by ring

/-- The final arithmetic of `weak_T9_core`. -/
lemma weak_T9_arith {a N μ P G M X mX mνX : ℝ} (ha : 0 ≤ a) (hN : 0 ≤ N) (hμ : 0 ≤ μ)
    (hP : 0 < P) (hG : 0 ≤ G) (hM : 0 ≤ M) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hmX : 0 ≤ mX)
    (hmνX : 0 < mνX) (hPm : P * mX ≤ 360 * a ^ 2) (hμP : P * μ ≤ 10 ^ 5 * a ^ 6)
    (hμm : μ ≤ 3 * 10 ^ 13 * a ^ 8 * mνX) :
    N * (G * (μ * P)) * (1 + 1 / (P * mνX)) * X + N * (G * P) * (2 * mX * M) +
      (2 * N * G * X + N * (G * P) * (2 * mX * M)) ≤
      10 ^ 14 * (1 + M) * N * (a + 1) ^ 8 * G := by
  obtain ⟨A, hA⟩ : ∃ A, A = a + 1 := ⟨_, rfl⟩
  rw [← hA]
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have haA : a ≤ A := by rw [hA]; linarith
  have hA0 : 0 ≤ A := by linarith
  have hap : ∀ j : ℕ, a ^ j ≤ A ^ j := fun j => pow_le_pow_left₀ ha haA j
  have h6 : a ^ 6 ≤ A ^ 8 := (hap 6).trans (pow_le_pow_right₀ hA1 (by norm_num))
  have h8 : a ^ 8 ≤ A ^ 8 := hap 8
  have h2 : a ^ 2 ≤ A ^ 8 := (hap 2).trans (pow_le_pow_right₀ hA1 (by norm_num))
  have h0 : 1 ≤ A ^ 8 := one_le_pow₀ hA1
  have hNG : 0 ≤ N * G := mul_nonneg hN hG
  -- the cold piece
  have hr : μ * P * (1 + 1 / (P * mνX)) ≤ 10 ^ 5 * a ^ 6 + 3 * 10 ^ 13 * a ^ 8 := by
    have e : μ * P * (1 + 1 / (P * mνX)) = P * μ + μ / mνX := by field_simp
    rw [e]
    have : μ / mνX ≤ 3 * 10 ^ 13 * a ^ 8 := by rw [div_le_iff₀ hmνX]; linarith
    linarith
  have t1 : N * (G * (μ * P)) * (1 + 1 / (P * mνX)) * X ≤
      (N * G) * (10 ^ 5 * a ^ 6 + 3 * 10 ^ 13 * a ^ 8) := by
    have e : N * (G * (μ * P)) * (1 + 1 / (P * mνX)) * X =
        (N * G) * (μ * P * (1 + 1 / (P * mνX))) * X := by ring
    rw [e]
    have hc0 : 0 ≤ μ * P * (1 + 1 / (P * mνX)) := by positivity
    calc (N * G) * (μ * P * (1 + 1 / (P * mνX))) * X ≤
        (N * G) * (μ * P * (1 + 1 / (P * mνX))) * 1 :=
          mul_le_mul_of_nonneg_left hX1 (mul_nonneg hNG hc0)
      _ ≤ (N * G) * (10 ^ 5 * a ^ 6 + 3 * 10 ^ 13 * a ^ 8) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hr hNG
  have t2 : N * (G * P) * (2 * mX * M) ≤ (N * G) * (720 * a ^ 2 * M) := by
    have e : N * (G * P) * (2 * mX * M) = (N * G) * (2 * M) * (P * mX) := by ring
    rw [e]
    calc (N * G) * (2 * M) * (P * mX) ≤ (N * G) * (2 * M) * (360 * a ^ 2) :=
          mul_le_mul_of_nonneg_left hPm (by positivity)
      _ = (N * G) * (720 * a ^ 2 * M) := by ring
  have t3 : 2 * N * G * X ≤ 2 * (N * G) := by
    have e : 2 * N * G * X = 2 * (N * G) * X := by ring
    rw [e]
    calc 2 * (N * G) * X ≤ 2 * (N * G) * 1 := mul_le_mul_of_nonneg_left hX1 (by positivity)
      _ = 2 * (N * G) := by ring
  have hfin : (N * G) * (10 ^ 5 * a ^ 6 + 3 * 10 ^ 13 * a ^ 8) + (N * G) * (720 * a ^ 2 * M) +
      (2 * (N * G) + (N * G) * (720 * a ^ 2 * M)) ≤ 10 ^ 14 * (1 + M) * N * A ^ 8 * G := by
    have e : 10 ^ 14 * (1 + M) * N * A ^ 8 * G = (N * G) * (10 ^ 14 * (1 + M) * A ^ 8) := by ring
    rw [e]
    have e2 : (N * G) * (10 ^ 5 * a ^ 6 + 3 * 10 ^ 13 * a ^ 8) + (N * G) * (720 * a ^ 2 * M) +
        (2 * (N * G) + (N * G) * (720 * a ^ 2 * M)) =
        (N * G) * (10 ^ 5 * a ^ 6 + 3 * 10 ^ 13 * a ^ 8 + 1440 * (a ^ 2 * M) + 2) := by ring
    rw [e2]
    apply mul_le_mul_of_nonneg_left _ hNG
    have hM2 : a ^ 2 * M ≤ A ^ 8 * M := mul_le_mul_of_nonneg_right h2 hM
    nlinarith
  linarith

set_option maxHeartbeats 4000000 in
/-- **The weak-row pairing with an abstract size**: if the weak densities satisfy the bounds of
Lemma `uc8:weakrow` with the size `N` (`|p_v| ≤ N`, `|p_u| ≤ N(m_ν/m + 1/(Pm))` on `[0, x_c]`;
`|p_u| + |p_v| ≤ N` on `[x_c, x_h]`; `|p_v| ≤ N(1 + x)`, `|p_u| ≤ N(1 + x)⁵` on `[x_h, ∞)`), then for
a `(T9)` field `g`: `|ψ_s(g)| ≤ NGμP(1 + 1/(Pm_ν(x_c)))x_c + 2NGPm(x_c)M₉ + 2NGx_c + 2NGPm(x_c)M₉`. -/
theorem weak_T9_gen {a ν μ P Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') (ha : 0 < a)
    {wu wv : Lp ℂ 2 (ouMeasure a)} (hwu : wu ∈ formDomain ha) (hwv : wv ∈ formDomain ha)
    (hwur : star wu = wu) (hwvr : star wv = wv) {N : ℝ} (hN : 0 ≤ N)
    (q1 : ∀ x ∈ Icc 0 (stripX P (-(100 * log P))),
      |(ouRep ha wv x).re| ≤ N ∧
      |(ouRep ha wu x).re| ≤ N * (gw (a * (ν⁻¹ - 1)) x + 1 / (P * gw a x)))
    (q2 : ∀ x ∈ Icc (stripX P (-(100 * log P))) (stripX P (100 * log P)),
      |(ouRep ha wu x).re| + |(ouRep ha wv x).re| ≤ N)
    (q3 : ∀ x ≥ stripX P (100 * log P),
      |(ouRep ha wv x).re| ≤ N * (1 + x) ∧ |(ouRep ha wu x).re| ≤ N * (1 + x) ^ 5)
    {g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} {gu gv : ℝ → ℂ}
    (hgu : (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] gu) (hgv : (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] gv)
    {G : ℝ} (hG : 0 ≤ G)
    (t1 : ∀ x ∈ Icc 0 (stripX P (-(100 * log P))), ‖gu x‖ ≤ G * (μ * P) / gw (a / ν) x)
    (t2 : ∀ x ∈ Icc 0 (stripX P (-(100 * log P))), ‖gv x‖ ≤ G * (1 + x ^ 2 / gw a x))
    (t3 : ∀ x, stripX P (-(100 * log P)) < x → ‖gu x‖ ≤ G * P * (1 + x) ^ 4)
    (t4 : ∀ x, stripX P (-(100 * log P)) < x → ‖gv x‖ ≤ G * P * (1 + x) ^ 4) :
    ‖inner ℂ wu g.1 + inner ℂ wv g.2‖ ≤
      N * (G * (μ * P)) * (1 + 1 / (P * gw (a / ν) (stripX P (-(100 * log P))))) *
          stripX P (-(100 * log P)) +
        N * (G * P) * (2 * gw a (stripX P (-(100 * log P))) *
          ∫ x in Ioi (0 : ℝ), (1 + x) ^ 9 * gw 1 x) +
      (2 * N * G * stripX P (-(100 * log P)) +
        N * (G * P) * (2 * gw a (stripX P (-(100 * log P))) *
          ∫ x in Ioi (0 : ℝ), (1 + x) ^ 9 * gw 1 x)) := by
  obtain ⟨hX0, hX1, -, -, -⟩ := cut_weights H
  have hXh : stripX P (-(100 * log P)) ≤ stripX P (100 * log P) := (xi_minus_facts H).2
  obtain ⟨X, hXdef⟩ : ∃ X, X = stripX P (-(100 * log P)) := ⟨_, rfl⟩
  obtain ⟨Xh, hXhdef⟩ : ∃ X, X = stripX P (100 * log P) := ⟨_, rfl⟩
  rw [← hXdef] at hX0 hX1 hXh q1 q2 t1 t2 t3 t4 ⊢
  rw [← hXhdef] at hXh q2 q3
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have ha1 : 1 ≤ a := by linarith [H.ha]
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  obtain ⟨M, hMdef⟩ : ∃ M, M = ∫ x in Ioi (0 : ℝ), (1 + x) ^ 9 * gw 1 x := ⟨_, rfl⟩
  rw [← hMdef]
  obtain ⟨hIa, hIa_le⟩ := ext_moment ha1 hX0.le hX1 9
  rw [← hMdef] at hIa_le
  have hmνX0 : 0 < gw (a / ν) X := gw_pos (a / ν) X
  have hGμP : 0 ≤ G * (μ * P) := by positivity
  have hGP : 0 ≤ G * P := by positivity
  -- exterior bound for both densities
  have hext : ∀ x, X < x → |(ouRep ha wu x).re| ≤ N * (1 + x) ^ 5 ∧
      |(ouRep ha wv x).re| ≤ N * (1 + x) ^ 5 := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    have h15 : 1 ≤ (1 + x) ^ 5 := one_le_pow₀ (by linarith)
    have hN5 : N ≤ N * (1 + x) ^ 5 := by nlinarith
    by_cases hxh : x ≤ Xh
    · have h := q2 x ⟨hx.le, hxh⟩
      have h1 := abs_nonneg (ouRep ha wu x).re
      have h2 := abs_nonneg (ouRep ha wv x).re
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := q3 x (le_of_lt (lt_of_not_ge hxh))
      refine ⟨h2, h1.trans ?_⟩
      have : 1 + x ≤ (1 + x) ^ 5 := by
        calc 1 + x = (1 + x) ^ 1 := (pow_one _).symm
          _ ≤ (1 + x) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      exact mul_le_mul_of_nonneg_left this hN
  -- the fuel pairing
  obtain ⟨cu, hcu⟩ : ∃ c, c = N * (G * (μ * P)) * (1 + 1 / (P * gw (a / ν) X)) := ⟨_, rfl⟩
  rw [← hcu]
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℝ, T = fun x => N * (G * P) * ((1 + x) ^ 9 * gw a x) := ⟨_, rfl⟩
  have hT_int : IntegrableOn T (Ioi X) := by rw [hT]; exact hIa.const_mul _
  obtain ⟨hDu_int, hDu_eq⟩ := piecewise_integral (c := cu) hX0.le hT_int
  have hu_le := inner_real_le ha hwu hwur hgu hDu_int (fun x hx => by
    have hx0 : 0 ≤ x := hx.le
    split_ifs with hxX
    · have hxI : x ∈ Icc 0 X := ⟨hx0, hxX⟩
      rw [hcu]
      exact weak_cold_u_pt (gw_pos a x) (gw_pos _ x) hmνX0 (gw_anti_x (by
          have hν0 : 0 < ν := by linarith [H.hν1]
          positivity) hx0 hxX)
        (gw_mul_ratio a ν x) hP0 hN (q1 x hxI).2 hGμP (t1 x hxI) (norm_nonneg _)
    · have hxX' : X < x := lt_of_not_ge hxX
      rw [hT]
      exact weak_ext_pt (gw_pos a x) hx0 (hext x hxX').1 hGP (t3 x hxX') (norm_nonneg _))
  -- the temperature pairing
  obtain ⟨hDv_int, hDv_eq⟩ := piecewise_integral (c := 2 * N * G) hX0.le hT_int
  have hv_le := inner_real_le ha hwv hwvr hgv hDv_int (fun x hx => by
    have hx0 : 0 ≤ x := hx.le
    split_ifs with hxX
    · have hxI : x ∈ Icc 0 X := ⟨hx0, hxX⟩
      have hm1 : gw a x ≤ 1 := by
        unfold gw; rw [exp_le_one_iff]
        have : 0 ≤ a * x ^ 2 := by positivity
        linarith
      exact amp_cold_v_pt (gw_pos a x) hm1 hx0 (le_trans hxX hX1) (q1 x hxI).1 hG (t2 x hxI)
        (norm_nonneg _)
    · have hxX' : X < x := lt_of_not_ge hxX
      rw [hT]
      exact weak_ext_pt (gw_pos a x) hx0 (hext x hxX').2 hGP (t4 x hxX') (norm_nonneg _))
  have hI : ∫ x in Ioi X, T x ≤ N * (G * P) * (2 * gw a X * M) := by
    rw [hT, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hIa_le (by positivity)
  refine (norm_add_le _ _).trans ?_
  rw [hDu_eq] at hu_le
  rw [hDv_eq] at hv_le
  linarith

/-- **Lemma `uc8:pairings`, `(uc8:pairD)` for the weak row**: with the bounds of
Lemma `uc8:weakrow` with size `N`, every field `g` satisfying the three inequalities of `(uc8:T9)`
with `C_GΔ` replaced by `G` has `|ψ_s(g)| ≤ 10¹⁴(1 + M₉)N(a + 1)⁸G`. -/
theorem weak_T9_core {a ν μ P Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHyp a ν μ P innerC0 Cq E F f f') (ha : 0 < a)
    {wu wv : Lp ℂ 2 (ouMeasure a)} (hwu : wu ∈ formDomain ha) (hwv : wv ∈ formDomain ha)
    (hwur : star wu = wu) (hwvr : star wv = wv) {N : ℝ} (hN : 0 ≤ N)
    (q1 : ∀ x ∈ Icc 0 (stripX P (-(100 * log P))),
      |(ouRep ha wv x).re| ≤ N ∧
      |(ouRep ha wu x).re| ≤ N * (gw (a * (ν⁻¹ - 1)) x + 1 / (P * gw a x)))
    (q2 : ∀ x ∈ Icc (stripX P (-(100 * log P))) (stripX P (100 * log P)),
      |(ouRep ha wu x).re| + |(ouRep ha wv x).re| ≤ N)
    (q3 : ∀ x ≥ stripX P (100 * log P),
      |(ouRep ha wv x).re| ≤ N * (1 + x) ∧ |(ouRep ha wu x).re| ≤ N * (1 + x) ^ 5)
    {g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} {gu gv : ℝ → ℂ}
    (hgu : (g.1 : ℝ → ℂ) =ᵐ[ouMeasure a] gu) (hgv : (g.2 : ℝ → ℂ) =ᵐ[ouMeasure a] gv)
    {G : ℝ} (hG : 0 ≤ G)
    (t1 : ∀ x ∈ Icc 0 (stripX P (-(100 * log P))), ‖gu x‖ ≤ G * (μ * P) / gw (a / ν) x)
    (t2 : ∀ x ∈ Icc 0 (stripX P (-(100 * log P))), ‖gv x‖ ≤ G * (1 + x ^ 2 / gw a x))
    (t3 : ∀ x, stripX P (-(100 * log P)) < x → ‖gu x‖ ≤ G * P * (1 + x) ^ 4)
    (t4 : ∀ x, stripX P (-(100 * log P)) < x → ‖gv x‖ ≤ G * P * (1 + x) ^ 4) :
    ‖inner ℂ wu g.1 + inner ℂ wv g.2‖ ≤
      10 ^ 14 * (1 + ∫ x in Ioi (0 : ℝ), (1 + x) ^ 9 * gw 1 x) * N * (a + 1) ^ 8 * G := by
  obtain ⟨hX0, hX1, hPm, -, hμm⟩ := cut_weights H
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  have hM0 : 0 ≤ ∫ x in Ioi (0 : ℝ), (1 + x) ^ 9 * gw 1 x :=
    setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 9) (gw_pos 1 x).le
  have hPμ := (DirectHyp.scale_facts H).2.2.1
  exact le_trans (weak_T9_gen H ha hwu hwv hwur hwvr hN q1 q2 q3 hgu hgv hG t1 t2 t3 t4)
    (weak_T9_arith ha.le hN hμ0 hP0 hG hM0 hX0.le hX1 (gw_pos a _).le (gw_pos _ _) hPm hPμ hμm)

/-! ### The amplitude row against a field with a cold weighted bound -/

/-- `|⟨w, g⟩| ≤ ∫_0^∞ D` whenever `m‖w‖‖g‖ ≤ D` on `(0, ∞)` for representatives. -/
lemma inner_le_dom {a : ℝ} {w g : Lp ℂ 2 (ouMeasure a)} {wf gf : ℝ → ℂ}
    (hw : (w : ℝ → ℂ) =ᵐ[ouMeasure a] wf) (hg : (g : ℝ → ℂ) =ᵐ[ouMeasure a] gf)
    {D : ℝ → ℝ} (hD : IntegrableOn D (Ioi 0))
    (hle : ∀ x, 0 < x → gw a x * (‖wf x‖ * ‖gf x‖) ≤ D x) :
    ‖inner ℂ w g‖ ≤ ∫ x in Ioi 0, D x := by
  rw [MeasureTheory.L2.inner_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_ouMeasure]
  have h1 : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), (w : ℝ → ℂ) x = wf x :=
    (ouMeasure_ac a).ae_le hw
  have h2 : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), (g : ℝ → ℂ) x = gf x :=
    (ouMeasure_ac a).ae_le hg
  have h3 : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), x ∈ Ioi (0 : ℝ) :=
    ae_restrict_mem measurableSet_Ioi
  refine integral_mono_of_nonneg
    (ae_of_all _ fun x => smul_nonneg (ouW_pos a x).le (norm_nonneg _)) hD ?_
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  have hx0 : (0 : ℝ) < x := hx3
  have hgw : ouW a x = gw a x := by rw [ouW_eq_exp]; rfl
  rw [hx1, hx2, smul_eq_mul, RCLike.inner_apply, norm_mul, RCLike.norm_conj, hgw]
  calc _ = gw a x * (‖wf x‖ * ‖gf x‖) := by ring
    _ ≤ D x := hle x hx0

/-- `m_ν/m = h⁻¹`. -/
lemma gw_ratio_eq_inv_hRat (a ν x : ℝ) : gw (a / ν) x / gw a x = 1 / hRat a ν x := by
  rw [← gw_div_hRat a ν x]
  have h1 := gw_pos a x
  have h2 : 0 < hRat a ν x := expSq_pos _ _
  field_simp

/-- `m_ν²/m = e^{−(2a/ν − a)x²/2}`. -/
lemma gw_sq_div (a ν x : ℝ) : gw (a / ν) x ^ 2 / gw a x = gw (2 * (a / ν) - a) x := by
  unfold gw
  rw [sq, ← exp_add, ← Real.exp_sub]
  congr 1; ring

/-- `1/m(x) ≤ 120P` on `[0, 1]` under `DirectHyp`. -/
lemma inv_gw_le {a ν μ P c₀ Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHyp a ν μ P c₀ Cq E F f f') {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 / gw a x ≤ 120 * P := by
  have ha0 : 0 ≤ a := by linarith [H.ha]
  have h1 : gw a 1 ≤ gw a x := gw_anti_x ha0 hx0 hx1
  have h2 : gw a 1 = exp (-(a / 2)) := by unfold gw; congr 1; ring
  have h3 := H.hm1.1
  have hP0 : 0 < P := by
    by_contra hneg
    have : P * exp (-(a / 2)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hneg) (exp_pos _).le
    linarith
  rw [div_le_iff₀ (gw_pos a x)]
  rw [h2] at h1
  nlinarith

section AmpProfile

variable {a ν μ P Cq : ℝ} {E F f f' : ℝ → ℝ}

set_option maxHeartbeats 8000000 in
/-- **The amplitude row against a field with a cold weighted bound** (the profile pairings of
Lemma `uc8:pairings`): with the pointwise bounds of `ampadjv4:theorem` in the abstract form of
`amp_T9_gen`, for every field `V` with `m_ν|V_u| ≤ K₁` on `[0, x_c]`:
`|ψ(V)| ≤ R_J‖V_u‖ + |c|(2K₁ + R_e‖V_u‖) + R_v‖V_v‖` whenever
`R_J² ≥ 120PB₁² + 2m(x_c)M₂B₂² ≥ ‖J‖²`, `R_e² ≥ 2e^{−(2a/ν−a)x_c²/2}M₂ ≥ ‖1_{x>x_c}H₀‖²`,
`R_v² ≥ B₃² + 2m(x_c)M₂B₄² ≥ ‖ψ_v‖²`, `M₂ = ∫_0^∞(1 + x)²e^{−x²/2}`. -/
theorem amp_profile_gen (H : DirectHyp a ν μ P innerC0 Cq E F f f') (ha : 0 < a)
    {wu wv : ouDomain ha} (hwur : star (wu : Lp ℂ 2 (ouMeasure a)) = wu)
    (hwvr : star (wv : Lp ℂ 2 (ouMeasure a)) = wv) {B1 B2 B3 B4 B5 : ℝ}
    (p1 : ∀ x ∈ Icc 0 (stripX P (-(100 * log P))),
      gw a x * |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re -
        (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) 0).re * (f x / f 0) / hRat a ν x| ≤ B1)
    (p2 : ∀ x, stripX P (-(100 * log P)) < x →
      |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re -
        (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) 0).re * (f x / f 0) / hRat a ν x| ≤ B2 * (1 + x))
    (p3 : ∀ x ∈ Icc 0 (stripX P (-(100 * log P))),
      |(ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re| ≤ B3)
    (p4 : ∀ x ≥ stripX P (-(100 * log P)),
      |(ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re| ≤ B4 * (1 + x))
    (p5 : |(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) 0).re| ≤ B5)
    {V : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)} {Vu : ℝ → ℂ}
    (hVu : (V.1 : ℝ → ℂ) =ᵐ[ouMeasure a] Vu) {K₁ : ℝ}
    (c1 : ∀ x ∈ Icc 0 (stripX P (-(100 * log P))), gw (a / ν) x * ‖Vu x‖ ≤ K₁)
    {Rj Re Rv : ℝ} (hRj0 : 0 ≤ Rj) (hRe0 : 0 ≤ Re) (hRv0 : 0 ≤ Rv)
    (hRj : B1 ^ 2 * (120 * P) + B2 ^ 2 * (2 * gw a (stripX P (-(100 * log P))) *
          ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x) ≤ Rj ^ 2)
    (hRe : 2 * gw (2 * (a / ν) - a) (stripX P (-(100 * log P))) *
          ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x ≤ Re ^ 2)
    (hRv : B3 ^ 2 + B4 ^ 2 * (2 * gw a (stripX P (-(100 * log P))) *
          ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x) ≤ Rv ^ 2) :
    ‖inner ℂ (wu : Lp ℂ 2 (ouMeasure a)) V.1 + inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) V.2‖ ≤
      Rj * ‖V.1‖ + B5 * (2 * K₁ + Re * ‖V.1‖) + Rv * ‖V.2‖ := by
  obtain ⟨hX0, hX1, -, -, -⟩ := cut_weights H
  obtain ⟨X, hXdef⟩ : ∃ X, X = stripX P (-(100 * log P)) := ⟨_, rfl⟩
  rw [← hXdef] at hX0 hX1 p1 p2 p3 p4 c1 hRj hRe hRv
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have ha1 : 1 ≤ a := by linarith [H.ha]
  have hν0 : 0 < ν := by linarith [H.hν1]
  have haν : a ≤ a / ν := by rw [le_div_iff₀ hν0]; nlinarith [H.hν2, H.hν1]
  have hb2 : 1 ≤ 2 * (a / ν) - a := by linarith
  obtain ⟨M, hMdef⟩ : ∃ M, M = ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * gw 1 x := ⟨_, rfl⟩
  rw [← hMdef] at hRj hRe hRv
  obtain ⟨hIa, hIa_le⟩ := ext_moment ha1 hX0.le hX1 2
  obtain ⟨hIb, hIb_le⟩ := ext_moment hb2 hX0.le hX1 2
  rw [← hMdef] at hIa_le hIb_le
  have hK₁ : 0 ≤ K₁ :=
    le_trans (mul_nonneg (gw_pos _ _).le (norm_nonneg _)) (c1 0 ⟨le_rfl, hX0.le⟩)
  have hB5 : 0 ≤ B5 := le_trans (abs_nonneg _) p5
  -- the natural column `H₀ = (m_ν/m)f/f(0)`
  obtain ⟨u0, hu0⟩ : ∃ c, c = (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) 0).re := ⟨_, rfl⟩
  rw [← hu0] at p1 p2 p5
  have hUc : ContinuousOn (fun x => f x / f 0) (Ici 0) := H.hfc.div_const _
  have hUb : ∀ x, 0 < x → |f x / f 0| ≤ 1 + x := fun x hx => by
    obtain ⟨h1, h2⟩ := f_ratio_le H hx.le
    rw [abs_of_nonneg h1]; exact h2
  have hh0m := memLp_complex (memLp_h0 ha hν0 H.hν2.le hUc hUb)
  obtain ⟨h₀, hh₀⟩ : ∃ h : Lp ℂ 2 (ouMeasure a), h = hh0m.toLp _ := ⟨_, rfl⟩
  have hh0r : (h₀ : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((gw (a / ν) x / gw a x * (f x / f 0) : ℝ) : ℂ) := by
    rw [hh₀]; exact hh0m.coeFn_toLp
  -- the remainder `J = ψ_u − cH₀`
  obtain ⟨j, hjdef⟩ : ∃ j : Lp ℂ 2 (ouMeasure a), j = (wu : Lp ℂ 2 (ouMeasure a)) -
      ((u0 : ℝ) : ℂ) • h₀ := ⟨_, rfl⟩
  have hj : (j : ℝ → ℂ) =ᵐ[ouMeasure a] fun x =>
      (((ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re - u0 * (f x / f 0) / hRat a ν x : ℝ) : ℂ) := by
    rw [hjdef]
    filter_upwards [Lp.coeFn_sub (wu : Lp ℂ 2 (ouMeasure a)) (((u0 : ℝ) : ℂ) • h₀),
      Lp.coeFn_smul ((u0 : ℝ) : ℂ) h₀, real_rep ha wu hwur, hh0r] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul, gw_ratio_eq_inv_hRat]
    push_cast; ring
  have hjn : ‖j‖ ^ 2 ≤ B1 ^ 2 * (120 * P) + B2 ^ 2 * (2 * gw a X * M) := by
    rw [norm_sq_of_real_rep j hj]
    obtain ⟨T, hT⟩ : ∃ T : ℝ → ℝ, T = fun x => B2 ^ 2 * ((1 + x) ^ 2 * gw a x) := ⟨_, rfl⟩
    have hTi : IntegrableOn T (Ioi X) := by rw [hT]; exact hIa.const_mul _
    obtain ⟨hDi, hDe⟩ := piecewise_integral (c := B1 ^ 2 * (120 * P)) hX0.le hTi
    have hle : ∫ x in Ioi 0, gw a x * ((ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re -
        u0 * (f x / f 0) / hRat a ν x) ^ 2 ≤
        ∫ x in Ioi 0, (if x ≤ X then B1 ^ 2 * (120 * P) else T x) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (gw_pos a x).le
        (sq_nonneg _)) hDi ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : (0 : ℝ) < x := hx
      split_ifs with hxX
      · have h1 := p1 x ⟨hx0.le, hxX⟩
        have hinv := inv_gw_le H hx0.le (le_trans hxX hX1)
        have hg := gw_pos a x
        obtain ⟨J, hJ⟩ : ∃ J, J = (ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re -
            u0 * (f x / f 0) / hRat a ν x := ⟨_, rfl⟩
        rw [← hJ] at h1 ⊢
        have e : gw a x * J ^ 2 = (gw a x * |J|) ^ 2 * (1 / gw a x) := by
          rw [mul_pow, sq_abs]; field_simp
        rw [e]
        have hB1 : 0 ≤ B1 := le_trans (by positivity) h1
        have h2 : (gw a x * |J|) ^ 2 ≤ B1 ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        exact mul_le_mul h2 hinv (by positivity) (sq_nonneg _)
      · have hxX' : X < x := lt_of_not_ge hxX
        have h1 := p2 x hxX'
        rw [hT]
        have h2 : ((ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re - u0 * (f x / f 0) /
            hRat a ν x) ^ 2 ≤ (B2 * (1 + x)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have h3 := mul_le_mul_of_nonneg_left h2 (gw_pos a x).le
        calc _ ≤ gw a x * (B2 * (1 + x)) ^ 2 := h3
          _ = B2 ^ 2 * ((1 + x) ^ 2 * gw a x) := by ring
    rw [hDe] at hle
    have hTle : ∫ x in Ioi X, T x ≤ B2 ^ 2 * (2 * gw a X * M) := by
      rw [hT, integral_const_mul]
      exact mul_le_mul_of_nonneg_left hIa_le (sq_nonneg _)
    have hc : B1 ^ 2 * (120 * P) * X ≤ B1 ^ 2 * (120 * P) :=
      mul_le_of_le_one_right (by positivity) hX1
    linarith
  -- the temperature density
  have hvn : ‖(wv : Lp ℂ 2 (ouMeasure a))‖ ^ 2 ≤ B3 ^ 2 + B4 ^ 2 * (2 * gw a X * M) := by
    rw [norm_sq_of_real_rep _ (real_rep ha wv hwvr)]
    obtain ⟨T, hT⟩ : ∃ T : ℝ → ℝ, T = fun x => B4 ^ 2 * ((1 + x) ^ 2 * gw a x) := ⟨_, rfl⟩
    have hTi : IntegrableOn T (Ioi X) := by rw [hT]; exact hIa.const_mul _
    obtain ⟨hDi, hDe⟩ := piecewise_integral (c := B3 ^ 2) hX0.le hTi
    have hle : ∫ x in Ioi 0, gw a x * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re ^ 2 ≤
        ∫ x in Ioi 0, (if x ≤ X then B3 ^ 2 else T x) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (gw_pos a x).le
        (sq_nonneg _)) hDi ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : (0 : ℝ) < x := hx
      split_ifs with hxX
      · have h1 := p3 x ⟨hx0.le, hxX⟩
        have hm1 : gw a x ≤ 1 := by
          unfold gw; rw [exp_le_one_iff]
          have : 0 ≤ a * x ^ 2 := by positivity
          linarith
        have h2 : (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re ^ 2 ≤ B3 ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have h3 := sq_nonneg (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re
        calc gw a x * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re ^ 2 ≤
            1 * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re ^ 2 :=
              mul_le_mul_of_nonneg_right hm1 h3
          _ ≤ B3 ^ 2 := by rw [one_mul]; exact h2
      · have hxX' : X < x := lt_of_not_ge hxX
        have h1 := p4 x hxX'.le
        rw [hT]
        have h2 : (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re ^ 2 ≤ (B4 * (1 + x)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have h3 := mul_le_mul_of_nonneg_left h2 (gw_pos a x).le
        calc _ ≤ gw a x * (B4 * (1 + x)) ^ 2 := h3
          _ = B4 ^ 2 * ((1 + x) ^ 2 * gw a x) := by ring
    rw [hDe] at hle
    have hTle : ∫ x in Ioi X, T x ≤ B4 ^ 2 * (2 * gw a X * M) := by
      rw [hT, integral_const_mul]
      exact mul_le_mul_of_nonneg_left hIa_le (sq_nonneg _)
    have hc : B3 ^ 2 * X ≤ B3 ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hX1
    linarith
  -- splitting `H₀` at the cut
  have hχc : ∀ x, |Set.indicator (Iic X) (fun _ => (1 : ℝ)) x| ≤ 1 := fun x => by
    by_cases hx : x ∈ Iic X <;> simp [Set.indicator, hx]
  have hχe : ∀ x, |Set.indicator (Ioi X) (fun _ => (1 : ℝ)) x| ≤ 1 := fun x => by
    by_cases hx : x ∈ Ioi X <;> simp [Set.indicator, hx]
  obtain ⟨Mc, hMc⟩ : ∃ T : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a),
      T = mulOp (Set.indicator (Iic X) (fun _ => (1 : ℝ)))
        (measurable_const.indicator measurableSet_Iic) zero_le_one hχc := ⟨_, rfl⟩
  obtain ⟨Me, hMe⟩ : ∃ T : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a),
      T = mulOp (Set.indicator (Ioi X) (fun _ => (1 : ℝ)))
        (measurable_const.indicator measurableSet_Ioi) zero_le_one hχe := ⟨_, rfl⟩
  have hMc_ae : (Mc h₀ : ℝ → ℂ) =ᵐ[ouMeasure a] fun x =>
      ((Set.indicator (Iic X) (fun _ => (1 : ℝ)) x : ℝ) : ℂ) * h₀ x := by
    rw [hMc]; exact mulOp_ae _ _ _ _ h₀
  have hMe_ae : (Me h₀ : ℝ → ℂ) =ᵐ[ouMeasure a] fun x =>
      ((Set.indicator (Ioi X) (fun _ => (1 : ℝ)) x : ℝ) : ℂ) * h₀ x := by
    rw [hMe]; exact mulOp_ae _ _ _ _ h₀
  have hsplit : h₀ = Mc h₀ + Me h₀ := by
    apply Lp.ext
    filter_upwards [hMc_ae, hMe_ae, Lp.coeFn_add (Mc h₀) (Me h₀)] with x h1 h2 h3
    rw [h3, Pi.add_apply, h1, h2]
    by_cases hx : x ≤ X
    · have hx' : x ∉ Ioi X := fun h => absurd hx (not_le.2 h)
      simp [Set.indicator, hx, hx']
    · have hx' : x ∈ Ioi X := lt_of_not_ge hx
      simp [Set.indicator, hx, hx']
  -- the cold part of `H₀(V)`
  have hcold : ‖inner ℂ (Mc h₀) V.1‖ ≤ 2 * K₁ := by
    have hrep : (Mc h₀ : ℝ → ℂ) =ᵐ[ouMeasure a] fun x =>
        ((Set.indicator (Iic X) (fun _ => (1 : ℝ)) x *
          (gw (a / ν) x / gw a x * (f x / f 0)) : ℝ) : ℂ) := by
      filter_upwards [hMc_ae, hh0r] with x h1 h2
      rw [h1, h2]; push_cast; ring
    have hzero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi X) := integrableOn_zero
    obtain ⟨hDi, hDe⟩ := piecewise_integral (c := 2 * K₁) (T := fun _ => (0 : ℝ)) hX0.le hzero
    have h := inner_le_dom hrep hVu hDi (fun x hx => by
      split_ifs with hxX
      · have hxI : x ∈ Iic X := hxX
        rw [Set.indicator_of_mem hxI, one_mul, Complex.norm_real, Real.norm_eq_abs]
        obtain ⟨hr0, hr1⟩ := f_ratio_le H hx.le
        have hgr : 0 ≤ gw (a / ν) x / gw a x * (f x / f 0) :=
          mul_nonneg (div_nonneg (gw_pos _ _).le (gw_pos _ _).le) hr0
        rw [abs_of_nonneg hgr]
        have hc1 := c1 x ⟨hx.le, hxX⟩
        have e : gw a x * (gw (a / ν) x / gw a x * (f x / f 0) * ‖Vu x‖) =
            (f x / f 0) * (gw (a / ν) x * ‖Vu x‖) := by
          have := gw_pos a x
          field_simp
        rw [e]
        have hr2 : f x / f 0 ≤ 2 := by linarith [le_trans hxX hX1]
        exact mul_le_mul hr2 hc1 (mul_nonneg (gw_pos _ _).le (norm_nonneg _)) (by norm_num)
      · have hxI : x ∉ Iic X := hxX
        rw [Set.indicator_of_notMem hxI, zero_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_zero, zero_mul, mul_zero])
    rw [hDe, setIntegral_const, smul_zero, add_zero] at h
    calc _ ≤ 2 * K₁ * X := h
      _ ≤ 2 * K₁ := mul_le_of_le_one_right (by positivity) hX1
  -- the exterior part of `H₀`
  have hext : ‖Me h₀‖ ^ 2 ≤ 2 * gw (2 * (a / ν) - a) X * M := by
    rw [hMe, AgmonScalar.norm_mulOp_sq, integral_ouMeasure]
    obtain ⟨hDi, hDe⟩ := piecewise_integral (c := 0) hX0.le hIb
    have hle : ∫ x in Ioi 0, ouW a x • (Set.indicator (Ioi X) (fun _ => (1 : ℝ)) x ^ 2 *
        ‖(h₀ : ℝ → ℂ) x‖ ^ 2) ≤
        ∫ x in Ioi 0, (if x ≤ X then 0 else (1 + x) ^ 2 * gw (2 * (a / ν) - a) x) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => smul_nonneg (ouW_pos a x).le
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hDi ?_
      have h1 : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), (h₀ : ℝ → ℂ) x =
          ((gw (a / ν) x / gw a x * (f x / f 0) : ℝ) : ℂ) := (ouMeasure_ac a).ae_le hh0r
      filter_upwards [h1, ae_restrict_mem measurableSet_Ioi] with x hx1 hx
      have hx0 : (0 : ℝ) < x := hx
      rw [hx1, Complex.norm_real, Real.norm_eq_abs, sq_abs, smul_eq_mul, ouW_eq_gw]
      split_ifs with hxX
      · have hxI : x ∉ Ioi X := fun h => absurd hxX (not_le.2 h)
        rw [Set.indicator_of_notMem hxI]; simp
      · have hxI : x ∈ Ioi X := lt_of_not_ge hxX
        rw [Set.indicator_of_mem hxI, one_pow, one_mul]
        obtain ⟨hr0, hr1⟩ := f_ratio_le H hx0.le
        have hg := gw_pos a x
        have e : gw a x * (gw (a / ν) x / gw a x * (f x / f 0)) ^ 2 =
            (gw (a / ν) x ^ 2 / gw a x) * (f x / f 0) ^ 2 := by field_simp
        rw [e, gw_sq_div]
        have h2 : (f x / f 0) ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hr0 hr1 2
        calc gw (2 * (a / ν) - a) x * (f x / f 0) ^ 2 ≤ gw (2 * (a / ν) - a) x * (1 + x) ^ 2 :=
              mul_le_mul_of_nonneg_left h2 (gw_pos _ _).le
          _ = (1 + x) ^ 2 * gw (2 * (a / ν) - a) x := by ring
    rw [hDe, zero_mul, zero_add] at hle
    linarith
  -- assembly
  have hwu_eq : (wu : Lp ℂ 2 (ouMeasure a)) = j + ((u0 : ℝ) : ℂ) • (Mc h₀ + Me h₀) := by
    rw [← hsplit, hjdef]; abel
  have hinner : inner ℂ (wu : Lp ℂ 2 (ouMeasure a)) V.1 = inner ℂ j V.1 +
      (u0 : ℂ) * (inner ℂ (Mc h₀) V.1 + inner ℂ (Me h₀) V.1) := by
    rw [hwu_eq, inner_add_left, inner_smul_left, inner_add_left, Complex.conj_ofReal]
  rw [hinner]
  have hsq_le : ∀ {t R : ℝ}, 0 ≤ t → 0 ≤ R → t ^ 2 ≤ R ^ 2 → t ≤ R := fun ht hR h =>
    (pow_le_pow_iff_left₀ ht hR (by norm_num : (2 : ℕ) ≠ 0)).1 h
  have hjn' : ‖j‖ ≤ Rj := hsq_le (norm_nonneg _) hRj0 (hjn.trans hRj)
  have hvn' : ‖(wv : Lp ℂ 2 (ouMeasure a))‖ ≤ Rv := hsq_le (norm_nonneg _) hRv0 (hvn.trans hRv)
  have hext' : ‖Me h₀‖ ≤ Re := hsq_le (norm_nonneg _) hRe0 (hext.trans hRe)
  have t1 : ‖inner ℂ j V.1‖ ≤ Rj * ‖V.1‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hjn' (norm_nonneg _))
  have t2 : ‖inner ℂ (Me h₀) V.1‖ ≤ Re * ‖V.1‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hext' (norm_nonneg _))
  have t3 : ‖inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) V.2‖ ≤ Rv * ‖V.2‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hvn' (norm_nonneg _))
  have t4 : ‖(u0 : ℂ) * (inner ℂ (Mc h₀) V.1 + inner ℂ (Me h₀) V.1)‖ ≤
      B5 * (2 * K₁ + Re * ‖V.1‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul p5 ((norm_add_le _ _).trans (add_le_add hcold t2)) (norm_nonneg _) hB5
  calc _ ≤ ‖inner ℂ j V.1 + (u0 : ℂ) * (inner ℂ (Mc h₀) V.1 + inner ℂ (Me h₀) V.1)‖ +
        ‖inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) V.2‖ := norm_add_le _ _
    _ ≤ ‖inner ℂ j V.1‖ + ‖(u0 : ℂ) * (inner ℂ (Mc h₀) V.1 + inner ℂ (Me h₀) V.1)‖ +
        ‖inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) V.2‖ := by
          gcongr; exact norm_add_le _ _
    _ ≤ _ := by linarith

end AmpProfile

/-! ### The burning rows -/

/-- **The burning pairing** `|ψ(C_rh)| ≤ ‖C_r^*ψ‖‖h‖`: for a real row with densities `ψ_u, ψ_v`,
`C_rh = (−Vh, LVh)` with `V² ≤ E` on `(0, ∞)`, and `‖C_r^*ψ‖² ≤ ∫_0^∞ mE(−ψ_u + Lψ_v)²`. -/
lemma burn_pair_le {a : ℝ} (ha : 0 < a) {wu wv : ouDomain ha}
    (hwur : star (wu : Lp ℂ 2 (ouMeasure a)) = wu) (hwvr : star (wv : Lp ℂ 2 (ouMeasure a)) = wv)
    {V : ℝ → ℝ} (hV : Measurable V) {KV : ℝ} (hK0 : 0 ≤ KV) (hK : ∀ x, |V x| ≤ KV)
    {E : ℝ → ℝ} (hVE : ∀ x, 0 < x → V x ^ 2 ≤ E x) (L : ℝ)
    (hI : IntegrableOn (fun x => gw a x * E x * (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
      L * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2) (Ioi 0))
    (h : Lp ℂ 2 (ouMeasure a)) :
    ‖inner ℂ (wu : Lp ℂ 2 (ouMeasure a)) (-(mulOp V hV hK0 hK h)) +
        inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) ((L : ℂ) • mulOp V hV hK0 hK h)‖ ≤
      √(∫ x in Ioi 0, gw a x * E x * (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
        L * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2) * ‖h‖ := by
  obtain ⟨k, hkdef⟩ : ∃ k : Lp ℂ 2 (ouMeasure a), k = -(wu : Lp ℂ 2 (ouMeasure a)) +
      (L : ℂ) • (wv : Lp ℂ 2 (ouMeasure a)) := ⟨_, rfl⟩
  have hid : inner ℂ (wu : Lp ℂ 2 (ouMeasure a)) (-(mulOp V hV hK0 hK h)) +
      inner ℂ (wv : Lp ℂ 2 (ouMeasure a)) ((L : ℂ) • mulOp V hV hK0 hK h) =
      inner ℂ (mulOp V hV hK0 hK k) h := by
    rw [inner_neg_right, inner_smul_right, inner_mulOp, inner_mulOp, hkdef, map_add, map_neg,
      map_smul, inner_add_left, inner_neg_left, inner_smul_left, Complex.conj_ofReal]
  rw [hid]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  -- the representative of `k`
  have hk : (k : ℝ → ℂ) =ᵐ[ouMeasure a] fun x =>
      (((-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
        L * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re : ℝ)) : ℂ) := by
    rw [hkdef]
    filter_upwards [Lp.coeFn_add (-(wu : Lp ℂ 2 (ouMeasure a)))
        ((L : ℂ) • (wv : Lp ℂ 2 (ouMeasure a))),
      Lp.coeFn_neg (wu : Lp ℂ 2 (ouMeasure a)), Lp.coeFn_smul (L : ℂ) (wv : Lp ℂ 2 (ouMeasure a)),
      real_rep ha wu hwur, real_rep ha wv hwvr] with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, Pi.neg_apply, Pi.smul_apply, h4, h5, smul_eq_mul]
    push_cast; ring
  have hsq := AgmonScalar.norm_mulOp_sq V hV hK0 hK k
  have hsq2 : ‖mulOp V hV hK0 hK k‖ ^ 2 ≤
      ∫ x in Ioi 0, gw a x * E x * (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
        L * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2 := by
    rw [hsq]
    have e1 : ∫ x, V x ^ 2 * ‖(k : ℝ → ℂ) x‖ ^ 2 ∂(ouMeasure a) =
        ∫ x, V x ^ 2 * (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
          L * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2 ∂(ouMeasure a) := by
      refine integral_congr_ae ?_
      filter_upwards [hk] with x hx
      rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [e1, integral_ouMeasure]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) hI ?_
    · exact smul_nonneg (ouW_pos a x).le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [smul_eq_mul, ouW_eq_gw]
      have hx0 : (0 : ℝ) < x := hx
      have h1 := hVE x hx0
      have h2 := sq_nonneg (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
        L * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re)
      have h3 := gw_pos a x
      have : V x ^ 2 * (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
          L * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2 ≤
          E x * (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
          L * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2 := mul_le_mul_of_nonneg_right h1 h2
      calc gw a x * (V x ^ 2 * (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
            L * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2) ≤
          gw a x * (E x * (-(ouRep ha (wu : Lp ℂ 2 (ouMeasure a)) x).re +
            L * (ouRep ha (wv : Lp ℂ 2 (ouMeasure a)) x).re) ^ 2) :=
            mul_le_mul_of_nonneg_left this h3.le
        _ = _ := by ring
  calc ‖mulOp V hV hK0 hK k‖ = √(‖mulOp V hV hK0 hK k‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt hsq2

/-- `√(Ky) ≤ (1 + K)y` for `K ≥ 0`, `y ≥ 1`. -/
lemma sqrt_le_poly {K y : ℝ} (hK : 0 ≤ K) (hy : 1 ≤ y) : √(K * y) ≤ (1 + K) * y := by
  have h1 : 1 ≤ (1 + K) * y := by nlinarith
  have h2 : K * y ≤ (1 + K) * y := by nlinarith
  calc √(K * y) ≤ √((1 + K) * y) := Real.sqrt_le_sqrt h2
    _ ≤ (1 + K) * y := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith

/-! ### The constructed family -/

/-- **The three inequalities of `(uc8:T9)`** with `C_GΔ` replaced by `G`, at the cold cut
`x_c = x(−100 log P)`: `|g_u| ≤ GμP/m_ν`, `|g_v| ≤ G(1 + x²/m)` on `[0, x_c]` and
`|g_u|, |g_v| ≤ GP(1 + x)⁴` beyond `x_c`. -/
def T9Bound (a ν μ P G : ℝ) (gu gv : ℝ → ℂ) : Prop :=
  (∀ x ∈ Icc 0 (stripX P (-(100 * log P))),
    ‖gu x‖ ≤ G * (μ * P) / gw (a / ν) x ∧ ‖gv x‖ ≤ G * (1 + x ^ 2 / gw a x)) ∧
  (∀ x, stripX P (-(100 * log P)) < x →
    ‖gu x‖ ≤ G * P * (1 + x) ^ 4 ∧ ‖gv x‖ ≤ G * P * (1 + x) ^ 4)

/-- Monotonicity of `c(a + 1)^k` in `c` and `k` (`a ≥ 0`). -/
lemma poly_mono {a c c' : ℝ} {k k' : ℕ} (ha : 0 ≤ a) (hc : c ≤ c') (hc0 : 0 ≤ c) (hk : k ≤ k') :
    c * (a + 1) ^ k ≤ c' * (a + 1) ^ k' := by
  obtain ⟨A, hA⟩ : ∃ A, A = a + 1 := ⟨_, rfl⟩
  rw [← hA]
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  exact mul_le_mul hc (pow_le_pow_right₀ hA1 hk) (pow_nonneg (by linarith) _) (le_trans hc0 hc)

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **Lemma `uc8:pairings`, `(uc8:pairD)`, for the constructed family**: for all `K_A, K_N`
there are `C, k` such that for all large `β` the actual weak row `ψ_s` (`WeakRowData`,
`λ_s < 0`) and every actual amplitude row `ψ_amp` (`AmpRowData` with `‖ψ_amp‖ ≤ K_N(a + 1)¹⁹`,
`|λ_amp| ≤ K_A(a + 1)²¹μ`) satisfy, at the scale `P` of `DirectHyp`, for every field `g` whose
representatives satisfy the three inequalities of `(uc8:T9)` with `C_GΔ` replaced by `G`:
`|ψ_s(g)| ≤ C(a + 1)^kG` and `|ψ_amp(g)| ≤ C(a + 1)^kμPG`. -/
theorem uc8_pairD_family (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) (KA KN : ℝ) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamS : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha) (Pd : ℝ),
        WeakRowData K K' ν N₀ β hν1 hν2 ha P lamS φ ψ wu wv ∧ lamS < 0 ∧
        DirectHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Pd innerC0 Cq
          (profE K K' β ν (mZero K K' β ν))
          (fun x => profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0))
          (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
        (∀ (g : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) (gu gv : ℝ → ℂ) (G : ℝ), 0 ≤ G →
          (g.1 : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] gu →
          (g.2 : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] gv →
          T9Bound (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Pd G gu gv →
          ‖ψ g‖ ≤ C * ((mZero K K' β ν).2.2.2.1 + 1) ^ k * G) ∧
        (∀ (P' : CoupledProfile) (lamA : ℝ) (φ' : (ouDomain ha).prod (ouDomain ha))
          (ψ' : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu' wv' : ouDomain ha),
          AmpRowData K K' ν N₀ β hν1 hν2 ha P' lamA φ' ψ' wu' wv' →
          ‖ψ'‖ ≤ KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 →
          |lamA| ≤ KA * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * famMu K K' ν β →
          ∀ (g : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) (gu gv : ℝ → ℂ) (G : ℝ), 0 ≤ G →
          (g.1 : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] gu →
          (g.2 : ℝ → ℂ) =ᵐ[ouMeasure (mZero K K' β ν).2.2.2.1] gv →
          T9Bound (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) Pd G gu gv →
          ‖ψ' g‖ ≤ C * ((mZero K K' β ν).2.2.2.1 + 1) ^ k * (famMu K K' ν β * Pd) * G) := by
  obtain ⟨Cq, hCq, Kw, -, Kb, Kn, kb, kn, βW, hW⟩ := weak_row_family hF hν1 hν2 hN₀
  obtain ⟨Kd, hKd, βA, hA⟩ := amp_pointwise_family hF (N₀ := N₀) hν1 hν2 hCq KA KN
  obtain ⟨M9, hM9⟩ : ∃ M, M = ∫ x in Ioi (0 : ℝ), (1 + x) ^ 9 * gw 1 x := ⟨_, rfl⟩
  obtain ⟨M5, hM5⟩ : ∃ M, M = ∫ x in Ioi (0 : ℝ), (1 + x) ^ 5 * gw 1 x := ⟨_, rfl⟩
  have hM90 : 0 ≤ M9 := by
    rw [hM9]; exact setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 9) (gw_pos 1 x).le
  have hM50 : 0 ≤ M5 := by
    rw [hM5]; exact setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) 5) (gw_pos 1 x).le
  obtain ⟨Kn', hKn'0, hKn'⟩ : ∃ x : ℝ, 0 ≤ x ∧ Kn ≤ x := ⟨max Kn 0, le_max_right _ _, le_max_left _ _⟩
  refine ⟨Cq, hCq, 10 ^ 14 * (1 + M9 + M5) * (Kn' + Kd), by positivity, kn + 270,
    max βW βA, fun β hβ => ?_⟩
  obtain ⟨ha, P, lamS, φ, ψ, wu, wv, Pd, D, -, hlamS, H, -, -, q1, q2, q3⟩ :=
    hW β (le_trans (le_max_left _ _) hβ)
  refine ⟨ha, P, lamS, φ, ψ, wu, wv, Pd, D, hlamS, H, ?_, ?_⟩
  · intro g gu gv G hG hgu hgv hT
    have hN0 : 0 ≤ Kn * ((mZero K K' β ν).2.2.2.1 + 1) ^ kn :=
      le_trans (abs_nonneg _) (q1 0 ⟨le_rfl, (xi_minus_facts H).1⟩).1
    have h := weak_T9_core H ha (mem_formDomain_of_ouDomain ha wu)
      (mem_formDomain_of_ouDomain ha wv) D.hwu D.hwv hN0 q1 (fun x hx => (q2 x hx).1) q3
      hgu hgv hG (fun x hx => (hT.1 x hx).1) (fun x hx => (hT.1 x hx).2)
      (fun x hx => (hT.2 x hx).1) (fun x hx => (hT.2 x hx).2)
    rw [← D.hrep g] at h
    rw [← hM9] at h
    refine h.trans ?_
    have hA1 : 1 ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith only [ha]
    have hKn0 : 0 ≤ Kn := by
      by_contra hneg
      have : Kn * ((mZero K K' β ν).2.2.2.1 + 1) ^ kn < 0 :=
        mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (pow_pos (by linarith only [hA1]) _)
      exact absurd hN0 (not_le.2 this)
    generalize (mZero K K' β ν).2.2.2.1 + 1 = A at hA1 ⊢
    have e1 : 10 ^ 14 * (1 + M9) * (Kn * A ^ kn) * A ^ 8 * G =
        (10 ^ 14 * (1 + M9) * Kn) * A ^ (kn + 8) * G := by
      rw [pow_add]; ring
    rw [e1]
    apply mul_le_mul_of_nonneg_right _ hG
    have h1 : 1 + M9 ≤ 1 + M9 + M5 := by linarith only [hM50]
    have h2 : Kn ≤ Kn' + Kd := by linarith only [hKn', hKd]
    have h3 := mul_le_mul h1 h2 hKn0 (by linarith only [hM90, hM50])
    have hc : 10 ^ 14 * (1 + M9) * Kn ≤ 10 ^ 14 * (1 + M9 + M5) * (Kn' + Kd) := by
      linarith only [h3]
    exact mul_le_mul hc (pow_le_pow_right₀ hA1 (by omega)) (pow_nonneg (by linarith only [hA1]) _)
      (by positivity)
  · intro P' lamA φ' ψ' wu' wv' D' hψ' hlam' g gu gv G hG hgu hgv hT
    obtain ⟨p1, p2, p3, p4, p5⟩ := hA β (le_trans (le_max_right _ _) hβ) ha P' lamA φ' ψ' wu' wv'
      D' hψ' hlam' Pd H
    have h := amp_T9_core H ha (mem_formDomain_of_ouDomain ha wu')
      (mem_formDomain_of_ouDomain ha wv') D'.hwu D'.hwv hKd p1 p2 p3 p4 p5 hgu hgv hG
      (fun x hx => (hT.1 x hx).1) (fun x hx => (hT.1 x hx).2)
      (fun x hx => (hT.2 x hx).1) (fun x hx => (hT.2 x hx).2)
    rw [← D'.hrep g] at h
    rw [← hM5] at h
    refine h.trans ?_
    have hA1 : 1 ≤ (mZero K K' β ν).2.2.2.1 + 1 := by linarith only [ha]
    have hμP : 0 ≤ famMu K K' ν β * Pd := by
      have hPl := P_large H.ha H.hPa.1
      have hμ0 : 0 ≤ famMu K K' ν β := le_trans (by positivity) H.hμ.1
      exact mul_nonneg hμ0 (by linarith only [hPl])
    generalize (mZero K K' β ν).2.2.2.1 + 1 = A at hA1 ⊢
    generalize famMu K K' ν β * Pd = Q at hμP ⊢
    have e1 : 10 ^ 14 * (1 + M5) * Kd * A ^ 262 * Q * G =
        (10 ^ 14 * (1 + M5) * Kd) * A ^ 262 * (Q * G) := by ring
    have e2 : 10 ^ 14 * (1 + M9 + M5) * (Kn' + Kd) * A ^ (kn + 270) * Q * G =
        (10 ^ 14 * (1 + M9 + M5) * (Kn' + Kd)) * A ^ (kn + 270) * (Q * G) := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hμP hG)
    have h1 : 1 + M5 ≤ 1 + M9 + M5 := by linarith only [hM90]
    have h2 : Kd ≤ Kn' + Kd := by linarith only [hKn'0]
    have h3 := mul_le_mul h1 h2 hKd (by linarith only [hM90, hM50])
    have hc : 10 ^ 14 * (1 + M5) * Kd ≤ 10 ^ 14 * (1 + M9 + M5) * (Kn' + Kd) := by
      linarith only [h3]
    exact mul_le_mul hc (pow_le_pow_right₀ hA1 (by omega)) (pow_nonneg (by linarith only [hA1]) _)
      (by positivity)

end ThermoBlowup
