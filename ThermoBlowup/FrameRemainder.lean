/-
Copyright (c) 2026. All rights reserved.

# Proposition `rc9:frames` for the constructed family

* `weight_rpow`, `varpi_lower`: `W^{1−δ} ≤ W·P^{Lδ}` for `W ≥ P^{−L}` and `P^{Lδ} ≤ C(N₀)ϖ_j`;
* `FrameEigenvalues.range`, `eigen_cplxCol`, `frameDelta_bounds`: the eigenvalues, the column equations
  and `(1 − δ_j)a + 1 ≤ λ_j − μ`;
* `chi_strip_deriv`, `cold_derivs`: the derivative of `χ_j` on the strip and on the cold side;
* **`rc9_frames_family`**: Proposition `rc9:frames` (Frame remainders, paper lines 29334–29430) for the
  constructed family, all displayed bounds (a), (b), (c) with `θ_j = N(a)ϖ_j|c_j|`.
-/
import ThermoBlowup.FrameSource
import ThermoBlowup.EdgeLayerFamily
import ThermoBlowup.F0FixedSpace

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.FrameCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows

/-! ### The weights and the factor `ϖ_j` -/

lemma gaussW_eq_ouW (a d x : ℝ) : gaussW a d x = ouW (a / d) x := by
  unfold gaussW ouW; congr 1; ring

/-- `W^{1−δ} ≤ W·P^{Lδ}` when `W ≥ P^{−L}`. -/
lemma weight_rpow {W P L δ : ℝ} (hP : 1 ≤ P) (hW : P ^ (-L) ≤ W) (hδ : 0 ≤ δ) :
    W ^ (1 - δ) ≤ W * P ^ (L * δ) := by
  have hP0 : 0 < P := by linarith
  have hq : 0 < P ^ (-L) := Real.rpow_pos_of_pos hP0 _
  have hW0 : 0 < W := lt_of_lt_of_le hq hW
  rw [sub_eq_add_neg, Real.rpow_add hW0, Real.rpow_one, Real.rpow_mul hP0.le]
  refine mul_le_mul_of_nonneg_left ?_ hW0.le
  rw [Real.rpow_neg hW0.le, ← Real.inv_rpow hW0.le]
  refine Real.rpow_le_rpow (inv_nonneg.mpr hW0.le) ?_ hδ
  rw [inv_le_comm₀ hW0 (Real.rpow_pos_of_pos hP0 _), ← Real.rpow_neg hP0.le]
  exact hW

/-- `P^e ≤ max(1, 1/N₀(0))(N₀(a)P)^e` for `0 ≤ e ≤ 1`. -/
lemma varpi_lower (N₀ : PosPoly) {a P e : ℝ} (ha : 0 ≤ a) (hP : 0 < P) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    P ^ e ≤ max 1 (1 / N₀.coeff 0) * (N₀.eval a * P) ^ e := by
  have h0 := N₀.pos_zero
  have h1 := N₀.eval_ge_const ha
  have h2 := N₀.eval_pos ha
  have h3 : P ^ e = (1 / N₀.eval a) ^ e * (N₀.eval a * P) ^ e := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp
  rw [h3]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
  have h4 : 1 / N₀.eval a ≤ max 1 (1 / N₀.coeff 0) :=
    (one_div_le_one_div_of_le h0 h1).trans (le_max_right _ _)
  have h5 : (1 : ℝ) ≤ max 1 (1 / N₀.coeff 0) := le_max_left _ _
  calc (1 / N₀.eval a) ^ e ≤ (max 1 (1 / N₀.coeff 0)) ^ e :=
        Real.rpow_le_rpow (by positivity) h4 he0
    _ ≤ (max 1 (1 / N₀.coeff 0)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h5 he1
    _ = max 1 (1 / N₀.coeff 0) := Real.rpow_one _

/-! ### The eigenvalues and the column equations -/

/-- `(9/10)a ≤ λ_j ≤ 3a` for all large `β`. -/
lemma FrameEigenvalues.range {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {lam : ℕ → ℝ → ℝ}
    (h : FrameEigenvalues ν lam) : ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ j ∈ ({1, 2} : Finset ℕ),
      9 / 10 * refA ν β ≤ lam j β ∧ lam j β ≤ 3 * refA ν β := by
  have key : ∀ j ∈ ({1, 2} : Finset ℕ), ∃ β₀ : ℝ, ∀ β ≥ β₀,
      9 / 10 < lam j β / refA ν β ∧ lam j β / refA ν β < 3 := by
    intro j hj
    have hj' : 9 / 10 < (j : ℝ) ∧ (j : ℝ) < 3 := by
      rcases Finset.mem_insert.mp hj with h1 | h1
      · rw [h1]; norm_num
      · rw [Finset.mem_singleton.mp h1]; norm_num
    exact eventually_atTop.mp (((tendsto_order.1 (h.asymp j hj)).1 _ hj'.1).and
      ((tendsto_order.1 (h.asymp j hj)).2 _ hj'.2))
  obtain ⟨β₁, h1⟩ := key 1 (by simp)
  obtain ⟨β₂, h2⟩ := key 2 (by simp)
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  refine ⟨max βa (max β₁ β₂), fun β hβ j hj => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  have ha0 : 0 < refA ν β := by linarith [(hβa β hβ.1 ν hν).1]
  have h3 : 9 / 10 < lam j β / refA ν β ∧ lam j β / refA ν β < 3 := by
    rcases Finset.mem_insert.mp hj with h4 | h4
    · rw [h4]; exact h1 β hβ.2.1
    · rw [Finset.mem_singleton.mp h4]; exact h2 β hβ.2.2
  rw [lt_div_iff₀ ha0, div_lt_iff₀ ha0] at h3
  exact ⟨h3.1.le, h3.2.le⟩

/-- The eigen-columns of the realized `𝓛_β` solve the complex column equations. -/
lemma eigen_cplxCol {H K KZ Cr : ℝ} {ω : ℝ → ℝ} {ν β P Ps xc s xh Z : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hν0 : 0 < ν)
    (F : FrameData H K KZ Cr ω ν β (refA ν β) P Ps (refMu ν β) xc s xh Z)
    (D : ProfileCoupledData ν β (refA ν β)) (hEc : Continuous D.prof.E) (hFc : Continuous D.prof.F)
    {hb : 0 < refA ν β / ν} {Fn : ouDomain hb}
    (Hn : FuelHyp hb ν D.prof.Vm.f D.prof.Vm.meas D.prof.Vm.K0 D.prof.Vm.bound D.prof.μ Fn)
    (φ : (ouDomain D.ha).prod (ouDomain D.ha)) {lam : ℝ}
    (hφ : D.linOp φ = (lam : ℂ) • (φ : H2Space (refA ν β))) (hl : 1000 ≤ lam) :
    CplxCol (refA ν β) ν lam (refMu ν β) (evenExt D.prof.E) (evenExt D.prof.F)
      (ouRep D.ha (φ : H2Space (refA ν β)).1) (ouRepD D.ha (φ : H2Space (refA ν β)).1)
      (ouRep D.ha (φ : H2Space (refA ν β)).2) (ouRepD D.ha (φ : H2Space (refA ν β)).2) := by
  have hU : coupledOp D.ha hν1 hν2.le D.prof.Vm D.prof.Bm (D.prof.Cm hν0) (D.prof.Rm hν0) φ =
      (lam : ℂ) • (φ : H2Space (refA ν β)) := hφ
  have hμq := D.hμ_eq
  have hμ1 : D.prof.μ ≤ 1 := by rw [hμq]; exact F.hμ1
  obtain ⟨R₀, hR0, hRa, hrow⟩ := F.hfar
  intro L hL hL1
  have h1 := colODE_of_eigen D.prof D.ha hν1 hν2 hν0 hEc hFc Hn φ hU hR0 hRa hl hμ1
    (fun x hx => by
      have h2 := hrow x hx
      rw [D.hE_eq, D.hF_eq]; exact h2) L hL hL1
  rw [hμq] at h1
  exact h1

/-- `0 ≤ δ_j ≤ ¼` and `(1 − δ_j)a + 1 ≤ λ_j − μ`. -/
lemma frameDelta_bounds {ν β lam : ℝ} (ha : 50000 ≤ refA ν β) (hμ1 : refMu ν β ≤ 1) (hlog1 : Real.log (Dyn.refP ν β) ≤ refA ν β)
    (hlog2 : refA ν β ≤ 3 * Real.log (Dyn.refP ν β)) (hl : 9 / 10 * refA ν β ≤ lam) :
    0 ≤ frameDelta ν β lam ∧ frameDelta ν β lam ≤ 1 / 4 ∧
      (1 - frameDelta ν β lam) * refA ν β + 1 ≤ lam - refMu ν β := by
  have ha0 : 0 < refA ν β := by linarith
  have hlog0 : 0 < Real.log (Dyn.refP ν β) := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = 1 - (lam - refMu ν β) / refA ν β := ⟨_, rfl⟩
  have hta : t * refA ν β = refA ν β - (lam - refMu ν β) := by rw [ht]; field_simp
  have ht1 : t ≤ 1 / 5 := by
    refine le_of_mul_le_mul_right ?_ ha0
    rw [hta]; linarith
  have h2 : 2 / Real.log (Dyn.refP ν β) ≤ 1 / 20 := by
    rw [div_le_div_iff₀ hlog0 (by norm_num)]; linarith
  have h20 : 0 < 2 / Real.log (Dyn.refP ν β) := by positivity
  have h3 : 2 ≤ 2 / Real.log (Dyn.refP ν β) * refA ν β := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog0]; linarith
  have e : frameDelta ν β lam = max 0 t + 2 / Real.log (Dyn.refP ν β) := by
    unfold frameDelta; rw [ht]
  rw [e]
  have h4 : max 0 t ≤ 1 / 5 := max_le (by norm_num) ht1
  have h5 : t ≤ max 0 t := le_max_right _ _
  have h6 := mul_le_mul_of_nonneg_right h5 ha0.le
  refine ⟨add_nonneg (le_max_left _ _) h20.le, by linarith, ?_⟩
  have e2 : (1 - (max 0 t + 2 / Real.log (Dyn.refP ν β))) * refA ν β =
      refA ν β - max 0 t * refA ν β - 2 / Real.log (Dyn.refP ν β) * refA ν β := by ring
  rw [e2]
  linarith

/-! ### The strip and the cold derivatives of `χ_j` -/

set_option maxHeartbeats 1000000 in
/-- **The strip derivative**: `|χ_j'| ≤ 500PX` on `[x_c, x_h]` if `|χ_j| ≤ X` there, `|c| ≤ X`. -/
lemma chi_strip_deriv {H K KZ Cr : ℝ} {ω : ℝ → ℝ} {ν β P Ps xc s xh Z : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hK : 1 ≤ K)
    (F : FrameData H K KZ Cr ω ν β (refA ν β) P Ps (refMu ν β) xc s xh Z)
    (FR : FaRegional (refA ν β) P (refMu ν β) ν H K
      (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)))
    (hfP : ∀ x, 0 ≤ x → 0 < asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ∧
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 4 * P * (1 + x) ^ 2)
    (D : ProfileCoupledData ν β (refA ν β)) (hEc : Continuous D.prof.E) (hFc : Continuous D.prof.F)
    {lam : ℝ} (hl : |lam| ≤ 3 * refA ν β) {u u' v v' : ℝ → ℂ}
    (R : ∀ x : ℝ, 0 < x → (HasDerivAt u (u' x) x ∧ HasDerivAt u' ((ν⁻¹ : ℂ) *
        ((refA ν β : ℂ) * x * u' x + ((lam - refMu ν β + D.prof.E x : ℝ) : ℂ) * u x +
          (D.prof.F x : ℂ) * v x)) x) ∧
      (HasDerivAt v (v' x) x ∧ HasDerivAt v' ((refA ν β : ℂ) * x * v' x + (lam : ℂ) * v x -
        (ν⁻¹ : ℂ) * D.prof.E x * u x - (ν⁻¹ : ℂ) * D.prof.F x * v x) x))
    {c : ℂ} {X : ℝ} (hcX : ‖c‖ ≤ X)
    (hX : ∀ x ∈ Icc xc xh, ‖u x - c * (refFaU ν β x : ℂ)‖ ≤ X ∧
      ‖v x - c * (refFaV ν β x : ℂ)‖ ≤ X) :
    ∀ x ∈ Icc xc xh, ‖u' x - c * (refFaU1 ν β x : ℂ)‖ ≤ 500 * (P * X) ∧
      ‖v' x - c * (refFaV1 ν β x : ℂ)‖ ≤ 500 * (P * X) := by
  have hν0 : 0 < ν := by linarith
  have ha := F.ha
  have ha0 : 0 < refA ν β := by linarith
  have hP12 := F.hP12
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have haP := F.haP
  have hxc0 := F.hxc1
  have hxh2 := F.hxh2
  have hX0 : 0 ≤ X := (norm_nonneg _).trans hcX
  have hpos : ∀ {t : ℝ}, t ∈ Icc xc xh → 0 < t := fun ht => by linarith [ht.1]
  obtain ⟨dF, cF1, cF2, -, -⟩ := refFa_deriv FR
  have hlen : 2 ≤ P * (xh - xc) := by
    have h1 : cutPoint K P - cutPoint (-K) P = 2 * (K * Real.log P) / P := by
      unfold cutPoint; field_simp; ring
    have h2 : cutPoint K P - cutPoint (-K) P ≤ xh - xc := by linarith [F.hxcK, F.hxhK]
    have h3 := mul_le_mul_of_nonneg_left h2 hP0.le
    rw [h1, mul_div_cancel₀ _ hP0.ne'] at h3
    have h4 : 1 ≤ Real.log P := by linarith [F.halog]
    have h5 := mul_le_mul hK h4 zero_le_one (by linarith)
    linarith
  have hEe : ∀ t, 0 ≤ t → D.prof.E t = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) t) := by
    intro t ht
    rw [D.hE_eq]; unfold profE; rw [max_eq_left ht]
  have hGe : ∀ t, 0 ≤ t → D.prof.F t = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) t) *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) t := by
    intro t ht
    rw [D.hF_eq]; beta_reduce; unfold profE; rw [max_eq_left ht]
  have hFst : ∀ x ∈ Icc xc xh, |refFaU ν β x| ≤ 5 / 2 * P ∧ |refFaV ν β x| ≤ 5 / 2 * P := by
    intro x hx
    have hx0 := (hpos hx).le
    have h1 := F.hstrip x hx
    have e : -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 =
        -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) := by ring
    rw [refFaU_eq hx0, refFaV_eq hx0, abs_neg, e, abs_neg]
    constructor
    · linarith [abs_nonneg (x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2)]
    · linarith [abs_nonneg (x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x)]
  -- the second derivatives of the scaling column
  have dF2 : ∀ x ∈ Icc xc xh,
      HasDerivAt (refFaU1 ν β) (ν⁻¹ * (refA ν β * x * refFaU1 ν β x +
        (2 * refA ν β - refMu ν β + D.prof.E x) * refFaU ν β x + D.prof.F x * refFaV ν β x +
        2 * refMu ν β * asmF canonK canonK' β ν (mZero canonK canonK' β ν) x)) x ∧
      HasDerivAt (refFaV1 ν β) (refA ν β * x * refFaV1 ν β x + 2 * refA ν β * refFaV ν β x -
        ν⁻¹ * D.prof.E x * refFaU ν β x - ν⁻¹ * D.prof.F x * refFaV ν β x) x := by
    intro x hx
    have hx0 := (hpos hx).le
    obtain ⟨h1, h2⟩ := Fa_second hν0.ne' (FR.ode x hx0)
    rw [hEe x hx0, hGe x hx0, refFaU_eq hx0, refFaV_eq hx0]
    exact ⟨h1, h2⟩
  have hcI : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc xc xh) →
      ContinuousOn (fun t => ((g t : ℝ) : ℂ)) (Icc xc xh) := fun hg =>
    Complex.continuous_ofReal.comp_continuousOn hg
  have cFU : ContinuousOn (refFaU ν β) (Icc xc xh) := fun t ht =>
    (dF t (hpos ht)).1.continuousAt.continuousWithinAt
  have cFV : ContinuousOn (refFaV ν β) (Icc xc xh) := fun t ht =>
    (dF t (hpos ht)).2.continuousAt.continuousWithinAt
  have cf : ContinuousOn (asmF canonK canonK' β ν (mZero canonK canonK' β ν)) (Icc xc xh) :=
    fun t ht => (FR.ode t (hpos ht).le).1.continuousAt.continuousWithinAt
  have hμ0 := F.hμ0
  have hμ1 := F.hμ1
  obtain ⟨hl0, hl1⟩ := abs_le.mp hl
  have hcP : 14 * refA ν β * P * ‖c‖ ≤ P ^ 2 * X := by
    have h1 : 14 * refA ν β * P ≤ P ^ 2 := by
      have := mul_le_mul_of_nonneg_right (by linarith : 14 * refA ν β ≤ P) hP0.le
      have e : P ^ 2 = P * P := by ring
      linarith
    exact mul_le_mul h1 hcX (norm_nonneg _) (by positivity)
  have hsrc : ∀ x ∈ Icc xc xh, |(lam - 2 * refA ν β) * refFaU ν β x| ≤ 13 * refA ν β * P ∧
      |(lam - 2 * refA ν β) * refFaV ν β x| ≤ 13 * refA ν β * P := by
    intro x hx
    obtain ⟨f1, f2⟩ := hFst x hx
    have h1 : |lam - 2 * refA ν β| ≤ 5 * refA ν β := by rw [abs_le]; constructor <;> linarith
    have h0 : 0 ≤ refA ν β * P := by positivity
    constructor
    · rw [abs_mul]
      have := mul_le_mul h1 f1 (abs_nonneg _) (by positivity)
      linarith
    · rw [abs_mul]
      have := mul_le_mul h1 f2 (abs_nonneg _) (by positivity)
      linarith
  refine strip_source_grad (a := refA ν β) (ν := ν) (lam := lam) (μ := refMu ν β) (P := P) (X := X)
    (E := D.prof.E) (G := D.prof.F)
    (p := fun x => u x - c * (refFaU ν β x : ℂ)) (q := fun x => v x - c * (refFaV ν β x : ℂ))
    (p' := fun x => u' x - c * (refFaU1 ν β x : ℂ)) (q' := fun x => v' x - c * (refFaV1 ν β x : ℂ))
    (gu := fun x => c * (((lam - 2 * refA ν β) * refFaU ν β x -
      2 * refMu ν β * asmF canonK canonK' β ν (mZero canonK canonK' β ν) x : ℝ) : ℂ))
    (gv := fun x => c * (((lam - 2 * refA ν β) * refFaV ν β x : ℝ) : ℂ))
    (by linarith) hν1 hμ0.le hμ1 hl (by linarith) hX0 hlen (by linarith)
    (by linarith) hEc.continuousOn hFc.continuousOn ?_ ?_ ?_ ?_ ?_ ?_ hX ?_ ?_ ?_ ?_
  · exact continuousOn_const.mul (hcI ((continuousOn_const.mul cFU).sub (continuousOn_const.mul cf)))
  · exact continuousOn_const.mul (hcI (continuousOn_const.mul cFV))
  · intro t ht
    rw [D.hE_eq]; exact F.hE t (hpos ht).le
  · intro t ht
    rw [D.hF_eq]; exact F.hF t (hpos ht).le
  · intro t ht
    have ht0 := (hpos ht).le
    obtain ⟨f1, f2⟩ := hfP t ht0
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm ‖c‖]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg c)) hcP
    refine (abs_sub _ _).trans ?_
    have h1 : asmF canonK canonK' β ν (mZero canonK canonK' β ν) t ≤ 20 * P := by
      refine f2.trans ?_
      have h2 : (1 + t) ^ 2 ≤ 5 := by
        have h3 := pow_le_pow_left₀ (by linarith) (by linarith [ht.2] : 1 + t ≤ 21 / 10) 2
        linarith
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * P)
      linarith
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * refMu ν β *
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) t)]
    have h4 : 2 * refMu ν β * asmF canonK canonK' β ν (mZero canonK canonK' β ν) t ≤
        2 * 1 * (20 * P) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hμ1 (by norm_num)) h1 f1.le (by norm_num)
    have h5 : 40 * P ≤ refA ν β * P := mul_le_mul_of_nonneg_right (by linarith) hP0.le
    linarith [(hsrc t ht).1]
  · intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm ‖c‖]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg c)) hcP
    have h5 : 0 ≤ refA ν β * P := by positivity
    linarith [(hsrc t ht).2]
  · intro t ht
    exact (R t (hpos ht)).1.1.sub (((dF t (hpos ht)).1.ofReal_comp).const_mul c)
  · intro t ht
    exact (R t (hpos ht)).2.1.sub (((dF t (hpos ht)).2.ofReal_comp).const_mul c)
  · intro t ht
    refine ((R t (hpos ht)).1.2.sub (((dF2 t ht).1.ofReal_comp).const_mul c)).congr_deriv ?_
    push_cast
    ring
  · intro t ht
    refine ((R t (hpos ht)).2.2.sub (((dF2 t ht).2.ofReal_comp).const_mul c)).congr_deriv ?_
    push_cast
    ring

/-- **The cold derivatives of the eigen-column and of `F_a`**: with `W = m_ν(x_c)`, `W₁ = m(x_c)`,
`κ' ≥ 1` the loss `W^{−δ_j}, W₁^{−δ_j} ≤ κ'` and `B = P|c|`. -/
lemma cold_derivs {a ν P μ H xc W W₁ T M κ : ℝ} {u' v' : ℝ → ℂ} (ha : 1 ≤ a) (hν1 : 1 / 2 ≤ ν)
    (hP : 1 ≤ P) (hH : 0 ≤ H) (hM : 0 ≤ M) (hκ : 1 ≤ κ) (hW : W = gaussW a ν xc)
    (hW₁ : W₁ = gaussW a 1 xc) (hT : T = P ^ (-(H + 12)) * P ^ 3)
    (hWμ : W ≤ μ) (hW1 : W₁ ≤ 100 * a ^ 2 / P) (hWP : P ^ (-(3 : ℝ)) ≤ W) (hWP1 : P ^ (-(3 : ℝ)) ≤ W₁)
    {θ : ℝ} (h1 : W ^ θ ≤ W * κ) (h2 : W₁ ^ θ ≤ W₁ * κ)
    (hc : ∀ x ∈ Icc 0 xc, gaussW a ν x * ‖u' x‖ ≤ 42 * a * (W ^ θ + T) * (P * M) ∧
      gaussW a 1 x * ‖v' x‖ ≤ 42 * a * (W₁ ^ θ + T) * (P * M)) :
    ∀ x ∈ Icc 0 xc, (gaussW a ν x * ‖u' x‖ ≤ 84 * a * κ * (μ * P * M) ∧
      gaussW a 1 x * ‖v' x‖ ≤ 8400 * a ^ 3 * κ * M) ∧
      ‖u' x‖ ≤ 84 * a * κ * (P * M) ∧ ‖v' x‖ ≤ 84 * a * κ * (P * M) := by
  have hP0 : 0 < P := by linarith
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith
  have hW0 : 0 < W := by rw [hW]; exact gaussW_pos _ _ _
  have hW10 : 0 < W₁ := by rw [hW₁]; exact gaussW_pos _ _ _
  have hPM : 0 ≤ P * M := by positivity
  have hT3 : T ≤ P ^ (-(3 : ℝ)) := by
    rw [hT, ← Real.rpow_natCast P 3, ← Real.rpow_add hP0]
    refine Real.rpow_le_rpow_of_exponent_le hP ?_
    push_cast; linarith
  have hTW : T ≤ W * κ := (hT3.trans hWP).trans (le_mul_of_one_le_right hW0.le hκ)
  have hTW1 : T ≤ W₁ * κ := (hT3.trans hWP1).trans (le_mul_of_one_le_right hW10.le hκ)
  intro x hx
  obtain ⟨k1, k2⟩ := hc x hx
  have k1' : gaussW a ν x * ‖u' x‖ ≤ W * (84 * a * κ * (P * M)) := by
    refine k1.trans ?_
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 hTW) (by positivity : 0 ≤ 42 * a)
    have h4 := mul_le_mul_of_nonneg_right h3 hPM
    linarith
  have k2' : gaussW a 1 x * ‖v' x‖ ≤ W₁ * (84 * a * κ * (P * M)) := by
    refine k2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h2 hTW1) (by positivity : 0 ≤ 42 * a)
    have h4 := mul_le_mul_of_nonneg_right h3 hPM
    linarith
  have h0 : 0 ≤ 84 * a * κ * (P * M) := by positivity
  refine ⟨⟨k1'.trans ?_, k2'.trans ?_⟩, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hWμ h0
    linarith
  · refine (mul_le_mul_of_nonneg_right hW1 h0).trans (le_of_eq ?_)
    field_simp; ring
  · have g := gaussW_anti (a := a) (d := ν) ha0.le hν0 hx.1 hx.2
    rw [← hW] at g
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right g (norm_nonneg _)).trans k1') hW0
  · have g := gaussW_anti (a := a) (d := 1) ha0.le one_pos hx.1 hx.2
    rw [← hW₁] at g
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right g (norm_nonneg _)).trans k2') hW10

/-- `N(a) = 48(1 + a)²(2 + 4a²)⁵ ≤ 1.5·10⁶a¹²`. -/
lemma layerN_le {a : ℝ} (ha : 1 ≤ a) : EdgeFam.layerN.eval a ≤ 1500000 * a ^ 12 := by
  rw [EdgeFam.layerN_eval]
  have h1 : (1 + a) ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : 1 ≤ a ^ 2 := one_le_pow₀ ha
  have h3 : (2 + 4 * a ^ 2) ^ 5 ≤ (6 * a ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
  have h4 := mul_le_mul h1 h3 (by positivity) (by positivity)
  have e : (2 * a) ^ 2 * (6 * a ^ 2) ^ 5 = 31104 * a ^ 12 := by ring
  rw [e] at h4
  have h5 : 0 ≤ a ^ 12 := by positivity
  linarith

/-! ### The proposition -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- **Proposition `rc9:frames` (Frame remainders) for the constructed family.** For every fixed `ν`
with `1 < ν⁻¹ < 1 + ε_*` let `λ_1, λ_2` be the frame eigenvalues. For every pin weight `ω`, every
polynomial `N₀` in `ϖ_j = (N₀(a)P)^{Lδ_j}`, every `H ≥ 0` and every cut `K ≥ K₀(H)` there are `C, n`
such that for all large `β`, every realization of `𝓛_β` and `j ∈ {1, 2}`: for every eigenvector
`φ_j ≠ 0`, `𝓛_βφ_j = λ_jφ_j`, the remainder `χ_j = φ_j − c_jF_a`, `c_j = ℓφ_j`, satisfies with
`θ_j = Ca^nϖ_j|c_j|` (`x_c = x(−K)`, `x_Z = x(K)`, `P = P_b`):

* (a) for `x ≥ x_Z`: `|χ_{j,v}| + |χ_{j,v}'| ≤ θ_j(1 + x)`,
  `|χ_{j,u}| + |χ_{j,u}'| ≤ P^{−H}|c_j|(1 + x)³`;
* (b) for `|η| ≤ K log P`: `|χ_j| + |∂_ηχ_j| ≤ θ_j`, `∂_η = P⁻¹∂_x`;
* (c) on `[0, x_c]`: `|χ_{j,u}| ≤ θ_jf`, `|χ_{j,v}| ≤ θ_j(1 + d)`, `m_ν|χ_{j,u}'| ≤ θ_jμP`,
  `m|χ_{j,v}'| ≤ θ_j`. -/
theorem rc9_frames_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∃ lam : ℕ → ℝ → ℝ, FrameEigenvalues ν lam ∧
        ∀ {ω : ℝ → ℝ}, IsPinWeight ω → ∀ (N₀ : PosPoly) (H : ℝ), 0 ≤ H →
        ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀, ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
        ∀ D : ProfileCoupledData ν β (refA ν β), ∀ j ∈ ({1, 2} : Finset ℕ),
        ∀ φ : (ouDomain D.ha).prod (ouDomain D.ha),
          D.linOp φ = (lam j β : ℂ) • (φ : H2Space (refA ν β)) → (φ : H2Space (refA ν β)) ≠ 0 →
          ∀ (P θ : ℝ) (c : ℂ) (χu χv : ℝ → ℂ), P = Dyn.refP ν β →
            c = R10.pinX D.ha ω P (profW' ν β) (φ : H2Space (refA ν β)) →
            θ = C * refA ν β ^ n * frameVarpi ν β (lam j β) N₀ * ‖c‖ →
            χu = (fun x => ouRep D.ha (φ : H2Space (refA ν β)).1 x - c * (refFaU ν β x : ℂ)) →
            χv = (fun x => ouRep D.ha (φ : H2Space (refA ν β)).2 x - c * (refFaV ν β x : ℂ)) →
            ∃ χu' χv' : ℝ → ℂ,
              (∀ x, 0 < x → HasDerivAt χu (χu' x) x ∧ HasDerivAt χv (χv' x) x) ∧
              ContinuousOn χu' (Ici 0) ∧ ContinuousOn χv' (Ici 0) ∧ χu' 0 = 0 ∧ χv' 0 = 0 ∧
              (∀ x, cutPoint K P ≤ x → ‖χv x‖ + ‖χv' x‖ ≤ θ * (1 + x) ∧
                ‖χu x‖ + ‖χu' x‖ ≤ P ^ (-H) * ‖c‖ * (1 + x) ^ 3) ∧
              (∀ x, |Dyn.etaCoord P x| ≤ K * Real.log P →
                ‖χu x‖ + ‖χv x‖ + P⁻¹ * (‖χu' x‖ + ‖χv' x‖) ≤ θ) ∧
              (∀ x ∈ Icc 0 (cutPoint (-K) P),
                ‖χu x‖ ≤ θ * Dyn.profF ν β x ∧ ‖χv x‖ ≤ θ * (1 + refDepth ν β x) ∧
                gwNu (refA ν β) ν x * ‖χu' x‖ ≤ θ * refMu ν β * P ∧
                gw (refA ν β) x * ‖χv' x‖ ≤ θ) := by
  obtain ⟨ε_star, hε, hF⟩ := frame_eigenvalues_family
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν, lam, hlam⟩ := hF hL1 hL2
  refine ⟨lam, hlam, fun {ω} hω N₀ H hH => ⟨190 * H + 3000, by linarith, fun K hK => ?_⟩⟩
  have hν1 := hν.1
  have hν2 := hν.2
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hLi2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
  have hKg : 190 * H + 3000 ≤ K := hK
  have hK1 : 1 ≤ K := by linarith
  obtain ⟨KZ, Cr, N₂, h₁, -, hCr, hN₂, -, β₁, h1⟩ :=
    frame_core_family hω.1.continuous hω.2.1 hω.2.2 hH (by linarith : 190 * H + 2500 ≤ K)
  obtain ⟨β₂, h2⟩ := faRegional_at (H := H) (K := K) hH (by linarith)
  obtain ⟨β₃, -, h3⟩ := EdgeFam.rc9_layer_family (K := K) (by linarith)
  obtain ⟨β₄, h4⟩ := fuelHyp_family
  obtain ⟨β₅, h5⟩ := F0_pointwise_bounds canonColdFamily
  obtain ⟨β₆, h6⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₇, h7⟩ := hlam.range hνI
  obtain ⟨β₈, h8⟩ := one_le_frameVarpi hνI N₀
  obtain ⟨β₉, h9⟩ := assembled_mu canonColdFamily
  obtain ⟨β₀', h0⟩ := mZero_spec canonColdFamily
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = max 1 (1 / N₀.coeff 0) := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by rw [hκ]; exact le_max_left _ _
  obtain ⟨C, hC⟩ : ∃ C, C = 20000000000 * (N₂ + κ) + 10 * Cr := ⟨_, rfl⟩
  refine ⟨C, 22, by rw [hC]; linarith, max (max (max β₁ β₂) (max β₃ β₄)) (max (max (max β₅ β₆)
    (max β₇ β₈)) (max β₉ β₀')), fun β hβ D j hj φ hφ hφ0 P θ c χu χv hP hc hθ hχu hχv => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨⟨b5, b6⟩, b7, b8⟩, b9, b0⟩ := hβ
  obtain ⟨xc, s, xh, Z, F, hcol⟩ := h1 β b1 ν hν1 hν2
  have FR := h2 β b2 ν hν1 hν2
  obtain ⟨hEc, hFc, hb, Fn, Hn⟩ := h4 β b4 ν hνI D
  obtain ⟨-, hf0⟩ := h5 β b5 ν hνI
  have F0 := h6 β b6 ν hνI
  obtain ⟨l1, l2⟩ := h7 β b7 j hj
  have hϖ1 := h8 β b8 (lam j β)
  obtain ⟨hy, -⟩ := h0 β b0 ν hνI
  have hmu : |refMu ν β - refA ν β * √(2 * refA ν β / (π * ν)) * Real.exp (-(refA ν β / (2 * ν)))| ≤
      5 / refA ν β * (refA ν β * √(2 * refA ν β / (π * ν)) * Real.exp (-(refA ν β / (2 * ν)))) :=
    h9 β b9 ν hνI _ hy
  have B := hcol D φ (lam j β) hφ hφ0 l1 l2
  rw [← hP] at F FR B
  rw [← hc] at B
  have ha := F.ha
  have ha0 : 0 < refA ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hP12 := F.hP12
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hμ0 := F.hμ0
  have hμ1 := F.hμ1
  have R := eigen_cplxCol hν1 hν2 hν0 F D hEc hFc Hn φ hφ (by linarith)
  obtain ⟨u, hu⟩ : ∃ u, u = ouRep D.ha (φ : H2Space (refA ν β)).1 := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = ouRepD D.ha (φ : H2Space (refA ν β)).1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ouRep D.ha (φ : H2Space (refA ν β)).2 := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v', v' = ouRepD D.ha (φ : H2Space (refA ν β)).2 := ⟨_, rfl⟩
  rw [← hu, ← hu', ← hv, ← hv'] at B R
  rw [← hu] at hχu
  rw [← hv] at hχv
  obtain ⟨M, hM⟩ : ∃ M, M = ‖c‖ := ⟨_, rfl⟩
  rw [← hM] at hθ ⊢
  have hM0 : 0 < M := by rw [hM]; exact norm_pos_iff.mpr B.hc
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ, ϖ = frameVarpi ν β (lam j β) N₀ := ⟨_, rfl⟩
  rw [← hϖ] at hθ hϖ1
  obtain ⟨dF, cF1, cF2, zF1, zF2⟩ := refFa_deriv FR
  -- the size of `θ`
  have hpw : ∀ {i k : ℕ}, i ≤ k → refA ν β ^ i ≤ refA ν β ^ k := fun h => pow_le_pow_right₀ ha1 h
  have hC0 : 0 < C := by rw [hC]; linarith
  have hθ1 : ∀ {t : ℝ} {k : ℕ}, 0 ≤ t → t ≤ C → k ≤ 22 → t * (refA ν β ^ k * ϖ * M) ≤ θ := by
    intro t k ht0 ht hk
    rw [hθ]
    have q1 := mul_le_mul_of_nonneg_right (hpw hk) (by positivity : 0 ≤ ϖ * M)
    have q2 := mul_le_mul ht q1 (by positivity) hC0.le
    linarith
  have hθ2 : ∀ {t : ℝ} {k : ℕ}, 0 ≤ t → t ≤ C → k ≤ 22 → t * (refA ν β ^ k * M) ≤ θ := by
    intro t k ht0 ht hk
    refine le_trans ?_ (hθ1 ht0 ht hk)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hM0.le) ht0
    exact le_mul_of_one_le_right (by positivity) hϖ1
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hNC : 20000000000 * (N₂ + κ) ≤ C := by rw [hC]; linarith
  have hCrC : 10 * Cr ≤ C := by rw [hC]; linarith
  -- the geometry of the cuts
  have hxc0 := F.hxc1
  have hxcK := F.hxcK
  have hC1 := F.hK1
  have hxc1 : xc ≤ 1 := hxcK.trans hC1
  have hZ1 : 1 ≤ cutPoint K P := F.hs1.trans F.hsK
  have hZh := F.hxhK
  have hxh2 := F.hxh2
  -- the weights at `x_c`
  obtain ⟨W, hW⟩ : ∃ W, W = gaussW (refA ν β) ν xc := ⟨_, rfl⟩
  obtain ⟨W₁, hW₁⟩ : ∃ W₁, W₁ = gaussW (refA ν β) 1 xc := ⟨_, rfl⟩
  obtain ⟨hWμ, hW1⟩ : W ≤ refMu ν β ∧ W₁ ≤ 100 * refA ν β ^ 2 / P := by
    have h11 := edge_weights (a := refA ν β) (P := P) (μ := refMu ν β) (ν := ν) (δ := 1 - xc) ha hν1
      hν2.le (by
        have q1 := mul_le_mul_of_nonneg_left (by linarith : 1 - xc ≤ xh - xc) ha0.le
        have q2 : 0 ≤ refA ν β * (xh - xc) := mul_nonneg ha0.le (by linarith)
        linarith [F.hlen]) hP0 F.hPa hmu
    rw [sub_sub_cancel] at h11
    rw [hW, hW₁, gaussW_eq_ouW, gaussW_eq_ouW, div_one]
    exact h11
  have hWL : P ^ (-ν⁻¹) ≤ W := by
    have q1 : Real.exp (refA ν β / 2) ^ (-ν⁻¹) ≤ W := by
      rw [← Real.exp_mul, hW]
      unfold gaussW
      refine Real.exp_le_exp.mpr ?_
      have q2 : xc ^ 2 ≤ 1 := pow_le_one₀ (by linarith) hxc1
      have q3 := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ refA ν β / (2 * ν))
      have e1 : refA ν β / 2 * -ν⁻¹ = -(refA ν β / (2 * ν) * 1) := by field_simp
      have e2 : -(refA ν β * xc ^ 2) / (2 * ν) = -(refA ν β / (2 * ν) * xc ^ 2) := by field_simp
      rw [e1, e2]; linarith
    refine le_trans ?_ q1
    rw [Real.rpow_neg hP0.le, Real.rpow_neg (Real.exp_pos _).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (Real.exp_pos _) _)
      (Real.rpow_le_rpow (Real.exp_pos _).le F.hexpP (inv_nonneg.mpr hν0.le))
  have hWL1 : P ^ (-(1 : ℝ)) ≤ W₁ := by
    rw [Real.rpow_neg hP0.le, Real.rpow_one]
    have q1 : Real.exp (-(refA ν β / 2)) ≤ W₁ := by
      rw [hW₁]; unfold gaussW
      refine Real.exp_le_exp.mpr ?_
      have q2 : xc ^ 2 ≤ 1 := pow_le_one₀ (by linarith) hxc1
      have q3 := mul_le_mul_of_nonneg_left q2 ha0.le
      linarith
    refine le_trans ?_ q1
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) F.hexpP
  have hW3 : P ^ (-(3 : ℝ)) ≤ W :=
    (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)).trans hWL
  have hW13 : P ^ (-(3 : ℝ)) ≤ W₁ :=
    (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)).trans hWL1
  -- the exponent `δ_j`
  have hlogP := F.hlogP
  have halog := F.halog
  obtain ⟨d0, d1, d2⟩ := frameDelta_bounds (ν := ν) (β := β) (lam := lam j β) ha hμ1
    (by rw [← hP]; exact hlogP) (by rw [← hP]; exact halog) l1
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = frameDelta ν β (lam j β) := ⟨_, rfl⟩
  rw [← hδ] at d0 d1 d2
  have he0 : 0 ≤ ν⁻¹ * δ := mul_nonneg (inv_nonneg.mpr hν0.le) d0
  have he1 : ν⁻¹ * δ ≤ 1 := by
    have := mul_le_mul hLi2 d1 d0 (by norm_num)
    linarith
  have hκϖ : P ^ (ν⁻¹ * δ) ≤ κ * ϖ := by
    have q := varpi_lower N₀ (a := refA ν β) (P := P) (e := ν⁻¹ * δ) ha0.le hP0 he0 he1
    rw [hκ, hϖ]; unfold frameVarpi
    rw [← hP, ← hδ]; exact q
  have hκϖ1 : 1 ≤ κ * ϖ := one_le_mul_of_one_le_of_one_le hκ1 hϖ1
  have hW0 : 0 < W := by rw [hW]; exact gaussW_pos _ _ _
  have hW10 : 0 < W₁ := by rw [hW₁]; exact gaussW_pos _ _ _
  have wr1 : W ^ (1 - δ) ≤ W * (κ * ϖ) :=
    (weight_rpow hP1 hWL d0).trans (mul_le_mul_of_nonneg_left hκϖ hW0.le)
  have wr2 : W₁ ^ (1 - δ) ≤ W₁ * (κ * ϖ) := by
    refine (weight_rpow hP1 hWL1 d0).trans (mul_le_mul_of_nonneg_left ?_ hW10.le)
    refine le_trans ?_ hκϖ
    refine Real.rpow_le_rpow_of_exponent_le hP1 ?_
    exact mul_le_mul_of_nonneg_right ((one_le_inv₀ hν0).mpr hν2.le) d0
  have hcD := cold_derivs (u' := u') (v' := v') (θ := 1 - δ) ha1 hν1 hP1 hH hM0.le hκϖ1 hW hW₁ rfl
    hWμ hW1 hW3 hW13 wr1 wr2 (by
      have := B.coldF (1 - δ) (by linarith) (by linarith) d2
      rw [← hM, ← hW, ← hW₁] at this
      exact this)
  -- the derivatives of `F_a`
  obtain ⟨-, m2⟩ := EdgeFam.mu_compare ha hν1 hν2.le hmu
  have e1 : ∀ x, ‖(refFaU1 ν β x : ℂ)‖ = |asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x +
      x * f2 (refA ν β) (refMu ν β) ν (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW canonK canonK' β ν (mZero canonK canonK' β ν)) x| := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs]; unfold refFaU1; rw [abs_neg]
  have e2 : ∀ x, ‖(refFaV1 ν β x : ℂ)‖ = |asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x +
      x * w2 (refA ν β) ν (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) x| := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs]; unfold refFaV1; rw [abs_neg]
  have hF1 : ∀ x ∈ Icc 0 (cutPoint (-K) P),
      ouW (refA ν β / ν) x * ‖(refFaU1 ν β x : ℂ)‖ ≤ 72 * refA ν β * (refMu ν β * P) ∧
      ouW (refA ν β) x * ‖(refFaV1 ν β x : ℂ)‖ ≤ 14 * refA ν β ^ 2 ∧
      ‖(refFaU1 ν β x : ℂ)‖ ≤ 144 * refA ν β ^ 3 * P ∧
      ‖(refFaV1 ν β x : ℂ)‖ ≤ 14 * refA ν β ^ 2 * P := by
    intro x hx
    obtain ⟨-, r2, r3⟩ := FR.cold x hx
    rw [← e1] at r2
    rw [← e2] at r3
    have hx2 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 (hx.2.trans hC1)
    refine ⟨r2, r3, ?_, ?_⟩
    · have hQ : Real.exp (-(refA ν β / (2 * ν))) ≤ ouW (refA ν β / ν) x := by
        unfold ouW
        refine Real.exp_le_exp.mpr ?_
        have q3 := mul_le_mul_of_nonneg_left hx2 (by positivity : 0 ≤ refA ν β / (2 * ν))
        have e3 : refA ν β / ν * x ^ 2 / 2 = refA ν β / (2 * ν) * x ^ 2 := by field_simp
        rw [e3]; linarith
      have hQ0 := Real.exp_pos (-(refA ν β / (2 * ν)))
      refine le_of_mul_le_mul_left (?_ : Real.exp (-(refA ν β / (2 * ν))) * _ ≤
        Real.exp (-(refA ν β / (2 * ν))) * _) hQ0
      refine (mul_le_mul_of_nonneg_right hQ (norm_nonneg _)).trans (r2.trans ?_)
      have := mul_le_mul_of_nonneg_left m2 (by positivity : 0 ≤ 72 * refA ν β * P)
      linarith
    · have hQ : 1 / P ≤ ouW (refA ν β) x := by
        have q3 : Real.exp (-(refA ν β / 2)) ≤ ouW (refA ν β) x := by
          unfold ouW
          refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_left hx2 ha0.le
          linarith
        refine le_trans ?_ q3
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos _) F.hexpP
      have q4 := (mul_le_mul_of_nonneg_right hQ (norm_nonneg (refFaV1 ν β x : ℂ))).trans r3
      rw [one_div, inv_mul_le_iff₀ hP0] at q4
      linarith
  -- values on the strip
  obtain ⟨X, hX⟩ : ∃ X, X = N₂ * refA ν β ^ 10 * M := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hcX : ‖c‖ ≤ X := by
    rw [← hM, hX]
    exact le_mul_of_one_le_left hM0.le (one_le_mul_of_one_le_of_one_le hN₂ (one_le_pow₀ ha1))
  have hχs : ∀ x ∈ Icc xc xh, ‖u x - c * (refFaU ν β x : ℂ)‖ ≤ X ∧
      ‖v x - c * (refFaV ν β x : ℂ)‖ ≤ X := by
    intro x hx
    obtain ⟨k1, k2⟩ := B.chi x hx
    have q : N₂ * refA ν β ^ 9 * ‖c‖ ≤ X := by
      rw [← hM, hX]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpw (by norm_num)) (by linarith))
        hM0.le
    exact ⟨k1.trans q, k2.trans q⟩
  have hfP : ∀ x, 0 ≤ x → 0 < asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ∧
      asmF canonK canonK' β ν (mZero canonK canonK' β ν) x ≤ 4 * P * (1 + x) ^ 2 := by
    intro x hx
    obtain ⟨k1, k2, -⟩ := hf0 x hx
    rw [hP]; exact ⟨k1, k2⟩
  have hsd := chi_strip_deriv hν1 hν2 hK1 F FR hfP D hEc hFc (abs_le.mpr ⟨by linarith, l2⟩)
    (fun x hx => by
      have h := R.hasDeriv hx
      rwa [evenExt_of_nonneg hx.le, evenExt_of_nonneg hx.le] at h) hcX hχs
  -- the derivatives on the cold side
  obtain ⟨T, hT⟩ : ∃ T, T = 500 * (N₂ + κ) * (refA ν β ^ 10 * ϖ * M) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hXT : 500 * X ≤ T := by
    rw [hX, hT]
    have q1 : refA ν β ^ 10 * M ≤ refA ν β ^ 10 * ϖ * M :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hϖ1) hM0.le
    have q2 := mul_le_mul (by linarith : 500 * N₂ ≤ 500 * (N₂ + κ)) q1 (by positivity) (by linarith)
    linarith
  have hsub : ∀ {y : ℂ} {r A B : ℝ}, ‖y‖ ≤ A → ‖(r : ℂ)‖ ≤ B → ‖y - c * (r : ℂ)‖ ≤ A + M * B := by
    intro y r A B h h'
    refine (norm_sub_le _ _).trans (add_le_add h ?_)
    rw [norm_mul, ← hM]; exact mul_le_mul_of_nonneg_left h' hM0.le
  have hder : ∀ x ∈ Icc 0 (cutPoint (-K) P), ‖u' x - c * (refFaU1 ν β x : ℂ)‖ ≤ T * P ∧
      ‖v' x - c * (refFaV1 ν β x : ℂ)‖ ≤ T * P := by
    intro x hx
    rcases le_total x xc with h | h
    · obtain ⟨-, k1, k2⟩ := hcD x ⟨hx.1, h⟩
      obtain ⟨-, -, k3, k4⟩ := hF1 x hx
      have q0 : 0 ≤ refA ν β ^ 10 * ϖ * M * P := by positivity
      have q1 : 84 * refA ν β * (κ * ϖ) * (P * M) ≤ 84 * κ * (refA ν β ^ 10 * ϖ * M * P) := by
        have r1 := hpw (by norm_num : 1 ≤ 10)
        rw [pow_one] at r1
        have := mul_le_mul_of_nonneg_left r1 (by positivity : 0 ≤ 84 * κ * (ϖ * M * P))
        linarith
      have q2 : ∀ {t : ℝ} {k : ℕ}, 0 ≤ t → k ≤ 10 →
          M * (t * refA ν β ^ k * P) ≤ t * κ * (refA ν β ^ 10 * ϖ * M * P) := by
        intro t k ht hk
        have r1 : refA ν β ^ k ≤ κ * (refA ν β ^ 10 * ϖ) := by
          refine (hpw hk).trans ?_
          have r2 : refA ν β ^ 10 ≤ refA ν β ^ 10 * ϖ := le_mul_of_one_le_right (by positivity) hϖ1
          exact r2.trans (le_mul_of_one_le_left (by positivity) hκ1)
        have := mul_le_mul_of_nonneg_left r1 (by positivity : 0 ≤ t * (M * P))
        linarith
      have q3 : 228 * κ * (refA ν β ^ 10 * ϖ * M * P) ≤ T * P := by
        rw [hT]
        have := mul_le_mul_of_nonneg_right (by linarith : 228 * κ ≤ 500 * (N₂ + κ)) q0
        linarith
      constructor
      · refine (hsub k1 k3).trans ?_
        have := q2 (t := 144) (k := 3) (by norm_num) (by norm_num)
        linarith
      · refine (hsub k2 k4).trans ?_
        have := q2 (t := 14) (k := 2) (by norm_num) (by norm_num)
        have r3 : 0 ≤ κ * (refA ν β ^ 10 * ϖ * M * P) := by positivity
        linarith
    · obtain ⟨k1, k2⟩ := hsd x ⟨h, hx.2.trans (by linarith)⟩
      have q := mul_le_mul_of_nonneg_right hXT hP0.le
      exact ⟨by linarith, by linarith⟩
  -- the derivatives of `χ`
  have hrepU : ContinuousOn u' (Ici 0) := by
    rw [hu']; exact (ouRep_domain D.ha ⟨_, (Submodule.mem_prod.mp φ.2).1⟩).1
  have hrepV : ContinuousOn v' (Ici 0) := by
    rw [hv']; exact (ouRep_domain D.ha ⟨_, (Submodule.mem_prod.mp φ.2).2⟩).1
  have hU0 : u' 0 = 0 := by
    rw [hu']; exact (ouRep_domain D.ha ⟨_, (Submodule.mem_prod.mp φ.2).1⟩).2.1
  have hV0 : v' 0 = 0 := by
    rw [hv']; exact (ouRep_domain D.ha ⟨_, (Submodule.mem_prod.mp φ.2).2⟩).2.1
  have hdχ : ∀ x, 0 < x → HasDerivAt χu (u' x - c * (refFaU1 ν β x : ℂ)) x ∧
      HasDerivAt χv (v' x - c * (refFaV1 ν β x : ℂ)) x := by
    intro x hx
    rw [hχu, hχv]
    exact ⟨(R.hasDeriv hx).1.1.sub (((dF x hx).1.ofReal_comp).const_mul c),
      (R.hasDeriv hx).2.1.sub (((dF x hx).2.ofReal_comp).const_mul c)⟩
  have hχu' : ∀ x, χu x = u x - c * (refFaU ν β x : ℂ) := fun x => by rw [hχu]
  have hχv' : ∀ x, χv x = v x - c * (refFaV ν β x : ℂ) := fun x => by rw [hχv]
  have hgν : ∀ x, gwNu (refA ν β) ν x = ouW (refA ν β / ν) x := fun x => by
    unfold gwNu ouW; congr 1; ring
  have hg1 : ∀ x, gw (refA ν β) x = ouW (refA ν β) x := fun x => (ouW_eq_gw _ x).symm
  refine ⟨fun x => u' x - c * (refFaU1 ν β x : ℂ), fun x => v' x - c * (refFaV1 ν β x : ℂ), hdχ,
    hrepU.sub (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn cF1)),
    hrepV.sub (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn cF2)),
    by simp only [hU0, zF1]; simp, by simp only [hV0, zF2]; simp, fun x hx => ?_, fun x hx => ?_,
    ?_⟩
  · -- (a) the hot side
    have hx1 : 1 ≤ x := hZ1.trans hx
    have hx0 : 0 ≤ x := by linarith
    obtain ⟨k1, k2, k3, k4⟩ := B.hot x hx
    rw [← hM] at k1 k2 k3 k4
    obtain ⟨r1, r2⟩ := FR.hot x hx
    rw [← e2] at r1
    rw [← e1] at r2
    have hq0 : 0 < P ^ (-H) := Real.rpow_pos_of_pos hP0 _
    -- the value of `F_{a,v}`
    have hFV : ‖(refFaV ν β x : ℂ)‖ ≤ 2 * Cr * refA ν β ^ 6 + 6 * (x - cutPoint K P) := by
      have h11 := (convex_Icc (cutPoint K P) x).norm_image_sub_le_of_norm_hasDerivWithin_le
        (C := 6) (f := refFaV ν β) (f' := refFaV1 ν β)
        (fun t ht => ((dF t (by linarith [ht.1])).2).hasDerivWithinAt)
        (fun t ht => by
          have := (FR.hot t ht.1).1
          rw [← e2, Complex.norm_real] at this
          exact this) (⟨le_rfl, hx⟩ : cutPoint K P ∈ Icc (cutPoint K P) x)
        (⟨hx, le_rfl⟩ : x ∈ Icc (cutPoint K P) x)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ x - cutPoint K P)]
        at h11
      have h12 : |refFaV ν β (cutPoint K P)| ≤ 2 * Cr * refA ν β ^ 6 := by
        have h13 := F.hstripZ (cutPoint K P) ⟨le_rfl, hZh⟩
        rw [refFaV_eq (by linarith), show -(cutPoint K P *
          asmW' canonK canonK' β ν (mZero canonK canonK' β ν) (cutPoint K P)) - 2 =
          -(cutPoint K P * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) (cutPoint K P) + 2)
          by ring, abs_neg]
        exact h13
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h14 := abs_sub_abs_le_abs_sub (refFaV ν β x) (refFaV ν β (cutPoint K P))
      linarith
    have hFU : ‖(refFaU ν β x : ℂ)‖ = |x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x| := by
      rw [Complex.norm_real, Real.norm_eq_abs, refFaU_eq hx0, abs_neg]
    constructor
    · rw [hχv']
      have q1 := hsub k3 hFV
      have q2 : ‖v' x‖ ≤ N₂ * refA ν β ^ 9 * M * (1 + x) :=
        (le_mul_of_one_le_left (norm_nonneg _) hx1).trans k4
      have q3 := hsub q2 r1
      have q4 := hθ2 (t := 2 * N₂ + 2 * Cr + 12) (k := 9) (by linarith) (by rw [hC]; linarith)
        (by norm_num)
      have q5 := mul_le_mul_of_nonneg_right q4 (by linarith : 0 ≤ 1 + x)
      have q6 : refA ν β ^ 6 ≤ refA ν β ^ 9 := hpw (by norm_num)
      have q7 : M * (2 * Cr * refA ν β ^ 6) ≤ 2 * Cr * (refA ν β ^ 9 * M) * (1 + x) := by
        have r3 := mul_le_mul_of_nonneg_left q6 (by positivity : 0 ≤ 2 * Cr * M)
        have r4 : 2 * Cr * (refA ν β ^ 9 * M) * 1 ≤ 2 * Cr * (refA ν β ^ 9 * M) * (1 + x) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have q8 : M * (6 * (x - cutPoint K P)) + M * 6 ≤ 12 * (refA ν β ^ 9 * M) * (1 + x) := by
        have r3 : M ≤ refA ν β ^ 9 * M := le_mul_of_one_le_left hM0.le (one_le_pow₀ ha1)
        have r4 := mul_le_mul_of_nonneg_right r3 (by linarith : 0 ≤ 1 + x)
        have r5 : M * (x - cutPoint K P + 1) ≤ M * (1 + x) :=
          mul_le_mul_of_nonneg_left (by linarith) hM0.le
        have r6 : 0 ≤ refA ν β ^ 9 * M * (1 + x) := by positivity
        linarith
      linarith
    · rw [hχu']
      have q1 := hsub k1 (le_of_eq hFU)
      have q2 : ‖u' x‖ ≤ P ^ (-H) / P ^ 4 * M * (1 + x) :=
        (le_mul_of_one_le_left (norm_nonneg _) hx1).trans k2
      have q3 := hsub q2 (le_refl ‖(refFaU1 ν β x : ℂ)‖)
      have r3 : P ^ (-H) / P ^ 6 ≤ P ^ (-H) := div_le_self hq0.le (one_le_pow₀ hP1)
      have r4 : P ^ (-H) / P ^ 4 ≤ P ^ (-H) := div_le_self hq0.le (one_le_pow₀ hP1)
      have r5 := mul_le_mul_of_nonneg_right (add_le_add r3 r4)
        (by positivity : 0 ≤ M * (1 + x))
      have r6 := mul_le_mul_of_nonneg_left r2 hM0.le
      have r7 : 2 * (1 + x) + (1 + x) ^ 2 ≤ (1 + x) ^ 3 := by
        have t1 : 2 * (1 + x) ≤ (1 + x) * (1 + x) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have t2 : 2 * (1 + x) ^ 2 ≤ (1 + x) * (1 + x) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have t3 : (1 + x) ^ 2 = (1 + x) * (1 + x) := by ring
        have t4 : (1 + x) ^ 3 = (1 + x) * (1 + x) ^ 2 := by ring
        linarith
      have r8 := mul_le_mul_of_nonneg_left r7 (by positivity : 0 ≤ P ^ (-H) * M)
      linarith
  · -- (b) the strip
    have hxs : x ∈ Icc xc xh := by
      obtain ⟨q1, q2⟩ := abs_le.mp hx
      unfold Dyn.etaCoord at q1 q2
      constructor
      · refine hxcK.trans ?_
        unfold cutPoint
        have : (-K * Real.log P - innerC0) / P ≤ x - 1 := by
          rw [div_le_iff₀ hP0]; linarith
        linarith
      · refine le_trans ?_ hZh
        unfold cutPoint
        have : x - 1 ≤ (K * Real.log P - innerC0) / P := by
          rw [le_div_iff₀ hP0]; linarith
        linarith
    obtain ⟨k1, k2⟩ := hχs x hxs
    obtain ⟨k3, k4⟩ := hsd x hxs
    rw [hχu', hχv']
    have q1 : P⁻¹ * (‖u' x - c * (refFaU1 ν β x : ℂ)‖ + ‖v' x - c * (refFaV1 ν β x : ℂ)‖) ≤
        1000 * X := by
      rw [inv_mul_le_iff₀ hP0]; linarith
    have q2 := hθ2 (t := 1002 * N₂) (k := 10) (by linarith) (by rw [hC]; linarith) (by norm_num)
    have q3 : 1002 * X = 1002 * N₂ * (refA ν β ^ 10 * M) := by rw [hX]; ring
    linarith
  · -- (c) the cold side
    obtain ⟨xe, hxe⟩ : ∃ xe, xe = cutPoint (-K) P - 4 * (refA ν β * ν⁻¹)⁻¹ *
      Real.log (EdgeFam.layerN2.eval (refA ν β)) := ⟨_, rfl⟩
    obtain ⟨⟨x1, x2, -⟩, -, -, -, -, g1, g2, g3, g4, g5, -⟩ := h3 β b3 ν hν1 hν2 (refA ν β) P
      (refMu ν β) (cutPoint (-K) P) xe rfl hP rfl rfl hxe
    obtain ⟨NL, hNL⟩ : ∃ NL, NL = EdgeFam.layerN.eval (refA ν β) := ⟨_, rfl⟩
    rw [← hNL] at g1 g3 g4 g5
    have hNL0 : 0 < NL := by rw [hNL]; exact EdgeFam.layerN.eval_pos ha0.le
    have hNL1 : NL ≤ 1500000 * refA ν β ^ 12 := by rw [hNL]; exact layerN_le ha1
    have hd0 : ∀ x, 0 ≤ refDepth ν β x := fun x => by
      rw [DynCold.refDepth_eq]; exact F0.hd0 x
    have hf1 : ∀ x ∈ Icc 0 (cutPoint (-K) P), 1 ≤ Dyn.profF ν β x := by
      intro x hx
      unfold Dyn.profF; rw [abs_of_nonneg hx.1]; exact (FR.cold x hx).1
    -- `θ` dominates
    have hθX : 14 * X ≤ θ := by
      have q := hθ2 (t := 14 * N₂) (k := 10) (by linarith) (by linarith) (by norm_num)
      have e : 14 * X = 14 * N₂ * (refA ν β ^ 10 * M) := by rw [hX]; ring
      linarith
    have hθT : 14 * (T * NL) ≤ θ := by
      have q := hθ1 (t := 14 * (500 * (N₂ + κ) * 1500000)) (k := 22) (by positivity) (by linarith)
        le_rfl
      have q1 := mul_le_mul_of_nonneg_left hNL1 hT0
      have e : 14 * (500 * (N₂ + κ) * 1500000) * (refA ν β ^ 22 * ϖ * M) =
          14 * (T * (1500000 * refA ν β ^ 12)) := by rw [hT]; ring
      linarith
    have hθP : 71 * (NL * M) ≤ θ := by
      have q := hθ2 (t := 106500000) (k := 12) (by norm_num) (by linarith) (by norm_num)
      have q1 := mul_le_mul_of_nonneg_right hNL1 hM0.le
      linarith
    -- the values on `[0, x_c]`
    have hval : ∀ x ∈ Icc 0 xc, ‖χu x‖ ≤ 71 * (P * M) ∧ ‖χv x‖ ≤ 71 * (P * M) := by
      intro x hx
      obtain ⟨⟨k1, k2⟩, -⟩ := B.cold x hx
      rw [← hM] at k1 k2
      obtain ⟨r1, r2⟩ := FR.val x hx.1
      have q : 30 * P * (1 + x) ≤ 60 * P := by
        have := mul_le_mul_of_nonneg_left (by linarith [hx.2] : 1 + x ≤ 2)
          (by positivity : 0 ≤ 30 * P)
        linarith
      have q1 : ‖(refFaU ν β x : ℂ)‖ ≤ 60 * P := by
        rw [Complex.norm_real, Real.norm_eq_abs, refFaU_eq hx.1, abs_neg]; exact r1.trans q
      have q2 : ‖(refFaV ν β x : ℂ)‖ ≤ 60 * P := by
        rw [Complex.norm_real, Real.norm_eq_abs, refFaV_eq hx.1,
          show -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 =
            -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) by ring, abs_neg]
        exact r2.trans q
      rw [hχu', hχv']
      have r3 := hsub k1 q1
      have r4 := hsub k2 q2
      exact ⟨by linarith, by linarith⟩
    have hvalX : ∀ x ∈ Icc xc (cutPoint (-K) P), ‖χu x‖ ≤ X ∧ ‖χv x‖ ≤ X := by
      intro x hx
      rw [hχu', hχv']
      exact hχs x ⟨hx.1, hx.2.trans (by linarith)⟩
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hfx := hf1 x hx
    have hdx := hd0 x
    -- the layer: `|χ| ≤ X + T·NL·y`, `y = (x(−K) − x)P/NL`
    have hlayer : xe ≤ x → ∃ y : ℝ, 0 ≤ y ∧ y = (cutPoint (-K) P - x) * P / NL ∧
        ‖χu x‖ ≤ X + T * NL * y ∧ ‖χv x‖ ≤ X + T * NL * y := by
      intro hxl
      have hsubI : Icc xe (cutPoint (-K) P) ⊆ Icc 0 (cutPoint (-K) P) :=
        Icc_subset_Icc_left (by linarith)
      have hxI : x ∈ Icc xe (cutPoint (-K) P) := ⟨hxl, hx.2⟩
      have hCI : cutPoint (-K) P ∈ Icc xe (cutPoint (-K) P) := ⟨x2.le, le_rfl⟩
      have m1 := (convex_Icc xe (cutPoint (-K) P)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (C := T * P) (f := χu) (f' := fun x => u' x - c * (refFaU1 ν β x : ℂ))
        (fun t ht => (hdχ t (by linarith [ht.1])).1.hasDerivWithinAt)
        (fun t ht => (hder t (hsubI ht)).1) hCI hxI
      have m2 := (convex_Icc xe (cutPoint (-K) P)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (C := T * P) (f := χv) (f' := fun x => v' x - c * (refFaV1 ν β x : ℂ))
        (fun t ht => (hdχ t (by linarith [ht.1])).2.hasDerivWithinAt)
        (fun t ht => (hder t (hsubI ht)).2) hCI hxI
      obtain ⟨v1, v2⟩ := hvalX (cutPoint (-K) P) ⟨hxcK, le_rfl⟩
      have hn : ‖x - cutPoint (-K) P‖ = cutPoint (-K) P - x := by
        rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]
      rw [hn] at m1 m2
      have tri : ∀ z w : ℂ, ‖z‖ ≤ ‖w‖ + ‖z - w‖ := fun z w => by
        have := norm_add_le w (z - w)
        rwa [add_sub_cancel] at this
      refine ⟨(cutPoint (-K) P - x) * P / NL, div_nonneg (mul_nonneg (by linarith [hx.2]) hP0.le)
        hNL0.le, rfl, ?_, ?_⟩
      · have e : T * NL * ((cutPoint (-K) P - x) * P / NL) = T * P * (cutPoint (-K) P - x) := by
          field_simp
        rw [e]; linarith [tri (χu x) (χu (cutPoint (-K) P))]
      · have e : T * NL * ((cutPoint (-K) P - x) * P / NL) = T * P * (cutPoint (-K) P - x) := by
          field_simp
        rw [e]; linarith [tri (χv x) (χv (cutPoint (-K) P))]
    -- from `|χ| ≤ X + T·NL·y` and `1 + y ≤ 14g`
    have hdom : ∀ {t y g : ℝ}, 0 ≤ y → t ≤ X + T * NL * y → 1 + y ≤ 14 * g → t ≤ θ * g := by
      intro t y g hy0 h h'
      have q1 := mul_le_mul_of_nonneg_right hθT hy0
      have q2 := mul_le_mul_of_nonneg_left h' hθ0
      linarith
    -- from `|χ| ≤ 71PM` and `P/NL ≤ g`
    have hdomP : ∀ {t g : ℝ}, t ≤ 71 * (P * M) → P / NL ≤ g → t ≤ θ * g := by
      intro t g h h'
      rw [div_le_iff₀ hNL0] at h'
      have q1 := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ 71 * M)
      have hg : 0 ≤ g := by
        by_contra hneg
        have := mul_neg_of_neg_of_pos (not_le.mp hneg) hNL0
        linarith
      have q2 := mul_le_mul_of_nonneg_right hθP hg
      linarith
    have hdomX : ∀ {t g : ℝ}, t ≤ X → 1 ≤ g → t ≤ θ * g := by
      intro t g h h'
      have q := mul_le_mul_of_nonneg_left h' hθ0
      linarith
    have hhalf : ∀ x : ℝ, xc ≤ x → x ≤ cutPoint (-K) P →
        ouW (refA ν β / ν) x ≤ refMu ν β ∧ ouW (refA ν β) x ≤ 100 * refA ν β ^ 2 / P := by
      intro x h1 h2
      have hxc00 : 0 ≤ xc := by linarith
      constructor
      · refine le_trans ?_ hWμ
        rw [hW, ← gaussW_eq_ouW]
        exact gaussW_anti ha0.le hν0 hxc00 h1
      · refine le_trans ?_ hW1
        rw [hW₁, show refA ν β = refA ν β / 1 by rw [div_one], ← gaussW_eq_ouW, div_one]
        exact gaussW_anti ha0.le one_pos hxc00 h1
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- the fuel value
      rcases le_total xe x with h | h
      · obtain ⟨y, hy0, hye, n1, -⟩ := hlayer h
        refine hdom hy0 n1 ?_
        have := (g1 x ⟨h, hx.2⟩).2
        rw [← hye] at this
        linarith
      · rcases le_total x xc with h' | h'
        · exact hdomP (hval x ⟨hx0, h'⟩).1 (g3 x ⟨hx0, h⟩)
        · exact hdomX (hvalX x ⟨h', hx.2⟩).1 hfx
    · -- the temperature value
      rcases le_total xe x with h | h
      · obtain ⟨y, hy0, hye, -, n2⟩ := hlayer h
        refine hdom hy0 n2 ?_
        have := g4 x ⟨h, hx.2⟩
        rw [← hye] at this
        linarith
      · rcases le_total x xc with h' | h'
        · exact hdomP (hval x ⟨hx0, h'⟩).2 (by linarith [g5 x ⟨hx0, h⟩])
        · exact hdomX (hvalX x ⟨h', hx.2⟩).2 (by linarith)
    · -- the fuel gradient
      rw [hgν]
      have hμPM : 0 ≤ refMu ν β * P := by positivity
      rcases le_total x xc with h' | h'
      · obtain ⟨⟨k1, -⟩, -, -⟩ := hcD x ⟨hx0, h'⟩
        obtain ⟨r1, -, -, -⟩ := hF1 x hx
        rw [gaussW_eq_ouW] at k1
        have m0 := (ouW_pos (refA ν β / ν) x).le
        have q1 := mul_le_mul_of_nonneg_left (hsub (le_refl ‖u' x‖) (le_refl ‖(refFaU1 ν β x : ℂ)‖)) m0
        have q2 := mul_le_mul_of_nonneg_left r1 hM0.le
        have q5 : 84 * κ * (refA ν β * ϖ * M) + 72 * (refA ν β * M) ≤ θ := by
          have q6 := hθ1 (t := 84 * κ + 72) (k := 1) (by linarith) (by linarith) (by norm_num)
          rw [pow_one] at q6
          have q7 : refA ν β * M ≤ refA ν β * ϖ * M :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha0.le hϖ1) hM0.le
          linarith
        have q8 := mul_le_mul_of_nonneg_right q5 hμPM
        linarith
      · obtain ⟨w1', -⟩ := hhalf x h' hx.2
        have q1 := mul_le_mul w1' (hsd x ⟨h', hx.2.trans (by linarith)⟩).1 (norm_nonneg _) hμ0.le
        have q2 := hθ2 (t := 500 * N₂) (k := 10) (by linarith) (by linarith) (by norm_num)
        have e : 500 * X = 500 * N₂ * (refA ν β ^ 10 * M) := by rw [hX]; ring
        have q3 := mul_le_mul_of_nonneg_right (e ▸ q2 : 500 * X ≤ θ) hμPM
        linarith
    · -- the temperature gradient
      rw [hg1]
      rcases le_total x xc with h' | h'
      · obtain ⟨⟨-, k1⟩, -, -⟩ := hcD x ⟨hx0, h'⟩
        obtain ⟨-, r1, -, -⟩ := hF1 x hx
        rw [gaussW_eq_ouW, div_one] at k1
        have m0 := (ouW_pos (refA ν β) x).le
        have q1 := mul_le_mul_of_nonneg_left (hsub (le_refl ‖v' x‖) (le_refl ‖(refFaV1 ν β x : ℂ)‖)) m0
        have q2 := mul_le_mul_of_nonneg_left r1 hM0.le
        have q6 := hθ1 (t := 8400 * κ + 14) (k := 3) (by linarith) (by linarith) (by norm_num)
        have q7 : refA ν β ^ 2 * M ≤ refA ν β ^ 3 * ϖ * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM0.le
          exact (hpw (by norm_num)).trans (le_mul_of_one_le_right (by positivity) hϖ1)
        linarith
      · obtain ⟨-, w1'⟩ := hhalf x h' hx.2
        have q1 := mul_le_mul w1' (hsd x ⟨h', hx.2.trans (by linarith)⟩).2 (norm_nonneg _)
          (by positivity)
        have q2 := hθ2 (t := 50000 * N₂) (k := 12) (by linarith) (by linarith) (by norm_num)
        have e : 100 * refA ν β ^ 2 / P * (500 * (P * X)) = 50000 * N₂ * (refA ν β ^ 12 * M) := by
          rw [hX]; field_simp; ring
        rw [e] at q1
        exact q1.trans q2

end ThermoBlowup.FrameCol
