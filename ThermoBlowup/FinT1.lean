/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track T (Part 1): Transfer Foundations, Operator Difference, Central & Pin MVT

Provides the shared foundations for `ct17_transfer_diff` (T1) and `uc8:initial` (T3):
1. Unconditional `MemLp` & domain transfer (`ct17_memLp_domain_final`) via `IsNamed.columns_transfer`.
2. Monotonicity and nearby-scale calculus (`scale_monotone_and_near`, `cutPoint_mono_of_near`) valid
   on the full nearby regime `as - a₀ ≤ 1` (`δ = log(β / β₀) ≤ 5/9`, `P₀ ≤ P_r ≤ Ps ≤ 2 P₀`).
3. Gaussian weight monotonicity (`norm_toLpOU_mono`, `norm_toX2_mono`) and crude polynomial `L²`
   bounds (`norm_toLpOU_of_poly`).
4. `IsPrepFinite` and `prepFnNorm` algebra (`isPrepFinite_of_bounds`, `isPrepFinite_add`,
   `isPrepFinite_smul`, `prepFnNorm_and_finite_of_parts`, `prepFnNorm_add_le`, `prepFnNorm_smul_le`).
5. Exact artificial-operator splitting (`artOp_eq_linOp_sub_central`) and exact classical operator
   difference (`linOp_diff_classical`) into dilation + `μ`-shift + `R10.burnSource hReact`.
6. Central projection transfer bound (`central_proj_transfer_family`, via `exists_smoothModes` +
   `central_dot_family` + Banach MVT in `log β`).
7. Pin difference transfer bound (`pin_diff_transfer_family`, via `fimiv7_pinderivative_family` +
   real MVT in `log β`) and crude pin bound (`pin_abs_bound_family`).
-/
import ThermoBlowup.FinStmt1
import ThermoBlowup.ExactEvolution
import ThermoBlowup.ExactCentral
import ThermoBlowup.ExactFaDot
import ThermoBlowup.FimiPinFamily
import ThermoBlowup.ReactBridgeNear

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real
open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final
open ThermoBlowup.Modes ThermoBlowup.Exact ThermoBlowup.PinDer ThermoBlowup.Reg ThermoBlowup.CentralCol

namespace ThermoBlowup.Dyn.Final.T

/-! ### Section 1: Unconditional `MemLp` & domain transfer -/

/-- **Unconditional `MemLp` and operator-domain membership** of `F₀` and `φ_j^{(β₀)}`
(`j ∈ unstableModes`) in `X_s²` for all large `β₀` and any `β` (no cut condition and no
`as - a₀ ≤ 1` restriction). -/
theorem ct17_memLp_domain_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ β₁ : ℝ, Φ.β₁ ≤ β₁ ∧
      ∀ (β₀ β : ℝ) (hβ₀ : Φ.β₁ ≤ β₀) (hβ : Φ.β₁ ≤ β), β₁ ≤ β₀ →
        let as := refA ν β
        let S₀ := Φ.PF.five β₀ hβ₀
        let Ds := Φ.PF.coupled β hβ
        let emb : (ℝ → ℝ) → (ℝ → ℝ) → H2Space as := fun u v =>
          (R10.toLpOU as (fun x => (u x : ℂ)), R10.toLpOU as (fun x => (v x : ℂ)))
        let F0 : H2Space as := emb (refFaU ν β₀) (refFaV ν β₀)
        MemLp (fun x => (refFaU ν β₀ x : ℂ)) 2 (ouMeasure as) ∧
        MemLp (fun x => (refFaV ν β₀ x : ℂ)) 2 (ouMeasure as) ∧
        F0 ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) ∧
        ∀ j ∈ unstableModes,
          MemLp (fun x => (S₀.phiU j x : ℂ)) 2 (ouMeasure as) ∧
          MemLp (fun x => (S₀.phiV j x : ℂ)) 2 (ouMeasure as) ∧
          emb (S₀.phiU j) (S₀.phiV j) ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha) := by
  obtain ⟨βtr, htr⟩ := Φ.isNamed.columns_transfer
  refine ⟨max Φ.β₁ βtr, le_max_left _ _, fun β₀ β hβ₀ hβ hβ₀_ge => ?_⟩
  have h1 := htr β₀ hβ₀ ((le_max_right _ _).trans hβ₀_ge) (refA ν β) (Φ.PF.coupled β hβ).ha
  refine ⟨h1.2.1, h1.2.2.1, h1.2.2.2.2, fun j _ => ?_⟩
  obtain ⟨mU, mV, heq, hdom⟩ := h1.1 j
  refine ⟨mU, mV, ?_⟩
  change toX2 (refA ν β) ((Φ.PF.five β₀ hβ₀).phiU j) ((Φ.PF.five β₀ hβ₀).phiV j) ∈ _
  rw [← heq]
  exact hdom

/-! ### Section 2: Scale monotonicity, nearby parameter calculus, and cut inclusion -/

/-- Exact MVT helper on `[a, b]` for a Banach-space-valued function with bounded local derivative. -/
lemma norm_sub_le_of_hasDerivAt_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b M : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, ∃ d : E, HasDerivAt f d t ∧ ‖d‖ ≤ M) :
    ‖f b - f a‖ ≤ M * (b - a) := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun t => deriv f t) (s := Icc a b) (C := M)
    (fun t ht => (hd t ht).choose_spec.1.hasDerivWithinAt.congr_deriv
      (hd t ht).choose_spec.1.deriv.symm)
    (fun t ht => by
      obtain ⟨d, hdt, hdb⟩ := hd t ht
      rw [hdt.deriv]; exact hdb)
    (convex_Icc a b) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h
  exact h

/-- Exact MVT helper on `[a, b]` for a real function with bounded local derivative. -/
lemma abs_sub_le_of_hasDerivAt_bound {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, ∃ d : ℝ, HasDerivAt f d t ∧ |d| ≤ M) :
    |f b - f a| ≤ M * (b - a) := by
  have h := norm_sub_le_of_hasDerivAt_bound hab (f := f) (M := M) fun t ht => by
    obtain ⟨d, hdt, hdb⟩ := hd t ht
    exact ⟨d, hdt, by rwa [Real.norm_eq_abs]⟩
  rwa [Real.norm_eq_abs] at h

/-- Monotone increasing helper on `[a, b]` from nonnegative local derivative. -/
lemma mono_of_hasDerivAt_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d) :
    f a ≤ f b := by
  have hcont : ContinuousOn f (Icc a b) := fun t ht =>
    (hd t ht).choose_spec.1.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Ioo a b) := fun t ht =>
    (hd t (Ioo_subset_Icc_self ht)).choose_spec.1.differentiableAt.differentiableWithinAt
  have hnn : ∀ t ∈ interior (Icc a b), 0 ≤ deriv f t := fun t ht => by
    rw [interior_Icc] at ht
    obtain ⟨d, hdt, hdn⟩ := hd t (Ioo_subset_Icc_self ht)
    rw [hdt.deriv]; exact hdn
  exact monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont (by rwa [interior_Icc]) hnn
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

set_option maxHeartbeats 1200000 in
/-- **Uniform scale monotonicity and nearby-regime comparisons** for the canonical family:
for `β₁ ≤ β₀ ≤ β` and `ν ∈ [1/2, 1]`, with `δ = log (β / β₀)`:
- `a₀ ≤ as`, `P₀ ≤ Ps`, `0 ≤ δ`, `as - a₀ ≤ (11 / 5) * δ`, `|μ_s - μ₀| ≤ 5 * δ`, `Ps - P₀ ≤ 3 * Ps * δ`;
- for every `r ∈ [β₀, β]`, `a₀ ≤ a_r ≤ as` and `P₀ ≤ P_r ≤ Ps`;
- when `as - a₀ ≤ 1`: `δ ≤ 5 / 9`, `Ps ≤ 2 * P₀`, `log Ps ≤ log P₀ + 1`, and for every `r ∈ [β₀, β]`,
  `Ps ≤ 2 * P_r`. -/
theorem scale_monotone_and_near :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β₀ β : ℝ, β₁ ≤ β₀ → β₀ ≤ β →
      let a₀ := refA ν β₀
      let as := refA ν β
      let P₀ := refP ν β₀
      let Ps := refP ν β
      let δ := Real.log (β / β₀)
      (50000 ≤ a₀ ∧ 10 ^ 8 ≤ P₀ ∧ 0 < refMu ν β₀ ∧ refMu ν β₀ ≤ 1 ∧
       50000 ≤ as ∧ 10 ^ 8 ≤ Ps ∧ 0 < refMu ν β ∧ refMu ν β ≤ 1 ∧
       Real.log P₀ ≤ a₀ ∧ Real.log Ps ≤ as ∧
       Real.exp (a₀ / 2) ≤ P₀ ∧ Real.exp (as / 2) ≤ Ps) ∧
      (0 ≤ δ ∧ a₀ ≤ as ∧ P₀ ≤ Ps ∧
       as - a₀ ≤ 11 / 5 * δ ∧ |refMu ν β - refMu ν β₀| ≤ 5 * δ ∧
       Ps - P₀ ≤ 3 * Ps * δ ∧
       ∀ r ∈ Icc β₀ β, a₀ ≤ refA ν r ∧ refA ν r ≤ as ∧ P₀ ≤ refP ν r ∧ refP ν r ≤ Ps) ∧
      (as - a₀ ≤ 1 →
        δ ≤ 5 / 9 ∧ Ps ≤ 2 * P₀ ∧ Real.log Ps ≤ Real.log P₀ + 1 ∧
        ∀ r ∈ Icc β₀ β, Ps ≤ 2 * refP ν r ∧ Real.log Ps ≤ Real.log (refP ν r) + 1) := by
  obtain ⟨βC, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βF, hF⟩ := fixedCut_C1 canonColdFamily
  obtain ⟨βM, hM⟩ := family_a_mu_large canonColdFamily 50000 (μ₀ := 1) one_pos
  obtain ⟨βI, hβI, hI⟩ := near_interval canonColdFamily
  let β₁ : ℝ := max (max βC βF) (max βM (max βI 2))
  have hβ₁_gt1 : 1 < β₁ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨β₁, hβ₁_gt1, fun ν hν β₀ β hβ₀ hβ0s => ?_⟩
  have hβ : β₁ ≤ β := hβ₀.trans hβ0s
  have hge : ∀ r, β₁ ≤ r → βC ≤ r ∧ βF ≤ r ∧ βM ≤ r ∧ βI ≤ r ∧ 2 ≤ r := fun r hr =>
    ⟨((le_max_left _ _).trans (le_max_left _ _)).trans hr,
     ((le_max_right _ _).trans (le_max_left _ _)).trans hr,
     ((le_max_left _ _).trans (le_max_right _ _)).trans hr,
     ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hr,
     ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hr⟩
  obtain ⟨bC₀, bF₀, bM₀, bI₀, b2₀⟩ := hge β₀ hβ₀
  obtain ⟨bCs, bFs, bMs, bIs, b2s⟩ := hge β hβ
  have hcf₀ := hC β₀ bC₀ ν hν
  have hcfs := hC β bCs ν hν
  have hm₀ := hM β₀ bM₀ ν hν
  have hms := hM β bMs ν hν
  have hβ₀_pos : 0 < β₀ := by linarith
  have hβ_pos : 0 < β := by linarith
  have hlog_le : Real.log β₀ ≤ Real.log β := Real.log_le_log hβ₀_pos hβ0s
  have hδ_eq : Real.log (β / β₀) = Real.log β - Real.log β₀ :=
    Real.log_div hβ_pos.ne' hβ₀_pos.ne'
  have hδ0 : 0 ≤ Real.log (β / β₀) := by rw [hδ_eq]; linarith
  have ha_mono : ∀ r₁ r₂, β₁ ≤ r₁ → r₁ ≤ r₂ → refA ν r₁ ≤ refA ν r₂ := by
    intro r₁ r₂ hr₁ hr12
    refine mono_of_hasDerivAt_nonneg hr12 fun t ht => ?_
    obtain ⟨_, bFt, _, _, b2t⟩ := hge t (hr₁.trans ht.1)
    obtain ⟨a', _, _, _, ha', ha1, _, _, _, _, _, _, _, _, _⟩ := hF t bFt ν hν
    exact ⟨a', ha', by
      have ht0 : 0 < t := by linarith
      nlinarith⟩
  have hP_mono : ∀ r₁ r₂, β₁ ≤ r₁ → r₁ ≤ r₂ → refP ν r₁ ≤ refP ν r₂ := by
    intro r₁ r₂ hr₁ hr12
    have h1 := ha_mono r₁ r₂ hr₁ hr12
    have ha1 : 1 ≤ refA ν r₁ := by
      have := (hC r₁ (hge r₁ hr₁).1 ν hν).ha
      change 50000 ≤ refA ν r₁ at this
      linarith
    exact Dyn.V.Pstar_mono_Ici ha1 h1
  have ha0s : refA ν β₀ ≤ refA ν β := ha_mono β₀ β hβ₀ hβ0s
  have hP0s : refP ν β₀ ≤ refP ν β := hP_mono β₀ β hβ₀ hβ0s
  have hmid : ∀ r ∈ Icc β₀ β, refA ν β₀ ≤ refA ν r ∧ refA ν r ≤ refA ν β ∧
      refP ν β₀ ≤ refP ν r ∧ refP ν r ≤ refP ν β := fun r hr =>
    ⟨ha_mono β₀ r hβ₀ hr.1, ha_mono r β (hβ₀.trans hr.1) hr.2,
     hP_mono β₀ r hβ₀ hr.1, hP_mono r β (hβ₀.trans hr.1) hr.2⟩
  have hexp_ge : ∀ b ∈ Icc (Real.log β₀) (Real.log β), β₀ ≤ Real.exp b ∧ Real.exp b ≤ β := by
    intro b hb
    exact ⟨by calc β₀ = Real.exp (Real.log β₀) := (Real.exp_log hβ₀_pos).symm
              _ ≤ Real.exp b := Real.exp_le_exp.mpr hb.1,
           by calc Real.exp b ≤ Real.exp (Real.log β) := Real.exp_le_exp.mpr hb.2
              _ = β := Real.exp_log hβ_pos⟩
  have has_diff : refA ν β - refA ν β₀ ≤ 11 / 5 * Real.log (β / β₀) := by
    have h1 := abs_sub_le_of_hasDerivAt_bound (f := fun b => refA ν (Real.exp b)) hlog_le
      (M := 11 / 5) fun b hb => by
        obtain ⟨hge0, _⟩ := hexp_ge b hb
        obtain ⟨_, bFb, _, _, _⟩ := hge (Real.exp b) (hβ₀.trans hge0)
        obtain ⟨a', _, _, _, ha', ha1, ha2, _, _, _, _, _, _, _, _⟩ := hF (Real.exp b) bFb ν hν
        refine ⟨a' * Real.exp b, ha'.comp b (Real.hasDerivAt_exp b), ?_⟩
        rw [abs_le]; constructor <;> linarith
    rw [Real.exp_log hβ_pos, Real.exp_log hβ₀_pos, ← hδ_eq, abs_of_nonneg (sub_nonneg.mpr ha0s)] at h1
    exact h1
  have hμ_diff : |refMu ν β - refMu ν β₀| ≤ 5 * Real.log (β / β₀) := by
    have h1 := abs_sub_le_of_hasDerivAt_bound (f := fun b => refMu ν (Real.exp b)) hlog_le
      (M := 5) fun b hb => by
        obtain ⟨hge0, _⟩ := hexp_ge b hb
        obtain ⟨_, bFb, bMb, _, _⟩ := hge (Real.exp b) (hβ₀.trans hge0)
        obtain ⟨_, _, μ', _, _, _, _, _, _, hμ', hμb, _, _, _, _⟩ := hF (Real.exp b) bFb ν hν
        have hμ1 : refMu ν (Real.exp b) ≤ 1 := (hM (Real.exp b) bMb ν hν).2.2
        change |Real.exp b * μ'| ≤ 5 * refMu ν (Real.exp b) at hμb
        refine ⟨μ' * Real.exp b, hμ'.comp b (Real.hasDerivAt_exp b), ?_⟩
        have h2 : |μ' * Real.exp b| = |Real.exp b * μ'| := by rw [mul_comm]
        rw [h2]; linarith
    rw [Real.exp_log hβ_pos, Real.exp_log hβ₀_pos, ← hδ_eq] at h1
    exact h1
  have hP_diff : refP ν β - refP ν β₀ ≤ 3 * refP ν β * Real.log (β / β₀) := by
    have h1 := abs_sub_le_of_hasDerivAt_bound (f := fun b => refP ν (Real.exp b)) hlog_le
      (M := 3 * refP ν β) fun b hb => by
        obtain ⟨hge0, hleβ⟩ := hexp_ge b hb
        obtain ⟨_, bFb, _, _, _⟩ := hge (Real.exp b) (hβ₀.trans hge0)
        obtain ⟨_, _, _, P', _, _, _, _, _, _, _, _, hP', hPb, _⟩ := hF (Real.exp b) bFb ν hν
        have hPle : refP ν (Real.exp b) ≤ refP ν β := (hmid (Real.exp b) ⟨hge0, hleβ⟩).2.2.2
        change |Real.exp b * P'| ≤ 3 * refP ν (Real.exp b) at hPb
        refine ⟨P' * Real.exp b, hP'.comp b (Real.hasDerivAt_exp b), ?_⟩
        have h2 : |P' * Real.exp b| = |Real.exp b * P'| := by rw [mul_comm]
        rw [h2]
        exact hPb.trans (mul_le_mul_of_nonneg_left hPle (by norm_num))
    rw [Real.exp_log hβ_pos, Real.exp_log hβ₀_pos, ← hδ_eq, abs_of_nonneg (sub_nonneg.mpr hP0s)] at h1
    exact h1
  refine ⟨⟨hcf₀.ha, hcf₀.hPb, hm₀.2.1, hm₀.2.2, hcfs.ha, hcfs.hPb, hms.2.1, hms.2.2,
      hcf₀.hlogP, hcfs.hlogP, hcf₀.hexpP, hcfs.hexpP⟩,
    ⟨hδ0, ha0s, hP0s, has_diff, hμ_diff, hP_diff, hmid⟩, fun hnear => ?_⟩
  have habs_a : |refA ν β - refA ν β₀| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ha0s)]; exact hnear
  have hδ_le : Real.log (β / β₀) ≤ 5 / 9 := by
    have h1 := (hI ν hν β β₀ bIs bI₀ habs_a).1
    rw [abs_sub_comm, ← hδ_eq, abs_of_nonneg hδ0] at h1
    exact h1
  have hP_near : ∀ r ∈ Icc β₀ β, refP ν β ≤ 2 * refP ν r ∧
      Real.log (refP ν β) ≤ Real.log (refP ν r) + 1 := fun r hr => by
    obtain ⟨har₀, hars, hPr₀, _⟩ := hmid r hr
    have hP₀8 : 10 ^ 8 ≤ refP ν β₀ := hcf₀.hPb
    have hPs8 : 10 ^ 8 ≤ refP ν β := hcfs.hPb
    have ha₀5 : 50000 ≤ refA ν β₀ := hcf₀.ha
    have hPr0 : 0 < refP ν r := by linarith
    have hPs0 : 0 < refP ν β := by linarith
    have har20 : 20 ≤ refA ν r := by linarith
    have has20 : 20 ≤ refA ν β := by linarith
    have hdiff : |refA ν β - refA ν r| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hars)]; linarith
    have h2P : refP ν β ≤ 2 * refP ν r := (Dyn.V.Pstar_near_bounds har20 has20 hdiff).2
    refine ⟨h2P, ?_⟩
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    calc Real.log (refP ν β) ≤ Real.log (2 * refP ν r) := Real.log_le_log hPs0 h2P
      _ = Real.log 2 + Real.log (refP ν r) := Real.log_mul two_ne_zero hPr0.ne'
      _ ≤ Real.log (refP ν r) + 1 := by linarith
  exact ⟨hδ_le, (hP_near β₀ ⟨le_rfl, hβ0s⟩).1, (hP_near β₀ ⟨le_rfl, hβ0s⟩).2, hP_near⟩

/-- **Cut inclusion on the nearby regime**: if `10^8 ≤ P_r ≤ P_s ≤ 2 P_r`, `0 ≤ K_r`, and
`2 * K_r + 2 ≤ K_s`, then `cutPoint K_r P_r ≤ cutPoint K_s P_s`. -/
lemma cutPoint_mono_of_near {P_r P_s K_r K_s : ℝ}
    (hPr : 10 ^ 8 ≤ P_r) (hPle : P_r ≤ P_s) (hP2 : P_s ≤ 2 * P_r)
    (hKr : 0 ≤ K_r) (hK : 2 * K_r + 2 ≤ K_s) :
    cutPoint K_r P_r ≤ cutPoint K_s P_s := by
  have hPr0 : 0 < P_r := by linarith
  have hPs0 : 0 < P_s := by linarith
  have hlog_ge : 4 ≤ Real.log P_r := by
    rw [Real.le_log_iff_exp_le hPr0]
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    have : Real.exp 1 ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 4
    linarith
  have hlog_mono : Real.log P_r ≤ Real.log P_s := Real.log_le_log hPr0 hPle
  have hc0 : |innerC0| ≤ 5 / 4 := by
    obtain ⟨c1, c2⟩ := innerC0_bounds
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlog_s : 4 ≤ Real.log P_s := hlog_ge.trans hlog_mono
  unfold cutPoint
  rw [add_le_add_iff_left, div_le_div_iff₀ hPr0 hPs0]
  have h1 : K_r * Real.log P_r * P_s ≤ 2 * K_r * Real.log P_s * P_r := by
    have hA : K_r * Real.log P_r * P_s ≤ K_r * Real.log P_r * (2 * P_r) :=
      mul_le_mul_of_nonneg_left hP2 (mul_nonneg hKr (by linarith))
    have hB : K_r * Real.log P_r * (2 * P_r) ≤ K_r * Real.log P_s * (2 * P_r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_mono hKr) (by linarith)
    linarith
  have h2 : (-innerC0) * (P_s - P_r) ≤ 2 * Real.log P_s * P_r := by
    have hdiff : 0 ≤ P_s - P_r := sub_nonneg.mpr hPle
    have hdiff2 : P_s - P_r ≤ P_r := by linarith
    have h3 : (-innerC0) * (P_s - P_r) ≤ (5 / 4) * P_r := by
      have : -innerC0 ≤ 5 / 4 := by linarith [(abs_le.mp hc0).1]
      exact (mul_le_mul_of_nonneg_right this hdiff).trans
        (mul_le_mul_of_nonneg_left hdiff2 (by norm_num))
    nlinarith
  have h3 : (2 * K_r + 2) * Real.log P_s * P_r ≤ K_s * Real.log P_s * P_r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by linarith)) hPr0.le
  linarith

/-- Lower bound `0 < cutPoint K P` whenever `0 ≤ K` and `10^8 ≤ P`. -/
lemma cutPoint_pos_of_large {K P : ℝ} (hK : 0 ≤ K) (hP : 10 ^ 8 ≤ P) :
    0 < cutPoint K P := by
  have hP0 : 0 < P := by linarith
  have hlog : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hc0 : innerC0 ≤ 5 / 4 := by linarith [innerC0_bounds.2]
  unfold cutPoint
  have : -(1 / 2 : ℝ) ≤ (K * Real.log P - innerC0) / P := by
    rw [le_div_iff₀ hP0]
    have : 0 ≤ K * Real.log P := mul_nonneg hK hlog
    linarith
  linarith

/-- A pin point `|c₀ + P_r (x - 1)| ≤ 1` for `P₀ ≤ P_r ≤ 2 P₀` lies in `[1/2, 3/2]` and in
`{|c₀ + P₀ (x - 1)| ≤ 4}` (and in `Icc 0 3`). -/
lemma pin_point_near_bounds {P₀ P_r x : ℝ} (hP₀ : 10 ^ 8 ≤ P₀) (hPle : P₀ ≤ P_r)
    (hx : |innerC0 + P_r * (x - 1)| ≤ 1) :
    x ∈ Icc (0 : ℝ) 3 ∧ |innerC0 + P₀ * (x - 1)| ≤ 4 := by
  have hP₀0 : 0 < P₀ := by linarith
  have hPr0 : 0 < P_r := by linarith
  have hc0 : |innerC0| ≤ 5 / 4 := by
    obtain ⟨c1, c2⟩ := innerC0_bounds
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hPrx : P_r * |x - 1| ≤ 9 / 4 := by
    have e : P_r * (x - 1) = (innerC0 + P_r * (x - 1)) - innerC0 := by ring
    have h1 := congrArg abs e
    rw [abs_mul, abs_of_pos hPr0] at h1
    rw [h1]
    have := abs_sub (innerC0 + P_r * (x - 1)) innerC0
    linarith
  have hx1 : |x - 1| ≤ 9 / 4 / P₀ := by
    rw [le_div_iff₀ hP₀0, mul_comm]
    exact (mul_le_mul_of_nonneg_right hPle (abs_nonneg _)).trans hPrx
  have hP₀x : P₀ * |x - 1| ≤ 9 / 4 := by
    have := (le_div_iff₀ hP₀0).mp hx1
    linarith
  have hx1' : |x - 1| ≤ 1 / 2 := by
    have : (9 / 4 : ℝ) / P₀ ≤ 1 / 2 := by rw [div_le_iff₀ hP₀0]; linarith
    exact hx1.trans this
  constructor
  · exact ⟨by linarith [(abs_le.mp hx1').1], by linarith [(abs_le.mp hx1').2]⟩
  · have htri := abs_add_le innerC0 (P₀ * (x - 1))
    rw [abs_mul, abs_of_pos hP₀0] at htri
    linarith

/-! ### Section 3: Gaussian norm monotonicity and polynomial `L²` bounds -/

/-- Gaussian weight monotonicity: `a₁ ≤ a₂ → gw a₂ x ≤ gw a₁ x`. -/
lemma gw_mono_of_le {a₁ a₂ : ℝ} (h : a₁ ≤ a₂) (x : ℝ) : gw a₂ x ≤ gw a₁ x := by
  unfold gw
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])

/-- Monotonicity of the real `L²(gw a)` integral when `a₁ ≤ a₂`. -/
lemma integrableOn_gw_mono {a₁ a₂ : ℝ} (h : a₁ ≤ a₂) {f : ℝ → ℝ}
    (hf_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x)
    (hi : IntegrableOn (fun x => f x * gw a₁ x) (Ioi 0)) :
    IntegrableOn (fun x => f x * gw a₂ x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), f x * gw a₂ x ≤ ∫ x in Ioi (0 : ℝ), f x * gw a₁ x := by
  have hrat : (fun x => f x * gw a₂ x) =
      fun x => Real.exp (-((a₂ - a₁) * x ^ 2 / 2)) * (f x * gw a₁ x) := by
    funext x; unfold gw; rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
  have hmeas : AEStronglyMeasurable (fun x => f x * gw a₂ x) (volume.restrict (Ioi 0)) := by
    rw [hrat]
    exact (Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul hi.aestronglyMeasurable
  have hpt : ∀ x ∈ Ioi (0 : ℝ), f x * gw a₂ x ≤ f x * gw a₁ x := fun x hx =>
    mul_le_mul_of_nonneg_left (gw_mono_of_le h x) (hf_nn x hx)
  have hi2 : IntegrableOn (fun x => f x * gw a₂ x) (Ioi 0) := by
    refine Integrable.mono' hi hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn x hx) (gw_pos a₂ x).le)]
    exact hpt x hx
  exact ⟨hi2, setIntegral_mono_on hi2 hi measurableSet_Ioi hpt⟩

/-- Integrability of a real function against `ouMeasure b` from `Ioi 0` weighted integrability. -/
lemma integrable_ouMeasure_of_gw {b : ℝ} {h : ℝ → ℝ}
    (hi : IntegrableOn (fun x => h x * gw b x) (Ioi 0)) : Integrable h (ouMeasure b) := by
  unfold ouMeasure
  rw [integrable_withDensity_iff (measurable_ouDensity b)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine hi.congr (ae_of_all _ fun x => ?_)
  show h x * gw b x = h x * (ENNReal.ofReal (ouW b x)).toReal
  rw [ENNReal.toReal_ofReal (ouW_pos b x).le]
  unfold gw ouW; congr 2; ring

/-- `MemLp` of a real function coerced to `ℂ` against `ouMeasure b` from `Ioi 0` weighted
square integrability. -/
lemma memLp_ouMeasure_of_gw {b : ℝ} {u : ℝ → ℝ}
    (hmu : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hi : IntegrableOn (fun x => u x ^ 2 * gw b x) (Ioi 0)) :
    MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) := by
  have hmeas_c : AEStronglyMeasurable (fun x => (u x : ℂ)) (ouMeasure b) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hmu).mono_ac (ouMeasure_ac' b)
  rw [memLp_two_iff_integrable_sq_norm hmeas_c]
  refine integrable_ouMeasure_of_gw ?_
  refine hi.congr_fun (fun x _ => ?_) measurableSet_Ioi
  dsimp only
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Monotonicity of `‖R10.toLpOU a (fun x => (u x : ℂ))‖` when `0 < a₁ ≤ a₂`. -/
lemma norm_toLpOU_mono {a₁ a₂ : ℝ} (_ha₁ : 0 < a₁) (h : a₁ ≤ a₂) {u : ℝ → ℝ}
    (hm : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a₁)) :
    MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a₂) ∧
      ‖R10.toLpOU a₂ (fun x => (u x : ℂ))‖ ≤ ‖R10.toLpOU a₁ (fun x => (u x : ℂ))‖ := by
  obtain ⟨hi1, _⟩ := EnergyDom.norm_sq_int hm
  have hi1' : IntegrableOn (fun x => u x ^ 2 * gw a₁ x) (Ioi 0) :=
    hi1.congr_fun (fun x _ => by dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
      measurableSet_Ioi
  obtain ⟨hi2, hle⟩ := integrableOn_gw_mono h (fun x _ => sq_nonneg _) hi1'
  have hmeas_c : AEStronglyMeasurable (fun x => (u x : ℂ)) (ouMeasure a₂) :=
    hm.aestronglyMeasurable.mono_ac ((ouMeasure_ac' a₂).trans (ouMeasure_ac a₁))
  have hm2 : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a₂) := by
    rw [memLp_two_iff_integrable_sq_norm hmeas_c]
    refine integrable_ouMeasure_of_gw ?_
    exact hi2.congr_fun (fun x _ => by dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
      measurableSet_Ioi
  refine ⟨hm2, ?_⟩
  rw [norm_toLpOU_real hm2, norm_toLpOU_real hm]
  exact Real.sqrt_le_sqrt hle

/-- Monotonicity of `‖toX2 a u v‖` when `0 < a₁ ≤ a₂`. -/
lemma norm_toX2_mono {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (h : a₁ ≤ a₂) {u v : ℝ → ℝ}
    (hmu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a₁))
    (hmv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a₁)) :
    ‖toX2 a₂ u v‖ ≤ ‖toX2 a₁ u v‖ := by
  have h1 := (norm_toLpOU_mono ha₁ h hmu).2
  have h2 := (norm_toLpOU_mono ha₁ h hmv).2
  unfold toX2
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le_max h1 h2

/-- Relating `√(∫ (u² + v²) gw a)` to `‖toLpOU a u‖` and `‖toLpOU a v‖`. -/
lemma sqrt_int_sq_add_eq {a : ℝ} {u v : ℝ → ℝ}
    (hmu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hmv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    √(∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x) =
      √(‖R10.toLpOU a (fun x => (u x : ℂ))‖ ^ 2 + ‖R10.toLpOU a (fun x => (v x : ℂ))‖ ^ 2) := by
  obtain ⟨hiu, hqu⟩ := EnergyDom.norm_sq_int hmu
  obtain ⟨hiv, hqv⟩ := EnergyDom.norm_sq_int hmv
  have hiu' : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) :=
    hiu.congr_fun (fun x _ => by dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
      measurableSet_Ioi
  have hiv' : IntegrableOn (fun x => v x ^ 2 * gw a x) (Ioi 0) :=
    hiv.congr_fun (fun x _ => by dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
      measurableSet_Ioi
  have hsplit : ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x =
      (∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x) + ∫ x in Ioi (0 : ℝ), v x ^ 2 * gw a x := by
    rw [← integral_add hiu' hiv']
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by ring
  rw [hsplit, norm_toLpOU_real hmu, norm_toLpOU_real hmv,
    Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le),
    Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le)]

/-- `√(∫ (u² + v²) gw a) ≤ √2 * ‖toX2 a u v‖`. -/
lemma sqrt_int_sq_add_le_norm_toX2 {a : ℝ} {u v : ℝ → ℝ}
    (hmu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hmv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    √(∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x) ≤ √2 * ‖toX2 a u v‖ := by
  rw [sqrt_int_sq_add_eq hmu hmv]
  have h1 : ‖R10.toLpOU a (fun x => (u x : ℂ))‖ ≤ ‖toX2 a u v‖ := norm_fst_le (toX2 a u v)
  have h2 : ‖R10.toLpOU a (fun x => (v x : ℂ))‖ ≤ ‖toX2 a u v‖ := norm_snd_le (toX2 a u v)
  have hsq : ‖R10.toLpOU a (fun x => (u x : ℂ))‖ ^ 2 + ‖R10.toLpOU a (fun x => (v x : ℂ))‖ ^ 2 ≤
      2 * ‖toX2 a u v‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith
  calc √(‖R10.toLpOU a (fun x => (u x : ℂ))‖ ^ 2 + ‖R10.toLpOU a (fun x => (v x : ℂ))‖ ^ 2)
      ≤ √(2 * ‖toX2 a u v‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √2 * √(‖toX2 a u v‖ ^ 2) := Real.sqrt_mul two_pos.le _
    _ = √2 * ‖toX2 a u v‖ := by rw [Real.sqrt_sq (norm_nonneg _)]

/-- Constant `√(∫_{Ioi 0} (1 + x)^(2k) gw 1 x)` for crude polynomial `L²(ouMeasure a)` bounds
uniform in `a ≥ 1`. -/
noncomputable def polyGwConst (k : ℕ) : ℝ :=
  √(∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * k) * gw 1 x)

lemma polyGwConst_nonneg (k : ℕ) : 0 ≤ polyGwConst k := Real.sqrt_nonneg _

lemma integrableOn_poly_gw_one (k : ℕ) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ (2 * k) * gw 1 x) (Ioi 0) := by
  have h := integrableOn_poly_gw' (r := (2 * k : ℝ)) (b := 1) (by positivity) one_pos
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  dsimp only
  rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]

/-- Crude uniform `L²(ouMeasure a)` bound from a pointwise polynomial bound `|u x| ≤ A * (1 + x)^k`
for any `a ≥ 1`. -/
lemma norm_toLpOU_of_poly {a A : ℝ} {k : ℕ} (ha : 1 ≤ a) (hA : 0 ≤ A) {u : ℝ → ℝ}
    (hmu : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hbd : ∀ x > 0, |u x| ≤ A * (1 + x) ^ k) :
    MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) ∧
      ‖R10.toLpOU a (fun x => (u x : ℂ))‖ ≤ polyGwConst k * A := by
  have ha0 : 0 < a := by linarith
  have hi1 := integrableOn_poly_gw_one k
  have hmeas_sq : AEStronglyMeasurable (fun x => u x ^ 2 * gw a x) (volume.restrict (Ioi 0)) :=
    (hmu.pow 2).mul (continuous_gw a).aestronglyMeasurable
  have hpt : ∀ x ∈ Ioi (0 : ℝ), u x ^ 2 * gw a x ≤ A ^ 2 * ((1 + x) ^ (2 * k) * gw 1 x) := by
    intro x hx
    have hx0 : 0 < x := hx
    have h1 : u x ^ 2 ≤ (A * (1 + x) ^ k) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbd x hx0) 2
    have h2 : (A * (1 + x) ^ k) ^ 2 = A ^ 2 * (1 + x) ^ (2 * k) := by
      rw [mul_pow, ← pow_mul, mul_comm k 2]
    rw [h2] at h1
    calc u x ^ 2 * gw a x ≤ (A ^ 2 * (1 + x) ^ (2 * k)) * gw 1 x :=
          mul_le_mul h1 (gw_mono_of_le ha x) (gw_pos a x).le (by positivity)
      _ = A ^ 2 * ((1 + x) ^ (2 * k) * gw 1 x) := by ring
  have hi_u : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) := by
    refine Integrable.mono' (hi1.const_mul (A ^ 2)) hmeas_sq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a x).le)]
    exact hpt x hx
  have hm : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) := memLp_ouMeasure_of_gw hmu hi_u
  refine ⟨hm, ?_⟩
  rw [norm_toLpOU_real hm]
  have hint := setIntegral_mono_on hi_u (hi1.const_mul (A ^ 2)) measurableSet_Ioi hpt
  rw [integral_const_mul] at hint
  calc √(∫ x in Ioi (0 : ℝ), u x ^ 2 * gw a x)
      ≤ √(A ^ 2 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * k) * gw 1 x) := Real.sqrt_le_sqrt hint
    _ = √(A ^ 2) * √(∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * k) * gw 1 x) :=
        Real.sqrt_mul (sq_nonneg A) _
    _ = A * polyGwConst k := by rw [Real.sqrt_sq hA]; rfl
    _ = polyGwConst k * A := mul_comm _ _

/-- Reserve `L²(gw (a/2))` integrability and bound from a pointwise polynomial bound
`|u x| ≤ A * (1 + x)^k` for `a ≥ 2`. -/
lemma integrableOn_gw_half_of_poly {a A : ℝ} {k : ℕ} (ha : 2 ≤ a) (_hA : 0 ≤ A) {u : ℝ → ℝ}
    (hmu : AEStronglyMeasurable u (volume.restrict (Ioi 0)))
    (hbd : ∀ x > 0, |u x| ≤ A * (1 + x) ^ k) :
    IntegrableOn (fun x => u x ^ 2 * gw (a / 2) x) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), u x ^ 2 * gw (a / 2) x ≤ (polyGwConst k * A) ^ 2 := by
  have ha2 : 1 ≤ a / 2 := by linarith
  have hi1 := integrableOn_poly_gw_one k
  have hmeas_sq : AEStronglyMeasurable (fun x => u x ^ 2 * gw (a / 2) x) (volume.restrict (Ioi 0)) :=
    (hmu.pow 2).mul (continuous_gw (a / 2)).aestronglyMeasurable
  have hpt : ∀ x ∈ Ioi (0 : ℝ), u x ^ 2 * gw (a / 2) x ≤ A ^ 2 * ((1 + x) ^ (2 * k) * gw 1 x) := by
    intro x hx
    have hx0 : 0 < x := hx
    have h1 : u x ^ 2 ≤ (A * (1 + x) ^ k) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd x hx0) 2
    have h2 : (A * (1 + x) ^ k) ^ 2 = A ^ 2 * (1 + x) ^ (2 * k) := by
      rw [mul_pow, ← pow_mul, mul_comm k 2]
    rw [h2] at h1
    calc u x ^ 2 * gw (a / 2) x ≤ (A ^ 2 * (1 + x) ^ (2 * k)) * gw 1 x :=
          mul_le_mul h1 (gw_mono_of_le ha2 x) (gw_pos _ x).le (by positivity)
      _ = A ^ 2 * ((1 + x) ^ (2 * k) * gw 1 x) := by ring
  have hi_u : IntegrableOn (fun x => u x ^ 2 * gw (a / 2) x) (Ioi 0) := by
    refine Integrable.mono' (hi1.const_mul (A ^ 2)) hmeas_sq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos _ x).le)]
    exact hpt x hx
  refine ⟨hi_u, ?_⟩
  have hint := setIntegral_mono_on hi_u (hi1.const_mul (A ^ 2)) measurableSet_Ioi hpt
  rw [integral_const_mul] at hint
  have hnn : 0 ≤ ∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * k) * gw 1 x :=
    setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) _) (gw_pos 1 x).le
  have hsq : (polyGwConst k * A) ^ 2 = A ^ 2 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * k) * gw 1 x := by
    unfold polyGwConst; rw [mul_pow, Real.sq_sqrt hnn]; ring
  linarith

/-! ### Section 4: `IsPrepFinite` and `prepFnNorm` toolkit -/

lemma isPrepFinite_of_bounds {P J K S T : ℝ} {gu gv : ℝ → ℝ}
    (hS : ∀ x ∈ Icc (0 : ℝ) 3, |gu x| + |gv x| ≤ S)
    (hT : ∀ x ≥ cutPoint K P, (1 + x) ^ (-J) * |gu x| ≤ T) :
    IsPrepFinite P J K gu gv :=
  ⟨⟨S, hS⟩, ⟨T, hT⟩⟩

lemma isPrepFinite_add {P J K : ℝ} (hcut : -1 ≤ cutPoint K P) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h1 : IsPrepFinite P J K u₁ v₁) (h2 : IsPrepFinite P J K u₂ v₂) :
    IsPrepFinite P J K (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) := by
  obtain ⟨⟨S₁, hS₁⟩, ⟨T₁, hT₁⟩⟩ := h1
  obtain ⟨⟨S₂, hS₂⟩, ⟨T₂, hT₂⟩⟩ := h2
  refine ⟨⟨S₁ + S₂, fun x hx => ?_⟩, ⟨T₁ + T₂, fun x hx => ?_⟩⟩
  · linarith [abs_add_le (u₁ x) (u₂ x), abs_add_le (v₁ x) (v₂ x), hS₁ x hx, hS₂ x hx]
  · have hx0 : 0 ≤ 1 + x := by linarith
    have hw : 0 ≤ (1 + x) ^ (-J) := Real.rpow_nonneg hx0 _
    calc (1 + x) ^ (-J) * |u₁ x + u₂ x|
        ≤ (1 + x) ^ (-J) * (|u₁ x| + |u₂ x|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hw
      _ = (1 + x) ^ (-J) * |u₁ x| + (1 + x) ^ (-J) * |u₂ x| := mul_add _ _ _
      _ ≤ T₁ + T₂ := add_le_add (hT₁ x hx) (hT₂ x hx)

lemma isPrepFinite_smul {P J K : ℝ} (c : ℝ) {u v : ℝ → ℝ}
    (h : IsPrepFinite P J K u v) :
    IsPrepFinite P J K (fun x => c * u x) (fun x => c * v x) := by
  obtain ⟨⟨S, hS⟩, ⟨T, hT⟩⟩ := h
  refine ⟨⟨|c| * S, fun x hx => ?_⟩, ⟨|c| * T, fun x hx => ?_⟩⟩
  · rw [abs_mul, abs_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hS x hx) (abs_nonneg c)
  · rw [abs_mul, ← mul_assoc, mul_comm ((1 + x) ^ (-J)) |c|, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hT x hx) (abs_nonneg c)

lemma isPrepFinite_sub {P J K : ℝ} (hcut : -1 ≤ cutPoint K P) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h1 : IsPrepFinite P J K u₁ v₁) (h2 : IsPrepFinite P J K u₂ v₂) :
    IsPrepFinite P J K (fun x => u₁ x - u₂ x) (fun x => v₁ x - v₂ x) := by
  have := isPrepFinite_add hcut h1 (isPrepFinite_smul (-1) h2)
  simpa only [neg_one_mul, ← sub_eq_add_neg] using this

/-- Bounding `prepFnNorm` and `IsPrepFinite` simultaneously from its three pieces. -/
lemma prepFnNorm_and_finite_of_parts {a P H J K A S T : ℝ} {gu gv : ℝ → ℝ}
    (hP : 0 ≤ P)
    (hX : √(∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw a x) ≤ A)
    (hS : ∀ x ∈ Icc (0 : ℝ) 3, |gu x| + |gv x| ≤ S)
    (hT : ∀ x ≥ cutPoint K P, (1 + x) ^ (-J) * |gu x| ≤ T) :
    IsPrepFinite P J K gu gv ∧ prepFnNorm a P H J K gu gv ≤ √P * A + S + P ^ H * T :=
  ⟨isPrepFinite_of_bounds hS hT, prepNorm_le hP hX hS hT⟩

/-- 2D Minkowski inequality on nonnegative reals. -/
private lemma sqrt_sq_add_sq_triangle {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) :
    √((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) ≤ √(a₁ ^ 2 + b₁ ^ 2) + √(a₂ ^ 2 + b₂ ^ 2) := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have h1 : √(a₁ ^ 2 + b₁ ^ 2) ^ 2 = a₁ ^ 2 + b₁ ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : √(a₂ ^ 2 + b₂ ^ 2) ^ 2 = a₂ ^ 2 + b₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : a₁ * a₂ + b₁ * b₂ ≤ √(a₁ ^ 2 + b₁ ^ 2) * √(a₂ ^ 2 + b₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
  nlinarith

/-- Scalar multiplication bound for `prepFnNorm`. -/
lemma prepFnNorm_smul_le {a P H J K : ℝ} (hP : 0 ≤ P) (_hcut : -1 ≤ cutPoint K P) (c : ℝ)
    {u v : ℝ → ℝ} (hf : IsPrepFinite P J K u v) :
    IsPrepFinite P J K (fun x => c * u x) (fun x => c * v x) ∧
    prepFnNorm a P H J K (fun x => c * u x) (fun x => c * v x) ≤
      |c| * prepFnNorm a P H J K u v := by
  refine ⟨isPrepFinite_smul c hf, ?_⟩
  obtain ⟨⟨S₀, hS₀⟩, ⟨T₀, hT₀⟩⟩ := hf
  have hneS : ((fun x => |u x| + |v x|) '' Icc (0 : ℝ) 3).Nonempty :=
    (nonempty_Icc.mpr (by norm_num)).image _
  have hbdS : BddAbove ((fun x => |u x| + |v x|) '' Icc (0 : ℝ) 3) :=
    ⟨S₀, by rintro _ ⟨x, hx, rfl⟩; exact hS₀ x hx⟩
  have hneT : ((fun x => (1 + x) ^ (-J) * |u x|) '' Ici (cutPoint K P)).Nonempty :=
    nonempty_Ici.image _
  have hbdT : BddAbove ((fun x => (1 + x) ^ (-J) * |u x|) '' Ici (cutPoint K P)) :=
    ⟨T₀, by rintro _ ⟨x, hx, rfl⟩; exact hT₀ x hx⟩
  have hX : √(∫ x in Ioi (0 : ℝ), ((c * u x) ^ 2 + (c * v x) ^ 2) * gw a x) =
      |c| * √(∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x) := by
    have e : ∀ x, ((c * u x) ^ 2 + (c * v x) ^ 2) * gw a x =
        c ^ 2 * ((u x ^ 2 + v x ^ 2) * gw a x) := fun x => by ring
    simp only [e]
    rw [integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  have hS : ∀ x ∈ Icc (0 : ℝ) 3, |c * u x| + |c * v x| ≤
      |c| * sSup ((fun x => |u x| + |v x|) '' Icc (0 : ℝ) 3) := fun x hx => by
    rw [abs_mul, abs_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdS ⟨x, hx, rfl⟩) (abs_nonneg c)
  have hT : ∀ x ≥ cutPoint K P, (1 + x) ^ (-J) * |c * u x| ≤
      |c| * sSup ((fun x => (1 + x) ^ (-J) * |u x|) '' Ici (cutPoint K P)) := fun x hx => by
    rw [abs_mul, ← mul_assoc, mul_comm ((1 + x) ^ (-J)) |c|, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdT ⟨x, hx, rfl⟩) (abs_nonneg c)
  have h1 := prepNorm_le (H := H) hP hX.le hS hT
  unfold prepFnNorm prepNorm at h1 ⊢
  unfold cutPoint at h1
  linarith

/-- Triangle inequality for `prepFnNorm` on `MemLp` + `IsPrepFinite` inputs. -/
lemma prepFnNorm_add_le {a P H J K : ℝ} (hP : 0 ≤ P) (hcut : -1 ≤ cutPoint K P)
    {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hmu₁ : MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure a))
    (hmv₁ : MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure a))
    (hmu₂ : MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure a))
    (hmv₂ : MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure a))
    (hf1 : IsPrepFinite P J K u₁ v₁) (hf2 : IsPrepFinite P J K u₂ v₂) :
    IsPrepFinite P J K (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) ∧
    prepFnNorm a P H J K (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) ≤
      prepFnNorm a P H J K u₁ v₁ + prepFnNorm a P H J K u₂ v₂ := by
  refine ⟨isPrepFinite_add hcut hf1 hf2, ?_⟩
  have hmu12 : MemLp (fun x => ((u₁ x + u₂ x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    convert hmu₁.add hmu₂ using 1; ext x; simp
  have hmv12 : MemLp (fun x => ((v₁ x + v₂ x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    convert hmv₁.add hmv₂ using 1; ext x; simp
  have hu_add : R10.toLpOU a (fun x => ((u₁ x + u₂ x : ℝ) : ℂ)) =
      R10.toLpOU a (fun x => (u₁ x : ℂ)) + R10.toLpOU a (fun x => (u₂ x : ℂ)) := by
    rw [R10.toLpOU_eq_of_memLp hmu12, R10.toLpOU_eq_of_memLp hmu₁, R10.toLpOU_eq_of_memLp hmu₂]
    refine Lp.ext ?_
    filter_upwards [hmu12.coeFn_toLp, Lp.coeFn_add (hmu₁.toLp _) (hmu₂.toLp _),
      hmu₁.coeFn_toLp, hmu₂.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, Complex.ofReal_add]
  have hv_add : R10.toLpOU a (fun x => ((v₁ x + v₂ x : ℝ) : ℂ)) =
      R10.toLpOU a (fun x => (v₁ x : ℂ)) + R10.toLpOU a (fun x => (v₂ x : ℂ)) := by
    rw [R10.toLpOU_eq_of_memLp hmv12, R10.toLpOU_eq_of_memLp hmv₁, R10.toLpOU_eq_of_memLp hmv₂]
    refine Lp.ext ?_
    filter_upwards [hmv12.coeFn_toLp, Lp.coeFn_add (hmv₁.toLp _) (hmv₂.toLp _),
      hmv₁.coeFn_toLp, hmv₂.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, Complex.ofReal_add]
  have hX : √(∫ x in Ioi (0 : ℝ), ((u₁ x + u₂ x) ^ 2 + (v₁ x + v₂ x) ^ 2) * gw a x) ≤
      √(∫ x in Ioi (0 : ℝ), (u₁ x ^ 2 + v₁ x ^ 2) * gw a x) +
        √(∫ x in Ioi (0 : ℝ), (u₂ x ^ 2 + v₂ x ^ 2) * gw a x) := by
    rw [sqrt_int_sq_add_eq hmu12 hmv12, sqrt_int_sq_add_eq hmu₁ hmv₁, sqrt_int_sq_add_eq hmu₂ hmv₂,
      hu_add, hv_add]
    have hnu : ‖R10.toLpOU a (fun x => (u₁ x : ℂ)) + R10.toLpOU a (fun x => (u₂ x : ℂ))‖ ≤
        ‖R10.toLpOU a (fun x => (u₁ x : ℂ))‖ + ‖R10.toLpOU a (fun x => (u₂ x : ℂ))‖ :=
      norm_add_le _ _
    have hnv : ‖R10.toLpOU a (fun x => (v₁ x : ℂ)) + R10.toLpOU a (fun x => (v₂ x : ℂ))‖ ≤
        ‖R10.toLpOU a (fun x => (v₁ x : ℂ))‖ + ‖R10.toLpOU a (fun x => (v₂ x : ℂ))‖ :=
      norm_add_le _ _
    have hsq := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hnu 2)
      (pow_le_pow_left₀ (norm_nonneg _) hnv 2)
    exact (Real.sqrt_le_sqrt hsq).trans
      (sqrt_sq_add_sq_triangle (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _))
  obtain ⟨⟨S₁, hS₁⟩, ⟨T₁, hT₁⟩⟩ := hf1
  obtain ⟨⟨S₂, hS₂⟩, ⟨T₂, hT₂⟩⟩ := hf2
  have hbdS₁ : BddAbove ((fun x => |u₁ x| + |v₁ x|) '' Icc (0 : ℝ) 3) :=
    ⟨S₁, by rintro _ ⟨x, hx, rfl⟩; exact hS₁ x hx⟩
  have hbdS₂ : BddAbove ((fun x => |u₂ x| + |v₂ x|) '' Icc (0 : ℝ) 3) :=
    ⟨S₂, by rintro _ ⟨x, hx, rfl⟩; exact hS₂ x hx⟩
  have hbdT₁ : BddAbove ((fun x => (1 + x) ^ (-J) * |u₁ x|) '' Ici (cutPoint K P)) :=
    ⟨T₁, by rintro _ ⟨x, hx, rfl⟩; exact hT₁ x hx⟩
  have hbdT₂ : BddAbove ((fun x => (1 + x) ^ (-J) * |u₂ x|) '' Ici (cutPoint K P)) :=
    ⟨T₂, by rintro _ ⟨x, hx, rfl⟩; exact hT₂ x hx⟩
  have hS : ∀ x ∈ Icc (0 : ℝ) 3, |u₁ x + u₂ x| + |v₁ x + v₂ x| ≤
      sSup ((fun x => |u₁ x| + |v₁ x|) '' Icc (0 : ℝ) 3) +
        sSup ((fun x => |u₂ x| + |v₂ x|) '' Icc (0 : ℝ) 3) := fun x hx => by
    have h1 := le_csSup hbdS₁ ⟨x, hx, rfl⟩
    have h2 := le_csSup hbdS₂ ⟨x, hx, rfl⟩
    linarith [abs_add_le (u₁ x) (u₂ x), abs_add_le (v₁ x) (v₂ x)]
  have hT : ∀ x ≥ cutPoint K P, (1 + x) ^ (-J) * |u₁ x + u₂ x| ≤
      sSup ((fun x => (1 + x) ^ (-J) * |u₁ x|) '' Ici (cutPoint K P)) +
        sSup ((fun x => (1 + x) ^ (-J) * |u₂ x|) '' Ici (cutPoint K P)) := fun x hx => by
    have hx0 : 0 ≤ 1 + x := by linarith
    have hw : 0 ≤ (1 + x) ^ (-J) := Real.rpow_nonneg hx0 _
    have h1 := le_csSup hbdT₁ ⟨x, hx, rfl⟩
    have h2 := le_csSup hbdT₂ ⟨x, hx, rfl⟩
    calc (1 + x) ^ (-J) * |u₁ x + u₂ x|
        ≤ (1 + x) ^ (-J) * (|u₁ x| + |u₂ x|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hw
      _ = (1 + x) ^ (-J) * |u₁ x| + (1 + x) ^ (-J) * |u₂ x| := mul_add _ _ _
      _ ≤ _ := add_le_add h1 h2
  have h := prepNorm_le (H := H) hP hX hS hT
  unfold prepFnNorm prepNorm at h ⊢
  unfold cutPoint at h
  linarith

/-- Subtraction triangle inequality for `prepFnNorm` on `MemLp` + `IsPrepFinite` inputs. -/
lemma prepFnNorm_sub_le {a P H J K : ℝ} (hP : 0 ≤ P) (hcut : -1 ≤ cutPoint K P)
    {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hmu₁ : MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure a))
    (hmv₁ : MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure a))
    (hmu₂ : MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure a))
    (hmv₂ : MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure a))
    (hf1 : IsPrepFinite P J K u₁ v₁) (hf2 : IsPrepFinite P J K u₂ v₂) :
    IsPrepFinite P J K (fun x => u₁ x - u₂ x) (fun x => v₁ x - v₂ x) ∧
    prepFnNorm a P H J K (fun x => u₁ x - u₂ x) (fun x => v₁ x - v₂ x) ≤
      prepFnNorm a P H J K u₁ v₁ + prepFnNorm a P H J K u₂ v₂ := by
  have hneg := prepFnNorm_smul_le (a := a) (H := H) hP hcut (-1) hf2
  rw [abs_neg, abs_one, one_mul] at hneg
  have hmu2' : MemLp (fun x => ((-1 * u₂ x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    convert hmu₂.neg using 1; ext x; simp
  have hmv2' : MemLp (fun x => ((-1 * v₂ x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    convert hmv₂.neg using 1; ext x; simp
  have hadd := prepFnNorm_add_le (H := H) hP hcut hmu₁ hmv₁ hmu2' hmv2' hf1 hneg.1
  have hu_eq : (fun x => u₁ x + -1 * u₂ x) = (fun x => u₁ x - u₂ x) := funext fun x => by ring
  have hv_eq : (fun x => v₁ x + -1 * v₂ x) = (fun x => v₁ x - v₂ x) := funext fun x => by ring
  have hfn : ∀ {f₁ g₁ f₂ g₂ : ℝ → ℝ}, f₁ = f₂ → g₁ = g₂ →
      (IsPrepFinite P J K f₁ g₁ → IsPrepFinite P J K f₂ g₂) ∧
      (prepFnNorm a P H J K f₁ g₁ = prepFnNorm a P H J K f₂ g₂) := by
    rintro f₁ g₁ _ _ rfl rfl
    exact ⟨id, rfl⟩
  have heq := hfn hu_eq hv_eq
  exact ⟨heq.1 hadd.1, by rw [← heq.2]; exact hadd.2.trans (add_le_add le_rfl hneg.2)⟩

/-- Linearity of `toX2` under linear combinations of real functions. -/
lemma toX2_add_smul {a : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ} (c₁ c₂ : ℝ)
    (hmu₁ : MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure a))
    (hmv₁ : MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure a))
    (hmu₂ : MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure a))
    (hmv₂ : MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure a)) :
    toX2 a (fun x => c₁ * u₁ x + c₂ * u₂ x) (fun x => c₁ * v₁ x + c₂ * v₂ x) =
      (c₁ : ℂ) • toX2 a u₁ v₁ + (c₂ : ℂ) • toX2 a u₂ v₂ := by
  have key : ∀ {f g : ℝ → ℝ}, MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
      R10.toLpOU a (fun x => ((c₁ * f x + c₂ * g x : ℝ) : ℂ)) =
        (c₁ : ℂ) • R10.toLpOU a (fun x => (f x : ℂ)) +
          (c₂ : ℂ) • R10.toLpOU a (fun x => (g x : ℂ)) := by
    intro f g hmf hmg
    have hm : MemLp (fun x => ((c₁ * f x + c₂ * g x : ℝ) : ℂ)) 2 (ouMeasure a) := by
      have h1 : MemLp (fun x => (c₁ : ℂ) * (f x : ℂ)) 2 (ouMeasure a) := hmf.const_mul (c₁ : ℂ)
      have h2 : MemLp (fun x => (c₂ : ℂ) * (g x : ℂ)) 2 (ouMeasure a) := hmg.const_mul (c₂ : ℂ)
      convert h1.add h2 using 1; ext x; simp
    rw [R10.toLpOU_eq_of_memLp hm, R10.toLpOU_eq_of_memLp hmf, R10.toLpOU_eq_of_memLp hmg]
    refine Lp.ext ?_
    filter_upwards [hm.coeFn_toLp,
      Lp.coeFn_add ((c₁ : ℂ) • hmf.toLp _) ((c₂ : ℂ) • hmg.toLp _),
      Lp.coeFn_smul (c₁ : ℂ) (hmf.toLp _), Lp.coeFn_smul (c₂ : ℂ) (hmg.toLp _),
      hmf.coeFn_toLp, hmg.coeFn_toLp] with x q1 q2 q3 q4 q5 q6
    rw [q1, q2, Pi.add_apply, q3, q4, Pi.smul_apply, Pi.smul_apply, q5, q6, smul_eq_mul, smul_eq_mul]
    push_cast; ring
  exact Prod.ext (key hmu₁ hmu₂) (key hmv₁ hmv₂)

/-! ### Section 5: Artificial-operator splitting and classical operator difference -/

/-- Exact artificial-operator identity:
`S.artOp u = D.linOp u - ∑ i ∈ centralModes, S.psi i u • ((S.eig i + a) • S.phi i)`. -/
lemma artOp_eq_linOp_sub_central {ν β a : ℝ} {wPin : ℝ → ℝ}
    {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    (u : (ouDomain D.ha).prod (ouDomain D.ha)) :
    S.artOp u = D.linOp u -
      ∑ i ∈ centralModes,
        S.psi i (u : H2Space a) • (((S.eig i + a : ℝ) : ℂ) • (S.phi i : H2Space a)) := by
  rw [Exact.artOp_eq S u]
  congr 1
  have hP : S.projCentral (u : H2Space a) =
      S.psi .weak (u : H2Space a) • (S.phi .weak : H2Space a) +
        S.psi .amp (u : H2Space a) • (S.phi .amp : H2Space a) := by
    unfold FiveModeData.projCentral
    rw [S.hcentral_split, add_apply, S.hpsi_riesz .weak, S.hpsi_riesz .amp]
  have hsub : (⟨S.projCentral (u : H2Space a), Exact.projCentral_mem S (u : H2Space a)⟩ :
      (ouDomain D.ha).prod (ouDomain D.ha)) =
      S.psi .weak (u : H2Space a) • S.phi .weak + S.psi .amp (u : H2Space a) • S.phi .amp :=
    Subtype.ext hP
  unfold Exact.cenOp
  rw [hsub, map_add, map_smul, map_smul, S.hphi_eig .weak, S.hphi_eig .amp, hP]
  have hsum : (∑ i ∈ centralModes,
      S.psi i (u : H2Space a) • (((S.eig i + a : ℝ) : ℂ) • (S.phi i : H2Space a))) =
      S.psi .weak (u : H2Space a) • (((S.eig .weak + a : ℝ) : ℂ) • (S.phi .weak : H2Space a)) +
      S.psi .amp (u : H2Space a) • (((S.eig .amp + a : ℝ) : ℂ) • (S.phi .amp : H2Space a)) := by
    unfold centralModes
    rw [Finset.sum_pair (by decide : ModeIdx.weak ≠ ModeIdx.amp)]
  rw [hsum]
  push_cast
  module

/-- Pointwise reaction-difference density `H_{β₀, β}(u, v)` matching `ReactBridgeNear.reactbridge_near_family`
on `Ioi 0`: `(√E_β)⁻¹ ((E_{β₀} - E_β) u + (E_{β₀} f_{β₀} - E_β f_β) v)`. -/
noncomputable def hReactFn (ν β₀ β : ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  (√(profEvalE ν β x))⁻¹ *
    ((profEvalE ν β₀ x - profEvalE ν β x) * u x +
      (profEvalE ν β₀ x * profF ν β₀ x - profEvalE ν β x * profF ν β x) * v x)

/-- On `x > 0`, `hReactFn` agrees verbatim with the integrand in `ReactBridgeNear.reactbridge_near_family`. -/
lemma hReactFn_eq_near {ν β₀ β : ℝ} {u v : ℝ → ℝ} {x : ℝ} (hx : 0 < x) :
    hReactFn ν β₀ β u v x =
      (√(Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x)))⁻¹ *
        ((Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) -
            Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x)) * u x +
          (Real.exp (asmW canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x) *
              asmF canonK canonK' β₀ ν (mZero canonK canonK' β₀ ν) x -
            Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) *
              asmF canonK canonK' β ν (mZero canonK canonK' β ν) x) * v x) := by
  unfold hReactFn profEvalE Dyn.profW Dyn.profF
  rw [abs_of_pos hx]

set_option maxHeartbeats 800000 in
/-- **Exact classical operator difference** in `H2Space (refA ν β)`:
for classical Neumann `(u, v)`, `toX2 as (linOpPtU ν β₀ u v) (linOpPtV ν β₀ u v) - Ds.linOp ⟨toX2 as u v, hm⟩`
splits into dilation + `μ`-shift + `R10.burnSource ν Ds.prof hReact`. -/
theorem linOp_diff_classical {ν β₀ β : ℝ} (Ds : ProfileCoupledData ν β (refA ν β))
    {u u₁ u₂ v v₁ v₂ : ℝ → ℝ}
    (hu : ClassicalNeumann u u₁ u₂) (hv : ClassicalNeumann v v₁ v₂)
    (hm_ptU0 : MemLp (fun x => (linOpPtU ν β₀ u v x : ℂ)) 2 (ouMeasure (refA ν β)))
    (hm_ptV0 : MemLp (fun x => (linOpPtV ν β₀ u v x : ℂ)) 2 (ouMeasure (refA ν β)))
    (hm_dilU : MemLp (fun x => (dilOp u x : ℂ)) 2 (ouMeasure (refA ν β)))
    (hm_dilV : MemLp (fun x => (dilOp v x : ℂ)) 2 (ouMeasure (refA ν β)))
    (hm_h : MemLp (fun x => (hReactFn ν β₀ β u v x : ℂ)) 2 (ouMeasure (refA ν β))) :
    let as := refA ν β
    let a₀ := refA ν β₀
    let gPu : ℝ → ℝ := fun x => -(as - a₀) * dilOp u x - (refMu ν β - refMu ν β₀) * u x
    let gPv : ℝ → ℝ := fun x => -(as - a₀) * dilOp v x
    let hB : HSpace as := R10.toLpOU as (fun x => (hReactFn ν β₀ β u v x : ℂ))
    ∃ hm : toX2 as u v ∈ (ouDomain Ds.ha).prod (ouDomain Ds.ha),
      toX2 as (linOpPtU ν β₀ u v) (linOpPtV ν β₀ u v) - Ds.linOp ⟨toX2 as u v, hm⟩ =
        toX2 as gPu gPv + R10.burnSource ν Ds.prof hB ∧
      MemLp (fun x => (gPu x : ℂ)) 2 (ouMeasure as) ∧
      MemLp (fun x => (gPv x : ℂ)) 2 (ouMeasure as) := by
  obtain ⟨hm_ptUs, hm_ptVs, hm, hLs⟩ := Exact.linOp_classical Ds hu hv
  have hmu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure (refA ν β)) := memLp_complex (hu.memLp0 Ds.ha)
  have hm_gPu : MemLp (fun x => ((-(refA ν β - refA ν β₀) * dilOp u x -
      (refMu ν β - refMu ν β₀) * u x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)) := by
    have h1 := hm_dilU.const_mul ((-(refA ν β - refA ν β₀) : ℝ) : ℂ)
    have h2 := hmu.const_mul (((refMu ν β - refMu ν β₀ : ℝ) : ℂ))
    convert h1.sub h2 using 1; ext x; simp
  have hm_gPv : MemLp (fun x => ((-(refA ν β - refA ν β₀) * dilOp v x : ℝ) : ℂ))
      2 (ouMeasure (refA ν β)) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sub] using
      hm_dilV.const_mul ((-(refA ν β - refA ν β₀) : ℝ) : ℂ)
  refine ⟨hm, ?_, hm_gPu, hm_gPv⟩
  rw [hLs]
  let as := refA ν β
  let a₀ := refA ν β₀
  let hB : HSpace as := R10.toLpOU as (fun x => (hReactFn ν β₀ β u v x : ℂ))
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) Ds.hν1
  have hSE_ae : ((Ds.prof.SE.op hB : HSpace as) : ℝ → ℂ) =ᵐ[ouMeasure as]
      fun x => (((profEvalE ν β₀ x - profEvalE ν β x) * u x +
        (profEvalE ν β₀ x * profF ν β₀ x - profEvalE ν β x * profF ν β x) * v x : ℝ) : ℂ) := by
    filter_upwards [Ds.prof.SE.op_ae hB, R10.toLpOU_coeFn_of_memLp hm_h,
      ae_pos_ouMeasure as] with x q1 q2 hx
    rw [q1, q2]
    have hEpos : 0 < profEvalE ν β x := Real.exp_pos _
    have hsq : 0 < √(profEvalE ν β x) := Real.sqrt_pos.mpr hEpos
    have hEf : Ds.prof.SE.f x = √(profEvalE ν β x) := by
      show √(Ds.prof.E x) = _
      rw [(Exact.prof_eval Ds hx).1]
    rw [hEf]
    unfold hReactFn
    push_cast
    have hsqc : ((√(profEvalE ν β x) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq.ne'
    field_simp [hsqc]
  refine Prod.ext ?_ ?_
  · simp only [toX2, R10.burnSource, Prod.fst_sub, Prod.fst_add, ContinuousLinearMap.prod_apply,
      neg_apply]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (R10.toLpOU as (fun x => (linOpPtU ν β₀ u v x : ℂ)))
        (R10.toLpOU as (fun x => (linOpPtU ν β u v x : ℂ))),
      Lp.coeFn_add (R10.toLpOU as (fun x => ((-(as - a₀) * dilOp u x - (refMu ν β - refMu ν β₀) * u x : ℝ) : ℂ)))
        (-(Ds.prof.SE.op hB)),
      Lp.coeFn_neg (Ds.prof.SE.op hB),
      R10.toLpOU_coeFn_of_memLp hm_ptU0, R10.toLpOU_coeFn_of_memLp hm_ptUs,
      R10.toLpOU_coeFn_of_memLp hm_gPu, hSE_ae] with x q1 q2 q3 q4 q5 q6 q7
    rw [q1, Pi.sub_apply, q2, Pi.add_apply, q3, Pi.neg_apply, q4, q5, q6, q7]
    unfold linOpPtU dilOp
    push_cast
    ring
  · simp only [toX2, R10.burnSource, Prod.snd_sub, Prod.snd_add, ContinuousLinearMap.prod_apply,
      smul_apply]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (R10.toLpOU as (fun x => (linOpPtV ν β₀ u v x : ℂ)))
        (R10.toLpOU as (fun x => (linOpPtV ν β u v x : ℂ))),
      Lp.coeFn_add (R10.toLpOU as (fun x => ((-(as - a₀) * dilOp v x : ℝ) : ℂ)))
        (((ν : ℂ)⁻¹) • (Ds.prof.SE.op hB)),
      Lp.coeFn_smul ((ν : ℂ)⁻¹) (Ds.prof.SE.op hB),
      R10.toLpOU_coeFn_of_memLp hm_ptV0, R10.toLpOU_coeFn_of_memLp hm_ptVs,
      R10.toLpOU_coeFn_of_memLp hm_gPv, hSE_ae] with x q1 q2 q3 q4 q5 q6 q7
    rw [q1, Pi.sub_apply, q2, Pi.add_apply, q3, Pi.smul_apply, q4, q5, q6, q7, smul_eq_mul]
    unfold linOpPtV dilOp
    push_cast
    ring

/-! ### Section 6: Central projection transfer bound (`ct17:centralcoef`) -/

set_option maxHeartbeats 1600000 in
/-- **Central projection transfer bound (equation `ct17:centralcoef`)**:
for `β₁ ≤ β₀ ≤ β` with `as - a₀ ≤ 1`, `j ∈ unstableModes`, and `i ∈ centralModes`,
`‖Ss.psi i (toX2 as (S₀.phiU j) (S₀.phiV j))‖ ≤ N.eval a₀ * δ * ‖(S₀.phi j : H2Space a₀)‖`.
Proved via `Exact.exists_smoothModes Φ.isNamed` + `ExactCentral.central_dot_family` + Banach MVT in `log β`. -/
theorem central_proj_transfer_family {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ (N : PosPoly) (β₁ : ℝ), Φ.β₁ ≤ β₁ ∧
      ∀ (β₀ β : ℝ) (hβ₀ : Φ.β₁ ≤ β₀) (hβ : Φ.β₁ ≤ β), β₁ ≤ β₀ → β₀ ≤ β →
        refA ν β - refA ν β₀ ≤ 1 →
        let a₀ := refA ν β₀
        let as := refA ν β
        let S₀ := Φ.PF.five β₀ hβ₀
        let Ss := Φ.PF.five β hβ
        ∀ j ∈ unstableModes, ∀ i ∈ centralModes,
          ‖Ss.psi i (toX2 as (S₀.phiU j) (S₀.phiV j))‖ ≤
            N.eval a₀ * Real.log (β / β₀) * ‖(S₀.phi j : H2Space a₀)‖ := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  obtain ⟨G, hG1, hG2⟩ := Exact.exists_smoothModes Φ.isNamed
  obtain ⟨C, n, hC, β_dot, hβ_dot, hdot⟩ := Exact.central_dot_family Φ.isNamed G
    (fun β => hG1 .amp (Or.inl rfl) β)
    (fun β hβ => hG2 .weak (Or.inl rfl) β hβ)
  obtain ⟨β_tr, htr⟩ := Φ.isNamed.columns_transfer
  obtain ⟨β_sc, hβ_sc1, hsc⟩ := scale_monotone_and_near
  let N : PosPoly := (PosPoly.const C (by linarith)).mul
    ((PosPoly.linear 1 1 one_pos zero_le_one).pow n)
  let β₁ : ℝ := max (max Φ.β₁ (β_dot + 1)) (max β_tr β_sc)
  refine ⟨N, β₁, le_trans (le_max_left _ _) (le_max_left _ _),
    fun β₀ β hβ₀ hβ hβ₀_ge hβ0s hnear => ?_⟩
  have hb_dot : β_dot < β₀ := by
    have : β_dot + 1 ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ₀_ge
    linarith
  have hb_tr : β_tr ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ₀_ge
  have hb_sc : β_sc ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ₀_ge
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le (by linarith) hb_sc
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ0s
  obtain ⟨hscales, hmono, _⟩ := hsc ν hνI β₀ β hb_sc hβ0s
  have hlog_le : Real.log β₀ ≤ Real.log β := Real.log_le_log hβ₀_pos hβ0s
  have hδ_eq : Real.log (β / β₀) = Real.log β - Real.log β₀ :=
    Real.log_div hβ_pos.ne' hβ₀_pos.ne'
  have hexp_mem : ∀ b ∈ Icc (Real.log β₀) (Real.log β), Real.exp b ∈ Icc β₀ β := fun b hb =>
    ⟨by calc β₀ = Real.exp (Real.log β₀) := (Real.exp_log hβ₀_pos).symm
          _ ≤ Real.exp b := Real.exp_le_exp.mpr hb.1,
     by calc Real.exp b ≤ Real.exp (Real.log β) := Real.exp_le_exp.mpr hb.2
          _ = β := Real.exp_log hβ_pos⟩
  dsimp only
  intro j hj i hi
  set S₀ := Φ.PF.five β₀ hβ₀
  set Ss := Φ.PF.five β hβ
  set a₀ := refA ν β₀
  set as := refA ν β
  have hU0_mem := (htr β₀ hβ₀ hb_tr a₀ (Φ.PF.coupled β₀ hβ₀).ha).1 j
  have hU_mem : ∀ (r : ℝ) (hr : Φ.β₁ ≤ r),
      MemLp (fun x => (S₀.phiU j x : ℂ)) 2 (ouMeasure (refA ν r)) ∧
      MemLp (fun x => (S₀.phiV j x : ℂ)) 2 (ouMeasure (refA ν r)) := fun r hr =>
    ⟨((htr β₀ hβ₀ hb_tr (refA ν r) (Φ.PF.coupled r hr).ha).1 j).1,
     ((htr β₀ hβ₀ hb_tr (refA ν r) (Φ.PF.coupled r hr).ha).1 j).2.1⟩
  have hSame : ∀ (r t : ℝ) (hr : Φ.β₁ ≤ r) (ht : Φ.β₁ ≤ t),
      SameFn (toX2 (refA ν r) (S₀.phiU j) (S₀.phiV j))
        (toX2 (refA ν t) (S₀.phiU j) (S₀.phiV j)) := fun r t hr ht => by
    obtain ⟨mrU, mrV⟩ := hU_mem r hr
    obtain ⟨mtU, mtV⟩ := hU_mem t ht
    have h1 : (R10.toLpOU (refA ν r) (fun x => (S₀.phiU j x : ℂ)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
        (fun x => (S₀.phiU j x : ℂ)) := (ouMeasure_ac (refA ν r)).ae_le (R10.toLpOU_coeFn_of_memLp mrU)
    have h2 : (R10.toLpOU (refA ν t) (fun x => (S₀.phiU j x : ℂ)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
        (fun x => (S₀.phiU j x : ℂ)) := (ouMeasure_ac (refA ν t)).ae_le (R10.toLpOU_coeFn_of_memLp mtU)
    have h3 : (R10.toLpOU (refA ν r) (fun x => (S₀.phiV j x : ℂ)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
        (fun x => (S₀.phiV j x : ℂ)) := (ouMeasure_ac (refA ν r)).ae_le (R10.toLpOU_coeFn_of_memLp mrV)
    have h4 : (R10.toLpOU (refA ν t) (fun x => (S₀.phiV j x : ℂ)) : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
        (fun x => (S₀.phiV j x : ℂ)) := (ouMeasure_ac (refA ν t)).ae_le (R10.toLpOU_coeFn_of_memLp mtV)
    exact ⟨h1.trans h2.symm, h3.trans h4.symm⟩
  -- Consider `f(b) = g (exp b)` where `g(r) = (G.g i r)⁻¹ * (Φ.PF.five r).psi i (toX2 a_r phiU phiV)`
  classical
  let g : ℝ → ℂ := fun t =>
    if ht : Φ.β₁ ≤ t then
      (G.g i t : ℂ)⁻¹ * (Φ.PF.five t ht).psi i (toX2 (refA ν t) (S₀.phiU j) (S₀.phiV j))
    else 0
  let f : ℝ → ℂ := fun b => g (Real.exp b)
  have hf_at : ∀ (r : ℝ) (hr : Φ.β₁ ≤ r), 0 < r →
      f (Real.log r) = (G.g i r : ℂ)⁻¹ *
        (Φ.PF.five r hr).psi i (toX2 (refA ν r) (S₀.phiU j) (S₀.phiV j)) := by
    intro r hr hr0
    dsimp only [f]
    rw [Real.exp_log hr0]
    simp only [g, dite_eq_left hr]
  have hf_zero : f (Real.log β₀) = 0 := by
    rw [hf_at β₀ hβ₀ hβ₀_pos, ← phi_eq_toX2 S₀ j]
    have hne : i ≠ j := by
      have hi' : i = .weak ∨ i = .amp := by simpa [centralModes] using hi
      have hj' : j = .frame1 ∨ j = .frame2 ∨ j = .fast := by simpa [unstableModes] using hj
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;> decide
    rw [S₀.hbiorth i j, ite_eq_right hne, mul_zero]
  have hf_end : f (Real.log β) = (G.g i β : ℂ)⁻¹ * Ss.psi i (toX2 as (S₀.phiU j) (S₀.phiV j)) :=
    hf_at β hβ hβ_pos
  have hg_le1 : |G.g i β| ≤ 1 := by
    have hi' : i = .weak ∨ i = .amp := by simpa [centralModes] using hi
    rcases hi' with rfl | rfl
    · exact (Exact.weak_factor Ss.hnorm_weak (hG2 .weak (Or.inl rfl) β hβ)).1
    · rw [hG1 .amp (Or.inl rfl) β, abs_one]
  have hnorm_le : ‖Ss.psi i (toX2 as (S₀.phiU j) (S₀.phiV j))‖ ≤ ‖f (Real.log β) - f (Real.log β₀)‖ := by
    rw [hf_zero, sub_zero, hf_end, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have hne : |G.g i β| ≠ 0 := abs_ne_zero.mpr (G.g_ne i β)
    have hpos : 0 < |G.g i β| := abs_pos.mpr (G.g_ne i β)
    calc ‖Ss.psi i (toX2 as (S₀.phiU j) (S₀.phiV j))‖
        = |G.g i β| * (|G.g i β|⁻¹ * ‖Ss.psi i (toX2 as (S₀.phiU j) (S₀.phiV j))‖) := by
            field_simp [hne]
      _ ≤ 1 * (|G.g i β|⁻¹ * ‖Ss.psi i (toX2 as (S₀.phiU j) (S₀.phiV j))‖) :=
            mul_le_mul_of_nonneg_right hg_le1 (by positivity)
      _ = |G.g i β|⁻¹ * ‖Ss.psi i (toX2 as (S₀.phiU j) (S₀.phiV j))‖ := one_mul _
  -- Bound derivative of `f` at every `b ∈ [log β₀, log β]`
  have hM : ‖f (Real.log β) - f (Real.log β₀)‖ ≤
      N.eval a₀ * ‖(S₀.phi j : H2Space a₀)‖ * (Real.log β - Real.log β₀) := by
    refine norm_sub_le_of_hasDerivAt_bound hlog_le fun b hb => ?_
    set r := Real.exp b
    have hr_mem : r ∈ Icc β₀ β := hexp_mem b hb
    have hr_min : Φ.β₁ ≤ r := hβ₀.trans hr_mem.1
    have hr_dot : β_dot < r := lt_of_lt_of_le hb_dot hr_mem.1
    have hr_G : G.βs < r := lt_of_le_of_lt hβ_dot hr_dot
    set U_r : H2Space (refA ν r) := toX2 (refA ν r) (S₀.phiU j) (S₀.phiV j)
    -- `f` agrees locally near `b` with `b' ↦ G.Ψ i r hr_min (exp b') U_r`
    have hev : (fun b' => G.Ψ i r hr_min (Real.exp b') U_r) =ᶠ[𝓝 b] f := by
      have hrep := G.Ψ_rep i r hr_min hr_G
      have hgt : ∀ᶠ t in 𝓝 r, Φ.β₁ ≤ t :=
        Filter.mem_of_superset (Ioi_mem_nhds hr_G) fun t ht => G.hβs.trans (le_of_lt ht)
      have hcomp := (Real.continuous_exp.continuousAt (x := b)).eventually (hrep.and hgt)
      filter_upwards [hcomp] with b' ⟨q1, q2⟩
      simp only [f, g, dite_eq_left q2]
      exact q1 q2 U_r (toX2 (refA ν (Real.exp b')) (S₀.phiU j) (S₀.phiV j)) (hSame r (Real.exp b') hr_min q2)
    have hdΨ : HasDerivAt (fun t => G.Ψ i r hr_min t U_r) (deriv (G.Ψ i r hr_min) r U_r) r := by
      have h1 := hasDerivAt_clm_apply (G.hasDerivAt_Ψ i hr_min hr_G) (hasDerivAt_const r U_r)
      simpa only [map_zero, add_zero] using h1
    have hd_comp : HasDerivAt (fun b' => G.Ψ i r hr_min (Real.exp b') U_r)
        ((r : ℝ) • deriv (G.Ψ i r hr_min) r U_r) b := by
      have h1 := HasDerivAt.scomp b (by exact hdΨ : HasDerivAt (fun t => G.Ψ i r hr_min t U_r) _ (Real.exp b))
        (Real.hasDerivAt_exp b)
      exact h1
    have hd_f : HasDerivAt f (G.psiDot i hr_min U_r) b := by
      have h1 := hd_comp.congr_of_eventuallyEq hev.symm
      refine h1.congr_deriv ?_
      unfold SmoothModes.psiDot
      rfl
    refine ⟨G.psiDot i hr_min U_r, hd_f, ?_⟩
    obtain ⟨hdotA, hdotW, _⟩ := hdot r hr_dot hr_min (C * refA ν r ^ n) rfl
    have hpsiDot_le : ‖G.psiDot i hr_min‖ ≤ C * refA ν r ^ n := by
      have hi' : i = .weak ∨ i = .amp := by simpa [centralModes] using hi
      rcases hi' with rfl | rfl
      · exact hdotW
      · exact hdotA
    have ha_le : refA ν r ≤ a₀ + 1 := by
      have := (hmono.2.2.2.2.2.2 r hr_mem).2.1
      linarith
    have ha_r_nn : 0 ≤ refA ν r := by linarith [(hmono.2.2.2.2.2.2 r hr_mem).1, hscales.1]
    have hN_le : C * refA ν r ^ n ≤ N.eval a₀ := by
      have hNe : N.eval a₀ = C * (a₀ + 1) ^ n := by
        simp only [N, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_linear]
        ring
      rw [hNe]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_r_nn ha_le n) (by linarith)
    have hUr_le : ‖U_r‖ ≤ ‖(S₀.phi j : H2Space a₀)‖ := by
      rw [phi_eq_toX2 S₀ j]
      exact norm_toX2_mono (Φ.PF.coupled β₀ hβ₀).ha (hmono.2.2.2.2.2.2 r hr_mem).1
        hU0_mem.1 hU0_mem.2.1
    calc ‖G.psiDot i hr_min U_r‖
        ≤ ‖G.psiDot i hr_min‖ * ‖U_r‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * refA ν r ^ n) * ‖(S₀.phi j : H2Space a₀)‖ :=
          mul_le_mul hpsiDot_le hUr_le (norm_nonneg _) (by positivity)
      _ ≤ N.eval a₀ * ‖(S₀.phi j : H2Space a₀)‖ :=
          mul_le_mul_of_nonneg_right hN_le (norm_nonneg _)
  have hfin := hnorm_le.trans hM
  rw [← hδ_eq] at hfin
  linarith

/-! ### Section 7: Pin difference MVT and crude pin bound -/

/-- If `ω` is `C¹` and vanishes for `1 ≤ |η|`, then `deriv ω` also vanishes for `1 ≤ |η|`. -/
private lemma deriv_eq_zero_of_abs_ge_one {ω : ℝ → ℝ} (hω1 : ContDiff ℝ 1 ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) {η : ℝ} (hη : 1 ≤ |η|) :
    deriv ω η = 0 := by
  have hgt : ∀ t : ℝ, 1 < |t| → deriv ω t = 0 := fun t ht => by
    have hev : ω =ᶠ[𝓝 t] fun _ => 0 := by
      have hopen : IsOpen {s : ℝ | 1 < |s|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds ht] with s hs
      exact hωs s (le_of_lt hs)
    rw [hev.deriv_eq, deriv_const]
  rcases hη.eq_or_lt with h1 | h1
  · have hcont : Continuous (deriv ω) := hω1.continuous_deriv le_rfl
    have hcases : η = 1 ∨ η = -1 := abs_eq (by norm_num) |>.mp h1.symm
    rcases hcases with rfl | rfl
    · have htend : Tendsto (fun n : ℕ => (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 : ℝ)) := by
        simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      have hlim := hcont.tendsto 1 |>.comp htend
      have hzero : (deriv ω ∘ fun n : ℕ => (1 : ℝ) + ((n : ℝ) + 1)⁻¹) = fun _ => 0 := by
        funext n; apply hgt
        rw [abs_of_pos (by positivity)]
        have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
      rw [hzero] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · have htend : Tendsto (fun n : ℕ => -(1 : ℝ) - ((n : ℝ) + 1)⁻¹) atTop (𝓝 (-(1 : ℝ))) := by
        simpa [one_div] using (tendsto_const_nhds (x := (-(1 : ℝ)))).sub tendsto_one_div_add_atTop_nhds_zero_nat
      have hlim := hcont.tendsto (-1) |>.comp htend
      have hzero : (deriv ω ∘ fun n : ℕ => -(1 : ℝ) - ((n : ℝ) + 1)⁻¹) = fun _ => 0 := by
        funext n; apply hgt
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        rw [abs_of_neg (by linarith)]; linarith
      rw [hzero] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
  · exact hgt η h1

/-- Localization of the pin integral onto `[1/2, 3/2]` whenever `P ≥ 10`. -/
private lemma pin_integral_eq_half_three_halves {ω : ℝ → ℝ} (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    {P : ℝ} (hP : 10 ≤ P) (v : ℝ → ℝ) :
    ∫ x in Ioi (0 : ℝ), ω (innerC0 + P * (x - 1)) * v x =
      ∫ x in (1 / 2 : ℝ)..(3 / 2 : ℝ), ω (innerC0 + P * (x - 1)) * v x := by
  have hP0 : 0 < P := by linarith
  have hc0 : |innerC0| ≤ 5 / 4 := by
    obtain ⟨c1, c2⟩ := innerC0_bounds
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2),
    ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun x hx => by show 0 < x; linarith [hx.1]) fun x hx => ?_
  have hnot : ¬ (1 / 2 ≤ x ∧ x ≤ 3 / 2) := hx.2
  have habs : 1 / 2 < |x - 1| := by
    rw [lt_abs]
    rcases lt_or_ge x (1 / 2) with h1 | h1
    · right; linarith
    · left; by_contra h2; exact hnot ⟨h1, by linarith⟩
  have hη : 1 ≤ |innerC0 + P * (x - 1)| := by
    have h1 : P * |x - 1| ≥ 5 := by
      have := mul_le_mul hP habs.le (by norm_num) (by linarith)
      linarith
    have h2 := abs_sub_abs_le_abs_sub (P * (x - 1)) (-innerC0)
    rw [sub_neg_eq_add, add_comm, abs_neg, abs_mul, abs_of_pos hP0] at h2
    linarith
  rw [hωs _ hη, zero_mul]

/-- If `g` vanishes outside `{|c₀ + P (x - 1)| ≤ 1}` and `|g x| ≤ K` on `{|c₀ + P (x - 1)| ≤ 1}`,
then `|∫ x in (1/2)..(3/2), g x| ≤ 2 / P * K` for `P ≥ 10`. -/
private lemma intervalIntegral_pin_bound {P K : ℝ} (hP : 10 ≤ P) {g : ℝ → ℝ}
    (h0 : ∀ x, ¬ |innerC0 + P * (x - 1)| ≤ 1 → g x = 0)
    (hbd : ∀ x, |innerC0 + P * (x - 1)| ≤ 1 → |g x| ≤ K) :
    |∫ x in (1 / 2 : ℝ)..(3 / 2 : ℝ), g x| ≤ 2 / P * K := by
  have hP0 : 0 < P := by linarith
  have hc0 : |innerC0| ≤ 5 / 4 := by
    obtain ⟨c1, c2⟩ := innerC0_bounds
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsub : Icc (1 + (-1 - innerC0) / P) (1 + (1 - innerC0) / P) ⊆ Icc (1 / 2 : ℝ) (3 / 2 : ℝ) := by
    intro x hx
    have h1 := (mem_pin_iff (c₀ := innerC0) hP0).mpr hx
    have h2 := pin_abs_sub_one hP0 h1
    have h3 : (1 + |innerC0|) / P ≤ 1 / 2 := by rw [div_le_iff₀ hP0]; linarith
    have h4 : |x - 1| ≤ 1 / 2 := h2.trans h3
    exact ⟨by linarith [(abs_le.mp h4).1], by linarith [(abs_le.mp h4).2]⟩
  have heq : ∫ x in (1 / 2 : ℝ)..(3 / 2 : ℝ), g x =
      ∫ x in (1 + (-1 - innerC0) / P)..(1 + (1 - innerC0) / P), g x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2),
      intervalIntegral.integral_of_le (pin_endpoints_le hP0),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsub fun x hx =>
      h0 x (fun hm => hx.2 ((mem_pin_iff hP0).mp hm))
  rw [heq]
  exact pin_integral_bound hP0 hbd

set_option maxHeartbeats 1600000 in
/-- **Crude pin bound** for any `IsPinWeight wPin`:
`|refP ν β * pinFnAt wPin ν β u v| ≤ C_pin * S` whenever `|v x| ≤ S` on `{|c₀ + refP ν β (x - 1)| ≤ 1}`. -/
theorem pin_abs_bound_family {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) :
    ∃ (C_pin : ℝ) (β₁ : ℝ), 0 ≤ C_pin ∧ 1 < β₁ ∧
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β : ℝ, β₁ ≤ β →
        ∀ (u v : ℝ → ℝ) (S : ℝ), 0 ≤ S →
          (∀ x, |innerC0 + refP ν β * (x - 1)| ≤ 1 → |v x| ≤ S) →
          |refP ν β * pinFnAt wPin ν β u v| ≤ C_pin * S := by
  have hωc : Continuous wPin := hwPin.1.continuous
  have hωs := hwPin.2.1
  have hd₀ := hwPin.2.2
  have hcs : HasCompactSupport wPin := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) fun η hη => ?_
    by_contra hnot
    apply hη
    apply hωs
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h1
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨Mω, hMω⟩ := hωc.bounded_above_of_compact_support hcs
  have hωb : ∀ η, |wPin η| ≤ Mω := fun η => by rw [← Real.norm_eq_abs]; exact hMω η
  have hMω0 : 0 ≤ Mω := (abs_nonneg _).trans (hωb 0)
  let d₀ := ∫ η, wPin η * deriv innerTheta η
  have hd₀_pos : 0 < |d₀| := abs_pos.mpr hd₀
  obtain ⟨Ch, -, hHC⟩ := highv4_coefficients_family canonColdFamily hωc hωs hd₀ (M := 1) one_pos
  obtain ⟨βh, hh⟩ := hHC (1 / 2) (by norm_num)
  obtain ⟨βC, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨4 * Mω * |d₀|⁻¹, max (max βh βC) 2, by positivity,
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _),
    fun ν hν β hβ u v S hS0 hS => ?_⟩
  have b1 : βh ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
  have b2 : βC ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ
  have hP8 : 10 ^ 8 ≤ refP ν β := (hCF β b2 ν hν).hPb
  have hP0 : 0 < refP ν β := by linarith
  obtain ⟨-, -, -, -, hjone, -⟩ := hh β b1 ν hν
  have hden : R10.pinNormDenom wPin (refP ν β) (profW' ν β) =
      R10.pinNormDenom wPin (Pstar (mZero canonK canonK' β ν).2.2.2.1)
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) := by
    unfold R10.pinNormDenom pinRaw
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    show wPin (innerC0 + refP ν β * (x - 1)) * (-(x * profW' ν β x) - 2) = _
    have e : profW' ν β x = asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
      unfold profW'; simp only [hx0, ↓reduceIte]
    rw [e]; rfl
  have hjlo : 1 / 2 ≤ R10.pinNormDenom wPin (refP ν β) (profW' ν β) := by
    rw [hden]
    change |(R10.pinNormDenom wPin (Pstar (mZero canonK canonK' β ν).2.2.2.1)
        (asmW' canonK canonK' β ν (mZero canonK canonK' β ν))) - 1| ≤ 1 / 2 at hjone
    linarith [(abs_le.mp hjone).1]
  have hIb : |∫ x in Ioi (0 : ℝ), wPin (innerC0 + refP ν β * (x - 1)) * v x| ≤
      2 / refP ν β * (Mω * S) := by
    rw [pin_integral_eq_half_three_halves hωs (by linarith)]
    refine intervalIntegral_pin_bound (by linarith) (fun x hx => ?_) (fun x hx => ?_)
    · rw [not_le] at hx; rw [hωs _ hx.le, zero_mul]
    · rw [abs_mul]; exact mul_le_mul (hωb _) (hS x hx) (abs_nonneg _) hMω0
  have hpin_eq : refP ν β * pinFnAt wPin ν β u v =
      refP ν β * (d₀⁻¹ * (∫ x in Ioi (0 : ℝ), wPin (innerC0 + refP ν β * (x - 1)) * v x) /
        R10.pinNormDenom wPin (refP ν β) (profW' ν β)) := by
    unfold pinFnAt pinRaw; rfl
  rw [hpin_eq, abs_mul, abs_of_pos hP0, abs_div, abs_mul, abs_inv,
    abs_of_pos (by linarith : 0 < R10.pinNormDenom wPin (refP ν β) (profW' ν β))]
  have hinv_j : (R10.pinNormDenom wPin (refP ν β) (profW' ν β))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc refP ν β * (|d₀|⁻¹ * |∫ x in Ioi (0 : ℝ), wPin (innerC0 + refP ν β * (x - 1)) * v x| /
          R10.pinNormDenom wPin (refP ν β) (profW' ν β))
      ≤ refP ν β * (|d₀|⁻¹ * (2 / refP ν β * (Mω * S)) * 2) := by
          rw [div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul (mul_le_mul_of_nonneg_left hIb (inv_nonneg.mpr hd₀_pos.le))
              hinv_j (inv_nonneg.mpr (by linarith)) (by positivity)) hP0.le
    _ = 4 * Mω * |d₀|⁻¹ * S := by field_simp [hP0.ne']; ring

set_option maxHeartbeats 1600000 in
/-- **Pin difference transfer bound** for any `IsPinWeight wPin`:
for `β₁ ≤ β₀ ≤ β` and any `(u, v)` with `v` continuous on `[0, 3]` and `|v x| ≤ S` on the pin
`{|c₀ + refP ν r (x - 1)| ≤ 1}` of every `r ∈ [β₀, β]`,
`|refP ν β * pinFnAt wPin ν β u v - refP ν β₀ * pinFnAt wPin ν β₀ u v| ≤ C_pin * log(β / β₀) * S`. -/
theorem pin_diff_transfer_family {wPin : ℝ → ℝ} (hwPin : IsPinWeight wPin) :
    ∃ (C_pin : ℝ) (β₁ : ℝ), 0 ≤ C_pin ∧ 1 < β₁ ∧
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β₀ β : ℝ, β₁ ≤ β₀ → β₀ ≤ β →
        ∀ (u v : ℝ → ℝ), ContinuousOn v (Icc 0 3) → ∀ S : ℝ, 0 ≤ S →
          (∀ r ∈ Icc β₀ β, ∀ x, |innerC0 + refP ν r * (x - 1)| ≤ 1 → |v x| ≤ S) →
          |refP ν β * pinFnAt wPin ν β u v - refP ν β₀ * pinFnAt wPin ν β₀ u v| ≤
            C_pin * Real.log (β / β₀) * S := by
  have hω1 : ContDiff ℝ 1 wPin := by exact_mod_cast contDiff_infty.mp hwPin.1 1
  have hωc : Continuous wPin := hω1.continuous
  have hωd : ∀ η, HasDerivAt wPin (deriv wPin η) η := fun η =>
    (hω1.differentiable one_ne_zero η).hasDerivAt
  have hω'c : Continuous (deriv wPin) := hω1.continuous_deriv le_rfl
  have hωs := hwPin.2.1
  have hd₀ := hwPin.2.2
  have hcs : HasCompactSupport wPin := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) fun η hη => ?_
    by_contra hnot; apply hη; apply hωs
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h1
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  obtain ⟨Mω, hMω⟩ := hωc.bounded_above_of_compact_support hcs
  obtain ⟨Mω', hMω'⟩ := hω'c.bounded_above_of_compact_support hcs.deriv
  have hωb : ∀ η, |wPin η| ≤ Mω := fun η => by rw [← Real.norm_eq_abs]; exact hMω η
  have hω'b : ∀ η, |deriv wPin η| ≤ Mω' := fun η => by rw [← Real.norm_eq_abs]; exact hMω' η
  have hMω0 : 0 ≤ Mω := (abs_nonneg _).trans (hωb 0)
  have hMω'0 : 0 ≤ Mω' := (abs_nonneg _).trans (hω'b 0)
  let d₀ := ∫ η, wPin η * deriv innerTheta η
  have hd₀' : d₀ ≠ 0 := hd₀
  have hd₀_pos : 0 < |d₀| := abs_pos.mpr hd₀
  let Cj : ℝ := 100 * |d₀|⁻¹ * ∫ η, |wPin η|
  have hCj0 : 0 ≤ Cj := mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hd₀_pos.le))
    (integral_nonneg fun _ => abs_nonneg _)
  obtain ⟨βj, hj⟩ := ThermoBlowup.Wave2.pinNormDenom_hasDerivAt_family canonColdFamily hωc hωs
  obtain ⟨Ch, -, hHC⟩ := highv4_coefficients_family canonColdFamily hωc hωs hd₀ (M := 1) one_pos
  obtain ⟨βh, hh⟩ := hHC (1 / 2) (by norm_num)
  obtain ⟨βC, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  let C_pin : ℝ := 12 * Mω * |d₀|⁻¹ + 4 * (Mω' * (3 * (1 + |innerC0|))) * |d₀|⁻¹ +
      8 * Mω * Cj * |d₀|⁻¹
  refine ⟨C_pin, max (max βj βh) (max (βC + 1) 2), by dsimp only [C_pin]; positivity,
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ((le_max_right _ _).trans (le_max_right _ _)),
    fun ν hν β₀ β hβ₀ hβ0s u v hv S hS0 hS => ?_⟩
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le (by norm_num)
    (((le_max_right _ _).trans (le_max_right _ _)).trans hβ₀)
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ0s
  have hlog_le : Real.log β₀ ≤ Real.log β := Real.log_le_log hβ₀_pos hβ0s
  have hδ_eq : Real.log (β / β₀) = Real.log β - Real.log β₀ :=
    Real.log_div hβ_pos.ne' hβ₀_pos.ne'
  have hvI : IntervalIntegrable v volume (1 / 2 : ℝ) (3 / 2 : ℝ) :=
    (hv.mono (by rw [uIcc_of_le (by norm_num)]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).intervalIntegrable
  have hmv := abs_sub_le_of_hasDerivAt_bound
    (f := fun b => refP ν (Real.exp b) * pinFnAt wPin ν (Real.exp b) u v)
    hlog_le (M := C_pin * S) fun b hb => ?_
  · rw [Real.exp_log hβ_pos, Real.exp_log hβ₀_pos, ← hδ_eq] at hmv
    linarith
  · set r := Real.exp b
    have hr_mem : r ∈ Icc β₀ β :=
      ⟨by calc β₀ = Real.exp (Real.log β₀) := (Real.exp_log hβ₀_pos).symm
            _ ≤ Real.exp b := Real.exp_le_exp.mpr hb.1,
       by calc Real.exp b ≤ Real.exp (Real.log β) := Real.exp_le_exp.mpr hb.2
            _ = β := Real.exp_log hβ_pos⟩
    have hr_ge : max (max βj βh) (max (βC + 1) 2) ≤ r := hβ₀.trans hr_mem.1
    have b1 : βj ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hr_ge
    have b2 : βh ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hr_ge
    have b3 : βC + 1 ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr_ge
    have Fc := hCF r (by linarith) ν hν
    have hP8 : 10 ^ 8 ≤ refP ν r := Fc.hPb
    have hP0 : 0 < refP ν r := by linarith
    obtain ⟨j', hjd, hjb⟩ := hj r b1 ν hν
    obtain ⟨-, -, -, -, hjone, -⟩ := hh r b2 ν hν
    have hden : ∀ t : ℝ, R10.pinNormDenom wPin (refP ν t) (profW' ν t) =
        R10.pinNormDenom wPin (Pstar (mZero canonK canonK' t ν).2.2.2.1)
          (asmW' canonK canonK' t ν (mZero canonK canonK' t ν)) := fun t => by
      unfold R10.pinNormDenom pinRaw; congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
      show wPin (innerC0 + refP ν t * (x - 1)) * (-(x * profW' ν t x) - 2) = _
      have e : profW' ν t x = asmW' canonK canonK' t ν (mZero canonK canonK' t ν) x := by
        unfold profW'; simp only [hx0, ↓reduceIte]
      rw [e]; rfl
    have hjd' : HasDerivAt (fun t => R10.pinNormDenom wPin (refP ν t) (profW' ν t)) j' r :=
      hjd.congr_of_eventuallyEq (Eventually.of_forall hden)
    set j := R10.pinNormDenom wPin (refP ν r) (profW' ν r)
    have hjlo : 1 / 2 ≤ j := by
      have hj1 : |j - 1| ≤ 1 / 2 := by
        change |R10.pinNormDenom wPin (refP ν r) (profW' ν r) - 1| ≤ 1 / 2
        rw [hden r]
        exact hjone
      linarith [(abs_le.mp hj1).1]
    have hj0 : j ≠ 0 := by linarith
    have hκ : |j|⁻¹ ≤ 2 := by
      rw [abs_of_pos (by linarith), inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hjb' : |r * j'| ≤ Cj := hjb
    have hP : ∀ t ∈ Metric.ball r 1, HasDerivAt (fun t' => refP ν t') (deriv (fun t' => refP ν t') t) t ∧
        |deriv (fun t' => refP ν t') t| ≤ 18 * (r + 1) := by
      intro t ht
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      have Ft := hCF t (by linarith [ht.1]) ν hν
      obtain ⟨P', hP', hPb'⟩ := Ft.hdP
      have hP'' : HasDerivAt (fun t' => refP ν t') P' t := hP'
      refine ⟨hP''.differentiableAt.hasDerivAt, ?_⟩
      rw [hP''.deriv]
      have ht1 : 1 < t := Ft.hβ
      have hPa : Pstar (famA canonK canonK' ν t) ≤ 2 * t * famA canonK canonK' ν t := Ft.hPβa
      have hal : famA canonK canonK' ν t ≤ 3 * Real.log t := Ft.halog
      have hlt : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < t)]
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < t)] at hPb'
      have h4 : t * |P'| ≤ t * (18 * t) := by
        have h5 : 2 * t * famA canonK canonK' ν t ≤ 2 * t * (3 * t) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
      have h5 := le_of_mul_le_mul_left h4 (by linarith : (0 : ℝ) < t)
      linarith [ht.2]
    have hPd : |r * deriv (fun t => refP ν t) r| ≤ 3 * refP ν r := by
      obtain ⟨P', hP', hPb'⟩ := Fc.hdP
      have hP'' : HasDerivAt (fun t => refP ν t) P' r := hP'
      rw [hP''.deriv]; exact hPb'
    have hder_int := pin_raw_deriv (ω := wPin) (ω' := deriv wPin) (Pb := fun t => refP ν t)
      (Pbd := fun t => deriv (fun t' => refP ν t') t) (U := v) (c₀ := innerC0) (s := r)
      (α := 1 / 2) (β := 3 / 2) (ε := 1) (Cω := Mω') (CP := 18 * (r + 1))
      one_pos hωd hω'c hω'b (fun t ht => (hP t ht).1) (fun t ht => (hP t ht).2) hvI hP0.ne'
    have hder_raw : HasDerivAt (fun t => ∫ x in Ioi (0 : ℝ), wPin (innerC0 + refP ν t * (x - 1)) * v x)
        (∫ x in (1 / 2 : ℝ)..(3 / 2 : ℝ),
          deriv (fun t' => refP ν t') r / refP ν r * ((innerC0 + refP ν r * (x - 1)) - innerC0) *
            deriv wPin (innerC0 + refP ν r * (x - 1)) * v x) r := by
      refine hder_int.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds r one_pos] with t ht
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      have hPt8 : 10 ^ 8 ≤ refP ν t := (hCF t (by linarith [ht.1]) ν hν).hPb
      exact pin_integral_eq_half_three_halves hωs (by linarith) v
    set I := ∫ x in Ioi (0 : ℝ), wPin (innerC0 + refP ν r * (x - 1)) * v x
    set Dv := ∫ x in (1 / 2 : ℝ)..(3 / 2 : ℝ),
      deriv (fun t' => refP ν t') r / refP ν r * ((innerC0 + refP ν r * (x - 1)) - innerC0) *
        deriv wPin (innerC0 + refP ν r * (x - 1)) * v x
    have hquot : HasDerivAt (fun t => refP ν t * pinFnAt wPin ν t u v)
        (deriv (fun t' => refP ν t') r * (d₀⁻¹ * I / j) +
          refP ν r * ((d₀⁻¹ * Dv * j - d₀⁻¹ * I * j') / j ^ 2)) r := by
      have h := (hP r (Metric.mem_ball_self one_pos)).1.mul ((hder_raw.const_mul d₀⁻¹).div hjd' hj0)
      have e : (fun t => refP ν t * pinFnAt wPin ν t u v) =
          (fun t => refP ν t) * ((fun t => d₀⁻¹ * ∫ x in Ioi (0 : ℝ),
            wPin (innerC0 + refP ν t * (x - 1)) * v x) /
              fun t => R10.pinNormDenom wPin (refP ν t) (profW' ν t)) := by
        funext t; show refP ν t * pinFnAt wPin ν t u v = refP ν t * (_ / _)
        unfold pinFnAt pinRaw; rfl
      rw [e]; exact h
    refine ⟨(deriv (fun t' => refP ν t') r * (d₀⁻¹ * I / j) +
        refP ν r * ((d₀⁻¹ * Dv * j - d₀⁻¹ * I * j') / j ^ 2)) * r,
      HasDerivAt.comp b (by exact hquot : HasDerivAt (fun t => refP ν t * pinFnAt wPin ν t u v) _ (Real.exp b))
        (Real.hasDerivAt_exp b), ?_⟩
    have hIb : |I| ≤ 2 / refP ν r * (Mω * S) := by
      show |∫ x in Ioi (0 : ℝ), wPin (innerC0 + refP ν r * (x - 1)) * v x| ≤ _
      rw [pin_integral_eq_half_three_halves hωs (by linarith)]
      refine intervalIntegral_pin_bound (by linarith) (fun x hx => ?_) (fun x hx => ?_)
      · rw [not_le] at hx; rw [hωs _ hx.le, zero_mul]
      · rw [abs_mul]; exact mul_le_mul (hωb _) (hS r hr_mem x hx) (abs_nonneg _) hMω0
    have hDvb : |r * Dv| ≤ 2 / refP ν r * (Mω' * (3 * (1 + |innerC0|)) * S) := by
      show |r * ∫ x in (1 / 2 : ℝ)..(3 / 2 : ℝ), _| ≤ _
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral_pin_bound (by linarith) (fun x hx => ?_) (fun x hx => ?_)
      · rw [not_le] at hx
        rw [deriv_eq_zero_of_abs_ge_one hω1 hωs hx.le]; ring
      · have h1 := pin_abs_sub_one hP0 hx
        have e : r * (deriv (fun t' => refP ν t') r / refP ν r *
            ((innerC0 + refP ν r * (x - 1)) - innerC0) *
            deriv wPin (innerC0 + refP ν r * (x - 1)) * v x) =
            deriv wPin (innerC0 + refP ν r * (x - 1)) *
              ((r * deriv (fun t' => refP ν t') r) * (x - 1)) * v x := by
          field_simp [hP0.ne']; ring
        rw [e, abs_mul, abs_mul]
        have h2 : |r * deriv (fun t' => refP ν t') r * (x - 1)| ≤ 3 * (1 + |innerC0|) := by
          rw [abs_mul]
          calc |r * deriv (fun t' => refP ν t') r| * |x - 1|
              ≤ (3 * refP ν r) * ((1 + |innerC0|) / refP ν r) :=
                mul_le_mul hPd h1 (abs_nonneg _) (by positivity)
            _ = 3 * (1 + |innerC0|) := by field_simp [hP0.ne']
        exact mul_le_mul (mul_le_mul (hω'b _) h2 (abs_nonneg _) hMω'0) (hS r hr_mem x hx)
          (abs_nonneg _) (by positivity)
    have hI' : |d₀⁻¹ * I| ≤ 2 / refP ν r * (Mω * S * |d₀|⁻¹) := by
      rw [abs_mul, abs_inv]
      exact (mul_le_mul_of_nonneg_left hIb (inv_nonneg.mpr hd₀_pos.le)).trans (le_of_eq (by ring))
    have hD' : |r * (d₀⁻¹ * Dv)| ≤ 2 / refP ν r * (Mω' * (3 * (1 + |innerC0|)) * S * |d₀|⁻¹) := by
      have e : r * (d₀⁻¹ * Dv) = d₀⁻¹ * (r * Dv) := by ring
      rw [e, abs_mul, abs_inv]
      exact (mul_le_mul_of_nonneg_left hDvb (inv_nonneg.mpr hd₀_pos.le)).trans (le_of_eq (by ring))
    have key := quotient_three_terms (p := refP ν r) (pd := r * deriv (fun t' => refP ν t') r)
      (I := d₀⁻¹ * I) (Id := r * (d₀⁻¹ * Dv)) (J := j) (Jd := r * j') hP0 hj0 hI' hD' hjb' hκ hPd
    have e2 : (deriv (fun t' => refP ν t') r * (d₀⁻¹ * I / j) +
        refP ν r * ((d₀⁻¹ * Dv * j - d₀⁻¹ * I * j') / j ^ 2)) * r =
        r * deriv (fun t' => refP ν t') r * (d₀⁻¹ * I / j) +
          refP ν r * ((r * (d₀⁻¹ * Dv) * j - d₀⁻¹ * I * (r * j')) / j ^ 2) := by ring
    rw [e2]
    exact key.trans (le_of_eq (by dsimp only [C_pin]; ring))

end ThermoBlowup.Dyn.Final.T
