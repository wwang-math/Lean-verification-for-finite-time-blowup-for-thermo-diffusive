/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track G (Part 5c): Initial Burning Nonlinearity Central Pin Bound

Proves **`sigmaFn_nonlinExp_init_bound`**:
`|S₀.sigmaFn (nonlinExpU 0) (nonlinExpV 0)| ≤ (N(a₀) / P₀) * (Δ₀ ^ 2 + B₀⁻¹)`
for initial states of `rc9_admissible_statement'`, combining `ReducedFrame.burn_central_family`,
`DynVIIB2b.toLpOU_nonlinExp_eq_burnSource`, and `DynVIIB2b.burnDensity_xNorm_single` on the
singleton interval `[0, 0]` with an adapted `C_burn : CutsData`.
-/
import ThermoBlowup.FinG5b
import ThermoBlowup.ReducedFrame
import ThermoBlowup.DynVIIB2b
import ThermoBlowup.RedThermAnnulus
import ThermoBlowup.ODEMaximal

open Real Set Filter Topology MeasureTheory Metric Complex
open scoped Real ContDiff Classical InnerProductSpace

namespace ThermoBlowup.Dyn.Final.G

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.PF ThermoBlowup.Dyn.VIIB
open ThermoBlowup.Dyn.Final.K ThermoBlowup.Dyn.Final.M
open ThermoBlowup.Modes ThermoBlowup.Reg ThermoBlowup.Exact ThermoBlowup.CentralCol
open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal ThermoBlowup.HalfDisc

/-! ### Section 4: Burning Nonlinearity Central Pin Bound `|σ(𝒩_exp(0))| ≤ N(a₀) / P₀ * (Δ₀² + B₀⁻¹)` -/

section NonlinExpInitBound

/-- Elementary convexity bound: `exp (-u) ≤ 1 - u / 2` for `u ∈ [0, 1]`. -/
private lemma exp_neg_le_one_sub_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-u) ≤ 1 - u / 2 := by
  -- Use `g(t) = 1 - t + t^2 / 2 - exp(-t)`: `g(0) = 0`, `g'(t) = -1 + t + exp(-t) ≥ 0` on `t ≥ 0`
  let g : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hgd : ∀ t, HasDerivAt g (-1 + t + Real.exp (-t)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s => s ^ 2 / 2) t t := by
      have := ((hasDerivAt_pow 2 t).div_const 2)
      refine this.congr_deriv ?_; ring
    have h3 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    exact ((h1.add h2).sub h3).congr_deriv (by ring)
  have hmono : MonotoneOn g (Icc 0 u) := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    (fun t _ => (hgd t).continuousAt.continuousWithinAt)
    (fun t _ => (hgd t).differentiableAt.differentiableWithinAt)
    (fun t _ => by
      rw [(hgd t).deriv]
      have := Real.add_one_le_exp (-t)
      linarith)
  have hg0 : g 0 ≤ g u := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have h0val : g 0 = 0 := by dsimp only [g]; simp
  rw [h0val] at hg0
  dsimp only [g] at hg0
  nlinarith [sq_nonneg u]

/-- Key `lawQB` bound on negative arguments `z ∈ [-B, 0]`: `lawQB ρ B z ≤ -z / 2`. -/
private lemma lawQB_le_neg_half {ρ : ℕ} (hρ : 2 ≤ ρ) {B z : ℝ}
    (hB : 0 < B) (hz_lo : -B ≤ z) (hz_hi : z ≤ 0) :
    lawQB ρ B z ≤ -z / 2 := by
  have hρpos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  have h1 : 0 ≤ 1 + z / ((ρ : ℝ) * B) := by
    have : -1 ≤ z / ((ρ : ℝ) * B) := by
      rw [le_div_iff₀ (mul_pos hρpos hB)]
      have hρ1 : (1 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ρ)
      nlinarith
    linarith
  have h2 : (1 + z / ((ρ : ℝ) * B)) ^ ρ ≤ Real.exp (z / B) := by
    calc (1 + z / ((ρ : ℝ) * B)) ^ ρ
        ≤ Real.exp (z / ((ρ : ℝ) * B)) ^ ρ :=
          pow_le_pow_left₀ h1 (by linarith [Real.add_one_le_exp (z / ((ρ : ℝ) * B))]) ρ
      _ = Real.exp ((ρ : ℝ) * (z / ((ρ : ℝ) * B))) := (Real.exp_nat_mul _ ρ).symm
      _ = Real.exp (z / B) := by congr 1; field_simp [hρpos.ne', hB.ne']
  have h3 : Real.exp (z / B) ≤ 1 + z / (2 * B) := by
    have hu0 : 0 ≤ -z / B := div_nonneg (by linarith) hB.le
    have hu1 : -z / B ≤ 1 := (div_le_one hB).mpr (by linarith)
    have h4 := exp_neg_le_one_sub_half hu0 hu1
    have he1 : -(-z / B) = z / B := by ring
    have he2 : 1 - (-z / B) / 2 = 1 + z / (2 * B) := by ring
    rwa [he1, he2] at h4
  unfold lawQB
  have h5 : B * ((1 + z / ((ρ : ℝ) * B)) ^ ρ - 1) ≤ z / 2 := by
    have := mul_le_mul_of_nonneg_left (show (1 + z / ((ρ : ℝ) * B)) ^ ρ - 1 ≤ z / (2 * B) by linarith) hB.le
    have he : B * (z / (2 * B)) = z / 2 := by field_simp [hB.ne']
    linarith
  linarith

/-- For any `U = R10.burnSource ν D.prof h`, `|S.sigmaFn (nonlinExpU) (nonlinExpV)|` is bounded
directly by `‖R10.pinX D.ha wPin P (profW' ν β) (rieszP D.res 0 (a / 32) U)‖`. -/
private lemma abs_sigmaFn_nonlinExp_le_pinX_riesz {ν β : ℝ} {wPin : ℝ → ℝ}
    {Φ : FinalData ν wPin} (hβ : Φ.β₁ ≤ β)
    {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartState} (hyβ : y.β = β)
    (hh : MemLp (fun x => (burnDensity ν ρ χ F T y x : ℂ)) 2 (ouMeasure (refA ν β))) :
    let D := Φ.PF.coupled β hβ
    let S := Φ.PF.five β hβ
    let hLp : HSpace (refA ν β) := R10.toLpOU (refA ν β) (fun x => (burnDensity ν ρ χ F T y x : ℂ))
    |S.sigmaFn (nonlinExpU ν ρ χ F T y) (nonlinExpV ν ρ χ F T y)| ≤
      ‖R10.pinX D.ha wPin (refP ν β) (profW' ν β)
        (rieszP D.res 0 (refA ν β / 32) (R10.burnSource ν D.prof hLp))‖ := by
  intro D S hLp
  obtain ⟨_, _, hbs⟩ := Dyn.VIIB.toLpOU_nonlinExp_eq_burnSource (D := D) hyβ hh
  have hrad : refA ν β / 32 = S.centralRad := by
    rw [Φ.centralRad_eq β hβ]; ring
  have hpin_eq : R10.pinX D.ha wPin (refP ν β) (profW' ν β)
      (rieszP D.res 0 (refA ν β / 32) (R10.burnSource ν D.prof hLp)) =
      S.sigmaRow (R10.burnSource ν D.prof hLp) := by
    rw [hrad, S.hcentral_split, add_apply, S.hpsi_riesz, S.hpsi_riesz]
    have hfd_w : (S.psi .weak (R10.burnSource ν D.prof hLp) • (S.phi .weak : H2Space (refA ν β))).2 ∈
        formDomain D.ha :=
      smul_mem_formDomain D.ha _ (mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi .weak).2).2⟩)
    have hfd_a : (S.psi .amp (R10.burnSource ν D.prof hLp) • (S.phi .amp : H2Space (refA ν β))).2 ∈
        formDomain D.ha :=
      smul_mem_formDomain D.ha _ (mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi .amp).2).2⟩)
    rw [R10.pinX_add S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hfd_w hfd_a,
      R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hfd_w,
      R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 hfd_a,
      map_smul, map_smul,
      ← R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1
        (mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi .weak).2).2⟩),
      ← R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1
        (mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi .amp).2).2⟩),
      pinX_phi_eq_ofReal S .weak, pinX_phi_eq_ofReal S .amp]
    unfold FiveModeData.sigmaRow
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hsig_eq : S.sigmaFn (nonlinExpU ν ρ χ F T y) (nonlinExpV ν ρ χ F T y) =
      (S.sigmaRow (R10.burnSource ν D.prof hLp)).re := by
    rw [← hbs]
    unfold FiveModeData.sigmaFn FiveModeData.sigmaRow FiveModeData.psiFn
    simp only [add_apply, smul_apply, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul]
  rw [hsig_eq, ← hpin_eq]
  exact Complex.abs_re_le_norm _

/-- Given any `ChartCtx` on `[0, s₁]` with `y.τ 0 = 0` and `βsc < y.β 0`, build a local
constant-`h` auxiliary trajectory `y_aux` on `[0, δ]` (`0 < δ`) satisfying `ChartCtx` on `[0, δ]`
with `y_aux.state 0 = y.state 0` and `y_aux.h ≡ y.h 0` (hence `derivWithin y_aux.h (Icc 0 δ) 0 = 0`). -/
private lemma exists_constH_chartCtx {ν : ℝ} {ρ : ℕ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ}
    {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₁ βsc : ℝ}
    (hρ : 2 ≤ ρ) (hβsc1 : 1 ≤ βsc)
    (ha_C1 : ContDiffOn ℝ 1 (refA ν) (Ioi βsc))
    (hμ_C1 : ContDiffOn ℝ 1 (refMu ν) (Ioi βsc))
    (hctx : ChartCtx ν ρ F₀ T₀ τmax F T y 0 s₁)
    (hβ_gt : βsc < y.β 0) (hyτ : y.τ 0 = 0) :
    ∃ δ > 0, ∃ y_aux : ChartTraj,
      y_aux.state 0 = y.state 0 ∧
      (∀ s, y_aux.h s = y.h 0) ∧
      ChartCtx ν ρ F₀ T₀ τmax F T y_aux 0 δ := by
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  have h0mem : (0 : ℝ) ∈ Icc 0 s₁ := ⟨le_rfl, hctx.s₀_lt_s₁.le⟩
  let h₀ : ℝ := y.h 0
  let k₀ : ℝ := y.k 0
  let st : ℝ × ℝ × ℝ → ChartState := fun p => ⟨p.1, p.2.1, h₀, k₀, p.2.2⟩
  let U : Set (ℝ × ℝ × ℝ) :=
    {p | βsc < p.1 ∧ 0 < p.2.1 ∧ calWdot p.1 < pExp ρ * chartB ρ p.1 p.2.1 ∧ p.2.2 < τmax}
  let Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    ((st p).phiBeta ν ρ, (st p).phiK ν, (st p).phiTau ρ)
  have hU_open : IsOpen U := by
    have h1 : IsOpen {p : ℝ × ℝ × ℝ | βsc < p.1} := isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
      isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
    have h4 : IsOpen {p : ℝ × ℝ × ℝ | p.2.2 < τmax} :=
      isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
    have h12 : IsOpen {p : ℝ × ℝ × ℝ | βsc < p.1 ∧ 0 < p.2.1} := h1.inter h2
    have hcont_lhs : ContinuousOn (fun p : ℝ × ℝ × ℝ => calWdot p.1) {p | βsc < p.1 ∧ 0 < p.2.1} := by
      unfold calWdot
      exact continuousOn_const.add (continuousOn_const.div
        (continuous_fst.continuousOn.log fun p hp => (lt_of_le_of_lt (by linarith) hp.1).ne')
        fun p hp => (Real.log_pos (lt_of_le_of_lt hβsc1 hp.1)).ne')
    have hcont_rhs : ContinuousOn (fun p : ℝ × ℝ × ℝ => pExp ρ * chartB ρ p.1 p.2.1)
        {p | βsc < p.1 ∧ 0 < p.2.1} := by
      unfold chartB
      refine continuousOn_const.mul ?_
      have hdiv : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1 / ((ρ : ℝ) * p.2.1)) {p | βsc < p.1 ∧ 0 < p.2.1} :=
        continuous_fst.continuousOn.div (continuousOn_const.mul (continuous_fst.comp continuous_snd).continuousOn)
          fun p hp => (mul_pos hρ_pos hp.2).ne'
      exact hdiv.rpow_const fun p hp => Or.inl (div_pos (lt_of_le_of_lt (by linarith) hp.1) (mul_pos hρ_pos hp.2)).ne'
    have h3 : IsOpen {p ∈ {p : ℝ × ℝ × ℝ | βsc < p.1 ∧ 0 < p.2.1} |
        calWdot p.1 < pExp ρ * chartB ρ p.1 p.2.1} := by
      rw [Metric.isOpen_iff]
      intro p hp
      have hsub := (hcont_rhs.sub hcont_lhs).continuousAt (h12.mem_nhds hp.1)
      have hpos : 0 < pExp ρ * chartB ρ p.1 p.2.1 - calWdot p.1 := sub_pos.mpr hp.2
      have hmem := hsub.preimage_mem_nhds ((isOpen_Ioi (a := (0 : ℝ))).mem_nhds hpos)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (h12.mem_nhds hp.1) hmem)
      exact ⟨r, hr, fun q hq => ⟨(hball hq).1, sub_pos.mp (hball hq).2⟩⟩
    have heq : U = {p ∈ {p : ℝ × ℝ × ℝ | βsc < p.1 ∧ 0 < p.2.1} |
        calWdot p.1 < pExp ρ * chartB ρ p.1 p.2.1} ∩ {p | p.2.2 < τmax} := by
      ext p; simp only [U, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [heq]; exact h3.inter h4
  have hΦ_C1 : ContDiffOn ℝ 1 Φ U := by
    have hcβ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => p.1) U := contDiff_fst.contDiffOn
    have hcK : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => p.2.1) U := (contDiff_fst.comp contDiff_snd).contDiffOn
    have hca : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => refA ν p.1) U := ha_C1.comp hcβ (fun p hp => hp.1)
    have hcμ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => refMu ν p.1) U := hμ_C1.comp hcβ (fun p hp => hp.1)
    have hcB : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => chartB ρ p.1 p.2.1) U := by
      have hdiv : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => p.1 / ((ρ : ℝ) * p.2.1)) U :=
        hcβ.div (contDiffOn_const.mul hcK) (fun p hp => (mul_pos hρ_pos hp.2.1).ne')
      exact hdiv.rpow_const_of_ne (fun p hp =>
        (div_pos (lt_of_le_of_lt (by linarith) hp.1) (mul_pos hρ_pos hp.2.1)).ne')
    have hclog : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => Real.log p.1) U :=
      hcβ.log (fun p hp => (lt_of_le_of_lt (by linarith) hp.1).ne')
    have hcloglog : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => Real.log (Real.log p.1)) U :=
      hclog.log (fun p hp => (Real.log_pos (lt_of_le_of_lt hβsc1 hp.1)).ne')
    have hcW : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => calW p.1) U := by
      unfold calW; exact (contDiffOn_const.mul hclog).add (contDiffOn_const.mul hcloglog)
    have hcWdot : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => calWdot p.1) U := by
      unfold calWdot
      exact contDiffOn_const.add (contDiffOn_const.div hclog fun p hp =>
        (Real.log_pos (lt_of_le_of_lt hβsc1 hp.1)).ne')
    have hce : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => (st p).speedE ν ρ) U := by
      unfold ChartState.speedE chartSpeed ChartState.A ChartState.a ChartState.mu ChartState.B st
      dsimp only
      refine (contDiffOn_const.mul ((contDiffOn_const.mul hca).sub
        ((contDiffOn_const.mul hcB).mul hcμ))).div
        ((contDiffOn_const.mul hcB).sub hcWdot) (fun p hp => (sub_pos.mpr hp.2.2.1).ne')
    have hc_phiB : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => (st p).phiBeta ν ρ) U := by
      unfold ChartState.phiBeta; exact hcβ.mul hce
    have hc_phiK : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => (st p).phiK ν) U := by
      unfold ChartState.phiK ChartState.A ChartState.mu st; dsimp only
      exact ((contDiffOn_const.mul hcμ).mul hcK).neg
    have hc_phiT : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => (st p).phiTau ρ) U := by
      unfold ChartState.phiTau ChartState.lam st; dsimp only
      exact (((((hcW.sub hcB).div_const 2).add contDiffOn_const).exp).pow 2)
    exact hc_phiB.prodMk (hc_phiK.prodMk hc_phiT)
  have hΦ_lip : LocallyLipschitzOn U Φ := locallyLipschitzOn_of_contDiffOn hU_open hΦ_C1
  let x₀ : ℝ × ℝ × ℝ := (y.β 0, y.K 0, 0)
  have hx₀ : x₀ ∈ U :=
    ⟨hβ_gt, hctx.K_pos 0 h0mem, hctx.denom_pos 0 h0mem, by simpa only [hyτ] using (hctx.τ_mem 0 h0mem).2⟩
  obtain ⟨δ, hδ, hloc⟩ := local_exists_unif hU_open hΦ_lip (isCompact_singleton (x := x₀))
    (singleton_subset_iff.mpr hx₀)
  obtain ⟨γ, hγ0, hγ⟩ := hloc x₀ rfl 0
  rw [zero_add] at hγ
  let y_aux : ChartTraj :=
    { β := fun s => (γ s).1
      K := fun s => (γ s).2.1
      h := fun _ => h₀
      k := fun _ => k₀
      τ := fun s => (γ s).2.2 }
  have hyst0 : y_aux.state 0 = y.state 0 := by
    unfold ChartTraj.state; dsimp only [y_aux]
    rw [hγ0]; simp only [x₀, h₀, k₀, hyτ]
  have hd_τ : ∀ s ∈ Icc 0 δ, HasDerivWithinAt y_aux.τ ((y_aux.state s).phiTau ρ) (Icc 0 δ) s := by
    intro s hs
    have h1 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt s (hγ s hs).2
    exact h1
  have hτ_nn : ∀ s ∈ Icc 0 δ, 0 ≤ y_aux.τ s := by
    intro s hs
    have hmono : MonotoneOn y_aux.τ (Icc 0 δ) := monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
      (fun t ht => (hd_τ t ht).continuousWithinAt)
      (fun t ht => (hd_τ t (interior_subset ht)).differentiableWithinAt.mono interior_subset)
      (fun t ht => by
        have ht' : t ∈ Icc 0 δ := interior_subset ht
        rw [((hd_τ t ht').hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
        unfold ChartState.phiTau; exact sq_nonneg _)
    have h0 : y_aux.τ 0 = 0 := by dsimp only [y_aux]; rw [hγ0]
    rw [← h0]; exact hmono ⟨le_rfl, hδ.le⟩ hs hs.1
  refine ⟨δ, hδ, y_aux, hyst0, fun _ => rfl, ?_⟩
  exact
    { s₀_lt_s₁ := hδ
      sol := hctx.sol
      even_F := hctx.even_F
      even_T := hctx.even_T
      nonneg_F := hctx.nonneg_F
      nonneg_T := hctx.nonneg_T
      τ_mem := fun s hs => ⟨hτ_nn s hs, (hγ s hs).1.2.2.2⟩
      β_gt_one := fun s hs => lt_of_le_of_lt hβsc1 (hγ s hs).1.1
      K_pos := fun s hs => (hγ s hs).1.2.1
      denom_pos := fun s hs => (hγ s hs).1.2.2.1
      deriv_β := fun s hs =>
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt s (hγ s hs).2
      deriv_K := fun s hs =>
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt s (hγ s hs).2
      deriv_τ := hd_τ
      contDiff_h := contDiffOn_const }

/-- Construct an adapted `C_burn : CutsData` with `C_burn.Kc = 10`,
`C_burn.Kh = max (2 * C.Kf + 3) (20 / cf + 2)`, `C_burn.Jf = 6`, and the same `R, Kminus, Kplus, Kf`. -/
private noncomputable def mkBurnCuts (C : CutsData) {cf : ℝ} (_hcf : 0 < cf) : CutsData :=
  let Kh' : ℝ := max (2 * C.Kf + 3) (20 / cf + 2)
  let Kg' : ℝ := Kh' + 1
  let Kin' : ℝ := max (max (2 * C.Kf + 5) (Kg' + 1)) 150
  let M' : ℝ := Kin' + 3
  let Kout' : ℝ := 8 * (Kin' + |innerC0| + 1)
  let K' : ℝ := max (max (Kout' + 2) (4 * (M' + 1) + 3 * |innerC0| + 1)) (8 * C.Kf + 8)
  { H := 6
    Jsp := 4
    H0 := 8
    Xc := 10
    Jf := 6
    Kf := C.Kf
    kL := 2 * C.Kf + 3
    kR := 2 * C.Kf + 4
    K0 := 2 * C.Kf + 3
    K1 := 2 * C.Kf + 4
    Kh := Kh'
    Kg := Kg'
    Kc := 10
    Kin := Kin'
    M := M'
    Kout := Kout'
    K := K'
    R := C.R
    Kminus := C.Kminus
    Kplus := C.Kplus
    hH := le_rfl
    hJsp := le_rfl
    hH0 := le_rfl
    hXc_pos := by norm_num
    hXc_sq := by norm_num
    hJf := le_rfl
    hKf := C.hKf
    hkL := by linarith
    hkLR := by linarith
    hK0 := by linarith
    hK01 := by linarith
    hKh := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    hKhg := by dsimp only [Kg']; linarith
    hKc := by norm_num
    hKin_gt_K1 := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
    hKin_gt_Kg := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) (le_max_left _ _))
    hKin_gt_kR := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
    hKin_gt_prof := le_trans (by norm_num) (le_max_right _ _)
    hM_pos := by
      have : (150 : ℝ) ≤ Kin' := le_max_right _ _
      dsimp only [M']; linarith
    hM_gt_Kin := by dsimp only [M']; linarith
    hM_gt_Kc := by
      have : (150 : ℝ) ≤ Kin' := le_max_right _ _
      dsimp only [M']; linarith
    hKout_eq := rfl
    hK_ge_out := le_trans (le_max_left _ _) (le_max_left _ _)
    hK_ge_M := le_trans (le_max_right _ _) (le_max_left _ _)
    hK_ge_Kf := le_max_right _ _
    hR_pos := C.hR_pos
    hKminus_pos := C.hKminus_pos
    hKmp := C.hKmp }

/-- Elementary lower bound `p.coeff 0 ≤ p.eval a` for `a ≥ 0`. -/
private lemma posPoly_coeff0_le_eval (p : PosPoly) {a : ℝ} (ha : 0 ≤ a) :
    p.coeff 0 ≤ p.eval a := by
  unfold PosPoly.eval
  have h0 : 0 ∈ Finset.range (p.deg + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
  have hle := Finset.single_le_sum (f := fun k => p.coeff k * a ^ k)
    (fun k _ => mul_nonneg (p.nonneg k) (pow_nonneg ha k)) h0
  simpa only [pow_zero, mul_one] using hle

/-- Elementary numeric constants for exponential bounds. -/
private lemma exp_twelve_ge_20000 : (10 ^ 4 : ℝ) * 2 ≤ Real.exp 12 := by
  have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have e12 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e12]
  have h1 : (5 / 2 : ℝ) ^ 12 ≤ Real.exp 1 ^ 12 := pow_le_pow_left₀ (by norm_num) he1 12
  linarith only [h1, show ((10 ^ 4 : ℝ) * 2) ≤ (5 / 2 : ℝ) ^ 12 by norm_num]

private lemma exp_ten_le_10_pow_8 : Real.exp 10 ≤ (10 : ℝ) ^ 8 := by
  have e10 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e10]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le
    (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 10).trans (by norm_num)

private lemma exp_six_le_1000 : Real.exp 6 ≤ (10 : ℝ) ^ 3 := by
  have e6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e6]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le
    (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 6).trans (by norm_num)

private lemma exp_seventeen_le : 2 * Real.exp 17 ≤ ((10 : ℝ) ^ 8) ^ (4 : ℝ) := by
  have e17 : Real.exp 17 = Real.exp 1 ^ 17 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 : Real.exp 17 ≤ (3 : ℝ) ^ 17 := by
    rw [e17]
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 17
  linarith only [h1, show (2 : ℝ) * (3 : ℝ) ^ 17 ≤ ((10 : ℝ) ^ 8) ^ (4 : ℝ) by norm_num]

/-- Uniform hot-zone bounds on `yh`, `Wh`, and `lawQB` on `x ∈ [1, 2 * Xi]`. -/
private lemma hot_yh_lo_and_lawQB {ν β_i K₀ h₀ : ℝ} {ρ : ℕ} {C : CutsData}
    (hρ : 2 ≤ ρ)
    (CF : ColdFacts canonK canonK' ν 10 β_i)
    (hhot_th : ∀ x ≥ 1,
      Pstar (mZero canonK canonK' β_i ν).2.2.2.1 ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤
        Real.exp (asmW canonK canonK' β_i ν (mZero canonK canonK' β_i ν) x) ∧
      Real.exp (asmW canonK canonK' β_i ν (mZero canonK canonK' β_i ν) x) ≤
        24 * Pstar (mZero canonK canonK' β_i ν).2.2.2.1 ^ 2 / (1 + x) ^ 2)
    (hyh_14 : |h₀| ≤ 1 / 4)
    (hR_log : Real.log (3 * C.R + 2) + 20 ≤ Real.log β_i)
    (hB36 : 36 ≤ chartB ρ β_i K₀)
    (hXi_ge_4 : 4 ≤ ({ β := β_i, K := K₀, h := h₀, k := 0, τ := 0 } : ChartState).Xi ρ C.R) :
    let B₀ := chartB ρ β_i K₀
    let P₀ := refP ν β_i
    let st : ChartState := ⟨β_i, K₀, h₀, 0, 0⟩
    Real.exp st.Wh ≤ 2 * Real.exp 6 * P₀ ^ 2 ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ 6 → lawQB ρ B₀ z ≤ 1) ∧
    (∀ x, 1 ≤ x → x ≤ 2 * st.Xi ρ C.R →
      st.yh ν x ≤ 6 ∧ -B₀ ≤ st.yh ν x) := by
  intro B₀ P₀ st
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  have hB0_pos : 0 < B₀ := by linarith only [hB36]
  have hP8 : (10 : ℝ) ^ 8 ≤ P₀ := CF.hPb
  have hP0 : 0 < P₀ := by linarith only [hP8]
  have hWh_exp : Real.exp st.Wh ≤ 2 * Real.exp 6 * P₀ ^ 2 := by
    unfold ChartState.Wh
    dsimp only [st]
    have hW := (abs_le.mp CF.hW).1
    have h1 : calW β_i + 2 * h₀ ≤ refWmax canonK canonK' ν β_i + 6 := by
      linarith only [hW, (abs_le.mp hyh_14).2]
    calc Real.exp (calW β_i + 2 * h₀)
        ≤ Real.exp (refWmax canonK canonK' ν β_i + 6) := Real.exp_le_exp.mpr h1
      _ = Real.exp (refWmax canonK canonK' ν β_i) * Real.exp 6 := Real.exp_add _ _
      _ ≤ (2 * P₀ ^ 2) * Real.exp 6 := mul_le_mul_of_nonneg_right CF.hEmax (Real.exp_pos _).le
      _ = 2 * Real.exp 6 * P₀ ^ 2 := by ring
  have hlaw_pos : ∀ z : ℝ, 0 ≤ z → z ≤ 6 → lawQB ρ B₀ z ≤ 1 := by
    intro z hz0 hz6
    unfold lawQB
    have hzB : z / B₀ ≤ 1 := (div_le_one hB0_pos).mpr (by linarith only [hz6, hB36])
    have hzB0 : 0 ≤ z / B₀ := div_nonneg hz0 hB0_pos.le
    have h1 : (1 + z / ((ρ : ℝ) * B₀)) ^ ρ ≤ Real.exp (z / B₀) := by
      calc (1 + z / ((ρ : ℝ) * B₀)) ^ ρ
          ≤ Real.exp (z / ((ρ : ℝ) * B₀)) ^ ρ :=
            pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (z / ((ρ : ℝ) * B₀))]) ρ
        _ = Real.exp ((ρ : ℝ) * (z / ((ρ : ℝ) * B₀))) := (Real.exp_nat_mul _ ρ).symm
        _ = Real.exp (z / B₀) := by congr 1; field_simp [hρ0.ne', hB0_pos.ne']
    have h2 : Real.exp (z / B₀) ≤ 1 + z / B₀ + (z / B₀) ^ 2 := by
      have hle := Real.exp_bound (x := z / B₀) (n := 2)
        (by rw [abs_of_nonneg hzB0]; exact hzB) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial, div_one, pow_one, Nat.cast_succ, Nat.cast_zero] at hle
      have h3 := (abs_le.mp hle).2
      rw [abs_of_nonneg hzB0] at h3
      have hfact : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
      nlinarith only [h3, sq_nonneg (z / B₀)]
    have h3 : B₀ * ((1 + z / ((ρ : ℝ) * B₀)) ^ ρ - 1) - z ≤ z ^ 2 / B₀ := by
      have hmul := mul_le_mul_of_nonneg_left
        (show (1 + z / ((ρ : ℝ) * B₀)) ^ ρ - 1 ≤ z / B₀ + (z / B₀) ^ 2 by linarith only [h1, h2])
        hB0_pos.le
      have he : B₀ * (z / B₀ + (z / B₀) ^ 2) - z = z ^ 2 / B₀ := by field_simp [hB0_pos.ne']; ring
      linarith only [hmul, he]
    have hzsq : z ^ 2 ≤ 36 := by nlinarith only [hz0, hz6]
    exact h3.trans ((div_le_one hB0_pos).mpr (by linarith only [hzsq, hB36]))
  refine ⟨hWh_exp, hlaw_pos, fun x hx1 hx2Xi => ⟨?_, ?_⟩⟩
  · unfold ChartState.yh ChartState.Wh
    dsimp only [st]
    have hd := CF.hd0 x; change 0 ≤ refWmax canonK canonK' ν β_i - profW ν β_i x at hd
    linarith only [hd, (abs_le.mp CF.hW).2, (abs_le.mp hyh_14).1]
  · have hx0 : 0 ≤ x := by linarith only [hx1]
    have hlo_th := (hhot_th x hx1).1
    have hE_eq : Real.exp (asmW canonK canonK' β_i ν (mZero canonK canonK' β_i ν) x) =
        Real.exp (profW ν β_i x) := by unfold profW; rw [abs_of_nonneg hx0]
    have hP_m : Pstar (mZero canonK canonK' β_i ν).2.2.2.1 = P₀ := rfl
    rw [hE_eq, hP_m] at hlo_th
    have hlog_w : 2 * Real.log P₀ - 4 * Real.log 10 - 2 * Real.log (1 + x) ≤ profW ν β_i x := by
      have h1 := Real.log_le_log (by positivity) hlo_th
      rw [Real.log_exp, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)] at h1
      simp only [Real.log_pow] at h1
      push_cast at h1; linarith only [h1]
    have hWh_hi : st.Wh ≤ 2 * Real.log P₀ + Real.log 2 + 6 := by
      unfold ChartState.Wh; dsimp only [st]
      have hEmax' : Real.exp (refWmax canonK canonK' ν β_i) ≤ 2 * P₀ ^ 2 := CF.hEmax
      have hEm := Real.log_le_log (Real.exp_pos _) hEmax'
      rw [Real.log_exp, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : P₀ ^ 2 ≠ 0),
        Real.log_pow] at hEm
      push_cast at hEm
      linarith only [hEm, (abs_le.mp CF.hW).1, (abs_le.mp hyh_14).2]
    have hXi_def : st.Xi ρ C.R = C.R * Real.exp ((B₀ - calW β_i) / 2 - h₀) := by
      unfold ChartState.Xi ChartState.lam
      dsimp only [st, B₀]
      rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
    have h1x_le : 1 + x ≤ (3 * C.R + 2) * Real.exp ((B₀ - calW β_i) / 2 - h₀) := by
      have h1 : 1 + x ≤ 3 * st.Xi ρ C.R := by linarith only [hx2Xi, hXi_ge_4]
      rw [hXi_def] at h1
      have hexp0 := Real.exp_pos ((B₀ - calW β_i) / 2 - h₀)
      nlinarith only [h1, hexp0]
    have h2log1x : 2 * Real.log (1 + x) ≤ 2 * Real.log (3 * C.R + 2) + B₀ - calW β_i - 2 * h₀ := by
      have h1 := Real.log_le_log (by linarith only [hx1]) h1x_le
      rw [Real.log_mul (by linarith only [C.hR_pos] : (3 * C.R + 2) ≠ 0) (Real.exp_pos _).ne',
        Real.log_exp] at h1
      linarith only [h1]
    have hcalW_ge : 2 * Real.log β_i ≤ calW β_i := by
      unfold calW
      have : 0 ≤ Real.log (Real.log β_i) := Real.log_nonneg (by linarith only [CF.hlogβ])
      linarith only [this]
    have hlog104 : 4 * Real.log 10 + Real.log 2 ≤ 12 := by
      have h4 : 4 * Real.log (10 : ℝ) = Real.log ((10 : ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
      rw [h4, ← Real.log_mul (by positivity) (by norm_num)]
      simpa only [Real.log_exp] using Real.log_le_log (by positivity) exp_twelve_ge_20000
    unfold ChartState.yh; dsimp only [st]
    linarith only [hlog_w, hWh_hi, h2log1x, hcalW_ge, hR_log, hlog104, (abs_le.mp hyh_14).1]

/-- Hot-zone upper bound `profF ν β_i x ≤ Fbar` on `x ∈ [cutPoint Kh P₀, 2 * Xi]`. -/
private lemma hot_fuel_le_Fbar {ν β_i K₀ h₀ Kh Cf cf ηh M0c δ0 : ℝ} {ρ : ℕ} {C : CutsData}
    {Np : PosPoly} {ch : ℝ}
    (hρ : 2 ≤ ρ) (hCf : 0 < Cf) (hcf_pos : 0 < cf) (hM0_c0 : 0 < M0c)
    (CF : ColdFacts canonK canonK' ν 10 β_i)
    (hPH : ProfileHypH1_H9 ν β_i C Np ch Cf cf ηh)
    (hFA : AsmFacts canonK canonK' β_i ν (mZero canonK canonK' β_i ν))
    (hhot_th : ∀ x ≥ 1,
      Pstar (mZero canonK canonK' β_i ν).2.2.2.1 ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤
        Real.exp (asmW canonK canonK' β_i ν (mZero canonK canonK' β_i ν) x) ∧
      Real.exp (asmW canonK canonK' β_i ν (mZero canonK canonK' β_i ν) x) ≤
        24 * Pstar (mZero canonK canonK' β_i ν).2.2.2.1 ^ 2 / (1 + x) ^ 2)
    (hyh_14 : |h₀| ≤ 1 / 4)
    (hR_log : Real.log (3 * C.R + 2) + 20 ≤ Real.log β_i)
    (hB36 : 36 ≤ chartB ρ β_i K₀)
    (hXi_ge_4 : 4 ≤ ({ β := β_i, K := K₀, h := h₀, k := 0, τ := 0 } : ChartState).Xi ρ C.R)
    (hηh_log : |ηh| + 10 ≤ Real.log (refP ν β_i))
    (hKh_cf : 20 / cf ≤ Kh) (hKh_ge1 : 1 ≤ Kh)
    (hbh_gt_1 : 1 ≤ cutPoint Kh (refP ν β_i))
    (haux : (1 / M0c ^ 2 + 100) * (10 ^ 6) * (Cf * Real.exp (cf * |ηh|) + 100) ≤ β_i)
    (hδ0_lo : M0c * (refP ν β_i) ^ (-(1 : ℝ)) ≤ δ0) :
    let a₀ := refA ν β_i
    let P₀ := refP ν β_i
    let B₀ := chartB ρ β_i K₀
    let st : ChartState := ⟨β_i, K₀, h₀, 0, 0⟩
    ∀ x, cutPoint Kh P₀ ≤ x → x ≤ 2 * st.Xi ρ C.R →
      profF ν β_i x ≤
        1 * a₀ * δ0 ^ 2 * P₀ ^ (-(6 : ℝ)) *
          (profEvalE ν β_i x * Real.exp (lawQB ρ B₀ (st.yh ν x)))⁻¹ *
          √(cutPoint Kh P₀ / x) := by
  intro a₀ P₀ B₀ st x hx_lo hx_hi
  have ha5 : 50000 ≤ a₀ := CF.ha
  have ha1 : 1 ≤ a₀ := by linarith only [ha5]
  have ha0 : 0 < a₀ := by linarith only [ha1]
  have hP8 : (10 : ℝ) ^ 8 ≤ P₀ := CF.hPb
  have hP1 : 1 ≤ P₀ := by linarith only [hP8]
  have hP0 : 0 < P₀ := by linarith only [hP1]
  have hB0_pos : 0 < B₀ := by linarith only [hB36]
  have hx1 : 1 ≤ x := hbh_gt_1.trans hx_lo
  have hx0 : 0 ≤ x := by linarith only [hx1]
  have hx_pos : 0 < x := by linarith only [hx1]
  obtain ⟨hWh_exp, hlaw_pos, hyh_all⟩ :=
    hot_yh_lo_and_lawQB hρ CF hhot_th hyh_14 hR_log hB36 hXi_ge_4
  obtain ⟨hyh_hi, hyh_lo⟩ := hyh_all x hx1 hx_hi
  have hE0_pos : 0 < profEvalE ν β_i x * Real.exp (lawQB ρ B₀ (st.yh ν x)) :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hδsq : M0c ^ 2 * P₀ ^ (-(2 : ℝ)) ≤ δ0 ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hδ0_lo 2
    rw [mul_pow] at h1
    change M0c ^ 2 * (P₀ ^ (-(1 : ℝ))) ^ 2 ≤ δ0 ^ 2 at h1
    rw [← Real.rpow_natCast (P₀ ^ (-(1 : ℝ))), ← Real.rpow_mul hP0.le] at h1
    rwa [show (-(1 : ℝ)) * (2 : ℕ) = -(2 : ℝ) by norm_num] at h1
  have hpow_comb2 : P₀ ^ (-(2 : ℝ)) * P₀ ^ (-(6 : ℝ)) = P₀ ^ (-(8 : ℝ)) := by
    rw [← Real.rpow_add hP0]; norm_num
  have htarget : profF ν β_i x * (profEvalE ν β_i x * Real.exp (lawQB ρ B₀ (st.yh ν x))) ≤
      a₀ * δ0 ^ 2 * P₀ ^ (-(6 : ℝ)) * √(cutPoint Kh P₀ / x) := by
    by_cases hx2 : x ≤ 2
    · -- Subcase `x ∈ [bh, 2]`
      have hη_ge_Kh : Kh * Real.log P₀ ≤ etaCoord P₀ x := by
        unfold cutPoint at hx_lo
        unfold etaCoord
        have := (div_le_iff₀ hP0).mp (by linarith only [hx_lo] : (Kh * Real.log P₀ - innerC0) / P₀ ≤ x - 1)
        linarith only [this]
      have hη_ge_ηh : ηh ≤ etaCoord P₀ x := by
        have h1 : Real.log P₀ ≤ Kh * Real.log P₀ := le_mul_of_one_le_left (Real.log_nonneg hP1) hKh_ge1
        linarith only [le_abs_self ηh, hηh_log, h1, hη_ge_Kh]
      have hf_20 : profF ν β_i x ≤ Cf * Real.exp (cf * |ηh|) * P₀ ^ (-(20 : ℝ)) := by
        have h1 := (hPH.2.2.1.1 x hx0 hη_ge_ηh hx2).2
        have h4 : 20 * Real.log P₀ ≤ cf * etaCoord P₀ x := by
          have h5 := mul_le_mul_of_nonneg_left hKh_cf hcf_pos.le
          rw [mul_div_cancel₀ _ hcf_pos.ne'] at h5
          have h6 := mul_le_mul_of_nonneg_right h5 (Real.log_nonneg hP1)
          have h7 := mul_le_mul_of_nonneg_left hη_ge_Kh hcf_pos.le
          nlinarith only [h6, h7]
        have h3 : -(cf * (etaCoord P₀ x - ηh)) ≤ cf * |ηh| + (-(20 : ℝ)) * Real.log P₀ := by
          have h5 := mul_le_mul_of_nonneg_left (le_abs_self ηh) hcf_pos.le
          linarith only [h4, h5]
        refine h1.trans ?_
        rw [Real.rpow_def_of_pos hP0, mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h3])) hCf.le
      have hE0_le : profEvalE ν β_i x * Real.exp (lawQB ρ B₀ (st.yh ν x)) ≤ 2 * Real.exp 6 * P₀ ^ 2 := by
        have hE2 : profEvalE ν β_i x ≤ 2 * P₀ ^ 2 := by
          unfold profEvalE
          have hd := CF.hd0 x; change 0 ≤ refWmax canonK canonK' ν β_i - profW ν β_i x at hd
          exact (Real.exp_le_exp.mpr (by linarith only [hd])).trans CF.hEmax
        rcases le_or_gt 0 (st.yh ν x) with hnn | hneg
        · have hl1 := hlaw_pos _ hnn hyh_hi
          have he16 : Real.exp 1 ≤ Real.exp 6 := Real.exp_le_exp.mpr (by norm_num)
          calc profEvalE ν β_i x * Real.exp (lawQB ρ B₀ (st.yh ν x))
              ≤ (2 * P₀ ^ 2) * Real.exp 1 := mul_le_mul hE2 (Real.exp_le_exp.mpr hl1) (Real.exp_pos _).le (by positivity)
            _ ≤ 2 * Real.exp 6 * P₀ ^ 2 := by nlinarith only [he16, sq_nonneg P₀]
        · have hl := lawQB_le_neg_half hρ hB0_pos hyh_lo hneg.le
          have hcalc : profEvalE ν β_i x * Real.exp (lawQB ρ B₀ (st.yh ν x)) ≤
              √(Real.exp st.Wh) * √(profEvalE ν β_i x) := by
            unfold profEvalE ChartState.yh at hl ⊢
            dsimp only [st] at hl ⊢
            have h1 : Real.exp (profW ν β_i x) * Real.exp (lawQB ρ B₀ (profW ν β_i x - st.Wh)) ≤
                Real.exp (profW ν β_i x) * Real.exp (-(profW ν β_i x - st.Wh) / 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl) (Real.exp_pos _).le
            refine h1.trans (le_of_eq ?_)
            rw [← Real.exp_add, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
            congr 1; ring
          have h1e6 : 1 ≤ Real.exp 6 := Real.one_le_exp (by norm_num)
          have hprod : √(Real.exp st.Wh) * √(profEvalE ν β_i x) ≤
              √(2 * Real.exp 6 * P₀ ^ 2) * √(2 * Real.exp 6 * P₀ ^ 2) :=
            mul_le_mul (Real.sqrt_le_sqrt hWh_exp)
              (Real.sqrt_le_sqrt (hE2.trans (by nlinarith only [h1e6, sq_nonneg P₀])))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          rw [Real.mul_self_sqrt (by positivity)] at hprod
          exact hcalc.trans hprod
      have hsq_bh : 1 / 2 ≤ √(cutPoint Kh P₀ / x) := by
        have h1 : 1 / 2 ≤ cutPoint Kh P₀ / x := by
          rw [le_div_iff₀ hx_pos]; linarith only [hbh_gt_1, hx2]
        calc (1 / 2 : ℝ) ≤ √(1 / 2) := le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (Real.sqrt_nonneg _)
          _ ≤ √(cutPoint Kh P₀ / x) := Real.sqrt_le_sqrt h1
      have hC_sm : (Cf * Real.exp (cf * |ηh|) * (2 * Real.exp 6)) * P₀ ^ (-(10 : ℝ)) ≤ M0c ^ 2 / 2 := by
        have he6 := exp_six_le_1000
        have hP10 : P₀ ^ (-(10 : ℝ)) ≤ P₀⁻¹ := by
          rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
        have hCf_nn : 0 ≤ Cf * Real.exp (cf * |ηh|) := by positivity
        have h1 : Cf * Real.exp (cf * |ηh|) * (2 * Real.exp 6) ≤ M0c ^ 2 / 2 * P₀ := by
          have hβP : β_i ≤ P₀ := CF.hPβ
          have h3 := mul_le_mul_of_nonneg_left haux (sq_nonneg M0c)
          have h4 : 1 ≤ M0c ^ 2 * (1 / M0c ^ 2 + 100) := by
            field_simp [hM0_c0.ne']; nlinarith only [sq_nonneg M0c]
          have h5 : (10 ^ 6 : ℝ) * (Cf * Real.exp (cf * |ηh|) + 100) ≤ M0c ^ 2 * β_i := by
            have h6 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (10 ^ 6 : ℝ) * (Cf * Real.exp (cf * |ηh|) + 100) by positivity)
            nlinarith only [h3, h6]
          have h2 : (Cf * Real.exp (cf * |ηh|) + 100) * (2 * 10 ^ 3) ≤ M0c ^ 2 / 2 * β_i := by
            linarith only [h5, hCf_nn]
          nlinarith only [he6, h2, hβP, hCf_nn, sq_nonneg M0c]
        calc (Cf * Real.exp (cf * |ηh|) * (2 * Real.exp 6)) * P₀ ^ (-(10 : ℝ))
            ≤ (Cf * Real.exp (cf * |ηh|) * (2 * Real.exp 6)) * P₀⁻¹ :=
              mul_le_mul_of_nonneg_left hP10 (by positivity)
          _ ≤ (M0c ^ 2 / 2 * P₀) * P₀⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hP0.le)
          _ = M0c ^ 2 / 2 := by field_simp [hP0.ne']
      have hpow_comb : P₀ ^ (-(20 : ℝ)) * P₀ ^ (2 : ℕ) = P₀ ^ (-(10 : ℝ)) * P₀ ^ (-(8 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hP0, ← Real.rpow_add hP0]; norm_num
      calc profF ν β_i x * (profEvalE ν β_i x * Real.exp (lawQB ρ B₀ (st.yh ν x)))
          ≤ (Cf * Real.exp (cf * |ηh|) * P₀ ^ (-(20 : ℝ))) * (2 * Real.exp 6 * P₀ ^ 2) :=
            mul_le_mul hf_20 hE0_le hE0_pos.le (by positivity)
        _ = (Cf * Real.exp (cf * |ηh|) * (2 * Real.exp 6)) * (P₀ ^ (-(20 : ℝ)) * P₀ ^ (2 : ℕ)) := by ring
        _ = ((Cf * Real.exp (cf * |ηh|) * (2 * Real.exp 6)) * P₀ ^ (-(10 : ℝ))) * P₀ ^ (-(8 : ℝ)) := by
            rw [hpow_comb]; ring
        _ ≤ (M0c ^ 2 / 2) * P₀ ^ (-(8 : ℝ)) := mul_le_mul_of_nonneg_right hC_sm (Real.rpow_nonneg hP0.le _)
        _ = 1 * (M0c ^ 2 * P₀ ^ (-(2 : ℝ))) * P₀ ^ (-(6 : ℝ)) * (1 / 2) := by rw [← hpow_comb2]; ring
        _ ≤ a₀ * δ0 ^ 2 * P₀ ^ (-(6 : ℝ)) * √(cutPoint Kh P₀ / x) := by
            have h1 : 1 * (M0c ^ 2 * P₀ ^ (-(2 : ℝ))) ≤ a₀ * δ0 ^ 2 := mul_le_mul ha1 hδsq (by positivity) ha0.le
            exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hP0.le _))
              hsq_bh (by norm_num) (by positivity)
    · -- Subcase `x > 2`
      have hx2' : 2 ≤ x := le_of_not_ge hx2
      have hE_hi_x : profEvalE ν β_i x ≤ 24 * P₀ ^ 2 / x ^ 2 := by
        have h1 := (hhot_th x hx1).2
        have hE_eq : Real.exp (asmW canonK canonK' β_i ν (mZero canonK canonK' β_i ν) x) = profEvalE ν β_i x := by
          unfold profEvalE profW; rw [abs_of_nonneg hx0]
        have hP_m : Pstar (mZero canonK canonK' β_i ν).2.2.2.1 = P₀ := rfl
        rw [hE_eq, hP_m] at h1
        exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hx0 (by linarith only [hx0]) 2))
      have hE0_x : profEvalE ν β_i x * Real.exp (lawQB ρ B₀ (st.yh ν x)) ≤ 200 * P₀ ^ 2 / x := by
        rcases le_or_gt 0 (st.yh ν x) with hnn | hneg
        · have hl1 := hlaw_pos _ hnn hyh_hi
          have he1 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
          have hx_sq : x ≤ x ^ 2 := by nlinarith only [hx2']
          have h2 : 24 * P₀ ^ 2 / x ^ 2 ≤ 24 * P₀ ^ 2 / x :=
            div_le_div_of_nonneg_left (by positivity) hx_pos hx_sq
          have hdiv_nn : 0 ≤ 24 * P₀ ^ 2 / x := by positivity
          have h1 : 24 * P₀ ^ 2 / x ^ 2 * Real.exp 1 ≤ 200 * P₀ ^ 2 / x := by
            have h3 := mul_le_mul h2 he1 (Real.exp_pos 1).le hdiv_nn
            have h4 : 24 * P₀ ^ 2 / x * 3 = 72 * P₀ ^ 2 / x := by ring
            have h5 : 72 * P₀ ^ 2 / x ≤ 200 * P₀ ^ 2 / x :=
              div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg P₀]) hx_pos.le
            linarith only [h3, h4, h5]
          exact (mul_le_mul hE_hi_x (Real.exp_le_exp.mpr hl1) (Real.exp_pos _).le (by positivity)).trans h1
        · have hl := lawQB_le_neg_half hρ hB0_pos hyh_lo hneg.le
          have hcalc : profEvalE ν β_i x * Real.exp (lawQB ρ B₀ (st.yh ν x)) ≤
              √(Real.exp st.Wh) * √(profEvalE ν β_i x) := by
            unfold profEvalE ChartState.yh at hl ⊢
            dsimp only [st] at hl ⊢
            have h1 : Real.exp (profW ν β_i x) * Real.exp (lawQB ρ B₀ (profW ν β_i x - st.Wh)) ≤
                Real.exp (profW ν β_i x) * Real.exp (-(profW ν β_i x - st.Wh) / 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hl) (Real.exp_pos _).le
            refine h1.trans (le_of_eq ?_)
            rw [← Real.exp_add, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
            congr 1; ring
          have hsqWh : √(Real.exp st.Wh) ≤ 40 * P₀ := by
            refine (Real.sqrt_le_sqrt hWh_exp).trans ?_
            have h1 : 2 * Real.exp 6 ≤ 1600 := by
              have e6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
              have hle6 : Real.exp 6 ≤ (3 : ℝ) ^ 6 := by
                rw [e6]; exact pow_le_pow_left₀ (Real.exp_pos _).le
                  (by linarith only [Real.exp_one_lt_d9]) 6
              linarith only [hle6, show (3 : ℝ) ^ 6 = 729 by norm_num]
            have h2 : 2 * Real.exp 6 * P₀ ^ 2 ≤ (40 * P₀) ^ 2 := by nlinarith only [h1, sq_nonneg P₀]
            exact (Real.sqrt_le_sqrt h2).trans (by rw [Real.sqrt_sq (by positivity)])
          have hsqE : √(profEvalE ν β_i x) ≤ 5 * P₀ / x := by
            refine (Real.sqrt_le_sqrt hE_hi_x).trans ?_
            have h1 : 24 * P₀ ^ 2 / x ^ 2 ≤ (5 * P₀ / x) ^ 2 := by
              rw [div_pow, mul_pow]
              exact div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg P₀]) (sq_nonneg x)
            exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
          calc profEvalE ν β_i x * Real.exp (lawQB ρ B₀ (st.yh ν x))
              ≤ √(Real.exp st.Wh) * √(profEvalE ν β_i x) := hcalc
            _ ≤ (40 * P₀) * (5 * P₀ / x) := mul_le_mul hsqWh hsqE (Real.sqrt_nonneg _) (by positivity)
            _ = 200 * P₀ ^ 2 / x := by ring
      have hf_x : profF ν β_i x ≤ 6 * Real.exp (-(P₀ / 25)) * x ^ (1 / 4 : ℝ) := by
        have h1 := hFA.hotf2 x hx2'
        have hf_eq : asmF canonK canonK' β_i ν (mZero canonK canonK' β_i ν) x = profF ν β_i x := by
          unfold profF; rw [abs_of_nonneg hx0]
        have hP_m : Pstar (mZero canonK canonK' β_i ν).2.2.2.1 = P₀ := rfl
        rw [hf_eq, hP_m] at h1
        have hA_le : hotA β_i (mZero canonK canonK' β_i ν).1 (mZero canonK canonK' β_i ν).2.1 ≤ 6 :=
          hFA.hA.2.trans (div_le_self (by norm_num) (one_le_pow₀ (by linarith only [CF.hβ])))
        have hpow_le : (x / 2) ^ (mMu canonK ν (mZero canonK canonK' β_i ν).2.2.2.1
            (mZero canonK canonK' β_i ν).2.2.1 / (mZero canonK canonK' β_i ν).2.2.2.1) ≤ x ^ (1 / 4 : ℝ) := by
          have hexp_le : mMu canonK ν (mZero canonK canonK' β_i ν).2.2.2.1
              (mZero canonK canonK' β_i ν).2.2.1 / (mZero canonK canonK' β_i ν).2.2.2.1 ≤ 1 / 4 := by
            have ha0' : 0 < (mZero canonK canonK' β_i ν).2.2.2.1 := ha0
            rw [div_le_iff₀ ha0']; linarith only [hFA.hμ.2]
          calc (x / 2) ^ _ ≤ (x / 2) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith only [hx2']) hexp_le
            _ ≤ x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by linarith only [hx2']) (by linarith only [hx2']) (by norm_num)
        refine h1.trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_right hA_le (Real.exp_pos _).le) hpow_le
          (Real.rpow_nonneg (by linarith only [hx2']) _) (by positivity)
      have hx_rat : x ^ (1 / 4 : ℝ) / x ≤ √(cutPoint Kh P₀ / x) := by
        have h1 : √(1 / x) ≤ √(cutPoint Kh P₀ / x) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hbh_gt_1 hx_pos.le)
        have h2 : x ^ (1 / 4 : ℝ) / x = x ^ (-(3 / 4 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hx_pos]; norm_num
        have h3 : √(1 / x) = x ^ (-(1 / 2 : ℝ)) := by
          rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul hx_pos.le]; norm_num
        rw [h2]
        exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans (h3 ▸ h1)
      have hexp_crush : 1200 * P₀ ^ 2 * Real.exp (-(P₀ / 25)) ≤ M0c ^ 2 * P₀ ^ (-(8 : ℝ)) := by
        have hP_aux : (1 / M0c ^ 2 + 100) * (10 ^ 6) * 100 ≤ P₀ := by
          have h1 : 100 ≤ Cf * Real.exp (cf * |ηh|) + 100 := by
            linarith only [show 0 ≤ Cf * Real.exp (cf * |ηh|) by positivity]
          exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (haux.trans CF.hPβ)
        have hP25_16 : (P₀ / 25) ^ 16 / (16 : ℕ).factorial ≤ Real.exp (P₀ / 25) := by
          have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ P₀ / 25 by positivity) 17
          have hterm := Finset.single_le_sum (f := fun k => (P₀ / 25) ^ k / (k.factorial : ℝ))
            (fun k _ => by positivity) (Finset.mem_range.mpr (by omega : 16 < 17))
          exact hterm.trans hsum
        have hinv16 : Real.exp (-(P₀ / 25)) ≤ (16 : ℕ).factorial * (25 : ℝ) ^ 16 / P₀ ^ 16 := by
          rw [Real.exp_neg, le_div_iff₀ (pow_pos hP0 16)]
          have h1 : (P₀ / 25) ^ 16 = P₀ ^ 16 / 25 ^ 16 := div_pow P₀ 25 16
          rw [h1, div_div] at hP25_16
          have hfac0 : 0 < (25 : ℝ) ^ 16 * ((16 : ℕ).factorial : ℝ) := by positivity
          have h3 := (div_le_iff₀ hfac0).mp (by
            calc P₀ ^ 16 * Real.exp (-(P₀ / 25)) / (25 ^ 16 * ↑(Nat.factorial 16))
                = P₀ ^ 16 / (25 ^ 16 * ↑(Nat.factorial 16)) * Real.exp (-(P₀ / 25)) := by ring
              _ ≤ Real.exp (P₀ / 25) * Real.exp (-(P₀ / 25)) :=
                  mul_le_mul_of_nonneg_right hP25_16 (Real.exp_pos _).le
              _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
          rw [Real.exp_neg] at h3
          linarith only [h3]
        have hconst16 : 1200 * ((16 : ℕ).factorial : ℝ) * (25 : ℝ) ^ 16 ≤ M0c ^ 2 * P₀ ^ 6 := by
          have hnum : (1200 : ℝ) * ((16 : ℕ).factorial : ℝ) * (25 : ℝ) ^ 16 ≤ ((10 : ℝ) ^ 8) ^ 5 := by
            norm_num [Nat.factorial]
          have hP5 : ((10 : ℝ) ^ 8) ^ 5 ≤ P₀ ^ 5 := pow_le_pow_left₀ (by positivity) hP8 5
          have hM_P : 1 ≤ M0c ^ 2 * P₀ := by
            have h1 := mul_le_mul_of_nonneg_left hP_aux (sq_nonneg M0c)
            have h2 : 1 ≤ M0c ^ 2 * (1 / M0c ^ 2 + 100) := by
              field_simp [hM0_c0.ne']; nlinarith only [sq_nonneg M0c]
            nlinarith only [h1, h2]
          have hP6 : P₀ ^ 5 * (M0c ^ 2 * P₀) = M0c ^ 2 * P₀ ^ 6 := by ring
          calc (1200 : ℝ) * ((16 : ℕ).factorial : ℝ) * (25 : ℝ) ^ 16
              ≤ P₀ ^ 5 := hnum.trans hP5
            _ ≤ P₀ ^ 5 * (M0c ^ 2 * P₀) := le_mul_of_one_le_right (by positivity) hM_P
            _ = M0c ^ 2 * P₀ ^ 6 := hP6
        calc 1200 * P₀ ^ 2 * Real.exp (-(P₀ / 25))
            ≤ 1200 * P₀ ^ 2 * ((16 : ℕ).factorial * (25 : ℝ) ^ 16 / P₀ ^ 16) :=
              mul_le_mul_of_nonneg_left hinv16 (by positivity)
          _ = (1200 * ((16 : ℕ).factorial : ℝ) * (25 : ℝ) ^ 16) / P₀ ^ 14 := by field_simp [hP0.ne']
          _ ≤ (M0c ^ 2 * P₀ ^ 6) / P₀ ^ 14 := div_le_div_of_nonneg_right hconst16 (pow_nonneg hP0.le 14)
          _ = M0c ^ 2 * P₀ ^ (-(8 : ℝ)) := by
              rw [Real.rpow_neg hP0.le, show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast]
              field_simp [hP0.ne']
      calc profF ν β_i x * (profEvalE ν β_i x * Real.exp (lawQB ρ B₀ (st.yh ν x)))
          ≤ (6 * Real.exp (-(P₀ / 25)) * x ^ (1 / 4 : ℝ)) * (200 * P₀ ^ 2 / x) :=
            mul_le_mul hf_x hE0_x hE0_pos.le (by positivity)
        _ = (1200 * P₀ ^ 2 * Real.exp (-(P₀ / 25))) * (x ^ (1 / 4 : ℝ) / x) := by ring
        _ ≤ (M0c ^ 2 * P₀ ^ (-(8 : ℝ))) * √(cutPoint Kh P₀ / x) :=
            mul_le_mul hexp_crush hx_rat (by positivity) (by positivity)
        _ = (1 * (M0c ^ 2 * P₀ ^ (-(2 : ℝ)))) * P₀ ^ (-(6 : ℝ)) * √(cutPoint Kh P₀ / x) := by
            rw [← hpow_comb2]; ring
        _ ≤ a₀ * δ0 ^ 2 * P₀ ^ (-(6 : ℝ)) * √(cutPoint Kh P₀ / x) := by
            have h1 : 1 * (M0c ^ 2 * P₀ ^ (-(2 : ℝ))) ≤ a₀ * δ0 ^ 2 := mul_le_mul ha1 hδsq (by positivity) ha0.le
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hP0.le _)) (Real.sqrt_nonneg _)
  rw [one_mul, ← div_eq_mul_inv]
  calc profF ν β_i x
      = profF ν β_i x * (profEvalE ν β_i x * Real.exp (lawQB ρ B₀ (st.yh ν x))) *
          (profEvalE ν β_i x * Real.exp (lawQB ρ B₀ (st.yh ν x)))⁻¹ :=
        (mul_inv_cancel_right₀ hE0_pos.ne' (profF ν β_i x)).symm
    _ ≤ (a₀ * δ0 ^ 2 * P₀ ^ (-(6 : ℝ)) * √(cutPoint Kh P₀ / x)) *
          (profEvalE ν β_i x * Real.exp (lawQB ρ B₀ (st.yh ν x)))⁻¹ :=
        mul_le_mul_of_nonneg_right htarget (inv_nonneg.mpr hE0_pos.le)
    _ = a₀ * δ0 ^ 2 * P₀ ^ (-(6 : ℝ)) / (profEvalE ν β_i x * Real.exp (lawQB ρ B₀ (st.yh ν x))) *
          √(cutPoint Kh P₀ / x) := by ring

/-- Gaussian weight integrability and upper bound on `(0, ∞)` for `a ≥ 1`. -/
private lemma integrableOn_gw_Ioi_le3 {a : ℝ} (ha : 1 ≤ a) :
    IntegrableOn (gw a) (Ioi 0) volume ∧ ∫ x in Ioi (0 : ℝ), gw a x ≤ 3 := by
  have hgw_eq : gw a = fun x => Real.exp (-(a / 2) * x ^ 2) := by
    funext x; unfold gw; congr 1; ring
  have hgw_int : IntegrableOn (gw a) (Ioi 0) volume := by
    rw [hgw_eq]
    exact (integrable_exp_neg_mul_sq (by linarith only [ha] : 0 < a / 2)).integrableOn
  refine ⟨hgw_int, ?_⟩
  have h1 : IntegrableOn (fun x => Real.exp (-(1 / 2) * x ^ 2)) (Ioi 0) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
  have hmono : ∫ x in Ioi (0 : ℝ), gw a x ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-(1 / 2) * x ^ 2) :=
    setIntegral_mono_on hgw_int h1 measurableSet_Ioi fun x _ => by
      unfold gw; exact Real.exp_le_exp.mpr (by nlinarith only [ha, sq_nonneg x])
  have hle_all : ∫ x in Ioi (0 : ℝ), Real.exp (-(1 / 2) * x ^ 2) ≤ ∫ x : ℝ, Real.exp (-(1 / 2) * x ^ 2) :=
    setIntegral_le_integral (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))
      (Eventually.of_forall fun x => (Real.exp_pos _).le)
  have hg := integral_gaussian (1 / 2 : ℝ)
  have hsq : √(Real.pi / (1 / 2 : ℝ)) ≤ 3 := by
    have h1' : Real.pi / (1 / 2 : ℝ) ≤ 9 := by linarith only [Real.pi_lt_four]
    exact (Real.sqrt_le_sqrt h1').trans (by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  exact hmono.trans (hle_all.trans (hg ▸ hsq))

set_option maxHeartbeats 800000 in
/-- Weighted `L²(gw)` bound `xNorm a₀ (√E * f) ≤ N_ef.eval a₀` on `(0, ∞)`. -/
private lemma profSqrtEF_xNorm_bound {ν β_i Cf cf ηh ch : ℝ} {C : CutsData} {Np : PosPoly}
    (hν0 : 0 < ν) (hCf : 0 < Cf) (hcf_pos : 0 < cf)
    (CF : ColdFacts canonK canonK' ν 10 β_i)
    (hPH : ProfileHypH1_H9 ν β_i C Np ch Cf cf ηh)
    (hFA : AsmFacts canonK canonK' β_i ν (mZero canonK canonK' β_i ν))
    (hhot_th : ∀ x ≥ 1,
      Pstar (mZero canonK canonK' β_i ν).2.2.2.1 ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤
        Real.exp (asmW canonK canonK' β_i ν (mZero canonK canonK' β_i ν) x) ∧
      Real.exp (asmW canonK canonK' β_i ν (mZero canonK canonK' β_i ν) x) ≤
        24 * Pstar (mZero canonK canonK' β_i ν).2.2.2.1 ^ 2 / (1 + x) ^ 2)
    (hSP : SteadyProfile (famA canonK canonK' ν β_i) (famMu canonK canonK' ν β_i) ν
      (asmF canonK canonK' β_i ν (mZero canonK canonK' β_i ν))
      (asmF' canonK canonK' β_i ν (mZero canonK canonK' β_i ν))
      (asmW canonK canonK' β_i ν (mZero canonK canonK' β_i ν))
      (asmW' canonK canonK' β_i ν (mZero canonK canonK' β_i ν)))
    (hFpos : ∀ x ≥ 0, 0 < profF ν β_i x)
    (hηh_log : |ηh| + 10 ≤ Real.log (refP ν β_i))
    (hCf_P : Cf * Real.exp (cf * |ηh|) ≤ refP ν β_i)
    (hpk_bd : (Np.mul ((PosPoly.linear 1 (C.K + 1) one_pos (by linarith only [C.hK_ge_Kf, C.hKf])).pow Np.deg)).eval
      (refA ν β_i) * β_i ^ (-(1 : ℝ)) ≤ 1 / 4)
    (hxc_gt0 : 0 < cutPoint (-C.K) (refP ν β_i))
    (hxef_le2 : cutPoint (max C.K (10 / cf + 2)) (refP ν β_i) ≤ 2)
    (hgw_xc : ∀ x ≥ cutPoint (-C.K) (refP ν β_i), gw (refA ν β_i) x ≤ 2 * Np.eval (refA ν β_i) / refP ν β_i) :
    let a₀ := refA ν β_i
    let K_ef : ℝ := max C.K (10 / cf + 2)
    let N_ef : PosPoly := ((PosPoly.linear 10 (2 * (K_ef + 10)) (by norm_num)
      (by linarith only [le_max_right C.K (10 / cf + 2), show 0 < 10 / cf by positivity])).mul
      (Np.add (PosPoly.const (Cf + 10) (by positivity)))).pow 2
    xNorm a₀ (fun x => √(profEvalE ν β_i x) * profF ν β_i x) ≤ N_ef.eval a₀ := by
  intro a₀ K_ef N_ef
  set P₀ := refP ν β_i
  set xc := cutPoint (-C.K) P₀
  set xef := cutPoint K_ef P₀
  have ha5 : 50000 ≤ a₀ := CF.ha
  have ha1 : 1 ≤ a₀ := by linarith only [ha5]
  have ha0 : 0 < a₀ := by linarith only [ha1]
  have hP8 : (10 : ℝ) ^ 8 ≤ P₀ := CF.hPb
  have hP1 : 1 ≤ P₀ := by linarith only [hP8]
  have hP0 : 0 < P₀ := by linarith only [hP1]
  have hβpos : 0 < β_i := by linarith only [CF.hβ]
  have hNp_nn : 0 ≤ Np.eval a₀ := Np.eval_nonneg ha0.le
  have hNef_nn : 0 ≤ N_ef.eval a₀ := N_ef.eval_nonneg ha0.le
  have hKef_pos : 0 < K_ef := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hK10 : 10 ≤ C.K := by
    linarith only [C.hH, C.hKin_gt_prof, C.hM_gt_Kin, C.hK_ge_M, abs_nonneg innerC0]
  have hxc_le_xef : xc ≤ xef := cutPoint_mono hP1 (by linarith only [hK10, hKef_pos])
  let g_ef : ℝ → ℝ := fun x => (√(profEvalE ν β_i x) * profF ν β_i x) ^ 2 * gw a₀ x
  obtain ⟨hgw_int, hgw_le3⟩ := integrableOn_gw_Ioi_le3 ha1
  have hg_c : Continuous g_ef := by
    have hf_ev : evenExt (asmF canonK canonK' β_i ν (mZero canonK canonK' β_i ν)) = profF ν β_i := rfl
    have hw_ev : evenExt (asmW canonK canonK' β_i ν (mZero canonK canonK' β_i ν)) = profW ν β_i := rfl
    have hf_c : Continuous (profF ν β_i) :=
      hf_ev ▸ continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).1.continuousAt
    have hw_c : Continuous (profW ν β_i) :=
      hw_ev ▸ continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.1.continuousAt
    have hgw_c : Continuous (gw a₀) := by
      unfold gw
      exact Real.continuous_exp.comp (((continuous_const.mul (continuous_pow 2)).neg).div_const 2)
    exact (((Real.continuous_sqrt.comp (Real.continuous_exp.comp hw_c)).mul hf_c).pow 2).mul hgw_c
  have hpiece1 : ∀ x ∈ Ioc 0 xc, g_ef x ≤ gw a₀ x := fun x hx => by
    dsimp only [g_ef]
    have hE_nn : 0 ≤ profEvalE ν β_i x := (Real.exp_pos _).le
    rw [mul_pow, Real.sq_sqrt hE_nn]
    have hE4 := hPH.2.2.2.1 x ⟨hx.1.le, hx.2⟩
    have hf4 := (hPH.1.2.2.2.2 x ⟨hx.1.le, hx.2⟩).2.1.trans (hPH.1.2.2.2.2 x ⟨hx.1.le, hx.2⟩).2.2
    have hf0 := (hPH.1.2.2.2.2 x ⟨hx.1.le, hx.2⟩).1
    have hCf_le_P : Cf ≤ P₀ :=
      (le_mul_of_one_le_right hCf.le (Real.one_le_exp (by positivity))).trans hCf_P
    have hCfP : Cf * Real.exp (-(C.K * Real.log P₀)) ≤ P₀ ^ (-(4 : ℝ)) := by
      have h1 : Real.exp (-(C.K * Real.log P₀)) = P₀ ^ (-C.K) := by
        rw [Real.rpow_def_of_pos hP0]; congr 1; ring
      rw [h1]
      calc Cf * P₀ ^ (-C.K) ≤ P₀ * P₀ ^ (-(10 : ℝ)) :=
            mul_le_mul hCf_le_P (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hK10]))
              (Real.rpow_nonneg hP0.le _) hP0.le
        _ = P₀ ^ (1 : ℝ) * P₀ ^ (-(10 : ℝ)) := by rw [Real.rpow_one]
        _ = P₀ ^ (-(9 : ℝ)) := by rw [← Real.rpow_add hP0]; norm_num
        _ ≤ P₀ ^ (-(4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
    have hprod : profEvalE ν β_i x * profF ν β_i x ^ 2 ≤ 1 := by
      have h1 : profEvalE ν β_i x ≤ P₀ ^ (-(2 : ℝ)) := by
        calc profEvalE ν β_i x ≤ Cf * P₀ ^ 2 * Real.exp (-(C.K * Real.log P₀)) := hE4
          _ = P₀ ^ 2 * (Cf * Real.exp (-(C.K * Real.log P₀))) := by ring
          _ ≤ P₀ ^ 2 * P₀ ^ (-(4 : ℝ)) := mul_le_mul_of_nonneg_left hCfP (sq_nonneg P₀)
          _ = P₀ ^ (-(2 : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_add hP0]; norm_num
      have h2 : profF ν β_i x ^ 2 ≤ P₀ ^ 2 := pow_le_pow_left₀ hf0.le hf4 2
      calc profEvalE ν β_i x * profF ν β_i x ^ 2
          ≤ P₀ ^ (-(2 : ℝ)) * P₀ ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (Real.rpow_nonneg hP0.le _)
        _ = 1 := by rw [← Real.rpow_natCast, ← Real.rpow_add hP0]; norm_num
    exact mul_le_of_le_one_left (gw_pos a₀ x).le hprod
  have hpiece3 : ∀ x ∈ Ioc xef 2, g_ef x ≤ gw a₀ x := fun x hx => by
    dsimp only [g_ef]
    have hE_nn : 0 ≤ profEvalE ν β_i x := (Real.exp_pos _).le
    rw [mul_pow, Real.sq_sqrt hE_nn]
    have hx0' : 0 ≤ x := le_trans hxc_gt0.le (hxc_le_xef.trans hx.1.le)
    have hη_ge : K_ef * Real.log P₀ ≤ etaCoord P₀ x := by
      have h1 := hx.1; unfold xef cutPoint at h1; unfold etaCoord
      have := (div_lt_iff₀ hP0).mp (by linarith only [h1] : (K_ef * Real.log P₀ - innerC0) / P₀ < x - 1)
      linarith only [this]
    have hKef1 : 1 ≤ K_ef := le_trans (by linarith only [hK10]) (le_max_left _ _)
    have hη_ge_ηh : ηh ≤ etaCoord P₀ x := by
      have h1 : Real.log P₀ ≤ K_ef * Real.log P₀ := le_mul_of_one_le_left (Real.log_nonneg hP1) hKef1
      linarith only [le_abs_self ηh, hηh_log, h1, hη_ge]
    have hf_10 : profF ν β_i x ≤ Cf * Real.exp (cf * |ηh|) * P₀ ^ (-(10 : ℝ)) := by
      have h1 := (hPH.2.2.1.1 x hx0' hη_ge_ηh hx.2).2
      have h2 : 10 / cf ≤ K_ef := le_trans (by linarith only [hcf_pos]) (le_max_right _ _)
      have h3 : 10 * Real.log P₀ ≤ cf * etaCoord P₀ x := by
        have h5 := mul_le_mul_of_nonneg_left h2 hcf_pos.le
        rw [mul_div_cancel₀ _ hcf_pos.ne'] at h5
        have h6 := mul_le_mul_of_nonneg_right h5 (Real.log_nonneg hP1)
        have h7 := mul_le_mul_of_nonneg_left hη_ge hcf_pos.le
        nlinarith only [h6, h7]
      have h4 : -(cf * (etaCoord P₀ x - ηh)) ≤ cf * |ηh| + -(10 : ℝ) * Real.log P₀ := by
        have h5 := mul_le_mul_of_nonneg_left (le_abs_self ηh) hcf_pos.le
        linarith only [h3, h5]
      refine h1.trans ?_
      rw [Real.rpow_def_of_pos hP0, mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h4])) hCf.le
    have hE2 : profEvalE ν β_i x ≤ 2 * P₀ ^ 2 := by
      unfold profEvalE
      have hd := CF.hd0 x; change 0 ≤ refWmax canonK canonK' ν β_i - profW ν β_i x at hd
      exact (Real.exp_le_exp.mpr (by linarith only [hd])).trans CF.hEmax
    have hf_le_P9 : profF ν β_i x ≤ P₀ ^ (-(9 : ℝ)) := by
      refine hf_10.trans ?_
      calc Cf * Real.exp (cf * |ηh|) * P₀ ^ (-(10 : ℝ))
          ≤ P₀ * P₀ ^ (-(10 : ℝ)) := mul_le_mul_of_nonneg_right hCf_P (Real.rpow_nonneg hP0.le _)
        _ = P₀ ^ (1 : ℝ) * P₀ ^ (-(10 : ℝ)) := by rw [Real.rpow_one]
        _ = P₀ ^ (-(9 : ℝ)) := by rw [← Real.rpow_add hP0]; norm_num
    have hf0 : 0 ≤ profF ν β_i x := (hFpos x hx0').le
    have hprod : profEvalE ν β_i x * profF ν β_i x ^ 2 ≤ 1 := by
      have hsq : profF ν β_i x ^ 2 ≤ P₀ ^ (-(18 : ℝ)) := by
        have h1 := pow_le_pow_left₀ hf0 hf_le_P9 2
        rw [← Real.rpow_natCast (P₀ ^ (-(9 : ℝ))), ← Real.rpow_mul hP0.le] at h1
        rwa [show (-(9 : ℝ)) * (2 : ℕ) = -(18 : ℝ) by norm_num] at h1
      calc profEvalE ν β_i x * profF ν β_i x ^ 2
          ≤ (2 * P₀ ^ 2) * P₀ ^ (-(18 : ℝ)) := mul_le_mul hE2 hsq (sq_nonneg _) (by positivity)
        _ = 2 * P₀ ^ (-(16 : ℝ)) := by rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hP0]; norm_num
        _ ≤ 2 * P₀ ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)) two_pos.le
        _ ≤ 1 := by rw [Real.rpow_neg_one, mul_inv_le_iff₀ hP0]; linarith only [hP8]
    exact mul_le_of_le_one_left (gw_pos a₀ x).le hprod
  have hpiece4 : ∀ x ∈ Ioi (2 : ℝ), g_ef x ≤ gw a₀ x := fun x hx => by
    dsimp only [g_ef]
    have hE_nn : 0 ≤ profEvalE ν β_i x := (Real.exp_pos _).le
    rw [mul_pow, Real.sq_sqrt hE_nn]
    have hx2' : 2 ≤ x := le_of_lt hx
    have hx0' : 0 ≤ x := by linarith only [hx2']
    have hf0 : 0 ≤ profF ν β_i x := (hFpos x hx0').le
    have hE_hi_x : profEvalE ν β_i x ≤ 24 * P₀ ^ 2 / x ^ 2 := by
      have h1 := (hhot_th x (by linarith only [hx2'])).2
      have hE_eq : Real.exp (asmW canonK canonK' β_i ν (mZero canonK canonK' β_i ν) x) = profEvalE ν β_i x := by
        unfold profEvalE profW; rw [abs_of_nonneg hx0']
      have hP_m : Pstar (mZero canonK canonK' β_i ν).2.2.2.1 = P₀ := rfl
      rw [hE_eq, hP_m] at h1
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hx0' (by linarith only [hx0']) 2))
    have hf_x : profF ν β_i x ≤ 6 * Real.exp (-(P₀ / 25)) * x ^ (1 / 4 : ℝ) := by
      have h1 := hFA.hotf2 x hx2'
      have hf_eq : asmF canonK canonK' β_i ν (mZero canonK canonK' β_i ν) x = profF ν β_i x := by
        unfold profF; rw [abs_of_nonneg hx0']
      have hP_m : Pstar (mZero canonK canonK' β_i ν).2.2.2.1 = P₀ := rfl
      rw [hf_eq, hP_m] at h1
      have hA_le : hotA β_i (mZero canonK canonK' β_i ν).1 (mZero canonK canonK' β_i ν).2.1 ≤ 6 :=
        hFA.hA.2.trans (div_le_self (by norm_num) (one_le_pow₀ (by linarith only [CF.hβ])))
      have hpow_le : (x / 2) ^ (mMu canonK ν (mZero canonK canonK' β_i ν).2.2.2.1
          (mZero canonK canonK' β_i ν).2.2.1 / (mZero canonK canonK' β_i ν).2.2.2.1) ≤ x ^ (1 / 4 : ℝ) := by
        have hexp_le : mMu canonK ν (mZero canonK canonK' β_i ν).2.2.2.1
            (mZero canonK canonK' β_i ν).2.2.1 / (mZero canonK canonK' β_i ν).2.2.2.1 ≤ 1 / 4 := by
          have ha0' : 0 < (mZero canonK canonK' β_i ν).2.2.2.1 := ha0
          rw [div_le_iff₀ ha0']; linarith only [hFA.hμ.2]
        calc (x / 2) ^ _ ≤ (x / 2) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hx2']) hexp_le
          _ ≤ x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by linarith only [hx2']) (by linarith only [hx2']) (by norm_num)
      refine h1.trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_right hA_le (Real.exp_pos _).le) hpow_le
        (Real.rpow_nonneg (by linarith only [hx2']) _) (by positivity)
    have hEf_prod : profEvalE ν β_i x * profF ν β_i x ^ 2 ≤ 1 := by
      have hfsq : profF ν β_i x ^ 2 ≤ 36 * Real.exp (-(P₀ / 25)) * x ^ 2 := by
        have h1 := pow_le_pow_left₀ hf0 hf_x 2
        have h2 : (6 * Real.exp (-(P₀ / 25)) * x ^ (1 / 4 : ℝ)) ^ 2 =
            36 * Real.exp (-(P₀ / 25)) * Real.exp (-(P₀ / 25)) * (x ^ (1 / 4 : ℝ)) ^ 2 := by ring
        rw [h2] at h1
        have he1 : Real.exp (-(P₀ / 25)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hP0])
        have hxpow : (x ^ (1 / 4 : ℝ)) ^ 2 ≤ x ^ 2 := by
          have : x ^ (1 / 4 : ℝ) ≤ x := by
            simpa only [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hx2'] : (1 : ℝ) ≤ x) (by norm_num : (1 / 4 : ℝ) ≤ 1)
          exact pow_le_pow_left₀ (Real.rpow_nonneg hx0' _) this 2
        have h3 : 36 * Real.exp (-(P₀ / 25)) * Real.exp (-(P₀ / 25)) * (x ^ (1 / 4 : ℝ)) ^ 2 ≤
            36 * Real.exp (-(P₀ / 25)) * 1 * x ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left he1 (by positivity)) hxpow (sq_nonneg _) (by positivity)
        linarith only [h1, h3]
      have hmul : profEvalE ν β_i x * profF ν β_i x ^ 2 ≤ 864 * P₀ ^ 2 * Real.exp (-(P₀ / 25)) := by
        have h1 := mul_le_mul hE_hi_x hfsq (sq_nonneg _) (by positivity)
        have hcan : 24 * P₀ ^ 2 / x ^ 2 * (36 * Real.exp (-(P₀ / 25)) * x ^ 2) =
            864 * P₀ ^ 2 * Real.exp (-(P₀ / 25)) := by
          field_simp [(by positivity : x ^ 2 ≠ 0)]; ring
        linarith only [h1, hcan]
      have hP3 : 864 * P₀ ^ 2 ≤ Real.exp (P₀ / 25) := by
        have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ P₀ / 25 by positivity) 4
        have hterm := Finset.single_le_sum (f := fun k => (P₀ / 25) ^ k / (k.factorial : ℝ))
          (fun k _ => by positivity) (Finset.mem_range.mpr (by omega : 3 < 4))
        have h3 : (P₀ / 25) ^ 3 / ((3 : ℕ).factorial : ℝ) ≤ Real.exp (P₀ / 25) := hterm.trans hsum
        have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
        rw [hfac] at h3
        have hcmp : 864 * P₀ ^ 2 ≤ (P₀ / 25) ^ 3 / 6 := by
          have : (P₀ / 25) ^ 3 / 6 = P₀ ^ 2 * (P₀ / 93750) := by ring
          rw [this]
          have hge : (864 : ℝ) ≤ P₀ / 93750 := by linarith only [hP8]
          nlinarith only [hge, sq_nonneg P₀]
        exact hcmp.trans h3
      have hfin : 864 * P₀ ^ 2 * Real.exp (-(P₀ / 25)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hP3 (Real.exp_pos (-(P₀ / 25))).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      exact hmul.trans hfin
    exact mul_le_of_le_one_left (gw_pos a₀ x).le hEf_prod
  have hpiece2 : ∫ x in Ioc xc xef, g_ef x ≤ (N_ef.eval a₀) ^ 2 / 2 := by
    have hM2 : ∀ x ∈ Ioc xc xef, g_ef x ≤ 4 * Np.eval a₀ * P₀ * ((Cf + 2) + K_ef * a₀) ^ 2 := by
      intro x hx
      dsimp only [g_ef]
      have hE_nn : 0 ≤ profEvalE ν β_i x := (Real.exp_pos _).le
      rw [mul_pow, Real.sq_sqrt hE_nn]
      have hx0' : 0 ≤ x := hxc_gt0.le.trans hx.1.le
      have hE2 : profEvalE ν β_i x ≤ 2 * P₀ ^ 2 := by
        unfold profEvalE; have hd := CF.hd0 x; change 0 ≤ refWmax canonK canonK' ν β_i - profW ν β_i x at hd
        exact (Real.exp_le_exp.mpr (by linarith only [hd])).trans CF.hEmax
      have hgw2 : gw a₀ x ≤ 2 * Np.eval a₀ / P₀ := hgw_xc x hx.1.le
      have hf0' : 0 ≤ profF ν β_i x := (hFpos x hx0').le
      have hf_bd : profF ν β_i x ≤ (Cf + 2) + K_ef * a₀ := by
        by_cases hxZ : x ≤ cutPoint C.K P₀
        · have hη_le : |etaCoord P₀ x| ≤ C.K * Real.log P₀ := by
            rw [abs_le]; constructor
            · have h1 := hx.1; unfold xc cutPoint at h1; unfold etaCoord
              have := (div_lt_iff₀ hP0).mp (by linarith only [h1] : (-C.K * Real.log P₀ - innerC0) / P₀ < x - 1)
              linarith only [this]
            · unfold cutPoint at hxZ; unfold etaCoord
              have := (le_div_iff₀ hP0).mp (by linarith only [hxZ] : x - 1 ≤ (C.K * Real.log P₀ - innerC0) / P₀)
              linarith only [this]
          have h2 := (abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hPH.2.1 x hx0' hη_le))).2
          have hth := innerTheta_le_one_add_abs (etaCoord P₀ x)
          have hlogP_a : Real.log P₀ ≤ a₀ := CF.hlogP
          have hNp_err : Np.eval a₀ * P₀⁻¹ * (1 + |etaCoord P₀ x|) ^ Np.deg ≤ 1 / 4 := by
            have h1 : 1 + |etaCoord P₀ x| ≤ 1 + (C.K + 1) * a₀ := by
              nlinarith only [hη_le, hlogP_a, hK10, ha0]
            have h2' : Np.eval a₀ * (1 + |etaCoord P₀ x|) ^ Np.deg ≤
                (Np.mul ((PosPoly.linear 1 (C.K + 1) one_pos (by linarith only [hK10])).pow Np.deg)).eval a₀ := by
              rw [PosPoly.eval_mul, PosPoly.eval_pow, PosPoly.eval_linear]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 _) hNp_nn
            rw [show Np.eval a₀ * P₀⁻¹ * (1 + |etaCoord P₀ x|) ^ Np.deg =
                (Np.eval a₀ * (1 + |etaCoord P₀ x|) ^ Np.deg) * P₀⁻¹ by ring]
            refine (mul_le_mul h2' (inv_anti₀ hβpos CF.hPβ) (inv_nonneg.mpr hP0.le)
              (PosPoly.eval_nonneg _ ha0.le)).trans ?_
            rwa [← Real.rpow_neg_one]
          have hK_le : C.K ≤ K_ef := le_max_left _ _
          nlinarith only [h2, hth, hNp_err, hη_le, hlogP_a, Real.log_nonneg hP1, hCf, hK_le, hK10]
        · have hη_ge_ηh : ηh ≤ etaCoord P₀ x := by
            have h1 : cutPoint C.K P₀ ≤ x := le_of_not_ge hxZ
            have h2 : C.K * Real.log P₀ ≤ etaCoord P₀ x := by
              unfold cutPoint at h1; unfold etaCoord
              have := (div_le_iff₀ hP0).mp (by linarith only [h1] : (C.K * Real.log P₀ - innerC0) / P₀ ≤ x - 1)
              linarith only [this]
            have h3 : Real.log P₀ ≤ C.K * Real.log P₀ :=
              le_mul_of_one_le_left (Real.log_nonneg hP1) (by linarith only [hK10])
            linarith only [le_abs_self ηh, hηh_log, h3, h2]
          have h1 := (hPH.2.2.1.1 x hx0' hη_ge_ηh (hx.2.trans hxef_le2)).2
          have h2 : Real.exp (-(cf * (etaCoord P₀ x - ηh))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith only [hcf_pos, hη_ge_ηh])
          nlinarith only [h1, h2, hCf, hKef_pos, ha0]
      have hprod : profEvalE ν β_i x * profF ν β_i x ^ 2 * gw a₀ x ≤
          (2 * P₀ ^ 2) * ((Cf + 2) + K_ef * a₀) ^ 2 * (2 * Np.eval a₀ / P₀) :=
        mul_le_mul (mul_le_mul hE2 (pow_le_pow_left₀ hf0' hf_bd 2) (sq_nonneg _) (by positivity))
          hgw2 (gw_pos a₀ x).le (by positivity)
      refine hprod.trans (le_of_eq ?_)
      field_simp [hP0.ne']; ring
    have hint2 : IntegrableOn g_ef (Ioc xc xef) volume :=
      (hg_c.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hle_int := setIntegral_mono_on hint2 (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc hM2
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxc_le_xef), smul_eq_mul] at hle_int
    have hlen : xef - xc ≤ 2 * K_ef * a₀ / P₀ := by
      unfold xef xc cutPoint
      have hK_le : C.K ≤ K_ef := le_max_left _ _
      have hlogP_a : Real.log P₀ ≤ a₀ := CF.hlogP
      have heq : (1 + (K_ef * Real.log P₀ - innerC0) / P₀) - (1 + (-C.K * Real.log P₀ - innerC0) / P₀) =
          (K_ef + C.K) * Real.log P₀ / P₀ := by field_simp [hP0.ne']; ring
      rw [heq]
      exact div_le_div_of_nonneg_right
        (by nlinarith only [hlogP_a, Real.log_nonneg hP1, hK_le, hKef_pos]) hP0.le
    refine hle_int.trans ?_
    have h1 : (xef - xc) * (4 * Np.eval a₀ * P₀ * ((Cf + 2) + K_ef * a₀) ^ 2) ≤
        (2 * K_ef * a₀ / P₀) * (4 * Np.eval a₀ * P₀ * ((Cf + 2) + K_ef * a₀) ^ 2) :=
      mul_le_mul_of_nonneg_right hlen (by positivity)
    have h2 : (2 * K_ef * a₀ / P₀) * (4 * Np.eval a₀ * P₀ * ((Cf + 2) + K_ef * a₀) ^ 2) =
        8 * K_ef * a₀ * Np.eval a₀ * ((Cf + 2) + K_ef * a₀) ^ 2 := by field_simp [hP0.ne']; ring
    rw [h2] at h1
    have hNef_eq : N_ef.eval a₀ = ((10 + 2 * (K_ef + 10) * a₀) * (Np.eval a₀ + (Cf + 10))) ^ 2 := by
      dsimp only [N_ef]; rw [PosPoly.eval_pow, PosPoly.eval_mul, PosPoly.eval_linear,
        PosPoly.eval_add, PosPoly.eval_const]
    refine h1.trans ?_
    rw [hNef_eq]
    set A_ef := 10 + 2 * (K_ef + 10) * a₀
    set B_ef := Np.eval a₀ + (Cf + 10)
    have hA_def : A_ef = 10 + 2 * (K_ef + 10) * a₀ := rfl
    have hB_def : B_ef = Np.eval a₀ + (Cf + 10) := rfl
    have hA10 : 10 ≤ A_ef := by nlinarith only [hA_def, hKef_pos, ha0]
    have hB10 : 10 ≤ B_ef := by linarith only [hB_def, hNp_nn, hCf]
    have hA_ge : 2 * K_ef * a₀ ≤ A_ef := by nlinarith only [hA_def, ha0]
    have hcf_le : (Cf + 2) + K_ef * a₀ ≤ A_ef * B_ef := by
      have hcB : Cf + 2 ≤ B_ef := by linarith only [hB_def, hNp_nn]
      have hkA : K_ef * a₀ ≤ A_ef := by nlinarith only [hA_def, hKef_pos, ha0]
      nlinarith only [hcB, hkA, hA10, hB10]
    have hA4 : 8 * K_ef * a₀ * Np.eval a₀ ≤ 4 * A_ef * B_ef := by
      have hNpB : Np.eval a₀ ≤ B_ef := by linarith only [hB_def, hCf]
      have hm := mul_le_mul hA_ge hNpB hNp_nn (by linarith only [hA10])
      linarith only [hm]
    have hAB_ge : 100 ≤ A_ef * B_ef := by nlinarith only [hA10, hB10]
    have hsq1 : ((Cf + 2) + K_ef * a₀) ^ 2 ≤ (A_ef * B_ef) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcf_le 2
    have h1' : 4 * A_ef * B_ef * ((Cf + 2) + K_ef * a₀) ^ 2 ≤ 4 * (A_ef * B_ef) ^ 3 := by
      have := mul_le_mul_of_nonneg_left hsq1 (show 0 ≤ 4 * A_ef * B_ef by positivity)
      linarith only [this, show 4 * A_ef * B_ef * (A_ef * B_ef) ^ 2 = 4 * (A_ef * B_ef) ^ 3 by ring]
    have hcube : 4 * (A_ef * B_ef) ^ 3 ≤ ((A_ef * B_ef) ^ 2) ^ 2 / 2 := by
      have heq : ((A_ef * B_ef) ^ 2) ^ 2 / 2 = (A_ef * B_ef) ^ 3 * (A_ef * B_ef / 2) := by ring
      rw [heq]
      have hpos3 : 0 ≤ (A_ef * B_ef) ^ 3 := by positivity
      nlinarith only [hAB_ge, hpos3]
    have hmul4 := mul_le_mul_of_nonneg_right hA4 (sq_nonneg ((Cf + 2) + K_ef * a₀))
    linarith only [hmul4, h1', hcube]
  have hint_tot : IntegrableOn g_ef (Ioi 0) volume := by
    have h1 : IntegrableOn g_ef (Ioc 0 xc) volume := (hg_c.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have h2 : IntegrableOn g_ef (Ioc xc xef) volume := (hg_c.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have h3 : IntegrableOn g_ef (Ioc xef 2) volume := (hg_c.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have h4 : IntegrableOn g_ef (Ioi 2) volume :=
      (hgw_int.mono_set (Ioi_subset_Ioi (by norm_num))).mono' hg_c.aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gw_pos a₀ x).le)]
            exact hpiece4 x hx)
    have hu12 : Ioc 0 xc ∪ Ioc xc xef = Ioc 0 xef := Ioc_union_Ioc_eq_Ioc hxc_gt0.le hxc_le_xef
    have hu123 : Ioc 0 xef ∪ Ioc xef 2 = Ioc 0 2 := Ioc_union_Ioc_eq_Ioc (hxc_gt0.le.trans hxc_le_xef) hxef_le2
    have hu1234 : Ioc (0 : ℝ) 2 ∪ Ioi 2 = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by norm_num)
    rw [← hu1234]; exact ((hu123 ▸ ((hu12 ▸ h1.union h2).union h3))).union h4
  have hsplit : ∫ x in Ioi (0 : ℝ), g_ef x =
      (∫ x in Ioc 0 xc, g_ef x) + (∫ x in Ioc xc xef, g_ef x) +
      (∫ x in Ioc xef 2, g_ef x) + (∫ x in Ioi 2, g_ef x) := by
    have h1 : IntegrableOn g_ef (Ioc 0 xc) volume := hint_tot.mono_set (fun x hx => hx.1)
    have h2 : IntegrableOn g_ef (Ioc xc xef) volume := hint_tot.mono_set (fun x hx => lt_trans hxc_gt0 hx.1)
    have h3 : IntegrableOn g_ef (Ioc xef 2) volume := hint_tot.mono_set (fun x hx => lt_of_lt_of_le hxc_gt0 (hxc_le_xef.trans hx.1.le))
    have h4 : IntegrableOn g_ef (Ioi 2) volume := hint_tot.mono_set (Ioi_subset_Ioi (by norm_num))
    have hu12 : Ioc 0 xc ∪ Ioc xc xef = Ioc 0 xef := Ioc_union_Ioc_eq_Ioc hxc_gt0.le hxc_le_xef
    have hu123 : Ioc 0 xef ∪ Ioc xef 2 = Ioc 0 2 := Ioc_union_Ioc_eq_Ioc (hxc_gt0.le.trans hxc_le_xef) hxef_le2
    have hu1234 : Ioc (0 : ℝ) 2 ∪ Ioi 2 = Ioi 0 := Ioc_union_Ioi_eq_Ioi (by norm_num)
    rw [← hu1234, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint_tot.mono_set (fun x hx => hx.1)) h4,
      ← hu123, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_tot.mono_set (fun x hx => hx.1)) h3,
      ← hu12, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h1 h2]
  have hsub1 : Ioc 0 xc ⊆ Ioi (0 : ℝ) := fun _ hx => hx.1
  have hsub3 : Ioc xef 2 ⊆ Ioi (0 : ℝ) := fun _ hx => lt_of_lt_of_le hxc_gt0 (hxc_le_xef.trans hx.1.le)
  have hsub4 : Ioi (2 : ℝ) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by norm_num)
  have hi1 : ∫ x in Ioc 0 xc, g_ef x ≤ 3 :=
    (setIntegral_mono_on (hint_tot.mono_set hsub1) (hgw_int.mono_set hsub1)
      measurableSet_Ioc hpiece1).trans
      ((setIntegral_mono_set hgw_int (Eventually.of_forall fun x => (gw_pos a₀ x).le)
        (ae_of_all _ hsub1)).trans hgw_le3)
  have hi3 : ∫ x in Ioc xef 2, g_ef x ≤ 3 :=
    (setIntegral_mono_on (hint_tot.mono_set hsub3) (hgw_int.mono_set hsub3)
      measurableSet_Ioc hpiece3).trans
      ((setIntegral_mono_set hgw_int (Eventually.of_forall fun x => (gw_pos a₀ x).le)
        (ae_of_all _ hsub3)).trans hgw_le3)
  have hi4 : ∫ x in Ioi (2 : ℝ), g_ef x ≤ 3 :=
    (setIntegral_mono_on (hint_tot.mono_set hsub4) (hgw_int.mono_set hsub4)
      measurableSet_Ioi hpiece4).trans
      ((setIntegral_mono_set hgw_int (Eventually.of_forall fun x => (gw_pos a₀ x).le)
        (ae_of_all _ hsub4)).trans hgw_le3)
  have hNef_ge : 10 ≤ N_ef.eval a₀ := by
    dsimp only [N_ef]; rw [PosPoly.eval_pow, PosPoly.eval_mul, PosPoly.eval_linear, PosPoly.eval_add, PosPoly.eval_const]
    have h1 : 10 ≤ 10 + 2 * (K_ef + 10) * a₀ := by nlinarith only [hKef_pos, ha0]
    have h2 : 10 ≤ Np.eval a₀ + (Cf + 10) := by linarith only [hNp_nn, hCf]
    have hprod : 100 ≤ (10 + 2 * (K_ef + 10) * a₀) * (Np.eval a₀ + (Cf + 10)) := by
      nlinarith only [h1, h2]
    nlinarith only [hprod]
  have htot_le : ∫ x in Ioi (0 : ℝ), g_ef x ≤ (N_ef.eval a₀) ^ 2 := by
    rw [hsplit]; nlinarith only [hi1, hpiece2, hi3, hi4, hNef_ge]
  unfold xNorm
  calc √(∫ x in Ioi (0 : ℝ), g_ef x) ≤ √((N_ef.eval a₀) ^ 2) := Real.sqrt_le_sqrt htot_le
    _ = N_ef.eval a₀ := Real.sqrt_sq hNef_nn

set_option maxHeartbeats 2000000 in
/-- **Initial burning nonlinearity central pin bound**:
for `(β₀, K₀, α)` from `rc9_admissible_statement'` and any trajectory `(F, T, y)` matching the
initial datum at `s = 0`,
`|S₀.sigmaFn (nonlinExpU 0) (nonlinExpV 0)| ≤ (N(a₀) / P₀) * (Δ₀^2 + B₀⁻¹)`. -/
theorem sigmaFn_nonlinExp_init_bound {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ}
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hpν : pExp ρ < ν⁻¹)
    (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ)
    (M₀ Pf Pamp : PosPoly) (hPf1 : 1 ≤ Pf.coeff 0) (hPamp1 : 1 ≤ Pamp.coeff 0) :
    ∃ (N : PosPoly) (β₀ : ℝ), Φ.β₁ ≤ β₀ ∧
      ∀ (β_i K₀ : ℝ) (hβ_i : Φ.β₁ ≤ β_i),
        β₀ ≤ β_i → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        ∀ (α : Fin 4 → ℝ), InAlphaRange ρ M₀ Pf Pamp (refA ν β_i) (refP ν β_i) β_i α →
        ∀ (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₁ : ℝ),
          ChartCtx ν ρ (familyF0 Φ.PF ρ C χ β_i K₀ hβ_i α)
            (familyT0 Φ.PF ρ C χ β_i K₀ hβ_i α) τmax F T y 0 s₁ →
          y.β 0 = β_i → y.K 0 = K₀ → y.h 0 = familyH0 Φ.PF β_i hβ_i α → y.τ 0 = 0 →
          let a₀ := refA ν β_i
          let P₀ := refP ν β_i
          let Δ₀ := deltaScale M₀ ρ a₀ β_i
          let B₀ := (y.state 0).B ρ
          |(Φ.PF.five β_i hβ_i).sigmaFn
            (nonlinExpU ν ρ χ F T (y.state 0)) (nonlinExpV ν ρ χ F T (y.state 0))| ≤
            (N.eval a₀ / P₀) * (Δ₀ ^ 2 + B₀⁻¹) := by
  have hν12 : 1 / 2 ≤ ν := Φ.hν1
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν12, hν2.le⟩
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  have hp1 : 1 < pExp ρ := pExp_gt_one hρ
  have hKp_pos : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  obtain ⟨Cbd, N_adm, _, Np_adm, βadm, hCbd, hβadm_min, hadm_all⟩ :=
    hAdm hν1 hν2 hρ hpν hχ hK2 M₀ Pf Pamp hPf1 hPamp1
  obtain ⟨βsc, ha_C1, hμ_C1, _⟩ := Reg.scalars_C1 hνI
  obtain ⟨Np, ch, Cf, cf, ηh, βph, hch, hCf, hcf_pos, hβph_min, hph⟩ := profileHypH1_H9_final Φ C
  obtain ⟨β_eps, _, heps_bd0⟩ := alphaEpsStar_le_poly_final Φ hρ M₀ Pf Pamp Np_adm N_adm hPf1 hPamp1
  let N_eps : PosPoly := N_adm.smulPos 8 (by norm_num)
  have heps_bd : ∀ β₀ (hβ₀ : Φ.β₁ ≤ β₀), β_eps ≤ β₀ → ∀ α : Fin 4 → ℝ,
      InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
      let S₀ := Φ.PF.five β₀ hβ₀
      alphaEpsStar ν β₀ ρ M₀ Np_adm N_adm (S₀.eig .frame1) (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) α ≤
        N_eps.eval (refA ν β₀) := fun β₀ hβ₀ hge α hα => by
    dsimp only [N_eps]; rw [PosPoly.eval_smulPos]; exact heps_bd0 β₀ hβ₀ hge α hα
  obtain ⟨C_bc, d_bc, β_bc, hCbc, hdbc, hbc⟩ := burn_central_family Φ.hwPin hν12 hν2 (M := 0) le_rfl
  obtain ⟨β_cf10, hcf10⟩ := cold_facts canonColdFamily (Kc := 10) (by norm_num)
  obtain ⟨β_asm, hasm_f⟩ := asm_facts canonColdFamily
  obtain ⟨β_Z, hZ_f⟩ := mZero_spec canonColdFamily
  obtain ⟨β_th, hth_f⟩ := thermal_shapes canonColdFamily
  obtain ⟨β_st, hst_f⟩ := steady_profile_family canonColdFamily
  obtain ⟨β_fup, _, hfup_f⟩ := Dyn.V.profF_global_upper
  obtain ⟨β_Xi, hβXi_min, hXi_all⟩ := init_Xi_large hν12 hν2 hρ C
  -- Build adapted `C_burn` with `Kc = 10`, `Kh = max (2*C.Kf + 3) (20/cf + 2)`, `Jf = 6`
  let C_burn : CutsData := mkBurnCuts C hcf_pos
  have hCburn_R : C_burn.R = C.R := rfl
  have hCburn_Km : C_burn.Kminus = C.Kminus := rfl
  have hCburn_Kp : C_burn.Kplus = C.Kplus := rfl
  have hCburn_Kc : C_burn.Kc = 10 := rfl
  have hCburn_Jf : C_burn.Jf = 6 := rfl
  have hCburn_Kh : C_burn.Kh = max (2 * C.Kf + 3) (20 / cf + 2) := rfl
  -- Choose uniform polynomials `Ng, Nδ, Nn` (independent of `β_i, K₀, α`)
  let cB : ℝ := ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
  have hcB : 0 < cB := Real.rpow_pos_of_pos (mul_pos hρ0 hKp_pos) _
  let cB_hi : ℝ := ((ρ : ℝ) * C.Kminus) ^ (-pExp ρ)
  have hcB_hi : 0 < cB_hi := Real.rpow_pos_of_pos (mul_pos hρ0 C.hKminus_pos) _
  let Nb_init : PosPoly := N_adm.add (PosPoly.const 1 one_pos)
  let Ng : PosPoly := ((PosPoly.linear 4 4 (by norm_num) (by norm_num)).mul Nb_init).add
    (PosPoly.linear 2 (8 / (pExp ρ * cB) + 2) two_pos (by positivity))
  let Nδ : PosPoly := ((N_adm.add (PosPoly.const 1 one_pos)).mul N_eps).add (PosPoly.const 1 one_pos)
  -- Polynomial controlling `xNorm a (√E * f)` on `(0, ∞)`
  let K_ef : ℝ := max C.K (10 / cf + 2)
  have hKef_pos : 0 < K_ef := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let N_ef : PosPoly := ((PosPoly.linear 10 (2 * (K_ef + 10)) (by norm_num) (by positivity)).mul
    (Np.add (PosPoly.const (Cf + 10) (by positivity)))).pow 2
  have hCburn_Kh_nn : 0 ≤ C_burn.Kh := le_trans (by positivity) (le_max_right _ _)
  have hCK_pos : 0 < C.K := by linarith [C.hK_ge_Kf, C.hKf]
  let Nn : PosPoly :=
    ((((N_eps.add (PosPoly.const 20 (by norm_num))).add
      (((Np.pow 3).mul (N_adm.mul N_eps)).smulPos 8 (by norm_num))).add
      (((N_adm.add (PosPoly.const 2 two_pos)).mul N_eps).add
        ((PosPoly.linear (Cf + 10) (C_burn.Kh + 10) (by positivity) (by positivity)).add
          (Np.smulPos 4 (by norm_num))))).add N_ef)
  -- Invoke `burnDensity_xNorm_single` on `C_burn`!
  obtain ⟨Nburn, β_bd, hβbd1, hbd_single⟩ :=
    Dyn.VIIB.burnDensity_xNorm_single (C := C_burn) (χ := χ) hν12 hν2 hρ hpν hχ
      M₀ Ng Nδ Nn 1 4 (Cbd + 1) one_pos le_rfl (by linarith)
  -- Combine with `burn_central_family`: `N = (C_bc + 1) * (1 + a)^(⌈d_bc⌉₊) * Nburn`
  let dNat : ℕ := Nat.ceil d_bc
  let Nout : PosPoly := (PosPoly.oneAddPow (C_bc + 1) (by linarith) dNat).mul Nburn
  -- Asymptotic thresholds for all elementary comparisons
  obtain ⟨Nmu, β_mu, _, hmu_asy⟩ := chart_part1_profile_asymp Φ C
  have hM0_c0 : 0 < M₀.coeff 0 := M₀.pos_zero
  obtain ⟨β_b0, hβ_b0⟩ := eventually_poly_rpow_neg_le hν12 hν2 (sub_pos.mpr hp1)
    (by norm_num : (0 : ℝ) < 1 / 8) (Nb_init.mul M₀)
  obtain ⟨β_muB, hβ_muB⟩ := eventually_poly_rpow_neg_le hν12 hν2 (sub_pos.mpr hpν)
    (show 0 < 1 / (pExp ρ * cB_hi + 1) by positivity) Nmu
  obtain ⟨β_gw, hβ_gw⟩ := eventually_poly_rpow_neg_le hν12 hν2 one_pos
    (by norm_num : (0 : ℝ) < 1 / 4)
    (PosPoly.linear (|innerC0| + 1) (max C.K (max C_burn.Kh K_ef) + 10) (by positivity)
      (by linarith [le_max_left C.K (max C_burn.Kh K_ef), hCK_pos])
      |>.mul (PosPoly.linear 1 4 one_pos (by norm_num)))
  obtain ⟨β_pk, hβ_pk⟩ := eventually_poly_rpow_neg_le hν12 hν2 one_pos
    (by norm_num : (0 : ℝ) < 1 / 4)
    (Np.mul ((PosPoly.linear 1 (C.K + 1) one_pos (by linarith [C.hK_ge_Kf, C.hKf])).pow Np.deg))
  obtain ⟨β_cf_sm, hβ_cf_sm⟩ := eventually_poly_rpow_neg_le hν12 hν2 one_pos
    (by norm_num : (0 : ℝ) < 1 / 4)
    (PosPoly.const (Cf * Real.exp (cf * |ηh|) + 100) (by positivity))
  obtain ⟨β_Blog, hβ_Blog⟩ := eventually_poly_rpow_neg_le hν12 hν2 (by linarith : (0 : ℝ) < pExp ρ)
    (show 0 < cB / 32 by positivity) (PosPoly.linear 16 16 (by norm_num) (by norm_num))
  -- Also `P^(-6) ≤ (M₀.coeff 0)^2 * β^(-2p)`? Wait: `P₀ ≤ 2 * a₀ * β_i`, so `P₀^(-12)` vs `β_i^(2 - 2p) * P₀^(-8)`:
  -- `β_i^(2p - 2) * P₀^(-4) = (β_i / P₀)^(2p - 2) * P₀^(2p - 6) ≤ P₀^(-2)` since `p ≤ 2`!
  -- Wait: for `[bh, 2]`: `f x ≤ Cf * exp(cf * |ηh|) * P₀^(-20)`, while `Fbar ≥ c * δ² * P₀^(-8)` where `δ ≥ M₀.coeff 0 * β_i^(-1) ≥ M₀.coeff 0 * P₀^(-1)` so `δ² * P₀^(-8) ≥ (M₀.coeff 0)^2 * P₀^(-10) ≫ P₀^(-20)`!
  let β_aux : ℝ := max (max (Real.exp (max (|ηh| + 10) (20 / cf + 10)))
      (Real.exp (4 * C.Xc + 40)))
    (max ((16 / (pExp ρ * cB) + 10) ^ (1 / pExp ρ) + 10)
      (max ((1 / (M₀.coeff 0) ^ 2 + 100) * (10 ^ 6) * (Cf * Real.exp (cf * |ηh|) + 100))
        (max (Real.exp (Real.log (3 * C.R + 2) + 20)) (10 ^ 6 / cf + 10 ^ 6))))
  let β_Xi_exp : ℝ := max
    (max ((2048 * ((ρ : ℝ) + 1) / (cB * M₀.coeff 0) + 100 / cB + 100) ^ (1 / pExp ρ) + 100)
      (Real.exp (Real.log (1 / C.R + 2) + 20)))
    (max (max β_mu β_muB) (max β_Blog (max β_th (max β_st (max β_fup (βsc + 1))))))
  let β_thr : ℝ := max
    (max (max (max Φ.β₁ βadm) (max βph β_eps)) (max (max β_bc β_cf10) (max β_asm β_Z)))
    (max (max (max β_Xi β_bd) (max β_b0 β_gw)) (max (max β_pk β_cf_sm) (max β_aux β_Xi_exp)))
  refine ⟨Nout, β_thr,
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
    fun β_i K₀ hβ_i hge hKlo hKhi α hα F T τmax y s₁ hctx hyβ hyK hyh hyτ => ?_⟩
  -- Unpack threshold inequalities
  have hLL := (le_max_left _ _).trans hge
  have hRR := (le_max_right _ _).trans hge
  have hLLL := (le_max_left _ _).trans hLL
  have hLLR := (le_max_right _ _).trans hLL
  have hRRL := (le_max_left _ _).trans hRR
  have hRRR := (le_max_right _ _).trans hRR
  have hβadm : βadm ≤ β_i := le_trans (le_max_right _ _) ((le_max_left _ _).trans hLLL)
  have hβph : βph ≤ β_i := le_trans (le_max_left _ _) ((le_max_right _ _).trans hLLL)
  have hβeps : β_eps ≤ β_i := le_trans (le_max_right _ _) ((le_max_right _ _).trans hLLL)
  have hβbc : β_bc ≤ β_i := le_trans (le_max_left _ _) ((le_max_left _ _).trans hLLR)
  have hβcf10 : β_cf10 ≤ β_i := le_trans (le_max_right _ _) ((le_max_left _ _).trans hLLR)
  have hβasm : β_asm ≤ β_i := le_trans (le_max_left _ _) ((le_max_right _ _).trans hLLR)
  have hβZ : β_Z ≤ β_i := le_trans (le_max_right _ _) ((le_max_right _ _).trans hLLR)
  have hβXi : β_Xi ≤ β_i := le_trans (le_max_left _ _) ((le_max_left _ _).trans hRRL)
  have hβbd : β_bd ≤ β_i := le_trans (le_max_right _ _) ((le_max_left _ _).trans hRRL)
  have hβb0 : β_b0 ≤ β_i := le_trans (le_max_left _ _) ((le_max_right _ _).trans hRRL)
  have hβgw : β_gw ≤ β_i := le_trans (le_max_right _ _) ((le_max_right _ _).trans hRRL)
  have hβpk : β_pk ≤ β_i := le_trans (le_max_left _ _) ((le_max_left _ _).trans hRRR)
  have hβcfsm : β_cf_sm ≤ β_i := le_trans (le_max_right _ _) ((le_max_left _ _).trans hRRR)
  have hβaux : β_aux ≤ β_i := le_trans (le_max_left _ _) ((le_max_right _ _).trans hRRR)
  have hβXiexp : β_Xi_exp ≤ β_i := le_trans (le_max_right _ _) ((le_max_right _ _).trans hRRR)
  -- Local aliases
  set a₀ := refA ν β_i
  set P₀ := refP ν β_i
  set μ₀ := refMu ν β_i
  set Δ₀ := deltaScale M₀ ρ a₀ β_i
  set B₀ := (y.state 0).B ρ
  let D₀ := Φ.PF.coupled β_i hβ_i
  let S₀ := Φ.PF.five β_i hβ_i
  have CF := hcf10 β_i hβcf10 ν hνI
  have hPH := hph β_i hβph
  have hAdm_pt := (hadm_all β_i K₀ hβ_i hβadm hKlo hKhi).2 α hα
  obtain ⟨hZ_box, hZ_zero⟩ := hZ_f β_i hβZ ν hνI
  have hFA := hasm_f β_i hβasm ν hνI _ hZ_box hZ_zero
  have hβmu : β_mu ≤ β_i :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβXiexp))
  have hβmuB : β_muB ≤ β_i :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ((le_max_right _ _).trans hβXiexp))
  have hβBlog : β_Blog ≤ β_i :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hβXiexp))
  have hβth : β_th ≤ β_i :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hβXiexp)))
  have hβst : β_st ≤ β_i :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hβXiexp))))
  have hβfup : β_fup ≤ β_i :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hβXiexp)))))
  have hβsc_gt : βsc < β_i := lt_of_lt_of_le (lt_add_one βsc)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hβXiexp))))))
  obtain ⟨_, _, hhot_th⟩ := hth_f β_i hβth ν hνI
  have hSP := hst_f β_i hβst ν hνI
  have hFup := hfup_f ν hνI β_i hβfup
  have ha5 : 50000 ≤ a₀ := CF.ha
  have ha1 : 1 ≤ a₀ := by linarith only [ha5]
  have ha0 : 0 < a₀ := by linarith only [ha1]
  have hP8 : (10 : ℝ) ^ 8 ≤ P₀ := CF.hPb
  have hP1 : 1 ≤ P₀ := by linarith only [hP8]
  have hP0 : 0 < P₀ := by linarith only [hP1]
  have hβpos : 0 < β_i := lt_trans zero_lt_one CF.hβ
  have hβge4 : 4 ≤ β_i := by
    have : (10 : ℝ) ^ 6 ≤ Real.log β_i := CF.hlogβ
    have hlog4 : Real.log 4 < (10 : ℝ) ^ 6 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    by_contra hlt; push Not at hlt
    exact absurd (Real.log_le_log hβpos hlt.le) (by linarith)
  have hΔ0 : 0 < Δ₀ := mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβpos _)
  have hK0_pos : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hKlo
  have hB0_eq : B₀ = chartB ρ β_i K₀ := by
    change chartB ρ (y.β 0) (y.K 0) = _; rw [hyβ, hyK]
  have hB_lo : cB * β_i ^ pExp ρ ≤ B₀ := by
    rw [hB0_eq]; unfold chartB
    have h1 : β_i / ((ρ : ℝ) * C.Kplus) ≤ β_i / ((ρ : ℝ) * K₀) :=
      div_le_div_of_nonneg_left hβpos.le (mul_pos hρ0 hK0_pos) (mul_le_mul_of_nonneg_left hKhi hρ0.le)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by linarith : (0 : ℝ) ≤ pExp ρ)
    refine le_trans ?_ h2
    rw [div_eq_mul_inv, Real.mul_rpow hβpos.le (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), mul_comm]
  have hB0_pos : 0 < B₀ := lt_of_lt_of_le (by positivity) hB_lo
  -- Unpack `hAdm_pt` cleanly
  obtain ⟨hAdmF, hAdmT, hFTbd, _, _, hcold_z, hstrip_z, hhot_z1, hhot_z2, _, hz2_van,
    _, _, hb0_adm, _, _, _, _⟩ := hAdm_pt
  have hB_hi : B₀ ≤ cB_hi * β_i ^ pExp ρ := by
    have hKmin_pos : 0 < C.Kminus := C.hKminus_pos
    rw [hB0_eq]; unfold chartB
    have h1 : β_i / ((ρ : ℝ) * K₀) ≤ β_i / ((ρ : ℝ) * C.Kminus) :=
      div_le_div_of_nonneg_left hβpos.le (mul_pos hρ0 hKmin_pos) (mul_le_mul_of_nonneg_left hKlo hρ0.le)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by linarith only [hp1] : (0 : ℝ) ≤ pExp ρ)
    refine h2.trans (le_of_eq ?_)
    rw [div_eq_mul_inv, Real.mul_rpow hβpos.le (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), mul_comm]
  -- Initial state gauge bounds (`|b₀| ≤ Nb_init * Δ₀ ≤ 1/8`, `|h₀| ≤ 2 |b₀| ≤ 1/4`)
  have hb0_bd : |familyB0 Φ.PF β_i hβ_i α| ≤ Nb_init.eval a₀ * Δ₀ := by
    have hPamp_rec : Pamp.recip a₀ ≤ 1 := Pamp.recip_le_one hPamp1 ha0.le
    have hNb_eval : Nb_init.eval a₀ = N_adm.eval a₀ + 1 := by
      dsimp only [Nb_init]; rw [PosPoly.eval_add, PosPoly.eval_const]
    rw [hNb_eval]
    have : N_adm.eval a₀ * Pamp.recip a₀ + 1 / 4 ≤ N_adm.eval a₀ + 1 := by
      nlinarith only [N_adm.eval_nonneg ha0.le, hPamp_rec]
    exact hb0_adm.trans (mul_le_mul_of_nonneg_right this hΔ0.le)
  have hb0_18 : |familyB0 Φ.PF β_i hβ_i α| ≤ 1 / 8 := by
    have h1 := hβ_b0 β_i hβb0
    have h2 : Nb_init.eval a₀ * Δ₀ = (Nb_init.mul M₀).eval a₀ * β_i ^ (-(pExp ρ - 1)) := by
      unfold Δ₀ deltaScale; rw [PosPoly.eval_mul, mul_assoc]; congr 2; ring
    linarith only [hb0_bd, h1, h2]
  have hy0_b : (y.state 0).b = familyB0 Φ.PF β_i hβ_i α := by
    change (Real.exp (2 * y.h 0) - 1) / 2 = _
    rw [hyh]; unfold familyH0
    have hpos : 0 < 1 + 2 * familyB0 Φ.PF β_i hβ_i α := by linarith only [(abs_le.mp hb0_18).1]
    rw [show 2 * (Real.log (1 + 2 * familyB0 Φ.PF β_i hβ_i α) / 2) =
        Real.log (1 + 2 * familyB0 Φ.PF β_i hβ_i α) by ring, Real.exp_log hpos]
    ring
  have hyh_bd : |y.h 0| ≤ 2 * |familyB0 Φ.PF β_i hβ_i α| := by
    rw [hyh]; unfold familyH0
    set b0 := familyB0 Φ.PF β_i hβ_i α
    have hlo : 1 / 2 ≤ 1 + 2 * b0 := by linarith only [(abs_le.mp hb0_18).1]
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_le_iff₀ (two_pos : (0 : ℝ) < 2)]
    rw [abs_le]; constructor
    · have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith only [hlo] : 0 < 1 + 2 * b0))
      rw [Real.log_inv] at h1
      have h2 : (1 + 2 * b0)⁻¹ - 1 = -(2 * b0) / (1 + 2 * b0) := by
        field_simp [(by linarith only [hlo] : 1 + 2 * b0 ≠ 0)]; ring
      rw [h2] at h1
      have h3 : -(2 * b0) / (1 + 2 * b0) ≤ 4 * |b0| := by
        rw [div_le_iff₀ (by linarith only [hlo] : 0 < 1 + 2 * b0)]
        nlinarith only [hlo, neg_abs_le b0, le_abs_self b0, abs_nonneg b0]
      linarith only [h1, h3]
    · have h1 := Real.log_le_sub_one_of_pos (by linarith only [hlo] : 0 < 1 + 2 * b0)
      linarith only [h1, le_abs_self b0, abs_nonneg b0]
  have hyh_14 : |y.h 0| ≤ 1 / 4 := by linarith [hyh_bd, hb0_18]
  -- Initial `F 0 = familyF0`, `T 0 = familyT0`, and `Xi` lower bound
  have hF0_eq : ∀ X, F (y.τ 0) X = familyF0 Φ.PF ρ C χ β_i K₀ hβ_i α X := fun X => by
    rw [hyτ]; exact hctx.sol.initial_F X
  have hT0_eq : ∀ X, T (y.τ 0) X = familyT0 Φ.PF ρ C χ β_i K₀ hβ_i α X := fun X => by
    rw [hyτ]; exact hctx.sol.initial_T X
  have hXi_eq : (y.state 0).Xi ρ C.R = (initStateOfAlpha Φ.PF β_i K₀ hβ_i α).Xi ρ C.R := by
    unfold ChartState.Xi ChartState.lam ChartTraj.state initStateOfAlpha
    rw [hyβ, hyK, hyh]
  have hXi_ge : max (max 4 (cutPoint C.K P₀ + 1)) (max (C.Xc + 1) β_i) ≤ (y.state 0).Xi ρ C.R := by
    have h1 := hXi_all β_i K₀ (y.h 0) hβXi hKlo hKhi hyh_14
    have h1' : max (max (C.Xc + 1) (cutPoint (2 * C.Kf + 3) P₀)) (max 4 β_i) ≤ (y.state 0).Xi ρ C.R := by
      simpa only [ChartState.Xi, ChartState.lam, ChartTraj.state, hyβ, hyK] using h1
    have hcutK_le3 : cutPoint C.K P₀ + 1 ≤ 4 := by
      have hgw := hβ_gw β_i hβgw
      have hK0 : 0 ≤ C.K := by linarith only [C.hK_ge_Kf, C.hKf]
      have hlogP : Real.log P₀ ≤ a₀ := CF.hlogP
      let Q_gw : PosPoly := (PosPoly.linear (|innerC0| + 1) (max C.K (max C_burn.Kh K_ef) + 10)
        (by positivity) (by positivity)).mul (PosPoly.linear 1 4 one_pos (by norm_num))
      have hKlin : C.K * Real.log P₀ ≤ Q_gw.eval a₀ := by
        dsimp only [Q_gw]
        rw [PosPoly.eval_mul, PosPoly.eval_linear, PosPoly.eval_linear]
        have h1a : 1 ≤ 1 + 4 * a₀ := by linarith only [ha0]
        have h2a : C.K * Real.log P₀ ≤ (|innerC0| + 1) + (max C.K (max C_burn.Kh K_ef) + 10) * a₀ := by
          have hle1 : C.K ≤ max C.K (max C_burn.Kh K_ef) + 10 := by
            linarith only [le_max_left C.K (max C_burn.Kh K_ef)]
          have hmul : C.K * Real.log P₀ ≤ (max C.K (max C_burn.Kh K_ef) + 10) * a₀ :=
            mul_le_mul hle1 hlogP (Real.log_nonneg hP1) (by linarith only [hK0, hle1])
          linarith only [hmul, abs_nonneg innerC0]
        exact h2a.trans (le_mul_of_one_le_right (by positivity) h1a)
      have hdiv : C.K * Real.log P₀ * P₀⁻¹ ≤ 1 / 4 := by
        have h1a := mul_le_mul_of_nonneg_right hKlin (inv_nonneg.mpr hP0.le)
        have h2a : Q_gw.eval a₀ * P₀⁻¹ ≤ Q_gw.eval a₀ * β_i ^ (-(1 : ℝ)) := by
          rw [Real.rpow_neg_one]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hβpos CF.hPβ) (Q_gw.eval_nonneg ha0.le)
        exact h1a.trans (h2a.trans hgw)
      have hK_le : C.K * Real.log P₀ ≤ P₀ / 4 := by rw [mul_inv_le_iff₀ hP0] at hdiv; linarith only [hdiv]
      unfold cutPoint
      have hc0 : |innerC0| ≤ 2 := abs_innerC0_le_two
      have hnum : C.K * Real.log P₀ - innerC0 ≤ P₀ := by linarith only [hK_le, (abs_le.mp hc0).1, hP8]
      have hdiv1 : (C.K * Real.log P₀ - innerC0) / P₀ ≤ 1 := (div_le_one hP0).mpr hnum
      linarith only [hdiv1]
    exact max_le (max_le ((le_max_left _ _).trans ((le_max_right _ _).trans h1'))
      (hcutK_le3.trans ((le_max_left _ _).trans ((le_max_right _ _).trans h1'))))
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans h1'))
        ((le_max_right _ _).trans ((le_max_right _ _).trans h1')))
  -- Exponential lower bound `Real.exp (B₀ / 4) ≤ (y.state 0).Xi ρ C.R` (for hot `v` on `[Xi, 2 Xi]`)
  have hXi_exp : Real.exp (B₀ / 4) ≤ (y.state 0).Xi ρ C.R := by
    have hXi_def : (y.state 0).Xi ρ C.R = C.R * Real.exp ((B₀ - calW β_i) / 2 - y.h 0) := by
      unfold ChartState.Xi ChartState.lam ChartTraj.state
      rw [hB0_eq, hyβ, hyK, div_eq_mul_inv, ← Real.exp_neg]
      congr 2; ring
    rw [hXi_def]
    have hW_le : calW β_i ≤ 3 * Real.log β_i := by
      unfold calW
      have hlog : (10 : ℝ) ^ 6 ≤ Real.log β_i := CF.hlogβ
      have hlog_pos : 0 < Real.log β_i := by linarith only [hlog]
      have h1 : Real.log (Real.log β_i / 2) ≤ Real.log β_i / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hlog_pos.ne' two_pos.ne'] at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        simpa only [Real.log_exp] using
          Real.log_le_log two_pos (by linarith only [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1)
      linarith only [h1, hlog2]
    have hR_log : Real.log (1 / C.R + 2) + 20 ≤ Real.log β_i := by
      have h1 : Real.exp (Real.log (1 / C.R + 2) + 20) ≤ β_i :=
        le_trans (le_max_right _ _) ((le_max_left _ _).trans hβXiexp)
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
    have hB_big : 16 * Real.log β_i + 16 ≤ B₀ := by
      have h1 := hβ_Blog β_i hβBlog
      rw [PosPoly.eval_linear] at h1
      have h2 : (16 + 16 * a₀) ≤ (cB / 32) * β_i ^ pExp ρ := by
        have := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hβpos (pExp ρ)).le
        rwa [mul_assoc, ← Real.rpow_add hβpos, neg_add_cancel, Real.rpow_zero, mul_one] at this
      have hloga : Real.log β_i ≤ a₀ := CF.hloga
      linarith [hB_lo]
    have hlog_pos : 0 < C.R := C.hR_pos
    have h1 : Real.log (1 / C.R) ≤ Real.log β_i := by
      have hlt : 1 / C.R ≤ 1 / C.R + 2 := by linarith
      exact (Real.log_le_log (one_div_pos.mpr C.hR_pos) hlt).trans (by linarith)
    have h2 : Real.exp (B₀ / 4) * (1 / C.R) ≤ Real.exp ((B₀ - calW β_i) / 2 - y.h 0) := by
      rw [show (1 / C.R : ℝ) = Real.exp (Real.log (1 / C.R)) from (Real.exp_log (one_div_pos.mpr C.hR_pos)).symm,
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hyh_14).2, hW_le, h1, hB_big])
    have h3 := mul_le_mul_of_nonneg_left h2 C.hR_pos.le
    have hcan : C.R * (Real.exp (B₀ / 4) * (1 / C.R)) = Real.exp (B₀ / 4) := by
      field_simp [C.hR_pos.ne']
    linarith
  -- Step A: Verify `ChartGaugeH1On ν ρ C_burn.Kminus C_burn.Kplus M₀ Ng y (Icc 0 0) 0 0`
  have hH1 : ChartGaugeH1On ν ρ C_burn.Kminus C_burn.Kplus M₀ Ng y (Icc 0 0) 0 0 := by
    intro s hs
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    rw [hCburn_Km, hCburn_Kp]
    have hμ_asy : 0 ≤ μ₀ ∧ μ₀ ≤ Nmu.eval a₀ * β_i ^ (-ν⁻¹) := by
      have := hmu_asy β_i hβmu; exact ⟨this.2.2.1, this.2.2.2⟩
    have hA_lo : 1 / 2 ≤ (y.state 0).A := by
      change 1 / 2 ≤ Real.exp (2 * y.h 0)
      have := Real.add_one_le_exp (2 * y.h 0)
      linarith [(abs_le.mp hyh_14).1]
    have hA_hi : (y.state 0).A ≤ 2 := by
      change Real.exp (2 * y.h 0) ≤ 2
      have h1 : 2 * y.h 0 ≤ 1 / 2 := by linarith [(abs_le.mp hyh_14).2]
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        exact le_of_sq_le_sq (by rw [hsq]; linarith [Real.exp_one_lt_d9]) (by norm_num)
      exact (Real.exp_le_exp.mpr h1).trans h2
    have hWd0 : 0 ≤ calWdot β_i := (calWdot_pos CF.hβ).le
    have hWd_hi : calWdot β_i ≤ 4 := by
      unfold calWdot
      have hlog : (1 : ℝ) ≤ Real.log β_i := by linarith [CF.hlogβ]
      have : 2 / Real.log β_i ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hpB_big : 8 ≤ pExp ρ * B₀ := by
      have h1 : (16 / (pExp ρ * cB) + 10) ^ (1 / pExp ρ) + 10 ≤ β_i :=
        le_trans (le_max_left _ _) ((le_max_right _ _).trans hβaux)
      have hpos1 : 0 ≤ 16 / (pExp ρ * cB) + 10 := by positivity
      have hp_le := Real.rpow_le_rpow (Real.rpow_nonneg hpos1 _)
        (show (16 / (pExp ρ * cB) + 10) ^ (1 / pExp ρ) ≤ β_i by linarith) (by linarith : (0 : ℝ) ≤ pExp ρ)
      rw [← Real.rpow_mul hpos1, one_div_mul_cancel (by linarith : pExp ρ ≠ 0), Real.rpow_one] at hp_le
      have h2 : 16 ≤ pExp ρ * cB * β_i ^ pExp ρ := by
        have hpos_pc : 0 < pExp ρ * cB := mul_pos (by linarith only [hp1]) hcB
        have hmul := mul_le_mul_of_nonneg_left hp_le hpos_pc.le
        field_simp [(by linarith only [hp1] : pExp ρ ≠ 0), hcB.ne'] at hmul
        linarith only [hmul, hpos_pc]
      have h3 := mul_le_mul_of_nonneg_left hB_lo (by linarith only [hp1] : (0 : ℝ) ≤ pExp ρ)
      linarith only [h2, h3]
    have hpBμ_le : pExp ρ * B₀ * μ₀ ≤ a₀ := by
      have h1 := hβ_muB β_i hβmuB
      have h2 : pExp ρ * B₀ * μ₀ ≤ pExp ρ * cB_hi * (Nmu.eval a₀ * β_i ^ (-(ν⁻¹ - pExp ρ))) := by
        have hrpow : β_i ^ pExp ρ * β_i ^ (-ν⁻¹) = β_i ^ (-(ν⁻¹ - pExp ρ)) := by
          rw [← Real.rpow_add hβpos]; congr 1; ring
        have hm := mul_le_mul hB_hi hμ_asy.2 hμ_asy.1 (by positivity)
        calc pExp ρ * B₀ * μ₀ = pExp ρ * (B₀ * μ₀) := by ring
          _ ≤ pExp ρ * ((cB_hi * β_i ^ pExp ρ) * (Nmu.eval a₀ * β_i ^ (-ν⁻¹))) :=
              mul_le_mul_of_nonneg_left hm (by linarith)
          _ = pExp ρ * cB_hi * (Nmu.eval a₀ * (β_i ^ pExp ρ * β_i ^ (-ν⁻¹))) := by ring
          _ = _ := by rw [hrpow]
      have h3 : pExp ρ * cB_hi * (Nmu.eval a₀ * β_i ^ (-(ν⁻¹ - pExp ρ))) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith : 0 ≤ pExp ρ) hcB_hi.le)
        have hdiv : pExp ρ * cB_hi * (1 / (pExp ρ * cB_hi + 1)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]; linarith
        linarith
      linarith
    have hsp_bds := chart_speed_bounds (A := (y.state 0).A) (a := a₀) (pB := pExp ρ * B₀)
      (μ := μ₀) (Wd := calWdot β_i) (by linarith) ha0 (by positivity) hμ_asy.1 hpBμ_le hWd0 (by linarith)
    have hsp_eq : (y.state 0).speedE ν ρ = chartSpeed (y.state 0).A a₀ (pExp ρ * B₀) μ₀ (calWdot β_i) := by
      unfold ChartState.speedE ChartState.a ChartState.mu ChartState.B ChartTraj.state
      dsimp only
      rw [hyβ, hyK, hB0_eq]
    have hNg_eval : Ng.eval a₀ = (4 + 4 * a₀) * Nb_init.eval a₀ + (2 + (8 / (pExp ρ * cB) + 2) * a₀) := by
      dsimp only [Ng]; rw [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_linear, PosPoly.eval_linear]
    refine ⟨by rw [hyK]; linarith [C.hKminus_pos], by rw [hyK]; exact hKhi, ?_, ?_, ?_⟩
    · rw [hsp_eq]; exact le_trans (by positivity) hsp_bds.1
    · rw [hsp_eq, hyβ]
      refine hsp_bds.2.trans ?_
      have h1 : 4 * (y.state 0).A * a₀ / (pExp ρ * B₀) ≤ (8 / (pExp ρ * cB)) * a₀ * β_i ^ (-pExp ρ) := by
        have hnum : 4 * (y.state 0).A * a₀ ≤ 8 * a₀ := by nlinarith only [hA_hi, ha0]
        have hden : pExp ρ * (cB * β_i ^ pExp ρ) ≤ pExp ρ * B₀ :=
          mul_le_mul_of_nonneg_left hB_lo (by linarith only [hp1])
        calc 4 * (y.state 0).A * a₀ / (pExp ρ * B₀)
            ≤ 8 * a₀ / (pExp ρ * (cB * β_i ^ pExp ρ)) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = (8 / (pExp ρ * cB)) * a₀ * β_i ^ (-pExp ρ) := by
              rw [Real.rpow_neg hβpos.le]; field_simp [(by linarith only [hp1] : pExp ρ ≠ 0), hcB.ne']
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hβpos.le _))
      unfold ChartState.a ChartTraj.state; rw [hyβ]
      change (8 / (pExp ρ * cB)) * a₀ ≤ Ng.eval a₀
      rw [hNg_eval]
      have hnn1 : 0 ≤ (4 + 4 * a₀) * Nb_init.eval a₀ := mul_nonneg (by positivity) (Nb_init.eval_nonneg ha0.le)
      linarith only [hnn1, ha0]
    · have hcvel0 : y.cVelOn ν (Icc 0 0) 0 = 2 * a₀ * familyB0 Φ.PF β_i hβ_i α := by
        unfold ChartTraj.cVelOn
        have hd0 : derivWithin y.h (Icc (0 : ℝ) 0) 0 = 0 := by
          rw [Icc_self]
          have heq : EqOn y.h (Function.const ℝ (y.h 0)) {0} := fun t ht => by
            rw [mem_singleton_iff.mp ht]; rfl
          rw [derivWithin_congr heq rfl, derivWithin_const]; rfl
        rw [hd0, sub_zero, hyβ, hy0_b]
      rw [hy0_b, hcvel0]
      unfold ChartState.a ChartTraj.state; rw [hyβ]
      change |familyB0 Φ.PF β_i hβ_i α| + |y.h 0| + |2 * a₀ * familyB0 Φ.PF β_i hβ_i α| ≤
        Ng.eval a₀ * Δ₀
      have h2a : |2 * a₀ * familyB0 Φ.PF β_i hβ_i α| = 2 * a₀ * |familyB0 Φ.PF β_i hβ_i α| := by
        rw [abs_mul, abs_of_pos (by positivity)]
      rw [h2a]
      have hsum : |familyB0 Φ.PF β_i hβ_i α| + |y.h 0| + 2 * a₀ * |familyB0 Φ.PF β_i hβ_i α| ≤
          (4 + 4 * a₀) * (Nb_init.eval a₀ * Δ₀) := by
        nlinarith only [hyh_bd, hb0_bd, ha0, abs_nonneg (familyB0 Φ.PF β_i hβ_i α)]
      refine hsum.trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hΔ0.le
      rw [hNg_eval]; linarith [show 0 ≤ 2 + (8 / (pExp ρ * cB) + 2) * a₀ by positivity]
  -- Step B: Verify `RegionalHypH2 ν ρ C_burn χ M₀ Nδ Nn 1 4 (Cbd + 1) F T y 0 0`
  have hH2 : RegionalHypH2 ν ρ C_burn χ M₀ Nδ Nn 1 4 (Cbd + 1) F T y 0 0 := by
    intro s hs
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    set z := familyZ Φ.PF C β_i hβ_i α
    set epsStar := alphaEpsStar ν β_i ρ M₀ Np_adm N_adm (S₀.eig .frame1)
      (S₀.pinCoeff .frame1) (S₀.pinCoeff .frame2) α
    have heps_le : epsStar ≤ N_eps.eval a₀ := heps_bd β_i hβ_i hβeps α hα
    have heps_nn : 0 ≤ epsStar := by
      have h0 := (hstrip_z 1 zero_le_one (by
        unfold etaCoord; simp only [sub_self, mul_zero, add_zero]
        have hc0 : |innerC0| ≤ 2 := abs_innerC0_le_two
        have hK1 : 1 ≤ C.K := by linarith only [C.hK_ge_Kf, C.hKf]
        have hlogP : 3 ≤ Real.log P₀ := by
          have h1 : Real.exp 3 ≤ (10 : ℝ) ^ 8 := by
            have e3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
            rw [e3]
            exact (pow_le_pow_left₀ (Real.exp_pos _).le
              (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 3).trans (by norm_num)
          have h2 : (3 : ℝ) ≤ Real.log ((10 : ℝ) ^ 8) := by
            simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 3) h1
          exact h2.trans (Real.log_le_log (by positivity) hP8)
        nlinarith only [hc0, hK1, hlogP])).1
      have hnn : 0 ≤ epsStar * Δ₀ := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) h0
      exact nonneg_of_mul_nonneg_left hnn hΔ0
    -- Identify `rawZu` and `rawZv` with `z.1`, `z.2` on `[0, Xi]` and explicit formulas on `[Xi, 2 Xi]`
    have hlam_eq : (y.state 0).lam ρ = (initStateOfAlpha Φ.PF β_i K₀ hβ_i α).lam ρ := by
      unfold ChartState.lam ChartTraj.state initStateOfAlpha; rw [hyβ, hyK, hyh]
    have hq_eq : (y.state 0).q = (initStateOfAlpha Φ.PF β_i K₀ hβ_i α).q := by
      unfold ChartState.q ChartTraj.state initStateOfAlpha; rw [hyβ, hyK]
    have hTh_eq : (y.state 0).Theta ρ = (initStateOfAlpha Φ.PF β_i K₀ hβ_i α).Theta ρ := by
      unfold ChartState.Theta ChartTraj.state initStateOfAlpha; rw [hyβ, hyK]
    have hyh_st_eq : ∀ x, (y.state 0).yh ν x = (initStateOfAlpha Φ.PF β_i K₀ hβ_i α).yh ν x := fun x => by
      unfold ChartState.yh ChartState.Wh ChartTraj.state initStateOfAlpha; rw [hyβ, hyh]
    have hlam0 : 0 < (y.state 0).lam ρ := Real.exp_pos _
    have hq0 : (y.state 0).q ≠ 0 := (div_pos (by rw [ChartTraj.state, hyβ]; exact hβpos)
      (by rw [ChartTraj.state, hyK]; exact hK0_pos)).ne'
    have hraw_formula : ∀ x ≥ 0,
        (y.state 0).rawZu ν ρ F x = χ ((y.state 0).lam ρ * x) * (profF ν β_i x + z.1 x) - profF ν β_i x ∧
        (y.state 0).rawZv ν ρ T x =
          χ ((y.state 0).lam ρ * x) * z.2 x -
            (1 - χ ((y.state 0).lam ρ * x)) * ((y.state 0).q * (y.state 0).Theta ρ + (y.state 0).yh ν x) := by
      intro x hx
      constructor
      · unfold ChartState.rawZu
        change (y.state 0).q * ν * F (y.τ 0) ((y.state 0).lam ρ * x) - profF ν (y.β 0) x = _
        rw [hF0_eq]
        unfold familyF0
        change (y.state 0).q * ν * (ν⁻¹ / (initStateOfAlpha Φ.PF β_i K₀ hβ_i α).q *
          χ ((y.state 0).lam ρ * x) * (profF ν β_i (|(y.state 0).lam ρ * x| / (initStateOfAlpha Φ.PF β_i K₀ hβ_i α).lam ρ) +
            z.1 (|(y.state 0).lam ρ * x| / (initStateOfAlpha Φ.PF β_i K₀ hβ_i α).lam ρ))) - profF ν (y.β 0) x = _
        rw [← hlam_eq, ← hq_eq, hyβ, abs_of_nonneg (mul_nonneg hlam0.le hx),
          mul_div_cancel_left₀ x hlam0.ne']
        have hcoef : (y.state 0).q * ν * (ν⁻¹ / (y.state 0).q) = 1 := by field_simp [hν0.ne', hq0]
        calc (y.state 0).q * ν * (ν⁻¹ / (y.state 0).q * χ ((y.state 0).lam ρ * x) * (profF ν β_i x + z.1 x)) - profF ν β_i x
            = ((y.state 0).q * ν * (ν⁻¹ / (y.state 0).q)) * χ ((y.state 0).lam ρ * x) * (profF ν β_i x + z.1 x) - profF ν β_i x := by ring
          _ = _ := by rw [hcoef]; ring
      · unfold ChartState.rawZv
        change (y.state 0).q * (T (y.τ 0) ((y.state 0).lam ρ * x) - (y.state 0).Theta ρ) -
          profW ν (y.β 0) x + (y.state 0).Wh = _
        rw [hT0_eq]
        unfold familyT0
        change (y.state 0).q * (χ ((y.state 0).lam ρ * x) *
          ((initStateOfAlpha Φ.PF β_i K₀ hβ_i α).Theta ρ +
            ((initStateOfAlpha Φ.PF β_i K₀ hβ_i α).yh ν (|(y.state 0).lam ρ * x| / (initStateOfAlpha Φ.PF β_i K₀ hβ_i α).lam ρ) +
              z.2 (|(y.state 0).lam ρ * x| / (initStateOfAlpha Φ.PF β_i K₀ hβ_i α).lam ρ)) /
            (initStateOfAlpha Φ.PF β_i K₀ hβ_i α).q) - (y.state 0).Theta ρ) - profW ν (y.β 0) x + (y.state 0).Wh = _
        rw [← hlam_eq, ← hq_eq, ← hTh_eq, ← hyh_st_eq, hyβ,
          abs_of_nonneg (mul_nonneg hlam0.le hx), mul_div_cancel_left₀ x hlam0.ne']
        have hyh_def : (y.state 0).yh ν x = profW ν β_i x - (y.state 0).Wh := by
          unfold ChartState.yh ChartTraj.state; rw [hyβ]
        rw [hyh_def]; field_simp [hq0]; ring
    have hraw_eq_z : ∀ x ∈ Icc 0 ((y.state 0).Xi ρ C.R),
        (y.state 0).rawZu ν ρ F x = z.1 x ∧ (y.state 0).rawZv ν ρ T x = z.2 x := by
      intro x hx
      have hχ1 : χ ((y.state 0).lam ρ * x) = 1 := by
        apply hχ.2.2.2.1
        rw [abs_of_nonneg (mul_nonneg hlam0.le hx.1)]
        exact (le_div_iff₀' hlam0).mp hx.2
      obtain ⟨hu, hv⟩ := hraw_formula x hx.1
      rw [hχ1] at hu hv
      exact ⟨by linarith, by linarith⟩
    -- Reusable helpers for `Nn` dominance and `wf = refWmax`
    have hwf_eq : sSup (profW ν β_i '' Ici 0) = refWmax canonK canonK' ν β_i := by
      unfold refWmax
      congr 1; ext r
      constructor
      · rintro ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        refine ⟨|x|, abs_nonneg x, ?_⟩
        change asmW canonK canonK' β_i ν (mZero canonK canonK' β_i ν) |(|x|)| =
          asmW canonK canonK' β_i ν (mZero canonK canonK' β_i ν) |x|
        rw [abs_abs]
    -- Reusable `Nn` dominance helpers
    have hNn_eval : Nn.eval a₀ =
        N_eps.eval a₀ + 20 + 8 * (Np.eval a₀ ^ 3 * (N_adm.eval a₀ * N_eps.eval a₀)) +
        ((N_adm.eval a₀ + 2) * N_eps.eval a₀ +
          ((Cf + 10) + (C_burn.Kh + 10) * a₀ + 4 * Np.eval a₀)) +
        N_ef.eval a₀ := by
      dsimp only [Nn]
      simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_pow, PosPoly.eval_const,
        PosPoly.eval_smulPos, PosPoly.eval_linear]
    have hNeps_nn : 0 ≤ N_eps.eval a₀ := N_eps.eval_nonneg ha0.le
    have hNadm_nn : 0 ≤ N_adm.eval a₀ := N_adm.eval_nonneg ha0.le
    have hNp_nn : 0 ≤ Np.eval a₀ := Np.eval_nonneg ha0.le
    have hNef_nn : 0 ≤ N_ef.eval a₀ := N_ef.eval_nonneg ha0.le
    have hCburn_Kh_nn : 0 ≤ C_burn.Kh := by rw [hCburn_Kh]; exact le_trans (by positivity [C.hKf]) (le_max_left _ _)
    have hNn_t3 : 0 ≤ 8 * (Np.eval a₀ ^ 3 * (N_adm.eval a₀ * N_eps.eval a₀)) := by positivity
    have hNn_t4 : 0 ≤ (N_adm.eval a₀ + 2) * N_eps.eval a₀ := by positivity
    have hNn_t5 : 0 ≤ (C_burn.Kh + 10) * a₀ := by positivity
    have hNn_ge_Neps : N_eps.eval a₀ ≤ Nn.eval a₀ := by
      rw [hNn_eval]; linarith only [hNeps_nn, hNp_nn, hNef_nn, hCf, hNn_t3, hNn_t4, hNn_t5]
    have hNn_ge_20 : 20 ≤ Nn.eval a₀ := by
      rw [hNn_eval]; linarith only [hNeps_nn, hNp_nn, hNef_nn, hCf, hNn_t3, hNn_t4, hNn_t5]
    have hNn_ge_t3 : 8 * (Np.eval a₀ ^ 3 * (N_adm.eval a₀ * N_eps.eval a₀)) ≤ Nn.eval a₀ := by
      rw [hNn_eval]; linarith only [hNeps_nn, hNp_nn, hNef_nn, hCf, hNn_t4, hNn_t5]
    have hNn_ge_t4 : (N_adm.eval a₀ + 2) * N_eps.eval a₀ ≤ Nn.eval a₀ := by
      rw [hNn_eval]; linarith only [hNeps_nn, hNp_nn, hNef_nn, hCf, hNn_t3, hNn_t5]
    have hNn_ge_6t4 : 6 + (N_adm.eval a₀ + 2) * N_eps.eval a₀ ≤ Nn.eval a₀ := by
      rw [hNn_eval]; linarith only [hNeps_nn, hNp_nn, hNef_nn, hCf, hNn_t3, hNn_t5]
    have hNn_ge_4Np : 4 * Np.eval a₀ ≤ Nn.eval a₀ := by
      rw [hNn_eval]; linarith only [hNeps_nn, hNef_nn, hCf, hNn_t3, hNn_t4, hNn_t5]
    have hNn_ge_Kh : 2 + (C_burn.Kh + 10) * a₀ ≤ Nn.eval a₀ := by
      rw [hNn_eval]; linarith only [hNeps_nn, hNp_nn, hNef_nn, hCf, hNn_t3, hNn_t4]
    have hNn_ge_Cf : Cf ≤ Nn.eval a₀ := by
      rw [hNn_eval]; linarith only [hNeps_nn, hNp_nn, hNef_nn, hNn_t3, hNn_t4, hNn_t5]
    have hNn_ge_Nef : N_ef.eval a₀ ≤ Nn.eval a₀ := by
      rw [hNn_eval]; linarith only [hNeps_nn, hNp_nn, hCf, hNn_t3, hNn_t4, hNn_t5]
    have hNn_ge_1 : 1 ≤ Nn.eval a₀ := by linarith only [hNn_ge_20]
    -- Cutpoint bounds: `cutPoint (-10) P₀ ∈ [1/2, 1]`, `cutPoint C_burn.Kh P₀ ∈ [1, 2]`, `cutPoint K_ef P₀ ≤ 2`
    let Q_gw : PosPoly := (PosPoly.linear (|innerC0| + 1) (max C.K (max C_burn.Kh K_ef) + 10) (by positivity)
      (by linarith only [hCK_pos, le_max_left C.K (max C_burn.Kh K_ef)])).mul
      (PosPoly.linear 1 4 one_pos (by norm_num))
    have hcut_small : ∀ Kval : ℝ, 0 ≤ Kval → Kval ≤ max C.K (max C_burn.Kh K_ef) →
        (Kval * Real.log P₀ + |innerC0|) / P₀ ≤ 1 / 4 := by
      intro Kval hK0 hKle
      have hgw := hβ_gw β_i hβgw
      have hlogP : Real.log P₀ ≤ a₀ := CF.hlogP
      have hnum : Kval * Real.log P₀ + |innerC0| ≤ Q_gw.eval a₀ := by
        dsimp only [Q_gw]
        rw [PosPoly.eval_mul, PosPoly.eval_linear, PosPoly.eval_linear]
        have h1 : Kval * Real.log P₀ + |innerC0| ≤ (|innerC0| + 1) + (max C.K (max C_burn.Kh K_ef) + 10) * a₀ := by
          have hlp : 0 ≤ Real.log P₀ := Real.log_nonneg hP1
          have h1a : Kval * Real.log P₀ ≤ (max C.K (max C_burn.Kh K_ef) + 10) * a₀ :=
            mul_le_mul (by linarith only [hKle]) hlogP hlp (by linarith only [hK0, hKle])
          linarith only [h1a]
        exact h1.trans (le_mul_of_one_le_right (by positivity) (by linarith only [ha0]))
      have hdiv : (Kval * Real.log P₀ + |innerC0|) / P₀ ≤ Q_gw.eval a₀ * β_i ^ (-(1 : ℝ)) := by
        rw [div_eq_mul_inv, Real.rpow_neg_one]
        exact mul_le_mul hnum (inv_anti₀ hβpos CF.hPβ) (inv_nonneg.mpr hP0.le) (Q_gw.eval_nonneg ha0.le)
      exact hdiv.trans hgw
    have hgw_strip : ∀ Kval : ℝ, 0 ≤ Kval → Kval ≤ max C.K (max C_burn.Kh K_ef) →
        ∀ x ≥ cutPoint (-Kval) P₀, gw a₀ x ≤ 2 * Np.eval a₀ / P₀ := by
      intro Kval hK0 hKle x hx
      have hgw := hβ_gw β_i hβgw
      have hlogP : Real.log P₀ ≤ a₀ := CF.hlogP
      have h1x : 1 - x ≤ (Kval * Real.log P₀ + |innerC0|) / P₀ := by
        unfold cutPoint at hx
        have h1 : (Kval * Real.log P₀ + innerC0) / P₀ ≤ (Kval * Real.log P₀ + |innerC0|) / P₀ :=
          div_le_div_of_nonneg_right (by linarith only [le_abs_self innerC0]) hP0.le
        have : -Kval * Real.log P₀ - innerC0 = -(Kval * Real.log P₀ + innerC0) := by ring
        rw [this, neg_div] at hx; linarith only [hx, h1]
      have ha_diff : a₀ * (1 - x ^ 2) / 2 ≤ 1 / 2 := by
        rcases le_or_gt 1 x with hge1 | hlt1
        · have h1m : 1 - x ^ 2 ≤ 0 := by nlinarith only [hge1]
          nlinarith only [h1m, ha0]
        · have hpos_1mx : 0 ≤ 1 - x := by linarith only [hlt1]
          have h1px : 1 + x ≤ 2 := by linarith only [hlt1]
          have h2 : a₀ * (1 - x ^ 2) / 2 ≤ a₀ * (Kval * Real.log P₀ + |innerC0|) / P₀ := by
            have h3 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
            rw [h3]
            have h4 : (1 - x) * (1 + x) ≤ 2 * ((Kval * Real.log P₀ + |innerC0|) / P₀) := by
              nlinarith only [hpos_1mx, h1px, h1x]
            have h5 := mul_le_mul_of_nonneg_left h4 ha0.le
            linarith only [h5, show a₀ * (2 * ((Kval * Real.log P₀ + |innerC0|) / P₀)) / 2 =
              a₀ * (Kval * Real.log P₀ + |innerC0|) / P₀ by ring]
          have hnum : a₀ * (Kval * Real.log P₀ + |innerC0|) ≤ Q_gw.eval a₀ := by
            dsimp only [Q_gw]
            rw [PosPoly.eval_mul, PosPoly.eval_linear, PosPoly.eval_linear]
            have h3 : Kval * Real.log P₀ + |innerC0| ≤ (|innerC0| + 1) + (max C.K (max C_burn.Kh K_ef) + 10) * a₀ := by
              have hlp : 0 ≤ Real.log P₀ := Real.log_nonneg hP1
              have h3a : Kval * Real.log P₀ ≤ (max C.K (max C_burn.Kh K_ef) + 10) * a₀ :=
                mul_le_mul (by linarith only [hKle]) hlogP hlp (by linarith only [hK0, hKle])
              linarith only [h3a]
            have h4 : a₀ ≤ 1 + 4 * a₀ := by linarith only [ha0]
            calc a₀ * (Kval * Real.log P₀ + |innerC0|)
                = (Kval * Real.log P₀ + |innerC0|) * a₀ := mul_comm _ _
              _ ≤ ((|innerC0| + 1) + (max C.K (max C_burn.Kh K_ef) + 10) * a₀) * (1 + 4 * a₀) :=
                  mul_le_mul h3 h4 ha0.le (by positivity)
          have hdiv : a₀ * (Kval * Real.log P₀ + |innerC0|) / P₀ ≤ 1 / 4 := by
            rw [div_eq_mul_inv]
            refine (mul_le_mul hnum (inv_anti₀ hβpos CF.hPβ) (inv_nonneg.mpr hP0.le) (Q_gw.eval_nonneg ha0.le)).trans ?_
            rwa [← Real.rpow_neg_one]
          linarith only [h2, hdiv]
      have hgw_rat : gw a₀ x ≤ 2 * gw a₀ 1 := by
        unfold gw
        have he1 : Real.exp (-(a₀ * x ^ 2) / 2) = Real.exp (a₀ * (1 - x ^ 2) / 2) * Real.exp (-(a₀ * 1 ^ 2) / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [he1]
        have he2 : Real.exp (a₀ * (1 - x ^ 2) / 2) ≤ 2 := by
          refine (Real.exp_le_exp.mpr ha_diff).trans ?_
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          exact le_of_sq_le_sq (by rw [hsq]; linarith only [Real.exp_one_lt_d9]) (by norm_num)
        exact mul_le_mul_of_nonneg_right he2 (Real.exp_pos _).le
      have hH1_gw : gw a₀ 1 ≤ Np.eval a₀ / P₀ := by
        rw [le_div_iff₀' hP0]; exact hPH.1.2.1
      calc gw a₀ x ≤ 2 * gw a₀ 1 := hgw_rat
        _ ≤ 2 * (Np.eval a₀ / P₀) := mul_le_mul_of_nonneg_left hH1_gw two_pos.le
        _ = 2 * Np.eval a₀ / P₀ := by ring
    have hlogP_ge10 : 10 ≤ Real.log P₀ := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 10) (exp_ten_le_10_pow_8.trans hP8)
    have hζ_lt_1 : cutPoint (-10) P₀ < 1 := by
      unfold cutPoint
      have hc0 : |innerC0| ≤ 2 := abs_innerC0_le_two
      have hnum : -10 * Real.log P₀ - innerC0 < 0 := by linarith only [(abs_le.mp hc0).1, hlogP_ge10]
      linarith only [div_neg_of_neg_of_pos hnum hP0]
    have hbh_gt_1 : 1 ≤ cutPoint C_burn.Kh P₀ := by
      unfold cutPoint
      have hKh2 : 3 ≤ C_burn.Kh := by rw [hCburn_Kh]; linarith only [C.hKf, le_max_left (2 * C.Kf + 3) (20 / cf + 2)]
      have hc0 : |innerC0| ≤ 2 := abs_innerC0_le_two
      have hnum : 0 ≤ C_burn.Kh * Real.log P₀ - innerC0 := by nlinarith only [hKh2, (abs_le.mp hc0).2, hlogP_ge10]
      linarith only [div_nonneg hnum hP0.le]
    have hbh_le_2 : cutPoint C_burn.Kh P₀ ≤ 2 := by
      have h1 := hcut_small C_burn.Kh hCburn_Kh_nn (le_trans (le_max_left _ _) (le_max_right _ _))
      unfold cutPoint
      have h2 : (C_burn.Kh * Real.log P₀ - innerC0) / P₀ ≤ (C_burn.Kh * Real.log P₀ + |innerC0|) / P₀ :=
        div_le_div_of_nonneg_right (by linarith only [neg_abs_le innerC0]) hP0.le
      linarith only [h1, h2]
    have hXi_ge_4 : 4 ≤ (y.state 0).Xi ρ C.R := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hXi_ge)
    have hXi_ge_Xc1 : C.Xc + 1 ≤ (y.state 0).Xi ρ C.R := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hXi_ge)
    -- Reusable helpers for `hot_yh_lo_and_lawQB`, `hot_fuel_le_Fbar`, `profSqrtEF_xNorm_bound`
    have hR_log : Real.log (3 * C.R + 2) + 20 ≤ Real.log β_i := by
      have h1 : Real.exp (Real.log (3 * C.R + 2) + 20) ≤ β_i :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hβaux)))
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
    have hB36 : 36 ≤ B₀ := by
      have h1' := hβ_Blog β_i hβBlog; rw [PosPoly.eval_linear] at h1'
      have h2' := mul_le_mul_of_nonneg_right h1' (Real.rpow_pos_of_pos hβpos (pExp ρ)).le
      rw [mul_assoc, ← Real.rpow_add hβpos, neg_add_cancel, Real.rpow_zero, mul_one] at h2'
      linarith only [h2', hB_lo, ha1]
    have hηh_log : |ηh| + 10 ≤ Real.log P₀ := by
      have h1 : Real.exp (max (|ηh| + 10) (20 / cf + 10)) ≤ β_i :=
        le_trans (le_max_left _ _) ((le_max_left _ _).trans hβaux)
      have h2 := Real.log_le_log (Real.exp_pos _) (h1.trans CF.hPβ)
      rw [Real.log_exp] at h2; exact (le_max_left _ _).trans h2
    -- Prove `NonlinearInputsN1_N5` at `y.state 0` for `C_burn`
    refine ⟨?_, ?_, ?_⟩
    · have ha_st : (y.state 0).a ν = a₀ := by unfold ChartState.a ChartTraj.state; rw [hyβ]
      have hP_st : (y.state 0).P ν = P₀ := by unfold ChartState.P ChartTraj.state; rw [hyβ]
      have hμ_st : (y.state 0).mu ν = μ₀ := by unfold ChartState.mu ChartTraj.state; rw [hyβ]
      have hβ_st : (y.state 0).β = β_i := hyβ
      dsimp only [NonlinearInputsN1_N5]
      rw [ha_st, hP_st, hμ_st, hβ_st, hCburn_Kc, hCburn_R]
      refine ⟨⟨le_rfl, ?_⟩, ?_, ?_, ?_, ?_⟩
      · -- (N1) Cold `x ∈ Icc 0 (cutPoint (-10) P₀)`
        intro x hx
        have hx_le1 : x ≤ 1 := hx.2.trans hζ_lt_1.le
        have hx_Xi : x ≤ (y.state 0).Xi ρ C.R := hx_le1.trans (by linarith)
        have hz_eq := hraw_eq_z x ⟨hx.1, hx_Xi⟩
        -- (N1.1) `|v x| ≤ Nn * Δ₀ * (1 + d x)`
        have hN1_v : |(y.state 0).rawZv ν ρ T x| ≤ Nn.eval a₀ * Δ₀ * (1 + (sSup (profW ν β_i '' Ici 0) - profW ν β_i x)) := by
          rw [hz_eq.2]
          have hd_nn : 0 ≤ sSup (profW ν β_i '' Ici 0) - profW ν β_i x := by
            rw [hwf_eq]; exact CF.hd0 x
          have hzv : |z.2 x| ≤ epsStar * Δ₀ * (1 + (sSup (profW ν β_i '' Ici 0) - profW ν β_i x)) := by
            by_cases hxc : x ≤ cutPoint (-C.K) P₀
            · exact (hcold_z x ⟨hx.1, hxc⟩).1
            · have hη_le : |etaCoord P₀ x| ≤ C.K * Real.log P₀ := by
                have hgt : cutPoint (-C.K) P₀ < x := not_le.mp hxc
                rw [abs_le]; constructor
                · unfold cutPoint at hgt; unfold etaCoord
                  have h1 := (div_lt_iff₀ hP0).mp (by linarith only [hgt] : (-C.K * Real.log P₀ - innerC0) / P₀ < x - 1)
                  linarith only [h1]
                · have h1 : x ≤ 1 := hx_le1
                  unfold etaCoord
                  have hc0 : |innerC0| ≤ 2 := abs_innerC0_le_two
                  have hK1 : 1 ≤ C.K := by linarith only [C.hK_ge_Kf, C.hKf]
                  have hneg : P₀ * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hP0.le (by linarith only [h1])
                  nlinarith only [(abs_le.mp hc0).2, hK1, hlogP_ge10, hneg]
              have hst := (hstrip_z x hx.1 hη_le).1
              have h2 : |z.2 x| ≤ epsStar * Δ₀ := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hst
              exact h2.trans (le_mul_of_one_le_right (mul_nonneg heps_nn hΔ0.le) (by linarith only [hd_nn]))
          refine hzv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hΔ0.le) (by linarith only [hd_nn]))
          exact heps_le.trans hNn_ge_Neps
        -- (N1.2) `d x ≤ Nn * P₀`
        have hN1_d : sSup (profW ν β_i '' Ici 0) - profW ν β_i x ≤ Nn.eval a₀ * P₀ := by
          rw [hwf_eq]
          have hsh := (CF.hshape x (by rw [abs_of_nonneg hx.1]; exact hx_le1)).2
          have hdep := CF.hdepth0 x ⟨hx.1, hx_le1⟩
          rw [abs_of_nonneg hx.1] at hsh
          change refWmax canonK canonK' ν β_i - profW ν β_i x ≤ depth a₀ 1 x + 10 at hsh
          change depth a₀ 1 x ≤ P₀ at hdep
          have hd_le : refWmax canonK canonK' ν β_i - profW ν β_i x ≤ P₀ + 10 := by linarith only [hsh, hdep]
          nlinarith only [hd_le, hNn_ge_20, hP1]
        -- (N1.3) `gwNu a₀ ν x * |deriv u x| ≤ Nn * μ₀ * P₀ * Δ₀`
        have hN1_du : gwNu a₀ ν x * |deriv ((y.state 0).rawZu ν ρ F) x| ≤ Nn.eval a₀ * μ₀ * P₀ * Δ₀ := by
          rcases eq_or_lt_of_le hx.1 with rfl | hx_gt0
          · -- At `x = 0`, `rawZu` is even, hence `deriv rawZu 0 = 0`!
            have heven : ∀ r, (y.state 0).rawZu ν ρ F (-r) = (y.state 0).rawZu ν ρ F r := by
              intro r
              unfold ChartState.rawZu
              change (y.state 0).q * ν * F (y.τ 0) ((y.state 0).lam ρ * (-r)) - profF ν (y.β 0) (-r) =
                (y.state 0).q * ν * F (y.τ 0) ((y.state 0).lam ρ * r) - profF ν (y.β 0) r
              rw [hF0_eq, hF0_eq, hyβ]
              have hF_ev : familyF0 Φ.PF ρ C χ β_i K₀ hβ_i α ((y.state 0).lam ρ * (-r)) =
                  familyF0 Φ.PF ρ C χ β_i K₀ hβ_i α ((y.state 0).lam ρ * r) := by
                rw [mul_neg]; exact hAdmF.even _
              have hp_ev : profF ν β_i (-r) = profF ν β_i r := by unfold profF; rw [abs_neg]
              rw [hF_ev, hp_ev]
            have hd0 : deriv ((y.state 0).rawZu ν ρ F) 0 = 0 := by
              by_cases hd : DifferentiableAt ℝ ((y.state 0).rawZu ν ρ F) 0
              · have h1 := hd.hasDerivAt
                have h2 : HasDerivAt (fun r => (y.state 0).rawZu ν ρ F (-r))
                    (-deriv ((y.state 0).rawZu ν ρ F) 0) 0 := by
                  simpa only [Function.comp_def, neg_zero, mul_neg_one] using h1.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
                have h3 : (fun r => (y.state 0).rawZu ν ρ F (-r)) = (y.state 0).rawZu ν ρ F :=
                  funext heven
                rw [h3] at h2
                have heq := h1.unique h2
                linarith only [heq]
              · exact deriv_zero_of_not_differentiableAt hd
            rw [hd0, abs_zero, mul_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg (Nn.eval_nonneg ha0.le) CF.hmu.le) hP0.le) hΔ0.le
          have hdu_eq : deriv ((y.state 0).rawZu ν ρ F) x = deriv z.1 x := by
            have hxlt : x < (y.state 0).Xi ρ C.R := lt_of_le_of_lt hx_le1 (by linarith only [hXi_ge_4])
            have hev : (y.state 0).rawZu ν ρ F =ᶠ[𝓝 x] z.1 :=
              Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hx_gt0, hxlt⟩) fun r hr =>
                (hraw_eq_z r ⟨hr.1.le, hr.2.le⟩).1
            exact hev.deriv_eq
          rw [hdu_eq]
          by_cases hxc : x ≤ cutPoint (-C.K) P₀
          · refine (hcold_z x ⟨hx.1, hxc⟩).2.1.trans ?_
            have h1 : epsStar ≤ Nn.eval a₀ := heps_le.trans hNn_ge_Neps
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 CF.hmu.le) hP0.le) hΔ0.le
          · have hgt : cutPoint (-C.K) P₀ < x := not_le.mp hxc
            have hη_le : |etaCoord P₀ x| ≤ C.K * Real.log P₀ := by
              rw [abs_le]; constructor
              · unfold cutPoint at hgt; unfold etaCoord
                have h1 := (div_lt_iff₀ hP0).mp (by linarith only [hgt] : (-C.K * Real.log P₀ - innerC0) / P₀ < x - 1)
                linarith only [h1]
              · unfold etaCoord
                have hc0 : |innerC0| ≤ 2 := abs_innerC0_le_two
                have hK1 : 1 ≤ C.K := by linarith only [C.hK_ge_Kf, C.hKf]
                have hneg : P₀ * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hP0.le (by linarith only [hx_le1])
                nlinarith only [(abs_le.mp hc0).2, hK1, hlogP_ge10, hneg]
            have hdz : |deriv z.1 x| ≤ N_adm.eval a₀ * epsStar * P₀ * Δ₀ :=
              le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hstrip_z x hx.1 hη_le).2
            -- `gwNu a₀ ν x = (gw a₀ x) ^ (ν⁻¹) ≤ (2 * Np / P₀) ^ (ν⁻¹) ≤ 4 * Np^2 * P₀^(-ν⁻¹) ≤ 4 * Np^3 * μ₀`
            have hgw_x : gw a₀ x ≤ 2 * Np.eval a₀ / P₀ :=
              hgw_strip C.K (by linarith only [C.hK_ge_Kf, C.hKf]) (le_max_left _ _) x hgt.le
            have hL1 : 1 ≤ ν⁻¹ := (one_le_inv₀ hν0).mpr hν2.le
            have hL2 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν12]
            have hgwNu_eq : gwNu a₀ ν x = gw a₀ x ^ ν⁻¹ := by
              unfold gwNu gw
              rw [← Real.exp_mul]; congr 1; ring
            have hgwNu_le : gwNu a₀ ν x ≤ 4 * Np.eval a₀ ^ 3 * μ₀ := by
              rw [hgwNu_eq]
              have h1 : gw a₀ x ^ ν⁻¹ ≤ (2 * Np.eval a₀ / P₀) ^ ν⁻¹ :=
                Real.rpow_le_rpow (gw_pos a₀ x).le hgw_x (by positivity)
              have h2 : (2 * Np.eval a₀ / P₀) ^ ν⁻¹ = (2 * Np.eval a₀) ^ ν⁻¹ * P₀ ^ (-ν⁻¹) := by
                rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hP0.le),
                  Real.inv_rpow hP0.le, Real.rpow_neg hP0.le]
              have h3 : (2 * Np.eval a₀) ^ ν⁻¹ ≤ 4 * Np.eval a₀ ^ 2 := by
                have hNp1 : 1 ≤ 2 * Np.eval a₀ := by
                  have hlo := hPH.1.1; have hhi := hPH.1.2.1
                  have hNp_ge1 : 1 ≤ Np.eval a₀ := by
                    have hpos : 0 < Np.eval a₀ := Np.eval_pos ha0.le
                    have hprod : (Np.eval a₀)⁻¹ ≤ Np.eval a₀ := hlo.trans hhi
                    have hsq1 : 1 ≤ Np.eval a₀ ^ 2 := by
                      have hm := mul_le_mul_of_nonneg_left hprod hpos.le
                      rwa [mul_inv_cancel₀ hpos.ne', ← sq] at hm
                    nlinarith only [hsq1, hpos]
                  linarith only [hNp_ge1]
                calc (2 * Np.eval a₀) ^ ν⁻¹ ≤ (2 * Np.eval a₀) ^ (2 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le hNp1 hL2
                  _ = 4 * Np.eval a₀ ^ 2 := by norm_cast; ring
              have h4 : P₀ ^ (-ν⁻¹) ≤ Np.eval a₀ * μ₀ := by
                have := hPH.1.2.2.1
                have hpos : 0 < Np.eval a₀ := Np.eval_pos ha0.le
                have hmul := mul_le_mul_of_nonneg_left this hpos.le
                rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
              calc gw a₀ x ^ ν⁻¹ ≤ (2 * Np.eval a₀) ^ ν⁻¹ * P₀ ^ (-ν⁻¹) := by rw [← h2]; exact h1
                _ ≤ (4 * Np.eval a₀ ^ 2) * (Np.eval a₀ * μ₀) :=
                    mul_le_mul h3 h4 (Real.rpow_nonneg hP0.le _) (by positivity)
                _ = 4 * Np.eval a₀ ^ 3 * μ₀ := by ring
            have hmu_nn : 0 ≤ μ₀ := CF.hmu.le
            have hmul := mul_le_mul hgwNu_le hdz (abs_nonneg _) (by positivity)
            refine hmul.trans ?_
            have hcoef : 4 * Np.eval a₀ ^ 3 * (N_adm.eval a₀ * epsStar) ≤ Nn.eval a₀ := by
              have h1 : 4 * Np.eval a₀ ^ 3 * (N_adm.eval a₀ * epsStar) ≤
                  8 * (Np.eval a₀ ^ 3 * (N_adm.eval a₀ * N_eps.eval a₀)) := by
                have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heps_le hNadm_nn)
                  (by positivity : 0 ≤ 4 * Np.eval a₀ ^ 3)
                have hnn : 0 ≤ Np.eval a₀ ^ 3 * (N_adm.eval a₀ * N_eps.eval a₀) := by positivity
                linarith only [hm, hnn]
              exact h1.trans hNn_ge_t3
            calc 4 * Np.eval a₀ ^ 3 * μ₀ * (N_adm.eval a₀ * epsStar * P₀ * Δ₀)
                = (4 * Np.eval a₀ ^ 3 * (N_adm.eval a₀ * epsStar)) * μ₀ * P₀ * Δ₀ := by ring
              _ ≤ Nn.eval a₀ * μ₀ * P₀ * Δ₀ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hmu_nn) hP0.le) hΔ0.le
        -- (N1.4) `E x ≤ P₀ ^ (-4)` on `Icc 0 (cutPoint (-10) P₀)`
        have hN1_E : profEvalE ν β_i x ≤ P₀ ^ (-(4 : ℝ)) := by
          have hζ_eq : cutPoint (-10) P₀ = coldZeta 10 a₀ := by
            unfold cutPoint coldZeta
            change 1 + (-10 * Real.log P₀ - innerC0) / P₀ = 1 - (10 * Real.log P₀ + innerC0) / P₀
            ring
          have hsh := (CF.hshape x (by rw [abs_of_nonneg hx.1]; exact hx_le1)).1
          rw [abs_of_nonneg hx.1] at hsh
          change depth a₀ 1 x - 13 ≤ refWmax canonK canonK' ν β_i - profW ν β_i x at hsh
          have hdep_ge : depth a₀ 1 (cutPoint (-10) P₀) ≤ depth a₀ 1 x :=
            depth_anti ha0.le hx.1 hx.2
          have hedge : 10 * Real.log P₀ + innerC0 - 1 ≤ depth a₀ 1 (coldZeta 10 a₀) := CF.hedge.1
          rw [← hζ_eq] at hedge
          have hc0 : |innerC0| ≤ 2 := abs_innerC0_le_two
          have hd_ge : 10 * Real.log P₀ - 17 ≤ refWmax canonK canonK' ν β_i - profW ν β_i x := by
            linarith only [hsh, hdep_ge, hedge, (abs_le.mp hc0).1]
          have hE_eq : profEvalE ν β_i x = Real.exp (refWmax canonK canonK' ν β_i) *
              Real.exp (-(refWmax canonK canonK' ν β_i - profW ν β_i x)) := by
            unfold profEvalE; rw [← Real.exp_add]; congr 1; ring
          rw [hE_eq]
          have h1 : Real.exp (-(refWmax canonK canonK' ν β_i - profW ν β_i x)) ≤
              Real.exp 17 * P₀ ^ (-(10 : ℝ)) := by
            rw [Real.rpow_def_of_pos hP0, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith only [hd_ge])
          have h2 : 2 * Real.exp 17 ≤ P₀ ^ (4 : ℝ) :=
            exp_seventeen_le.trans (Real.rpow_le_rpow (by positivity) hP8 (by norm_num))
          have h3 : (2 * P₀ ^ 2) * (Real.exp 17 * P₀ ^ (-(10 : ℝ))) ≤ P₀ ^ (-(4 : ℝ)) := by
            have heq : (2 * P₀ ^ 2) * (Real.exp 17 * P₀ ^ (-(10 : ℝ))) =
                (2 * Real.exp 17) * P₀ ^ (-(8 : ℝ)) := by
              have hp2 : P₀ ^ (2 : ℕ) * P₀ ^ (-(10 : ℝ)) = P₀ ^ (-(8 : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_add hP0]; norm_num
              calc (2 * P₀ ^ 2) * (Real.exp 17 * P₀ ^ (-(10 : ℝ)))
                  = (2 * Real.exp 17) * (P₀ ^ (2 : ℕ) * P₀ ^ (-(10 : ℝ))) := by ring
                _ = _ := by rw [hp2]
            rw [heq]
            have hm := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hP0.le (-(8 : ℝ)))
            rwa [← Real.rpow_add hP0, show (4 : ℝ) + -(8 : ℝ) = -(4 : ℝ) by norm_num] at hm
          exact (mul_le_mul CF.hEmax h1 (Real.exp_pos _).le (by positivity)).trans h3
        exact ⟨hN1_v, hN1_d, hN1_du, hN1_E⟩
      · -- (N2) Strip `x ∈ Icc (cutPoint (-10) P₀) (cutPoint C_burn.Kh P₀)`
        intro x hx
        have hx0 : 0 ≤ x := by
          have h1 := hcut_small 10 (by norm_num) (by
            have hK10 : 10 ≤ C.K := by
              linarith only [C.hH, C.hKin_gt_prof, C.hM_gt_Kin, C.hK_ge_M, abs_nonneg innerC0]
            exact hK10.trans (le_max_left _ _))
          unfold cutPoint at hx
          have h2 : (-10 * Real.log P₀ - innerC0) / P₀ ≥ -((10 * Real.log P₀ + |innerC0|) / P₀) := by
            rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith only [le_abs_self innerC0]) hP0.le
          linarith only [hx.1, h1, h2]
        have hx_le2 : x ≤ 2 := hx.2.trans hbh_le_2
        have hx_Xi : x ≤ (y.state 0).Xi ρ C.R := hx_le2.trans (by linarith only [hXi_ge_4])
        have hz_eq := hraw_eq_z x ⟨hx0, hx_Xi⟩
        -- (N2.1) `|u x| + |v x| ≤ Nn * Δ₀`
        have hN2_uv : |(y.state 0).rawZu ν ρ F x| + |(y.state 0).rawZv ν ρ T x| ≤ Nn.eval a₀ * Δ₀ := by
          rw [hz_eq.1, hz_eq.2]
          by_cases hxZ : x ≤ cutPoint C.K P₀
          · have hη_le : |etaCoord P₀ x| ≤ C.K * Real.log P₀ := by
              rw [abs_le]; constructor
              · have hK10 : 10 ≤ C.K := by
                  linarith only [C.hH, C.hKin_gt_prof, C.hM_gt_Kin, C.hK_ge_M, abs_nonneg innerC0]
                have h1 : cutPoint (-C.K) P₀ ≤ cutPoint (-10) P₀ :=
                  cutPoint_mono hP1 (by linarith only [hK10])
                have h2 : cutPoint (-C.K) P₀ ≤ x := h1.trans hx.1
                unfold cutPoint at h2; unfold etaCoord
                have h3 := (div_le_iff₀ hP0).mp (by linarith only [h2] : (-C.K * Real.log P₀ - innerC0) / P₀ ≤ x - 1)
                linarith only [h3]
              · unfold cutPoint at hxZ; unfold etaCoord
                have h3 := (le_div_iff₀ hP0).mp (by linarith only [hxZ] : x - 1 ≤ (C.K * Real.log P₀ - innerC0) / P₀)
                linarith only [h3]
            refine (hstrip_z x hx0 hη_le).1.trans (mul_le_mul_of_nonneg_right ?_ hΔ0.le)
            exact heps_le.trans hNn_ge_Neps
          · have hxZ_ge : cutPoint C.K P₀ ≤ x := le_of_not_ge hxZ
            have hη_ge : 2 * C.Kf * Real.log P₀ + 2 ≤ etaCoord P₀ x := by
              have h1 : C.K * Real.log P₀ ≤ etaCoord P₀ x := by
                unfold cutPoint at hxZ_ge; unfold etaCoord
                have h2 := (div_le_iff₀ hP0).mp (by linarith only [hxZ_ge] : (C.K * Real.log P₀ - innerC0) / P₀ ≤ x - 1)
                linarith only [h2]
              have hK_ge : 8 * C.Kf + 8 ≤ C.K := C.hK_ge_Kf
              nlinarith only [h1, hK_ge, C.hKf, hlogP_ge10]
            rw [hhot_z1 x hx0 hη_ge, abs_zero, zero_add]
            refine (hhot_z2 x hxZ_ge).1.trans (mul_le_mul_of_nonneg_right ?_ hΔ0.le)
            have h1 : N_adm.eval a₀ * epsStar ≤ (N_adm.eval a₀ + 2) * N_eps.eval a₀ := by
              nlinarith only [heps_le, hNadm_nn, hNeps_nn]
            exact h1.trans hNn_ge_t4
        -- (N2.2) `gw a₀ x ≤ Nn / P₀`
        have hN2_gw : gw a₀ x ≤ Nn.eval a₀ / P₀ := by
          have hK10 : 10 ≤ C.K := by
            linarith only [C.hH, C.hKin_gt_prof, C.hM_gt_Kin, C.hK_ge_M, abs_nonneg innerC0]
          have h1 := hgw_strip 10 (by norm_num) (hK10.trans (le_max_left _ _)) x hx.1
          exact h1.trans (div_le_div_of_nonneg_right (by linarith only [hNn_ge_4Np, hNp_nn]) hP0.le)
        -- (N2.3) `E x ≤ Nn * P₀ ^ 2`
        have hN2_E : profEvalE ν β_i x ≤ Nn.eval a₀ * P₀ ^ 2 := by
          have hd := CF.hd0 x; change 0 ≤ refWmax canonK canonK' ν β_i - profW ν β_i x at hd
          have hE2 : profEvalE ν β_i x ≤ 2 * P₀ ^ 2 := by
            unfold profEvalE; exact (Real.exp_le_exp.mpr (by linarith only [hd])).trans CF.hEmax
          nlinarith only [hE2, hNn_ge_20, sq_nonneg P₀]
        -- (N2.4) `f x ≤ Nn`
        have hN2_f : profF ν β_i x ≤ Nn.eval a₀ := by
          by_cases hxZ : x ≤ cutPoint C.K P₀
          · have hη_le : |etaCoord P₀ x| ≤ C.K * Real.log P₀ := by
              rw [abs_le]; constructor
              · have hK10 : 10 ≤ C.K := by
                  linarith only [C.hH, C.hKin_gt_prof, C.hM_gt_Kin, C.hK_ge_M, abs_nonneg innerC0]
                have h2 : cutPoint (-C.K) P₀ ≤ x := (cutPoint_mono hP1 (by linarith only [hK10])).trans hx.1
                unfold cutPoint at h2; unfold etaCoord
                have h3 := (div_le_iff₀ hP0).mp (by linarith only [h2] : (-C.K * Real.log P₀ - innerC0) / P₀ ≤ x - 1)
                linarith only [h3]
              · unfold cutPoint at hxZ; unfold etaCoord
                have h3 := (le_div_iff₀ hP0).mp (by linarith only [hxZ] : x - 1 ≤ (C.K * Real.log P₀ - innerC0) / P₀)
                linarith only [h3]
            have h2 := (abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hPH.2.1 x hx0 hη_le))).2
            have hth := innerTheta_le_one_add_abs (etaCoord P₀ x)
            have hη_bd : |etaCoord P₀ x| ≤ max 10 C_burn.Kh * Real.log P₀ := by
              rw [abs_le]; constructor
              · have h1 := hx.1; unfold cutPoint at h1; unfold etaCoord
                have h2' := (div_le_iff₀ hP0).mp (by linarith only [h1] : (-10 * Real.log P₀ - innerC0) / P₀ ≤ x - 1)
                nlinarith only [h2', le_max_left (10 : ℝ) C_burn.Kh, Real.log_nonneg hP1]
              · have h1 := hx.2; unfold cutPoint at h1; unfold etaCoord
                have h2' := (le_div_iff₀ hP0).mp (by linarith only [h1] : x - 1 ≤ (C_burn.Kh * Real.log P₀ - innerC0) / P₀)
                nlinarith only [h2', le_max_right (10 : ℝ) C_burn.Kh, Real.log_nonneg hP1]
            have hlogP_a : Real.log P₀ ≤ a₀ := CF.hlogP
            have hNp_err : Np.eval a₀ * P₀⁻¹ * (1 + |etaCoord P₀ x|) ^ Np.deg ≤ 1 / 4 := by
              have hpk := hβ_pk β_i hβpk
              have h1 : 1 + |etaCoord P₀ x| ≤ 1 + (C.K + 1) * a₀ := by
                nlinarith only [hη_le, hlogP_a, ha0, show 0 ≤ C.K by linarith only [C.hK_ge_Kf, C.hKf]]
              have h2' : Np.eval a₀ * (1 + |etaCoord P₀ x|) ^ Np.deg ≤
                  (Np.mul ((PosPoly.linear 1 (C.K + 1) one_pos (by linarith only [C.hK_ge_Kf, C.hKf])).pow Np.deg)).eval a₀ := by
                rw [PosPoly.eval_mul, PosPoly.eval_pow, PosPoly.eval_linear]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 _) hNp_nn
              have h3' : Np.eval a₀ * P₀⁻¹ * (1 + |etaCoord P₀ x|) ^ Np.deg =
                  (Np.eval a₀ * (1 + |etaCoord P₀ x|) ^ Np.deg) * P₀⁻¹ := by ring
              rw [h3']
              refine (mul_le_mul h2' (inv_anti₀ hβpos CF.hPβ) (inv_nonneg.mpr hP0.le) (PosPoly.eval_nonneg _ ha0.le)).trans ?_
              rwa [← Real.rpow_neg_one]
            have hmax_le : max 10 C_burn.Kh ≤ C_burn.Kh + 10 := max_le (by linarith only [hCburn_Kh_nn]) (by linarith only [hCburn_Kh_nn])
            have hf_le : profF ν β_i x ≤ 2 + (C_burn.Kh + 10) * a₀ := by
              nlinarith only [h2, hth, hη_bd, hNp_err, hmax_le, hlogP_a, Real.log_nonneg hP1, hCburn_Kh_nn]
            exact hf_le.trans hNn_ge_Kh
          · have hxZ_ge : cutPoint C.K P₀ ≤ x := le_of_not_ge hxZ
            have hη_ge : ηh ≤ etaCoord P₀ x := by
              have h1 : C.K * Real.log P₀ ≤ etaCoord P₀ x := by
                unfold cutPoint at hxZ_ge; unfold etaCoord
                have h2 := (div_le_iff₀ hP0).mp (by linarith only [hxZ_ge] : (C.K * Real.log P₀ - innerC0) / P₀ ≤ x - 1)
                linarith only [h2]
              have hK1 : 1 ≤ C.K := by linarith only [C.hK_ge_Kf, C.hKf]
              have h2 : Real.log P₀ ≤ C.K * Real.log P₀ := le_mul_of_one_le_left (Real.log_nonneg hP1) hK1
              linarith only [le_abs_self ηh, hηh_log, h2, h1]
            have hf_le : profF ν β_i x ≤ Cf := by
              have h1 := (hPH.2.2.1.1 x hx0 hη_ge hx_le2).2
              have h2 : Real.exp (-(cf * (etaCoord P₀ x - ηh))) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith only [hcf_pos, hη_ge])
              nlinarith only [h1, h2, hCf]
            exact hf_le.trans hNn_ge_Cf
        exact ⟨hN2_uv, hN2_gw, hN2_E, hN2_f⟩
      · -- (N3) Hot `x ∈ Icc (cutPoint C_burn.Kh P₀) (2 * (y.state 0).Xi ρ C.R)`
        intro x hx
        have hx0 : 0 ≤ x := le_trans (by norm_num) (hbh_gt_1.trans hx.1)
        have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (hbh_gt_1.trans hx.1)
        have hη_ge_Kh : C_burn.Kh * Real.log P₀ ≤ etaCoord P₀ x := by
          have h1 := hx.1; unfold cutPoint at h1; unfold etaCoord
          have h2 := (div_le_iff₀ hP0).mp (by linarith only [h1] : (C_burn.Kh * Real.log P₀ - innerC0) / P₀ ≤ x - 1)
          linarith only [h2]
        have hz1_0 : z.1 x = 0 := by
          apply hhot_z1 x hx0
          have hKh_kf : 2 * C.Kf + 3 ≤ C_burn.Kh := by rw [hCburn_Kh]; exact le_max_left _ _
          nlinarith only [hKh_kf, hlogP_ge10, hη_ge_Kh]
        have hfull_eq : (y.state 0).fullFuel ν ρ F x = χ ((y.state 0).lam ρ * x) * profF ν β_i x := by
          have hu := (hraw_formula x hx0).1
          rw [hz1_0, add_zero] at hu
          unfold ChartState.rawZu at hu
          rw [hβ_st] at hu
          change (y.state 0).fullFuel ν ρ F x - profF ν β_i x = _ at hu
          linarith only [hu]
        have hT0_nn : 0 ≤ T (y.τ 0) ((y.state 0).lam ρ * x) := by
          rw [hT0_eq]; exact hAdmT.nonneg _
        have hF0_nn : 0 ≤ (y.state 0).fullFuel ν ρ F x := by
          unfold ChartState.fullFuel
          change 0 ≤ (y.state 0).q * ν * F (y.τ 0) ((y.state 0).lam ρ * x)
          rw [hF0_eq]
          have hqpos : 0 < (y.state 0).q := div_pos (by rw [ChartTraj.state, hyβ]; exact hβpos)
            (by rw [ChartTraj.state, hyK]; exact hK0_pos)
          exact mul_nonneg (mul_nonneg hqpos.le hν0.le) (hAdmF.nonneg _)
        set δ0 := Nδ.eval a₀ * Δ₀
        have hδ0_ge_Δ : Δ₀ ≤ δ0 := by
          have h1 : 1 ≤ Nδ.eval a₀ := by
            dsimp only [Nδ]; rw [PosPoly.eval_add, PosPoly.eval_const]
            linarith [((N_adm.add (PosPoly.const 1 one_pos)).mul N_eps).eval_nonneg ha0.le]
          exact le_mul_of_one_le_left hΔ0.le h1
        have hδ0_lo : M₀.coeff 0 * P₀ ^ (-(1 : ℝ)) ≤ δ0 := by
          have hM0_ge : M₀.coeff 0 ≤ M₀.eval a₀ := posPoly_coeff0_le_eval M₀ ha0.le
          have hp2 : pExp ρ ≤ 2 := by
            unfold pExp
            have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
            rw [div_le_iff₀ (by linarith only [hρ2])]; linarith only [hρ2]
          have h1 : β_i ^ (-(1 : ℝ)) ≤ β_i ^ (1 - pExp ρ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [CF.hβ]) (by linarith only [hp2])
          have h2 : P₀ ^ (-(1 : ℝ)) ≤ β_i ^ (-(1 : ℝ)) := by
            rw [Real.rpow_neg_one, Real.rpow_neg_one]; exact inv_anti₀ hβpos CF.hPβ
          have h3 : M₀.coeff 0 * P₀ ^ (-(1 : ℝ)) ≤ Δ₀ := by
            unfold Δ₀ deltaScale
            exact mul_le_mul hM0_ge (h2.trans h1) (Real.rpow_nonneg hP0.le _) (M₀.eval_nonneg ha0.le)
          exact h3.trans hδ0_ge_Δ
        have hst_Xi_eq : ({ β := β_i, K := K₀, h := y.h 0, k := 0, τ := 0 } : ChartState).Xi ρ C.R =
            (y.state 0).Xi ρ C.R := by
          unfold ChartState.Xi ChartState.lam ChartTraj.state; dsimp only; rw [hyβ, hyK]
        have hst_yh_eq : ({ β := β_i, K := K₀, h := y.h 0, k := 0, τ := 0 } : ChartState).yh ν x =
            (y.state 0).yh ν x := by
          unfold ChartState.yh ChartState.Wh ChartTraj.state; dsimp only; rw [hyβ]
        have hf_le_Fbar : profF ν β_i x ≤
            1 * a₀ * δ0 ^ 2 * P₀ ^ (-(C_burn.Jf : ℝ)) *
              (profEvalE ν β_i x * Real.exp (lawQB ρ B₀ ((y.state 0).yh ν x)))⁻¹ *
              √(cutPoint C_burn.Kh P₀ / x) := by
          rw [hCburn_Jf, hB0_eq, ← hst_yh_eq]
          have haux : (1 / (M₀.coeff 0) ^ 2 + 100) * (10 ^ 6) * (Cf * Real.exp (cf * |ηh|) + 100) ≤ β_i :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans hβaux))
          have hKh_cf : 20 / cf ≤ C_burn.Kh := by rw [hCburn_Kh]; linarith only [le_max_right (2 * C.Kf + 3) (20 / cf + 2)]
          have hKh_ge1 : 1 ≤ C_burn.Kh := by rw [hCburn_Kh]; linarith only [C.hKf, le_max_left (2 * C.Kf + 3) (20 / cf + 2)]
          exact hot_fuel_le_Fbar hρ hCf hcf_pos hM0_c0 CF hPH hFA hhot_th hyh_14 hR_log (hB0_eq ▸ hB36)
            (hst_Xi_eq.symm ▸ hXi_ge_4) hηh_log hKh_cf hKh_ge1 hbh_gt_1 haux hδ0_lo x hx.1
            (hst_Xi_eq.symm ▸ hx.2)
        have hfull_le_Fbar : (y.state 0).fullFuel ν ρ F x ≤
            1 * a₀ * δ0 ^ 2 * P₀ ^ (-(C_burn.Jf : ℝ)) *
              (profEvalE ν β_i x * Real.exp (lawQB ρ B₀ ((y.state 0).yh ν x)))⁻¹ *
              √(cutPoint C_burn.Kh P₀ / x) := by
          rw [hfull_eq]
          have hf0 : 0 ≤ profF ν β_i x := (hFup.1 x hx0).1.le
          have h1 : χ ((y.state 0).lam ρ * x) * profF ν β_i x ≤ profF ν β_i x :=
            mul_le_of_le_one_left hf0 (hχ.2.2.1 _).2
          exact h1.trans hf_le_Fbar
        -- Hot `v` bounds: `-(Nn * δ0 * √(x / bh)) ≤ v x ≤ 2 * δ0`
        have hv_bds : -(Nn.eval a₀ * δ0 * √(x / cutPoint C_burn.Kh P₀)) ≤ (y.state 0).rawZv ν ρ T x ∧
            (y.state 0).rawZv ν ρ T x ≤ 2 * δ0 := by
          have hδ0_pos : 0 < δ0 := mul_pos (Nδ.eval_pos ha0.le) hΔ0
          have hNδ_ge : (N_adm.eval a₀ + 1) * N_eps.eval a₀ ≤ Nδ.eval a₀ := by
            dsimp only [Nδ]; rw [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
            linarith only []
          have hNn_ge1 : 1 ≤ Nn.eval a₀ := hNn_ge_1
          by_cases hxXi : x ≤ (y.state 0).Xi ρ C.R
          · rw [(hraw_eq_z x ⟨hx0, hxXi⟩).2]
            have hz2_bd : |z.2 x| ≤ δ0 := by
              by_cases hxZ : x ≤ cutPoint C.K P₀
              · have hη_le : |etaCoord P₀ x| ≤ C.K * Real.log P₀ := by
                  rw [abs_le]; constructor
                  · have h1 : cutPoint (-C.K) P₀ ≤ x :=
                      (cutPoint_mono hP1 (by linarith only [C.hK_ge_Kf, C.hKf, hCburn_Kh_nn])).trans hx.1
                    unfold cutPoint at h1; unfold etaCoord
                    have h2 := (div_le_iff₀ hP0).mp (by linarith only [h1] : (-C.K * Real.log P₀ - innerC0) / P₀ ≤ x - 1)
                    linarith only [h2]
                  · unfold cutPoint at hxZ; unfold etaCoord
                    have h2 := (le_div_iff₀ hP0).mp (by linarith only [hxZ] : x - 1 ≤ (C.K * Real.log P₀ - innerC0) / P₀)
                    linarith only [h2]
                have h1 : |z.2 x| ≤ epsStar * Δ₀ :=
                  le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hstrip_z x hx0 hη_le).1
                exact h1.trans (mul_le_mul_of_nonneg_right
                  (heps_le.trans (by nlinarith only [hNδ_ge, hNadm_nn, hNeps_nn])) hΔ0.le)
              · have h1 := (hhot_z2 x (le_of_not_ge hxZ)).1
                exact h1.trans (mul_le_mul_of_nonneg_right
                  ((mul_le_mul_of_nonneg_left heps_le hNadm_nn).trans (by nlinarith only [hNδ_ge, hNeps_nn])) hΔ0.le)
            have hsq1 : 1 ≤ √(x / cutPoint C_burn.Kh P₀) := by
              rw [← Real.sqrt_one]
              exact Real.sqrt_le_sqrt ((one_le_div (by linarith only [hbh_gt_1])).mpr hx.1)
            have hbig : δ0 ≤ Nn.eval a₀ * δ0 * √(x / cutPoint C_burn.Kh P₀) := by
              calc δ0 = 1 * δ0 * 1 := by ring
                _ ≤ Nn.eval a₀ * δ0 * √(x / cutPoint C_burn.Kh P₀) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right hNn_ge1 hδ0_pos.le) hsq1 zero_le_one (by positivity)
            exact ⟨by linarith only [(abs_le.mp hz2_bd).1, hbig], by linarith only [(abs_le.mp hz2_bd).2, hδ0_pos]⟩
          · -- `Xi < x ≤ 2 * Xi`: `z.2 x = 0`, `rawZv x = -(1 - χ(λ x)) * (ρ B₀ + yh x) ∈ [-(ρ B₀ + 6), 0]`!
            have hx_gtXi : (y.state 0).Xi ρ C.R < x := not_le.mp hxXi
            have hz2_0 : z.2 x = 0 := hz2_van x (le_trans hXi_ge_Xc1 hx_gtXi.le)
            have hv_eq := (hraw_formula x hx0).2
            rw [hz2_0, mul_zero, zero_sub] at hv_eq
            have hqTh : (y.state 0).q * (y.state 0).Theta ρ = (ρ : ℝ) * B₀ := by
              unfold ChartState.q ChartState.Theta ChartTraj.state
              dsimp only
              rw [hyβ, hyK, hB0_eq]; unfold chartB pExp
              have hρ1 : (0 : ℝ) < (ρ : ℝ) - 1 := by
                have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
                linarith only [this]
              have hu0 : 0 < β_i / ((ρ : ℝ) * K₀) := div_pos hβpos (mul_pos hρ0 hK0_pos)
              have h1 : β_i / K₀ = (ρ : ℝ) * (β_i / ((ρ : ℝ) * K₀)) := by field_simp [hρ0.ne', hK0_pos.ne']
              rw [h1, mul_assoc]
              congr 1
              calc (β_i / ((ρ : ℝ) * K₀)) * (β_i / ((ρ : ℝ) * K₀)) ^ (1 / ((ρ : ℝ) - 1))
                  = (β_i / ((ρ : ℝ) * K₀)) ^ (1 : ℝ) * (β_i / ((ρ : ℝ) * K₀)) ^ (1 / ((ρ : ℝ) - 1)) := by
                    rw [Real.rpow_one]
                _ = (β_i / ((ρ : ℝ) * K₀)) ^ (1 + 1 / ((ρ : ℝ) - 1)) := (Real.rpow_add hu0 _ _).symm
                _ = (β_i / ((ρ : ℝ) * K₀)) ^ ((ρ : ℝ) / ((ρ : ℝ) - 1)) := by
                    congr 1; field_simp [hρ1.ne']; ring
            obtain ⟨_, _, hyh_all⟩ := hot_yh_lo_and_lawQB hρ CF hhot_th hyh_14 hR_log (hB0_eq ▸ hB36)
              (hst_Xi_eq.symm ▸ hXi_ge_4)
            obtain ⟨hyh_hi, hyh_lo⟩ := hyh_all x (hbh_gt_1.trans hx.1) (hst_Xi_eq.symm ▸ hx.2)
            rw [hst_yh_eq] at hyh_hi hyh_lo
            rw [← hB0_eq] at hyh_lo
            have hsum_nn : 0 ≤ (y.state 0).q * (y.state 0).Theta ρ + (y.state 0).yh ν x := by
              rw [hqTh]
              have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
              nlinarith only [hρ2, hB0_pos, hyh_lo]
            have h1mχ : 0 ≤ 1 - χ ((y.state 0).lam ρ * x) ∧ 1 - χ ((y.state 0).lam ρ * x) ≤ 1 := by
              have := hχ.2.2.1 ((y.state 0).lam ρ * x); constructor <;> linarith only [this.1, this.2]
            rw [hv_eq]
            refine ⟨?_, by nlinarith only [h1mχ.1, hsum_nn, hδ0_pos]⟩
            have hsq_exp : Real.exp (B₀ / 8) / 2 ≤ √(x / cutPoint C_burn.Kh P₀) := by
              have h1 : Real.exp (B₀ / 4) / 2 ≤ x / cutPoint C_burn.Kh P₀ := by
                calc Real.exp (B₀ / 4) / 2 ≤ (y.state 0).Xi ρ C.R / 2 :=
                      div_le_div_of_nonneg_right hXi_exp two_pos.le
                  _ ≤ x / 2 := div_le_div_of_nonneg_right hx_gtXi.le two_pos.le
                  _ ≤ x / cutPoint C_burn.Kh P₀ :=
                      div_le_div_of_nonneg_left hx0 (by linarith only [hbh_gt_1]) hbh_le_2
              have h2 : (Real.exp (B₀ / 8) / 2) ^ 2 ≤ Real.exp (B₀ / 4) / 2 := by
                have h2a : (Real.exp (B₀ / 8) / 2) ^ 2 = Real.exp (B₀ / 4) / 4 := by
                  rw [div_pow, ← Real.exp_nat_mul]
                  have he : (2 : ℕ) * (B₀ / 8) = B₀ / 4 := by push_cast; ring
                  rw [he]; norm_num
                rw [h2a]
                linarith only [Real.exp_pos (B₀ / 4)]
              exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; exact h2.trans h1)
                (Real.sqrt_nonneg _)
            have hδ0_β : M₀.coeff 0 * β_i ^ (-(1 : ℝ)) ≤ δ0 := by
              have hp2 : pExp ρ ≤ 2 := by
                unfold pExp; have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
                rw [div_le_iff₀ (by linarith only [hρ2])]; linarith only [hρ2]
              have h1 : M₀.coeff 0 * β_i ^ (-(1 : ℝ)) ≤ Δ₀ := by
                unfold Δ₀ deltaScale
                exact mul_le_mul (posPoly_coeff0_le_eval M₀ ha0.le)
                  (Real.rpow_le_rpow_of_exponent_le (by linarith only [CF.hβ]) (by linarith only [hp2]))
                  (Real.rpow_nonneg hβpos.le _) (M₀.eval_nonneg ha0.le)
              exact h1.trans hδ0_ge_Δ
            have hB_huge : 2048 * ((ρ : ℝ) + 1) / M₀.coeff 0 + 100 ≤ B₀ := by
              have h1 : (2048 * ((ρ : ℝ) + 1) / (cB * M₀.coeff 0) + 100 / cB + 100) ^ (1 / pExp ρ) + 100 ≤ β_i :=
                le_trans (le_max_left _ _) ((le_max_left _ _).trans hβXiexp)
              have hpos1 : 0 ≤ 2048 * ((ρ : ℝ) + 1) / (cB * M₀.coeff 0) + 100 / cB + 100 := by positivity
              have hp_le := Real.rpow_le_rpow (Real.rpow_nonneg hpos1 _)
                (show (2048 * ((ρ : ℝ) + 1) / (cB * M₀.coeff 0) + 100 / cB + 100) ^ (1 / pExp ρ) ≤ β_i by linarith only [h1])
                (by linarith only [hp1] : (0 : ℝ) ≤ pExp ρ)
              rw [← Real.rpow_mul hpos1, one_div_mul_cancel (by linarith only [hp1] : pExp ρ ≠ 0), Real.rpow_one] at hp_le
              have h2 := mul_le_mul_of_nonneg_left hp_le hcB.le
              have h3 : cB * (2048 * ((ρ : ℝ) + 1) / (cB * M₀.coeff 0) + 100 / cB + 100) =
                  2048 * ((ρ : ℝ) + 1) / M₀.coeff 0 + 100 + 100 * cB := by
                field_simp [hcB.ne', hM0_c0.ne']
              rw [h3] at h2
              linarith only [h2, hB_lo, hcB]
            have hB_log : 16 * Real.log β_i + 16 ≤ B₀ := by
              have h1 := hβ_Blog β_i hβBlog; rw [PosPoly.eval_linear] at h1
              have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hβpos (pExp ρ)).le
              rw [mul_assoc, ← Real.rpow_add hβpos, neg_add_cancel, Real.rpow_zero, mul_one] at h2
              change 16 + 16 * a₀ ≤ cB / 32 * β_i ^ pExp ρ at h2
              have hloga_a : Real.log β_i ≤ a₀ := CF.hloga
              have hposB : 0 ≤ cB * β_i ^ pExp ρ := by positivity
              linarith only [h2, hB_lo, hloga_a, hposB]
            have hexp_split : Real.exp (B₀ / 8) = Real.exp (B₀ / 16) * Real.exp (B₀ / 16) := by
              rw [← Real.exp_add]; congr 1; ring
            have hexp1 : 2 * ((ρ : ℝ) * B₀ + 6) / M₀.coeff 0 ≤ Real.exp (B₀ / 16) := by
              have hsq : (B₀ / 16) ^ 2 / 2 ≤ Real.exp (B₀ / 16) := by
                have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ B₀ / 16 by positivity) 3
                simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
                  pow_zero, Nat.factorial, div_one, pow_one, Nat.cast_succ,
                  Nat.cast_zero] at hsum
                linarith only [hsum, show 0 ≤ B₀ / 16 by positivity]
              have h1 : 2 * ((ρ : ℝ) * B₀ + 6) / M₀.coeff 0 ≤ (B₀ / 16) ^ 2 / 2 := by
                rw [div_le_iff₀ hM0_c0]
                have h2 := mul_le_mul_of_nonneg_left hB_huge hM0_c0.le
                rw [mul_add, mul_div_cancel₀ _ hM0_c0.ne'] at h2
                nlinarith only [h2, hB36, hM0_c0]
              exact h1.trans hsq
            have hexp2 : β_i ≤ Real.exp (B₀ / 16) := by
              rw [← Real.exp_log hβpos]; exact Real.exp_le_exp.mpr (by linarith only [hB_log])
            have hprod : (ρ : ℝ) * B₀ + 6 ≤ δ0 * (Real.exp (B₀ / 8) / 2) := by
              have hm := mul_le_mul hexp1 hexp2 hβpos.le (by positivity)
              rw [← hexp_split] at hm
              have h1 : (ρ : ℝ) * B₀ + 6 ≤ (M₀.coeff 0 * β_i ^ (-(1 : ℝ))) * (Real.exp (B₀ / 8) / 2) := by
                rw [Real.rpow_neg_one]
                have h2 : M₀.coeff 0 * β_i⁻¹ * (Real.exp (B₀ / 8) / 2) =
                    (M₀.coeff 0 / (2 * β_i)) * Real.exp (B₀ / 8) := by field_simp [hβpos.ne']
                rw [h2]
                have h3 := mul_le_mul_of_nonneg_left hm (show 0 ≤ M₀.coeff 0 / (2 * β_i) by positivity)
                have h4 : M₀.coeff 0 / (2 * β_i) * (2 * ((ρ : ℝ) * B₀ + 6) / M₀.coeff 0 * β_i) =
                    (ρ : ℝ) * B₀ + 6 := by field_simp [hM0_c0.ne', hβpos.ne']
                linarith only [h3, h4]
              exact h1.trans (mul_le_mul_of_nonneg_right hδ0_β (by positivity))
            have hbound : (1 - χ ((y.state 0).lam ρ * x)) * ((y.state 0).q * (y.state 0).Theta ρ + (y.state 0).yh ν x) ≤
                Nn.eval a₀ * δ0 * √(x / cutPoint C_burn.Kh P₀) := by
              calc (1 - χ ((y.state 0).lam ρ * x)) * ((y.state 0).q * (y.state 0).Theta ρ + (y.state 0).yh ν x)
                  ≤ 1 * ((ρ : ℝ) * B₀ + 6) := by
                    rw [hqTh]; exact mul_le_mul h1mχ.2 (by linarith only [hyh_hi]) (by linarith only [hqTh, hsum_nn]) zero_le_one
                _ = (ρ : ℝ) * B₀ + 6 := one_mul _
                _ ≤ δ0 * (Real.exp (B₀ / 8) / 2) := hprod
                _ ≤ (Nn.eval a₀ * δ0) * √(x / cutPoint C_burn.Kh P₀) :=
                    mul_le_mul (le_mul_of_one_le_left hδ0_pos.le hNn_ge1) hsq_exp (by positivity) (by positivity)
                _ = Nn.eval a₀ * δ0 * √(x / cutPoint C_burn.Kh P₀) := by ring
            linarith only [hbound]
        exact ⟨hF0_nn, hfull_le_Fbar, hf_le_Fbar, hv_bds.1, hv_bds.2, hT0_nn⟩
      · -- (N4) Depth observation (compactness at fixed `y.state 0`!)
        intro j c hc H' hH'
        have hcomp : IsCompact (Icc 0 (2 * (y.state 0).Xi ρ C.R)) := isCompact_Icc
        have hXi0 : 0 ≤ 2 * (y.state 0).Xi ρ C.R := by linarith only [hXi_ge_4]
        have hne : (Icc 0 (2 * (y.state 0).Xi ρ C.R)).Nonempty := ⟨0, le_rfl, hXi0⟩
        have hw_ev : evenExt (asmW canonK canonK' β_i ν (mZero canonK canonK' β_i ν)) = profW ν β_i := rfl
        have hw_cont : Continuous (profW ν β_i) :=
          hw_ev ▸ continuous_iff_continuousAt.mpr fun x => (steady_even hSP hν0 x).2.2.1.continuousAt
        have hE_cont : Continuous (profEvalE ν β_i) := Real.continuous_exp.comp hw_cont
        let d_fn : ℝ → ℝ := fun x => sSup (profW ν β_i '' Ici 0) - profW ν β_i x
        have hd_cont : Continuous d_fn := continuous_const.sub hw_cont
        let lhs_fn : ℝ → ℝ := fun x =>
          √(profEvalE ν β_i x) * Real.exp (lawQB ρ B₀ ((y.state 0).yh ν x)) *
            (1 + d_fn x) ^ j * Real.exp (c * (Nδ.eval a₀ * Δ₀) * d_fn x)
        have hlhs_cont : Continuous lhs_fn := by
          have hyh_c : Continuous (fun x => (y.state 0).yh ν x) := by
            unfold ChartState.yh ChartTraj.state; rw [hyβ]; exact hw_cont.sub continuous_const
          have hqb_c : Continuous (fun x => lawQB ρ B₀ ((y.state 0).yh ν x)) := by
            unfold lawQB
            exact (continuous_const.mul (((continuous_const.add (hyh_c.div_const _)).pow ρ).sub continuous_const)).sub hyh_c
          exact (((Real.continuous_sqrt.comp hE_cont).mul (Real.continuous_exp.comp hqb_c)).mul
            ((continuous_const.add hd_cont).pow j)).mul
            (Real.continuous_exp.comp (continuous_const.mul hd_cont))
        obtain ⟨x_max, _, hx_max⟩ := hcomp.exists_isMaxOn hne hlhs_cont.continuousOn
        obtain ⟨x_min, _, hx_min⟩ := hcomp.exists_isMinOn hne (Real.continuous_sqrt.comp hE_cont).continuousOn
        have hmin_pos : 0 < √(profEvalE ν β_i x_min) := Real.sqrt_pos.mpr (Real.exp_pos _)
        let M_val : ℝ := max (lhs_fn x_max) 0 / √(profEvalE ν β_i x_min) + 1
        refine ⟨PosPoly.const M_val (by positivity), fun x hx hχne => ?_⟩
        have hx_le : x ≤ 2 * (y.state 0).Xi ρ C.R := by
          by_contra hgt; push Not at hgt
          apply hχne
          apply hχ.2.2.2.2
          rw [abs_of_nonneg (mul_nonneg hlam0.le hx)]
          have h1 : 2 * C.R / (y.state 0).lam ρ < x := by
            have : 2 * (y.state 0).Xi ρ C.R = 2 * C.R / (y.state 0).lam ρ := by
              unfold ChartState.Xi; ring
            linarith only [hgt, this]
          exact ((div_lt_iff₀' hlam0).mp h1).le
        have hmax := hx_max ⟨hx, hx_le⟩
        have hmin := hx_min ⟨hx, hx_le⟩
        rw [PosPoly.eval_const]
        have h1 : lhs_fn x ≤ (max (lhs_fn x_max) 0 / √(profEvalE ν β_i x_min)) * √(profEvalE ν β_i x) := by
          calc lhs_fn x ≤ lhs_fn x_max := hmax
            _ ≤ max (lhs_fn x_max) 0 := le_max_left _ _
            _ = (max (lhs_fn x_max) 0 / √(profEvalE ν β_i x_min)) * √(profEvalE ν β_i x_min) := by
                field_simp [hmin_pos.ne']
            _ ≤ (max (lhs_fn x_max) 0 / √(profEvalE ν β_i x_min)) * √(profEvalE ν β_i x) :=
                mul_le_mul_of_nonneg_left hmin (by positivity)
        have h2 : 0 ≤ P₀ ^ (-H') := Real.rpow_nonneg hP0.le _
        have h3 : 0 ≤ √(profEvalE ν β_i x) := Real.sqrt_nonneg _
        dsimp only [M_val, lhs_fn, d_fn] at h1 ⊢
        linarith only [h1, h2, h3]
      · -- (N5) Reference fuel `xNorm f ≤ Nn * P₀`, `xNorm (√E * f) ≤ Nn`, `|yh + v| / B₀ ≤ Nn (1 + d) / B₀`
        have hN5_f : xNorm a₀ (profF ν β_i) ≤ Nn.eval a₀ * P₀ := by
          have hH7 := hPH.2.2.2.2.2.2.1.1
          have hx_eq : xNorm a₀ (profF ν β_i) = x2Norm a₀ (refF0U ν β_i) (refF0V ν β_i) := by
            unfold xNorm x2Norm refF0U refF0V; simp only [zero_pow two_ne_zero, add_zero]
          have h1 : x2Norm a₀ (refF0U ν β_i) (refF0V ν β_i) ≤ Np.eval a₀ * P₀ := by
            linarith only [hH7, x2Norm_nonneg a₀ (refFaU ν β_i) (refFaV ν β_i),
              x2Norm_nonneg a₀ (refSdotU ν β_i) (refSdotV ν β_i)]
          rw [hx_eq]
          refine h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hNn_ge_4Np, hNp_nn]) hP0.le)
        have hN5_Ef : xNorm a₀ (fun x => √(profEvalE ν β_i x) * profF ν β_i x) ≤ Nn.eval a₀ := by
          have hxc_gt0 : 0 < cutPoint (-C.K) P₀ := by
            have h1 := hcut_small C.K (by linarith only [C.hK_ge_Kf, C.hKf]) (le_max_left _ _)
            unfold cutPoint
            have h2 : (-C.K * Real.log P₀ - innerC0) / P₀ ≥ -((C.K * Real.log P₀ + |innerC0|) / P₀) := by
              rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith only [le_abs_self innerC0]) hP0.le
            linarith only [h1, h2]
          have hxef_le2 : cutPoint K_ef P₀ ≤ 2 := by
            have h1 := hcut_small K_ef hKef_pos.le (le_trans (le_max_right _ _) (le_max_right _ _))
            unfold cutPoint
            have h2 : (K_ef * Real.log P₀ - innerC0) / P₀ ≤ (K_ef * Real.log P₀ + |innerC0|) / P₀ :=
              div_le_div_of_nonneg_right (by linarith only [neg_abs_le innerC0]) hP0.le
            linarith only [h1, h2]
          have hCf_P : Cf * Real.exp (cf * |ηh|) ≤ P₀ := by
            have hcf_bd := hβ_cf_sm β_i hβcfsm
            rw [PosPoly.eval_const, Real.rpow_neg_one] at hcf_bd
            have h1 : Cf * Real.exp (cf * |ηh|) * P₀⁻¹ ≤ 1 / 4 := by
              have hm := mul_le_mul (show Cf * Real.exp (cf * |ηh|) ≤ Cf * Real.exp (cf * |ηh|) + 100 by linarith only [])
                (inv_anti₀ hβpos CF.hPβ) (inv_nonneg.mpr hP0.le) (by positivity)
              exact hm.trans hcf_bd
            rw [mul_inv_le_iff₀ hP0] at h1; linarith only [h1, hP0]
          have hbd := profSqrtEF_xNorm_bound hν0 hCf hcf_pos CF hPH hFA hhot_th hSP (fun x hx => (hFup.1 x hx).1)
            hηh_log hCf_P (hβ_pk β_i hβpk) hxc_gt0 hxef_le2
            (hgw_strip C.K (by linarith only [C.hK_ge_Kf, C.hKf]) (le_max_left _ _))
          exact hbd.trans hNn_ge_Nef
        have hN5_yv : ∀ x ∈ Icc 0 (cutPoint C_burn.Kh P₀), χ ((y.state 0).lam ρ * x) ≠ 0 →
            |(y.state 0).yh ν x + (y.state 0).rawZv ν ρ T x| / B₀ ≤
              Nn.eval a₀ * (1 + (sSup (profW ν β_i '' Ici 0) - profW ν β_i x)) / B₀ := by
          intro x hx _
          refine div_le_div_of_nonneg_right ?_ hB0_pos.le
          have hd_nn : 0 ≤ sSup (profW ν β_i '' Ici 0) - profW ν β_i x := by
            rw [hwf_eq]; exact CF.hd0 x
          have hyh_abs : |(y.state 0).yh ν x| ≤ 6 + (sSup (profW ν β_i '' Ici 0) - profW ν β_i x) := by
            unfold ChartState.yh ChartState.Wh ChartTraj.state; rw [hyβ, hwf_eq]
            have h1 : profW ν β_i x - (calW β_i + 2 * y.h 0) =
                (refWmax canonK canonK' ν β_i - calW β_i - 2 * y.h 0) -
                (refWmax canonK canonK' ν β_i - profW ν β_i x) := by ring
            rw [h1]
            have h2 : |refWmax canonK canonK' ν β_i - calW β_i - 2 * y.h 0| ≤ 6 := by
              rw [abs_le]; constructor <;> linarith only [(abs_le.mp CF.hW).1, (abs_le.mp CF.hW).2,
                (abs_le.mp hyh_14).1, (abs_le.mp hyh_14).2]
            calc |(refWmax canonK canonK' ν β_i - calW β_i - 2 * y.h 0) -
                    (refWmax canonK canonK' ν β_i - profW ν β_i x)|
                ≤ |refWmax canonK canonK' ν β_i - calW β_i - 2 * y.h 0| +
                    |refWmax canonK canonK' ν β_i - profW ν β_i x| := abs_sub _ _
              _ ≤ 6 + (refWmax canonK canonK' ν β_i - profW ν β_i x) := by
                  have hd' : 0 ≤ refWmax canonK canonK' ν β_i - profW ν β_i x := CF.hd0 x
                  rw [abs_of_nonneg hd']; linarith only [h2]
          have hv_abs : |(y.state 0).rawZv ν ρ T x| ≤
              (N_adm.eval a₀ + 2) * N_eps.eval a₀ * (1 + (sSup (profW ν β_i '' Ici 0) - profW ν β_i x)) := by
            have hx_Xi : x ≤ (y.state 0).Xi ρ C.R := (hx.2.trans hbh_le_2).trans (by linarith only [hXi_ge_4])
            rw [(hraw_eq_z x ⟨hx.1, hx_Xi⟩).2]
            have hΔ1 : Δ₀ ≤ 1 := by
              have h1 := hβ_b0 β_i hβb0
              have hNb1 : 1 ≤ Nb_init.eval a₀ := by
                dsimp only [Nb_init]; rw [PosPoly.eval_add, PosPoly.eval_const]; linarith only [hNadm_nn]
              have h2 : Δ₀ ≤ Nb_init.eval a₀ * Δ₀ := le_mul_of_one_le_left hΔ0.le hNb1
              have h3 : Nb_init.eval a₀ * Δ₀ = (Nb_init.mul M₀).eval a₀ * β_i ^ (-(pExp ρ - 1)) := by
                unfold Δ₀ deltaScale; rw [PosPoly.eval_mul, mul_assoc]; congr 2; ring
              linarith only [h1, h2, h3]
            by_cases hxc' : x ≤ cutPoint (-C.K) P₀
            · have h1 := (hcold_z x ⟨hx.1, hxc'⟩).1
              unfold refDepth at h1
              have h2 : epsStar * Δ₀ ≤ (N_adm.eval a₀ + 2) * N_eps.eval a₀ := by
                nlinarith only [heps_le, heps_nn, hΔ0, hΔ1, hNadm_nn, hNeps_nn]
              exact h1.trans (mul_le_mul_of_nonneg_right h2 (by linarith only [hd_nn]))
            · by_cases hxZ : x ≤ cutPoint C.K P₀
              · have hη_le : |etaCoord P₀ x| ≤ C.K * Real.log P₀ := by
                  rw [abs_le]; constructor
                  · have hgt := not_le.mp hxc'; unfold cutPoint at hgt; unfold etaCoord
                    have h2 := (div_lt_iff₀ hP0).mp (by linarith only [hgt] : (-C.K * Real.log P₀ - innerC0) / P₀ < x - 1)
                    linarith only [h2]
                  · unfold cutPoint at hxZ; unfold etaCoord
                    have h2 := (le_div_iff₀ hP0).mp (by linarith only [hxZ] : x - 1 ≤ (C.K * Real.log P₀ - innerC0) / P₀)
                    linarith only [h2]
                have h1 : |z.2 x| ≤ epsStar * Δ₀ :=
                  le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hstrip_z x hx.1 hη_le).1
                have h2 : epsStar * Δ₀ ≤ (N_adm.eval a₀ + 2) * N_eps.eval a₀ := by
                  nlinarith only [heps_le, heps_nn, hΔ0, hΔ1, hNadm_nn, hNeps_nn]
                exact (h1.trans h2).trans (le_mul_of_one_le_right (by positivity) (by linarith only [hd_nn]))
              · have h1 := (hhot_z2 x (le_of_not_ge hxZ)).1
                have h2a : epsStar * Δ₀ ≤ N_eps.eval a₀ := by
                  nlinarith only [heps_le, heps_nn, hΔ0, hΔ1]
                have h2 : N_adm.eval a₀ * epsStar * Δ₀ ≤ (N_adm.eval a₀ + 2) * N_eps.eval a₀ := by
                  have h2b : N_adm.eval a₀ * (epsStar * Δ₀) ≤ N_adm.eval a₀ * N_eps.eval a₀ :=
                    mul_le_mul_of_nonneg_left h2a hNadm_nn
                  linarith only [h2b, hNeps_nn, show N_adm.eval a₀ * epsStar * Δ₀ = N_adm.eval a₀ * (epsStar * Δ₀) by ring]
                exact (h1.trans h2).trans (le_mul_of_one_le_right (by positivity) (by linarith only [hd_nn]))
          have htri := abs_add_le ((y.state 0).yh ν x) ((y.state 0).rawZv ν ρ T x)
          have hsum_coef : 6 + (N_adm.eval a₀ + 2) * N_eps.eval a₀ ≤ Nn.eval a₀ := hNn_ge_6t4
          calc |(y.state 0).yh ν x + (y.state 0).rawZv ν ρ T x|
              ≤ 6 * (1 + (sSup (profW ν β_i '' Ici 0) - profW ν β_i x)) +
                (N_adm.eval a₀ + 2) * N_eps.eval a₀ * (1 + (sSup (profW ν β_i '' Ici 0) - profW ν β_i x)) := by
                linarith only [htri, hyh_abs, hv_abs, hd_nn]
            _ = (6 + (N_adm.eval a₀ + 2) * N_eps.eval a₀) * (1 + (sSup (profW ν β_i '' Ici 0) - profW ν β_i x)) := by ring
            _ ≤ Nn.eval a₀ * (1 + (sSup (profW ν β_i '' Ici 0) - profW ν β_i x)) :=
                mul_le_mul_of_nonneg_right hsum_coef (by linarith only [hd_nn])
        exact ⟨hN5_f, hN5_Ef, hN5_yv⟩
    · -- `0 ≤ T (y.τ 0) X ∧ T (y.τ 0) X ≤ (Cbd + 1) * (y.state 0).Theta ρ`
      intro X
      rw [hT0_eq, hTh_eq]
      exact ⟨hAdmT.nonneg X, (hFTbd X).2.trans (by
        have hTh0 : 0 ≤ (initStateOfAlpha Φ.PF β_i K₀ hβ_i α).Theta ρ := by
          unfold ChartState.Theta initStateOfAlpha; dsimp only; positivity
        linarith only [hTh0])⟩
    · -- `0 ≤ F (y.τ 0) X`
      intro X; rw [hF0_eq]; exact hAdmF.nonneg X
  -- Step C: Build constant-`h` auxiliary `y_aux` on `[0, δ]`, apply `burnDensity_xNorm_single`,
  -- and chain `burn_central_family`!
  obtain ⟨δ, hδ, y_aux, hyst0, hyh_aux, hCtx_aux⟩ :=
    exists_constH_chartCtx (βsc := max βsc 1) hρ (le_max_right βsc 1)
      (ha_C1.mono (Ioi_subset_Ioi (le_max_left βsc 1)))
      (hμ_C1.mono (Ioi_subset_Ioi (le_max_left βsc 1)))
      hctx (by rw [hyβ]; exact max_lt hβsc_gt (by linarith only [hβge4])) hyτ
  have hyaux_β : y_aux.β 0 = y.β 0 := congr_arg ChartState.β hyst0
  have hyaux_K : y_aux.K 0 = y.K 0 := congr_arg ChartState.K hyst0
  have hyaux_h : y_aux.h 0 = y.h 0 := congr_arg ChartState.h hyst0
  have hyaux_τ : y_aux.τ 0 = y.τ 0 := congr_arg ChartState.τ hyst0
  have hH1_aux : ChartGaugeH1On ν ρ C_burn.Kminus C_burn.Kplus M₀ Ng y_aux (Icc 0 δ) 0 0 := by
    intro s hs
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    have h0 := hH1 0 ⟨le_rfl, le_rfl⟩
    have hcvel_eq : y_aux.cVelOn ν (Icc 0 δ) 0 = y.cVelOn ν (Icc 0 0) 0 := by
      unfold ChartTraj.cVelOn
      have hd1 : derivWithin y_aux.h (Icc 0 δ) 0 = 0 := by
        have hconst : y_aux.h = Function.const ℝ (y.h 0) := funext hyh_aux
        rw [hconst, derivWithin_const]; rfl
      have hd2 : derivWithin y.h (Icc (0 : ℝ) 0) 0 = 0 := by
        rw [Icc_self]
        have heq : EqOn y.h (Function.const ℝ (y.h 0)) {0} := fun t ht => by
          rw [mem_singleton_iff.mp ht]; rfl
        rw [derivWithin_congr heq rfl, derivWithin_const]; rfl
      rw [hd1, hd2, hyaux_β, hyst0]
    simpa only [hyaux_β, hyaux_K, hyaux_h, hyst0, hcvel_eq] using h0
  have hH2_aux : RegionalHypH2 ν ρ C_burn χ M₀ Nδ Nn 1 4 (Cbd + 1) F T y_aux 0 0 := by
    intro s hs
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    have h0 := hH2 0 ⟨le_rfl, le_rfl⟩
    simpa only [hyaux_β, hyaux_τ, hyst0] using h0
  have hbd_res := hbd_single (familyF0 Φ.PF ρ C χ β_i K₀ hβ_i α)
    (familyT0 Φ.PF ρ C χ β_i K₀ hβ_i α) F T τmax y_aux 0 0 δ hCtx_aux
    (hAdmF.smooth.of_le (by simp)) (hAdmT.smooth.of_le (by simp)) ⟨le_rfl, hδ.le⟩
    (by rw [hyaux_β, hyβ]; exact hβbd) hH1_aux hH2_aux
  obtain ⟨_, hmem_h0, hxNorm_h0, _⟩ := hbd_res
  have ha_aux : (y_aux.state 0).a ν = a₀ := by
    rw [hyst0]; unfold ChartState.a ChartTraj.state; rw [hyβ]
  have hB_aux : (y_aux.state 0).B ρ = B₀ := by rw [hyst0]
  have hmem_h : MemLp (fun x => (burnDensity ν ρ χ F T (y.state 0) x : ℂ)) 2 (ouMeasure a₀) := by
    rw [ha_aux, hyst0] at hmem_h0
    exact hmem_h0
  have hxNorm_h : xNorm a₀ (burnDensity ν ρ χ F T (y.state 0)) ≤ Nburn.eval a₀ * (Δ₀ ^ 2 + B₀⁻¹) := by
    rw [ha_aux, hB_aux, hyst0, hyaux_β, hyβ] at hxNorm_h0
    exact hxNorm_h0
  have hpin_le := abs_sigmaFn_nonlinExp_le_pinX_riesz (Φ := Φ) hβ_i hyβ hmem_h
  have hbc_res := (hbc β_i hβbc D₀
    (R10.toLpOU a₀ (fun x => (burnDensity ν ρ χ F T (y.state 0) x : ℂ))) _ rfl).2.2.2
  have ha_pow : a₀ ^ d_bc ≤ (1 + a₀) ^ dNat := by
    calc a₀ ^ d_bc ≤ (1 + a₀) ^ d_bc := Real.rpow_le_rpow ha0.le (by linarith only [ha0]) hdbc
      _ ≤ (1 + a₀) ^ (dNat : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [ha1]) (Nat.le_ceil d_bc)
      _ = (1 + a₀) ^ dNat := Real.rpow_natCast _ _
  have hNout_eval : Nout.eval a₀ = (C_bc + 1) * (1 + a₀) ^ dNat * Nburn.eval a₀ := by
    dsimp only [Nout]; rw [PosPoly.eval_mul, PosPoly.eval_oneAddPow]
  have hCbc_le : C_bc * a₀ ^ d_bc ≤ (C_bc + 1) * (1 + a₀) ^ dNat :=
    mul_le_mul (by linarith only [hCbc]) ha_pow (Real.rpow_nonneg ha0.le _) (by linarith only [hCbc])
  have hnorm_h : ‖R10.toLpOU a₀ (fun x => (burnDensity ν ρ χ F T (y.state 0) x : ℂ))‖ ≤
      Nburn.eval a₀ * (Δ₀ ^ 2 + B₀⁻¹) :=
    (norm_toLpOU_le_xNorm hmem_h).trans hxNorm_h
  calc |S₀.sigmaFn (nonlinExpU ν ρ χ F T (y.state 0)) (nonlinExpV ν ρ χ F T (y.state 0))|
      ≤ ‖R10.pinX D₀.ha wPin P₀ (profW' ν β_i)
          (rieszP D₀.res 0 (a₀ / 32)
            (R10.burnSource ν D₀.prof (R10.toLpOU a₀ (fun x => (burnDensity ν ρ χ F T (y.state 0) x : ℂ)))))‖ := hpin_le
    _ ≤ C_bc * a₀ ^ d_bc / P₀ * ‖R10.toLpOU a₀ (fun x => (burnDensity ν ρ χ F T (y.state 0) x : ℂ))‖ := hbc_res
    _ ≤ ((C_bc + 1) * (1 + a₀) ^ dNat / P₀) * (Nburn.eval a₀ * (Δ₀ ^ 2 + B₀⁻¹)) :=
        mul_le_mul (div_le_div_of_nonneg_right hCbc_le hP0.le) hnorm_h (norm_nonneg _) (by positivity)
    _ = (Nout.eval a₀ / P₀) * (Δ₀ ^ 2 + B₀⁻¹) := by rw [hNout_eval]; ring

end NonlinExpInitBound

end ThermoBlowup.Dyn.Final.G

