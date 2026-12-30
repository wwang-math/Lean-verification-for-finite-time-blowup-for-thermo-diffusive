/-
Copyright (c) 2026. All rights reserved.

# Theorem `sectorcoupledv4:reduction`, part 2: family-scale coupled sector reduction

Completes **Theorem `sectorcoupledv4:reduction`** (paper lines 12836–12856) for the constructed
family:

* `sector_cutRows_of_data`: builds `CutRows a` for any admissible logarithmic cut `Z` from
  `DirectHyp` + cold suppression `E ≤ ε_E` on `[0, x(-Z)]`;
* `sector_inverse_at`, `sector_inverse_schur_at`, `sector_coupled_nonEig`: invertibility of
  `I - Š_z` and `I - S_z` with `‖(I - Š_z)⁻¹‖ ≤ 2 K_rk (1 + 432 / (1 - ν))` and coupled resolvent
  existence (`z ∈ nonEig (coupledLin …)`) via `coupled_eigen_iff_schur`;
* `sector_error_eventually`: family-scale estimate showing
  `sectorBlockErr + 2 * sectorTailErr ≤ C_sec / a⁴ + CN_sec a¹⁰ / P` throughout
  `497664 a² ≤ ‖z‖ ≤ P² / a¹²`;
* `directHyp_at_max`: verifies `DirectHyp` at the exact maximizer scale `P_s = asmP … ξ_m`;
* `sectorcoupledv4_reduction_family`: **Theorem `sectorcoupledv4:reduction`** for every `ν ∈ [1/2, 1)`,
  with `A₀ = 497664 / (1 - ν)`, `Re z ≥ -σ|z|` (`0 ≤ σ ≤ 1/192`), `A₀ a² ≤ |z| ≤ P_s² / a¹²`:
  `‖Š_z - S₀ - c_out(z)(v ⊗ u)‖ ≤ C_sec / a⁴ + CN_sec a¹⁰ / P_s`,
  `IsUnit (1 - Š_z)`, `IsUnit (1 - S_z)`, `‖(I - Š_z)⁻¹‖ ≤ C_ν`, and `z ∈ nonEig (coupledLin …)`
  (coupled resolvent exists throughout the sector region).
-/
import ThermoBlowup.SpecChain2
import ThermoBlowup.TransRedW3
import ThermoBlowup.CoupledRank
import ThermoBlowup.CoupledBlock

open MeasureTheory Set Filter Topology Complex
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.SpecChain

open SectorGreen SectorGreen.Robin SectorGreen.Native CutIdent AgmonScalar SectorFrame GreenIdent
  SectorRed TransRed

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

/-! ### `CutRows` construction for an arbitrary logarithmic cut `Z` -/

section CutRowsGen

set_option maxHeartbeats 1000000 in
/-- Build `CutRows a` and the associated cold solution data for any admissible cut `Z ≥ 23` from
`DirectHyp` and cold suppression `E ≤ εE ≤ 1` on `[0, x(-Z)]`. -/
theorem sector_cutRows_of_data {a ν μ P c₀ Cq Z εE σ : ℝ} {z : ℂ} {E F f f' : ℝ → ℝ}
    (h : DirectHyp a ν μ P c₀ Cq E F f f') (hc₀ : |c₀| ≤ 2)
    (hZ23 : 23 ≤ Z) (_hc₀Z : |c₀| + 1 ≤ Z) (hZP4 : Z + |c₀| ≤ P / 4)
    (haZ : 2 * a * Z ≤ P) (h160a : 160 * a ≤ P)
    (_hε0 : 0 ≤ εE) (hε1 : εE ≤ 1) (hcold : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), E x ≤ εE)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 192) (hre : -(σ * ‖z‖) ≤ z.re)
    (hR : 497664 * a ^ 2 ≤ (1 - ν) * ‖z‖) :
    ∃ C : CutRows a,
      C.N.P = P ∧ C.N.c₀ = c₀ ∧ C.N.a = a ∧ C.N.ν = ν ∧ C.N.μ = μ ∧ C.N.z = z ∧
      C.N.ch = 1 / 400 ∧ C.N.σ = σ ∧ C.Z = Z ∧ C.εE = εE ∧
      (∀ t, C.N.q t = E (max (1 + (t - c₀) / P) 0) / (ν * P ^ 2)) ∧
      C.D = scalarAct h ∧
      4 * C.N.a ≤ C.N.γ * C.N.P ∧
      ‖C.N.θc‖ ≤ 37 * (√‖z‖ / P) ∧
      Continuous C.gc ∧ Continuous C.gc1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, (ν : ℂ) * C.gc2 x + ((a * x : ℝ) : ℂ) * C.gc1 x -
        (coldE E (xof P c₀ (-Z)) x : ℂ) * C.gc x = (z - ((a + μ : ℝ) : ℂ)) * C.gc x := by
  have ha := h.ha
  have hP0 := P_pos h
  have hν0 := nu_pos h
  obtain ⟨-, -, hμ0, hμ1⟩ := SectorRed.scale_facts h
  have hR196 : 196 * a ^ 2 ≤ ‖z‖ := by
    have h1 : (1 - ν) * ‖z‖ ≤ ‖z‖ := by have := norm_nonneg z; nlinarith [h.hν1]
    nlinarith [sq_nonneg a]
  have hRa : 10 * a ≤ ‖z‖ := by nlinarith
  have hR4225 : 4225 ≤ ‖z‖ := by nlinarith
  have hσ96 : σ ≤ 1 / 96 := by linarith
  have hcZ : |c₀| ≤ Z := by linarith
  obtain ⟨hb1, hb2, -, hB2⟩ := cut_points hP0 hZP4 hcZ
  set b : ℝ := xof P c₀ (-Z) with hbd
  have hb0 : 0 ≤ b := by rw [hbd]; unfold xof; linarith
  have hEc := coldE_continuous h.hEc b
  have hE0 : ∀ x, 0 ≤ coldE E b x := fun x => (h.hE _ (coldE_mem hb0 x).1).1
  have hEε : ∀ x, coldE E b x ≤ εE := fun x => hcold _ (coldE_mem hb0 x)
  obtain ⟨g, g1, g2, hS⟩ := EvenSol.exists (z := z) (a := a) (μ := μ) hν0 hEc hE0
  have hsize := native_cold_size (by linarith) hσ96 hμ0 hμ1 h.hν1 h.hν2.le hε1 hre hR196
    hS.hg hS.hg1 hS.hgc hS.hg1c hS.hEc hS.hE0 hEε hS.hode hS.hneu hS.hg0
  have hrob := native_robin_bound (by linarith) hσ0 hσ96 hμ0 hμ1 h.hν1 h.hν2.le hε1 hb1 hb2 hre hR196
    hS.hg hS.hg1 hS.hgc hS.hg1c hS.hEc hS.hE0 hEε hS.hode hS.hneu hS.hg0
  set θc : ℂ := (g1 b / g b + ((a * b / (2 * ν) : ℝ) : ℂ)) / (P : ℂ) with hθcd
  have hθ : 3 / 32 * (√‖z‖ / P) ≤ (conj (z ^ (2⁻¹ : ℂ)) / ((√‖z‖ : ℝ) : ℂ) * θc).re := by
    set X : ℂ := g1 b / g b + ((a * b / (2 * ν) : ℝ) : ℂ)
    set w : ℂ := conj (z ^ (2⁻¹ : ℂ)) / ((√‖z‖ : ℝ) : ℂ)
    have e1 : (w * (X / (P : ℂ))).re = (w * X).re / P := by
      rw [← mul_div_assoc, Complex.div_ofReal_re]
    change _ ≤ (w * (X / (P : ℂ))).re
    rw [e1, show 3 / 32 * (√‖z‖ / P) = 3 * √‖z‖ / 32 / P by ring]
    exact div_le_div_of_nonneg_right hrob.2 hP0.le
  have hθn : ‖θc‖ ≤ 37 * (√‖z‖ / P) := by
    rw [hθcd, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0,
      show 37 * (√‖z‖ / P) = 37 * √‖z‖ / P by ring]
    exact div_le_div_of_nonneg_right hrob.1 hP0.le
  set N : Native := nativeAct h hc₀ hσ0 hσ96 hre hR196 θc hθ with hNd
  have hcut : N.Cut Z := ⟨by show |(20 : ℝ)| + 2 < Z; rw [abs_of_pos (by norm_num)]; linarith,
    by show Z + |c₀| ≤ P / 2; linarith⟩
  have hhaP : 4 * N.a ≤ N.γ * N.P := by
    rw [γ_of_ch (N := N) rfl]
    show 4 * a ≤ 1 / 40 * P; linarith
  have hgb : g (N.xx (-Z)) ≠ 0 := (hsize b ⟨hb0, hb2⟩).1
  have hsz : 195 * a ≤ √‖z‖ := by
    have h1 : (195 * a) ^ 2 ≤ ‖z‖ := by
      have h2 : (1 - ν) * ‖z‖ ≤ ‖z‖ := by have := norm_nonneg z; nlinarith [h.hν1]
      nlinarith [sq_nonneg a]
    calc 195 * a = √((195 * a) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ √‖z‖ := Real.sqrt_le_sqrt h1
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = √(1 / 800) := ⟨_, rfl⟩
  have hc2 : c ^ 2 = 1 / 800 := by rw [hc, Real.sq_sqrt (by norm_num)]
  have hc0 : 0 < c := by rw [hc]; positivity
  let C : CutRows a := {
    N := N
    D := scalarAct h
    Z := Z
    hNa := rfl
    hNν := rfl
    hc := hcut
    haZ := haZ
    hc₀Z := hcZ
    hq := fun η _ => nativeAct_hq h hc₀ hσ0 hσ96 hre hR196 θc hθ η
    hRa := hRa
    hμμ := rfl
    gc := g
    gc1 := g1
    gc2 := g2
    hgc := hS.hg
    hgc1 := hS.hg1
    hode := fun x hx => by
      have hx' : x ∈ Icc 0 b := hx
      have e : N.μ - (scalarAct h).V x = coldE E b x := by
        rw [coldE_eq hx']
        show μ - (μ - E (max x 0)) = E (max x 0); ring
      rw [e]
      exact hS.hode x ⟨hx'.1, hx'.2.trans hb2⟩
    hneu := hS.hneu
    hg0 := hS.hg0
    hgb := hgb
    hθ := rfl
    hσ96 := hσ96
    ha4 := by linarith
    hR196 := hR196
    εE := εE
    hεE := hε1
    hVc := by
      have : ContinuousOn (fun x => E (max x 0)) (Icc 0 (N.xx (-Z))) :=
        (E_max_continuous h).continuousOn
      refine this.congr fun x _ => ?_
      show μ - (μ - E (max x 0)) = E (max x 0); ring
    hV0 := fun x _ => by
      show 0 ≤ μ - (μ - E (max x 0))
      have := (h.hE (max x 0) (le_max_right _ _)).1; linarith
    hVε := fun x hx => by
      have hx' : x ∈ Icc 0 b := hx
      show μ - (μ - E (max x 0)) ≤ εE
      rw [max_eq_left hx'.1]; linarith [hcold x hx']
    hR4225 := hR4225
    haB := by
      show 2 * (a * (1 + (Z - c₀) / P)) ≤ √‖z‖ / 65
      have : a * (1 + (Z - c₀) / P) ≤ a * (5 / 4) :=
        mul_le_mul_of_nonneg_left hB2 (by linarith)
      linarith
    c := c
    hc0 := hc0
    hhot := fun y hy => by
      have hy' : 1 + (Z - c₀) / P < y := hy
      show c ^ 2 * P ^ 2 / (1 + y) ^ 2 ≤ μ - (μ - E (max y 0))
      have := hot_lower h (by linarith) hcZ hy'
      rw [hc2]; linarith }
  exact ⟨C, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, hhaP, hθn,
    hS.hgc, hS.hg1c, hS.hode⟩

end CutRowsGen

/-! ### Sector invertibility of `I - Š_z`, `I - S_z`, and coupled resolvent existence -/

section SectorInverse

/-- **Invertibility of `I - Š_z` in the sector** (`sectorcoupledv4:inverse`): since
`|c_out(z)| ≥ (1 - ν)/432`, any `Š` within `1 / (2 K_rk (1 + 432/(1 - ν)) + 1)` of
`S₀ + c_out(z)(v ⊗ u)` has `I - Š` invertible with `‖(I - Š)⁻¹‖ ≤ 2 K_rk (1 + 432/(1 - ν))`. -/
theorem sector_inverse_at {a ν μ σ : ℝ} {z : ℂ} (ha : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hσ : σ ≤ 1 / 192) (hre : -(σ * ‖z‖) ≤ z.re)
    (hR : 497664 * a ^ 2 ≤ (1 - ν) * ‖z‖) (Š : L2R →L[ℂ] L2R)
    (hE : ‖Š - thresholdOp - cOut a ν μ z • (innerSL ℂ vL).smulRight uL‖ ≤
      1 / (2 * rankOneConst * (1 + 432 / (1 - ν)) + 1)) :
    IsUnit (1 - Š) ∧ ‖Ring.inverse (1 - Š)‖ ≤ 2 * rankOneConst * (1 + 432 / (1 - ν)) := by
  have h1ν : 0 < 1 - ν := by linarith
  have hK0 : 0 < rankOneConst := rankOneConst_pos
  obtain ⟨gm, gm1, gm2, hm, hm1, hmc, hm1c, hgode, hgnz, hmlim, hrec, -⟩ :=
    sector_recessive_package ha hν1 hν2 hσ hre hR
  obtain ⟨-, -, -, hlow, -⟩ :=
    sector_rank_inputs (by linarith) hν1 hν2 hμ0 hμ1 hσ hre hR hm hm1 hmc hm1c
      (fun x hx => hgode x (by linarith)) (fun x _ => hgnz x) hmlim hrec (xc := 1)
      ⟨by norm_num, le_rfl⟩
  have hcpos : 0 < ‖cOut a ν μ z‖ := lt_of_lt_of_le (by positivity) hlow
  have hc0 : cOut a ν μ z ≠ 0 := norm_pos_iff.mp hcpos
  have hcinv : ‖cOut a ν μ z‖⁻¹ ≤ 432 / (1 - ν) := by
    have h1 := inv_anti₀ (by positivity : 0 < (1 - ν) / 432) hlow
    rwa [inv_div] at h1
  obtain ⟨U, hU, hUn⟩ := thresholdOp_rank_one_unit hc0
  set K' : ℝ := rankOneConst * (1 + 432 / (1 - ν)) with hK'd
  have hK'0 : 0 < K' := by rw [hK'd]; positivity
  have hUn' : ‖(↑U⁻¹ : L2R →L[ℂ] L2R)‖ ≤ K' :=
    hUn.trans (mul_le_mul_of_nonneg_left (by linarith) hK0.le)
  set E : L2R →L[ℂ] L2R := Š - thresholdOp - cOut a ν μ z • (innerSL ℂ vL).smulRight uL
  have hsmall : ‖(E - 0) * (↑U⁻¹ : L2R →L[ℂ] L2R)‖ < 1 / 2 := by
    rw [sub_zero]
    calc ‖E * (↑U⁻¹ : L2R →L[ℂ] L2R)‖ ≤ ‖E‖ * ‖(↑U⁻¹ : L2R →L[ℂ] L2R)‖ := norm_mul_le _ _
      _ ≤ (1 / (2 * K' + 1)) * K' := by
          have : 2 * rankOneConst * (1 + 432 / (1 - ν)) + 1 = 2 * K' + 1 := by rw [hK'd]; ring
          rw [this] at hE
          exact mul_le_mul hE hUn' (norm_nonneg _) (by positivity)
      _ = K' / (2 * K' + 1) := by ring
      _ < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨hunit', hinvn⟩ := perturbed_inverse_bound (L := E) (L0 := 0) U hsmall
  have hrw : (U : L2R →L[ℂ] L2R) - (E - 0) = 1 - Š := by
    rw [hU, sub_zero]; simp only [E]; abel
  rw [hrw] at hunit' hinvn
  refine ⟨hunit', hinvn.trans ?_⟩
  have h1 : ‖(1 : L2R →L[ℂ] L2R)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : 2 * ‖(↑U⁻¹ : L2R →L[ℂ] L2R)‖ ≤ 2 * K' := by linarith
  have h3 : 2 * K' = 2 * rankOneConst * (1 + 432 / (1 - ν)) := by rw [hK'd]; ring
  nlinarith [norm_nonneg (↑U⁻¹ : L2R →L[ℂ] L2R)]

/-- Unitary transfer of `sector_inverse_at` to `I - S_z` on `L²(m)`. -/
theorem sector_inverse_schur_at {a ν μ P c₀ σ : ℝ} {z : ℂ} (hP0 : 0 < P)
    (ha : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hσ : σ ≤ 1 / 192) (hre : -(σ * ‖z‖) ≤ z.re) (hR : 497664 * a ^ 2 ≤ (1 - ν) * ‖z‖)
    (S : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
    (hE : ‖conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm S - thresholdOp -
        cOut a ν μ z • (innerSL ℂ vL).smulRight uL‖ ≤
      1 / (2 * rankOneConst * (1 + 432 / (1 - ν)) + 1)) :
    IsUnit (1 - S) ∧ ‖Ring.inverse (1 - S)‖ ≤ 2 * rankOneConst * (1 + 432 / (1 - ν)) := by
  set U := gaugeU (a := a) (c₀ := c₀) hP0
  obtain ⟨hu, h1⟩ := sector_inverse_at ha hν1 hν2 hμ0 hμ1 hσ hre hR (conjU U.symm S) hE
  obtain ⟨hu', hinv⟩ := conjU_isUnit U hu
  have hS : conjU U (1 - conjU U.symm S) = 1 - S := by
    rw [conjU_sub, conjU_one, conjU_symm_conjU]
  rw [hS] at hu' hinv
  exact ⟨hu', by rw [hinv]; exact (norm_conjU_le U _).trans h1⟩

/-- Invertibility of `I - S_z` excludes `z` as an eigenvalue of the coupled operator `𝓛`
(`z ∈ nonEig (coupledLin …)`). -/
lemma sector_coupled_nonEig {a ν : ℝ} (Pr : CoupledProfile) (ha : 0 < a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm)
      (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm))
    (hu : IsUnit (1 - schurOp (Pr.Sr (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z))) :
    z ∈ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
      (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  intro w hw
  by_contra hw0
  obtain ⟨h, hh0, hSh⟩ := (coupled_eigen_iff_schur ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
    (Pr.Sr hν0) Pr.ME (Pr.hβ hν0) (Pr.hγ hν0) (Pr.hρ hν0) z (Γ z) (Φ z)
    (HΓ.mem z hzΓ) (HΓ.right z hzΓ) (HΓ.left z hzΓ)
    (HΦ.mem z hzΦ) (HΦ.right z hzΦ) hzΦ).mp ⟨w, hw0, hw⟩
  have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
  apply hh0; apply hinj
  simp only [sub_apply, one_apply_eq_self, hSh, sub_self, map_zero]

end SectorInverse

/-! ### Family-scale sector error bound: `C_sec / a⁴ + CN_sec a¹⁰ / P` -/

section SectorErrors

/-- Elementary bound `exp (-c * L) ≤ 1 / P ^ n` when `0 < P`, `0 ≤ L = log P`, and `n ≤ c`. -/
private lemma exp_neg_mul_log_le_inv_pow {P c : ℝ} (hP : 1 ≤ P) {n : ℕ} (hn : (n : ℝ) ≤ c) :
    Real.exp (-(c * Real.log P)) ≤ 1 / P ^ n := by
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP
  have hL0 : 0 ≤ Real.log P := Real.log_nonneg hP
  rw [one_div_pow_eq_exp hP0 n]
  exact Real.exp_le_exp.mpr (by nlinarith)

set_option maxHeartbeats 2000000 in
/-- **Family-scale error bound for `sectorBlockErr + 2 * sectorTailErr`**: for `Z₁ = (KN + 96) log P`,
`Z = 4 Z₁`, `δ = 3 C a⁶ / P`, `εE = 1 / P²⁶`, `T = 1 / P¹²`, `ρi ≤ 20 P`, and
`497664 a² ≤ ‖z‖ ≤ P² / a¹²`:
`sectorBlockErr + 2 * sectorTailErr ≤ C_sec / a⁴ + CN_sec a¹⁰ / P`. -/
theorem sector_error_eventually (c₀ C KN : ℝ) (hKN : 0 < KN) (hC : 0 ≤ C) :
    ∃ L₀ C_sec CN_sec : ℝ, 1 ≤ L₀ ∧ 0 < C_sec ∧ 0 < CN_sec ∧
      ∀ a P ν ρi : ℝ, ∀ z : ℂ,
        0 < P → L₀ ≤ Real.log P → 800 ≤ a → Real.log P ≤ a → a ≤ 3 * Real.log P →
        Real.exp (a / 3) ≤ P → ν ∈ Icc (1 / 2 : ℝ) 1 → 0 ≤ ρi → ρi ≤ 20 * P →
        497664 * a ^ 2 ≤ ‖z‖ → ‖z‖ ≤ P ^ 2 / a ^ 12 →
        (let Z₁ := (KN + 96) * Real.log P
         let Z := 4 * Z₁
         (23 ≤ Z ∧ |c₀| + 1 ≤ Z ∧ 4 * Z ≤ P ∧ Z + |c₀| ≤ P / 4 ∧ 18 * a * Z ≤ P ∧
          160 * a ≤ P ∧ 8 * (8 * √‖z‖ + a) * Z ≤ P ∧ 3 * C * a ^ 6 / P ≤ 1 / 4 ∧
          (1 : ℝ) / P ^ 26 ≤ 1 ∧ 1 ≤ P ∧ Z₁ + 1 ≤ Z) ∧
         sectorBlockErr a ν P c₀ Z (Z₁ + 1) (3 * C * a ^ 6 / P) (1 / P ^ 26) z +
           2 * sectorTailErr a ρi (ν * P ^ 2 * (1 / 2)) (1 / P ^ 12) Z₁ z ≤
           C_sec / a ^ 4 + CN_sec * a ^ 10 / P) := by
  set KZ₁ : ℝ := KN + 96 with hKZ₁d
  set KZ : ℝ := 4 * KZ₁ with hKZd
  have hKZ₁ : 96 < KZ₁ := by linarith
  have hKZ : 384 < KZ := by linarith
  have hCrho0 := Crho_nonneg
  have hCplus0 := Cplus_pos.le
  have hCL10 : 0 < CL1act := by unfold CL1act; positivity
  set Rcp : ℝ := Real.sqrt (Crho + 40 * Cplus)
  set Rvv : ℝ := Real.sqrt Cvv
  set Rcr : ℝ := Real.sqrt Crho
  -- Explicit `C_sec` and `CN_sec`
  set CD : ℝ := (37 * 6 * Rcp * (12 * 1606) * (2 * KZ ^ 2) +
      Real.exp 1 * CL1act * 6 * Rcp * (10 * KZ ^ 3)) + 1 with hCDd
  set C_sec : ℝ := 2 * CD + (2 ^ 22 * (2 * KZ) * (Rvv + 1) * 3 +
      1536 * (CD * 3 + Rvv * (48 * KZ))) +
      (2048 * CL1act * KZ ^ 2 + 1) with hCsecd
  set CND : ℝ := (6 * Rcp * (12 * 1606) * (2 * KZ ^ 2) +
      Real.exp 1 * CL1act * 6 * Rcp * (3 * C * (2 * KZ ^ 3) + 6 * KZ ^ 2)) + 1 with hCNDd
  set CN_sec : ℝ := (2 * CND + 9 * (9 * KZ / 2 + 3 * C) * Crho) +
      (64 * Real.exp (625 / 4) * (Rvv + 1) * 3 +
        1536 * ((CND + 4 * KZ * Rvv + (9 * KZ / 2 + 3 * C) * Rvv) * 3 +
          Rvv * (6 * KZ + 3 * C))) +
      400 +
      2 * (420000 + (3 * Rcr + 1536 * (Rvv + 1)) * 42) + 1 with hCNsecd
  have hCD0 : 0 < CD := by rw [hCDd]; positivity
  have hCsec0 : 0 < C_sec := by rw [hCsecd]; positivity
  have hCND0 : 0 < CND := by rw [hCNDd]; positivity
  have hCNsec0 : 0 < CN_sec := by rw [hCNsecd]; positivity
  -- Threshold `L₀` so `exp(L / 2)` beats all polynomial-in-`L` factors
  set CT2 : ℝ := CND + 4 * KZ * Rvv + (9 * KZ / 2 + 3 * C) * Rvv with hCT2d
  obtain ⟨L₁, hL₁⟩ := eventually_pow_le_exp_half 2 (c := 54 * KZ + 480 + 16 * KZ + 16 * |c₀| + 1)
    (by positivity)
  obtain ⟨L₂, hL₂⟩ := eventually_pow_le_exp_half 6 (c := 12 * C * 3 ^ 6 + 1) (by positivity)
  obtain ⟨L₃, hL₃⟩ := eventually_pow_le_exp_half 10 (c := 4 * CT2 * 3 ^ 10 + 1) (by positivity)
  obtain ⟨L₄, hL₄⟩ := eventually_pow_le_exp_half 7
    (c := 5 * Real.sqrt (2 * 16 ^ 2 + 2) * CL1act * KZ ^ 2 * 3 ^ 7 + 1) (by positivity)
  set L₀ : ℝ := max (max (max L₁ L₂) (max L₃ L₄)) (max (max (|c₀| + 1) 4)
    (max (Real.sqrt (Real.sqrt (2 * CD))) (2 * KZ))) with hL₀d
  have hL₀1 : 1 ≤ L₀ := by
    refine le_trans (by norm_num : (1 : ℝ) ≤ 4) ?_
    exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  refine ⟨L₀, C_sec, CN_sec, hL₀1, hCsec0, hCNsec0,
    fun a P ν ρi z hP0 hLP ha800 hLa ha3 hPa hν hρ0 hρ20 hzlo hzhi => ?_⟩
  have hLL₁ : L₁ ≤ Real.log P :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hLP
  have hLL₂ : L₂ ≤ Real.log P :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hLP
  have hLL₃ : L₃ ≤ Real.log P :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hLP
  have hLL₄ : L₄ ≤ Real.log P :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hLP
  have hLc₀ : |c₀| + 1 ≤ Real.log P :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hLP
  have hL4 : 4 ≤ Real.log P :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hLP
  have hLCD : Real.sqrt (Real.sqrt (2 * CD)) ≤ Real.log P :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hLP
  have hLKZ : 2 * KZ ≤ Real.log P :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hLP
  set L : ℝ := Real.log P with hLd
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hP1 : 1 ≤ P := by
    have : Real.exp 0 ≤ Real.exp L := Real.exp_le_exp.mpr hL0.le
    rwa [Real.exp_zero, Real.exp_log hP0] at this
  have hPexp : Real.exp (L / 2) ≤ P :=
    (Real.exp_le_exp.mpr (by linarith)).trans (Real.exp_log hP0).le
  have hPsq : Real.exp (L / 2) ≤ Real.sqrt P := by
    rw [Real.le_sqrt (Real.exp_pos _).le hP0.le, ← Real.exp_nat_mul]
    have : (2 : ℕ) * (L / 2) = L := by push_cast; ring
    rw [this, Real.exp_log hP0]
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  -- `Z₁`, `Z`, `κ`
  set Z₁ : ℝ := KZ₁ * L with hZ₁d
  set Z : ℝ := 4 * Z₁ with hZd
  have hZeq : Z = KZ * L := by rw [hZd, hZ₁d, hKZd]; ring
  have hZ23 : 23 ≤ Z := by rw [hZeq]; nlinarith only [hKZ, hL4]
  have hc₀Z : |c₀| + 1 ≤ Z := by rw [hZeq]; nlinarith only [hKZ, hLc₀, hL1]
  have hZ1le : 1 ≤ Z := by linarith only [hZ23]
  have hZleA : Z ≤ KZ * a := by rw [hZeq]; nlinarith only [hKZ, hLa]
  have h1Z : 1 + Z ≤ 2 * KZ * a := by nlinarith only [hZleA, hKZ, ha1]
  have hZc0 : Z + |c₀| ≤ 2 * KZ * a := by
    have hc0a : |c₀| ≤ a := by linarith only [hLc₀, hLa]
    nlinarith only [hZleA, hKZ, ha0, hc0a]
  have hZ₁Z : Z₁ + 1 ≤ Z := by rw [hZd, hZ₁d]; nlinarith only [hKZ₁, hL1]
  -- Polynomials vs `P`
  have hpol1 : (54 * KZ + 480 + 16 * KZ + 16 * |c₀| + 1) * L ^ 2 ≤ P :=
    (hL₁ L hLL₁).trans hPexp
  have hLsq : L ≤ L ^ 2 := by nlinarith only [hL1]
  have h1Lsq : 1 ≤ L ^ 2 := by nlinarith only [hL1]
  have hc0nn : 0 ≤ |c₀| := abs_nonneg c₀
  have h4Z : 4 * Z ≤ P := by
    rw [hZeq]
    nlinarith only [hpol1, hLsq, hKZ, hc0nn]
  have hZP4 : Z + |c₀| ≤ P / 4 := by
    rw [hZeq]
    nlinarith only [hpol1, hLsq, h1Lsq, hKZ, hc0nn]
  have h18aZ : 18 * a * Z ≤ P := by
    rw [hZeq]
    have hKZL0 : 0 ≤ KZ * L := by positivity
    have h1 : 18 * a * (KZ * L) ≤ 54 * KZ * L ^ 2 := by
      have := mul_le_mul_of_nonneg_right ha3 hKZL0
      linarith only [this, show 18 * (3 * L) * (KZ * L) = 54 * KZ * L ^ 2 by ring,
        show 18 * a * (KZ * L) = 18 * (a * (KZ * L)) by ring,
        show 18 * (3 * L * (KZ * L)) = 18 * (3 * L) * (KZ * L) by ring]
    nlinarith only [hpol1, h1, hL0, hKZ, hc0nn]
  have h160a : 160 * a ≤ P := by
    have h1 : 160 * a ≤ 480 * L := by linarith only [ha3]
    nlinarith only [hpol1, h1, hLsq, hKZ, hc0nn]
  -- `κ = √‖z‖ / P ≤ a⁻⁶`
  set κ : ℝ := √‖z‖ / P with hκd
  have hκ0 : 0 ≤ κ := by rw [hκd]; positivity
  have hκle : κ ≤ 1 / a ^ 6 := by
    rw [hκd, div_le_div_iff₀ hP0 (by positivity)]
    have h1 : √‖z‖ ≤ √(P ^ 2 / a ^ 12) := Real.sqrt_le_sqrt hzhi
    have h2 : √(P ^ 2 / a ^ 12) = P / a ^ 6 := by
      rw [show P ^ 2 / a ^ 12 = (P / a ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h3 : √‖z‖ ≤ P / a ^ 6 := h1.trans h2.le
    rw [le_div_iff₀ (by positivity)] at h3
    linarith only [h3]
  have hsz : √‖z‖ ≤ P / a ^ 6 := by
    have := mul_le_mul_of_nonneg_right hκle hP0.le
    rwa [hκd, div_mul_cancel₀ _ hP0.ne', one_div_mul_eq_div] at this
  have h8LPz : 8 * (8 * √‖z‖ + a) * Z ≤ P := by
    have h1 : 64 * √‖z‖ * Z ≤ P / 2 := by
      have hκZ : κ * Z ≤ KZ / a ^ 5 := by
        calc κ * Z ≤ (1 / a ^ 6) * (KZ * a) := mul_le_mul hκle hZleA (by linarith only [hZ1le]) (by positivity)
          _ = KZ / a ^ 5 := by field_simp
      have h64 : 64 * (KZ / a ^ 5) ≤ 1 / 2 := by
        rw [show 64 * (KZ / a ^ 5) = 64 * KZ / a ^ 5 by ring,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        have ha2 : 640000 ≤ a ^ 2 := by nlinarith only [ha800]
        have ha4 : (128 : ℝ) ≤ a ^ 4 := by
          have : a ^ 2 ≤ a ^ 4 := by nlinarith only [ha2]
          linarith only [ha2, this]
        have ha5 : 128 * a ≤ a ^ 5 := by
          have := mul_le_mul_of_nonneg_right ha4 ha0.le
          linarith only [this, show a ^ 4 * a = a ^ 5 by ring]
        have hKZa : 128 * KZ ≤ 128 * a := by linarith only [hLKZ, hLa, ha0]
        linarith only [ha5, hKZa]
      have hmul : 64 * √‖z‖ * Z = (64 * (κ * Z)) * P := by rw [hκd]; field_simp
      rw [hmul]
      have h64k : 64 * (κ * Z) ≤ 1 / 2 := by linarith only [hκZ, h64]
      nlinarith only [h64k, hP0]
    have h2 : 8 * a * Z ≤ P / 2 := by linarith only [h18aZ, show 0 ≤ a * Z by positivity]
    linarith only [h1, h2]
  -- `δ = 3 C a⁶ / P ≤ 1 / 4`
  set δ : ℝ := 3 * C * a ^ 6 / P with hδd
  have hδ0 : 0 ≤ δ := by rw [hδd]; positivity
  have hδ14 : δ ≤ 1 / 4 := by
    have ha6 : a ^ 6 ≤ (3 * L) ^ 6 := pow_le_pow_left₀ ha0.le ha3 6
    rw [mul_pow] at ha6
    have h1 : 12 * C * a ^ 6 ≤ (12 * C * 3 ^ 6 + 1) * L ^ 6 := by
      have : 12 * C * a ^ 6 ≤ 12 * C * (3 ^ 6 * L ^ 6) :=
        mul_le_mul_of_nonneg_left ha6 (by positivity)
      have : 0 ≤ L ^ 6 := by positivity
      linarith
    have h2 : 12 * C * a ^ 6 ≤ P := h1.trans ((hL₂ L hLL₂).trans hPexp)
    rw [hδd, div_le_div_iff₀ hP0 (by norm_num)]; linarith
  have hP26 : (1 : ℝ) / P ^ 26 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ hP1
  refine ⟨⟨hZ23, hc₀Z, h4Z, hZP4, h18aZ, h160a, h8LPz, hδ14, hP26, hP1, hZ₁Z⟩, ?_⟩
  -- Exponential decay bounds
  have hPsqP : P ≤ P ^ 2 := by nlinarith only [hP1]
  have heZ2 : Real.exp (-(Z / 2)) ≤ 1 / P ^ 2 := by
    have h1 : Z / 2 = (2 * KZ₁) * L := by rw [hZd, hZ₁d]; ring
    rw [h1]; exact exp_neg_mul_log_le_inv_pow hP1 (by push_cast; linarith only [hKZ₁])
  have heZ2_1 : Real.exp (-(Z / 2)) ≤ 1 / P :=
    heZ2.trans (div_le_div_of_nonneg_left zero_le_one hP0 hPsqP)
  have heZY : Real.exp (-((Z - (Z₁ + 1)) / 3)) ≤ 3 / P ^ 2 := by
    have h1 : Real.exp (-((Z - (Z₁ + 1)) / 3)) =
        Real.exp (1 / 3) * Real.exp (-(KZ₁ * L)) := by
      rw [← Real.exp_add, hZd, hZ₁d]; congr 1; ring
    rw [h1]
    have he13 : Real.exp (1 / 3) ≤ 3 := by
      have := Real.exp_one_lt_d9
      exact (Real.exp_le_exp.mpr (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans (by linarith)
    have h2 : Real.exp (-(KZ₁ * L)) ≤ 1 / P ^ 2 :=
      exp_neg_mul_log_le_inv_pow hP1 (by push_cast; linarith only [hKZ₁])
    calc Real.exp (1 / 3) * Real.exp (-(KZ₁ * L)) ≤ 3 * (1 / P ^ 2) :=
          mul_le_mul he13 h2 (Real.exp_pos _).le (by norm_num)
      _ = 3 / P ^ 2 := by ring
  have heZY_1 : Real.exp (-((Z - (Z₁ + 1)) / 3)) ≤ 3 / P :=
    heZY.trans (div_le_div_of_nonneg_left (by norm_num) hP0 hPsqP)
  have heZ1 : Real.exp (-(Z₁ / 48)) ≤ 1 / P ^ 2 := by
    have h1 : Z₁ / 48 = (KZ₁ / 48) * L := by rw [hZ₁d]; ring
    rw [h1]; exact exp_neg_mul_log_le_inv_pow hP1 (by push_cast; linarith only [hKZ₁])
  have heZ1_1 : Real.exp (-(Z₁ / 48)) ≤ 1 / P :=
    heZ1.trans (div_le_div_of_nonneg_left zero_le_one hP0 hPsqP)
  -- Common power ratios
  have ha2a10 : a ^ 2 ≤ a ^ 10 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha3a10 : a ^ 3 ≤ a ^ 10 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha6a10 : a ^ 6 ≤ a ^ 10 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha9a10 : a ^ 9 ≤ a ^ 10 := pow_le_pow_right₀ ha1 (by norm_num)
  have h1a10 : (1 : ℝ) ≤ a ^ 10 := one_le_pow₀ ha1
  have ha4a9 : 1 / a ^ 9 ≤ 1 / a ^ 4 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ ha1 (by norm_num))
  have ha4a5 : 1 / a ^ 5 ≤ 1 / a ^ 4 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ ha1 (by norm_num))
  -- Key `κ` & `escBound` bounds
  have hκZ : κ * Z ≤ KZ / a ^ 5 := by
    calc κ * Z ≤ (1 / a ^ 6) * (KZ * a) := mul_le_mul hκle hZleA (by linarith) (by positivity)
      _ = KZ / a ^ 5 := by field_simp
  have hκZ2 : κ * ((1 + Z) * Z) ≤ 2 * KZ ^ 2 / a ^ 4 := by
    have h1 : (1 + Z) * Z ≤ 2 * KZ ^ 2 * a ^ 2 := by
      calc (1 + Z) * Z ≤ (2 * KZ * a) * (KZ * a) :=
            mul_le_mul h1Z hZleA (by linarith) (by positivity)
        _ = 2 * KZ ^ 2 * a ^ 2 := by ring
    calc κ * ((1 + Z) * Z) ≤ (1 / a ^ 6) * (2 * KZ ^ 2 * a ^ 2) :=
          mul_le_mul hκle h1 (by positivity) (by positivity)
      _ = 2 * KZ ^ 2 / a ^ 4 := by field_simp
  have hesc : escBound P z ≤ 5 / a ^ 12 := by
    unfold escBound
    have h1 : ‖z‖ / P ^ 2 ≤ 1 / a ^ 12 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hzhi; linarith
    calc 5 * ‖z‖ / P ^ 2 = 5 * (‖z‖ / P ^ 2) := by ring
      _ ≤ 5 * (1 / a ^ 12) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 5 / a ^ 12 := by ring
  have hesc1 : escBound P z ≤ 1 := hesc.trans (by
    rw [div_le_one (by positivity)]
    have : (5 : ℝ) ≤ a ^ 1 := by linarith
    exact this.trans (pow_le_pow_right₀ ha1 (by norm_num)))
  -- Bound `D = sectorFuelD`
  set D : ℝ := sectorFuelD P Z (Z₁ + 1) δ z with hDd
  have hD_le : D ≤ CD / a ^ 4 + CND * a ^ 10 / P := by
    rw [hDd]; unfold sectorFuelD
    have hT1 : (37 * (√‖z‖ / P) + Real.exp (-(Z / 2))) *
          (3 * (1 + Z) * (2 * Rcp)) * (12 * 1606 * Z) ≤
        37 * 6 * Rcp * (12 * 1606) * (2 * KZ ^ 2) / a ^ 4 +
          6 * Rcp * (12 * 1606) * (2 * KZ ^ 2) * a ^ 10 / P := by
      have h1Z2 : (1 + Z) * Z ≤ 2 * KZ ^ 2 * a ^ 2 := by
        calc (1 + Z) * Z ≤ (2 * KZ * a) * (KZ * a) :=
              mul_le_mul h1Z hZleA (by linarith) (by positivity)
          _ = 2 * KZ ^ 2 * a ^ 2 := by ring
      have he1 : Real.exp (-(Z / 2)) * ((1 + Z) * Z) ≤ 2 * KZ ^ 2 * a ^ 10 / P := by
        calc Real.exp (-(Z / 2)) * ((1 + Z) * Z)
            ≤ (1 / P) * (2 * KZ ^ 2 * a ^ 2) :=
              mul_le_mul heZ2_1 h1Z2 (by positivity) (by positivity)
          _ = 2 * KZ ^ 2 * a ^ 2 / P := by ring
          _ ≤ 2 * KZ ^ 2 * a ^ 10 / P := by gcongr
      have heq : (37 * (√‖z‖ / P) + Real.exp (-(Z / 2))) *
            (3 * (1 + Z) * (2 * Rcp)) * (12 * 1606 * Z) =
          37 * 6 * Rcp * (12 * 1606) * (κ * ((1 + Z) * Z)) +
            6 * Rcp * (12 * 1606) * (Real.exp (-(Z / 2)) * ((1 + Z) * Z)) := by
        rw [hκd]; ring
      rw [heq]
      apply add_le_add
      · calc 37 * 6 * Rcp * (12 * 1606) * (κ * ((1 + Z) * Z))
            ≤ 37 * 6 * Rcp * (12 * 1606) * (2 * KZ ^ 2 / a ^ 4) :=
              mul_le_mul_of_nonneg_left hκZ2 (by positivity)
          _ = _ := by ring
      · calc 6 * Rcp * (12 * 1606) * (Real.exp (-(Z / 2)) * ((1 + Z) * Z))
            ≤ 6 * Rcp * (12 * 1606) * (2 * KZ ^ 2 * a ^ 10 / P) :=
              mul_le_mul_of_nonneg_left he1 (by positivity)
          _ = _ := by ring
    have hT2 : Real.exp 1 * CL1act * Z ^ 2 * (3 * (2 * Rcp) *
          ((δ + escBound P z) * (1 + Z) +
            (1 + escBound P z) * Real.exp (-((Z - (Z₁ + 1)) / 3)))) ≤
        Real.exp 1 * CL1act * 6 * Rcp * (10 * KZ ^ 3) / a ^ 4 +
          Real.exp 1 * CL1act * 6 * Rcp * (3 * C * (2 * KZ ^ 3) + 6 * KZ ^ 2) * a ^ 10 / P := by
      have hZ2a : Z ^ 2 ≤ KZ ^ 2 * a ^ 2 := by
        calc Z ^ 2 ≤ (KZ * a) ^ 2 := pow_le_pow_left₀ (by linarith) hZleA 2
          _ = KZ ^ 2 * a ^ 2 := by ring
      have hZ3a : Z ^ 2 * (1 + Z) ≤ 2 * KZ ^ 3 * a ^ 3 := by
        calc Z ^ 2 * (1 + Z) ≤ (KZ ^ 2 * a ^ 2) * (2 * KZ * a) :=
              mul_le_mul hZ2a h1Z (by linarith) (by positivity)
          _ = 2 * KZ ^ 3 * a ^ 3 := by ring
      have hp1 : Z ^ 2 * (δ * (1 + Z)) ≤ 3 * C * (2 * KZ ^ 3) * a ^ 10 / P := by
        calc Z ^ 2 * (δ * (1 + Z)) = δ * (Z ^ 2 * (1 + Z)) := by ring
          _ ≤ (3 * C * a ^ 6 / P) * (2 * KZ ^ 3 * a ^ 3) :=
              mul_le_mul le_rfl hZ3a (by positivity) hδ0
          _ = 3 * C * (2 * KZ ^ 3) * a ^ 9 / P := by ring
          _ ≤ 3 * C * (2 * KZ ^ 3) * a ^ 10 / P := by gcongr
      have hp2 : Z ^ 2 * (escBound P z * (1 + Z)) ≤ 10 * KZ ^ 3 / a ^ 4 := by
        calc Z ^ 2 * (escBound P z * (1 + Z)) = escBound P z * (Z ^ 2 * (1 + Z)) := by ring
          _ ≤ (5 / a ^ 12) * (2 * KZ ^ 3 * a ^ 3) :=
              mul_le_mul hesc hZ3a (by positivity) (by positivity)
          _ = 10 * KZ ^ 3 * (1 / a ^ 9) := by field_simp; ring
          _ ≤ 10 * KZ ^ 3 * (1 / a ^ 4) := mul_le_mul_of_nonneg_left ha4a9 (by positivity)
          _ = 10 * KZ ^ 3 / a ^ 4 := by ring
      have hp3 : Z ^ 2 * ((1 + escBound P z) * Real.exp (-((Z - (Z₁ + 1)) / 3))) ≤
          6 * KZ ^ 2 * a ^ 10 / P := by
        have h2e : (1 + escBound P z) * Real.exp (-((Z - (Z₁ + 1)) / 3)) ≤ 6 / P := by
          calc (1 + escBound P z) * Real.exp (-((Z - (Z₁ + 1)) / 3))
              ≤ 2 * (3 / P) :=
                mul_le_mul (by linarith) heZY_1 (Real.exp_pos _).le (by norm_num)
            _ = 6 / P := by ring
        have hesc0 : 0 ≤ escBound P z := by unfold escBound; positivity
        calc Z ^ 2 * ((1 + escBound P z) * Real.exp (-((Z - (Z₁ + 1)) / 3)))
            ≤ (KZ ^ 2 * a ^ 2) * (6 / P) := mul_le_mul hZ2a h2e (by positivity) (by positivity)
          _ = 6 * KZ ^ 2 * a ^ 2 / P := by ring
          _ ≤ 6 * KZ ^ 2 * a ^ 10 / P := by gcongr
      have hbr : Z ^ 2 * ((δ + escBound P z) * (1 + Z) +
            (1 + escBound P z) * Real.exp (-((Z - (Z₁ + 1)) / 3))) ≤
          10 * KZ ^ 3 / a ^ 4 + (3 * C * (2 * KZ ^ 3) + 6 * KZ ^ 2) * a ^ 10 / P := by
        have e : Z ^ 2 * ((δ + escBound P z) * (1 + Z) +
              (1 + escBound P z) * Real.exp (-((Z - (Z₁ + 1)) / 3))) =
            Z ^ 2 * (δ * (1 + Z)) + Z ^ 2 * (escBound P z * (1 + Z)) +
              Z ^ 2 * ((1 + escBound P z) * Real.exp (-((Z - (Z₁ + 1)) / 3))) := by ring
        rw [e]
        exact (add_le_add (add_le_add hp1 hp2) hp3).trans (le_of_eq (by ring))
      have heq : Real.exp 1 * CL1act * Z ^ 2 * (3 * (2 * Rcp) *
            ((δ + escBound P z) * (1 + Z) +
              (1 + escBound P z) * Real.exp (-((Z - (Z₁ + 1)) / 3)))) =
          Real.exp 1 * CL1act * 6 * Rcp * (Z ^ 2 * ((δ + escBound P z) * (1 + Z) +
            (1 + escBound P z) * Real.exp (-((Z - (Z₁ + 1)) / 3)))) := by ring
      rw [heq]
      calc Real.exp 1 * CL1act * 6 * Rcp * _
          ≤ Real.exp 1 * CL1act * 6 * Rcp *
              (10 * KZ ^ 3 / a ^ 4 + (3 * C * (2 * KZ ^ 3) + 6 * KZ ^ 2) * a ^ 10 / P) :=
            mul_le_mul_of_nonneg_left hbr (by positivity)
        _ = _ := by ring
    have hpos1 : (0 : ℝ) ≤ 1 / a ^ 4 := by positivity
    have hpos2 : (0 : ℝ) ≤ a ^ 10 / P := by positivity
    have hfin := add_le_add hT1 hT2
    rw [hCDd, hCNDd]
    have e1 : ((37 * 6 * Rcp * (12 * 1606) * (2 * KZ ^ 2) +
          Real.exp 1 * CL1act * 6 * Rcp * (10 * KZ ^ 3)) + 1) / a ^ 4 =
        37 * 6 * Rcp * (12 * 1606) * (2 * KZ ^ 2) / a ^ 4 +
          Real.exp 1 * CL1act * 6 * Rcp * (10 * KZ ^ 3) / a ^ 4 + 1 / a ^ 4 := by ring
    have e2 : ((6 * Rcp * (12 * 1606) * (2 * KZ ^ 2) +
          Real.exp 1 * CL1act * 6 * Rcp * (3 * C * (2 * KZ ^ 3) + 6 * KZ ^ 2)) + 1) * a ^ 10 / P =
        6 * Rcp * (12 * 1606) * (2 * KZ ^ 2) * a ^ 10 / P +
          Real.exp 1 * CL1act * 6 * Rcp * (3 * C * (2 * KZ ^ 3) + 6 * KZ ^ 2) * a ^ 10 / P +
            a ^ 10 / P := by ring
    linarith
  -- Show `T2 ≤ 1` for the rank-one product `L1 * (Rvv + T2) * 3`
  set s : ℝ := 9 * a * Z / (2 * P) + δ with hsd
  have hs_le : s ≤ (9 * KZ / 2 + 3 * C) * a ^ 10 / P := by
    rw [hsd, hδd]
    have h1 : 9 * a * Z / (2 * P) ≤ (9 * KZ / 2) * a ^ 10 / P := by
      have : a * Z ≤ KZ * a ^ 2 := by
        have := mul_le_mul_of_nonneg_left hZleA ha0.le
        linarith only [this, show a * (KZ * a) = KZ * a ^ 2 by ring]
      have : a * Z ≤ KZ * a ^ 10 := this.trans (by gcongr)
      rw [show 9 * a * Z / (2 * P) = 9 / 2 * (a * Z) / P by ring]
      calc 9 / 2 * (a * Z) / P ≤ 9 / 2 * (KZ * a ^ 10) / P := by gcongr
        _ = (9 * KZ / 2) * a ^ 10 / P := by ring
    have h2 : 3 * C * a ^ 6 / P ≤ 3 * C * a ^ 10 / P := by gcongr
    exact (add_le_add h1 h2).trans (le_of_eq (by ring))
  set T2 : ℝ := D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Rvv + s * Rvv with hT2d
  have h2Z_e : 2 * (2 + Z) * Real.exp (-(Z / 2)) ≤ 4 * KZ * a ^ 10 / P := by
    have h1 : 2 + Z ≤ 2 * KZ * a := by nlinarith only [hZleA, hKZ, ha1]
    calc 2 * (2 + Z) * Real.exp (-(Z / 2)) ≤ 2 * (2 * KZ * a) * (1 / P) :=
          mul_le_mul (by linarith) heZ2_1 (Real.exp_pos _).le (by positivity)
      _ = 4 * KZ * a / P := by ring
      _ ≤ 4 * KZ * a ^ 10 / P := by
          have : a ≤ a ^ 10 := by
            calc a = a ^ 1 := (pow_one a).symm
              _ ≤ a ^ 10 := pow_le_pow_right₀ ha1 (by norm_num)
          gcongr
  have hT2_le : T2 ≤ CD / a ^ 4 + (CND + 4 * KZ * Rvv + (9 * KZ / 2 + 3 * C) * Rvv) * a ^ 10 / P := by
    rw [hT2d]
    have h1 : 2 * (2 + Z) * Real.exp (-(Z / 2)) * Rvv ≤ 4 * KZ * Rvv * a ^ 10 / P := by
      calc _ ≤ (4 * KZ * a ^ 10 / P) * Rvv := mul_le_mul_of_nonneg_right h2Z_e (Real.sqrt_nonneg _)
        _ = _ := by ring
    have h2 : s * Rvv ≤ (9 * KZ / 2 + 3 * C) * Rvv * a ^ 10 / P := by
      calc _ ≤ ((9 * KZ / 2 + 3 * C) * a ^ 10 / P) * Rvv :=
            mul_le_mul_of_nonneg_right hs_le (Real.sqrt_nonneg _)
        _ = _ := by ring
    exact (add_le_add (add_le_add hD_le h1) h2).trans (le_of_eq (by ring))
  have hD_small : CD / a ^ 4 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : Real.sqrt (2 * CD) ≤ L ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hLCD 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have h2 : 2 * CD ≤ L ^ 4 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt (by positivity)] at this
      linarith [show (L ^ 2) ^ 2 = L ^ 4 by ring]
    have h3 : L ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ hL0.le hLa 4
    linarith
  have hCT2_small : CT2 * a ^ 10 / P ≤ 1 / 4 := by
    have ha10 : a ^ 10 ≤ (3 * L) ^ 10 := pow_le_pow_left₀ ha0.le ha3 10
    rw [mul_pow] at ha10
    have h1 : 4 * CT2 * a ^ 10 ≤ (4 * CT2 * 3 ^ 10 + 1) * L ^ 10 := by
      have := mul_le_mul_of_nonneg_left ha10 (by positivity : 0 ≤ 4 * CT2)
      have : 0 ≤ L ^ 10 := by positivity
      linarith
    have h2 : 4 * CT2 * a ^ 10 ≤ P := h1.trans ((hL₃ L hLL₃).trans hPexp)
    rw [div_le_div_iff₀ hP0 (by norm_num)]; linarith
  have hT2_1 : T2 ≤ 1 := by
    rw [← hCT2d] at hT2_le; linarith
  -- Now bound each of the 4 blocks of `sectorBlockErr` and `2 * sectorTailErr`
  set L1 : ℝ := 2 ^ 22 * √‖z‖ * ((Z + |c₀|) / P) + 64 * Real.exp (625 / 4) * (1 / P ^ 26) / ‖z‖
    with hL1d
  have hz1 : 1 ≤ ‖z‖ := by nlinarith only [hzlo, ha800]
  have hP26P : (1 : ℝ) / P ^ 26 ≤ 1 / P :=
    div_le_div_of_nonneg_left zero_le_one hP0 (by
      calc P = P ^ 1 := (pow_one P).symm
        _ ≤ P ^ 26 := pow_le_pow_right₀ hP1 (by norm_num))
  have hL1_le : L1 ≤ 2 ^ 22 * (2 * KZ) / a ^ 4 + 64 * Real.exp (625 / 4) * a ^ 10 / P := by
    rw [hL1d]
    have h1 : 2 ^ 22 * √‖z‖ * ((Z + |c₀|) / P) ≤ 2 ^ 22 * (2 * KZ) / a ^ 4 := by
      have hκZc : κ * (Z + |c₀|) ≤ 2 * KZ / a ^ 4 := by
        calc κ * (Z + |c₀|) ≤ (1 / a ^ 6) * (2 * KZ * a) :=
              mul_le_mul hκle hZc0 (by linarith [abs_nonneg c₀]) (by positivity)
          _ = 2 * KZ * (1 / a ^ 5) := by field_simp
          _ ≤ 2 * KZ * (1 / a ^ 4) := mul_le_mul_of_nonneg_left ha4a5 (by positivity)
          _ = 2 * KZ / a ^ 4 := by ring
      have heq : 2 ^ 22 * √‖z‖ * ((Z + |c₀|) / P) = 2 ^ 22 * (κ * (Z + |c₀|)) := by
        rw [hκd]; ring
      rw [heq]
      calc 2 ^ 22 * (κ * (Z + |c₀|)) ≤ 2 ^ 22 * (2 * KZ / a ^ 4) :=
            mul_le_mul_of_nonneg_left hκZc (by positivity)
        _ = 2 ^ 22 * (2 * KZ) / a ^ 4 := by ring
    have h2 : 64 * Real.exp (625 / 4) * (1 / P ^ 26) / ‖z‖ ≤
        64 * Real.exp (625 / 4) * a ^ 10 / P := by
      have hdiv : (1 / P ^ 26) / ‖z‖ ≤ a ^ 10 / P := by
        calc (1 / P ^ 26) / ‖z‖ ≤ (1 / P ^ 26) / 1 :=
              div_le_div_of_nonneg_left (by positivity) one_pos hz1
          _ = 1 / P ^ 26 := div_one _
          _ ≤ 1 / P := hP26P
          _ ≤ a ^ 10 / P := div_le_div_of_nonneg_right h1a10 hP0.le
      calc 64 * Real.exp (625 / 4) * (1 / P ^ 26) / ‖z‖
          = 64 * Real.exp (625 / 4) * ((1 / P ^ 26) / ‖z‖) := by ring
        _ ≤ 64 * Real.exp (625 / 4) * (a ^ 10 / P) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 64 * Real.exp (625 / 4) * a ^ 10 / P := by ring
    linarith
  have hB1 : 2 * D + 9 * s * Crho ≤
      2 * CD / a ^ 4 + (2 * CND + 9 * (9 * KZ / 2 + 3 * C) * Crho) * a ^ 10 / P := by
    have h1 := mul_le_mul_of_nonneg_left hD_le (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : 9 * s * Crho ≤ 9 * (9 * KZ / 2 + 3 * C) * Crho * a ^ 10 / P := by
      calc 9 * s * Crho = 9 * Crho * s := by ring
        _ ≤ 9 * Crho * ((9 * KZ / 2 + 3 * C) * a ^ 10 / P) :=
            mul_le_mul_of_nonneg_left hs_le (by positivity)
        _ = 9 * (9 * KZ / 2 + 3 * C) * Crho * a ^ 10 / P := by ring
    exact (add_le_add h1 h2).trans (le_of_eq (by ring))
  have hB2 : L1 * (Rvv + T2) * 3 +
        1536 * (T2 * 3 + Rvv * (6 * (8 * √‖z‖ + a) * Z / P + δ)) ≤
      (2 ^ 22 * (2 * KZ) * (Rvv + 1) * 3 + 1536 * (CD * 3 + Rvv * (48 * KZ))) / a ^ 4 +
      (64 * Real.exp (625 / 4) * (Rvv + 1) * 3 +
        1536 * ((CND + 4 * KZ * Rvv + (9 * KZ / 2 + 3 * C) * Rvv) * 3 +
          Rvv * (6 * KZ + 3 * C))) * a ^ 10 / P := by
    have hL10 : 0 ≤ L1 := by rw [hL1d]; positivity
    have hT20 : 0 ≤ T2 := by
      rw [hT2d]
      have hD0 : 0 ≤ D := sectorFuelD_nonneg (z := z) (Y := Z₁ + 1) hP0 (by linarith only [hZ1le]) hδ0
      have hs0 : 0 ≤ s := by rw [hsd]; positivity
      have h2Z0 : 0 ≤ 2 + Z := by linarith only [hZ1le]
      positivity
    have hp1 : L1 * (Rvv + T2) * 3 ≤
        2 ^ 22 * (2 * KZ) * (Rvv + 1) * 3 / a ^ 4 +
          64 * Real.exp (625 / 4) * (Rvv + 1) * 3 * a ^ 10 / P := by
      have h1 : L1 * (Rvv + T2) * 3 ≤
          (2 ^ 22 * (2 * KZ) / a ^ 4 + 64 * Real.exp (625 / 4) * a ^ 10 / P) * (Rvv + 1) * 3 := by
        have h2 := mul_le_mul hL1_le (by linarith only [hT2_1] : Rvv + T2 ≤ Rvv + 1) (by positivity)
          (by positivity)
        linarith only [h2]
      exact h1.trans (le_of_eq (by ring))
    have hmid : 6 * (8 * √‖z‖ + a) * Z / P + δ ≤
        48 * KZ / a ^ 4 + (6 * KZ + 3 * C) * a ^ 10 / P := by
      have h1 : 48 * √‖z‖ * Z / P ≤ 48 * KZ / a ^ 4 := by
        have : 48 * √‖z‖ * Z / P = 48 * (κ * Z) := by rw [hκd]; ring
        rw [this]
        calc 48 * (κ * Z) ≤ 48 * (KZ / a ^ 5) := mul_le_mul_of_nonneg_left hκZ (by norm_num)
          _ = 48 * KZ * (1 / a ^ 5) := by ring
          _ ≤ 48 * KZ * (1 / a ^ 4) := mul_le_mul_of_nonneg_left ha4a5 (by positivity)
          _ = 48 * KZ / a ^ 4 := by ring
      have h2 : 6 * a * Z / P ≤ 6 * KZ * a ^ 10 / P := by
        have : a * Z ≤ KZ * a ^ 2 := by
          have := mul_le_mul_of_nonneg_left hZleA ha0.le
          linarith only [this, show a * (KZ * a) = KZ * a ^ 2 by ring]
        have : a * Z ≤ KZ * a ^ 10 := this.trans (by gcongr)
        calc 6 * a * Z / P = 6 * (a * Z) / P := by ring
          _ ≤ 6 * (KZ * a ^ 10) / P := by gcongr
          _ = 6 * KZ * a ^ 10 / P := by ring
      have h3 : δ ≤ 3 * C * a ^ 10 / P := by rw [hδd]; gcongr
      have heq : 6 * (8 * √‖z‖ + a) * Z / P + δ = 48 * √‖z‖ * Z / P + 6 * a * Z / P + δ := by ring
      rw [heq]
      exact (add_le_add (add_le_add h1 h2) h3).trans (le_of_eq (by ring))
    have hp2 : Rvv * (6 * (8 * √‖z‖ + a) * Z / P + δ) ≤
        Rvv * (48 * KZ) / a ^ 4 + Rvv * (6 * KZ + 3 * C) * a ^ 10 / P :=
      (mul_le_mul_of_nonneg_left hmid (Real.sqrt_nonneg Cvv)).trans (le_of_eq (by ring))
    have hp3 : T2 * 3 ≤ CD * 3 / a ^ 4 +
        (CND + 4 * KZ * Rvv + (9 * KZ / 2 + 3 * C) * Rvv) * 3 * a ^ 10 / P :=
      (mul_le_mul_of_nonneg_right hT2_le (by norm_num)).trans (le_of_eq (by ring))
    exact (add_le_add hp1 (mul_le_mul_of_nonneg_left (add_le_add hp3 hp2) (by norm_num))).trans
      (le_of_eq (by ring))
  have hB3 : 400 * (1 / P ^ 26) * P ^ 2 / ‖z‖ ^ 2 ≤ 400 * a ^ 10 / P := by
    have hz2 : (1 : ℝ) ≤ ‖z‖ ^ 2 := one_le_pow₀ hz1
    have hP24 : P ^ 2 / P ^ 26 ≤ 1 / P := by
      rw [div_le_div_iff₀ (by positivity) hP0]
      have : P ^ 3 ≤ P ^ 26 := pow_le_pow_right₀ hP1 (by norm_num)
      linarith [show P ^ 2 * P = P ^ 3 by ring, show 1 * P ^ 26 = P ^ 26 by ring]
    calc 400 * (1 / P ^ 26) * P ^ 2 / ‖z‖ ^ 2
        ≤ 400 * (1 / P ^ 26) * P ^ 2 / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hz2
      _ = 400 * (P ^ 2 / P ^ 26) := by ring
      _ ≤ 400 * (1 / P) := mul_le_mul_of_nonneg_left hP24 (by norm_num)
      _ = 400 / P := by ring
      _ ≤ 400 * a ^ 10 / P := by
          have : (400 : ℝ) ≤ 400 * a ^ 10 := by linarith only [h1a10]
          exact div_le_div_of_nonneg_right this hP0.le
  have hB4 : (128 * (‖z‖ + a ^ 2 + a + 1) / √‖z‖ * (2 * Real.sqrt P) +
        Real.sqrt (2 * 16 ^ 2 + 2) * Real.sqrt a * (5 / 4 * P)) *
        (CL1act * Z ^ 2 / (ν * P ^ 2) * (2 * Real.sqrt P)) ≤
      (2048 * CL1act * KZ ^ 2 + 1) / a ^ 4 := by
    have hsPsq : Real.sqrt P * Real.sqrt P = P := Real.mul_self_sqrt hP0.le
    have hsplit : (128 * (‖z‖ + a ^ 2 + a + 1) / √‖z‖ * (2 * Real.sqrt P) +
          Real.sqrt (2 * 16 ^ 2 + 2) * Real.sqrt a * (5 / 4 * P)) *
          (CL1act * Z ^ 2 / (ν * P ^ 2) * (2 * Real.sqrt P)) =
        512 * CL1act * ((‖z‖ + a ^ 2 + a + 1) / √‖z‖ / P) * (Z ^ 2 / ν) +
          (5 / 2) * Real.sqrt (2 * 16 ^ 2 + 2) * CL1act * (Real.sqrt a * Z ^ 2 / (ν * Real.sqrt P)) := by
      have hsP0 : Real.sqrt P ≠ 0 := (Real.sqrt_pos.mpr hP0).ne'
      have hν0' : ν ≠ 0 := hν0.ne'
      have hP0' : P ≠ 0 := hP0.ne'
      have hsz0 : √‖z‖ ≠ 0 := (Real.sqrt_pos.mpr (by linarith only [hz1])).ne'
      field_simp
      rw [show Real.sqrt P ^ 2 = P from Real.sq_sqrt hP0.le]
      ring
    rw [hsplit]
    have hZ2a : Z ^ 2 ≤ KZ ^ 2 * a ^ 2 := by
      calc Z ^ 2 ≤ (KZ * a) ^ 2 := pow_le_pow_left₀ (by linarith only [hZ1le]) hZleA 2
        _ = KZ ^ 2 * a ^ 2 := by ring
    have hν2 : (1 : ℝ) / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν.1]
    have hp1 : 512 * CL1act * ((‖z‖ + a ^ 2 + a + 1) / √‖z‖ / P) * (Z ^ 2 / ν) ≤
        2048 * CL1act * KZ ^ 2 / a ^ 4 := by
      have hnum : ‖z‖ + a ^ 2 + a + 1 ≤ 2 * ‖z‖ := by nlinarith only [hzlo, ha800]
      have hsz2 : √‖z‖ * √‖z‖ = ‖z‖ := Real.mul_self_sqrt (norm_nonneg _)
      have hfrac : (‖z‖ + a ^ 2 + a + 1) / √‖z‖ / P ≤ 2 * κ := by
        rw [hκd]
        have h1 : (‖z‖ + a ^ 2 + a + 1) / √‖z‖ ≤ 2 * √‖z‖ := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith only [hz1]))]
          linarith only [hnum, show 2 * √‖z‖ * √‖z‖ = 2 * ‖z‖ by linarith only [hsz2]]
        calc (‖z‖ + a ^ 2 + a + 1) / √‖z‖ / P ≤ (2 * √‖z‖) / P :=
              div_le_div_of_nonneg_right h1 hP0.le
          _ = 2 * (√‖z‖ / P) := by ring
      have hZν : Z ^ 2 / ν ≤ 2 * KZ ^ 2 * a ^ 2 := by
        calc Z ^ 2 / ν = Z ^ 2 * (1 / ν) := by ring
          _ ≤ (KZ ^ 2 * a ^ 2) * 2 := mul_le_mul hZ2a hν2 (by positivity) (by positivity)
          _ = 2 * KZ ^ 2 * a ^ 2 := by ring
      calc 512 * CL1act * ((‖z‖ + a ^ 2 + a + 1) / √‖z‖ / P) * (Z ^ 2 / ν)
          ≤ 512 * CL1act * (2 * κ) * (2 * KZ ^ 2 * a ^ 2) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hfrac (by positivity)) hZν
                (by positivity) (by positivity)
        _ = 2048 * CL1act * KZ ^ 2 * (κ * a ^ 2) := by ring
        _ ≤ 2048 * CL1act * KZ ^ 2 * (1 / a ^ 4) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc κ * a ^ 2 ≤ (1 / a ^ 6) * a ^ 2 := mul_le_mul_of_nonneg_right hκle (by positivity)
                _ = 1 / a ^ 4 := by field_simp
        _ = 2048 * CL1act * KZ ^ 2 / a ^ 4 := by ring
    have hp2 : (5 / 2) * Real.sqrt (2 * 16 ^ 2 + 2) * CL1act *
          (Real.sqrt a * Z ^ 2 / (ν * Real.sqrt P)) ≤ 1 / a ^ 4 := by
      have hsa : Real.sqrt a ≤ a := by
        rw [Real.sqrt_le_left ha0.le]; nlinarith only [ha1]
      have hnum : (5 / 2) * Real.sqrt (2 * 16 ^ 2 + 2) * CL1act * (Real.sqrt a * Z ^ 2 / ν) * a ^ 4 ≤
          (5 * Real.sqrt (2 * 16 ^ 2 + 2) * CL1act * KZ ^ 2 * 3 ^ 7 + 1) * L ^ 7 := by
        have h1 : Real.sqrt a * Z ^ 2 / ν ≤ 2 * KZ ^ 2 * a ^ 3 := by
          have h2 : Real.sqrt a * Z ^ 2 ≤ a * (KZ ^ 2 * a ^ 2) :=
            mul_le_mul hsa hZ2a (by positivity) ha0.le
          calc Real.sqrt a * Z ^ 2 / ν = (Real.sqrt a * Z ^ 2) * (1 / ν) := by ring
            _ ≤ (a * (KZ ^ 2 * a ^ 2)) * 2 := mul_le_mul h2 hν2 (by positivity) (by positivity)
            _ = 2 * KZ ^ 2 * a ^ 3 := by ring
        have ha7 : a ^ 7 ≤ (3 * L) ^ 7 := pow_le_pow_left₀ ha0.le ha3 7
        rw [mul_pow] at ha7
        calc (5 / 2) * Real.sqrt (2 * 16 ^ 2 + 2) * CL1act * (Real.sqrt a * Z ^ 2 / ν) * a ^ 4
            ≤ (5 / 2) * Real.sqrt (2 * 16 ^ 2 + 2) * CL1act * (2 * KZ ^ 2 * a ^ 3) * a ^ 4 := by
                have := mul_le_mul_of_nonneg_left h1
                  (by positivity : 0 ≤ (5 / 2) * Real.sqrt (2 * 16 ^ 2 + 2) * CL1act)
                exact mul_le_mul_of_nonneg_right this (by positivity)
          _ = 5 * Real.sqrt (2 * 16 ^ 2 + 2) * CL1act * KZ ^ 2 * a ^ 7 := by ring
          _ ≤ 5 * Real.sqrt (2 * 16 ^ 2 + 2) * CL1act * KZ ^ 2 * (3 ^ 7 * L ^ 7) :=
                mul_le_mul_of_nonneg_left ha7 (by positivity)
          _ = 5 * Real.sqrt (2 * 16 ^ 2 + 2) * CL1act * KZ ^ 2 * 3 ^ 7 * L ^ 7 := by ring
          _ ≤ (5 * Real.sqrt (2 * 16 ^ 2 + 2) * CL1act * KZ ^ 2 * 3 ^ 7 + 1) * L ^ 7 := by
                have hL7 : 0 ≤ L ^ 7 := by positivity
                linarith only [hL7,
                  show (5 * Real.sqrt (2 * 16 ^ 2 + 2) * CL1act * KZ ^ 2 * 3 ^ 7 + 1) * L ^ 7 =
                    5 * Real.sqrt (2 * 16 ^ 2 + 2) * CL1act * KZ ^ 2 * 3 ^ 7 * L ^ 7 + L ^ 7 by ring]
      have hbound : (5 / 2) * Real.sqrt (2 * 16 ^ 2 + 2) * CL1act * (Real.sqrt a * Z ^ 2 / ν) * a ^ 4 ≤
          Real.sqrt P := hnum.trans ((hL₄ L hLL₄).trans hPsq)
      have heq : (5 / 2) * Real.sqrt (2 * 16 ^ 2 + 2) * CL1act *
            (Real.sqrt a * Z ^ 2 / (ν * Real.sqrt P)) =
          ((5 / 2) * Real.sqrt (2 * 16 ^ 2 + 2) * CL1act * (Real.sqrt a * Z ^ 2 / ν)) /
            Real.sqrt P := by ring
      rw [heq, div_le_div_iff₀ (Real.sqrt_pos.mpr hP0) (by positivity)]
      linarith only [hbound]
    exact (add_le_add hp1 hp2).trans (le_of_eq (by ring))
  have hTail : sectorTailErr a ρi (ν * P ^ 2 * (1 / 2)) (1 / P ^ 12) Z₁ z ≤
      (420000 + (3 * Rcr + 1536 * (Rvv + 1)) * 42) * a ^ 10 / P := by
    unfold sectorTailErr tailErrG
    have hKE : ν * P ^ 2 * (1 / 2) ≤ P ^ 2 / 2 := by nlinarith only [hν.2, sq_nonneg P]
    have h16z : 16 / ‖z‖ ≤ 16 := div_le_self (by norm_num) hz1
    have hKt : 64 * (1 + ν * P ^ 2 * (1 / 2) * (16 / ‖z‖)) +
          64 * (ν * P ^ 2 * (1 / 2)) * (16 / ‖z‖) ≤ 21000 * P ^ 2 := by
      have hprod : ν * P ^ 2 * (1 / 2) * (16 / ‖z‖) ≤ 8 * P ^ 2 := by
        calc ν * P ^ 2 * (1 / 2) * (16 / ‖z‖) ≤ (P ^ 2 / 2) * 16 :=
              mul_le_mul hKE h16z (by positivity) (by positivity)
          _ = 8 * P ^ 2 := by ring
      have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
      linarith
    have hsT : Real.sqrt (1 / P ^ 12) = 1 / P ^ 6 := by
      rw [show (1 : ℝ) / P ^ 12 = (1 / P ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hp1 : (64 * (1 + ν * P ^ 2 * (1 / 2) * (16 / ‖z‖)) +
          64 * (ν * P ^ 2 * (1 / 2)) * (16 / ‖z‖)) * ρi * Real.sqrt (1 / P ^ 12) ≤
        420000 * a ^ 10 / P := by
      rw [hsT]
      have hP3 : P ^ 3 / P ^ 6 ≤ 1 / P := by
        rw [div_le_div_iff₀ (by positivity) hP0]
        have : P ^ 4 ≤ P ^ 6 := pow_le_pow_right₀ hP1 (by norm_num)
        linarith [show P ^ 3 * P = P ^ 4 by ring, show 1 * P ^ 6 = P ^ 6 by ring]
      calc _ ≤ (21000 * P ^ 2) * (20 * P) * (1 / P ^ 6) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hKt hρ20 hρ0 (by positivity)) (by positivity)
        _ = 420000 * (P ^ 3 / P ^ 6) := by ring
        _ ≤ 420000 * (1 / P) := mul_le_mul_of_nonneg_left hP3 (by norm_num)
        _ = 420000 / P := by ring
        _ ≤ 420000 * a ^ 10 / P := by
            have : (420000 : ℝ) ≤ 420000 * a ^ 10 := by linarith only [h1a10]
            exact div_le_div_of_nonneg_right this hP0.le
    have hp2 : (3 * Rcr + 1536 * (Rvv + 1)) * (42 * Real.exp (-(Z₁ / 48))) ≤
        (3 * Rcr + 1536 * (Rvv + 1)) * 42 * a ^ 10 / P := by
      have h1 : Real.exp (-(Z₁ / 48)) ≤ a ^ 10 / P :=
        heZ1_1.trans (div_le_div_of_nonneg_right h1a10 hP0.le)
      calc (3 * Rcr + 1536 * (Rvv + 1)) * (42 * Real.exp (-(Z₁ / 48)))
          = (3 * Rcr + 1536 * (Rvv + 1)) * 42 * Real.exp (-(Z₁ / 48)) := by ring
        _ ≤ (3 * Rcr + 1536 * (Rvv + 1)) * 42 * (a ^ 10 / P) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    exact (add_le_add hp1 hp2).trans (le_of_eq (by ring))
  have hblk : sectorBlockErr a ν P c₀ Z (Z₁ + 1) δ (1 / P ^ 26) z +
        2 * sectorTailErr a ρi (ν * P ^ 2 * (1 / 2)) (1 / P ^ 12) Z₁ z ≤
      C_sec / a ^ 4 + CN_sec * a ^ 10 / P := by
    unfold sectorBlockErr
    dsimp only
    rw [← hDd, ← hsd, ← hT2d, ← hL1d]
    have hsum := add_le_add (add_le_add (add_le_add (add_le_add hB1 hB2) hB3) hB4)
      (mul_le_mul_of_nonneg_left hTail (by norm_num : (0 : ℝ) ≤ 2))
    refine hsum.trans ?_
    rw [hCsecd, hCNsecd, hCT2d]
    have ha10P : 0 ≤ a ^ 10 / P := by positivity
    have hdiff : (2 * CD + (2 ^ 22 * (2 * KZ) * (Rvv + 1) * 3 + 1536 * (CD * 3 + Rvv * (48 * KZ))) +
          (2048 * CL1act * KZ ^ 2 + 1)) / a ^ 4 +
        (2 * CND + 9 * (9 * KZ / 2 + 3 * C) * Crho +
          (64 * Real.exp (625 / 4) * (Rvv + 1) * 3 +
            1536 * ((CND + 4 * KZ * Rvv + (9 * KZ / 2 + 3 * C) * Rvv) * 3 +
              Rvv * (6 * KZ + 3 * C))) +
          400 + 2 * (420000 + (3 * Rcr + 1536 * (Rvv + 1)) * 42) + 1) * a ^ 10 / P -
        (2 * CD / a ^ 4 + (2 * CND + 9 * (9 * KZ / 2 + 3 * C) * Crho) * a ^ 10 / P +
          ((2 ^ 22 * (2 * KZ) * (Rvv + 1) * 3 + 1536 * (CD * 3 + Rvv * (48 * KZ))) / a ^ 4 +
            (64 * Real.exp (625 / 4) * (Rvv + 1) * 3 +
              1536 * ((CND + 4 * KZ * Rvv + (9 * KZ / 2 + 3 * C) * Rvv) * 3 +
                Rvv * (6 * KZ + 3 * C))) * a ^ 10 / P) +
          400 * a ^ 10 / P + (2048 * CL1act * KZ ^ 2 + 1) / a ^ 4 +
          2 * ((420000 + (3 * Rcr + 1536 * (Rvv + 1)) * 42) * a ^ 10 / P)) =
        a ^ 10 / P := by ring
    linarith only [hdiff, ha10P]
  simpa only [Z₁, Z, KZ₁, KZ, δ] using hblk

end SectorErrors

/-! ### `DirectHyp` at the exact maximizer scale and Theorem `sectorcoupledv4:reduction` -/

section SectorFamily

/-- Verify `DirectHyp` at the exact maximizer `ξm` of `asmW` (so `P = asmP … ξm` matches
`family_scale_data`). -/
lemma directHyp_at_max {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ Cq : ℝ, 0 < Cq ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (ν : ℝ) (_hν1 : 1 / 2 ≤ ν) (_hν2 : ν < 1),
      ∀ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
        asmW K K' β ν (mZero K K' β ν) ξm) →
        DirectHyp (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β)
          (asmP K K' β ν (mZero K K' β ν) ξm) innerC0 Cq
          (profE K K' β ν (mZero K K' β ν))
          (fun x => profE K K' β ν (mZero K K' β ν) x *
            asmF K K' β ν (mZero K K' β ν) (max x 0))
          (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) := by
  obtain ⟨Cq, hCq, βH, hH⟩ := profile_hyp_H hF (M := 100) (by norm_num)
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βS, hS⟩ := steady_profile_family hF
  obtain ⟨βE, -, hEnv⟩ := core_envelope_family hF
  obtain ⟨βc, hcore⟩ := core_facts hF
  refine ⟨Cq, hCq, max (max βH βZ) (max βS (max βE βc)),
    fun β hβ ν hν1 hν2 ξm hξm hmax => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβH, hβZ⟩, hβS, hβE, hβc⟩ := hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨hy, hG⟩ := hZ β hβZ ν hνI
  obtain ⟨ξm', hξm', hwmax', ⟨hP1, hP2, hμ1, hμ2, hm1, hm2, hf00, hβP, hfc⟩, hH2,
    ⟨h3i, h3ii, h3iii, h3iv⟩, hH4⟩ := hH β hβH ν hνI _ hy hG
  have hPeq : asmP K K' β ν (mZero K K' β ν) ξm' = asmP K K' β ν (mZero K K' β ν) ξm := by
    unfold asmP
    rw [le_antisymm (hmax ξm' hξm') (hwmax' ξm hξm)]
  rw [hPeq] at hP1 hP2 hμ1 hμ2 hm1 hm2 hβP hfc hH2 h3i h3ii h3iii h3iv hH4
  have hSP := hS β hβS ν hνI
  obtain ⟨hfcont, henv⟩ := hEnv β hβE ν hνI
  obtain ⟨ha400, -, -, h1b, -, -, -, -, -, -, -, -⟩ := hcore β hβc ν hνI
  set a := (mZero K K' β ν).2.2.2.1
  set P := asmP K K' β ν (mZero K K' β ν) ξm
  have hβν : 0 < β * ν := mul_pos (by linarith) hν0
  have hPsq : P ^ 2 = 2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν := by
    show asmP K K' β ν (mZero K K' β ν) ξm ^ 2 = _
    unfold asmP; rw [Real.sq_sqrt (by positivity)]
  have hPl := P_large ha400 hP1
  have hP0 : 0 < P := by linarith
  have hwc : ContinuousOn (asmW K K' β ν (mZero K K' β ν)) (Ici 0) := fun x hx =>
    ((hSP.ode x hx).2.2.1).continuousAt.continuousWithinAt
  have hEc' : ContinuousOn (profE K K' β ν (mZero K K' β ν)) (Ici 0) := by
    have : ContinuousOn (fun x => Real.exp (asmW K K' β ν (mZero K K' β ν) x)) (Ici 0) :=
      Real.continuous_exp.comp_continuousOn hwc
    exact this.congr (fun x hx => by unfold profE; rw [max_eq_left (mem_Ici.mp hx)])
  exact {
    ha := ha400
    hν1 := hν1
    hν2 := hν2
    hPa := ⟨hP1, hP2⟩
    hμ := ⟨hμ1, hμ2⟩
    hm1 := ⟨hm1, hm2⟩
    hf0 := by rw [hf00]; exact hβP
    hfcold := fun ξ hξ => (hfc ξ hξ).2
    henv := fun x hx => by
      obtain ⟨h1, h2⟩ := henv x hx
      rw [hf00]
      refine ⟨by have := mul_pos h1 hβν; rwa [div_mul_cancel₀ _ hβν.ne'] at this, ?_⟩
      rw [div_le_iff₀ hβν] at h2; linarith
    hE := fun x hx => by
      refine ⟨(Real.exp_pos _).le, ?_⟩
      unfold profE; rw [max_eq_left hx]
      have h1 := Real.exp_le_exp.mpr (hmax x hx)
      have h2 : Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) = ν * P ^ 2 / 2 := by
        rw [hPsq]; field_simp
      linarith
    hEc := hEc'
    hF := fun x hx => by simp only [max_eq_left hx]
    hFc := by
      have h1 : ContinuousOn (fun x => profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) x) (Ici 0) := hEc'.mul hfcont
      exact h1.congr (fun x hx => by simp only [max_eq_left (mem_Ici.mp hx)])
    hfc := hfcont
    hode := fun x hx => by
      obtain ⟨h1, h2, -, -⟩ := hSP.ode x hx
      refine ⟨h1, ?_⟩; unfold profE; rw [max_eq_left hx]; exact h2
    hf'0 := hSP.nf
    hH2 := fun η hη => by
      have h := hH2 η hη
      unfold momQ momF at h; unfold profE
      rw [max_eq_left (xi_nonneg_of_cut hPl (by linarith))]; exact h
    hH3i := fun ξ h1 h2 => by
      unfold profE
      have hc := innerC0_bounds
      have hξ : 0 ≤ ξ := by
        by_contra hneg; push Not at hneg
        have : P * (ξ - 1) < 0 := mul_neg_of_pos_of_neg hP0 (by linarith)
        linarith
      rw [max_eq_left hξ]; exact h3i ξ h1 h2
    hH3ii := fun ξ h2 => by unfold profE; rw [max_eq_left (by linarith)]; exact h3ii ξ h2
    hH3iii := h3iii
    hH3iv := fun ξ h2 => by unfold profE; rw [max_eq_left (by linarith)]; exact h3iv ξ h2
    hH4 := fun ξ hξ => by unfold profE; rw [max_eq_left hξ.1]; exact hH4 ξ hξ }

/-- Per-`z` assembly helper for `sectorcoupledv4_reduction_family`. -/
private lemma sectorcoupledv4_at_z {a ν Ps Z Z₁ δ Cq C_sec CN_sec ρi : ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hPs0 : 0 < Ps) (hP1 : 1 ≤ Ps) (hZ₁0 : 0 ≤ Z₁) (hZ23 : 23 ≤ Z) (hZ₁Z : Z₁ + 1 ≤ Z)
    (hc0Z : |innerC0| + 1 ≤ Z) (h4Z : 4 * Z ≤ Ps) (hZP4 : Z + |innerC0| ≤ Ps / 4)
    (h18aZ : 18 * a * Z ≤ Ps) (h160a : 160 * a ≤ Ps)
    (hδ0 : 0 ≤ δ) (hδ14 : δ ≤ 1 / 4) (hε1 : (1 : ℝ) / Ps ^ 26 ≤ 1)
    (Pr : CoupledProfile) (hPμ0 : Pr.μ ∈ Icc (0 : ℝ) 1)
    (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hPEmax : ∀ x, Pr.E (max x 0) = Pr.E x)
    (hEb : ∀ x, Pr.E x ≤ ν * Ps ^ 2 * (1 / 2))
    (hq : ∀ η ∈ Icc (-Z) Z, |Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) - innerQ η| ≤ δ * innerQ η)
    (hw : ∀ η ∈ Icc (-Z) Z,
      |Real.sqrt (ν⁻¹ * Pr.F (xof Ps innerC0 η)) / Ps - uVec η| ≤ δ * uVec η)
    (hcold : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ 1 / Ps ^ 26)
    (hρ : ∀ x, 0 < x → Real.sqrt (ν⁻¹ * Pr.F x) ≤ ρi)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet Ps innerC0 Z₁))
    (hT : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 Z₁, ν⁻¹ * Pr.F x ≤ 1 / Ps ^ 12)
    {f f' : ℝ → ℝ} (hDir : DirectHyp a ν Pr.μ Ps innerC0 Cq Pr.E Pr.F f f')
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm)
      (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    (hth : C_sec / a ^ 4 + CN_sec * a ^ 10 / Ps ≤
      1 / (2 * rankOneConst * (1 + 432 / (1 - ν)) + 1))
    {σ : ℝ} {z : ℂ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 192) (hre : -(σ * ‖z‖) ≤ z.re)
    (hR_sec : 497664 * a ^ 2 ≤ (1 - ν) * ‖z‖)
    (h8LPz : 8 * (8 * √‖z‖ + a) * Z ≤ Ps)
    (hfin : sectorBlockErr a ν Ps innerC0 Z (Z₁ + 1) δ (1 / Ps ^ 26) z +
      2 * sectorTailErr a ρi (ν * Ps ^ 2 * (1 / 2)) (1 / Ps ^ 12) Z₁ z ≤
      C_sec / a ^ 4 + CN_sec * a ^ 10 / Ps) :
    z ∈ nonEig (ouGenLin ha) ∧
    z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) ∧
    z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm
      (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1))
      (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1))) ∧
    ‖conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm
        (schurOp (Pr.Sr (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z)) -
      thresholdOp - cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL‖ ≤
      C_sec / a ^ 4 + CN_sec * a ^ 10 / Ps ∧
    IsUnit (1 - conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm
      (schurOp (Pr.Sr (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z))) ∧
    IsUnit (1 - schurOp (Pr.Sr (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z)) ∧
    ‖Ring.inverse (1 - conjU (gaugeU (a := a) (c₀ := innerC0) hPs0).symm
      (schurOp (Pr.Sr (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z)))‖ ≤
      2 * rankOneConst * (1 + 432 / (1 - ν)) ∧
    ‖Ring.inverse (1 - schurOp (Pr.Sr (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z))‖ ≤
      2 * rankOneConst * (1 + 432 / (1 - ν)) := by
  have hc₀2 : |innerC0| ≤ 2 := by
    have := innerC0_bounds; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  obtain ⟨C, hNP, hNc₀, hNa, hNν, hNμ, hNz, hNch, hNσ, hCZ, hCε, hNq, hCD, hhaP, hθn,
    hgc_c, hgc1_c, hgc_ode⟩ :=
    sector_cutRows_of_data hDir hc₀2 hZ23 hc0Z hZP4 (by linarith) h160a (by positivity) hε1 hcold
      hσ0 hσ hre hR_sec
  have hCD_V : ∀ x, C.D.V x = Pr.μ - Pr.E x := fun x => by
    rw [hCD]; show Pr.μ - Pr.E (max x 0) = Pr.μ - Pr.E x; rw [hPEmax]
  have hCD_ν : C.D.ν = ν := by rw [hCD]; rfl
  have B : SectorBlockHyp a ν Pr.μ Ps innerC0 Z (Z₁ + 1) δ (1 / Ps ^ 26) z Pr.E Pr.F C :=
    ⟨ha800, hν1, hν2, hPμ0.1, hPμ0.2, hP1, by linarith, by linarith, hZ₁Z, hc0Z, h4Z, h18aZ, h8LPz,
      hδ0, hδ14, hPEc, Pr.hE0, hEb, hPFc, Pr.hF0, hq, hw, by positivity, hε1, hcold,
      hNP, hNc₀, hNa, hNν, hNμ, hNz, hNch, hCZ, hCε, hNq, hCD_V, hCD_ν,
      by rw [hNσ]; exact hσ, hR_sec, hhaP, hθn, hgc_c, hgc1_c, hgc_ode⟩
  obtain ⟨hzΓ, hzΦ, hop⟩ := sector_opnorm Pr ha hν1 hν2 HΓ HΦ B hZ₁0 hρ hTi hT
  have hred := hop.trans hfin
  have hred_th := hred.trans hth
  obtain ⟨huŠ, hinvŠ⟩ :=
    sector_inverse_at ha800 hν1 hν2 hPμ0.1 hPμ0.2 hσ hre hR_sec _ hred_th
  obtain ⟨huS, hinvS⟩ :=
    sector_inverse_schur_at hPs0 ha800 hν1 hν2 hPμ0.1 hPμ0.2 hσ hre hR_sec _ hred_th
  have hzL := sector_coupled_nonEig Pr ha hν1 hν2.le HΓ HΦ hzΓ hzΦ huS
  exact ⟨hzΓ, hzΦ, hzL, hred, huŠ, huS, hinvŠ, hinvS⟩

set_option maxHeartbeats 2000000 in
/-- **Theorem `sectorcoupledv4:reduction` for the constructed family** (paper lines 12836–12856):
for any `ColdFamily K K'` and fixed `ν ∈ [1/2, 1)`, with `A₀ = 497664 / (1 - ν)` and
`C_ν = 2 K_rk (1 + 432 / (1 - ν))`, there exist `β₀, C_sec, CN_sec` such that for all `β ≥ β₀`,
at `mZero K K' β ν` with maximum scale `P_s` and coupled resolvent `R`:
for every `σ ∈ [0, 1/192]` and every `z : ℂ` with `Re z ≥ -σ|z|` and `A₀ a² ≤ |z| ≤ P_s² / a¹²`:
* `z ∈ nonEig` for the thermal operator, the fuel operator, and the coupled operator `𝓛` (so the
  coupled resolvent `R z` exists as a bounded two-sided inverse of `z - 𝓛` throughout the sector);
* (`sectorcoupledv4:error`) `‖Š_z - S₀ - c_out(z)(v ⊗ u)‖ ≤ C_sec / a⁴ + CN_sec a¹⁰ / P_s`;
* (`sectorcoupledv4:inverse`) `I - Š_z` and `I - S_z` are invertible with `‖(I - Š_z)⁻¹‖ ≤ C_ν`
  and `‖(I - S_z)⁻¹‖ ≤ C_ν`. -/
theorem sectorcoupledv4_reduction_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ A₀ β₀ C_sec CN_sec C_inv : ℝ,
      2 ≤ A₀ ∧ 0 < C_sec ∧ 0 < CN_sec ∧ 0 < C_inv ∧
      ∀ β ≥ β₀,
        ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
          (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
          (R : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))
          (Ps : ℝ) (hPs : 0 < Ps),
          P.E = profE K K' β ν (mZero K K' β ν) ∧
          P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
          P.μ ∈ Icc (0 : ℝ) 1 ∧
          (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
            asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
          IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
          IsResolventOn (commonLin ha hν1 hν2.le P.Vm)
            (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
          IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm
            (P.Cm (lt_of_lt_of_le (by norm_num) hν1))
            (P.Rm (lt_of_lt_of_le (by norm_num) hν1)))
            (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
              (P.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (P.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R ∧
          (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
              asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
          ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 / 192 →
          ∀ z : ℂ, -(σ * ‖z‖) ≤ z.re →
            A₀ * (mZero K K' β ν).2.2.2.1 ^ 2 ≤ ‖z‖ →
            ‖z‖ ≤ Ps ^ 2 / (mZero K K' β ν).2.2.2.1 ^ 12 →
            z ∈ nonEig (ouGenLin ha) ∧
            z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm) ∧
            z ∈ nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
              (P.Cm (lt_of_lt_of_le (by norm_num) hν1))
              (P.Rm (lt_of_lt_of_le (by norm_num) hν1))) ∧
            ‖conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
                (schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)) -
              thresholdOp - cOut (mZero K K' β ν).2.2.2.1 ν P.μ z •
                (innerSL ℂ vL).smulRight uL‖ ≤
              C_sec / (mZero K K' β ν).2.2.2.1 ^ 4 +
                CN_sec * (mZero K K' β ν).2.2.2.1 ^ 10 / Ps ∧
            IsUnit (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
              (schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z))) ∧
            IsUnit (1 - schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)) ∧
            ‖Ring.inverse (1 - conjU (gaugeU (a := (mZero K K' β ν).2.2.2.1) (c₀ := innerC0) hPs).symm
              (schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)))‖ ≤ C_inv ∧
            ‖Ring.inverse (1 - schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z))‖ ≤
              C_inv := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have h1ν : 0 < 1 - ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF 26 (by norm_num)
  obtain ⟨C, hC, β₁, hdat⟩ := hdata (4 * (KN + 96)) (by linarith)
  obtain ⟨β₂, hcp⟩ := coupledProfile_family hF
  obtain ⟨β₃, hmu⟩ := family_a_mu_large hF 800 one_pos
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨Cq, _, β₅, hdir⟩ := directHyp_at_max hF
  obtain ⟨L₀, C_sec, CN_sec, hL₀1, hCsec0, hCNsec0, herr⟩ :=
    sector_error_eventually innerC0 C KN hKN0 hC.le
  set A₀ : ℝ := 497664 / (1 - ν) with hA₀d
  set C_inv : ℝ := 2 * rankOneConst * (1 + 432 / (1 - ν)) with hCinvd
  have hA₀2 : 2 ≤ A₀ := by rw [hA₀d, le_div_iff₀ h1ν]; linarith
  have hCinv0 : 0 < C_inv := by have := rankOneConst_pos; rw [hCinvd]; positivity
  set τ_th : ℝ := 1 / (C_inv + 1) with hτd
  have hτ0 : 0 < τ_th := by rw [hτd]; positivity
  -- Thresholds for `C_sec / a⁴ ≤ τ_th / 2` and `CN_sec a¹⁰ / P ≤ τ_th / 2`
  obtain ⟨L_th, hL_th⟩ := eventually_pow_le_exp_half 10 (c := 2 * (C_inv + 1) * CN_sec * 3 ^ 10 + 1)
    (by positivity)
  set L_req : ℝ := max (max L₀ L_th) (Real.sqrt (Real.sqrt (2 * (C_inv + 1) * C_sec)) + 1)
  refine ⟨A₀, max (max (max β₁ β₂) (max β₃ β₄)) (max β₅ (Real.exp L_req)),
    C_sec, CN_sec, C_inv, hA₀2, hCsec0, hCNsec0, hCinv0, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, ⟨hβ₃, hβ₄⟩⟩, ⟨hβ₅, hβe⟩⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlReq : L_req ≤ Real.log β := by rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, _ha5, hla, ha3, hPstar, hrel, _hhot, hc0,
    htail, hcold⟩ := hdat β hβ₁ ν hνI
  obtain ⟨Pr, hPE, -, hPμ, hPF, hPEc, hPFc, hPFb⟩ := hcp β hβ₂ ν hνI
  obtain ⟨ha800, hμpos, hμ1⟩ := hmu β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  have hDir0 := hdir β hβ₅ ν hν1 hν2 ξm hξm hmax
  set a := (mZero K K' β ν).2.2.2.1
  have ha : 0 < a := by linarith only [ha800]
  have hPμ0 : Pr.μ ∈ Icc (0 : ℝ) 1 := by rw [hPμ]; exact ⟨hμpos.le, hμ1⟩
  have hDir : DirectHyp a ν Pr.μ
      (asmP K K' β ν (mZero K K' β ν) ξm) innerC0 Cq Pr.E Pr.F
      (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) := by
    have hμeq : famMu K K' ν β = Pr.μ := by rw [hPμ]; rfl
    have hFeq : (fun x => profE K K' β ν (mZero K K' β ν) x *
        asmF K K' β ν (mZero K K' β ν) (max x 0)) = Pr.F := funext fun x => (hPF x).symm
    rw [← hμeq, hPE, ← hFeq]; exact hDir0
  obtain ⟨Γ, HΓ, -, -, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ, HΦ, -, -, -⟩ := fuel_resolvent_family ha hν1 hν2.le Pr.Vm
  obtain ⟨R, HR, -, -, -⟩ := coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  set Ps := asmP K K' β ν (mZero K K' β ν) ξm with hPsdef
  set Z₁ := (KN + 96) * Real.log Ps with hZ₁def
  set Z := 4 * Z₁ with hZdef
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = Ps := by
    simp only [hPsdef, asmP]
    rw [le_antisymm (hmax ξm' hξm') (hmax' ξm hξm)]
  have hcz : 1 ≤ cutZ β := by unfold cutZ; have := Fa.hlog; linarith only [this]
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have hsmallF := Fa.hsmall; have hε0 := Fa.hε0
    have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ hcz) (by positivity)
    linarith only [hsmallF, h1]
  have hPup : Ps ≤ 2 * Pstar a := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have h1 := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at h1
    linarith only [h1]
  have hlogPa : Real.log Ps ≤ a := by
    obtain ⟨-, hPhi⟩ := Pstar_bounds (show (1 : ℝ) ≤ a by linarith only [ha800])
    exact log_le_of_le_sqrt_exp (by linarith only [ha800]) hPs0 (by linarith only [hPup, hPhi])
  have hlogP : Real.log β ≤ Real.log Ps := Real.log_le_log hβ0 hβP
  have hLP_req : L_req ≤ Real.log Ps := le_trans hlReq hlogP
  have hLP : L₀ ≤ Real.log Ps :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLP_req
  have hLP_th : L_th ≤ Real.log Ps :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLP_req
  have hLP_C : Real.sqrt (Real.sqrt (2 * (C_inv + 1) * C_sec)) + 1 ≤ Real.log Ps :=
    le_trans (le_max_right _ _) hLP_req
  have hlog1 : 1 ≤ Real.log Ps := le_trans hL₀1 hLP
  have hPstar0 : 0 ≤ Pstar a := Fa.Pb_pos.le
  -- `C_sec / a⁴ + CN_sec a¹⁰ / Ps ≤ 1 / (C_inv + 1)`
  have hth : C_sec / a ^ 4 + CN_sec * a ^ 10 / Ps ≤
      1 / (2 * rankOneConst * (1 + 432 / (1 - ν)) + 1) := by
    rw [← hCinvd]
    have h1 : C_sec / a ^ 4 ≤ 1 / (2 * (C_inv + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq1 : Real.sqrt (2 * (C_inv + 1) * C_sec) ≤ Real.log Ps ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith : Real.sqrt (Real.sqrt (2 * (C_inv + 1) * C_sec)) ≤ Real.log Ps) 2
        rwa [Real.sq_sqrt (by positivity)] at this
      have hsq2 : 2 * (C_inv + 1) * C_sec ≤ Real.log Ps ^ 4 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq1 2
        rw [Real.sq_sqrt (by positivity)] at this
        linarith [show (Real.log Ps ^ 2) ^ 2 = Real.log Ps ^ 4 by ring]
      have ha4 : Real.log Ps ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (by linarith) hlogPa 4
      linarith
    have h2 : CN_sec * a ^ 10 / Ps ≤ 1 / (2 * (C_inv + 1)) := by
      have ha10 : a ^ 10 ≤ (3 * Real.log Ps) ^ 10 := pow_le_pow_left₀ ha.le ha3 10
      rw [mul_pow] at ha10
      have h3 : 2 * (C_inv + 1) * CN_sec * a ^ 10 ≤
          (2 * (C_inv + 1) * CN_sec * 3 ^ 10 + 1) * Real.log Ps ^ 10 := by
        have := mul_le_mul_of_nonneg_left ha10 (by positivity : 0 ≤ 2 * (C_inv + 1) * CN_sec)
        have : 0 ≤ Real.log Ps ^ 10 := by positivity
        linarith
      have hPexp : Real.exp (Real.log Ps / 2) ≤ Ps :=
        (Real.exp_le_exp.mpr (by linarith)).trans (Real.exp_log hPs0).le
      have h4 : 2 * (C_inv + 1) * CN_sec * a ^ 10 ≤ Ps :=
        h3.trans ((hL_th (Real.log Ps) hLP_th).trans hPexp)
      rw [div_le_div_iff₀ hPs0 (by positivity)]; linarith
    have e : 1 / (2 * (C_inv + 1)) + 1 / (2 * (C_inv + 1)) = 1 / (C_inv + 1) := by
      have : C_inv + 1 ≠ 0 := by linarith
      field_simp; ring
    linarith
  -- Tail mass on `Z₁` (note `htail` has `Ps ^ (-26 : ℝ) ≤ Ps ^ (-13 : ℝ)`)
  have hP1 : 1 ≤ Ps := by
    have : Real.exp 0 ≤ Real.exp (Real.log Ps) := Real.exp_le_exp.mpr (by linarith)
    rwa [Real.exp_zero, Real.exp_log hPs0] at this
  have htail13 : (∫ η in (innerC0 - Ps)..(-(KN * Real.log Ps)),
        momQ K K' β ν (mZero K K' β ν) Ps η * momF K K' β ν (mZero K K' β ν) Ps η) +
      (∫ η in Ioi (KN * Real.log Ps),
        momQ K K' β ν (mZero K K' β ν) Ps η * momF K K' β ν (mZero K K' β ν) Ps η) ≤
      Ps ^ (-(13 : ℝ)) :=
    htail.trans (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num))
  have hKNZ₁ : KN * Real.log Ps ≤ Z₁ := by rw [hZ₁def]; nlinarith
  have hFR : ∀ x, 0 < x → Pr.F x = asmR K K' β ν (mZero K K' β ν) x := fun x hx0 => by
    rw [hPF]; unfold profE asmR; rw [max_eq_left hx0.le]
  obtain ⟨hTi, hT⟩ := family_tail_mass Fa hPs0 hKNZ₁ (by positivity) hc0 htail13 hFR
  have hρ : ∀ x, 0 < x → Real.sqrt (ν⁻¹ * Pr.F x) ≤ 10 * Pstar a :=
    fun x _ => family_hρ hν0 hPstar0 hPFb x
  have hPEmax : ∀ x, Pr.E (max x 0) = Pr.E x := fun x => by
    rw [hPE]; unfold profE; rw [max_eq_left (le_max_right x 0)]
  have hEb' : ∀ x, Pr.E x ≤ ν * Ps ^ 2 * (1 / 2) := fun x => by
    rw [hPE]; exact family_hEb hν0 hmax x
  have hZeq : Z = 4 * (KN + 96) * Real.log Ps := by rw [hZdef, hZ₁def]; ring
  have hrel' : ∀ η ∈ Icc (-Z) Z,
      |momQ K K' β ν (mZero K K' β ν) Ps η / innerQ η - 1| ≤ C * a ^ 6 / Ps ∧
      |momF K K' β ν (mZero K K' β ν) Ps η / innerTheta η - 1| ≤ C * a ^ 6 / Ps := fun η hη => by
    have habs : |η| ≤ 4 * (KN + 96) * Real.log Ps := by rw [← hZeq]; exact abs_le.mpr hη
    exact hrel η habs
  have hcoldε : Real.exp (-((26 : ℝ) * Real.log Ps)) ≤ 1 / Ps ^ 26 := by
    rw [one_div_pow_eq_exp hPs0 26]; push_cast; exact le_rfl
  have hKNZ : KN * Real.log Ps ≤ Z := by rw [hZeq]; nlinarith
  have hcold' : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ 1 / Ps ^ 26 := by
    rw [hPE]; exact family_hcold hPs0 hKNZ hcold hcoldε
  refine ⟨ha, Pr, Γ, Φ, R, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, HR, ⟨ξm, hξm, hmax, rfl⟩,
    fun σ hσ0 hσ z hre hzlo hzhi => ?_⟩
  have hR_sec : 497664 * a ^ 2 ≤ (1 - ν) * ‖z‖ := by
    rw [hA₀d, div_mul_eq_mul_div, div_le_iff₀ h1ν] at hzlo; linarith
  have hzlo' : 497664 * a ^ 2 ≤ ‖z‖ := by
    have : (1 - ν) * ‖z‖ ≤ ‖z‖ := by have := norm_nonneg z; nlinarith
    linarith
  obtain ⟨hwin, hfin⟩ := herr a Ps ν (10 * Pstar a) z hPs0 hLP ha800 hlogPa ha3 hDir.hPa.1 hνI
    (by positivity) (by linarith only [hPstar]) hzlo' hzhi
  rw [← hZ₁def, ← hZdef] at hwin hfin
  obtain ⟨hZ21, hc0Z, h4Z, hZP4, h18aZ, h160a, h8LPz, hδ14, hε1, -, hZ₁Z⟩ := hwin
  have hxc : 1 / 2 ≤ xof Ps innerC0 (-Z) := by
    unfold xof
    have h1 : -(1 / 2 : ℝ) ≤ (-Z - innerC0) / Ps := by
      have habs := le_abs_self innerC0
      rw [le_div_iff₀ hPs0]; linarith only [h4Z, hc0Z, habs, hPs0]
    linarith only [h1]
  have hx : ∀ η ∈ Icc (-Z) Z, 0 ≤ xof Ps innerC0 η := fun η hη => by
    have h1 : xof Ps innerC0 (-Z) ≤ xof Ps innerC0 η := by
      unfold xof
      have h2 := div_le_div_of_nonneg_right
        (show -Z - innerC0 ≤ η - innerC0 by linarith only [hη.1]) hPs0.le
      linarith only [h2]
    linarith only [hxc, h1]
  have h3e : 3 * C * a ^ 6 / Ps = 3 * (C * a ^ 6 / Ps) := by ring
  have hε0' : 0 ≤ C * a ^ 6 / Ps := by positivity
  have hε1' : C * a ^ 6 / Ps ≤ 1 := by linarith only [hδ14, h3e, hε0']
  have hεδ : 3 * (C * a ^ 6 / Ps) ≤ 3 * C * a ^ 6 / Ps := le_of_eq h3e.symm
  have hεδ1 : C * a ^ 6 / Ps ≤ 3 * C * a ^ 6 / Ps := by linarith only [hε0', h3e]
  have hq' : ∀ η ∈ Icc (-Z) Z, |Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) - innerQ η| ≤
      (3 * C * a ^ 6 / Ps) * innerQ η := by
    rw [hPE]; exact family_hq hx (fun η hη => (hrel' η hη).1) hεδ1
  have hw' : ∀ η ∈ Icc (-Z) Z, |Real.sqrt (ν⁻¹ * Pr.F (xof Ps innerC0 η)) / Ps - uVec η| ≤
      (3 * C * a ^ 6 / Ps) * uVec η :=
    family_hw Fa hν0 hPs0 hx hrel' hε1' hεδ hPF
  exact sectorcoupledv4_at_z ha ha800 hν1 hν2 hPs0 hP1 (by rw [hZ₁def]; positivity)
    hZ21 hZ₁Z hc0Z h4Z hZP4 h18aZ h160a (by positivity) hδ14 hε1 Pr hPμ0 hPEc hPFc hPEmax
    hEb' hq' hw' hcold' hρ hTi hT hDir HΓ HΦ hth hσ0 hσ hre hR_sec h8LPz hfin

end SectorFamily

end ThermoBlowup.SpecChain
