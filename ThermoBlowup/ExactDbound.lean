import ThermoBlowup.ExactReact

/-!
# The dilation estimate for the constructed family

`dom_dbound_family`: the estimate `(uc8:Dbound)` of the paper for elements of the operator domain of the constructed
family, with the observation norm `Y₀` on the right-hand side. No growth assumption on the element is needed.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.HalfDisc

/-! ### The dilation estimate for the constructed family -/

set_option maxHeartbeats 1000000 in
/-- **The estimate `(uc8:Dbound)` for the constructed family**: for `w ∈ D(𝓛)`, `(λ − 𝓛)w = g`, `λ ≥ 0.9a`, `g`
continuous and `(1 + x)g ∈ X²`:
`‖x∂_xw‖ + ‖xw‖ ≤ N(a)(‖(1 + x)g‖_{X²} + ‖w‖_{X²} + P‖w‖_{Y₀})`. -/
theorem dom_dbound_family : ∃ (C β₁ : ℝ), 1 ≤ C ∧ ∀ β ≥ β₁, ∀ ν, 2 / 3 ≤ ν → ν < 1 →
    ∀ D : ProfileCoupledData ν β (refA ν β), ∀ M : ℝ, 801 ≤ M → ∀ lam : ℝ, 9 / 10 * refA ν β ≤ lam →
    ∀ (w : (ouDomain D.ha).prod (ouDomain D.ha)) (g : H2Space (refA ν β)),
      (lam : ℂ) • (w : H2Space (refA ν β)) - D.linOp w = g →
    ∀ gu gv : ℝ → ℂ, ContinuousOn gu (Ici 0) → ContinuousOn gv (Ici 0) →
      (g.1 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] gu → (g.2 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] gv →
      MemLp (fun x => ((1 + x : ℝ) : ℂ) * gu x) 2 (ouMeasure (refA ν β)) →
      MemLp (fun x => ((1 + x : ℝ) : ℂ) * gv x) 2 (ouMeasure (refA ν β)) →
    ∀ B : ℝ, B = C * refA ν β ^ 4 * (‖R10.toLpOU (refA ν β) (fun x => ((1 + x : ℝ) : ℂ) * gu x)‖ +
        ‖R10.toLpOU (refA ν β) (fun x => ((1 + x : ℝ) : ℂ) * gv x)‖ + ‖(w : H2Space (refA ν β))‖ +
        Dyn.refP ν β * R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (w : H2Space (refA ν β))) →
      ‖dilProd D.ha w‖ ≤ B ∧
      ‖R10.toLpOU (refA ν β) (fun x : ℝ => (x : ℂ) * ouRep D.ha (w : H2Space (refA ν β)).1 x)‖ ≤ B ∧
      ‖R10.toLpOU (refA ν β) (fun x : ℝ => (x : ℂ) * ouRep D.ha (w : H2Space (refA ν β)).2 x)‖ ≤ B := by
  obtain ⟨β₁, h1⟩ := EnergyDom.uc8_energy_pinned canonColdFamily (M := 150) le_rfl
  obtain ⟨β₂, h2⟩ := max_scale_facts
  obtain ⟨β₃, h3⟩ := fuelHyp_family
  refine ⟨10 ^ 11, max β₁ (max β₂ β₃), by norm_num, fun β hβ ν hν1 hν2 D M hM lam hlam w g hw gu gv cgu cgv hgu
    hgv mgu mgv B hB => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨b1, b2, b3⟩ := hβ
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith, hν2.le⟩
  obtain ⟨ξm, hξm, hmax, hU⟩ := h1 β b1 ν hν1 hν2
  obtain ⟨ha5, hP8, ⟨hlogP, hlogU, hexpP⟩, hscale⟩ := h2 β b2 ν hν
  obtain ⟨hEc, hFc, -⟩ := h3 β b3 ν hν D
  obtain ⟨sc1, sc2⟩ := hscale ξm hξm hmax
  obtain ⟨Pm, hPm⟩ : ∃ Pm, Pm = asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm := ⟨_, rfl⟩
  rw [← hPm] at sc1 sc2 hU
  have hP0 : 0 < Dyn.refP ν β := lt_of_lt_of_le (by norm_num) hP8
  have hP1 : 1 ≤ Dyn.refP ν β := le_trans (by norm_num) hP8
  have hPm0 : 0 < Pm := by linarith
  have ha0 : 0 < refA ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hform : R10.pairFormDomain D.ha (w : H2Space (refA ν β)) := R10.pairFormDomain.of_ouDomain w.2
  obtain ⟨Y, hY⟩ : ∃ Y, Y = R10.y0Norm D.ha D.prof (Dyn.refP ν β) M (w : H2Space (refA ν β)) := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; exact R10.y0Norm_nonneg _ _ _ _ _
  have hU' : UC8Energy 150 (refA ν β) ν D.prof.μ Pm D.prof.E
      (asmF canonK canonK' β ν (mZero canonK canonK' β ν)) := by
    rw [D.hμ_eq, D.hE_eq]; exact hU
  obtain ⟨hr1, hr2⟩ : 0 ≤ refA ν β ^ (1 / 4 : ℝ) ∧ refA ν β ^ (1 / 4 : ℝ) ≤ refA ν β := by
    refine ⟨Real.rpow_nonneg ha0.le _, ?_⟩
    calc refA ν β ^ (1 / 4 : ℝ) ≤ refA ν β ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
      _ = refA ν β := Real.rpow_one _
  obtain ⟨k1, -, -, k2, k3⟩ := EnergyDom.dom_dbound_at D hν2 hEc hFc (f := asmF canonK canonK' β ν
      (mZero canonK canonK' β ν)) (fun x hx => by rw [D.hF_eq, D.hE_eq]; dsimp only; rw [max_eq_left hx]) hU' ha1
    (by norm_num) hlam w hw cgu cgv hgu hgv mgu mgv (Ys := 2 * Y)
    (Ye := refA ν β ^ (-(1 / 4 : ℝ)) * ‖(D.prof.SE.op : HSpace (refA ν β) →L[ℂ] HSpace (refA ν β))
      (w : H2Space (refA ν β)).1‖)
    (fun x hx0 hx => by
      have h9 := strip_transfer (K := 150) (by norm_num) hP1 sc1 sc2 (by linarith) hx
      have h10 : |innerC0 + Dyn.refP ν β * (x - 1)| ≤ M * Real.log (Dyn.refP ν β) :=
        h9.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      have hmem : x ∈ R10.obsStrip (Dyn.refP ν β) M := ⟨hx0, h10⟩
      have q1 := (R10.norm_ouRep_fst_le_stripSup hP0 hform hmem).trans (R10.stripSup_le_y0Norm D.ha D.prof _ _ _)
      have q2 := (R10.norm_ouRep_snd_le_stripSup hP0 hform hmem).trans (R10.stripSup_le_y0Norm D.ha D.prof _ _ _)
      rw [hY]; linarith)
    (by rw [← mul_assoc, ← Real.rpow_add ha0]; norm_num) rfl
  obtain ⟨G, hG⟩ : ∃ G, G = ‖R10.toLpOU (refA ν β) (fun x => ((1 + x : ℝ) : ℂ) * gu x)‖ +
        ‖R10.toLpOU (refA ν β) (fun x => ((1 + x : ℝ) : ℂ) * gv x)‖ := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hw0 := norm_nonneg (w : H2Space (refA ν β))
  have hYe : refA ν β ^ (-(1 / 4 : ℝ)) * ‖(D.prof.SE.op : HSpace (refA ν β) →L[ℂ] HSpace (refA ν β))
      (w : H2Space (refA ν β)).1‖ ≤ Y := by rw [hY]; exact R10.weightedFuel_le_y0Norm D.ha D.prof _ _ _
  rw [← hG, ← hY] at hB
  have hfin : 16 * (1 + (energyN0 150 (refA ν β) + 12 * refA ν β ^ (1 / 4 : ℝ))) *
      (‖R10.toLpOU (refA ν β) (fun x => ((1 + x : ℝ) : ℂ) * gu x)‖ +
        ‖R10.toLpOU (refA ν β) (fun x => ((1 + x : ℝ) : ℂ) * gv x)‖ +
        2 * ‖(w : H2Space (refA ν β))‖ + Pm * (2 * Y + refA ν β ^ (-(1 / 4 : ℝ)) *
          ‖(D.prof.SE.op : HSpace (refA ν β) →L[ℂ] HSpace (refA ν β)) (w : H2Space (refA ν β)).1‖)) ≤ B := by
    rw [← hG, hB]
    have a4 : refA ν β ^ 3 ≤ refA ν β ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
    have a1 : refA ν β ≤ refA ν β ^ 4 := le_self_pow₀ ha1 (by norm_num)
    have a0 : 1 ≤ refA ν β ^ 4 := one_le_pow₀ ha1
    have t1 : 16 * (1 + (energyN0 150 (refA ν β) + 12 * refA ν β ^ (1 / 4 : ℝ))) ≤ 10 ^ 10 * refA ν β ^ 4 := by
      unfold energyN0
      have e1 : 2700 * 150 * refA ν β ^ 3 * (4 + 3 * 150 * refA ν β) =
          1620000 * refA ν β ^ 3 + 182250000 * refA ν β ^ 4 := by ring
      rw [e1]; linarith
    have t2 : Pm * (2 * Y + refA ν β ^ (-(1 / 4 : ℝ)) *
          ‖(D.prof.SE.op : HSpace (refA ν β) →L[ℂ] HSpace (refA ν β)) (w : H2Space (refA ν β)).1‖) ≤
        6 * (Dyn.refP ν β * Y) := by
      calc _ ≤ 2 * Dyn.refP ν β * (2 * Y + Y) := mul_le_mul sc2 (by linarith) (by positivity) (by positivity)
        _ = _ := by ring
    have hPY : 0 ≤ Dyn.refP ν β * Y := mul_nonneg hP0.le hY0
    have t3 : G + 2 * ‖(w : H2Space (refA ν β))‖ + Pm * (2 * Y + refA ν β ^ (-(1 / 4 : ℝ)) *
          ‖(D.prof.SE.op : HSpace (refA ν β) →L[ℂ] HSpace (refA ν β)) (w : H2Space (refA ν β)).1‖) ≤
        10 * (G + ‖(w : H2Space (refA ν β))‖ + Dyn.refP ν β * Y) := by linarith
    calc _ ≤ 10 ^ 10 * refA ν β ^ 4 * (10 * (G + ‖(w : H2Space (refA ν β))‖ + Dyn.refP ν β * Y)) :=
          mul_le_mul t1 t3 (by positivity) (by positivity)
      _ = _ := by ring
  exact ⟨k1.trans hfin, k2.trans hfin, k3.trans hfin⟩

end ThermoBlowup.Exact
