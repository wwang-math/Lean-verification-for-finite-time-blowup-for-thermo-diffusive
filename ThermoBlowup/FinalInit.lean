import ThermoBlowup.InitNormF
import ThermoBlowup.DynVIIC10

/-!
# Proposition `rc9:initialstate` for the final family, from Lemma `uc8:familylemma`
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup.Dyn ThermoBlowup.DynCold ThermoBlowup.Terminal ThermoBlowup.Datum

/-- **The inputs of `rc9:initialstate` for the final family.** -/
theorem initialStateInputs_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (hF : FinalColumns Φ.PF) (ρ : ℕ)
    (C : CutsData) (χ : ℝ → ℝ) (hFam : uc8_familylemma_statement' Φ.PF ρ C χ) :
    VIIC.Need.InitialStateInputs Φ.PF ρ C χ := by
  intro _ _ hρ hp hχ hK2
  have hν := hνI Φ
  have hAdm := rc9_admissible_final Φ hF ρ C χ hFam
  refine ⟨?_, ?_⟩
  · obtain ⟨N, hN⟩ := ev_columns Φ hF 0 (κ := 1) one_pos
    obtain ⟨βk, hk⟩ := eventually_atTop.mp (hN.and (ev_scales hν))
    refine ⟨N.add (PosPoly.const 1 one_pos), max Φ.β₁ βk, le_max_left _ _, fun β hβ hb => ?_⟩
    obtain ⟨h1, ⟨s1, s2, s3, _, s5, _⟩⟩ := hk β ((le_max_right _ _).trans hb)
    obtain ⟨hfr, -, hkf, -⟩ := h1 hβ
    obtain ⟨a1, a2, -, -⟩ := hfr .frame1 (by simp [frameModes])
    obtain ⟨b1, b2, -, -⟩ := hfr .frame2 (by simp [frameModes])
    have ha0 : 0 ≤ refA ν β := by linarith
    have hP1 : 1 ≤ Dyn.refP ν β := by linarith
    have n := N.eval_nonneg ha0
    dsimp only
    rw [PosPoly.eval_add, PosPoly.eval_const, a1, b1, abs_one]
    refine ⟨by linarith, by linarith, by linarith, by linarith, hkf.trans ?_⟩
    exact (div_le_self n hP1).trans (by linarith)
  · intro Ncent βcent hMain sc hsc hiii
    subst hsc
    obtain ⟨β0, hβ0, e4⟩ := phase_at_zero Φ hF hρ hp sc.cuts hχ hK2 hFam sc.M0 sc.Pf sc.Pamp sc.hPf1 sc.hPamp1
    obtain ⟨βe, he⟩ := eventually_atTop.mp
      ((datum_WR Φ hF hρ hp sc.cuts hχ hK2 hAdm hFam sc.M0 sc.Pf sc.Pamp sc.hPf1 sc.hPamp1 hMain hiii).and
        ((datum_transversality Φ hρ hp sc.cuts hχ hK2 hAdm sc.M0 sc.Pf sc.Pamp sc.hPf1 sc.hPamp1).and
          (datum_rhs Φ hρ hp sc.cuts hχ hK2 hAdm hFam sc.M0 sc.Pf sc.Pamp sc.hPf1 sc.hPamp1 (η := 1 / 4) (by norm_num))))
    refine ⟨max β0 βe, hβ0.trans (le_max_left _ _), ?_⟩
    intro β₀ K₀ hβ₀ hb hK1 hK2' α hα
    obtain ⟨q1, q2, q3⟩ := he β₀ ((le_max_right _ _).trans hb)
    intro Fconst Tconst y₀ k₀ y₀m a₀ P₀ Δ₀ calS₀
    obtain ⟨w1, w2⟩ := q1 hβ₀ K₀ hK1 hK2' α hα k₀ y₀m Fconst Tconst rfl rfl rfl rfl hβ₀
    have w3 := q2 hβ₀ K₀ hK1 hK2' α hα k₀
    have w4 := q3 hβ₀ K₀ hK1 hK2' α hα k₀ y₀m Fconst Tconst rfl rfl rfl rfl hβ₀
    refine ⟨w1, w2, w3, ?_⟩
    intro F T τmax y s₁ hctx htr y1 y2 y3 y4 y5
    have h5 := e4 β₀ K₀ hβ₀ ((le_max_left _ _).trans hb) hK1 hK2' α hα Fconst Tconst k₀ rfl rfl rfl F T τmax y s₁ hctx htr
      y1 y2 y3 y4 y5
    obtain ⟨d, hd⟩ : ∃ d, d = derivWithin y.h (Icc 0 s₁) 0 := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = (yD Φ.PF K₀ hβ₀ α k₀).dPhaseG Φ.PF ρ χ Fconst Tconst hβ₀ := ⟨_, rfl⟩
    have hg2 : 1 / 2 ≤ g := by rw [hg]; exact w3
    rw [← hd, ← hg] at h5
    rw [← hd]
    have h6 : |d| * g ≤ 1 / 4 * Δ₀ := by
      have h7 : |d * g| ≤ 1 / 4 * Δ₀ := by rw [h5]; exact w4
      rwa [abs_mul, abs_of_nonneg (by linarith : 0 ≤ g)] at h7
    have h8 := mul_le_mul_of_nonneg_left hg2 (abs_nonneg d)
    linarith

/-- **Proposition `rc9:initialstate` (paper line 30528) for the final family**, from `uc8:familylemma`. -/
theorem rc9_initialstate_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (hF : FinalColumns Φ.PF) (ρ : ℕ)
    (C : CutsData) (χ : ℝ → ℝ) (hFam : uc8_familylemma_statement' Φ.PF ρ C χ) :
    rc9_initialstate_statement' Φ.PF ρ C χ :=
  VIIC.rc9_initialstate_of Φ.PF ρ C χ hFam (initialStateInputs_final Φ hF ρ C χ hFam)

end ThermoBlowup.Dyn.Final
