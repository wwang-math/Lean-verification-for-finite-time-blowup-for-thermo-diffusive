import ThermoBlowup.FinStmt2
import ThermoBlowup.DynVIIB4a1

/-!
# Theorem `uc8:ambient`: the strict improvement of the tube constants

The last sentence of Theorem `uc8:ambient`: with `C_Z = K = K₁ = 1`, `N_f ε_f ≤ 1/4`, `X_* = 2N_X𝔆₀ + 1` and `β₀` large, the
tube bounds (T2), (T4), (T6) hold with the constants `½C_Z`, `½K`, `½K₁`, `¾X_*`.
-/

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup ThermoBlowup.Dyn

/-- **Theorem `uc8:ambient`, last assertion.** Let the bounds `(uc8:closeY)`, `(uc8:closeX)` hold. If the tube constants
satisfy `C_Z = K = K₁ = 1`, `N_f(a)ε_f(a) ≤ 1/4` and `X_*(a) = 2N_X(a)𝔆₀(a) + 1`, then for `β₀` large the bounds
(T2) `‖W‖_{Y₀} ≤ C_ZΔ`, (T4) `|k| ≤ KΔ`, `|k'| ≤ K₁Δ` and (T6) `‖W‖_{X²} + ‖R‖_{X²} ≤ X_*𝒮` hold on `[s₀, s₁]` with
the constants replaced by `½C_Z`, `½K`, `½K₁` and `¾X_*`. -/
theorem uc8_ambient_improved {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) (ρ : ℕ)
    (C : CutsData) (χ : ℝ → ℝ) (h : uc8_ambient_final_statement PF ρ C χ)
    (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹) (hχ : IsPhysCutoff C.R χ) :
    ∃ (Nf NX : PosPoly),
      ∀ (M₀ Ng Nδ Nn Ncut Ninit : PosPoly) (Cstar S0 Ccap H' : ℝ) (sp : SharpTubeParams),
        0 < Cstar → 4 ≤ S0 → 0 < Ccap → 2 ≤ H' →
        (∀ a ≥ 0, sp.CZ.eval a = 1 ∧ sp.K.eval a = 1 ∧ sp.K1.eval a = 1) →
        (∀ a ≥ 0, Nf.eval a * sp.Pf.recip a ≤ 1 / 4) →
        (∀ a ≥ 0, sp.Xstar.eval a = 2 * NX.eval a * sp.frakC0 a + 1) →
        ∃ βstar : ℝ, βmin ≤ βstar ∧
          ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ)
            (α₁ α₂ αf : ℝ),
            ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
            ContDiff ℝ 1 F₀ → ContDiff ℝ 1 T₀ →
            βstar ≤ y.β s₀ →
            ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ s₁ →
            RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ s₁ →
            CutResSmallOn' ν ρ C χ H' Ncut F T y (Icc s₀ s₁) s₀ s₁ →
            ExactGaugeH3On PF ρ χ F T y (Icc s₀ s₁) s₀ s₁ →
            SharpTube' PF ρ C χ M₀ sp F T y s₀ s₁ →
            (∀ hβ₀ : βmin ≤ y.β s₀, InitFormI0' PF ρ C χ Ninit F T (y.state s₀) hβ₀ α₁ α₂ αf) →
            ∀ s ∈ Icc s₀ s₁, ∀ hβ : βmin ≤ y.β s,
              let ys := y.state s
              let a := ys.a ν
              let P := ys.P ν
              let Δ := deltaScale M₀ ρ a (y.β s)
              y0FnNorm a P C.M (profEvalE ν (y.β s)) (ys.filtWu PF ρ χ F T hβ) (ys.filtWv PF ρ χ F T hβ) ≤
                (1 / 2) * sp.CZ.eval a * Δ ∧
              |y.k s| ≤ (1 / 2) * sp.K.eval a * Δ ∧
              |derivWithin y.k (Icc s₀ s₁) s| ≤ (1 / 2) * sp.K1.eval a * Δ ∧
              x2Norm a (ys.filtWu PF ρ χ F T hβ) (ys.filtWv PF ρ χ F T hβ) +
                  x2Norm a (ys.remRu PF ρ χ F T hβ) (ys.remRv PF ρ χ F T hβ) ≤
                (3 / 4) * sp.Xstar.eval a * ambientS P Δ := by
  obtain ⟨Nf, NX, h1⟩ := h hν1 hν2 hρ hp hχ
  refine ⟨Nf, NX, fun M₀ Ng Nδ Nn Ncut Ninit Cstar S0 Ccap H' sp hC hS hCc hH hK hf hX => ?_⟩
  obtain ⟨ϑo, _, _, βstar, ht, _, hβmin, hall⟩ :=
    h1 M₀ Ng Nδ Nn Ncut Ninit Cstar S0 Ccap H' sp hC hS hCc hH
  obtain ⟨β1, hβ1⟩ := eventually_atTop.mp (ht.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨β2, _, hβ2⟩ := VIIB.ref_profile_scales (by linarith only [hν1] : 1 / 2 ≤ ν) hν2
  refine ⟨max βstar (max β1 β2), hβmin.trans (le_max_left _ _), ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ α₁ α₂ αf hctx hF hT hβs hH1 hH2 hcut hH3 hST hI0 s hs hβ
  have hmono : y.β s₀ ≤ y.β s :=
    VIIB.beta_monoOn_of_pathCtx hctx.toChartPathCtx hH1 ⟨le_rfl, hctx.s₀_lt_s₁.le⟩ hs hs.1
  obtain ⟨hY, hXb, _⟩ := hall F₀ T₀ F T τmax y s₀ s₁ α₁ α₂ αf hctx hF hT ((le_max_left _ _).trans hβs) hH1 hH2 hcut
    hH3 hST hI0 s hs hβ
  have hϑ : ϑo (y.β s) * sp.frakC (refA ν (y.β s)) ≤ 1 / 4 :=
    hβ1 (y.β s) (((le_max_left _ _).trans (le_max_right _ _)).trans (hβs.trans hmono))
  have hsc := hβ2 (y.β s) (((le_max_right _ _).trans (le_max_right _ _)).trans (hβs.trans hmono))
  have ha0 : 0 < refA ν (y.β s) := by linarith only [hsc.1]
  have hP0 : 0 < refP ν (y.β s) := by
    have : (0 : ℝ) < 10 ^ 8 := by norm_num
    linarith only [this, hsc.2.2.2.2.1]
  have hβ0 : 0 < y.β s := lt_trans one_pos (hctx.β_gt_one s hs)
  have hΔ : 0 < deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
    mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβ0 _)
  have hS0' : 0 ≤ ambientS (refP ν (y.β s)) (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) :=
    add_nonneg hΔ.le (mul_nonneg hP0.le (sq_nonneg _))
  obtain ⟨k1, k2, k3⟩ := hK (refA ν (y.β s)) ha0.le
  have hNf := hf (refA ν (y.β s)) ha0.le
  have hXs := hX (refA ν (y.β s)) ha0.le
  dsimp only at hY hXb ⊢
  change _ ≤ (Nf.eval (refA ν (y.β s)) * sp.Pf.recip (refA ν (y.β s)) +
    ϑo (y.β s) * sp.frakC (refA ν (y.β s))) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) at hY
  change _ ≤ (NX.eval (refA ν (y.β s)) * sp.frakC0 (refA ν (y.β s)) +
    ϑo (y.β s) * sp.frakC (refA ν (y.β s))) *
      ambientS (refP ν (y.β s)) (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) at hXb
  have hY' := hY.trans (mul_le_mul_of_nonneg_right (add_le_add hNf hϑ) hΔ.le)
  have hyn := y0FnNorm_nonneg (a := refA ν (y.β s)) ha0 (refP ν (y.β s)) C.M (profEvalE ν (y.β s))
    ((y.state s).filtWu PF ρ χ F T hβ) ((y.state s).filtWv PF ρ χ F T hβ)
  have hk0 := abs_nonneg (y.k s)
  have hk1 := abs_nonneg (derivWithin y.k (Icc s₀ s₁) s)
  change y0FnNorm (refA ν (y.β s)) (refP ν (y.β s)) C.M (profEvalE ν (y.β s))
    ((y.state s).filtWu PF ρ χ F T hβ) ((y.state s).filtWv PF ρ χ F T hβ) + |y.k s| +
      |derivWithin y.k (Icc s₀ s₁) s| ≤ _ at hY'
  refine ⟨?_, ?_, ?_, ?_⟩
  · change y0FnNorm (refA ν (y.β s)) (refP ν (y.β s)) C.M (profEvalE ν (y.β s))
      ((y.state s).filtWu PF ρ χ F T hβ) ((y.state s).filtWv PF ρ χ F T hβ) ≤
        1 / 2 * sp.CZ.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)
    rw [k1]; linarith only [hY', hk0, hk1]
  · change |y.k s| ≤ 1 / 2 * sp.K.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)
    rw [k2]; linarith only [hY', hyn, hk1]
  · change |derivWithin y.k (Icc s₀ s₁) s| ≤
      1 / 2 * sp.K1.eval (refA ν (y.β s)) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)
    rw [k3]; linarith only [hY', hyn, hk0]
  · refine hXb.trans ?_
    change _ ≤ 3 / 4 * sp.Xstar.eval (refA ν (y.β s)) *
      ambientS (refP ν (y.β s)) (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))
    refine mul_le_mul_of_nonneg_right ?_ hS0'
    have hC0 : 0 ≤ NX.eval (refA ν (y.β s)) * sp.frakC0 (refA ν (y.β s)) := by
      refine mul_nonneg (NX.eval_nonneg ha0.le) ?_
      unfold SharpTubeParams.frakC0
      have h1 := sp.CZ.eval_nonneg ha0.le
      have h2 := sp.K.eval_nonneg ha0.le
      have h3 := sp.CD.eval_nonneg ha0.le
      have h4 := sp.K1.eval_nonneg ha0.le
      positivity
    rw [hXs]; linarith only [hϑ, hC0]

end ThermoBlowup.Dyn.Final
