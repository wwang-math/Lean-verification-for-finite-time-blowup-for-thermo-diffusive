/-
Copyright (c) 2026. All rights reserved.

# Lemma `matchv3:parameter-C1`, as stated: the local `C¹` branch

`MatchHyp.parameter_C1` (`MatchParameter.lean`) proves the lemma from a strict derivative of the
regional matching map at the zero: a branch of zeros, differentiable at the base parameter, with
the paper's velocity bounds. Under the lemma's actual hypothesis — the map is jointly `C¹` — the
branch is `C¹` on a neighbourhood: Mathlib's `C¹` implicit function theorem
(`ContDiffAt.contDiffAt_implicitFunction`) gives a `C¹` branch, and it agrees near the base point
with the branch of `parameter_C1`, which contains every nearby zero. The "in particular" bounds
(`19/10 ≤ ȧ ≤ 21/10`, `|θ̇| ≤ 21/10 C_w + 3Z err`) and the coefficient velocities
(`|φ̇| ≤ (21/10)(|φ_a| + |φ_η|)`, so `|μ̇| ≤ Cμ` and `|Ṗ_b| ≤ (21/10)P_b` for `P_b = P_*(a)`)
are added.
-/
import ThermoBlowup.MatchParameter
import ThermoBlowup.ColdMatching
import Mathlib.Analysis.Calculus.ImplicitContDiff

open Real Set Filter Topology

namespace ThermoBlowup

namespace MatchHyp

variable {M : MatchInputs}

/-- **Lemma `matchv3:parameter-C1`, as stated.** Let `F : V5 × ℝ → V5` be the regional matching map
with slice `F(·, β₀) = G̃` at the cut, jointly `C¹` at the zero `(y₀, β₀)` with derivative `F'`,
`Λ` differentiable at `(a, η_z)`, and `β₀∂_βF = -e₄ + R_β`, `‖R_β‖ ≤ ρ ≤ 1`, with
`err = ρ + 100CεZ⁵ ≤ 1/100`. Then the zero lies on a local `C¹` branch `y(β)` (containing every
zero near `(y₀, β₀)`), and with a dot for `β d/dβ`:
`|λ̇| + |ṡ| + |η̇_z| ≤ 13 err`, `|ȧ + 1/Λ_a| ≤ 5 err`, `|θ̇ - w_*'(a)ȧ| ≤ 3Z err` (`θ = Zϑ`);
in particular `19/10 ≤ ȧ ≤ 21/10` and `|θ̇| ≤ 21/10 C_w + 3Z err`; for every coefficient
`φ(a, η_z)` differentiable at the zero, `|φ̇| ≤ (21/10)(|φ_a| + |φ_η|)` (so `|μ_a| + |μ_η| ≤ Cμ`
gives `|μ̇| ≤ (21/10)Cμ`); and for `P_b = P_*(a)` with `a ≥ 2`, `P_* ≥ 4`: `|Ṗ_b| ≤ (21/10)P_b`. -/
theorem parameter_C1_stated (H : MatchHyp M) {F : V5 × ℝ → V5} {F' : V5 × ℝ →L[ℝ] V5}
    {y₀ Rβ : V5} {β₀ ρ : ℝ} {Λ' : ℝ × ℝ →L[ℝ] ℝ} (hy₀ : y₀ ∈ M.box) (hz : M.Gt y₀ = 0)
    (hslice : ∀ y, F (y, β₀) = M.Gt y) (hC1 : ContDiffAt ℝ 1 F (y₀, β₀))
    (hF : HasFDerivAt F F' (y₀, β₀))
    (hΛ : HasFDerivAt (fun p : ℝ × ℝ => M.Λ p.1 p.2) Λ' (y₀.2.2.2.1, y₀.2.2.1))
    (hβ : β₀ • F' ((0 : V5), (1 : ℝ)) = -((0, 0, 0, 1, 0) : V5) + Rβ) (hR : ‖Rβ‖ ≤ ρ)
    (hρ : ρ ≤ 1) (herr : ρ + 100 * (M.C * M.ε * M.Z ^ 5) ≤ 1 / 100) :
    ∃ yb : ℝ → V5, ∃ yd : V5, yb β₀ = y₀ ∧ (∀ᶠ β in 𝓝 β₀, F (yb β, β) = 0) ∧
      (∀ᶠ p in 𝓝 (y₀, β₀), F p = 0 → p.1 = yb p.2) ∧
      (∀ᶠ β in 𝓝 β₀, ContDiffAt ℝ 1 yb β) ∧ HasDerivAt yb yd β₀ ∧
      |(β₀ • yd).1| + |(β₀ • yd).2.1| + |(β₀ • yd).2.2.1| ≤
        13 * (ρ + 100 * (M.C * M.ε * M.Z ^ 5)) ∧
      |(β₀ • yd).2.2.2.1 + 1 / M.Λa y₀.2.2.2.1 y₀.2.2.1| ≤
        5 * (ρ + 100 * (M.C * M.ε * M.Z ^ 5)) ∧
      |M.Z * (β₀ • yd).2.2.2.2 - M.ws' y₀.2.2.2.1 * (β₀ • yd).2.2.2.1| ≤
        3 * M.Z * (ρ + 100 * (M.C * M.ε * M.Z ^ 5)) ∧
      19 / 10 ≤ (β₀ • yd).2.2.2.1 ∧ (β₀ • yd).2.2.2.1 ≤ 21 / 10 ∧
      |M.Z * (β₀ • yd).2.2.2.2| ≤ 21 / 10 * M.Cw + 3 * M.Z * (ρ + 100 * (M.C * M.ε * M.Z ^ 5)) ∧
      (∀ (φ : ℝ × ℝ → ℝ) (φ' : ℝ × ℝ →L[ℝ] ℝ) (K : ℝ),
        HasFDerivAt φ φ' (y₀.2.2.2.1, y₀.2.2.1) →
        |φ' ((1 : ℝ), (0 : ℝ))| + |φ' ((0 : ℝ), (1 : ℝ))| ≤ K →
        HasDerivAt (fun β => φ ((yb β).2.2.2.1, (yb β).2.2.1)) (φ' (yd.2.2.2.1, yd.2.2.1)) β₀ ∧
          |β₀ * φ' (yd.2.2.2.1, yd.2.2.1)| ≤ K * (21 / 10)) ∧
      (2 ≤ y₀.2.2.2.1 → 4 ≤ Pstar y₀.2.2.2.1 →
        HasDerivAt (fun β => Pstar (yb β).2.2.2.1)
          ((Pstar y₀.2.2.2.1 * (1 / 2 + 1 / (2 * y₀.2.2.2.1)) + 1) * yd.2.2.2.1) β₀ ∧
        |β₀ * ((Pstar y₀.2.2.2.1 * (1 / 2 + 1 / (2 * y₀.2.2.2.1)) + 1) * yd.2.2.2.1)| ≤
          21 / 10 * Pstar y₀.2.2.2.1) := by
  have hFs : HasStrictFDerivAt F F' (y₀, β₀) := hC1.hasStrictFDerivAt' hF one_ne_zero
  obtain ⟨yb, yd, hyb0, hzero, huniq, hderiv, v1, v2, v3⟩ :=
    H.parameter_C1 hy₀ hz hslice hFs hΛ hβ hR hρ
  have h0 : F (y₀, β₀) = 0 := by rw [hslice]; exact hz
  have hint := H.zero_interior hy₀ hz
  -- the `y`-derivative and its injectivity
  have hL : HasFDerivAt M.Gt (F'.comp (ContinuousLinearMap.inl ℝ V5 ℝ)) y₀ := by
    have h1 := hF.comp y₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) y₀ β₀)
    have h2 : (F ∘ fun e : V5 => (e, β₀)) = M.Gt := funext fun y => hslice y
    rw [h2] at h1
    exact h1
  have hj : ∀ v : V5, ‖v‖ ≤ 10 * ‖F' (v, 0)‖ := fun v => H.jacobian_bound hint hL v
  -- the swapped implicit equation `f(β, y) = F(y, β)`
  set f : ℝ × V5 → V5 := fun p => F (p.2, p.1) with hfdef
  set S : ℝ × V5 →L[ℝ] V5 × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ V5).prod (ContinuousLinearMap.fst ℝ ℝ V5) with hSdef
  have hsw : ContDiffAt ℝ 1 (fun p : ℝ × V5 => (p.2, p.1)) (β₀, y₀) :=
    contDiffAt_snd.prodMk contDiffAt_fst
  have hcf : ContDiffAt ℝ 1 f (β₀, y₀) := ContDiffAt.comp (x := (β₀, y₀)) hC1 hsw
  have hfd : HasFDerivAt f (F'.comp S) (β₀, y₀) :=
    HasFDerivAt.comp (x := (β₀, y₀)) hF (hasFDerivAt_snd.prodMk hasFDerivAt_fst)
  have hinv : (fderiv ℝ f (β₀, y₀) ∘L ContinuousLinearMap.inr ℝ ℝ V5).IsInvertible := by
    rw [hfd.fderiv]
    set L := (F'.comp S).comp (ContinuousLinearMap.inr ℝ ℝ V5) with hLdef
    have hLv : ∀ v, L v = F' (v, 0) := fun v => by simp [hLdef, hSdef]
    have hinj : Function.Injective L := by
      intro v w hvw
      have h1 : L (v - w) = 0 := by rw [map_sub, hvw, sub_self]
      have h2 := hj (v - w)
      rw [← hLv, h1, norm_zero, mul_zero] at h2
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
    have hker : (L : V5 →ₗ[ℝ] V5).ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have hrange : (L : V5 →ₗ[ℝ] V5).range = ⊤ :=
      LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj)
    haveI : CompleteSpace V5 := FiniteDimensional.completeSpace ℝ V5
    exact ⟨ContinuousLinearEquiv.ofBijective L hker hrange,
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  have pn : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  set ψ := hcf.implicitFunction pn hinv with hψdef
  have hψ0 : ψ β₀ = y₀ := hcf.implicitFunction_apply_self pn hinv
  have hψz : ∀ᶠ β in 𝓝 β₀, f (β, ψ β) = f (β₀, y₀) := hcf.eventually_apply_implicitFunction pn hinv
  have hψC : ContDiffAt ℝ 1 ψ β₀ := hcf.contDiffAt_implicitFunction pn hinv
  -- the two branches agree near `β₀`
  have hcont : Tendsto (fun β => (ψ β, β)) (𝓝 β₀) (𝓝 (y₀, β₀)) := by
    have h := (hψC.continuousAt.prodMk continuousAt_id).tendsto
    rw [hψ0] at h
    exact h
  have heq : ∀ᶠ β in 𝓝 β₀, yb β = ψ β := by
    filter_upwards [hcont.eventually huniq, hψz] with β h1 h2
    have h3 : F (ψ β, β) = 0 := by
      have e : F (ψ β, β) = f (β, ψ β) := rfl
      rw [e, h2]
      exact h0
    exact (h1 h3).symm
  have hloc : ∀ᶠ β in 𝓝 β₀, ContDiffAt ℝ 1 yb β := by
    have h1 : ∀ᶠ β in 𝓝 β₀, ContDiffAt ℝ 1 ψ β := hψC.eventually (by simp)
    filter_upwards [h1, heq.eventually_nhds] with β hβ1 hβ2
    exact hβ1.congr_of_eventuallyEq hβ2
  -- the "in particular" bounds
  obtain ⟨ha1, ha2, hθ⟩ := H.a_dot_bounds hy₀ herr v2 v3
  have hsm : ∀ v : V5, (β₀ • yd).2.2.2.1 = β₀ * yd.2.2.2.1 ∧ (β₀ • yd).2.2.1 = β₀ * yd.2.2.1 :=
    fun _ => ⟨rfl, rfl⟩
  have hB4 : |β₀ * yd.2.2.2.1| ≤ 21 / 10 := by
    rw [← (hsm yd).1]; exact abs_le.mpr ⟨by linarith, ha2⟩
  have hB3 : |β₀ * yd.2.2.1| ≤ 21 / 10 := by
    rw [← (hsm yd).2]
    have := abs_nonneg (β₀ • yd).1
    have := abs_nonneg (β₀ • yd).2.1
    linarith
  refine ⟨yb, yd, hyb0, hzero, huniq, hloc, hderiv, v1, v2, v3, ha1, ha2, hθ, ?_, ?_⟩
  · intro φ φ' K hφ hK
    rw [← hyb0] at hφ
    exact coefficient_velocity hderiv hφ hK hB4 hB3
  · intro ha2' hP4
    have ha0 : 0 < y₀.2.2.2.1 := by linarith
    obtain ⟨-, -, -, d4, -⟩ := hasDerivAt_comp5 hderiv
    have hP := hasDerivAt_Pstar ha0
    rw [← hyb0] at hP
    have hcomp := hP.comp β₀ d4
    rw [hyb0] at hcomp
    refine ⟨hcomp, ?_⟩
    set D := Pstar y₀.2.2.2.1 * (1 / 2 + 1 / (2 * y₀.2.2.2.1)) + 1 with hD
    have hD0 : 0 ≤ D := by
      rw [hD]
      have : 0 < 1 / 2 + 1 / (2 * y₀.2.2.2.1) := by positivity
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ Pstar y₀.2.2.2.1) this.le
      linarith
    have hDle : D ≤ Pstar y₀.2.2.2.1 := by
      rw [hD]
      have h1 : 1 / (2 * y₀.2.2.2.1) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h2 : Pstar y₀.2.2.2.1 * (1 / (2 * y₀.2.2.2.1)) ≤ Pstar y₀.2.2.2.1 * (1 / 4) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      nlinarith
    have e : β₀ * (D * yd.2.2.2.1) = D * (β₀ * yd.2.2.2.1) := by ring
    rw [e, abs_mul, abs_of_nonneg hD0]
    calc D * |β₀ * yd.2.2.2.1| ≤ Pstar y₀.2.2.2.1 * (21 / 10) :=
          mul_le_mul hDle hB4 (abs_nonneg _) (by linarith)
      _ = 21 / 10 * Pstar y₀.2.2.2.1 := by ring

end MatchHyp

end ThermoBlowup
