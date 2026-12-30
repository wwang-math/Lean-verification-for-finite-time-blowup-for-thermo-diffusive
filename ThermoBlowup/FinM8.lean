/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track M (Part 8): M6-N9 — Differentiability Clauses of `Dyn.VIIA.Need.central_row_bounds`

For `Φ : FinalData ν wPin` (`PF := Φ.PF`), this file proves the two Track M differentiability clauses
of `Dyn.VIIA.Need.central_row_bounds Φ.PF` (`DynVIIA8.lean:33`):
1. `DifferentiableAt ℝ (fun β' => if h : βmin ≤ β' then (PF.five β' h).pinCoeff i else 0) β`
   (100% literal, for all `i ∈ centralModes`).
2. `DifferentiableAt ℝ (fun β' => if h : βmin ≤ β' then (PF.five β' h).psiFn i u v else 0) β`
   under the minimal S12 repair hypothesis
   `∃ b, 0 < b ∧ b < refA ν β ∧ MemLp u 2 (ouMeasure b) ∧ MemLp v 2 (ouMeasure b)`
   (recall `FinM1.s12_counterexample_not_differentiableAt` proves the literal `MemLp a`-only clause
   is mathematically FALSE because `refA' > 0` makes `R10.toLpOU` drop to junk `0` for `β' < β`).
3. Bonus helper `sigmaDotFn_abs_le_of_memLp`: unconditional right-derivative product-rule bound
   for `|sigmaDotFn PF β u v|` valid for ALL `MemLp ... 2 (ouMeasure a)` (NO S12 repair needed!).

Also defines `central_row_bounds_final` (minimal S12 repair of `Dyn.VIIA.Need.central_row_bounds`)
and proves `central_row_bounds_final_of_static` assembling it from Track S's static bounds.
-/
import ThermoBlowup.FinM1
import ThermoBlowup.DynVIIA8

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.Dyn.Final.M

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.PF
open ThermoBlowup.Modes ThermoBlowup.Reg ThermoBlowup.Exact ThermoBlowup.CentralCol

/-- Minimal S12 repair of `Dyn.VIIA.Need.central_row_bounds` (`DynVIIA8.lean:33`):
identical to `Dyn.VIIA.Need.central_row_bounds` except that the `DifferentiableAt (psiFn i u v) β`
clause assumes `∃ b, 0 < b ∧ b < a ∧ MemLp u 2 (ouMeasure b) ∧ MemLp v 2 (ouMeasure b)` (instead of
only `MemLp ... 2 (ouMeasure a)`, which is refuted by `FinM1.s12_counterexample_not_differentiableAt`).
All static bounds, `DifferentiableAt (pinCoeff i) β`, and the unconditional `sigmaDotFn` bound are
100% unchanged! -/
def central_row_bounds_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∃ (N : PosPoly) (β₀ : ℝ), βmin ≤ β₀ ∧
    ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      -- (1) Central mode pin coefficients, eigenvalues, dual row norms, differentiability,
      -- burning row bounds, and `C¹` dual-kernel representation on `(0, ∞)`
      (∀ i ∈ centralModes,
        |S.pinCoeff i| ≤ N.eval a / P ∧
        |S.eig i| ≤ N.eval a / P ∧
        ‖S.psi i‖ ≤ N.eval a ∧
        DifferentiableAt ℝ (fun β' => if h : βmin ≤ β' then (PF.five β' h).pinCoeff i else 0) β ∧
        (∀ (u v : ℝ → ℝ),
          (∃ b : ℝ, 0 < b ∧ b < a ∧
            MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) ∧
            MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) →
          DifferentiableAt ℝ (fun β' => if h : βmin ≤ β' then (PF.five β' h).psiFn i u v else 0) β) ∧
        (∀ h : HSpace a, ‖S.psi i (R10.burnSource ν D.prof h)‖ ≤ (N.eval a / P) * ‖h‖) ∧
        (∃ (ψu ψv : ℝ → ℝ),
          ContDiffOn ℝ 1 ψu (Ioi 0) ∧ ContDiffOn ℝ 1 ψv (Ioi 0) ∧
          (∀ (u v : ℝ → ℝ),
            MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
            MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
            S.psiFn i u v = ∫ x in Ioi (0 : ℝ), (ψu x * u x + ψv x * v x) * gw a x) ∧
          (∀ x ≥ 4, |ψu x| + |deriv ψu x| + |ψv x| + |deriv ψv x| ≤ N.eval a * (1 + x) ^ 4))) ∧
      -- (2) `σ̇` operator bound (`pinmodesv4:sigma`, paper L25912) — 100% UNCONDITIONAL!
      (∀ (u v : ℝ → ℝ),
        MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
        MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
        |sigmaDotFn PF β u v| ≤ (N.eval a / P) * x2Norm a u v) ∧
      -- (3) `Ḟ_a` Gaussian `X²` bound (`geomprepv4:prepared`, paper L25909)
      (x2Norm a (refFaDotU ν β) (refFaDotV ν β) ≤ N.eval a * P ^ (3 / 2 : ℝ) ∧
        MemLp (fun x => (refFaDotU ν β x : ℂ)) 2 (ouMeasure a) ∧
        MemLp (fun x => (refFaDotV ν β x : ℂ)) 2 (ouMeasure a))

/-- Literal Track S static bounds of `Dyn.VIIA.Need.central_row_bounds PF` (everything except the
two Track M differentiability clauses). -/
def central_row_bounds_static {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∃ (N : PosPoly) (β₀ : ℝ), βmin ≤ β₀ ∧
    ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      (∀ i ∈ centralModes,
        |S.pinCoeff i| ≤ N.eval a / P ∧
        |S.eig i| ≤ N.eval a / P ∧
        ‖S.psi i‖ ≤ N.eval a ∧
        (∀ h : HSpace a, ‖S.psi i (R10.burnSource ν D.prof h)‖ ≤ (N.eval a / P) * ‖h‖) ∧
        (∃ (ψu ψv : ℝ → ℝ),
          ContDiffOn ℝ 1 ψu (Ioi 0) ∧ ContDiffOn ℝ 1 ψv (Ioi 0) ∧
          (∀ (u v : ℝ → ℝ),
            MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
            MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
            S.psiFn i u v = ∫ x in Ioi (0 : ℝ), (ψu x * u x + ψv x * v x) * gw a x) ∧
          (∀ x ≥ 4, |ψu x| + |deriv ψu x| + |ψv x| + |deriv ψv x| ≤ N.eval a * (1 + x) ^ 4))) ∧
      (∀ (u v : ℝ → ℝ),
        MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
        MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
        |sigmaDotFn PF β u v| ≤ (N.eval a / P) * x2Norm a u v) ∧
      (x2Norm a (refFaDotU ν β) (refFaDotV ν β) ≤ N.eval a * P ^ (3 / 2 : ℝ) ∧
        MemLp (fun x => (refFaDotU ν β x : ℂ)) 2 (ouMeasure a) ∧
        MemLp (fun x => (refFaDotV ν β x : ℂ)) 2 (ouMeasure a))

section Pack

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin)

/-- M6-N9 Differentiability Clauses for any `SmoothPack`:
1. Literal `DifferentiableAt ℝ (pinCoeff i) β` for every `i : ModeIdx`.
2. Strict-`b < a` `DifferentiableAt ℝ (psiFn i u v) β` for every `i : ModeIdx`.
3. Unconditional right-derivative product-rule bound on `|sigmaDotFn PF β u v|` for ALL `MemLp a`! -/
theorem central_row_bounds_diff_pack :
    ∃ β₀ : ℝ, βmin ≤ β₀ ∧
      ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
        let a := refA ν β
        let S := Φ.PF.five β hβ
        (∀ i : ModeIdx,
          DifferentiableAt ℝ (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).pinCoeff i else 0) β ∧
          ∀ (u v : ℝ → ℝ),
            (∃ b : ℝ, 0 < b ∧ b < a ∧
              MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) ∧
              MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) →
            DifferentiableAt ℝ (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).psiFn i u v else 0) β) ∧
        (∀ (u v : ℝ → ℝ),
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
          |sigmaDotFn Φ.PF β u v| ≤
            (|refDot (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).pinCoeff .weak else 0) β| * ‖S.psi .weak‖ +
              |S.pinCoeff .weak| * ‖Φ.modes.psiDot .weak hβ‖ +
              |refDot (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).pinCoeff .amp else 0) β| * ‖S.psi .amp‖ +
              |S.pinCoeff .amp| * ‖Φ.modes.psiDot .amp hβ‖) * x2Norm a u v) := by
  obtain ⟨β₁, hβ₁, hpin⟩ := pinCoeff_contDiffOn Φ
  obtain ⟨β₂, hβ₂, hpd⟩ := psiDotFn_eq_of_memLp_lt Φ
  obtain ⟨β₃, hβ₃, hrd⟩ := psiDotFn_right_deriv Φ
  let B := max βmin (max β₁ (max β₂ β₃) + 1)
  refine ⟨B, le_max_left _ _, fun β hβ hge => ?_⟩
  have hlt : max β₁ (max β₂ β₃) < β := by linarith [(le_max_right βmin _).trans hge]
  simp only [max_lt_iff] at hlt
  obtain ⟨b1, b2, b3⟩ := hlt
  have hβpos : 0 < β := lt_of_lt_of_le (lt_trans zero_lt_one Φ.PF.hβmin) hβ
  have hdpin : ∀ i : ModeIdx,
      DifferentiableAt ℝ (fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).pinCoeff i else 0) β :=
    fun i => ((hpin i).contDiffAt (Ioi_mem_nhds b1)).differentiableAt one_ne_zero
  refine ⟨fun i => ⟨hdpin i, fun u v huv => (hpd β hβ b2 i u v huv).1.differentiableAt⟩,
    fun u v hmu hmv => ?_⟩
  -- Unconditional right-derivative bound for `sigmaDotFn`
  let a := refA ν β
  let S := Φ.PF.five β hβ
  let cW : ℝ → ℝ := fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).pinCoeff .weak else 0
  let cA : ℝ → ℝ := fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).pinCoeff .amp else 0
  let pW : ℝ → ℝ := fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).psiFn .weak u v else 0
  let pA : ℝ → ℝ := fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).psiFn .amp u v else 0
  let sig : ℝ → ℝ := fun β' => if h : βmin ≤ β' then (Φ.PF.five β' h).sigmaFn u v else 0
  have hsig_eq : sig = fun β' => cW β' * pW β' + cA β' * pA β' := by
    funext β'
    dsimp only [sig, cW, cA, pW, pA]
    split_ifs with h'
    · rfl
    · ring
  have hd_sig_Ici : HasDerivWithinAt sig
      (deriv cW β * pW β + cW β * (deriv (Φ.modes.Ψ .weak β hβ) β (toX2 a u v)).re +
       (deriv cA β * pA β + cA β * (deriv (Φ.modes.Ψ .amp β hβ) β (toX2 a u v)).re)) (Ici β) β := by
    rw [hsig_eq]
    have h1 := ((hdpin .weak).hasDerivAt.hasDerivWithinAt (s := Ici β)).mul
      (hrd β hβ b3 .weak u v hmu hmv).1
    have h2 := ((hdpin .amp).hasDerivAt.hasDerivWithinAt (s := Ici β)).mul
      (hrd β hβ b3 .amp u v hmu hmv).1
    exact h1.add h2
  have hX2_le : ‖toX2 a u v‖ ≤ x2Norm a u v := norm_toX2_le_x2Norm (Φ.PF.coupled β hβ).ha hmu hmv
  by_cases hdiff : DifferentiableAt ℝ sig β
  · have hdeq : deriv sig β =
        deriv cW β * pW β + cW β * (deriv (Φ.modes.Ψ .weak β hβ) β (toX2 a u v)).re +
        (deriv cA β * pA β + cA β * (deriv (Φ.modes.Ψ .amp β hβ) β (toX2 a u v)).re) := by
      have h1 := hdiff.hasDerivAt.hasDerivWithinAt (s := Ici β)
      exact (h1.derivWithin (uniqueDiffWithinAt_Ici β)).symm.trans
        (hd_sig_Ici.derivWithin (uniqueDiffWithinAt_Ici β))
    have hsd : sigmaDotFn Φ.PF β u v =
        refDot cW β * S.psiFn .weak u v + S.pinCoeff .weak * (Φ.modes.psiDot .weak hβ (toX2 a u v)).re +
        refDot cA β * S.psiFn .amp u v + S.pinCoeff .amp * (Φ.modes.psiDot .amp hβ (toX2 a u v)).re := by
      unfold sigmaDotFn refDot SmoothModes.psiDot
      show β * deriv sig β = _
      rw [hdeq]
      have ecW : cW β = S.pinCoeff .weak := by dsimp only [cW]; rw [dite_eq_left hβ]
      have ecA : cA β = S.pinCoeff .amp := by dsimp only [cA]; rw [dite_eq_left hβ]
      have epW : pW β = S.psiFn .weak u v := by dsimp only [pW]; rw [dite_eq_left hβ]
      have epA : pA β = S.psiFn .amp u v := by dsimp only [pA]; rw [dite_eq_left hβ]
      have erW : (((β : ℝ) : ℂ) • deriv (Φ.modes.Ψ .weak β hβ) β (toX2 a u v)).re =
          β * (deriv (Φ.modes.Ψ .weak β hβ) β (toX2 a u v)).re := by
        rw [smul_eq_mul, Complex.re_ofReal_mul]
      have erA : (((β : ℝ) : ℂ) • deriv (Φ.modes.Ψ .amp β hβ) β (toX2 a u v)).re =
          β * (deriv (Φ.modes.Ψ .amp β hβ) β (toX2 a u v)).re := by
        rw [smul_eq_mul, Complex.re_ofReal_mul]
      rw [ecW, ecA, epW, epA]
      change _ = β * deriv cW β * S.psiFn .weak u v +
          S.pinCoeff .weak * (((β : ℝ) : ℂ) • deriv (Φ.modes.Ψ .weak β hβ) β (toX2 a u v)).re +
        β * deriv cA β * S.psiFn .amp u v +
          S.pinCoeff .amp * (((β : ℝ) : ℂ) • deriv (Φ.modes.Ψ .amp β hβ) β (toX2 a u v)).re
      rw [erW, erA]; ring
    rw [hsd]
    have hpsi_bd : ∀ i : ModeIdx, |S.psiFn i u v| ≤ ‖S.psi i‖ * x2Norm a u v := fun i =>
      (Complex.abs_re_le_norm _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left hX2_le (norm_nonneg _)))
    have hpsiD_bd : ∀ i : ModeIdx, |(Φ.modes.psiDot i hβ (toX2 a u v)).re| ≤
        ‖Φ.modes.psiDot i hβ‖ * x2Norm a u v := fun i =>
      (Complex.abs_re_le_norm _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left hX2_le (norm_nonneg _)))
    have h1 := abs_add_le
      (refDot cW β * S.psiFn .weak u v + S.pinCoeff .weak * (Φ.modes.psiDot .weak hβ (toX2 a u v)).re +
        refDot cA β * S.psiFn .amp u v)
      (S.pinCoeff .amp * (Φ.modes.psiDot .amp hβ (toX2 a u v)).re)
    have h2 := abs_add_le
      (refDot cW β * S.psiFn .weak u v + S.pinCoeff .weak * (Φ.modes.psiDot .weak hβ (toX2 a u v)).re)
      (refDot cA β * S.psiFn .amp u v)
    have h3 := abs_add_le
      (refDot cW β * S.psiFn .weak u v)
      (S.pinCoeff .weak * (Φ.modes.psiDot .weak hβ (toX2 a u v)).re)
    have t1 : |refDot cW β * S.psiFn .weak u v| ≤ |refDot cW β| * (‖S.psi .weak‖ * x2Norm a u v) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpsi_bd .weak) (abs_nonneg _)
    have t2 : |S.pinCoeff .weak * (Φ.modes.psiDot .weak hβ (toX2 a u v)).re| ≤
        |S.pinCoeff .weak| * (‖Φ.modes.psiDot .weak hβ‖ * x2Norm a u v) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpsiD_bd .weak) (abs_nonneg _)
    have t3 : |refDot cA β * S.psiFn .amp u v| ≤ |refDot cA β| * (‖S.psi .amp‖ * x2Norm a u v) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpsi_bd .amp) (abs_nonneg _)
    have t4 : |S.pinCoeff .amp * (Φ.modes.psiDot .amp hβ (toX2 a u v)).re| ≤
        |S.pinCoeff .amp| * (‖Φ.modes.psiDot .amp hβ‖ * x2Norm a u v) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hpsiD_bd .amp) (abs_nonneg _)
    linarith
  · have hzero : sigmaDotFn Φ.PF β u v = 0 := by
      unfold sigmaDotFn refDot
      show β * deriv sig β = 0
      rw [deriv_zero_of_not_differentiableAt hdiff, mul_zero]
    rw [hzero, abs_zero]
    have hxnn : 0 ≤ x2Norm a u v := Real.sqrt_nonneg _
    positivity

/-- Assembly of `central_row_bounds_final Φ.PF` for any `SmoothPack` given Track S's static part. -/
theorem central_row_bounds_final_of_static_pack (hS : central_row_bounds_static Φ.PF) :
    central_row_bounds_final Φ.PF := by
  obtain ⟨N, βS, hβS, hstat⟩ := hS
  obtain ⟨βM, _, hdiff⟩ := central_row_bounds_diff_pack Φ
  refine ⟨N, max βS βM, hβS.trans (le_max_left _ _), fun β hβ hge => ?_⟩
  obtain ⟨hs1, hs2, hs3⟩ := hstat β hβ ((le_max_left _ _).trans hge)
  obtain ⟨hd1, _⟩ := hdiff β hβ ((le_max_right _ _).trans hge)
  refine ⟨fun i hi => ?_, hs2, hs3⟩
  obtain ⟨hc, he, hpsi, hburn, hker⟩ := hs1 i hi
  exact ⟨hc, he, hpsi, (hd1 i).1, (hd1 i).2, hburn, hker⟩

end Pack

/-! ### `FinalData` Headline Theorems (M6-N9) -/

/-- M6-N9 Differentiability clauses (plus unconditional `sigmaDotFn` product-rule bound) for
`Φ : FinalData ν wPin`. -/
theorem central_row_bounds_diff_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ β₀ : ℝ, Φ.β₁ ≤ β₀ ∧
      ∀ β (hβ : Φ.β₁ ≤ β), β₀ ≤ β →
        let a := refA ν β
        let S := Φ.PF.five β hβ
        (∀ i : ModeIdx,
          DifferentiableAt ℝ (fun β' => if h : Φ.β₁ ≤ β' then (Φ.PF.five β' h).pinCoeff i else 0) β ∧
          ∀ (u v : ℝ → ℝ),
            (∃ b : ℝ, 0 < b ∧ b < a ∧
              MemLp (fun x => (u x : ℂ)) 2 (ouMeasure b) ∧
              MemLp (fun x => (v x : ℂ)) 2 (ouMeasure b)) →
            DifferentiableAt ℝ (fun β' => if h : Φ.β₁ ≤ β' then (Φ.PF.five β' h).psiFn i u v else 0) β) ∧
        (∀ (u v : ℝ → ℝ),
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
          |sigmaDotFn Φ.PF β u v| ≤
            (|refDot (fun β' => if h : Φ.β₁ ≤ β' then (Φ.PF.five β' h).pinCoeff .weak else 0) β| * ‖S.psi .weak‖ +
              |S.pinCoeff .weak| * ‖Φ.modes.psiDot .weak hβ‖ +
              |refDot (fun β' => if h : Φ.β₁ ≤ β' then (Φ.PF.five β' h).pinCoeff .amp else 0) β| * ‖S.psi .amp‖ +
              |S.pinCoeff .amp| * ‖Φ.modes.psiDot .amp hβ‖) * x2Norm a u v) :=
  central_row_bounds_diff_pack (SmoothPack.ofFinal Φ)

/-- **M6-N9 Assembly (`central_row_bounds_final Φ.PF`)**: given Track S's static bounds, produces
`central_row_bounds_final Φ.PF`. -/
theorem central_row_bounds_final_of_static {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (hS : central_row_bounds_static Φ.PF) :
    central_row_bounds_final Φ.PF :=
  central_row_bounds_final_of_static_pack (SmoothPack.ofFinal Φ) hS

end ThermoBlowup.Dyn.Final.M
