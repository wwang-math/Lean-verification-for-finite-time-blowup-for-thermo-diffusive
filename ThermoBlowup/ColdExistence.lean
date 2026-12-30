/-
# Existence of the cold solutions and of the parameter derivative

Lemma `coldv3:firstzero` says "let `K_σ` solve" `K'' - xK' + σK = 0`, `K(0) = 1`, `K'(0) = 0`, and
Lemma `coldv3:asymptotics` uses `y = -∂_σK_σ`, the solution of `y'' - xy' + σy = K_σ` with zero
data. Earlier files take these solutions as hypotheses (`ColdFamily`, `ColdVarFamily`). Here they
are constructed from the global existence theorem for linear ODEs (`LinearODE.lean`), so every
result stated for a cold family holds unconditionally:

* `exists_coldFamily`: a cold family exists (and by `ColdSol.cold_unique` it is unique on `[0,∞)`);
* `ColdFamily.exists_varFamily`: every cold family has variational solutions;
* `ColdFamily.cold_log_k_deriv'`, `ColdFamily.matching_derivatives'`,
  `ColdFamily.matching_root'`: Lemma `coldv3:asymptotics` and Corollary `coldv3:matching`
  without the hypothesis `ColdVarFamily`.
-/
import ThermoBlowup.LinearODE
import ThermoBlowup.ColdMatching

open Real Set Filter Topology

namespace ThermoBlowup

/-- **Existence of `K_σ`** for every `σ`. -/
theorem exists_coldSol (σ : ℝ) : ∃ K K' : ℝ → ℝ, ColdSol σ K K' := by
  obtain ⟨y, y', h0, h0', hy⟩ := exists_secondOrder (p := fun x => x) (q := fun _ => -σ)
    (r := fun _ => 0) continuous_id continuous_const continuous_const 0 1 0
  refine ⟨y, y', fun x _ => (hy x).1, fun x _ => ?_, h0, h0'⟩
  exact (hy x).2.congr_deriv (by ring)

/-- **A cold family exists.** -/
theorem exists_coldFamily : ∃ K K' : ℝ → ℝ → ℝ, ColdFamily K K' := by
  choose K K' hK using exists_coldSol
  exact ⟨K, K', fun σ _ => hK σ⟩

namespace ColdFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- **The parameter derivative exists**: every cold family has solutions `y_σ` of
`y'' - xy' + σy = K_σ`, `y(0) = y'(0) = 0` (which are `-∂_σK_σ`, `ColdSol.var_remainder_le`). -/
theorem exists_varFamily (hF : ColdFamily K K') : ∃ Y Y' : ℝ → ℝ → ℝ, ColdVarFamily K Y Y' := by
  have hex : ∀ σ : ℝ, ∃ y y' : ℝ → ℝ, 0 < σ → VarSol σ (K σ) y y' := by
    intro σ
    by_cases hσ : 0 < σ
    · have hsol := hF σ hσ
      -- extend `K_σ` continuously to `ℝ` by `K_σ(max x 0)`
      have hr : Continuous fun x => K σ (max x 0) := by
        refine continuous_iff_continuousAt.mpr fun t => ?_
        have h1 : ContinuousAt (K σ) (max t 0) :=
          (hsol.hK (max t 0) (le_max_right _ _)).continuousAt
        exact ContinuousAt.comp (f := fun x : ℝ => max x 0) (x := t) h1
          (continuous_id.max continuous_const).continuousAt
      obtain ⟨y, y', h0, h0', hy⟩ := exists_secondOrder (p := fun x => x) (q := fun _ => -σ)
        continuous_id continuous_const hr 0 0 0
      · exact ⟨y, y', fun _ => ⟨fun x _ => (hy x).1, fun x hx => (hy x).2.congr_deriv (by
          rw [max_eq_left hx]; ring), h0, h0'⟩⟩
    · exact ⟨fun _ => 0, fun _ => 0, fun h => absurd h hσ⟩
  choose Y Y' hY using hex
  exact ⟨Y, Y', fun σ hσ => hY σ hσ⟩

/-- **Lemma `coldv3:asymptotics`, the derivative estimate, unconditionally.** -/
theorem cold_log_k_deriv' (hF : ColdFamily K K') :
    ∀ᶠ b in atTop, DifferentiableAt ℝ (fun b => log (-K' (sigmaOf K b) b / b)) b ∧
      |deriv (fun b => log (-K' (sigmaOf K b) b / b)) b| ≤ 20 / b ^ 3 := by
  obtain ⟨Y, Y', hY⟩ := hF.exists_varFamily
  exact hF.cold_log_k_deriv hY

/-- **Corollary `coldv3:matching`, the derivative estimates, unconditionally.** -/
theorem matching_derivatives' (hF : ColdFamily K K') :
    ∃ A ≥ (2 : ℝ), ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ c₀ β z a : ℝ, A ≤ a → |z - c₀| ≤ 1 →
      (∃ L, HasDerivAt (fun a => LambdaM K K' β ν c₀ a z) L a ∧
          |L - (-1 / 2 + 1 / (2 * a))| ≤ 400 * (1 / a ^ 2 + 1 / Pstar a)) ∧
      (∃ L, HasDerivAt (fun z => LambdaM K K' β ν c₀ a z) L z ∧ |L| ≤ 400 / Pstar a) ∧
      (∃ M, HasDerivAt (fun a => muK K ν c₀ a z) M a ∧
          |M / muK K ν c₀ a z - (-1 / (2 * ν) + 3 / (2 * a))| ≤
            400 * (1 / a ^ 2 + a / Pstar a)) ∧
      (∃ M, HasDerivAt (fun z => muK K ν c₀ a z) M z ∧
          |M| / muK K ν c₀ a z ≤ 400 * a / Pstar a) := by
  obtain ⟨Y, Y', hY⟩ := hF.exists_varFamily
  exact hF.matching_derivatives hY

/-- **Corollary `coldv3:matching`, the root `a_c(β)`, unconditionally.** -/
theorem matching_root' (hF : ColdFamily K K') :
    ∃ A β₀ : ℝ, 100 ≤ A ∧ 1 < β₀ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ c₀ β : ℝ, β₀ < β →
      (∃! a, A ≤ a ∧ LambdaM K K' β ν c₀ a c₀ = 0) ∧
      A + 1 ≤ acRoot K K' ν c₀ A β ∧ LambdaM K K' β ν c₀ (acRoot K K' ν c₀ A β) c₀ = 0 ∧
      |acRoot K K' ν c₀ A β - 2 * log β| ≤ log (log β) + 6 ∧
      |Pstar (acRoot K K' ν c₀ A β) - β * acRoot K K' ν c₀ A β| ≤ 2 * β ∧
      (∃ D, HasDerivAt (acRoot K K' ν c₀ A) D β ∧ |β * D - 2| ≤ 72 / acRoot K K' ν c₀ A β) ∧
      ∀ a z, |a - acRoot K K' ν c₀ A β| ≤ 1 → |z - c₀| ≤ 1 →
        muK K ν c₀ a z ≤ 410 * a / β ∧
          muK K ν c₀ a z / (ν * Pstar a ^ 2) ≤ 400000 / (β ^ 3 * a) := by
  obtain ⟨Y, Y', hY⟩ := hF.exists_varFamily
  exact hF.matching_root hY

end ColdFamily

/-- A canonical lower bound `A` for the matching root: the witness of `matching_root'`. With it
all statements about `a_c(β) = acRoot K K' ν c₀ A β` refer to the same root. -/
noncomputable def coldA (K K' : ℝ → ℝ → ℝ) : ℝ := by
  classical
  exact if h : ColdFamily K K' then Classical.choose h.matching_root' else 0

namespace ColdFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- `matching_root'` for the canonical `A = coldA K K'`. -/
theorem coldA_spec (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, 100 ≤ coldA K K' ∧ 1 < β₀ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ c₀ β : ℝ, β₀ < β →
      (∃! a, coldA K K' ≤ a ∧ LambdaM K K' β ν c₀ a c₀ = 0) ∧
      coldA K K' + 1 ≤ acRoot K K' ν c₀ (coldA K K') β ∧
      LambdaM K K' β ν c₀ (acRoot K K' ν c₀ (coldA K K') β) c₀ = 0 ∧
      |acRoot K K' ν c₀ (coldA K K') β - 2 * log β| ≤ log (log β) + 6 ∧
      |Pstar (acRoot K K' ν c₀ (coldA K K') β) - β * acRoot K K' ν c₀ (coldA K K') β| ≤ 2 * β ∧
      (∃ D, HasDerivAt (acRoot K K' ν c₀ (coldA K K')) D β ∧
        |β * D - 2| ≤ 72 / acRoot K K' ν c₀ (coldA K K') β) ∧
      ∀ a z, |a - acRoot K K' ν c₀ (coldA K K') β| ≤ 1 → |z - c₀| ≤ 1 →
        muK K ν c₀ a z ≤ 410 * a / β ∧
          muK K ν c₀ a z / (ν * Pstar a ^ 2) ≤ 400000 / (β ^ 3 * a) := by
  unfold coldA
  rw [dif_pos hF]
  exact Classical.choose_spec hF.matching_root'

end ColdFamily

end ThermoBlowup
