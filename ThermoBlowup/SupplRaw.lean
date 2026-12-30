import ThermoBlowup.DynVIIA1

/-!
# Lemma `fimiv7:rawvector`: the reaction and the modal equations

`fimiv7_rawvector_proved` gives the raw vector equation with the splitting `𝒩 = 𝒩_exp + ℒ_h`, and the modal equation for
eigenrows of a bounded operator. The operators `𝓛_β` are unbounded.

* `modal_unbounded`: the modal equation for an eigenrow of an operator with domain;
* **`fimiv7_rawvector_final`**: the raw equation with `𝒩(Z) = 𝐫{ℜ − E(u + fv)}`, `ℜ = E{(f + u)e^{v + Q_B(y_h + v)} − f}`,
  the identity `𝒩 = 𝒩_exp + ℒ_h`, the operator correction and the modal equation.
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.VIIA

/-- **The modal equation** (`fimiv7:modal`) for a differentiable family of dual rows `ψ(s)` with
`ψ(s)(𝓛W) = λψ(s)(W)` on the domain of `𝓛`, and `Z_s = 𝓛Z + cDZ + εZ − μ(u, 0) + G + 𝒩`. -/
theorem modal_unbounded {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {D : Submodule ℂ (H × H)}
    (L : D →ₗ[ℂ] H × H) {ψ : ℝ → (H × H) →L[ℂ] ℂ} {ψdot : (H × H) →L[ℂ] ℂ} {Z : ℝ → H × H} {DZ G N : H × H}
    {lam e ε c μ b s : ℝ} (hε : ε = e + (1 + 2 * b) * μ) (hψ : HasDerivAt ψ (e • ψdot) s) (hZD : Z s ∈ D)
    (hL : ∀ W : D, ψ s (L W) = (lam : ℂ) * ψ s W)
    (hZ : HasDerivAt Z (L ⟨Z s, hZD⟩ + c • DZ + ε • Z s - μ • ((Z s).1, (0 : H)) + G + N) s) :
    HasDerivAt (fun t => ψ t (Z t))
      (((lam + e + 2 * b * μ : ℝ) : ℂ) * ψ s (Z s) + (μ : ℂ) * ψ s ((0 : H), (Z s).2) + (c : ℂ) * ψ s DZ + ψ s G +
        ψ s N + (e : ℂ) * ψdot (Z s)) s := by
  have h1 : HasDerivAt (fun t => (ψ t).restrictScalars ℝ) ((e • ψdot).restrictScalars ℝ) s :=
    (ContinuousLinearMap.restrictScalarsL ℂ (H × H) ℂ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hψ
  have h2 := h1.clm_apply hZ
  refine h2.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_restrictScalars']
  have hr : ∀ (r : ℝ) (W : H × H), ψ s (r • W) = (r : ℂ) * ψ s W := fun r W => by
    rw [← Complex.coe_smul, map_smul, smul_eq_mul]
  have hsplit : ψ s (Z s) = ψ s ((Z s).1, (0 : H)) + ψ s ((0 : H), (Z s).2) := by
    rw [← map_add]; congr 1; ext <;> simp
  rw [map_add, map_add, map_sub, map_add, map_add, hL, hr, hr, hr, ContinuousLinearMap.smul_apply, Complex.real_smul, hε]
  push_cast
  linear_combination (μ : ℂ) * hsplit

/-- The reaction remainder `ℜ = E{(f + u)e^{v + Q_B(y_h + v)} − f}` of Lemma `coldtrajv5:raw`. -/
noncomputable def reactR (ν : ℝ) (ρ : ℕ) (y : ChartState) (u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  profEvalE ν y.β x * ((profF ν y.β x + u x) * Real.exp (v x + lawQB ρ (y.B ρ) (y.yh ν x + v x)) - profF ν y.β x)

/-- `𝒩(Z) = 𝐫{ℜ − E(u + fv)} = 𝒩_exp(Z) + ℒ_h(Z)`, `𝐫 = (−1, L)`. -/
lemma nonlin_eq (ν : ℝ) (ρ : ℕ) (y : ChartState) (u v : ℝ → ℝ) (x : ℝ) :
    -(reactR ν ρ y u v x - profEvalE ν y.β x * (u x + profF ν y.β x * v x)) =
        nonlinExpOnlyU ν y.β u v x + lawRemLhU ν ρ y u v x ∧
      ν⁻¹ * (reactR ν ρ y u v x - profEvalE ν y.β x * (u x + profF ν y.β x * v x)) =
        nonlinExpOnlyV ν y.β u v x + lawRemLhV ν ρ y u v x := by
  rw [nonlinExpOnlyU_add_lawRemLhU, nonlinExpOnlyV_add_lawRemLhV]
  unfold reactR
  constructor <;> ring

/-- **Lemma `fimiv7:rawvector`** (paper lines 25546–25569). On the chart of a physical solution the raw perturbation
`Z = (u, v)` satisfies `Z_s = [𝓛_β + cD + εI − μE₁₁]Z + G_chart + 𝒩(Z)` at every point, with
`G_chart = e(F₀ − Ṡ) + 2μbF₀ + cF_a + ε(0, y_h)` and `𝒩(Z) = 𝐫{ℜ − E(u + fv)} = 𝒩_exp(Z) + ℒ_h(Z)`; the operator
correction is `cD + (e + 2bμ)I + μE₂₂`; and the modal equation `(fimiv7:modal)` holds for every differentiable family of
dual rows of an operator with domain. -/
theorem fimiv7_rawvector_final {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (hρ : 2 ≤ ρ) :
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S → (∀ s ∈ Icc s₀ S, βstar ≤ y.β s) → ∀ s ∈ Ioo s₀ S,
          let ys := y.state s
          let u := fun t yx => (y.state t).rawZu ν ρ F yx
          let v := fun t yx => (y.state t).rawZv ν ρ T yx
          let e := ys.speedE ν ρ
          let ε := ys.eps ν ρ
          let c := y.cVelWithin ν s₀ S s
          let μ := ys.mu ν
          let b := ys.b
          (∀ x : ℝ,
            let Gcu := e * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) + 2 * μ * b * refF0U ν (y.β s) x +
              c * refFaU ν (y.β s) x
            let Gcv := -(e * refSdotV ν (y.β s) x) + c * refFaV ν (y.β s) x + ε * ys.yh ν x
            let R := reactR ν ρ ys (u s) (v s) x - profEvalE ν (y.β s) x * (u s x + profF ν (y.β s) x * v s x)
            HasDerivAt (fun t => u t x)
              (linOpPtU ν (y.β s) (u s) (v s) x + c * dilOp (u s) x + (ε - μ) * u s x + Gcu + -R) s ∧
            HasDerivAt (fun t => v t x)
              (linOpPtV ν (y.β s) (u s) (v s) x + c * dilOp (v s) x + ε * v s x + Gcv + ν⁻¹ * R) s ∧
            -R = nonlinExpOnlyU ν (y.β s) (u s) (v s) x + lawRemLhU ν ρ ys (u s) (v s) x ∧
            ν⁻¹ * R = nonlinExpOnlyV ν (y.β s) (u s) (v s) x + lawRemLhV ν ρ ys (u s) (v s) x) ∧
          (ε - μ = e + 2 * b * μ ∧ ε = e + 2 * b * μ + μ) ∧
          ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] {D : Submodule ℂ (H × H)} (L : D →ₗ[ℂ] H × H)
            {ψ : ℝ → (H × H) →L[ℂ] ℂ} {ψdot : (H × H) →L[ℂ] ℂ} {Z : ℝ → H × H} {DZ G N : H × H} {lam : ℝ},
            HasDerivAt ψ (e • ψdot) s → ∀ hZD : Z s ∈ D, (∀ W : D, ψ s (L W) = (lam : ℂ) * ψ s W) →
            HasDerivAt Z (L ⟨Z s, hZD⟩ + c • DZ + ε • Z s - μ • ((Z s).1, (0 : H)) + G + N) s →
            HasDerivAt (fun t => ψ t (Z t))
              (((lam + e + 2 * b * μ : ℝ) : ℂ) * ψ s (Z s) + (μ : ℂ) * ψ s ((0 : H), (Z s).2) + (c : ℂ) * ψ s DZ +
                ψ s G + ψ s N + (e : ℂ) * ψdot (Z s)) s := by
  obtain ⟨βstar, h1, h2⟩ := fimiv7_rawvector_proved PF ρ hρ
  refine ⟨βstar, h1, fun F₀ T₀ F T τmax y s₀ S hctx hβ s hs => ?_⟩
  obtain ⟨h3, h4, -⟩ := h2 F₀ T₀ F T τmax y s₀ S hctx hβ s hs
  refine ⟨fun x => ?_, h4, ?_⟩
  · obtain ⟨h5, h6⟩ := h3 x
    obtain ⟨h7, h8⟩ := nonlin_eq ν ρ (y.state s) (fun yx => (y.state s).rawZu ν ρ F yx)
      (fun yx => (y.state s).rawZv ν ρ T yx) x
    exact ⟨h5.congr_deriv (congrArg _ h7.symm), h6.congr_deriv (congrArg _ h8.symm), h7, h8⟩
  · intro H _ _ D L ψ ψdot Z DZ G N lam hψ hZD hL hZ
    have hε : (y.state s).eps ν ρ = (y.state s).speedE ν ρ + (1 + 2 * (y.state s).b) * (y.state s).mu ν := by
      have := h4.2; linarith
    exact modal_unbounded L hε hψ hZD hL hZ

end ThermoBlowup.Dyn.VIIA
