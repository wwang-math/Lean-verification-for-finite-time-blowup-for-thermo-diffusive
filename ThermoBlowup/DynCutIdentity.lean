/-
# The exact localized equation along the chart (Lemma `cutresv6:identity`)

Let `Z = (u, v)` be the raw perturbation of the chart (`rawZu`, `rawZv`), `χ_s(x) = χ(λ(s)x)` a
`C²` cutoff in the physical variable, `V = χ_sZ` (`cutVu`, `cutVv`) and `U = V + bF_a`
(`augUu`, `augUv`), `F_a = (−xf′, −xw₀′ − 2)`.  This file proves the localized equation

  `U_s = (𝓛_β + ε)U + 𝒢_U`,
  `𝒢_U = cDV + 𝒩_V + e(F₀ − Ṡ) + ε(0, y_h) − μE₁₁V + beḞ_a + b(2h_s − ε)F_a + 𝓘_cut`,

pointwise at every interior time of a chart trajectory (`ChartCtx`) and every `x ∈ ℝ`, with

* `𝓛_β(u, v) = (νu″ − axu′ + μu − E(u + fv), v″ − axv′ + ν⁻¹E(u + fv))` (`linOpPtU`, `linOpPtV`),
* `𝒩_V = χ_s(−1, ν⁻¹)E{(f + u)e^{v + Q_B(y_h + v)} − f − u − fv}` (`nonlinExpU`, `nonlinExpV`),
* the cutoff residual
  `𝓘_cut = −d(χ_s″Z + 2χ_s′Z_x) − (1 − χ_s){cF_a + 2μbF₀ + e(F₀ − Ṡ) + ε(0, y_h)}`
  (`cutResUc`, `cutResVc`; `d = diag(ν, 1)`).

This is equation `(cutresv6:evolution)`–`(cutresv6:residual)` of the paper in the bookkeeping of
`(fimiv7:Uequation)`, where the nonlinearity of the source is `χ_s𝒩(Z)`, so that the two
nonlinear differences of `(cutresv6:residual)` are absorbed.

The residual `ChartTraj.cutResU/V` of `DynStmt2.lean` differs from `cutResUc/Vc` by
`cxλχ′(λx)Z + 2c(1 − χ_s)F_a` (`cutResU_sub`, `cutResV_sub`); the localized equation holds with
`cutResUc/Vc`.

* `ext_profile_ode`, `profile_derivs` — the extended profile solves the steady system on `ℝ`;
* `refFa_param_differentiable` — `F_a` is differentiable in the parameter `β`;
* `cut_algebra_u`, `cut_algebra_v` — the algebra of the identity;
* `cutresv6_identity_chart` — the localized equation;
* `cutresv6_identity_regular` — every derivative occurring in it is a genuine derivative;
* `cutresv6_identity_paper` — the same equation in the form `(cutresv6:evolution)`,
  `(cutresv6:residual)` of the paper, with `𝒩_exp(V)`, `χ_s𝓛_h(V)` and the full residual.
-/
import ThermoBlowup.DynColdDepth

open Real Set Filter Topology
open ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

/-! ### The steady system for the extended reference profile -/

lemma profF'_eq (ν β : ℝ) : Dyn.profF' ν β = refF' canonK canonK' ν β := rfl

lemma profW'_eq (ν β : ℝ) : Dyn.profW' ν β = refW' canonK canonK' ν β := rfl

/-- The even/odd extension of a classical steady profile solves the steady system on the whole
line, with the second derivatives in the form `SteadyProfile.f2`, `SteadyProfile.w2` of the
extended functions. -/
lemma ext_profile_ode {a μ ν : ℝ} {f f' w w' : ℝ → ℝ} (hS : SteadyProfile a μ ν f f' w w')
    (hν : 0 < ν) (z : ℝ) :
    HasDerivAt (evenExt f) (oddExt f' z) z ∧
    HasDerivAt (oddExt f')
      (SteadyProfile.f2 a μ ν (evenExt f) (oddExt f') (evenExt w) z) z ∧
    HasDerivAt (evenExt w) (oddExt w' z) z ∧
    HasDerivAt (oddExt w')
      (SteadyProfile.w2 a ν (evenExt f) (evenExt w) (oddExt w') z) z := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := steady_even hS hν z
  have e2 : steadyF2 a μ ν f f' w |z| =
      SteadyProfile.f2 a μ ν (evenExt f) (oddExt f') (evenExt w) z := by
    unfold SteadyProfile.f2
    rw [eq_div_iff hν.ne']
    linear_combination h5
  have e4 : steadyW2 a ν f w w' |z| =
      SteadyProfile.w2 a ν (evenExt f) (evenExt w) (oddExt w') z := by
    unfold SteadyProfile.w2
    linear_combination h6
  refine ⟨h1, ?_, h3, ?_⟩
  · rw [← e2]; exact h2
  · rw [← e4]; exact h4

/-- The third derivatives of a solution of the steady system. -/
lemma ode_third {a μ ν : ℝ} {f f' w w' : ℝ → ℝ} {z : ℝ}
    (hf : HasDerivAt f (f' z) z) (hf' : HasDerivAt f' (SteadyProfile.f2 a μ ν f f' w z) z)
    (hw : HasDerivAt w (w' z) z) (hw' : HasDerivAt w' (SteadyProfile.w2 a ν f w w' z) z) :
    HasDerivAt (SteadyProfile.f2 a μ ν f f' w) (SteadyProfile.f3 a μ ν f f' w w' z) z ∧
    HasDerivAt (SteadyProfile.w2 a ν f w w') (SteadyProfile.w3 a ν f f' w w' z) z := by
  have hE := hw.exp
  have hlin : HasDerivAt (fun t : ℝ => a * t) a z := by
    simpa using (hasDerivAt_id z).const_mul a
  constructor
  · have h1 := hlin.mul hf'
    have h2 := ((hasDerivAt_const z μ).sub hE).mul hf
    have h3 := (h1.sub h2).div_const ν
    refine h3.congr_deriv ?_
    simp only [SteadyProfile.f3, SteadyProfile.f2, Pi.sub_apply]
    ring
  · have h1 := hlin.mul hw'
    have h2 := (hE.const_mul (1 / ν)).mul hf
    have h3 := (h1.sub h2).add_const (2 * a)
    refine h3.congr_deriv ?_
    simp only [SteadyProfile.w3, SteadyProfile.w2]
    ring

/-- **The extended reference profile solves the steady system on the whole line**, for every
large parameter. -/
lemma profile_derivs :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ z : ℝ,
      HasDerivAt (Dyn.profF ν β) (Dyn.profF' ν β z) z ∧
      HasDerivAt (Dyn.profF' ν β)
        (SteadyProfile.f2 (refA ν β) (refMu ν β) ν (Dyn.profF ν β) (Dyn.profF' ν β)
          (Dyn.profW ν β) z) z ∧
      HasDerivAt (Dyn.profW ν β) (Dyn.profW' ν β z) z ∧
      HasDerivAt (Dyn.profW' ν β)
        (SteadyProfile.w2 (refA ν β) ν (Dyn.profF ν β) (Dyn.profW ν β) (Dyn.profW' ν β) z) z := by
  obtain ⟨βS, hS⟩ := steady_profile_family canonColdFamily
  exact ⟨βS, fun β hβ ν hν z => ext_profile_ode (hS β hβ ν hν) (by linarith [hν.1]) z⟩

/-- The derivatives of the dilation column `F_a = (−xf′, −xw′ − 2)` of a solution of the steady
system on the line. -/
lemma dilation_column_derivs {a μ ν : ℝ} {f f' w w' : ℝ → ℝ}
    (h : ∀ z, HasDerivAt f (f' z) z ∧ HasDerivAt f' (SteadyProfile.f2 a μ ν f f' w z) z ∧
      HasDerivAt w (w' z) z ∧ HasDerivAt w' (SteadyProfile.w2 a ν f w w' z) z) (x : ℝ) :
    (∀ z, HasDerivAt (fun z => -(z * f' z))
      (-(f' z + z * SteadyProfile.f2 a μ ν f f' w z)) z) ∧
    HasDerivAt (fun z => -(f' z + z * SteadyProfile.f2 a μ ν f f' w z))
      (-(2 * SteadyProfile.f2 a μ ν f f' w x + x * SteadyProfile.f3 a μ ν f f' w w' x)) x ∧
    (∀ z, HasDerivAt (fun z => -(z * w' z) - 2)
      (-(w' z + z * SteadyProfile.w2 a ν f w w' z)) z) ∧
    HasDerivAt (fun z => -(w' z + z * SteadyProfile.w2 a ν f w w' z))
      (-(2 * SteadyProfile.w2 a ν f w w' x + x * SteadyProfile.w3 a ν f f' w w' x)) x := by
  obtain ⟨hf, hf', hw, hw'⟩ := h x
  obtain ⟨hf2, hw2⟩ := ode_third hf hf' hw hw'
  refine ⟨fun z => ?_, ?_, fun z => ?_, ?_⟩
  · exact (((hasDerivAt_id' z).mul (h z).2.1).neg).congr_deriv (by ring)
  · exact ((hf'.add ((hasDerivAt_id' x).mul hf2)).neg).congr_deriv (by ring)
  · exact ((((hasDerivAt_id' z).mul (h z).2.2.2).neg).sub_const 2).congr_deriv (by ring)
  · exact ((hw'.add ((hasDerivAt_id' x).mul hw2)).neg).congr_deriv (by ring)

/-- **The dilation column is differentiable in the parameter**: for every large `β` and every
`x ∈ ℝ`, `β′ ↦ F_a(β′, x)` is differentiable at `β`. -/
lemma refFa_param_differentiable :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x : ℝ,
      DifferentiableAt ℝ (fun β' => refFaU ν β' x) β ∧
      DifferentiableAt ℝ (fun β' => refFaV ν β' x) β := by
  obtain ⟨βf, -, hf⟩ := flux_f_param_deriv canonColdFamily
  obtain ⟨βw, -, hw⟩ := flux_w_param_deriv canonColdFamily
  refine ⟨max βf βw, fun β hβ ν hν x => ?_⟩
  have hβf := le_trans (le_max_left _ _) hβ
  have hβw := le_trans (le_max_right _ _) hβ
  have hF' : DifferentiableAt ℝ (fun β' => Dyn.profF' ν β' x) β := by
    by_cases hx : 0 ≤ x
    · have h := (hf β hβf ν hν x hx).differentiableAt
      have e : (fun β' => Dyn.profF' ν β' x) =
          fun β' => asmF' canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
        funext β'; exact ite_eq_left hx
      rw [e]; exact h
    · have h := (hf β hβf ν hν (-x) (by linarith)).differentiableAt.neg
      have e : (fun β' => Dyn.profF' ν β' x) =
          fun β' => -asmF' canonK canonK' β' ν (mZero canonK canonK' β' ν) (-x) := by
        funext β'; exact ite_eq_right hx
      rw [e]; exact h
  have hW' : DifferentiableAt ℝ (fun β' => Dyn.profW' ν β' x) β := by
    by_cases hx : 0 ≤ x
    · have h := (hw β hβw ν hν x hx).differentiableAt
      have e : (fun β' => Dyn.profW' ν β' x) =
          fun β' => asmW' canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
        funext β'; exact ite_eq_left hx
      rw [e]; exact h
    · have h := (hw β hβw ν hν (-x) (by linarith)).differentiableAt.neg
      have e : (fun β' => Dyn.profW' ν β' x) =
          fun β' => -asmW' canonK canonK' β' ν (mZero canonK canonK' β' ν) (-x) := by
        funext β'; exact ite_eq_right hx
      rw [e]; exact h
  exact ⟨((differentiableAt_const x).mul hF').neg,
    (((differentiableAt_const x).mul hW').neg).sub_const 2⟩

/-! ### Derivatives of a cut and augmented field -/

lemma cutoff_derivs {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (X : ℝ) :
    HasDerivAt χ (deriv χ X) X ∧ HasDerivAt (deriv χ) (deriv (deriv χ) X) X :=
  ⟨((hχ.differentiable (by norm_num)) X).hasDerivAt,
    (hχ.differentiable_deriv_two X).hasDerivAt⟩

/-- Space derivatives of `χ(λz)u(z)` and of `χ(λz)u(z) + bg(z)` at `x`, as derivative facts. -/
lemma aug_space_core {χ u ux g g1 : ℝ → ℝ} {lam b x uxx g2 : ℝ} (hχ : ContDiff ℝ 2 χ)
    (hu : ∀ᶠ z in 𝓝 x, HasDerivAt u (ux z) z) (hux : HasDerivAt ux uxx x)
    (hg : ∀ z, HasDerivAt g (g1 z) z) (hg1 : HasDerivAt g1 g2 x) :
    HasDerivAt u (ux x) x ∧
    HasDerivAt (fun z => χ (lam * z) * u z)
      (deriv χ (lam * x) * lam * u x + χ (lam * x) * ux x) x ∧
    (∀ᶠ z in 𝓝 x, HasDerivAt (fun z => χ (lam * z) * u z + b * g z)
      (deriv χ (lam * z) * lam * u z + χ (lam * z) * ux z + b * g1 z) z) ∧
    HasDerivAt (deriv (fun z => χ (lam * z) * u z + b * g z))
      (deriv (deriv χ) (lam * x) * lam * lam * u x + deriv χ (lam * x) * lam * ux x +
        (deriv χ (lam * x) * lam * ux x + χ (lam * x) * uxx) + b * g2) x := by
  have hlin : ∀ z : ℝ, HasDerivAt (fun z : ℝ => lam * z) lam z := fun z => by
    simpa using (hasDerivAt_id z).const_mul lam
  have hχz : ∀ z, HasDerivAt (fun z => χ (lam * z)) (deriv χ (lam * z) * lam) z := fun z =>
    HasDerivAt.comp z (cutoff_derivs hχ (lam * z)).1 (hlin z)
  have hχ'z : HasDerivAt (fun z => deriv χ (lam * z) * lam)
      (deriv (deriv χ) (lam * x) * lam * lam) x :=
    (HasDerivAt.comp x (cutoff_derivs hχ (lam * x)).2 (hlin x)).mul_const lam
  have hux0 : HasDerivAt u (ux x) x := hu.self_of_nhds
  have hV : ∀ᶠ z in 𝓝 x, HasDerivAt (fun z => χ (lam * z) * u z + b * g z)
      (deriv χ (lam * z) * lam * u z + χ (lam * z) * ux z + b * g1 z) z :=
    hu.mono fun z hz => ((hχz z).mul hz).add ((hg z).const_mul b)
  have hev : deriv (fun z => χ (lam * z) * u z + b * g z) =ᶠ[𝓝 x]
      fun z => deriv χ (lam * z) * lam * u z + χ (lam * z) * ux z + b * g1 z :=
    hV.mono fun z hz => hz.deriv
  have h2 : HasDerivAt
      (fun z => deriv χ (lam * z) * lam * u z + χ (lam * z) * ux z + b * g1 z)
      (deriv (deriv χ) (lam * x) * lam * lam * u x + deriv χ (lam * x) * lam * ux x +
        (deriv χ (lam * x) * lam * ux x + χ (lam * x) * uxx) + b * g2) x :=
    ((hχ'z.mul hux0).add ((hχz x).mul hux)).add (hg1.const_mul b)
  exact ⟨hux0, (hχz x).mul hux0, hV, h2.congr_of_eventuallyEq hev⟩

/-- Space derivatives of `χ(λz)u(z)` and of `χ(λz)u(z) + bg(z)` at `x`. -/
lemma aug_space_derivs {χ u ux g g1 : ℝ → ℝ} {lam b x uxx g2 : ℝ} (hχ : ContDiff ℝ 2 χ)
    (hu : ∀ᶠ z in 𝓝 x, HasDerivAt u (ux z) z) (hux : HasDerivAt ux uxx x)
    (hg : ∀ z, HasDerivAt g (g1 z) z) (hg1 : HasDerivAt g1 g2 x) :
    deriv u x = ux x ∧
    deriv (fun z => χ (lam * z) * u z) x =
      deriv χ (lam * x) * lam * u x + χ (lam * x) * ux x ∧
    deriv (fun z => χ (lam * z) * u z + b * g z) x =
      deriv χ (lam * x) * lam * u x + χ (lam * x) * ux x + b * g1 x ∧
    deriv (deriv (fun z => χ (lam * z) * u z + b * g z)) x =
      deriv (deriv χ) (lam * x) * lam * lam * u x + deriv χ (lam * x) * lam * ux x +
        (deriv χ (lam * x) * lam * ux x + χ (lam * x) * uxx) + b * g2 := by
  obtain ⟨h1, h2, h3, h4⟩ := aug_space_core (lam := lam) (b := b) hχ hu hux hg hg1
  exact ⟨h1.deriv, h2.deriv, h3.self_of_nhds.deriv, h4.deriv⟩

/-- Time derivative of `χ(λ(t)x)u(t) + b(t)g(t)`. -/
lemma aug_time_deriv {χ : ℝ → ℝ} {lamt ut bt gt : ℝ → ℝ} {s x lam' Du b' g' : ℝ}
    (hχ : ContDiff ℝ 2 χ) (hlam : HasDerivAt lamt lam' s) (hu : HasDerivAt ut Du s)
    (hb : HasDerivAt bt b' s) (hg : HasDerivAt gt g' s) :
    HasDerivAt (fun t => χ (lamt t * x) * ut t + bt t * gt t)
      (deriv χ (lamt s * x) * (lam' * x) * ut s + χ (lamt s * x) * Du +
        (b' * gt s + bt s * g')) s :=
  ((HasDerivAt.comp s (cutoff_derivs hχ (lamt s * x)).1 (hlam.mul_const x)).mul hu).add
    (hb.mul hg)

/-! ### The algebra of the localized equation -/

/-- The algebra of the localized equation, fuel component: the time derivative of
`χ_su + bF_{a,u}` computed from the raw equation equals `(𝓛_βU)_u + εU_u + 𝒢_{U,u}`, given the
dilation identity `(𝓛_βF_a)_u = 2aF_{a,u} + 2μf` and the chart relations `A = 1 + 2b`,
`c = 2ab − h_s`. -/
lemma cut_algebra_u {ν a μ c e ε b hs A lam x χ0 χ1 χ2 u ux uxx v f f' f2 f3 w' E X fdot dFa sE
    β : ℝ}
    (hA : A = 1 + 2 * b) (hc : c = 2 * a * b - hs) (hsE : sE * sE = E)
    (hdil : ν * -(2 * f2 + x * f3) - a * x * -(f' + x * f2) + (μ - E) * -(x * f') +
      -(E * f) * (-(x * w') - 2) = 2 * a * -(x * f') + 2 * μ * f) :
    χ1 * (-((a + c) * lam) * x) * u +
        χ0 * (ν * uxx - (a + c) * x * ux + ε * u + e * (f - fdot) + 2 * μ * b * f +
          c * -(x * f') - E * ((f + u) * X - f)) +
        (A * hs * -(x * f') + b * (dFa * (β * e))) =
      (ν * (χ2 * lam * lam * u + χ1 * lam * ux + (χ1 * lam * ux + χ0 * uxx) +
            b * -(2 * f2 + x * f3)) -
          a * x * (χ1 * lam * u + χ0 * ux + b * -(f' + x * f2)) +
          μ * (χ0 * u + b * -(x * f')) -
          E * ((χ0 * u + b * -(x * f')) + f * (χ0 * v + b * (-(x * w') - 2)))) +
        ε * (χ0 * u + b * -(x * f')) +
        (c * -(x * (χ1 * lam * u + χ0 * ux)) +
          -(sE * (χ0 * sE * ((f + u) * X - f - u - f * v))) +
          e * (f - fdot) - μ * (χ0 * u) + b * e * (β * dFa) +
          b * (2 * hs - ε) * -(x * f') +
          (-(ν * (lam ^ 2 * χ2 * u + 2 * lam * χ1 * ux)) -
            (1 - χ0) * (c * -(x * f') + 2 * μ * b * f + e * (f - fdot)))) := by
  subst hA hc
  linear_combination (-b) * hdil + (χ0 * ((f + u) * X - f - u - f * v)) * hsE

/-- The algebra of the localized equation, temperature component. -/
lemma cut_algebra_v {νi a c e ε b hs A lam x χ0 χ1 χ2 u v vx vxx f f' w' w2 w3 E X wdot dFa sE
    β yh : ℝ}
    (hA : A = 1 + 2 * b) (hc : c = 2 * a * b - hs) (hsE : sE * sE = E)
    (hdil : -(2 * w2 + x * w3) - a * x * -(w' + x * w2) + νi * E * -(x * f') +
      νi * (E * f) * (-(x * w') - 2) = 2 * a * (-(x * w') - 2)) :
    χ1 * (-((a + c) * lam) * x) * v +
        χ0 * (vxx - (a + c) * x * vx + ε * v + c * (-(x * w') - 2) + ε * yh - e * wdot +
          νi * (E * ((f + u) * X - f))) +
        (A * hs * (-(x * w') - 2) + b * (dFa * (β * e))) =
      (χ2 * lam * lam * v + χ1 * lam * vx + (χ1 * lam * vx + χ0 * vxx) +
            b * -(2 * w2 + x * w3) -
          a * x * (χ1 * lam * v + χ0 * vx + b * -(w' + x * w2)) +
          νi * E * ((χ0 * u + b * -(x * f')) + f * (χ0 * v + b * (-(x * w') - 2)))) +
        ε * (χ0 * v + b * (-(x * w') - 2)) +
        (c * -(x * (χ1 * lam * v + χ0 * vx)) +
          νi * sE * (χ0 * sE * ((f + u) * X - f - u - f * v)) +
          e * (0 - wdot) + ε * yh + b * e * (β * dFa) +
          b * (2 * hs - ε) * (-(x * w') - 2) +
          (-(lam ^ 2 * χ2 * v + 2 * lam * χ1 * vx) -
            (1 - χ0) * (c * (-(x * w') - 2) + ε * yh - e * wdot))) := by
  subst hA hc
  linear_combination (-b) * hdil - (νi * χ0 * ((f + u) * X - f - u - f * v)) * hsE

/-! ### The cutoff residual and the source -/

/-- The cutoff residual of the localized equation, fuel component:
`𝓘_u = −ν(χ_s″u + 2χ_s′u_x) − (1 − χ_s){cF_{a,u} + 2μbf + e(f − ḟ)}`. -/
noncomputable def cutResUc (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (y : ChartTraj)
    (s x : ℝ) : ℝ :=
  -(ν * ((y.state s).lam ρ ^ 2 * deriv (deriv χ) ((y.state s).lam ρ * x) *
        (y.state s).rawZu ν ρ F x +
      2 * (y.state s).lam ρ * deriv χ ((y.state s).lam ρ * x) *
        deriv ((y.state s).rawZu ν ρ F) x)) -
    (1 - χ ((y.state s).lam ρ * x)) *
      (y.cVel ν s * refFaU ν (y.β s) x +
        2 * refMu ν (y.β s) * (y.state s).b * refF0U ν (y.β s) x +
        (y.state s).speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x))

/-- The cutoff residual of the localized equation, temperature component:
`𝓘_v = −(χ_s″v + 2χ_s′v_x) − (1 − χ_s){cF_{a,v} + εy_h − eẇ₀}`. -/
noncomputable def cutResVc (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (y : ChartTraj)
    (s x : ℝ) : ℝ :=
  -((y.state s).lam ρ ^ 2 * deriv (deriv χ) ((y.state s).lam ρ * x) *
        (y.state s).rawZv ν ρ T x +
      2 * (y.state s).lam ρ * deriv χ ((y.state s).lam ρ * x) *
        deriv ((y.state s).rawZv ν ρ T) x) -
    (1 - χ ((y.state s).lam ρ * x)) *
      (y.cVel ν s * refFaV ν (y.β s) x + (y.state s).eps ν ρ * (y.state s).yh ν x -
        (y.state s).speedE ν ρ * refSdotV ν (y.β s) x)

/-- The source `𝒢_{U,u}` of the localized equation, with the residual `cutResUc`. -/
noncomputable def sourceGUc_u (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj)
    (s x : ℝ) : ℝ :=
  y.cVel ν s * Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x + nonlinExpU ν ρ χ F T (y.state s) x +
    (y.state s).speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) -
    refMu ν (y.β s) * (y.state s).cutVu ν ρ χ F x +
    (y.state s).b * (y.state s).speedE ν ρ * refFaDotU ν (y.β s) x +
    (y.state s).b * (2 * deriv y.h s - (y.state s).eps ν ρ) * refFaU ν (y.β s) x +
    cutResUc ν ρ χ F y s x

/-- The source `𝒢_{U,v}` of the localized equation, with the residual `cutResVc`. -/
noncomputable def sourceGUc_v (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj)
    (s x : ℝ) : ℝ :=
  y.cVel ν s * Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x + nonlinExpV ν ρ χ F T (y.state s) x +
    (y.state s).speedE ν ρ * (refF0V ν (y.β s) x - refSdotV ν (y.β s) x) +
    (y.state s).eps ν ρ * (y.state s).yh ν x +
    (y.state s).b * (y.state s).speedE ν ρ * refFaDotV ν (y.β s) x +
    (y.state s).b * (2 * deriv y.h s - (y.state s).eps ν ρ) * refFaV ν (y.β s) x +
    cutResVc ν ρ χ T y s x

/-- The residual `ChartTraj.cutResU` of the statement layer differs from the residual of the
localized equation by `cxλχ′(λx)u + 2c(1 − χ_s)F_{a,u}`. -/
lemma cutResU_sub (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (y : ChartTraj) (s x : ℝ) :
    y.cutResU ν ρ χ F s x - cutResUc ν ρ χ F y s x =
      y.cVel ν s * x * (y.state s).lam ρ * deriv χ ((y.state s).lam ρ * x) *
          (y.state s).rawZu ν ρ F x +
        2 * y.cVel ν s * (1 - χ ((y.state s).lam ρ * x)) * refFaU ν (y.β s) x := by
  simp only [ChartTraj.cutResU, cutResUc, ChartTraj.aEff]
  ring

/-- The same for the temperature component. -/
lemma cutResV_sub (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (y : ChartTraj) (s x : ℝ) :
    y.cutResV ν ρ χ T s x - cutResVc ν ρ χ T y s x =
      y.cVel ν s * x * (y.state s).lam ρ * deriv χ ((y.state s).lam ρ * x) *
          (y.state s).rawZv ν ρ T x +
        2 * y.cVel ν s * (1 - χ ((y.state s).lam ρ * x)) * refFaV ν (y.β s) x := by
  simp only [ChartTraj.cutResV, cutResVc, ChartTraj.aEff]
  ring

/-- The sources differ exactly by the residuals. -/
lemma sourceGUc_u_eq (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s x : ℝ) :
    sourceGUc_u ν ρ χ F T y s x =
      y.sourceGU_u ν ρ χ F T s x - y.cutResU ν ρ χ F s x + cutResUc ν ρ χ F y s x := by
  simp only [sourceGUc_u, ChartTraj.sourceGU_u]
  ring

lemma sourceGUc_v_eq (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s x : ℝ) :
    sourceGUc_v ν ρ χ F T y s x =
      y.sourceGU_v ν ρ χ F T s x - y.cutResV ν ρ χ T s x + cutResVc ν ρ χ T y s x := by
  simp only [sourceGUc_v, ChartTraj.sourceGU_v]
  ring

/-! ### The localized equation -/

/-- The reaction factor of the raw equations in the form of the statement layer. -/
lemma rawExp_eq_exp_lawQB (ν : ℝ) (ρ : ℕ) (T : ℝ → ℝ → ℝ) (y : ChartTraj) (s x : ℝ) :
    rawExp ρ (chartB ρ (y.β s) (y.K s))
        (refW canonK canonK' ν (y.β s) x - calW (y.β s) - 2 * y.h s)
        ((y.state s).rawZv ν ρ T x) =
      Real.exp ((y.state s).rawZv ν ρ T x +
        lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x)) := by
  have h : (y.state s).yh ν x =
      refW canonK canonK' ν (y.β s) x - calW (y.β s) - 2 * y.h s := by
    show Dyn.profW ν (y.β s) x - (calW (y.β s) + 2 * y.h s) = _
    rw [profW_eq]; ring
  rw [h, exp_lawQB]
  rfl

set_option maxHeartbeats 1600000 in
/-- **Lemma `cutresv6:identity` (the exact localized equation) for the chart of the physical
solution.** In the context `ChartCtx`, for a `C²` cutoff `χ`, at every interior time `s` with
`β(s)` large, `K(s) > 0`, `2𝒲̇ ≤ pB`, and every `x ∈ ℝ`, the augmented field
`U = χ(λx)Z + bF_a` satisfies

`U_s = (𝓛_β + ε)U + cDV + 𝒩_V + e(F₀ − Ṡ) + ε(0, y_h) − μE₁₁V + beḞ_a + b(2h_s − ε)F_a + 𝓘_cut`

with the residual `𝓘_cut = (cutResUc, cutResVc)`. -/
theorem cutresv6_identity_chart {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ {χ : ℝ → ℝ}, ContDiff ℝ 2 χ →
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
      ∀ s ∈ Ioo s₀ s₁, β₁ ≤ y.β s → 0 < y.K s →
      2 * calWdot (y.β s) ≤ pExp ρ * chartB ρ (y.β s) (y.K s) →
      ∀ x : ℝ,
        HasDerivAt (fun t => (y.state t).augUu ν ρ χ F x)
          (linOpPtU ν (y.β s) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T) x +
            (y.state s).eps ν ρ * (y.state s).augUu ν ρ χ F x +
            sourceGUc_u ν ρ χ F T y s x) s ∧
        HasDerivAt (fun t => (y.state t).augUv ν ρ χ T x)
          (linOpPtV ν (y.β s) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T) x +
            (y.state s).eps ν ρ * (y.state s).augUv ν ρ χ T x +
            sourceGUc_v ν ρ χ F T y s x) s := by
  obtain ⟨βr, hβr1, hraw⟩ := raw_equations hρ
  obtain ⟨βp, hprof⟩ := profile_derivs
  obtain ⟨βd, hdiff⟩ := refFa_param_differentiable
  refine ⟨max βr (max βp βd), lt_of_lt_of_le hβr1 (le_max_left _ _),
    fun ν hν χ hχ F₀ T₀ τmax F T y s₀ s₁ hctx s hs hβs hK0 hBW x => ?_⟩
  have hτ0 : 0 < y.τ s := tau_pos hctx s ⟨hs.1, hs.2.le⟩
  have hν0 : 0 < ν := by linarith [hν.1]
  have hβr : βr ≤ y.β s := le_trans (le_max_left _ _) hβs
  have hβp : βp ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβs
  have hβd : βd ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβs
  have hβ1 : 1 < y.β s := lt_of_lt_of_le hβr1 hβr
  -- the raw equations, in the notation of the statement layer
  obtain ⟨⟨ux, uxx, hux, huxx, hus⟩, ⟨vx, vxx, hvx, hvxx, hvs⟩⟩ :=
    hraw ν hν hctx s hs hβr hK0 hτ0 hBW x
  rw [rawExp_eq_exp_lawQB ν ρ T y s x] at hus hvs
  have hyh : refW canonK canonK' ν (y.β s) x - calW (y.β s) - 2 * y.h s =
      (y.state s).yh ν x := by
    show _ = Dyn.profW ν (y.β s) x - (calW (y.β s) + 2 * y.h s)
    rw [profW_eq]; ring
  rw [hyh] at hvs
  -- the chart scalars
  have hdh : HasDerivAt y.h (deriv y.h s) s := (hctx.dh s hs).hasDerivAt
  obtain ⟨-, hlam, -, -⟩ :=
    chart_derivs (ν := ν) hρ y hβ1 hK0 hBW (hctx.dβ s hs) (hctx.dK s hs) hdh
  have hlam' : HasDerivAt (fun t => (y.state t).lam ρ)
      (-((refA ν (y.β s) + y.cVel ν s) * (y.state s).lam ρ)) s := hlam
  have hβt : HasDerivAt y.β (y.β s * (y.state s).speedE ν ρ) s := hctx.dβ s hs
  have hbt : HasDerivAt (fun t => (y.state t).b) (Real.exp (2 * y.h s) * deriv y.h s) s := by
    have h1 : HasDerivAt (fun t => Real.exp (2 * y.h t))
        (Real.exp (2 * y.h s) * (2 * deriv y.h s)) s := (hdh.const_mul 2).exp
    have h2 : HasDerivAt (fun t => (Real.exp (2 * y.h t) - 1) / 2)
        (Real.exp (2 * y.h s) * (2 * deriv y.h s) / 2) s := (h1.sub_const 1).div_const 2
    exact h2.congr_deriv (by ring)
  have hA : Real.exp (2 * y.h s) = 1 + 2 * (y.state s).b := by
    show Real.exp (2 * y.h s) = 1 + 2 * ((Real.exp (2 * y.h s) - 1) / 2)
    ring
  have hc : y.cVel ν s = 2 * refA ν (y.β s) * (y.state s).b - deriv y.h s := rfl
  have hsE : √(profEvalE ν (y.β s) x) * √(profEvalE ν (y.β s) x) = profEvalE ν (y.β s) x :=
    Real.mul_self_sqrt (Real.exp_pos _).le
  -- the dilation column
  obtain ⟨hFaU, hFaU', hFaV, hFaV'⟩ := dilation_column_derivs (hprof (y.β s) hβp ν hν) x
  obtain ⟨hdU, hdV⟩ := hdiff (y.β s) hβd ν hν x
  have hFatU : HasDerivAt (fun t => refFaU ν (y.β t) x)
      (deriv (fun β' => refFaU ν β' x) (y.β s) * (y.β s * (y.state s).speedE ν ρ)) s :=
    HasDerivAt.comp (h₂ := fun β' => refFaU ν β' x) s hdU.hasDerivAt hβt
  have hFatV : HasDerivAt (fun t => refFaV ν (y.β t) x)
      (deriv (fun β' => refFaV ν β' x) (y.β s) * (y.β s * (y.state s).speedE ν ρ)) s :=
    HasDerivAt.comp (h₂ := fun β' => refFaV ν β' x) s hdV.hasDerivAt hβt
  constructor
  · -- the fuel component
    obtain ⟨hd1u, hd1V, hd1U, hd2U⟩ := aug_space_derivs (lam := (y.state s).lam ρ)
      (b := (y.state s).b) hχ hux huxx hFaU hFaU'
    have hd1u' : deriv ((y.state s).rawZu ν ρ F) x = ux x := hd1u
    have hd1V' : deriv ((y.state s).cutVu ν ρ χ F) x = _ := hd1V
    have hd1U' : deriv ((y.state s).augUu ν ρ χ F) x = _ := hd1U
    have hd2U' : deriv (deriv ((y.state s).augUu ν ρ χ F)) x = _ := hd2U
    have hUt : HasDerivAt (fun t => (y.state t).augUu ν ρ χ F x) _ s :=
      aug_time_deriv (χ := χ) (lamt := fun t => (y.state t).lam ρ)
        (ut := fun t => (y.state t).rawZu ν ρ F x) (bt := fun t => (y.state t).b)
        (gt := fun t => refFaU ν (y.β t) x) (x := x) hχ hlam' hus hbt hFatU
    refine hUt.congr_deriv ?_
    simp only [linOpPtU, sourceGUc_u, cutResUc, Dyn.dilOp]
    rw [hd2U', hd1U', hd1V', hd1u']
    exact cut_algebra_u hA hc hsE
      (SteadyProfile.dilation_u (a := refA ν (y.β s)) (μ := refMu ν (y.β s))
        (f := Dyn.profF ν (y.β s)) (f' := Dyn.profF' ν (y.β s)) (w := Dyn.profW ν (y.β s))
        (w' := Dyn.profW' ν (y.β s)) hν0.ne' x)
  · -- the temperature component
    obtain ⟨hd1v, hd1V, hd1U, hd2U⟩ := aug_space_derivs (lam := (y.state s).lam ρ)
      (b := (y.state s).b) hχ hvx hvxx hFaV hFaV'
    have hd1v' : deriv ((y.state s).rawZv ν ρ T) x = vx x := hd1v
    have hd1V' : deriv ((y.state s).cutVv ν ρ χ T) x = _ := hd1V
    have hd1U' : deriv ((y.state s).augUv ν ρ χ T) x = _ := hd1U
    have hd2U' : deriv (deriv ((y.state s).augUv ν ρ χ T)) x = _ := hd2U
    have hUt : HasDerivAt (fun t => (y.state t).augUv ν ρ χ T x) _ s :=
      aug_time_deriv (χ := χ) (lamt := fun t => (y.state t).lam ρ)
        (ut := fun t => (y.state t).rawZv ν ρ T x) (bt := fun t => (y.state t).b)
        (gt := fun t => refFaV ν (y.β t) x) (x := x) hχ hlam' hvs hbt hFatV
    refine hUt.congr_deriv ?_
    simp only [linOpPtV, sourceGUc_v, cutResVc, Dyn.dilOp]
    rw [hd2U', hd1U', hd1V', hd1v']
    exact cut_algebra_v hA hc hsE
      (SteadyProfile.dilation_v (a := refA ν (y.β s))
        (f := Dyn.profF ν (y.β s)) (f' := Dyn.profF' ν (y.β s)) (w := Dyn.profW ν (y.β s))
        (w' := Dyn.profW' ν (y.β s)) hν0.ne' x)

/-- **The regularity behind the localized equation**: in the situation of
`cutresv6_identity_chart`, every derivative occurring in the equation is a genuine derivative.
The raw fields `Z`, the cut fields `V` are differentiable in `x` at `x`; the augmented field `U`
is differentiable near `x` and `∂_xU` is differentiable at `x`; `F_a`, `f` and `w₀` are
differentiable in the parameter at `β(s)`. -/
theorem cutresv6_identity_regular {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ {χ : ℝ → ℝ}, ContDiff ℝ 2 χ →
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
      ∀ s ∈ Ioo s₀ s₁, β₁ ≤ y.β s → 0 < y.K s →
      2 * calWdot (y.β s) ≤ pExp ρ * chartB ρ (y.β s) (y.K s) →
      ∀ x : ℝ,
        (DifferentiableAt ℝ ((y.state s).rawZu ν ρ F) x ∧
          DifferentiableAt ℝ ((y.state s).rawZv ν ρ T) x) ∧
        (DifferentiableAt ℝ ((y.state s).cutVu ν ρ χ F) x ∧
          DifferentiableAt ℝ ((y.state s).cutVv ν ρ χ T) x) ∧
        ((∀ᶠ z in 𝓝 x, DifferentiableAt ℝ ((y.state s).augUu ν ρ χ F) z) ∧
          DifferentiableAt ℝ (deriv ((y.state s).augUu ν ρ χ F)) x) ∧
        ((∀ᶠ z in 𝓝 x, DifferentiableAt ℝ ((y.state s).augUv ν ρ χ T) z) ∧
          DifferentiableAt ℝ (deriv ((y.state s).augUv ν ρ χ T)) x) ∧
        (DifferentiableAt ℝ (fun β' => refFaU ν β' x) (y.β s) ∧
          DifferentiableAt ℝ (fun β' => refFaV ν β' x) (y.β s)) ∧
        (DifferentiableAt ℝ (fun β' => Dyn.profF ν β' x) (y.β s) ∧
          DifferentiableAt ℝ (fun β' => Dyn.profW ν β' x) (y.β s)) := by
  obtain ⟨βr, hβr1, hraw⟩ := raw_equations hρ
  obtain ⟨βp, hprof⟩ := profile_derivs
  obtain ⟨βd, hdiff⟩ := refFa_param_differentiable
  obtain ⟨βf, -, hfv⟩ := fuel_value_param canonColdFamily
  obtain ⟨βw, -, hwv⟩ := thermal_value_param canonColdFamily
  refine ⟨max (max βr βp) (max βd (max βf βw)),
    lt_of_lt_of_le hβr1 (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun ν hν χ hχ F₀ T₀ τmax F T y s₀ s₁ hctx s hs hβs hK0 hBW x => ?_⟩
  have hτ0 : 0 < y.τ s := tau_pos hctx s ⟨hs.1, hs.2.le⟩
  have hβr : βr ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβs
  have hβp : βp ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβs
  have hβd : βd ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβs
  have hβf : βf ≤ y.β s :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hβs
  have hβw : βw ≤ y.β s :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hβs
  obtain ⟨⟨ux, uxx, hux, huxx, -⟩, ⟨vx, vxx, hvx, hvxx, -⟩⟩ :=
    hraw ν hν hctx s hs hβr hK0 hτ0 hBW x
  obtain ⟨hFaU, hFaU', hFaV, hFaV'⟩ := dilation_column_derivs (hprof (y.β s) hβp ν hν) x
  obtain ⟨u1, u2, u3, u4⟩ := aug_space_core (lam := (y.state s).lam ρ) (b := (y.state s).b)
    hχ hux huxx hFaU hFaU'
  obtain ⟨v1, v2, v3, v4⟩ := aug_space_core (lam := (y.state s).lam ρ) (b := (y.state s).b)
    hχ hvx hvxx hFaV hFaV'
  refine ⟨⟨u1.differentiableAt, v1.differentiableAt⟩,
    ⟨u2.differentiableAt, v2.differentiableAt⟩,
    ⟨u3.mono fun z hz => hz.differentiableAt, u4.differentiableAt⟩,
    ⟨v3.mono fun z hz => hz.differentiableAt, v4.differentiableAt⟩,
    hdiff (y.β s) hβd ν hν x, ?_, ?_⟩
  · exact (hfv (y.β s) hβf ν hν |x| (abs_nonneg x)).differentiableAt
  · exact (hwv (y.β s) hβw ν hν |x| (abs_nonneg x)).differentiableAt

/-! ### The localized equation in the form of the paper -/

/-- `𝒩_exp(Y)_u = −E{f(e^{Y_v} − 1 − Y_v) + Y_u(e^{Y_v} − 1)}`, pointwise. -/
noncomputable def nexpU (ν β : ℝ) (Yu Yv : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(profEvalE ν β x * (Dyn.profF ν β x * (Real.exp (Yv x) - 1 - Yv x) +
    Yu x * (Real.exp (Yv x) - 1)))

/-- `𝒩_exp(Y)_v = L E{f(e^{Y_v} − 1 − Y_v) + Y_u(e^{Y_v} − 1)}`, `L = ν⁻¹`. -/
noncomputable def nexpV (ν β : ℝ) (Yu Yv : ℝ → ℝ) (x : ℝ) : ℝ :=
  ν⁻¹ * (profEvalE ν β x * (Dyn.profF ν β x * (Real.exp (Yv x) - 1 - Yv x) +
    Yu x * (Real.exp (Yv x) - 1)))

/-- `𝓛_h(Y)_u = −E(f + Y_u)e^{Y_v}{e^{Q_B(y_h + Y_v)} − 1}` at the chart state `y(s)`. -/
noncomputable def lawLhU (ν : ℝ) (ρ : ℕ) (y : ChartTraj) (s : ℝ) (Yu Yv : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(profEvalE ν (y.β s) x * (Dyn.profF ν (y.β s) x + Yu x) * Real.exp (Yv x) *
    (Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + Yv x)) - 1))

/-- `𝓛_h(Y)_v = L E(f + Y_u)e^{Y_v}{e^{Q_B(y_h + Y_v)} − 1}`. -/
noncomputable def lawLhV (ν : ℝ) (ρ : ℕ) (y : ChartTraj) (s : ℝ) (Yu Yv : ℝ → ℝ) (x : ℝ) : ℝ :=
  ν⁻¹ * (profEvalE ν (y.β s) x * (Dyn.profF ν (y.β s) x + Yu x) * Real.exp (Yv x) *
    (Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + Yv x)) - 1))

/-- `R_geo = eF₀ + ε(0, w₀ − 𝒲) − eṠ`, fuel component. -/
noncomputable def rGeoU (ν : ℝ) (ρ : ℕ) (y : ChartTraj) (s x : ℝ) : ℝ :=
  (y.state s).speedE ν ρ * refF0U ν (y.β s) x - (y.state s).speedE ν ρ * refSdotU ν (y.β s) x

/-- `R_geo = eF₀ + ε(0, w₀ − 𝒲) − eṠ`, temperature component. -/
noncomputable def rGeoV (ν : ℝ) (ρ : ℕ) (y : ChartTraj) (s x : ℝ) : ℝ :=
  (y.state s).speedE ν ρ * refF0V ν (y.β s) x +
    (y.state s).eps ν ρ * (Dyn.profW ν (y.β s) x - calW (y.β s)) -
    (y.state s).speedE ν ρ * refSdotV ν (y.β s) x

/-- The full residual `(cutresv6:residual)` of the paper, fuel component:
`𝓘_cut = −d(χ_s″Z + 2χ_s′Z_x) + χ_s𝒩_exp(Z) − 𝒩_exp(V) + χ_s{𝓛_h(Z) − 𝓛_h(V)}
  − (1 − χ_s){cF_a + 2μbF₀ + R_geo − 2εhJ_T}`. -/
noncomputable def cutResPaperU (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj)
    (s x : ℝ) : ℝ :=
  -(ν * ((y.state s).lam ρ ^ 2 * deriv (deriv χ) ((y.state s).lam ρ * x) *
        (y.state s).rawZu ν ρ F x +
      2 * (y.state s).lam ρ * deriv χ ((y.state s).lam ρ * x) *
        deriv ((y.state s).rawZu ν ρ F) x)) +
    (χ ((y.state s).lam ρ * x) *
        nexpU ν (y.β s) ((y.state s).rawZu ν ρ F) ((y.state s).rawZv ν ρ T) x -
      nexpU ν (y.β s) ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) x) +
    χ ((y.state s).lam ρ * x) *
      (lawLhU ν ρ y s ((y.state s).rawZu ν ρ F) ((y.state s).rawZv ν ρ T) x -
        lawLhU ν ρ y s ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) x) -
    (1 - χ ((y.state s).lam ρ * x)) *
      (y.cVel ν s * refFaU ν (y.β s) x +
        2 * refMu ν (y.β s) * (y.state s).b * refF0U ν (y.β s) x + rGeoU ν ρ y s x)

/-- The full residual `(cutresv6:residual)` of the paper, temperature component. -/
noncomputable def cutResPaperV (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj)
    (s x : ℝ) : ℝ :=
  -((y.state s).lam ρ ^ 2 * deriv (deriv χ) ((y.state s).lam ρ * x) *
        (y.state s).rawZv ν ρ T x +
      2 * (y.state s).lam ρ * deriv χ ((y.state s).lam ρ * x) *
        deriv ((y.state s).rawZv ν ρ T) x) +
    (χ ((y.state s).lam ρ * x) *
        nexpV ν (y.β s) ((y.state s).rawZu ν ρ F) ((y.state s).rawZv ν ρ T) x -
      nexpV ν (y.β s) ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) x) +
    χ ((y.state s).lam ρ * x) *
      (lawLhV ν ρ y s ((y.state s).rawZu ν ρ F) ((y.state s).rawZv ν ρ T) x -
        lawLhV ν ρ y s ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) x) -
    (1 - χ ((y.state s).lam ρ * x)) *
      (y.cVel ν s * refFaV ν (y.β s) x + rGeoV ν ρ y s x - 2 * (y.state s).eps ν ρ * y.h s)

lemma nonlin_split_u {sE E χ0 f u v eQ ev : ℝ} (hsE : sE * sE = E) :
    -(sE * (χ0 * sE * ((f + u) * (ev * eQ) - f - u - f * v))) =
      χ0 * (-(E * (f * (ev - 1 - v) + u * (ev - 1))) + -(E * (f + u) * ev * (eQ - 1))) := by
  subst hsE; ring

lemma nonlin_split_v {νi sE E χ0 f u v eQ ev : ℝ} (hsE : sE * sE = E) :
    νi * sE * (χ0 * sE * ((f + u) * (ev * eQ) - f - u - f * v)) =
      χ0 * (νi * (E * (f * (ev - 1 - v) + u * (ev - 1))) +
        νi * (E * (f + u) * ev * (eQ - 1))) := by
  subst hsE; ring

/-- The nonlinearity of the source is `χ_s{𝒩_exp(Z) + 𝓛_h(Z)}`, fuel component. -/
lemma nonlinExpU_eq (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s x : ℝ) :
    nonlinExpU ν ρ χ F T (y.state s) x =
      χ ((y.state s).lam ρ * x) *
        (nexpU ν (y.β s) ((y.state s).rawZu ν ρ F) ((y.state s).rawZv ν ρ T) x +
          lawLhU ν ρ y s ((y.state s).rawZu ν ρ F) ((y.state s).rawZv ν ρ T) x) := by
  have hsE : √(profEvalE ν (y.β s) x) * √(profEvalE ν (y.β s) x) = profEvalE ν (y.β s) x :=
    Real.mul_self_sqrt (Real.exp_pos _).le
  have h := nonlin_split_u (χ0 := χ ((y.state s).lam ρ * x)) (f := Dyn.profF ν (y.β s) x)
    (u := (y.state s).rawZu ν ρ F x) (v := (y.state s).rawZv ν ρ T x)
    (eQ := Real.exp (lawQB ρ ((y.state s).B ρ)
      ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x)))
    (ev := Real.exp ((y.state s).rawZv ν ρ T x)) hsE
  rw [← Real.exp_add] at h
  exact h

/-- The nonlinearity of the source is `χ_s{𝒩_exp(Z) + 𝓛_h(Z)}`, temperature component. -/
lemma nonlinExpV_eq (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (s x : ℝ) :
    nonlinExpV ν ρ χ F T (y.state s) x =
      χ ((y.state s).lam ρ * x) *
        (nexpV ν (y.β s) ((y.state s).rawZu ν ρ F) ((y.state s).rawZv ν ρ T) x +
          lawLhV ν ρ y s ((y.state s).rawZu ν ρ F) ((y.state s).rawZv ν ρ T) x) := by
  have hsE : √(profEvalE ν (y.β s) x) * √(profEvalE ν (y.β s) x) = profEvalE ν (y.β s) x :=
    Real.mul_self_sqrt (Real.exp_pos _).le
  have h := nonlin_split_v (νi := ν⁻¹) (χ0 := χ ((y.state s).lam ρ * x))
    (f := Dyn.profF ν (y.β s) x)
    (u := (y.state s).rawZu ν ρ F x) (v := (y.state s).rawZv ν ρ T x)
    (eQ := Real.exp (lawQB ρ ((y.state s).B ρ)
      ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x)))
    (ev := Real.exp ((y.state s).rawZv ν ρ T x)) hsE
  rw [← Real.exp_add] at h
  exact h

lemma yh_eq (ν : ℝ) (y : ChartTraj) (s x : ℝ) :
    (y.state s).yh ν x = Dyn.profW ν (y.β s) x - calW (y.β s) - 2 * y.h s := by
  show Dyn.profW ν (y.β s) x - (calW (y.β s) + 2 * y.h s) = _
  ring

/-- **Lemma `cutresv6:identity`, equations `(cutresv6:evolution)` and `(cutresv6:residual)`, for
the chart of the physical solution.** In the context `ChartCtx`, for a `C²` cutoff `χ`, at every
interior time `s` with `β(s)` large, `K(s) > 0`, `2𝒲̇ ≤ pB`, and every `x ∈ ℝ`:

`U_s = (𝓛_β + εI)U + cDV + 𝒩_exp(V) + χ_s𝓛_h(V) + R_geo − μE₁₁V + beḞ_a + b(2h_s − ε)F_a
  − 2εhJ_T + 𝓘_cut`,

`𝓘_cut = −d(χ_s″Z + 2χ_s′Z_x) + χ_s𝒩_exp(Z) − 𝒩_exp(V) + χ_s{𝓛_h(Z) − 𝓛_h(V)}
  − (1 − χ_s){cF_a + 2μbF₀ + R_geo − 2εhJ_T}`. -/
theorem cutresv6_identity_paper {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ {χ : ℝ → ℝ}, ContDiff ℝ 2 χ →
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
      ∀ s ∈ Ioo s₀ s₁, β₁ ≤ y.β s → 0 < y.K s →
      2 * calWdot (y.β s) ≤ pExp ρ * chartB ρ (y.β s) (y.K s) →
      ∀ x : ℝ,
        HasDerivAt (fun t => (y.state t).augUu ν ρ χ F x)
          (linOpPtU ν (y.β s) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T) x +
            (y.state s).eps ν ρ * (y.state s).augUu ν ρ χ F x +
            y.cVel ν s * Dyn.dilOp ((y.state s).cutVu ν ρ χ F) x +
            nexpU ν (y.β s) ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) x +
            χ ((y.state s).lam ρ * x) *
              lawLhU ν ρ y s ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) x +
            rGeoU ν ρ y s x - refMu ν (y.β s) * (y.state s).cutVu ν ρ χ F x +
            (y.state s).b * (y.state s).speedE ν ρ * refFaDotU ν (y.β s) x +
            (y.state s).b * (2 * deriv y.h s - (y.state s).eps ν ρ) * refFaU ν (y.β s) x +
            cutResPaperU ν ρ χ F T y s x) s ∧
        HasDerivAt (fun t => (y.state t).augUv ν ρ χ T x)
          (linOpPtV ν (y.β s) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T) x +
            (y.state s).eps ν ρ * (y.state s).augUv ν ρ χ T x +
            y.cVel ν s * Dyn.dilOp ((y.state s).cutVv ν ρ χ T) x +
            nexpV ν (y.β s) ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) x +
            χ ((y.state s).lam ρ * x) *
              lawLhV ν ρ y s ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) x +
            rGeoV ν ρ y s x +
            (y.state s).b * (y.state s).speedE ν ρ * refFaDotV ν (y.β s) x +
            (y.state s).b * (2 * deriv y.h s - (y.state s).eps ν ρ) * refFaV ν (y.β s) x -
            2 * (y.state s).eps ν ρ * y.h s +
            cutResPaperV ν ρ χ F T y s x) s := by
  obtain ⟨β₁, hβ₁, h⟩ := cutresv6_identity_chart hρ
  refine ⟨β₁, hβ₁, fun ν hν χ hχ F₀ T₀ τmax F T y s₀ s₁ hctx s hs hβ hK hB x => ?_⟩
  obtain ⟨hU, hV⟩ := h ν hν hχ hctx s hs hβ hK hB x
  constructor
  · refine hU.congr_deriv ?_
    simp only [sourceGUc_u, cutResUc, cutResPaperU, rGeoU]
    rw [nonlinExpU_eq]
    ring
  · refine hV.congr_deriv ?_
    simp only [sourceGUc_v, cutResVc, cutResPaperV, rGeoV, refF0V]
    rw [nonlinExpV_eq, yh_eq]
    ring

end ThermoBlowup.DynCold
