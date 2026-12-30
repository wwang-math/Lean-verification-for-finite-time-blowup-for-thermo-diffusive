import ThermoBlowup.ChartRows
import ThermoBlowup.ChartEvol
import ThermoBlowup.ModesFrozen

/-!
# Derivatives of the chart functionals

* `PFlow`: the properties of a parametric physical flow that are used on the chart (from `IsParamPhysicalFlow`);
* `aug_vec`: the derivative of the field `U` along the chart vector field is `(𝓛_β + ε)U + 𝒢`, as an identity in `X²_β`;
* `mode_dir`: `Dq_i(Φ, η) = (λ_i + ε)q_i + ψ_i(𝒢) + eψ̇_i(U)`;
* `mode_phase`: `∂_hq_i = ψ_i(−DV + (1 − χ)F_a + 2bF_a)`.
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.ChartC1

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.Exact

/-- A parametric physical flow on `0 ≤ τ < τ_max(θ)`: `C¹` after reflection at `τ = 0`, smooth and even in `X`, with the
equations up to `τ = 0`. -/
structure PFlow (ν : ℝ) (ρ : ℕ) {Θ : Type} [TopologicalSpace Θ] (τmax : Θ → EReal) (F T : Θ → ℝ → ℝ → ℝ) : Prop where
  hF : FlowC1 τmax (fun θ => reflT (F θ)) (fun θ τ X => dTimeOn (F θ) |τ| X) (fun θ τ X => reflT (dSpace (F θ)) τ X)
  hT : FlowC1 τmax (fun θ => reflT (T θ)) (fun θ τ X => dTimeOn (T θ) |τ| X) (fun θ τ X => reflT (dSpace (T θ)) τ X)
  smF : ∀ θ (τ : ℝ), 0 ≤ τ → (τ : EReal) < τmax θ → ContDiff ℝ 2 (F θ τ)
  smT : ∀ θ (τ : ℝ), 0 ≤ τ → (τ : EReal) < τmax θ → ContDiff ℝ 2 (T θ τ)
  evF : ∀ θ (τ : ℝ), 0 ≤ τ → (τ : EReal) < τmax θ → ∀ X, F θ τ (-X) = F θ τ X
  evT : ∀ θ (τ : ℝ), 0 ≤ τ → (τ : EReal) < τmax θ → ∀ X, T θ τ (-X) = T θ τ X
  pde : ∀ θ (τ : ℝ), 0 ≤ τ → (τ : EReal) < τmax θ → ∀ X,
    dTimeOn (F θ) τ X = ν * dSpace2 (F θ) τ X - F θ τ X * expPow ρ (T θ τ X) ∧
      dTimeOn (T θ) τ X = dSpace2 (T θ) τ X + F θ τ X * expPow ρ (T θ τ X)

open scoped ContDiff in
/-- The parametric physical flow of Lemma `rc9:physical`. -/
theorem pflow_of {ν : ℝ} {ρ : ℕ} {F₀ T₀ : (Fin 4 → ℝ) → ℝ → ℝ} {τmax : (Fin 4 → ℝ) → EReal}
    {F T : (Fin 4 → ℝ) → ℝ → ℝ → ℝ} (h : IsParamPhysicalFlow ν ρ F₀ T₀ τmax F T) :
    PFlow ν ρ (Θ := {θ : Fin 4 → ℝ // θ ∈ cube 4}) (fun θ => τmax θ) (fun θ => F θ) (fun θ => T θ) := by
  obtain ⟨h1, -, c0F, c0T, c1F, c1T, -, -, ctF, ctT⟩ := h
  have sm : ∀ {G : ℝ → ℝ → ℝ} {Tm : EReal},
      ContDiffOn ℝ ∞ (Function.uncurry G) {p : ℝ × ℝ | 0 ≤ p.1 ∧ (p.1 : EReal) < Tm} →
      ∀ τ : ℝ, 0 ≤ τ → (τ : EReal) < Tm → ContDiff ℝ 2 (G τ) := by
    intro G Tm hG τ h1 h2
    have h3 : ContDiffOn ℝ ∞ (fun X : ℝ => Function.uncurry G (τ, X)) univ :=
      hG.comp (contDiff_prodMk_right τ).contDiffOn fun X _ => ⟨h1, h2⟩
    exact_mod_cast contDiff_infty.mp (contDiffOn_univ.mp h3) 2
  exact ⟨flowC1_refl (fun θ hθ => (h1 θ hθ).2.2.2.1) c0F c1F ctF, flowC1_refl (fun θ hθ => (h1 θ hθ).2.2.2.2.1) c0T c1T ctT,
    fun θ => sm (h1 θ θ.2).2.2.2.1, fun θ => sm (h1 θ θ.2).2.2.2.2.1,
    fun θ τ a b X => ((h1 θ θ.2).2.2.2.2.2.2.2.2.1 τ a b X).1,
    fun θ τ a b X => ((h1 θ θ.2).2.2.2.2.2.2.2.2.1 τ a b X).2.1,
    fun θ τ a b X => (h1 θ θ.2).2.2.2.2.2.2.1 τ a b X⟩

/-! ### The direction of the chart vector field -/

/-- The direction `(Φ_β, Φ_K, κ, Φ_τ; η)` at a chart state. -/
noncomputable def dirV (ν : ℝ) (ρ : ℕ) (z : ChartState) (η κ : ℝ) : PV :=
  ((z.phiBeta ν ρ, z.phiK ν, κ, z.phiTau ρ), η)

lemma st_line (ν : ℝ) (ρ : ℕ) (p : PV) (η κ t : ℝ) : st (p + t • dirV ν ρ (st p) η κ) =
    (lineT (st p) ((st p).phiBeta ν ρ) ((st p).phiK ν) η κ ((st p).phiTau ρ)).state t := rfl

/-- The fields `U` at a chart state are classical Neumann functions. -/
theorem state_classical : ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ →
    ∀ {ρ : ℕ} {F T : ℝ → ℝ → ℝ} (z : ChartState), β₁ ≤ z.β → ContDiff ℝ 2 (F z.τ) → ContDiff ℝ 2 (T z.τ) →
      (∀ X, F z.τ (-X) = F z.τ X) → (∀ X, T z.τ (-X) = T z.τ X) →
      ((∃ u₁ u₂, ClassicalNeumann (z.cutVu ν ρ χ F) u₁ u₂) ∧ ∃ v₁ v₂, ClassicalNeumann (z.cutVv ν ρ χ T) v₁ v₂) ∧
      (∃ u₁ u₂, ClassicalNeumann (z.augUu ν ρ χ F) u₁ u₂) ∧ ∃ v₁ v₂, ClassicalNeumann (z.augUv ν ρ χ T) v₁ v₂ := by
  obtain ⟨β₁, h1⟩ := prof_contDiff
  obtain ⟨β₂, h2⟩ := refFa_classical
  refine ⟨max β₁ β₂, fun ν hν R χ hχ ρ F T z hβ hF hT eF eT => ?_⟩
  obtain ⟨cf, cw⟩ := h1 z.β ((le_max_left _ _).trans hβ) ν hν
  have hl0 : 0 < z.lam ρ := Real.exp_pos _
  have cχ : ContDiff ℝ 2 χ := by exact_mod_cast contDiff_infty.mp hχ.1 2
  have cl : ContDiff ℝ 2 (fun x : ℝ => z.lam ρ * x) := contDiff_const.mul contDiff_id
  have cF := hF.comp cl
  have cT := hT.comp cl
  have ef : ∀ x, Dyn.profF ν z.β (-x) = Dyn.profF ν z.β x := fun x => by unfold Dyn.profF; rw [abs_neg]
  have ew : ∀ x, Dyn.profW ν z.β (-x) = Dyn.profW ν z.β x := fun x => by unfold Dyn.profW; rw [abs_neg]
  have hfar : ∀ x, 2 * |R| / z.lam ρ < x → χ (z.lam ρ * x) = 0 := by
    intro x hx
    rw [div_lt_iff₀ hl0] at hx
    exact (cutoff_far hχ (by linarith)).1
  have c1 : ClassicalNeumann (z.cutVu ν ρ χ F) (deriv (z.cutVu ν ρ χ F)) (deriv (deriv (z.cutVu ν ρ χ F))) := by
    refine classicalNeumann_of_even (X₀ := 2 * |R| / z.lam ρ) ?_ (fun x => ?_) fun x hx => ?_
    · exact (cχ.comp cl).mul ((contDiff_const.mul cF).sub cf)
    · show χ (z.lam ρ * -x) * (z.q * ν * F z.τ (z.lam ρ * -x) - Dyn.profF ν z.β (-x)) =
        χ (z.lam ρ * x) * (z.q * ν * F z.τ (z.lam ρ * x) - Dyn.profF ν z.β x)
      rw [mul_neg, hχ.2.1, eF, ef]
    · show χ (z.lam ρ * x) * _ = 0
      rw [hfar x hx, zero_mul]
  have c2 : ClassicalNeumann (z.cutVv ν ρ χ T) (deriv (z.cutVv ν ρ χ T)) (deriv (deriv (z.cutVv ν ρ χ T))) := by
    refine classicalNeumann_of_even (X₀ := 2 * |R| / z.lam ρ) ?_ (fun x => ?_) fun x hx => ?_
    · exact (cχ.comp cl).mul (((contDiff_const.mul (cT.sub contDiff_const)).sub cw).add contDiff_const)
    · show χ (z.lam ρ * -x) * (z.q * (T z.τ (z.lam ρ * -x) - z.Theta ρ) - Dyn.profW ν z.β (-x) + z.Wh) =
          χ (z.lam ρ * x) * (z.q * (T z.τ (z.lam ρ * x) - z.Theta ρ) - Dyn.profW ν z.β x + z.Wh)
      rw [mul_neg, hχ.2.1, eT, ew]
    · show χ (z.lam ρ * x) * _ = 0
      rw [hfar x hx, zero_mul]
  obtain ⟨⟨u₁, u₂, d1⟩, v₁, v₂, d2⟩ := h2 z.β ((le_max_right _ _).trans hβ) ν hν
  exact ⟨⟨⟨_, _, c1⟩, _, _, c2⟩, ⟨_, _, ClassicalNeumann.add_mul c1 d1 z.b⟩, _, _, ClassicalNeumann.add_mul c2 d2 z.b⟩

/-- Two pairs that agree on `(0, ∞)` have the same class. -/
lemma toX2_congr_pos {b : ℝ} {u v u' v' : ℝ → ℝ} (h1 : ∀ x, 0 < x → u x = u' x) (h2 : ∀ x, 0 < x → v x = v' x) :
    toX2 b u v = toX2 b u' v' :=
  Prod.ext (toLpOU_eq_of_pos fun x hx => by rw [h1 x hx]) (toLpOU_eq_of_pos fun x hx => by rw [h2 x hx])

set_option maxHeartbeats 1000000 in
/-- **The field along the chart vector field**: with the source `𝒢 = (srcU, srcV)`, `DU(Φ, η) = (𝓛_β + ε)U + 𝒢` in `X²_β`. -/
theorem aug_vec {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {Θ : Type} [TopologicalSpace Θ] {τmax : Θ → EReal} {F T : Θ → ℝ → ℝ → ℝ},
      PFlow ν ρ τmax F T → ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ →
      ∀ {Uu Uv : Θ → PV → ℝ → PV →L[ℝ] ℝ} {Ω : Set (Θ × PV)}, Ω ⊆ chartDom β₁ τmax →
      XC1 Ω (fun θ p x => (st p).augUu ν ρ χ (reflT (F θ)) x) Uu →
      LocPoly Ω (fun θ p x => (st p).augUu ν ρ χ (reflT (F θ)) x) Uu →
      XC1 Ω (fun θ p x => (st p).augUv ν ρ χ (reflT (T θ)) x) Uv →
      LocPoly Ω (fun θ p x => (st p).augUv ν ρ χ (reflT (T θ)) x) Uv →
      ∀ q ∈ Ω, 0 ≤ q.2.1.2.2.2 → 2 * calWdot q.2.1.1 ≤ pExp ρ * chartB ρ q.2.1.1 q.2.1.2.1 → ∀ η κ : ℝ,
      ∀ D : ProfileCoupledData ν q.2.1.1 (refA ν q.2.1.1),
        MemLp (fun x => ((srcU ν ρ χ (F q.1) (T q.1) (st q.2) η x : ℝ) : ℂ)) 2 (ouMeasure (refA ν q.2.1.1)) ∧
        MemLp (fun x => ((srcV ν ρ χ (F q.1) (T q.1) (st q.2) η x : ℝ) : ℂ)) 2 (ouMeasure (refA ν q.2.1.1)) ∧
        ∃ hm : toX2 (refA ν q.2.1.1) ((st q.2).augUu ν ρ χ (F q.1)) ((st q.2).augUv ν ρ χ (T q.1)) ∈
            (ouDomain D.ha).prod (ouDomain D.ha),
          toX2 (refA ν q.2.1.1) (fun x => Uu q.1 q.2 x (dirV ν ρ (st q.2) η κ))
              (fun x => Uv q.1 q.2 x (dirV ν ρ (st q.2) η κ)) =
            D.linOp ⟨_, hm⟩ + (((st q.2).eps ν ρ : ℝ) : ℂ) •
                toX2 (refA ν q.2.1.1) ((st q.2).augUu ν ρ χ (F q.1)) ((st q.2).augUv ν ρ χ (T q.1)) +
              toX2 (refA ν q.2.1.1) (srcU ν ρ χ (F q.1) (T q.1) (st q.2) η) (srcV ν ρ χ (F q.1) (T q.1) (st q.2) η) := by
  obtain ⟨β₁, hβ₁, h1⟩ := aug_dir hρ
  obtain ⟨β₂, h2⟩ := state_classical
  refine ⟨max β₁ β₂, lt_of_lt_of_le hβ₁ (le_max_left _ _), ?_⟩
  intro Θ _ τmax F T hP R χ hχ Uu Uv Ω hΩ jU lU jV lV q hq hτ hBW η κ D
  obtain ⟨b1, b2, b3⟩ := hΩ hq
  have hb₁ : β₁ ≤ q.2.1.1 := (le_max_left _ _).trans b1.le
  have hb₂ : β₂ ≤ q.2.1.1 := (le_max_right _ _).trans b1.le
  have ha := D.ha
  have hτ' : ((q.2.1.2.2.2 : ℝ) : EReal) < τmax q.1 := by rwa [abs_of_nonneg hτ] at b3
  have cχ : ContDiff ℝ 2 χ := by exact_mod_cast contDiff_infty.mp hχ.1 2
  obtain ⟨z, hz⟩ : ∃ z, z = st q.2 := ⟨_, rfl⟩
  have zβ : z.β = q.2.1.1 := by rw [hz]; rfl
  have zK : z.K = q.2.1.2.1 := by rw [hz]; rfl
  have zτ : z.τ = q.2.1.2.2.2 := by rw [hz]; rfl
  rw [← hz]
  -- the reflected flow agrees with the flow at `τ ≥ 0`
  have rF : reflT (F q.1) z.τ = F q.1 z.τ := funext fun X => reflT_of_nonneg (by rw [zτ]; exact hτ) X
  have rT : reflT (T q.1) z.τ = T q.1 z.τ := funext fun X => reflT_of_nonneg (by rw [zτ]; exact hτ) X
  have eUu : z.augUu ν ρ χ (reflT (F q.1)) = z.augUu ν ρ χ (F q.1) := by
    funext x; unfold ChartState.augUu ChartState.cutVu ChartState.rawZu; rw [rF]
  have eUv : z.augUv ν ρ χ (reflT (T q.1)) = z.augUv ν ρ χ (T q.1) := by
    funext x; unfold ChartState.augUv ChartState.cutVv ChartState.rawZv; rw [rT]
  have eRu : z.rawZu ν ρ (reflT (F q.1)) = z.rawZu ν ρ (F q.1) := by
    funext x; unfold ChartState.rawZu; rw [rF]
  have eRv : z.rawZv ν ρ (reflT (T q.1)) = z.rawZv ν ρ (T q.1) := by
    funext x; unfold ChartState.rawZv; rw [rT]
  have eVu : z.cutVu ν ρ χ (reflT (F q.1)) = z.cutVu ν ρ χ (F q.1) := by
    funext x; unfold ChartState.cutVu; rw [eRu]
  have eVv : z.cutVv ν ρ χ (reflT (T q.1)) = z.cutVv ν ρ χ (T q.1) := by
    funext x; unfold ChartState.cutVv; rw [eRv]
  have eSu : srcU ν ρ χ (reflT (F q.1)) (reflT (T q.1)) z η = srcU ν ρ χ (F q.1) (T q.1) z η := by
    funext x; unfold srcU brU; rw [eVu, eVv, eRu, eRv]
  have eSv : srcV ν ρ χ (reflT (F q.1)) (reflT (T q.1)) z η = srcV ν ρ χ (F q.1) (T q.1) z η := by
    funext x; unfold srcV brV; rw [eVu, eVv, eRu, eRv]
  -- the pointwise identity
  have hS : IsOpen ({τ : ℝ | ((|τ| : ℝ) : EReal) < τmax q.1} ×ˢ (univ : Set ℝ)) := (isOpen_absLt _).prod isOpen_univ
  have cs : ContinuousOn (fun w : ℝ × ℝ => ((q.1, w) : Θ × ℝ × ℝ)) ({τ : ℝ | ((|τ| : ℝ) : EReal) < τmax q.1} ×ˢ univ) := by
    fun_prop
  have ms : MapsTo (fun w : ℝ × ℝ => ((q.1, w) : Θ × ℝ × ℝ)) ({τ : ℝ | ((|τ| : ℝ) : EReal) < τmax q.1} ×ˢ univ)
      (flowDom τmax) := fun w hw => hw.1
  have hpt : ∀ x, 0 ≤ x →
      Uu q.1 q.2 x (dirV ν ρ z η κ) = linOpPtU ν z.β (z.augUu ν ρ χ (F q.1)) (z.augUv ν ρ χ (T q.1)) x +
        z.eps ν ρ * z.augUu ν ρ χ (F q.1) x + srcU ν ρ χ (F q.1) (T q.1) z η x ∧
      Uv q.1 q.2 x (dirV ν ρ z η κ) = linOpPtV ν z.β (z.augUu ν ρ χ (F q.1)) (z.augUv ν ρ χ (T q.1)) x +
        z.eps ν ρ * z.augUv ν ρ χ (T q.1) x + srcV ν ρ χ (F q.1) (T q.1) z η x := by
    intro x hx
    have fr : ∀ {G Gt Gx : Θ → ℝ → ℝ → ℝ}, FlowC1 τmax G Gt Gx →
        HasFDerivAt (fun w : ℝ × ℝ => G q.1 w.1 w.2) (Gt q.1 z.τ (z.lam ρ * x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Gx q.1 z.τ (z.lam ρ * x) • ContinuousLinearMap.snd ℝ ℝ ℝ) (z.τ, z.lam ρ * x) := by
      intro G Gt Gx hG
      have hp : (z.τ, z.lam ρ * x) ∈ {τ : ℝ | ((|τ| : ℝ) : EReal) < τmax q.1} ×ˢ (univ : Set ℝ) :=
        ⟨by show ((|z.τ| : ℝ) : EReal) < _; rw [zτ]; exact b3, mem_univ _⟩
      have h := ThermoBlowup.hasFDerivAt_uncurry_of_partials (U := G q.1) (Ut := Gt q.1) (Ux := Gx q.1) hS
        (fun w hw => hG.derT q.1 w.1 w.2 hw.1) (fun w hw => hG.derX q.1 w.1 w.2 hw.1)
        (hG.contT.comp cs ms) (hG.contX.comp cs ms) hp
      rw [coprod_smul_id_eq] at h
      exact h
    have hz0 : (0 : ℝ) ≤ z.τ := by rw [zτ]; exact hτ
    have hzm : ((z.τ : ℝ) : EReal) < τmax q.1 := by rw [zτ]; exact hτ'
    have key := h1 ν hν cχ z η κ x hx (by rw [zβ]; exact hb₁) (by rw [zK]; exact b2) (by rw [zβ, zK]; exact hBW)
      (F := reflT (F q.1)) (T := reflT (T q.1)) (FX := dSpace (F q.1) z.τ) (TX := dSpace (T q.1) z.τ)
      (FXX := dSpace2 (F q.1) z.τ (z.lam ρ * x)) (TXX := dSpace2 (T q.1) z.τ (z.lam ρ * x))
      (Ft := dTimeOn (F q.1) z.τ (z.lam ρ * x)) (Tt := dTimeOn (T q.1) z.τ (z.lam ρ * x))
      (by have h := fr hP.hF; rw [abs_of_nonneg hz0, reflT_of_nonneg hz0] at h; exact h)
      (fun Y => by rw [rF]; exact ((hP.smF q.1 z.τ hz0 hzm).differentiable two_ne_zero Y).hasDerivAt)
      ((hP.smF q.1 z.τ hz0 hzm).differentiable_deriv_two _).hasDerivAt
      (by rw [reflT_of_nonneg hz0, reflT_of_nonneg hz0]; exact (hP.pde q.1 z.τ hz0 hzm _).1)
      (by have h := fr hP.hT; rw [abs_of_nonneg hz0, reflT_of_nonneg hz0] at h; exact h)
      (fun Y => by rw [rT]; exact ((hP.smT q.1 z.τ hz0 hzm).differentiable two_ne_zero Y).hasDerivAt)
      ((hP.smT q.1 z.τ hz0 hzm).differentiable_deriv_two _).hasDerivAt
      (by rw [reflT_of_nonneg hz0, reflT_of_nonneg hz0]; exact (hP.pde q.1 z.τ hz0 hzm _).2)
    have line : ∀ {g : Θ → PV → ℝ → ℝ} {g' : Θ → PV → ℝ → PV →L[ℝ] ℝ}, XC1 Ω g g' →
        HasDerivAt (fun t : ℝ => g q.1 (q.2 + t • dirV ν ρ z η κ) x) (g' q.1 q.2 x (dirV ν ρ z η κ)) 0 := by
      intro g g' hg
      have l1 : HasDerivAt (fun t : ℝ => q.2 + t • dirV ν ρ z η κ) (dirV ν ρ z η κ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (dirV ν ρ z η κ)).const_add q.2
      have l2 := hg.der q hq x hx
      have l3 : HasFDerivAt (fun p => g q.1 p x) (g' q.1 q.2 x) (q.2 + (0 : ℝ) • dirV ν ρ z η κ) := by
        rw [zero_smul, add_zero]; exact l2
      exact l3.comp_hasDerivAt (f := fun t : ℝ => q.2 + t • dirV ν ρ z η κ) (0 : ℝ) l1
    rw [eUu, eUv, eSu, eSv] at key
    have hst : ∀ t : ℝ, st (q.2 + t • dirV ν ρ z η κ) =
        (lineT z (z.phiBeta ν ρ) (z.phiK ν) η κ (z.phiTau ρ)).state t := fun t => by rw [hz]; exact st_line ν ρ q.2 η κ t
    have kU := line jU
    have kV := line jV
    simp only [hst] at kU kV
    exact ⟨kU.unique key.1, kV.unique key.2⟩
  -- the classes
  have hz0 : (0 : ℝ) ≤ z.τ := by rw [zτ]; exact hτ
  have hzm : ((z.τ : ℝ) : EReal) < τmax q.1 := by rw [zτ]; exact hτ'
  obtain ⟨-, ⟨u₁, u₂, c1⟩, v₁, v₂, c2⟩ := h2 ν hν hχ (ρ := ρ) z (by rw [zβ]; exact hb₂) (hP.smF q.1 z.τ hz0 hzm)
    (hP.smT q.1 z.τ hz0 hzm) (hP.evF q.1 z.τ hz0 hzm) (hP.evT q.1 z.τ hz0 hzm)
  obtain ⟨m1, m2, hm, hL⟩ := linOp_classical D c1 c2
  obtain ⟨ε, hε⟩ : ∃ ε, ε = z.eps ν ρ := ⟨_, rfl⟩
  have n1 : MemLp (fun x => ((z.augUu ν ρ χ (F q.1) x : ℝ) : ℂ)) 2 (ouMeasure (refA ν q.2.1.1)) :=
    memLp_complex (c1.memLp0 ha)
  have n2 : MemLp (fun x => ((z.augUv ν ρ χ (T q.1) x : ℝ) : ℂ)) 2 (ouMeasure (refA ν q.2.1.1)) :=
    memLp_complex (c2.memLp0 ha)
  have mU := (memLp_of_locPoly jU lU ha hq).2 (dirV ν ρ z η κ)
  have mV := (memLp_of_locPoly jV lV ha hq).2 (dirV ν ρ z η κ)
  have k1 := memLp_add_mul ε m1 n1
  have k2 := memLp_add_mul ε m2 n2
  have g1 : MemLp (fun x => ((srcU ν ρ χ (F q.1) (T q.1) z η x : ℝ) : ℂ)) 2 (ouMeasure (refA ν q.2.1.1)) := by
    refine (memLp_add_mul (-1) mU k1).ae_eq ?_
    filter_upwards [ae_pos_ouMeasure (refA ν q.2.1.1)] with x hx
    congr 1
    rw [(hpt x hx.le).1, ← hε, zβ]; ring
  have g2 : MemLp (fun x => ((srcV ν ρ χ (F q.1) (T q.1) z η x : ℝ) : ℂ)) 2 (ouMeasure (refA ν q.2.1.1)) := by
    refine (memLp_add_mul (-1) mV k2).ae_eq ?_
    filter_upwards [ae_pos_ouMeasure (refA ν q.2.1.1)] with x hx
    congr 1
    rw [(hpt x hx.le).2, ← hε, zβ]; ring
  refine ⟨g1, g2, hm, ?_⟩
  rw [hL, ← hε, ← toX2_add_smul ε m1 m2 n1 n2]
  have key := toX2_add_smul 1 k1 k2 g1 g2
  rw [Complex.ofReal_one, one_smul] at key
  rw [← key]
  refine toX2_congr_pos (fun x hx => ?_) fun x hx => ?_
  · rw [(hpt x hx.le).1, ← hε, zβ]; ring
  · rw [(hpt x hx.le).2, ← hε, zβ]; ring

end ThermoBlowup.ChartC1
