import ThermoBlowup.InitPhaseA

/-!
# Proposition `rc9:initialstate`: the right-hand side `𝔥⁰` of the phase equation as a function of the chart state
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.Datum

open ThermoBlowup.Dyn ThermoBlowup.DynCold ThermoBlowup.ChartC1 ThermoBlowup.Terminal ThermoBlowup.Dyn.Final
open ThermoBlowup.Exact

/-! ### Calculus of `X²` bounds -/

/-- `(u, v) ∈ X²_a` with `‖(u, v)‖ ≤ M`. -/
def XB (a : ℝ) (u v : ℝ → ℝ) (M : ℝ) : Prop := L2a a u ∧ L2a a v ∧ x2Norm a u v ≤ M

section XBCalc

variable {a M M' c : ℝ} {u v u' v' m : ℝ → ℝ}

lemma l2_zero : L2a a fun _ => 0 := by
  show MemLp (fun _ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a)
  simp

lemma l2_add (h : L2a a u) (h' : L2a a u') : L2a a fun x => u x + u' x := by
  have h := memLp_add_mul 1 h h'
  simp only [one_mul] at h
  exact h

lemma l2_smul (c : ℝ) (h : L2a a u) : L2a a fun x => c * u x := by
  have h1 := memLp_add_mul c l2_zero h
  simp only [zero_add] at h1
  exact h1

lemma XB.add (h : XB a u v M) (h' : XB a u' v' M') : XB a (fun x => u x + u' x) (fun x => v x + v' x) (M + M') :=
  ⟨l2_add h.1 h'.1, l2_add h.2.1 h'.2.1, (x2_add h.1 h.2.1 h'.1 h'.2.1).trans (add_le_add h.2.2 h'.2.2)⟩

lemma XB.smul (c : ℝ) (h : XB a u v M) : XB a (fun x => c * u x) (fun x => c * v x) (|c| * M) :=
  ⟨l2_smul c h.1, l2_smul c h.2.1, by
    rw [VI.x2Norm_const_mul]; exact mul_le_mul_of_nonneg_left h.2.2 (abs_nonneg _)⟩

lemma XB.bdd (hm : Continuous m) (hm1 : ∀ x, |m x| ≤ 1) (h : XB a u v M) :
    XB a (fun x => m x * u x) (fun x => m x * v x) M := by
  obtain ⟨h1, h2, h3⟩ := VIIA.x2Norm_mul_bdd_le hm hm1 h.1 h.2.1
  exact ⟨h1, h2, h3.trans h.2.2⟩

lemma XB.fst (h : XB a u v M) : XB a u (fun _ => 0) M :=
  ⟨h.1, l2_zero, (x2_mono h.1 l2_zero h.1 h.2.1 (fun _ _ => le_rfl) fun x _ => by
    rw [abs_zero]; exact abs_nonneg _).trans h.2.2⟩

lemma XB.mono (h : XB a u v M) (hM : M ≤ M') : XB a u v M' := ⟨h.1, h.2.1, h.2.2.trans hM⟩

lemma XB.congr (h : XB a u v M) (h1 : ∀ x, u' x = u x) (h2 : ∀ x, v' x = v x) : XB a u' v' M := by
  rw [show u' = u from funext h1, show v' = v from funext h2]; exact h

lemma XB.nonneg (h : XB a u v M) : 0 ≤ M := (x2Norm_nonneg _ _ _).trans h.2.2

end XBCalc

/-! ### The right-hand side of the phase equation as a function of the state -/

section Rhs

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}

/-- The fuel part of the source in `𝔥⁰`. -/
noncomputable def srcU (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (ys : ChartState) (x : ℝ) : ℝ :=
  nonlinExpU ν ρ χ F T ys x + cmU ν χ (ys.lam ρ) (ys.rawZu ν ρ F) x +
    χ (ys.lam ρ * x) * (ys.speedE ν ρ * refF0U ν ys.β x + -ys.speedE ν ρ * refSdotU ν ys.β x + ys.eps ν ρ * 0) +
    (-ys.mu ν) * ys.cutVu ν ρ χ F x + (-(2 * ys.mu ν * ys.b)) * ((1 - χ (ys.lam ρ * x)) * refF0U ν ys.β x)

/-- The temperature part of the source in `𝔥⁰`. -/
noncomputable def srcV (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (ys : ChartState) (x : ℝ) : ℝ :=
  nonlinExpV ν ρ χ F T ys x + cmV χ (ys.lam ρ) (ys.rawZv ν ρ T) x +
    χ (ys.lam ρ * x) * (ys.speedE ν ρ * 0 + -ys.speedE ν ρ * refSdotV ν ys.β x + ys.eps ν ρ * ys.yh ν x) +
    (-ys.mu ν) * 0 + (-(2 * ys.mu ν * ys.b)) * ((1 - χ (ys.lam ρ * x)) * 0)

/-- The right-hand side `𝔥⁰` of the phase equation as a function of the chart state. -/
noncomputable def rhsSt (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (ys : ChartState)
    (hβ : βmin ≤ ys.β) : ℝ :=
  let S := PF.five ys.β hβ
  ys.phik PF ρ χ F T hβ +
    S.pinCoeff .weak * (S.eig .weak + ys.eps ν ρ) * ys.modeQ PF ρ χ F T hβ .weak +
    S.pinCoeff .amp * (S.eig .amp + ys.eps ν ρ) * ys.modeQ PF ρ χ F T hβ .amp +
    2 * ys.a ν * ys.b * (S.sigmaFn (Dyn.dilOp (ys.cutVu ν ρ χ F)) (Dyn.dilOp (ys.cutVv ν ρ χ T)) -
      S.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν ys.β x) (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν ys.β x)) +
    S.sigmaFn (srcU ν ρ χ F T ys) (srcV ν ρ χ F T ys) +
    ys.b * ys.speedE ν ρ * S.sigmaFn (refFaDotU ν ys.β) (refFaDotV ν ys.β) -
    ys.b * ys.eps ν ρ * S.sigmaFn (refFaU ν ys.β) (refFaV ν ys.β) +
    ys.speedE ν ρ * sigmaDotFn PF ys.β (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T)

/-- `𝔥⁰` depends only on the state (the `c`-terms of the cutoff residual cancel). -/
theorem rhs_eq (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (y : ChartTraj) (I : Set ℝ) (s : ℝ)
    (hβ : βmin ≤ y.β s) : chartPhaseRhsH0 PF ρ χ F T y I s hβ = rhsSt PF ρ χ F T (y.state s) hβ := by
  have eβ : (y.state s).β = y.β s := rfl
  have e1 : (fun x => nonlinExpOnlyU ν (y.β s) ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) x +
      χ ((y.state s).lam ρ * x) * lawRemLhU ν ρ (y.state s) ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) x +
      (y.state s).speedE ν ρ * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) -
      (y.state s).mu ν * (y.state s).cutVu ν ρ χ F x + y.cutRes0U' ν ρ χ F T I s x) = srcU ν ρ χ F T (y.state s) := by
    funext x
    have h1 := ChartTraj.cutRes0U'_eq ν ρ χ F T y I s x
    dsimp only at h1
    have h2 := chi_mul_nonlin_eq_nonlinExpU ν ρ χ F T (y.state s) x
    rw [h1]
    unfold srcU cmU
    rw [← h2, eβ]
    ring
  have e2 : (fun x => nonlinExpOnlyV ν (y.β s) ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) x +
      χ ((y.state s).lam ρ * x) * lawRemLhV ν ρ (y.state s) ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T) x +
      (y.state s).eps ν ρ * (y.state s).yh ν x - (y.state s).speedE ν ρ * refSdotV ν (y.β s) x +
      y.cutRes0V' ν ρ χ F T I s x) = srcV ν ρ χ F T (y.state s) := by
    funext x
    have h1 := ChartTraj.cutRes0V'_eq ν ρ χ F T y I s x
    dsimp only at h1
    have h2 := chi_mul_nonlin_eq_nonlinExpV ν ρ χ F T (y.state s) x
    rw [h1]
    unfold srcV cmV
    rw [← h2, eβ]
    ring
  have e3 : 1 - (PF.five (y.β s) hβ).deltaG = (PF.five (y.β s) hβ).sigmaFn (refFaU ν (y.β s)) (refFaV ν (y.β s)) := by
    unfold FiveModeData.deltaG; ring
  unfold chartPhaseRhsH0 rhsSt
  dsimp only
  rw [e1, e2, e3]
  rfl

lemma rhsSt_congr (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) {s₁ s₂ : ChartState}
    (h : s₁ = s₂) (h₁ : βmin ≤ s₁.β) (h₂ : βmin ≤ s₂.β) : rhsSt PF ρ χ F T s₁ h₁ = rhsSt PF ρ χ F T s₂ h₂ := by
  subst h; rfl

end Rhs

end ThermoBlowup.Datum
