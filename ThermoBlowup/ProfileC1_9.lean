/-
# Complete Lemma `cutv3:overlap` (Identification of neighboring cuts — both outward & inward)

Proves the complete Lemma `cutv3:overlap` (`paper.txt` lines 2597–2716) across the ENTIRE
connected admissible-cut interval `|log βh - log β| ≤ 1/12` (`|Ẑ - Z| ≤ 1/2`), covering BOTH
outward (`Z < Ẑ ≤ Z + 1/2`) AND inward (`Z - 1/2 ≤ Ẑ < Z`) recuts:
1. `hotRegionSol_strict_class`: establishes the strict hot uniqueness-class bounds
   `cutv3:strict-hot` (`sup_{x ≥ R} x²|w' - v_a| ≤ (hotδ β)/2 < hotδ β` and
   `sup_{x ≥ R} x|-f'/f - ρ_r| ≤ 11/2 < 6`) directly from `HotTempData.fuel_riccati` (`M = 11/2`)
   and `hotData_regime`.
2. `mZeroF` / `assembled_profileF`: constructs the unique matching zero and assembled profile
   `(asmFF, asmFF', asmWF, asmWF')` at ANY admissible cut `βh` (`|log βh - log β| ≤ 1/12`),
   showing it solves `PhysODE a μ ν` on `[0, ∞)` with `f > 0`, `f(0) = βν`, `f'(0) = w'(0) = 0`,
   and vanishing global centroid `∫_0^2 (ξ - 1) (1/ν e^w f) dξ = 0`.
3. `cut_locally_constant`: follows `paper.txt` lines 2627–2716 word for word — at any admissible
   cut `βh₁`, for every nearby admissible cut `βh₂` (either smaller or larger!), the recut
   parameters stay in the `βh₂`-matching box, the cold uniqueness class holds by monotonicity of
   `φ₂(x) = w₁(x) - (w₁(ℓ₂) - depth a₁ ℓ₂ x)` (`W' - w₁' ≥ 0` on `[0, ∞)`), the hot uniqueness
   class holds by `hotRegionSol_strict_class` + continuity on the compact interval `[R₂, R₁]`,
   and middle ODE uniqueness + matching uniqueness identify the `βh₂`-profile with the `βh₁`-profile.
4. `cutv3_overlap`: connectedness of `Icc (β * exp (-1/12)) (β * exp (1/12))` yields global
   cut-independence across the entire admissible-cut interval (both inward and outward), together
   with `rcY K K' β βh ν (mZero K K' β ν) = mZeroF K K' β βh ν` for all admissible cuts.
-/
import ThermoBlowup.ProfileC1_8
import ThermoBlowup.RecutMain
import ThermoBlowup.FixedCutBranch

open Real Set Filter Topology Metric MeasureTheory intervalIntegral
open scoped BoundedContinuousFunction

namespace ThermoBlowup.ProfileC1

variable {K K' : ℝ → ℝ → ℝ}

/-! ### Section 1: Strict hot uniqueness bounds (`cutv3:strict-hot`) -/

/-- **Strict hot uniqueness-class bounds (`cutv3:strict-hot`, `paper.txt` lines 2609–2624)**:
every `HotRegionSol` in `HotReg` satisfies the strict bounds
`x²|w'(x) - v_a(x)| ≤ hotδ β / 2 < hotδ β` and `x|-f'(x)/f(x) - ρ_r(x)| ≤ 11/2 < 6` on `[R, ∞)`. -/
theorem hotRegionSol_strict_class {C₀ c₀ β ν a μ lam s : ℝ} {f f' w w' : ℝ → ℝ}
    (hreg : HotReg C₀ c₀ β ν a μ lam s)
    (hS : HotRegionSol ν a μ c₀ β lam s f f' w w') :
    (∀ x ≥ hotR c₀ β a, |w' x - vA a x| ≤ (hotδ β / 2) / x ^ 2) ∧
    (∀ x ≥ hotR c₀ β a, |-f' x / f x - rhoR ν a μ (fun y => exp (w y)) x| ≤ (11 / 2) / x) := by
  obtain ⟨hlogβ, hν, ha, ha3, hP, hμ0, hμC, hlam, hs⟩ := hreg
  have hD := hotData_regime hν hlogβ ha ha3 hP hμ0 hμC hlam hs
  obtain ⟨ha5, hP1, hP2, hR1, hR2⟩ := hot_numeric (by linarith [abs_nonneg C₀] : |c₀| + 50000 ≤ log β) ha
  obtain ⟨hA0, hA1, hAsm⟩ := hotA_bounds (by linarith [abs_nonneg C₀, abs_nonneg c₀]) hlam hs
  obtain ⟨hq1, hq2⟩ := hotq_bounds (by linarith [abs_nonneg C₀, abs_nonneg c₀]) hlam hs
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha0 : 0 < a := by linarith
  set P := Pstar a with hPdef
  set R := hotR c₀ β a with hRdef
  set A := hotA β lam s with hAdef
  set q := hotq β lam s with hqdef
  set wp := hotwp ν a β lam s with hwpdef
  have hP0 : 0 < P := by nlinarith
  have hR0 : 0 < R := by linarith
  -- (1) Strict temperature bound `|w' x - vA a x| ≤ (hotδ β / 2) / x²` from `hD.hot_bvp` + uniqueness.
  obtain ⟨f₀, f₀', w₀, w₀', hsol₀, hf₀R, hw₀R, hclass₀, hω₀, _, hf₀pos, _, _, huniq₀⟩ := hD.hot_bvp
  rw [Wfree_self] at hw₀R
  have hLE : 1 / ν * exp 1 * (2 * P ^ 2) * A / a ≤ hotδ β / 2 := by
    have h1 := hD.hsmall
    have h2 := hD.hTheta
    rw [div_le_iff₀ ha0]
    have h3 : 0 ≤ 1 / ν * exp 1 * (2 * P ^ 2) * A := by positivity
    have h4 : 1 / ν * exp 1 * (2 * P ^ 2) * A * 1 ≤
        1 / ν * exp 1 * (2 * P ^ 2) * A * hotTheta ν R (2 * P ^ 2) (P / 5) (P / 20) :=
      mul_le_mul_of_nonneg_left h2 h3
    nlinarith
  have hp1 : μ / a ≤ 1 := by rw [div_le_one ha0]; linarith [hD.hμa4, hD.hμ]
  have hp0 : 0 ≤ μ / a := div_nonneg hμ0.le ha0.le
  have huniq_eq := huniq₀ f f' w w' hS.1 hS.2.1 (by rw [Wfree_self]; exact hS.2.2.1)
    hS.2.2.2.2.2.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1
  have hw'_eq : ∀ x ≥ R, w' x = w₀' x := by
    intro x hx
    have h1 : HasDerivWithinAt w (w' x) (Ici R) x := (hS.1 x hx).2.2.1.hasDerivWithinAt
    have h2 : HasDerivWithinAt w (w₀' x) (Ici R) x :=
      (hsol₀ x hx).2.2.1.hasDerivWithinAt.congr
        (fun t ht => (huniq_eq t (mem_Ici.mp ht)).2) (huniq_eq x hx).2
    rw [← h1.derivWithin (uniqueDiffOn_Ici R x (mem_Ici.mpr hx)),
      h2.derivWithin (uniqueDiffOn_Ici R x (mem_Ici.mpr hx))]
  have htemp_strict : ∀ x ≥ R, |w' x - vA a x| ≤ (hotδ β / 2) / x ^ 2 := by
    intro x hx
    have hx0 : 0 < x := hR0.trans_le hx
    rw [hw'_eq x hx]
    obtain ⟨h1, h2⟩ := hω₀ x hx
    rw [abs_of_nonneg h1]
    have h3 : (x / R) ^ (μ / a) ≤ x ^ (μ / a) :=
      Real.rpow_le_rpow (by positivity) (div_le_self hx0.le hR1) hp0
    have h4 : x ^ (μ / a) ≤ x := by
      calc x ^ (μ / a) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hp1
        _ = x := Real.rpow_one x
    have h5 : (x / R) ^ (μ / a) ≤ x := h3.trans h4
    have h6 : 0 ≤ 1 / ν * exp 1 * (2 * P ^ 2) * A / a := by positivity
    calc w₀' x - vA a x
        ≤ 1 / ν * exp 1 * (2 * P ^ 2) * A / a * (x / R) ^ (μ / a) / x ^ 3 := h2
      _ ≤ (hotδ β / 2) * x / x ^ 3 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul hLE h5 (by positivity) (div_nonneg (exp_pos _).le two_pos.le)
      _ = (hotδ β / 2) / x ^ 2 := by field_simp [hx0.ne']
  -- (2) Strict Riccati bound `|-f' x / f x - rhoR x| ≤ (11/2) / x` via `HotTempData.fuel_riccati`.
  have hω_cont : ContinuousOn (fun x => x ^ 2 * (w' x - vA a x)) (Ici R) := fun x hx =>
    ((continuousAt_id.pow 2).mul
      ((hS.1 x hx).2.2.2.continuousAt.sub (hasDerivAt_vA ha0 x).continuousAt)).continuousWithinAt
  let τ : Ici R →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Ici R => (x : ℝ) ^ 2 * (w' x - vA a x))
    (continuousOn_iff_continuous_domRestrict.mp hω_cont)
    (hotδ β) (fun x => by
      have hx0 : 0 < (x : ℝ) := hR0.trans_le x.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hx0)]
      have h1 := hS.2.2.2.1 x x.2
      rw [le_div_iff₀ (sq_pos_of_pos hx0)] at h1
      linarith)
  have hτ_norm : ‖τ‖ ≤ hotδ β :=
    (BoundedContinuousFunction.norm_le hD.hδ.le).mpr fun x => by
      have hx0 : 0 < (x : ℝ) := hR0.trans_le x.2
      show |(x : ℝ) ^ 2 * (w' x - vA a x)| ≤ hotδ β
      rw [abs_mul, abs_of_pos (sq_pos_of_pos hx0)]
      have h1 := hS.2.2.2.1 x x.2
      rw [le_div_iff₀ (sq_pos_of_pos hx0)] at h1
      linarith
  have hsig2 : ∀ x ≥ R, sig2 τ x = w' x - vA a x := fun x hx => by
    have hx0 : 0 < x := hR0.trans_le hx
    rw [sig2_of_le τ hx]
    show (x ^ 2 * (w' x - vA a x)) / x ^ 2 = w' x - vA a x
    field_simp [hx0.ne']
  have hw_eq_Wom : ∀ x ≥ R, w x = Wfree a R wp x + omOf τ x := fun x hx => by
    have hdiff : ∀ t ∈ Icc R x, HasDerivAt (fun s => w s - (Wfree a R wp s + omOf τ s)) 0 t := by
      intro t ht
      have h1 := (hS.1 t ht.1).2.2.1
      have h2 := hasDerivAt_Wfree ha0 t (R := R) (wp := wp)
      have h3 := hasDerivAt_omOf hR0 τ t
      refine (h1.sub (h2.add h3)).congr_deriv ?_
      rw [hsig2 t ht.1]; ring
    have h0 := eq_of_hasDerivAt_zero hx hdiff
    rw [hS.2.2.1, Wfree_self, omOf_self, add_zero, sub_self] at h0
    linarith
  have hEtr_eq : ∀ x ≥ R, Etr (Wfree a R wp) τ x = exp (w x) := fun x hx => by
    unfold Etr; rw [hw_eq_Wom x hx]
  have hT := hD.tempData hτ_norm
  -- Apply `hT.fuel_riccati` at `M = 11/2` (existence) and at `M = 6` (uniqueness).
  obtain ⟨σ₅, _, hσ₅_bd, hσ₅_ode, _⟩ := hT.fuel_riccati (M := 11 / 2) (by norm_num)
    (by linarith [hD.hMa, hD.hν])
  obtain ⟨σ₆, _, _, _, hσ₆_uniq⟩ := hT.fuel_riccati (M := 6) (by norm_num) hD.hMa
  have hσ₅_eq : ∀ x ≥ R, σ₅ x = σ₆ x :=
    hσ₆_uniq σ₅ hσ₅_ode fun x hx =>
      (hσ₅_bd x hx).trans (div_le_div_of_nonneg_right (by norm_num) (hR0.trans_le hx).le)
  have hσf_ode : ∀ x ≥ R,
      HasDerivAt (fun y => -f' y / f y - rhoR ν a μ (Etr (Wfree a R wp) τ) y)
        (kR ν a μ (Etr (Wfree a R wp) τ) x * (-f' x / f x - rhoR ν a μ (Etr (Wfree a R wp) τ) x) +
          (-f' x / f x - rhoR ν a μ (Etr (Wfree a R wp) τ) x) ^ 2 -
          rhoRd ν a μ (Etr (Wfree a R wp) τ) (Etr' (Wfree a R wp) (vA a) τ) x) x := by
    intro x hx
    have hf1 := (hS.1 x hx).1
    have hf2 : HasDerivAt f' ((a * x * f' x - (μ - Etr (Wfree a R wp) τ x) * f x) / ν) x := by
      rw [hEtr_eq x hx]; exact (hS.1 x hx).2.1
    have h := (hasDerivAt_logDeriv hν0 hf1 hf2 (hS.2.2.2.2.2.2.2.1 x hx).ne').sub
      (hT.hasDerivAt_rhoR x)
    refine h.congr_deriv ?_
    have hr := hT.riccati_root x
    have hk : kR ν a μ (Etr (Wfree a R wp) τ) x =
        2 * rhoR ν a μ (Etr (Wfree a R wp) τ) x + a * x / ν := by
      unfold kR rhoR; ring
    linear_combination hr - (-f' x / f x - rhoR ν a μ (Etr (Wfree a R wp) τ) x) * hk
  have hσf_bd6 : ∀ x ≥ R, |-f' x / f x - rhoR ν a μ (Etr (Wfree a R wp) τ) x| ≤ 6 / x := fun x hx => by
    have hEeq : Etr (Wfree a R wp) τ x = exp (w x) := hEtr_eq x hx
    rw [show rhoR ν a μ (Etr (Wfree a R wp) τ) x = rhoR ν a μ (fun y => exp (w y)) x by
      unfold rhoR Qf; rw [hEeq]]
    exact hS.2.2.2.2.1 x hx
  have hσf_eq : ∀ x ≥ R, -f' x / f x - rhoR ν a μ (Etr (Wfree a R wp) τ) x = σ₆ x :=
    hσ₆_uniq _ hσf_ode hσf_bd6
  refine ⟨htemp_strict, fun x hx => ?_⟩
  have hEeq : Etr (Wfree a R wp) τ x = exp (w x) := hEtr_eq x hx
  rw [show rhoR ν a μ (fun y => exp (w y)) x = rhoR ν a μ (Etr (Wfree a R wp) τ) x by
    unfold rhoR Qf; rw [hEeq], hσf_eq x hx, ← hσ₅_eq x hx]
  exact hσ₅_bd x hx

/-! ### Section 2: Matching zero and assembled profile at ANY admissible cut `βh` -/

open Classical in
/-- The unique matching zero of `matchDataF K K' β βh ν` in its box (for any admissible cut `βh`). -/
noncomputable def mZeroF (K K' : ℝ → ℝ → ℝ) (β βh ν : ℝ) : V5 :=
  if h : ∃ y, y ∈ (matchDataF K K' β βh ν).box ∧ (matchDataF K K' β βh ν).Gt y = 0 then
    Classical.choose h
  else 0

lemma mZeroF_self (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) :
    mZeroF K K' β β ν = mZero K K' β ν := by
  unfold mZeroF mZero
  rw [matchDataF_self]

lemma mZeroF_spec_of_hyp {β βh ν : ℝ} (H : MatchHyp (matchDataF K K' β βh ν)) :
    mZeroF K K' β βh ν ∈ (matchDataF K K' β βh ν).box ∧
    (matchDataF K K' β βh ν).Gt (mZeroF K K' β βh ν) = 0 ∧
    dist (mZeroF K K' β βh ν) (matchDataF K K' β βh ν).yc ≤
      20 * ((matchDataF K K' β βh ν).C * (matchDataF K K' β βh ν).ε *
        (matchDataF K K' β βh ν).Z) ∧
    (∀ y ∈ (matchDataF K K' β βh ν).box, (matchDataF K K' β βh ν).Gt y = 0 →
      y = mZeroF K K' β βh ν) := by
  obtain ⟨y₀, hy₀, hG₀⟩ := H.exists_zero
  have hrZ : 20 * ((matchDataF K K' β βh ν).C * (matchDataF K K' β βh ν).ε *
      (matchDataF K K' β βh ν).Z) ≤ 1 / (matchDataF K K' β βh ν).Z := by
    have := H.κZ2
    have hZ0 := H.Z_pos
    rw [le_div_iff₀ hZ0]
    nlinarith
  have hy₀_box : y₀ ∈ (matchDataF K K' β βh ν).box :=
    (H.ball_facts (closedBall_subset_closedBall hrZ hy₀)).1
  have hex : ∃ y, y ∈ (matchDataF K K' β βh ν).box ∧ (matchDataF K K' β βh ν).Gt y = 0 :=
    ⟨y₀, hy₀_box, hG₀⟩
  have hspec : mZeroF K K' β βh ν ∈ (matchDataF K K' β βh ν).box ∧
      (matchDataF K K' β βh ν).Gt (mZeroF K K' β βh ν) = 0 := by
    unfold mZeroF; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex
  have huniq : ∀ y ∈ (matchDataF K K' β βh ν).box, (matchDataF K K' β βh ν).Gt y = 0 →
      y = mZeroF K K' β βh ν := by
    intro y hy hG
    have h1 := H.injective_bound hy hspec.1
    rw [hG, hspec.2, dist_self, mul_zero] at h1
    exact dist_le_zero.mp h1
  have hEq0 : y₀ = mZeroF K K' β βh ν := huniq y₀ hy₀_box hG₀
  exact ⟨hspec.1, hspec.2, hEq0 ▸ mem_closedBall.mp hy₀, huniq⟩

/-- **The cold interface for `matchDataF`**: at any admissible cut `βh`, `G₁ = G₂ = G₃ = G₄ = 0`
make `(βν U, βν U', w, w')` of `cPieceF` agree with the physical middle piece at `ℓ = aEll βh y`. -/
lemma match_cold_middleF {β βh ν : ℝ} {y : V5}
    (hG1 : (matchDataF K K' β βh ν).G1 y = 0) (hG2 : (matchDataF K K' β βh ν).G2 y = 0)
    (hG3 : (matchDataF K K' β βh ν).G3 y = 0) (hG4 : (matchDataF K K' β βh ν).G4 y = 0)
    (hβ : 0 < β) (hν : 0 < ν) (ha : 0 < y.2.2.2.1) (hlam : 0 < y.1)
    (hh : 0 < y.2.2.1 + cutZ βh) (hxi : 0 < xiM innerC0 y.2.2.2.1 y.2.2.1)
    (hk : 0 < -UKc' K K' ν innerC0 y.2.2.2.1 y.2.2.1 (xiM innerC0 y.2.2.2.1 y.2.2.1))
    (hU : 0 < (cPieceF K K' β βh ν y).1 (aEll βh y))
    (hF : 0 < (mPiece K βh ν y).1 (-cutZ βh))
    (hF' : (mPiece K βh ν y).2.1 (-cutZ βh) < 0)
    (hl2 : 0 < 1 + (matchDataF K K' β βh ν).l2 y)
    (hθ : (cPieceF K K' β βh ν y).2.2.1 (aEll βh y) = cutZ βh * y.2.2.2.2) :
    β * ν * (cPieceF K K' β βh ν y).1 (aEll βh y) =
        (mPiece K βh ν y).1 (innerC0 + Pstar y.2.2.2.1 * (aEll βh y - 1)) ∧
      β * ν * (cPieceF K K' β βh ν y).2.1 (aEll βh y) =
        Pstar y.2.2.2.1 * (mPiece K βh ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (aEll βh y - 1)) ∧
      (cPieceF K K' β βh ν y).2.2.1 (aEll βh y) =
        log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
          (mPiece K βh ν y).1 (innerC0 + Pstar y.2.2.2.1 * (aEll βh y - 1)) +
          (mPiece K βh ν y).2.2.1 (innerC0 + Pstar y.2.2.2.1 * (aEll βh y - 1)) ∧
      (cPieceF K K' β βh ν y).2.2.2 (aEll βh y) =
        Pstar y.2.2.2.1 * (-(mPiece K βh ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (aEll βh y - 1)) +
          (mPiece K βh ν y).2.2.2 (innerC0 + Pstar y.2.2.2.1 * (aEll βh y - 1))) := by
  have hP := Pstar_pos ha
  have hη : innerC0 + Pstar y.2.2.2.1 * (aEll βh y - 1) = -cutZ βh := by
    unfold aEll ellZ; field_simp; ring
  rw [hη]
  obtain ⟨U₀, hU₀⟩ : ∃ v, v = (cPieceF K K' β βh ν y).1 (aEll βh y) := ⟨_, rfl⟩
  obtain ⟨U₁, hU₁⟩ : ∃ v, v = (cPieceF K K' β βh ν y).2.1 (aEll βh y) := ⟨_, rfl⟩
  obtain ⟨W₀, hW₀⟩ : ∃ v, v = (cPieceF K K' β βh ν y).2.2.1 (aEll βh y) := ⟨_, rfl⟩
  obtain ⟨W₁, hW₁⟩ : ∃ v, v = (cPieceF K K' β βh ν y).2.2.2 (aEll βh y) := ⟨_, rfl⟩
  obtain ⟨F₀, hF₀⟩ : ∃ v, v = (mPiece K βh ν y).1 (-cutZ βh) := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, v = (mPiece K βh ν y).2.1 (-cutZ βh) := ⟨_, rfl⟩
  obtain ⟨D₀, hD₀⟩ : ∃ v, v = (mPiece K βh ν y).2.2.1 (-cutZ βh) := ⟨_, rfl⟩
  obtain ⟨D₁, hD₁⟩ : ∃ v, v = (mPiece K βh ν y).2.2.2 (-cutZ βh) := ⟨_, rfl⟩
  obtain ⟨k, hkdef⟩ : ∃ v, v = -UKc' K K' ν innerC0 y.2.2.2.1 y.2.2.1
      (xiM innerC0 y.2.2.2.1 y.2.2.1) := ⟨_, rfl⟩
  rw [← hU₀, ← hU₁, ← hW₀, ← hW₁, ← hF₀, ← hF₁, ← hD₀, ← hD₁]
  rw [← hU₀] at hU; rw [← hF₀] at hF; rw [← hF₁] at hF'; rw [← hW₀] at hθ; rw [← hkdef] at hk
  set M := matchDataF K K' β βh ν with hM
  have el1 : M.l1 y = log (U₀ / (k * (y.2.2.1 + cutZ βh) / Pstar y.2.2.2.1)) := by
    show cL1F K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) = _
    rw [cL1F_eq, hkdef, hU₀]; rfl
  have el2 : M.l2 y = (y.2.2.1 + cutZ βh) * (-U₁ / U₀) / Pstar y.2.2.2.1 - 1 := by
    show cL2F K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) = _
    rw [cL2F_eq, hU₀, hU₁]; rfl
  have el3 : M.l3 y = W₁ / Pstar y.2.2.2.1 - 1 := by
    show cL3F K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) = _
    rw [cL3F_eq, hW₁]; rfl
  have ee1 : M.e1 y = F₀ - (innerC0 + y.1 * (cutZ βh + y.2.1)) := by rw [hF₀]; rfl
  have ee2 : M.e2 y = -F₁ / y.1 - 1 := by rw [hF₁]; rfl
  have ede : M.de y = D₀ - 2 * log y.1 := by rw [hD₀]; rfl
  have edEta : M.dEta y = D₁ := by rw [hD₁]; rfl
  have eΛ : exp (M.Λ y.2.2.2.1 y.2.2.1) = β * ν * k / Pstar y.2.2.2.1 := by
    rw [hkdef]
    exact cold_flux_normalization hβ hν ha hxi (by rw [← hkdef]; exact hk)
  have efzo : M.fzo y = F₀ := by
    show innerC0 + y.1 * (cutZ βh + y.2.1) + M.e1 y = F₀; rw [ee1]; ring
  have efzoEta : M.fzoEta y = F₁ := by
    show -(y.1 * (1 + M.e2 y)) = F₁; rw [ee2]; field_simp; ring
  have euzo : M.uzo y = -F₁ / F₀ := by
    show -M.fzoEta y / M.fzo y = _; rw [efzoEta, efzo]
  have eupo : M.upo y = -U₁ / U₀ / Pstar y.2.2.2.1 := by
    show (1 + M.l2 y) / (y.2.2.1 + cutZ βh) = _; rw [el2]; field_simp; ring
  have efpo : M.fpo y = β * ν * U₀ := by
    show exp (M.Λ y.2.2.2.1 y.2.2.1) * (y.2.2.1 + cutZ βh) * exp (M.l1 y) = _
    rw [eΛ, el1, exp_log (by positivity)]; field_simp
  have hup : 0 < M.upo y := div_pos hl2 hh
  have huz : 0 < M.uzo y := by rw [euzo]; exact div_pos (by linarith) hF
  have h2 : M.uzo y = M.upo y := by
    have := Real.eq_one_of_pos_of_log_eq_zero (div_pos huz hup) hG2
    field_simp at this; linarith
  have h1 : M.fzo y = M.fpo y := by
    have hfp : 0 < M.fpo y := by rw [efpo]; positivity
    have hpos : 0 < M.fzo y * M.uzo y / (M.fpo y * M.upo y) := by
      rw [efzo, efpo]; exact div_pos (mul_pos hF huz) (mul_pos (by positivity) hup)
    have hrat := Real.eq_one_of_pos_of_log_eq_zero hpos hG1
    rw [h2, div_eq_one_iff_eq (mul_pos hfp hup).ne'] at hrat
    exact mul_right_cancel₀ hup.ne' hrat
  rw [efzo, efpo] at h1
  rw [euzo, eupo] at h2
  have h3 : W₀ = log (ν * Pstar y.2.2.2.1 ^ 2 / 2) - F₀ + D₀ := by
    have e : M.G3 y = cutZ βh * y.2.2.2.2 - (log (ν * Pstar y.2.2.2.1 ^ 2 / 2) - M.fzo y +
        (2 * log y.1 + M.de y)) := rfl
    rw [e, efzo, ede] at hG3; linarith
  have h4 : W₁ = Pstar y.2.2.2.1 * (-F₁ + D₁) := by
    have e : M.G4 y = -M.fzoEta y + M.dEta y - (1 + M.l3 y) := rfl
    rw [e, efzoEta, edEta, el3] at hG4; field_simp at hG4; linarith
  refine ⟨h1.symm, ?_, h3, h4⟩
  have h2' : -F₁ / (β * ν * U₀) = -U₁ / U₀ / Pstar y.2.2.2.1 := by rw [← h1]; exact h2
  have hU0 : U₀ ≠ 0 := hU.ne'
  have hP0 : Pstar y.2.2.2.1 ≠ 0 := hP.ne'
  have hβν0 : β * ν ≠ 0 := (mul_pos hβ hν).ne'
  field_simp at h2'
  linarith

set_option maxHeartbeats 4000000 in
/-- **Assembled profile at ANY admissible cut `βh`** (`|log βh - log β| ≤ 1/12`):
at the matching zero `y` of `matchDataF K K' β βh ν`, the glued profile
`(asmFF, asmFF', asmWF, asmWF')` solves `PhysODE` on `[0, ∞)` with `f > 0`,
`f(0) = βν, f'(0) = 0, w'(0) = 0`, vanishing global centroid `∫_0^2 (ξ - 1)(1/ν e^w f) = 0`,
and its cold/hot/middle pieces lie strictly inside their regional uniqueness classes. -/
theorem assembled_profileF (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ βh : ℝ, 0 < βh → |log βh - log β| ≤ 1 / 12 →
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchDataF K K' β βh ν).box,
      (matchDataF K K' β βh ν).Gt y = 0 →
      (∀ ξ ≥ 0, PhysODE y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) ν (asmFF K K' β βh ν y)
        (asmFF' K K' β βh ν y) (asmWF K K' β βh ν y) (asmWF' K K' β βh ν y) ξ) ∧
      asmFF K K' β βh ν y 0 = β * ν ∧ asmFF' K K' β βh ν y 0 = 0 ∧ asmWF' K K' β βh ν y 0 = 0 ∧
      (∀ ξ ≥ 0, 0 < asmFF K K' β βh ν y ξ) ∧
      (∫ ξ in (0 : ℝ)..2, (ξ - 1) * (1 / ν * exp (asmWF K K' β βh ν y ξ) * asmFF K K' β βh ν y ξ)) = 0 ∧
      ColdRegionSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β y.2.2.2.1
        (y.2.2.1 + (cutZ βh - cutZ β)) (cutZ βh * y.2.2.2.2)
        (cPieceF K K' β βh ν y).1 (cPieceF K K' β βh ν y).2.1
        (cPieceF K K' β βh ν y).2.2.1 (cPieceF K K' β βh ν y).2.2.2 ∧
      HotReg 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 ∧
      0 < aEll βh y ∧ aEll βh y < aR βh y ∧ aR βh y ≤ 2 ∧
      800 * β * coldQ ν y.2.2.2.1 (cutZ βh * y.2.2.2.2) < 1 / 2 := by
  obtain ⟨βI, hI⟩ := input_factsF hF
  obtain ⟨βU, hU⟩ := hF.cold_region_edge_unif (|innerC0| + 1) (10 ^ 4)
  refine ⟨max βI βU, fun β hβ βh hβh hh ν hν y hy hG => ?_⟩
  have hβI : βI ≤ β := le_trans (le_max_left _ _) hβ
  have hβU : βU ≤ β := le_trans (le_max_right _ _) hβ
  have I := hI β hβI βh hβh hh ν hν
  have S := I.S
  have hb := S.β_pos
  have hν0 : 0 < ν := by linarith [hν.1]
  have hZh := S.Z_pos
  have hZg := S.Z_ge
  obtain ⟨h1, h2, hz, ha, -, hθw⟩ := I.box_mem hy
  have ha0 : 0 < y.2.2.2.1 := S.a_pos ha
  have hP : 0 < Pstar y.2.2.2.1 := Pstar_pos ha0
  have hμ := I.hμ _ ha _ hz
  have hreg := I.hotBox.reg ha hμ.1 hμ.2 h1 h2
  obtain ⟨hHode, -, -, -, -, -, _, hHpos, -⟩ := hotSol_spec hreg
  have hMid := zoneAt_spec hreg
  unfold ZoneOut at hMid
  obtain ⟨hMsol, -, -, -, -, hMpt, -, -⟩ := hMid
  have hzw : |y.2.2.1 - innerC0| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have haw : |y.2.2.2.1 - mAc K K' β ν| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hq : coldQ ν y.2.2.2.1 (cutZ βh * y.2.2.2.2) ≤ 10 ^ 4 / β ^ 6 := S.hq _ ha _ hθw
  have hc_abs : |innerC0 + (cutZ βh - cutZ β)| ≤ |innerC0| + 1 := by
    have hcd : |cutZ βh - cutZ β| ≤ 1 / 2 := by
      have : cutZ βh - cutZ β = 6 * (log βh - log β) := by unfold cutZ; ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      linarith
    linarith [abs_add_le innerC0 (cutZ βh - cutZ β)]
  obtain ⟨hCsol, -⟩ := coldSol_spec (hU _ hc_abs β hβU ν hν _ _ _
    (by rw [acRoot_congr K K' ν (innerC0 + (cutZ βh - cutZ β)) innerC0]; exact haw)
    (by rw [add_sub_add_right_eq_sub]; exact hzw) hq)
  have hCsol' : ColdRegionSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β y.2.2.2.1
      (y.2.2.1 + (cutZ βh - cutZ β)) (cutZ βh * y.2.2.2.2)
      (cPieceF K K' β βh ν y).1 (cPieceF K K' β βh ν y).2.1
      (cPieceF K K' β βh ν y).2.2.1 (cPieceF K K' β βh ν y).2.2.2 := hCsol
  obtain ⟨hCode, hU0, hU'0, hw'0, hwℓ, -, hCfuel, -, -⟩ := hCsol'
  have hell_eq : ellC (innerC0 + (cutZ βh - cutZ β)) β y.2.2.2.1 = aEll βh y := by
    unfold ellC aEll ellZ; ring_nf
  have hmu_eq : muK K ν (innerC0 + (cutZ βh - cutZ β)) y.2.2.2.1 (y.2.2.1 + (cutZ βh - cutZ β)) =
      mMu K ν y.2.2.2.1 y.2.2.1 := by rw [muK_shift]; rfl
  rw [hell_eq] at hCode hwℓ hCfuel
  rw [hmu_eq] at hCode
  -- Interfaces
  have hPc := (S.hPwin _ ha).1
  have hZP : cutZ βh + 2 ≤ Pstar y.2.2.2.1 := by
    have h7 : cutZ βh ≤ cutZ βh ^ 7 := by
      calc cutZ βh = cutZ βh ^ 1 := (pow_one _).symm
        _ ≤ cutZ βh ^ 7 := pow_le_pow_right₀ S.Z_one (by norm_num)
    have h3 := S.hPc₁
    have hac := S.ac_ge
    have h4 : β * 10 ^ 6 ≤ β * mAc K K' β ν := mul_le_mul_of_nonneg_left hac hb.le
    linarith [S.hbig]
  have hc := innerC0_bounds
  have hℓ0 : 0 < aEll βh y := by
    unfold aEll ellZ
    have : (cutZ βh + innerC0) / Pstar y.2.2.2.1 < 1 := by rw [div_lt_one hP]; linarith
    linarith
  have hℓR : aEll βh y < aR βh y := by
    unfold aEll ellZ aR hotR
    have : 0 < (cutZ βh + innerC0) / Pstar y.2.2.2.1 + (cutZ βh - innerC0) / Pstar y.2.2.2.1 :=
      add_pos (div_pos (by linarith) hP) (div_pos (by linarith) hP)
    linarith
  have hR2 : aR βh y ≤ 2 := by
    unfold aR hotR
    have : (cutZ βh - innerC0) / Pstar y.2.2.2.1 ≤ 1 := by rw [div_le_one hP]; linarith
    linarith
  -- Extract G₁ = G₂ = G₃ = G₄ = G₅ = 0 from `Gt y = 0`
  have hG4 : (matchDataF K K' β βh ν).G4 y = 0 := congrArg Prod.fst hG
  have hG5 : (matchDataF K K' β βh ν).G5 y = 0 := congrArg (fun p : V5 => p.2.1) hG
  have hG2' : cutZ βh * (matchDataF K K' β βh ν).G2 y = 0 := congrArg (fun p : V5 => p.2.2.1) hG
  have hG2 : (matchDataF K K' β βh ν).G2 y = 0 := (mul_eq_zero.mp hG2').resolve_left hZh.ne'
  have hG1 : (matchDataF K K' β βh ν).G1 y = 0 := congrArg (fun p : V5 => p.2.2.2.1) hG
  have hG3' : (matchDataF K K' β βh ν).G3 y / cutZ βh = 0 :=
    congrArg (fun p : V5 => p.2.2.2.2) hG
  have hG3 : (matchDataF K K' β βh ν).G3 y = 0 := (div_eq_zero_iff.mp hG3').resolve_right hZh.ne'
  -- Interface matching at `ℓ` and `R`
  have hxi : 0 < xiM innerC0 y.2.2.2.1 y.2.2.1 := by
    unfold xiM
    have h3 : -1 / Pstar y.2.2.2.1 ≤ (y.2.2.1 - innerC0) / Pstar y.2.2.2.1 :=
      div_le_div_of_nonneg_right (by linarith [(abs_le.mp hzw).1]) hP.le
    have h4 : 1 / Pstar y.2.2.2.1 < 1 := by rw [div_lt_one hP]; linarith
    rw [neg_div] at h3; linarith
  have h400 : (400 : ℝ) ≤ y.2.2.2.1 := by linarith [S.ac_ge, ha.1]
  have hk := (ColdFamily.edge_ivp_regime hF (c₀ := innerC0) (a := y.2.2.2.1) (z := y.2.2.1)
    (T := 0) hν h400 hzw le_rfl (by positivity)).1
  have hUℓ : 0 < (cPieceF K K' β βh ν y).1 (aEll βh y) :=
    (hCfuel (aEll βh y) ⟨hℓ0.le, le_rfl⟩).1
  have hmZ : -cutZ βh ∈ Icc (-cutZ βh) (cutZ βh) := ⟨le_rfl, by linarith⟩
  have hl2 : 0 < 1 + (matchDataF K K' β βh ν).l2 y := by
    have hv := (I.values hy).1
    have hsm : 10 ^ 25 * (mAc K K' β ν * cutZ βh ^ 2 / Pstar (mAc K K' β ν)) ≤ 1 / 100 := by
      have h1' := S.small
      have hZ5 : 1 ≤ cutZ βh ^ 5 := one_le_pow₀ S.Z_one
      have := le_mul_of_one_le_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 25) S.ε_pos.le) hZ5
      linarith
    have hne : |(matchDataF K K' β βh ν).l2 y| ≤ 1 / 100 := by
      have := abs_nonneg ((matchDataF K K' β βh ν).l1 y)
      have := abs_nonneg ((matchDataF K K' β βh ν).l3 y)
      have := abs_nonneg ((matchDataF K K' β βh ν).e2 y)
      have := abs_nonneg ((matchDataF K K' β βh ν).dEta y)
      linarith
    linarith [(abs_le.mp hne).1]
  have hmℓ := match_cold_middleF hG1 hG2 hG3 hG4 hb hν0 ha0 (by linarith [h1.1])
    (by linarith [hz.1]) hxi hk hUℓ (hMpt (-cutZ βh) hmZ).1 (hMpt (-cutZ βh) hmZ).2.1 hl2 hwℓ
  have hmR := match_middle_hot hreg
  -- Physical ODE on `[0, ∞)` via `glue3_phys`
  have hCphys : ∀ ξ ∈ Icc 0 (aEll βh y), PhysODE y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) ν
      (fun ξ => β * ν * (cPieceF K K' β βh ν y).1 ξ)
      (fun ξ => β * ν * (cPieceF K K' β βh ν y).2.1 ξ)
      (cPieceF K K' β βh ν y).2.2.1 (cPieceF K K' β βh ν y).2.2.2 ξ := by
    intro ξ hξ
    obtain ⟨c1, c2, c3, c4⟩ := hCode ξ hξ
    refine ⟨c1.const_mul _, (c2.const_mul _).congr_deriv ?_, c3, c4.congr_deriv ?_⟩
    · field_simp
    · field_simp
  have hMphys : ∀ ξ ∈ Icc (aEll βh y) (aR βh y), PhysODE y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) ν
      (fun ξ => (mPiece K βh ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)))
      (fun ξ => Pstar y.2.2.2.1 * (mPiece K βh ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)))
      (fun ξ => log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
        (mPiece K βh ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) +
        (mPiece K βh ν y).2.2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)))
      (fun ξ => Pstar y.2.2.2.1 * (-(mPiece K βh ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) +
        (mPiece K βh ν y).2.2.2 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)))) ξ := by
    intro ξ hξ
    refine middle_phys hP hν0 hMsol ⟨?_, ?_⟩
    · have h1' : innerC0 + Pstar y.2.2.2.1 * (aEll βh y - 1) = -cutZ βh := by
        unfold aEll ellZ; field_simp; ring
      have h2' := mul_le_mul_of_nonneg_left (sub_le_sub_right hξ.1 1) hP.le
      linarith
    · have h1' : innerC0 + Pstar y.2.2.2.1 * (aR βh y - 1) = cutZ βh := by
        unfold aR hotR; field_simp; ring
      have h2' := mul_le_mul_of_nonneg_left (sub_le_sub_right hξ.2 1) hP.le
      linarith
  have hode := glue3_phys hℓ0 hℓR hCphys hMphys hHode hmℓ hmR
  -- Positivity on `[0, ∞)`
  have hfpos : ∀ ξ ≥ 0, 0 < asmFF K K' β βh ν y ξ := by
    intro ξ hξ
    rcases le_or_gt ξ (aEll βh y) with hle | hgt
    · rw [(asmFF_cold hle).1]
      exact mul_pos (mul_pos hb hν0) (hCfuel ξ ⟨hξ, hle⟩).1
    · rcases le_or_gt ξ (aR βh y) with hle2 | hgt2
      · rw [(asmFF_mid hgt hle2).1]
        refine (hMpt _ ⟨?_, ?_⟩).1
        · have h1' : innerC0 + Pstar y.2.2.2.1 * (aEll βh y - 1) = -cutZ βh := by
            unfold aEll ellZ; field_simp; ring
          have h2' := mul_le_mul_of_nonneg_left (sub_le_sub_right hgt.le 1) hP.le; linarith
        · have h1' : innerC0 + Pstar y.2.2.2.1 * (aR βh y - 1) = cutZ βh := by
            unfold aR hotR; field_simp; ring
          have h2' := mul_le_mul_of_nonneg_left (sub_le_sub_right hle2 1) hP.le; linarith
      · rw [(asmFF_hot hℓR.le hgt2).1]
        exact hHpos ξ hgt2.le
  -- Centroid vanishes on `[0, 2]`
  have hcent : ∫ ξ in (0 : ℝ)..2, (ξ - 1) * (1 / ν * exp (asmWF K K' β βh ν y ξ) *
      asmFF K K' β βh ν y ξ) = 0 := by
    let g : ℝ → ℝ := fun ξ => (ξ - 1) * (1 / ν * exp (asmWF K K' β βh ν y ξ) * asmFF K K' β βh ν y ξ)
    have hgc : ContinuousOn g (Icc 0 2) := fun ξ hξ =>
      ((continuousAt_id.sub continuousAt_const).mul
        ((continuousAt_const.mul (hode ξ hξ.1).2.2.1.continuousAt.rexp).mul
          (hode ξ hξ.1).1.continuousAt)).continuousWithinAt
    have i1 : IntervalIntegrable g volume 0 (aEll βh y) :=
      (hgc.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hℓ0.le
    have i2 : IntervalIntegrable g volume (aEll βh y) (aR βh y) :=
      (hgc.mono (Icc_subset_Icc hℓ0.le hR2)).intervalIntegrable_of_Icc hℓR.le
    have i3 : IntervalIntegrable g volume (aR βh y) 2 :=
      (hgc.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hR2
    have hsplit : (∫ ξ in (0 : ℝ)..2, g ξ) = (∫ ξ in (0 : ℝ)..aEll βh y, g ξ) +
        (∫ ξ in (aEll βh y)..(aR βh y), g ξ) + ∫ ξ in (aR βh y)..2, g ξ := by
      rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
        intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3]
    have icold : ∫ ξ in (0 : ℝ)..aEll βh y, g ξ =
        cGF K K' ν β βh y.2.2.2.1 y.2.2.1 (cutZ βh * y.2.2.2.2) := by
      rw [cGF_eq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ hξ => ?_
      rw [uIcc_of_le hℓ0.le] at hξ
      simp only [g, (asmFF_cold hξ.2).1, (asmFF_cold hξ.2).2.2.1, cPieceF]
      field_simp
    have imid : ∫ ξ in (aEll βh y)..(aR βh y), g ξ =
        zMid 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 := by
      unfold zMid
      rw [← middle_centroid hP hν0]
      refine intervalIntegral.integral_congr fun ξ hξ => ?_
      rw [uIcc_of_le hℓR.le] at hξ
      rcases eq_or_lt_of_le hξ.1 with rfl | hgt
      · simp only [g, (asmFF_cold le_rfl).1, (asmFF_cold le_rfl).2.2.1, hmℓ.1, hmℓ.2.2.1]; rfl
      · simp only [g, (asmFF_mid hgt hξ.2).1, (asmFF_mid hgt hξ.2).2.2.1]; rfl
    have ihot : ∫ ξ in (aR βh y)..2, g ξ =
        hotCent 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 := by
      unfold hotCent
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ hξ => ?_
      rw [uIcc_of_le hR2] at hξ
      rcases eq_or_lt_of_le hξ.1 with rfl | hgt
      · simp only [g, (asmFF_mid hℓR le_rfl).1, (asmFF_mid hℓR le_rfl).2.2.1]
        have hm1 : (mPiece K βh ν y).1 (innerC0 + Pstar y.2.2.2.1 * (aR βh y - 1)) =
            (hotSol 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1).1 (aR βh y) :=
          hmR.1
        have hm3 : log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
              (mPiece K βh ν y).1 (innerC0 + Pstar y.2.2.2.1 * (aR βh y - 1)) +
              (mPiece K βh ν y).2.2.1 (innerC0 + Pstar y.2.2.2.1 * (aR βh y - 1)) =
            (hotSol 1000 innerC0 βh ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1).2.2.1 (aR βh y) :=
          hmR.2.2.1
        rw [hm3, hm1]; ring
      · simp only [g, (asmFF_hot hℓR.le hgt).1, (asmFF_hot hℓR.le hgt).2.2.1, hPiece]; ring
    rw [show (∫ ξ in (0 : ℝ)..2, (ξ - 1) * (1 / ν * exp (asmWF K K' β βh ν y ξ) *
        asmFF K K' β βh ν y ξ)) = ∫ ξ in (0 : ℝ)..2, g ξ from rfl, hsplit, icold, imid, ihot]
    have eG5 : (matchDataF K K' β βh ν).G5 y = mG5F K K' β βh ν y := by
      show y.1 * (y.2.1 - innerC0) + innerC0 + (mG5F K K' β βh ν y - (y.1 * (y.2.1 - innerC0) +
        innerC0)) = _; ring
    change mG5F K K' β βh ν y = 0
    rw [← eG5]; exact hG5
  -- Cold correction smallness `800 β q < 1/2`
  have hq_half : 800 * β * coldQ ν y.2.2.2.1 (cutZ βh * y.2.2.2.2) < 1 / 2 := by
    have hβ28 : (10 : ℝ) ^ 28 ≤ β := by
      have h7 : (1 : ℝ) ≤ cutZ βh ^ 7 := one_le_pow₀ S.Z_one
      linarith [S.hbig]
    have h1' : 800 * β * coldQ ν y.2.2.2.1 (cutZ βh * y.2.2.2.2) ≤ 800 * β * (10 ^ 4 / β ^ 6) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have h2' : 800 * β * (10 ^ 4 / β ^ 6) = 8 * 10 ^ 6 / β ^ 5 := by field_simp [hb.ne']; ring
    have h3' : 8 * 10 ^ 6 / β ^ 5 < 1 / 2 := by
      rw [div_lt_div_iff₀ (pow_pos hb 5) two_pos]
      have : (10 : ℝ) ^ 28 ≤ β ^ 5 := hβ28.trans (le_self_pow₀ (by linarith) (by norm_num))
      linarith
    linarith
  have h0_cold := asmFF_cold (K := K) (K' := K') (β := β) (βh := βh) (ν := ν) (y := y) hℓ0.le
  refine ⟨hode, ?_, ?_, ?_, hfpos, hcent, hCsol, hreg, hℓ0, hℓR, hR2, hq_half⟩
  · rw [h0_cold.1, hU0, mul_one]
  · rw [h0_cold.2.1, hU'0, mul_zero]
  · rw [h0_cold.2.2.2, hw'0]

/-! ### Section 3: Local constancy and complete Lemma `cutv3:overlap` (`paper.txt:2597–2716`) -/

/-- For ANY solution of `PhysODE a μ ν` on `[0, ∞)` with `w'(0) = 0` and `f > 0`, the reaction
reduces the temperature slope everywhere on `[0, ∞)`: `w'(ξ) ≤ W'(ξ)` (`paper.txt:2660–2663`). -/
lemma physODE_w'_le_Wd {a μ ν : ℝ} {f f' w w' : ℝ → ℝ} (hν : 0 < ν)
    (hode : ∀ ξ ≥ 0, PhysODE a μ ν f f' w w' ξ) (hw'0 : w' 0 = 0)
    (hfpos : ∀ ξ ≥ 0, 0 < f ξ) : ∀ ξ ≥ 0, w' ξ ≤ Wd a ξ := by
  intro ξ hξ
  let g : ℝ → ℝ := fun t => exp (-(a * t ^ 2 / 2)) * (Wd a t - w' t)
  have hgd : ∀ t ∈ Icc 0 ξ, HasDerivAt g (exp (-(a * t ^ 2 / 2)) * (1 / ν * exp (w t) * f t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => -(a * s ^ 2 / 2)) (-(a * t)) t := by
      have := (((hasDerivAt_id' t).pow 2).const_mul a |>.div_const 2).neg
      refine this.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun s => Wd a s - w' s)
        (a * t * (Wd a t - w' t) + 1 / ν * exp (w t) * f t) t := by
      refine ((hasDerivAt_Wd a t).sub (hode t ht.1).2.2.2).congr_deriv ?_; ring
    refine (h1.exp.mul h2).congr_deriv ?_; ring
  have hg_mono := sub_le_sub_of_hasDerivAt_le (φ := fun _ => (0 : ℝ)) (φ' := fun _ => 0)
    (ψ := g) (ψ' := fun t => exp (-(a * t ^ 2 / 2)) * (1 / ν * exp (w t) * f t)) hξ
    (fun t _ => hasDerivAt_const t 0) hgd fun t ht => by
      have := hfpos t ht.1; positivity
  have hg0 : g 0 = 0 := by simp [g, Wd_zero, hw'0]
  rw [sub_self, hg0, sub_zero] at hg_mono
  have hpos : 0 < exp (-(a * ξ ^ 2 / 2)) := exp_pos _
  have hdiff : 0 ≤ Wd a ξ - w' ξ := nonneg_of_mul_nonneg_right hg_mono hpos
  linarith

set_option maxHeartbeats 4000000 in
/-- **Local constancy of the assembled matching solution in the cut `βh`** (`paper.txt:2627–2712`):
around EVERY admissible cut `βh₁ ∈ Icc (β * exp (-1/12)) (β * exp (1/12))`, there is an open
neighborhood `U ∈ 𝓝 βh₁` such that for every admissible `βh₂ ∈ U` (whether `βh₂ < βh₁` or
`βh₂ > βh₁`), the unique matching zero `mZeroF K K' β βh₂ ν` has the EXACT SAME assembled profile
`(asmFF, asmFF', asmWF, asmWF')` on `[0, ∞)` and the same `(a, η_z, μ)` as at `βh₁`! -/
theorem cut_locally_constant (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ βh₁ ∈ Icc (β * exp (-(1 / 12 : ℝ))) (β * exp (1 / 12 : ℝ)),
      ∀ᶠ βh₂ in 𝓝 βh₁,
        βh₂ ∈ Icc (β * exp (-(1 / 12 : ℝ))) (β * exp (1 / 12 : ℝ)) →
        (mZeroF K K' β βh₂ ν).2.2.1 = (mZeroF K K' β βh₁ ν).2.2.1 ∧
        (mZeroF K K' β βh₂ ν).2.2.2.1 = (mZeroF K K' β βh₁ ν).2.2.2.1 ∧
        (∀ ξ ≥ 0,
          asmFF K K' β βh₂ ν (mZeroF K K' β βh₂ ν) ξ =
            asmFF K K' β βh₁ ν (mZeroF K K' β βh₁ ν) ξ ∧
          asmFF' K K' β βh₂ ν (mZeroF K K' β βh₂ ν) ξ =
            asmFF' K K' β βh₁ ν (mZeroF K K' β βh₁ ν) ξ ∧
          asmWF K K' β βh₂ ν (mZeroF K K' β βh₂ ν) ξ =
            asmWF K K' β βh₁ ν (mZeroF K K' β βh₁ ν) ξ ∧
          asmWF' K K' β βh₂ ν (mZeroF K K' β βh₂ ν) ξ =
            asmWF' K K' β βh₁ ν (mZeroF K K' β βh₁ ν) ξ) := by
  obtain ⟨βA, hA⟩ := assembled_profileF hF
  obtain ⟨βI, hI⟩ := input_factsF hF
  obtain ⟨βU, hU⟩ := hF.cold_region_edge_unif (|innerC0| + 1) (10 ^ 4)
  refine ⟨max (max βA βI) (max βU 2), fun β hβ ν hν βh₁ hβh₁ => ?_⟩
  have hβA : βA ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβI : βI ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβU : βU ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβ2 : 2 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  have hb0 : 0 < β := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  have hadm : ∀ b ∈ Icc (β * exp (-(1 / 12 : ℝ))) (β * exp (1 / 12 : ℝ)),
      0 < b ∧ |log b - log β| ≤ 1 / 12 := by
    intro b hb
    have hbpos : 0 < b := lt_of_lt_of_le (mul_pos hb0 (exp_pos _)) hb.1
    refine ⟨hbpos, abs_le.mpr ⟨?_, ?_⟩⟩
    · have h1 := Real.log_le_log (mul_pos hb0 (exp_pos _)) hb.1
      rw [Real.log_mul hb0.ne' (exp_pos _).ne', Real.log_exp] at h1; linarith
    · have h2 := Real.log_le_log hbpos hb.2
      rw [Real.log_mul hb0.ne' (exp_pos _).ne', Real.log_exp] at h2; linarith
  obtain ⟨hβh₁0, hlog₁⟩ := hadm βh₁ hβh₁
  have I₁ := hI β hβI βh₁ hβh₁0 hlog₁ ν hν
  have H₁ := I₁.matchHyp
  obtain ⟨hy₁, hG₁, hdist₁, _⟩ := mZeroF_spec_of_hyp H₁
  set y₁ := mZeroF K K' β βh₁ ν with hy₁_def
  obtain ⟨hode₁, hf₁0, hf₁'0, hw₁'0, hf₁pos, hcent₁, hC₁, hreg₁, hℓ₁0, hℓ₁R, hR₁2, hq₁half⟩ :=
    hA β hβA βh₁ hβh₁0 hlog₁ ν hν y₁ hy₁ hG₁
  set f₁ := asmFF K K' β βh₁ ν y₁ with hf₁_def
  set f₁' := asmFF' K K' β βh₁ ν y₁ with hf₁'_def
  set w₁ := asmWF K K' β βh₁ ν y₁ with hw₁_def
  set w₁' := asmWF' K K' β βh₁ ν y₁ with hw₁'_def
  set a₁ := y₁.2.2.2.1 with ha₁_def
  set z₁ := y₁.2.2.1 with hz₁_def
  set μ₁ := mMu K ν a₁ z₁ with hμ₁_def
  set P₁ := Pstar a₁ with hP₁_def
  have ha₁0 : 0 < a₁ := I₁.S.a_pos (I₁.box_mem hy₁).2.2.2.1
  have hP₁0 : 0 < P₁ := Pstar_pos ha₁0
  have hZ₁0 : 0 < cutZ βh₁ := I₁.S.Z_pos
  have hH₁ := hotSol_spec hreg₁
  obtain ⟨hstrict_w, hstrict_f⟩ := hotRegionSol_strict_class hreg₁ hH₁
  -- Recut parameters as a continuous function of `βh₂`
  let ℓ₂f : ℝ → ℝ := fun b => ellZ innerC0 (cutZ b) a₁
  let R₂f : ℝ → ℝ := fun b => hotR innerC0 b a₁
  let lam₂f : ℝ → ℝ := fun b => exp ((f₁ (R₂f b) + w₁ (R₂f b) - log (ν * P₁ ^ 2 / 2)) / 2)
  let s₂f : ℝ → ℝ := fun b => cutZ b - thetaInv (f₁ (R₂f b)) / lam₂f b
  let y₂f : ℝ → V5 := fun b => (lam₂f b, s₂f b, z₁, a₁, w₁ (ℓ₂f b) / cutZ b)
  -- Values at `b = βh₁`: `y₂f βh₁ = y₁`!
  have hℓ₂_self : ℓ₂f βh₁ = aEll βh₁ y₁ := rfl
  have hR₂_self : R₂f βh₁ = aR βh₁ y₁ := rfl
  have hf₁_R₁ : f₁ (aR βh₁ y₁) = hotA βh₁ y₁.1 y₁.2.1 := by
    have hmR := match_middle_hot hreg₁
    rw [hf₁_def, (asmFF_mid hℓ₁R le_rfl).1]
    exact hmR.1.trans hH₁.2.1
  have hw₁_R₁ : w₁ (aR βh₁ y₁) = hotwp ν a₁ βh₁ y₁.1 y₁.2.1 := by
    have hmR := match_middle_hot hreg₁
    rw [hw₁_def, (asmFF_mid hℓ₁R le_rfl).2.2.1]
    exact hmR.2.2.1.trans hH₁.2.2.1
  have hlam₁0 : 0 < y₁.1 := by linarith [(abs_le.mp hy₁.1).1]
  have hlam₂_self : lam₂f βh₁ = y₁.1 := by
    simp only [lam₂f, hR₂_self, hf₁_R₁, hw₁_R₁, hotwp, hotq]
    have hA_eq : ν * P₁ ^ 2 * (y₁.1 ^ 2 * exp (-hotA βh₁ y₁.1 y₁.2.1) / 2) =
        (ν * P₁ ^ 2 / 2) * (y₁.1 ^ 2 * exp (-hotA βh₁ y₁.1 y₁.2.1)) := by ring
    rw [hA_eq, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (pow_pos hlam₁0 2).ne' (exp_pos _).ne', Real.log_pow, Real.log_exp]
    push_cast
    rw [show (hotA βh₁ y₁.1 y₁.2.1 + (log (ν * P₁ ^ 2 / 2) + (2 * log y₁.1 + -hotA βh₁ y₁.1 y₁.2.1)) -
      log (ν * P₁ ^ 2 / 2)) / 2 = log y₁.1 by ring, exp_log hlam₁0]
  have hs₂_self : s₂f βh₁ = y₁.2.1 := by
    simp only [s₂f, hR₂_self, hf₁_R₁, hlam₂_self, hotA, thetaInv_innerTheta]
    field_simp [hlam₁0.ne']; ring
  have hw₁_ℓ₁ : w₁ (aEll βh₁ y₁) = cutZ βh₁ * y₁.2.2.2.2 := by
    rw [hw₁_def, (asmFF_cold le_rfl).2.2.1]
    have h1 := hC₁.2.2.2.2.1
    have hell_eq : ellC (innerC0 + (cutZ βh₁ - cutZ β)) β a₁ = aEll βh₁ y₁ := by
      unfold ellC aEll ellZ; rw [ha₁_def]; ring
    rwa [hell_eq] at h1
  -- Continuity of `ℓ₂f, R₂f, lam₂f, s₂f, w₁ ∘ ℓ₂f` at `βh₁`
  have hc_Z : ContinuousAt cutZ βh₁ :=
    continuousAt_const.mul (Real.continuousAt_log hβh₁0.ne')
  have hc_ℓ : ContinuousAt ℓ₂f βh₁ :=
    continuousAt_const.sub ((hc_Z.add continuousAt_const).div_const P₁)
  have hc_R : ContinuousAt R₂f βh₁ :=
    continuousAt_const.add ((hc_Z.sub continuousAt_const).div_const P₁)
  have hc_fR : ContinuousAt (fun b => f₁ (R₂f b)) βh₁ :=
    (hode₁ (R₂f βh₁) (by linarith)).1.continuousAt.comp hc_R
  have hc_wR : ContinuousAt (fun b => w₁ (R₂f b)) βh₁ :=
    (hode₁ (R₂f βh₁) (by linarith)).2.2.1.continuousAt.comp hc_R
  have hc_wℓ : ContinuousAt (fun b => w₁ (ℓ₂f b)) βh₁ :=
    (hode₁ (ℓ₂f βh₁) hℓ₁0.le).2.2.1.continuousAt.comp hc_ℓ
  have hc_lam : ContinuousAt lam₂f βh₁ :=
    (((hc_fR.add hc_wR).sub continuousAt_const).div_const 2).rexp
  have hc_s : ContinuousAt s₂f βh₁ := by
    have hth : ContinuousAt thetaInv (f₁ (R₂f βh₁)) :=
      (hasDerivAt_thetaInv (hf₁pos (R₂f βh₁) (by linarith))).continuousAt
    exact hc_Z.sub ((ContinuousAt.comp (g := thetaInv) (f := fun b => f₁ (R₂f b)) hth hc_fR).div
      hc_lam (by rw [hlam₂_self]; exact hlam₁0.ne'))
  -- (A) `y₂f b` stays strictly inside `(matchDataF K K' β b ν).box` near `βh₁`.
  have hstrict_box : |y₁.1 - 1| < 1 / 10 ∧ |y₁.2.1| < 1 ∧ |z₁ - innerC0| < 1 ∧
      |a₁ - mAc K K' β ν| < 1 ∧ |w₁ (ℓ₂f βh₁) - mThcF K K' β βh₁ ν| < 1 := by
    obtain ⟨d1, d2, d3, d4, d5⟩ := le_dist5 y₁ (matchDataF K K' β βh₁ ν).yc
    have hκ : (matchDataF K K' β βh₁ ν).C * (matchDataF K K' β βh₁ ν).ε * cutZ βh₁ ^ 2 ≤ 1 / 10 ^ 9 :=
      H₁.κZ2
    have hdist₁' : dist y₁ (matchDataF K K' β βh₁ ν).yc ≤
        20 * ((matchDataF K K' β βh₁ ν).C * (matchDataF K K' β βh₁ ν).ε * cutZ βh₁) := hdist₁
    have hZ1 := I₁.S.Z_one
    have h20 : 20 * ((matchDataF K K' β βh₁ ν).C * (matchDataF K K' β βh₁ ν).ε * cutZ βh₁) < 1 / 20 := by
      have h1' : (matchDataF K K' β βh₁ ν).C * (matchDataF K K' β βh₁ ν).ε * cutZ βh₁ ≤
          (matchDataF K K' β βh₁ ν).C * (matchDataF K K' β βh₁ ν).ε * cutZ βh₁ ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) H₁.κ_nonneg
      linarith
    have h20Z : 20 * ((matchDataF K K' β βh₁ ν).C * (matchDataF K K' β βh₁ ν).ε * cutZ βh₁) *
        cutZ βh₁ < 1 / 2 := by
      have e : 20 * ((matchDataF K K' β βh₁ ν).C * (matchDataF K K' β βh₁ ν).ε * cutZ βh₁) *
          cutZ βh₁ = 20 * ((matchDataF K K' β βh₁ ν).C * (matchDataF K K' β βh₁ ν).ε *
            cutZ βh₁ ^ 2) := by ring
      rw [e]; linarith
    refine ⟨lt_of_le_of_lt (d1.trans hdist₁') (by linarith),
      lt_of_le_of_lt (by simpa [MatchInputs.yc] using d2.trans hdist₁') (by linarith),
      lt_of_le_of_lt (d3.trans hdist₁') (by linarith),
      lt_of_le_of_lt (d4.trans hdist₁') (by linarith), ?_⟩
    rw [hℓ₂_self, hw₁_ℓ₁]
    have e : cutZ βh₁ * y₁.2.2.2.2 - mThcF K K' β βh₁ ν =
        cutZ βh₁ * (y₁.2.2.2.2 - mThcF K K' β βh₁ ν / cutZ βh₁) := by
      field_simp [hZ₁0.ne']
    rw [e, abs_mul, abs_of_pos hZ₁0]
    have hd5' : |y₁.2.2.2.2 - mThcF K K' β βh₁ ν / cutZ βh₁| ≤
        20 * ((matchDataF K K' β βh₁ ν).C * (matchDataF K K' β βh₁ ν).ε * cutZ βh₁) :=
      d5.trans hdist₁'
    have := mul_le_mul_of_nonneg_left hd5' hZ₁0.le
    linarith
  have hev_box : ∀ᶠ b in 𝓝 βh₁,
      |lam₂f b - 1| ≤ 1 / 10 ∧ |s₂f b| ≤ 1 ∧ |w₁ (ℓ₂f b) - mThcF K K' β b ν| ≤ 1 ∧
      0 < ℓ₂f b ∧ ℓ₂f b < R₂f b ∧ R₂f b ≤ 2 ∧ 0 < lam₂f b ∧ 0 < cutZ b := by
    have h1 := ((hc_lam.sub (continuousAt_const (y := (1 : ℝ)))).abs).eventually
      (Iio_mem_nhds (by change |lam₂f βh₁ - 1| < 1 / 10; rw [hlam₂_self]; exact hstrict_box.1))
    have h2 := hc_s.abs.eventually
      (Iio_mem_nhds (by change |s₂f βh₁| < 1; rw [hs₂_self]; exact hstrict_box.2.1))
    have hc_thc : ContinuousAt (fun b => mThcF K K' β b ν) βh₁ :=
      continuousAt_const.sub hc_Z
    have h3 := ((hc_wℓ.sub hc_thc).abs).eventually (Iio_mem_nhds hstrict_box.2.2.2.2)
    have h4 := hc_ℓ.eventually (Ioi_mem_nhds (by rw [hℓ₂_self]; exact hℓ₁0))
    have h5 := (hc_R.sub hc_ℓ).eventually
      (Ioi_mem_nhds (by change 0 < R₂f βh₁ - ℓ₂f βh₁; rw [hℓ₂_self, hR₂_self]; linarith))
    have h6 : ∀ᶠ b in 𝓝 βh₁, R₂f b < 2 := by
      have hR₁_lt2 : aR βh₁ y₁ < 2 := by
        unfold aR hotR
        have hP_big : cutZ βh₁ + 2 ≤ P₁ := by
          have h7 : cutZ βh₁ ≤ cutZ βh₁ ^ 7 := by
            calc cutZ βh₁ = cutZ βh₁ ^ 1 := (pow_one _).symm
              _ ≤ cutZ βh₁ ^ 7 := pow_le_pow_right₀ I₁.S.Z_one (by norm_num)
          have h3' := I₁.S.hPc₁
          have h4' : β * 10 ^ 6 ≤ β * mAc K K' β ν := mul_le_mul_of_nonneg_left I₁.S.ac_ge hb0.le
          have h5' := (I₁.S.hPwin _ (I₁.box_mem hy₁).2.2.2.1).1
          linarith [I₁.S.hbig]
        have : (cutZ βh₁ - innerC0) / P₁ < 1 := by rw [div_lt_one hP₁0]; linarith [innerC0_bounds]
        linarith
      exact hc_R.eventually (Iio_mem_nhds (by rw [hR₂_self]; exact hR₁_lt2))
    have h7 := hc_lam.eventually (Ioi_mem_nhds (by rw [hlam₂_self]; exact hlam₁0))
    have h8 := hc_Z.eventually (Ioi_mem_nhds hZ₁0)
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8] with b b1 b2 b3 b4 b5 b6 b7 b8
    exact ⟨b1.le, b2.le, b3.le, b4, by change 0 < R₂f b - ℓ₂f b at b5; linarith, b6.le, b7, b8⟩
  -- (B) Cold uniqueness class on `[0, ℓ₂f b]` for `b` near `βh₁` (BOTH `ℓ₂ < ℓ₁` and `ℓ₂ > ℓ₁`!)
  have hw₁_le_Wd : ∀ ξ ≥ 0, w₁' ξ ≤ Wd a₁ ξ := physODE_w'_le_Wd hν0 hode₁ hw₁'0 hf₁pos
  have hc_depth : ContinuousAt (fun b => depth a₁ (ℓ₂f b) 0) βh₁ := by
    unfold depth
    exact ((hasDerivAt_Wint a₁ (ℓ₂f βh₁)).continuousAt.comp hc_ℓ).sub continuousAt_const
  have hφ₁0_lt1 : w₁ 0 - w₁ (ℓ₂f βh₁) + depth a₁ (ℓ₂f βh₁) 0 < 1 := by
    rw [hℓ₂_self, hw₁_ℓ₁, hw₁_def, (asmFF_cold hℓ₁0.le).2.2.1]
    have hφ1 := hC₁.2.2.2.2.2.1
    have hell_eq : ellC (innerC0 + (cutZ βh₁ - cutZ β)) β a₁ = aEll βh₁ y₁ := by
      unfold ellC aEll ellZ; rw [ha₁_def]; ring
    rw [hell_eq] at hφ1
    have h0 := (hφ1 0 ⟨le_rfl, hℓ₁0.le⟩).2
    unfold coldQ at hq₁half
    linarith
  have hev_cold : ∀ᶠ b in 𝓝 βh₁, w₁ 0 - w₁ (ℓ₂f b) + depth a₁ (ℓ₂f b) 0 ≤ 1 :=
    (((continuousAt_const.sub hc_wℓ).add hc_depth).eventually (Iio_mem_nhds hφ₁0_lt1)).mono
      fun _ h => h.le
  -- (C) Hot uniqueness class on `[R₂f b, ∞)` for `b` near `βh₁` (BOTH `R₂ ≥ R₁` and `R₂ < R₁`!)
  have hR₁_pos : 0 < aR βh₁ y₁ := by linarith
  have hhP₁ : hPiece K βh₁ ν y₁ = hotSol 1000 innerC0 βh₁ ν a₁ μ₁ y₁.1 y₁.2.1 := rfl
  have hw₁_R₁_eq : w₁' (aR βh₁ y₁) = (hPiece K βh₁ ν y₁).2.2.2 (aR βh₁ y₁) := by
    have hmR := match_middle_hot hreg₁
    rw [hw₁'_def, (asmFF_mid hℓ₁R le_rfl).2.2.2]
    exact hmR.2.2.2
  have hf₁'_R₁_eq : f₁' (aR βh₁ y₁) = (hPiece K βh₁ ν y₁).2.1 (aR βh₁ y₁) := by
    have hmR := match_middle_hot hreg₁
    rw [hf₁'_def, (asmFF_mid hℓ₁R le_rfl).2.1]
    exact hmR.2.1
  have hδ₁_pos : 0 < hotδ βh₁ := exp_pos _
  have htw_R₁ : (aR βh₁ y₁) ^ 2 * |w₁' (aR βh₁ y₁) - vA a₁ (aR βh₁ y₁)| < 3 / 4 * hotδ βh₁ := by
    rw [hw₁_R₁_eq, hhP₁]
    have h1 := hstrict_w (aR βh₁ y₁) le_rfl
    rw [le_div_iff₀ (sq_pos_of_pos hR₁_pos), mul_comm] at h1
    linarith
  have htf_R₁ : (aR βh₁ y₁) * |-f₁' (aR βh₁ y₁) / f₁ (aR βh₁ y₁) -
      rhoR ν a₁ μ₁ (fun t => exp (w₁ t)) (aR βh₁ y₁)| < 6 := by
    rw [hf₁'_R₁_eq, hf₁_R₁, hhP₁]
    have h1 := hstrict_f (aR βh₁ y₁) le_rfl
    have heq_f : (hotSol 1000 innerC0 βh₁ ν a₁ μ₁ y₁.1 y₁.2.1).1 (aR βh₁ y₁) =
        hotA βh₁ y₁.1 y₁.2.1 := hH₁.2.1
    have heq_w : (hotSol 1000 innerC0 βh₁ ν a₁ μ₁ y₁.1 y₁.2.1).2.2.1 (aR βh₁ y₁) =
        w₁ (aR βh₁ y₁) := by
      rw [hw₁_R₁]; exact hH₁.2.2.1
    rw [show rhoR ν a₁ μ₁ (fun t => exp (w₁ t)) (aR βh₁ y₁) =
        rhoR ν a₁ μ₁ (fun t => exp ((hotSol 1000 innerC0 βh₁ ν a₁ μ₁ y₁.1 y₁.2.1).2.2.1 t))
          (aR βh₁ y₁) by
      unfold rhoR Qf; dsimp only; rw [heq_w], ← heq_f]
    rw [le_div_iff₀ hR₁_pos, mul_comm] at h1
    linarith
  have hc_tw : ContinuousAt (fun x => x ^ 2 * |w₁' x - vA a₁ x|) (aR βh₁ y₁) :=
    (continuousAt_id.pow 2).mul
      (((hode₁ (aR βh₁ y₁) hR₁_pos.le).2.2.2.continuousAt.sub
        (hasDerivAt_vA ha₁0 (aR βh₁ y₁)).continuousAt).abs)
  have hc_tf : ContinuousAt (fun x => x * |-f₁' x / f₁ x -
      rhoR ν a₁ μ₁ (fun t => exp (w₁ t)) x|) (aR βh₁ y₁) := by
    have hcf1 := (hode₁ (aR βh₁ y₁) hR₁_pos.le).1.continuousAt
    have hcf1' := (hode₁ (aR βh₁ y₁) hR₁_pos.le).2.1.continuousAt
    have hcw1 := (hode₁ (aR βh₁ y₁) hR₁_pos.le).2.2.1.continuousAt
    have hc_rho : ContinuousAt (fun x => rhoR ν a₁ μ₁ (fun t => exp (w₁ t)) x) (aR βh₁ y₁) := by
      unfold rhoR Qf
      exact (((continuousAt_const.mul continuousAt_id).neg).div_const _).add
        (((continuousAt_const.mul (continuousAt_id.pow 2)).div_const _).add
          ((hcw1.rexp.sub continuousAt_const).div_const _)).sqrt
    exact continuousAt_id.mul
      (((hcf1'.neg.div hcf1 (hf₁pos (aR βh₁ y₁) hR₁_pos.le).ne').sub hc_rho).abs)
  have hnb_hot : ∀ᶠ x in 𝓝 (aR βh₁ y₁),
      x ^ 2 * |w₁' x - vA a₁ x| ≤ 3 / 4 * hotδ βh₁ ∧
      x * |-f₁' x / f₁ x - rhoR ν a₁ μ₁ (fun t => exp (w₁ t)) x| ≤ 6 :=
    ((hc_tw.eventually (Iio_mem_nhds htw_R₁)).and (hc_tf.eventually (Iio_mem_nhds htf_R₁))).mono
      fun _ h => ⟨h.1.le, h.2.le⟩
  obtain ⟨ηh, hηh0, hηh_ball⟩ := Metric.eventually_nhds_iff.mp hnb_hot
  have hc_δ : ContinuousAt hotδ βh₁ :=
    (((Real.continuousAt_log hβh₁0.ne').const_mul _).neg).rexp
  have hev_hot : ∀ᶠ b in 𝓝 βh₁, |R₂f b - aR βh₁ y₁| < ηh ∧ 3 / 4 * hotδ βh₁ ≤ hotδ b :=
    ((hc_R.sub (continuousAt_const (y := aR βh₁ y₁))).abs.eventually
      (Iio_mem_nhds (by change |R₂f βh₁ - aR βh₁ y₁| < ηh; rw [hR₂_self, sub_self, abs_zero]; exact hηh0))).and
      ((hc_δ.eventually (Ioi_mem_nhds (by linarith : 3 / 4 * hotδ βh₁ < hotδ βh₁))).mono
        fun _ h => h.le)
  -- Combine all three neighborhoods!
  filter_upwards [hev_box, hev_cold, hev_hot] with βh₂ hb_box hb_cold hb_hot hβh₂_mem
  obtain ⟨hβh₂0, hlog₂⟩ := hadm βh₂ hβh₂_mem
  obtain ⟨hlamb, hsb, hθb, hℓ₂0, hℓ₂R₂, hR₂2, hlam₂0, hZ₂0⟩ := hb_box
  have I₂ := hI β hβI βh₂ hβh₂0 hlog₂ ν hν
  have H₂ := I₂.matchHyp
  -- (1) `y₂f βh₂ ∈ (matchDataF K K' β βh₂ ν).box`
  have hy₂_box : y₂f βh₂ ∈ (matchDataF K K' β βh₂ ν).box := by
    refine ⟨hlamb, hsb, hy₁.2.2.1, hy₁.2.2.2.1, ?_⟩
    show |w₁ (ℓ₂f βh₂) / cutZ βh₂ - mThcF K K' β βh₂ ν / cutZ βh₂| ≤ 1 / cutZ βh₂
    rw [← sub_div, abs_div, abs_of_pos hZ₂0]
    exact div_le_div_of_nonneg_right hθb hZ₂0.le
  -- (2) Cold uniqueness on `[0, ℓ₂f βh₂]`
  have hθ₂_eq : cutZ βh₂ * (y₂f βh₂).2.2.2.2 = w₁ (ℓ₂f βh₂) := by
    show cutZ βh₂ * (w₁ (ℓ₂f βh₂) / cutZ βh₂) = _; field_simp [hZ₂0.ne']
  have hC₂_ex : ∃ U U' w w' : ℝ → ℝ,
      ColdRegionSol K K' ν (innerC0 + (cutZ βh₂ - cutZ β)) β a₁
        (z₁ + (cutZ βh₂ - cutZ β)) (w₁ (ℓ₂f βh₂)) U U' w w' ∧
      ColdRegionEdge K K' ν (innerC0 + (cutZ βh₂ - cutZ β)) β a₁
        (z₁ + (cutZ βh₂ - cutZ β)) (w₁ (ℓ₂f βh₂)) U U' w w' := by
    have hc₂ : |innerC0 + (cutZ βh₂ - cutZ β)| ≤ |innerC0| + 1 := by
      have hcd : |cutZ βh₂ - cutZ β| ≤ 1 / 2 := by
        have : cutZ βh₂ - cutZ β = 6 * (log βh₂ - log β) := by unfold cutZ; ring
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
      linarith [abs_add_le innerC0 (cutZ βh₂ - cutZ β)]
    exact hU _ hc₂ β hβU ν hν a₁ (z₁ + (cutZ βh₂ - cutZ β)) (w₁ (ℓ₂f βh₂))
      (by rw [acRoot_congr K K' ν (innerC0 + (cutZ βh₂ - cutZ β)) innerC0]; exact hy₁.2.2.2.1)
      (by rw [add_sub_add_right_eq_sub]; exact hy₁.2.2.1)
      (I₂.S.hq a₁ (I₁.box_mem hy₁).2.2.2.1 (w₁ (ℓ₂f βh₂)) hθb)
  obtain ⟨hC₂_sol, -⟩ := coldSol_spec hC₂_ex
  have hCI : ∀ ξ ∈ Icc 0 (ℓ₂f βh₂),
      (cPieceF K K' β βh₂ ν (y₂f βh₂)).1 ξ = f₁ ξ / (β * ν) ∧
      (cPieceF K K' β βh₂ ν (y₂f βh₂)).2.1 ξ = f₁' ξ / (β * ν) ∧
      (cPieceF K K' β βh₂ ν (y₂f βh₂)).2.2.1 ξ = w₁ ξ ∧
      (cPieceF K K' β βh₂ ν (y₂f βh₂)).2.2.2 ξ = w₁' ξ := by
    have hcP_eq : cPieceF K K' β βh₂ ν (y₂f βh₂) =
        coldSol K K' ν (innerC0 + (cutZ βh₂ - cutZ β)) β a₁ (z₁ + (cutZ βh₂ - cutZ β))
          (w₁ (ℓ₂f βh₂)) := by
      unfold cPieceF; simp only [y₂f]; rw [hθ₂_eq]
    rw [hcP_eq]
    set Uc := coldSol K K' ν (innerC0 + (cutZ βh₂ - cutZ β)) β a₁ (z₁ + (cutZ βh₂ - cutZ β))
      (w₁ (ℓ₂f βh₂))
    obtain ⟨hNode, -, -, -, -, -, -, -, huniqC⟩ := hC₂_sol
    have hell₂ : ellC (innerC0 + (cutZ βh₂ - cutZ β)) β a₁ = ℓ₂f βh₂ := by
      unfold ellC ℓ₂f ellZ; ring_nf
    have hmu₂ : muK K ν (innerC0 + (cutZ βh₂ - cutZ β)) a₁ (z₁ + (cutZ βh₂ - cutZ β)) = μ₁ := by
      rw [muK_shift]; rfl
    rw [hell₂, hmu₂] at hNode huniqC
    have hcls : ∀ ξ ∈ Icc 0 (ℓ₂f βh₂),
        0 ≤ w₁ ξ - (w₁ (ℓ₂f βh₂) - depth a₁ (ℓ₂f βh₂) ξ) ∧
        w₁ ξ - (w₁ (ℓ₂f βh₂) - depth a₁ (ℓ₂f βh₂) ξ) ≤ 1 := by
      intro ξ hξ
      have hφd : ∀ t ∈ Icc 0 (ℓ₂f βh₂),
          HasDerivAt (fun s => w₁ s - (w₁ (ℓ₂f βh₂) - depth a₁ (ℓ₂f βh₂) s))
            (w₁' t - Wd a₁ t) t := fun t ht => by
        refine ((hode₁ t ht.1).2.2.1.sub
          ((hasDerivAt_const t (w₁ (ℓ₂f βh₂))).sub (hasDerivAt_depth a₁ (ℓ₂f βh₂) t))).congr_deriv ?_
        ring
      have hφn : ∀ t ∈ Icc 0 (ℓ₂f βh₂), w₁' t - Wd a₁ t ≤ 0 := fun t ht => by
        linarith [hw₁_le_Wd t ht.1]
      have hlo := le_of_hasDerivAt_nonpos hφd hφn hξ.1 hξ.2 le_rfl
      have hhi := le_of_hasDerivAt_nonpos hφd hφn le_rfl hξ.1 hξ.2
      simp only [depth_self, sub_zero, sub_self] at hlo
      constructor <;> linarith
    have hode_sc : ∀ ξ ∈ Icc 0 (ℓ₂f βh₂),
        HasDerivAt (fun t => f₁ t / (β * ν)) (f₁' ξ / (β * ν)) ξ ∧
        HasDerivAt (fun t => f₁' t / (β * ν))
          ((a₁ * ξ * (f₁' ξ / (β * ν)) - (μ₁ - exp (w₁ ξ)) * (f₁ ξ / (β * ν))) / ν) ξ ∧
        HasDerivAt w₁ (w₁' ξ) ξ ∧
        HasDerivAt w₁' (a₁ * ξ * w₁' ξ - β * exp (w₁ ξ) * (f₁ ξ / (β * ν)) + 2 * a₁) ξ := by
      intro ξ hξ
      obtain ⟨o1, o2, o3, o4⟩ := hode₁ ξ hξ.1
      refine ⟨o1.div_const _, (o2.div_const _).congr_deriv (by field_simp [hb0.ne', hν0.ne']), o3,
        o4.congr_deriv (by field_simp [hb0.ne', hν0.ne'])⟩
    have huq := huniqC (fun t => f₁ t / (β * ν)) (fun t => f₁' t / (β * ν)) w₁ w₁' hode_sc
      (by rw [hf₁0]; field_simp [hb0.ne', hν0.ne']) (by rw [hf₁'0]; simp) hw₁'0 rfl hcls
    intro ξ hξ
    have h1 := (huq ξ hξ).1.symm
    have h3 := (huq ξ hξ).2.symm
    have h2 : Uc.2.1 ξ = f₁' ξ / (β * ν) :=
      deriv_eq_of_eqOn_Icc hℓ₂0 hξ (hNode ξ hξ).1 (hode_sc ξ hξ).1 fun t ht => (huq t ht).1.symm
    have h4 : Uc.2.2.2 ξ = w₁' ξ :=
      deriv_eq_of_eqOn_Icc hℓ₂0 hξ (hNode ξ hξ).2.2.1 (hode_sc ξ hξ).2.2.1 fun t ht => (huq t ht).2.symm
    exact ⟨h1, h2, h3, h4⟩
  -- (3) Hot uniqueness on `[R₂f βh₂, ∞)`
  have hreg₂ : HotReg 1000 innerC0 βh₂ ν a₁ μ₁ (lam₂f βh₂) (s₂f βh₂) :=
    I₂.hotBox.reg (I₁.box_mem hy₁).2.2.2.1 (I₂.hμ _ (I₁.box_mem hy₁).2.2.2.1 _
      (I₁.box_mem hy₁).2.2.1).1 (I₂.hμ _ (I₁.box_mem hy₁).2.2.2.1 _ (I₁.box_mem hy₁).2.2.1).2
      ⟨by linarith [(abs_le.mp hlamb).1], by linarith [(abs_le.mp hlamb).2]⟩
      ⟨(abs_le.mp hsb).1, (abs_le.mp hsb).2⟩
  have hH₂ := hotSol_spec hreg₂
  have hf₁_R₂ : f₁ (R₂f βh₂) = hotA βh₂ (lam₂f βh₂) (s₂f βh₂) := by
    unfold hotA
    have e : lam₂f βh₂ * (cutZ βh₂ - s₂f βh₂) = thetaInv (f₁ (R₂f βh₂)) := by
      simp only [s₂f]; field_simp [hlam₂0.ne']; ring
    rw [e, innerTheta_thetaInv (hf₁pos (R₂f βh₂) (by linarith))]
  have hw₁_R₂ : w₁ (R₂f βh₂) = hotwp ν a₁ βh₂ (lam₂f βh₂) (s₂f βh₂) := by
    unfold hotwp hotq
    rw [← hf₁_R₂]
    have hApos : 0 < ν * P₁ ^ 2 / 2 := by positivity
    have hl2 : lam₂f βh₂ ^ 2 = exp (f₁ (R₂f βh₂) + w₁ (R₂f βh₂) - log (ν * P₁ ^ 2 / 2)) := by
      simp only [lam₂f]; rw [← exp_nat_mul]; congr 1; push_cast; ring
    have e : ν * P₁ ^ 2 * (lam₂f βh₂ ^ 2 * exp (-f₁ (R₂f βh₂)) / 2) = exp (w₁ (R₂f βh₂)) := by
      rw [hl2]
      have e1 : exp (f₁ (R₂f βh₂) + w₁ (R₂f βh₂) - log (ν * P₁ ^ 2 / 2)) * exp (-f₁ (R₂f βh₂)) =
          exp (w₁ (R₂f βh₂)) / (ν * P₁ ^ 2 / 2) := by
        rw [← exp_add, show f₁ (R₂f βh₂) + w₁ (R₂f βh₂) - log (ν * P₁ ^ 2 / 2) + -f₁ (R₂f βh₂) =
          w₁ (R₂f βh₂) - log (ν * P₁ ^ 2 / 2) by ring, exp_sub, exp_log hApos]
      calc ν * P₁ ^ 2 * (exp (f₁ (R₂f βh₂) + w₁ (R₂f βh₂) - log (ν * P₁ ^ 2 / 2)) *
              exp (-f₁ (R₂f βh₂)) / 2)
          = (ν * P₁ ^ 2 / 2) * (exp (f₁ (R₂f βh₂) + w₁ (R₂f βh₂) - log (ν * P₁ ^ 2 / 2)) *
              exp (-f₁ (R₂f βh₂))) := by ring
        _ = (ν * P₁ ^ 2 / 2) * (exp (w₁ (R₂f βh₂)) / (ν * P₁ ^ 2 / 2)) := by rw [e1]
        _ = exp (w₁ (R₂f βh₂)) := by field_simp [hApos.ne']
    rw [e, log_exp]
  have hHI : ∀ ξ ≥ R₂f βh₂,
      (hPiece K βh₂ ν (y₂f βh₂)).1 ξ = f₁ ξ ∧ (hPiece K βh₂ ν (y₂f βh₂)).2.1 ξ = f₁' ξ ∧
      (hPiece K βh₂ ν (y₂f βh₂)).2.2.1 ξ = w₁ ξ ∧ (hPiece K βh₂ ν (y₂f βh₂)).2.2.2 ξ = w₁' ξ := by
    have huniqH := hH₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2 f₁ f₁' w₁ w₁'
      (fun x hx => hode₁ x (by linarith)) hf₁_R₂ hw₁_R₂
      (fun x hx => hf₁pos x (by linarith))
      (fun x hx => by
        have hx0 : 0 < x := by linarith
        by_cases hxR : aR βh₁ y₁ ≤ x
        · have heq_w : w₁' x = (hPiece K βh₁ ν y₁).2.2.2 x := by
            rcases eq_or_lt_of_le hxR with rfl | hgt
            · exact hw₁_R₁_eq
            · exact (asmFF_hot hℓ₁R.le hgt).2.2.2
          rw [heq_w]
          exact (hstrict_w x hxR).trans (div_le_div_of_nonneg_right (by linarith [hb_hot.2]) (sq_nonneg x))
        · push Not at hxR
          have hball : dist x (aR βh₁ y₁) < ηh := by
            rw [Real.dist_eq, abs_of_neg (by linarith)]
            have h1 : aR βh₁ y₁ - x ≤ |R₂f βh₂ - aR βh₁ y₁| := by
              rw [abs_of_neg (by linarith)]; linarith
            linarith [hb_hot.1]
          have hb := (hηh_ball hball).1
          rw [le_div_iff₀ (sq_pos_of_pos hx0)]
          linarith [hb_hot.2])
      (fun x hx => by
        have hx0 : 0 < x := by linarith
        by_cases hxR : aR βh₁ y₁ ≤ x
        · have heq_f : f₁ x = (hPiece K βh₁ ν y₁).1 x := by
            rcases eq_or_lt_of_le hxR with rfl | hgt
            · rw [hf₁_R₁]; exact hH₁.2.1.symm
            · exact (asmFF_hot hℓ₁R.le hgt).1
          have heq_f' : f₁' x = (hPiece K βh₁ ν y₁).2.1 x := by
            rcases eq_or_lt_of_le hxR with rfl | hgt
            · exact hf₁'_R₁_eq
            · exact (asmFF_hot hℓ₁R.le hgt).2.1
          have heq_w : w₁ x = (hPiece K βh₁ ν y₁).2.2.1 x := by
            rcases eq_or_lt_of_le hxR with rfl | hgt
            · rw [hw₁_R₁]; exact hH₁.2.2.1.symm
            · exact (asmFF_hot hℓ₁R.le hgt).2.2.1
          rw [heq_f, heq_f', show rhoR ν a₁ μ₁ (fun y => exp (w₁ y)) x =
              rhoR ν a₁ μ₁ (fun y => exp ((hPiece K βh₁ ν y₁).2.2.1 y)) x by
            unfold rhoR Qf; dsimp only; rw [heq_w]]
          exact (hstrict_f x hxR).trans (div_le_div_of_nonneg_right (by norm_num) hx0.le)
        · push Not at hxR
          have hball : dist x (aR βh₁ y₁) < ηh := by
            rw [Real.dist_eq, abs_of_neg (by linarith)]
            have h1 : aR βh₁ y₁ - x ≤ |R₂f βh₂ - aR βh₁ y₁| := by
              rw [abs_of_neg (by linarith)]; linarith
            linarith [hb_hot.1]
          have hb := (hηh_ball hball).2
          rw [le_div_iff₀ hx0]; linarith)
    intro ξ hξ
    have h1 := (huniqH ξ hξ).1.symm
    have h3 := (huniqH ξ hξ).2.symm
    have h2 : (hPiece K βh₂ ν (y₂f βh₂)).2.1 ξ = f₁' ξ :=
      deriv_eq_of_eqOn_Ici hξ (hH₂.1 ξ hξ).1 (hode₁ ξ (by linarith)).1
        fun t ht => (huniqH t ht).1.symm
    have h4 : (hPiece K βh₂ ν (y₂f βh₂)).2.2.2 ξ = w₁' ξ :=
      deriv_eq_of_eqOn_Ici hξ (hH₂.1 ξ hξ).2.2.1 (hode₁ ξ (by linarith)).2.2.1
        fun t ht => (huniqH t ht).2.symm
    exact ⟨h1, h2, h3, h4⟩
  -- (4) Middle uniqueness on `[-cutZ βh₂, cutZ βh₂]` via `recut_zone`
  have eXiℓ₂ : zXi P₁ innerC0 (-cutZ βh₂) = ℓ₂f βh₂ := by
    unfold zXi ℓ₂f ellZ; rw [← hP₁_def]; field_simp [hP₁0.ne']; ring
  have eXiR₂ : zXi P₁ innerC0 (cutZ βh₂) = R₂f βh₂ := by
    unfold zXi R₂f hotR; rw [← hP₁_def]
  obtain ⟨HI0, HI1, HI2, HI3⟩ := hHI (R₂f βh₂) le_rfl
  have hZI := recut_zone hreg₂.zoneHyp (zoneAt_spec hreg₂) hode₁
    (by rw [eXiℓ₂]; exact hℓ₂0.le) (by rw [eXiR₂]; exact hf₁_R₂)
    (by
      rw [eXiR₂]
      show f₁' (R₂f βh₂) / P₁ = -(hotU 1000 innerC0 βh₂ ν a₁ μ₁ (lam₂f βh₂) (s₂f βh₂) *
        hotA βh₂ (lam₂f βh₂) (s₂f βh₂))
      rw [← hf₁_R₂]; unfold hotU
      change f₁' (R₂f βh₂) / P₁ =
        -(-(hPiece K βh₂ ν (y₂f βh₂)).2.1 (R₂f βh₂) /
          (P₁ * (hPiece K βh₂ ν (y₂f βh₂)).1 (R₂f βh₂)) * f₁ (R₂f βh₂))
      rw [HI0, HI1]; field_simp [hP₁0.ne', (hf₁pos (R₂f βh₂) (by linarith)).ne'])
    (by
      rw [eXiR₂]
      show w₁ (R₂f βh₂) - log (ν * P₁ ^ 2 / 2) + f₁ (R₂f βh₂) = 2 * log (lam₂f βh₂)
      simp only [lam₂f, Real.log_exp]; ring)
    (by
      rw [eXiR₂]
      show (w₁' (R₂f βh₂) + f₁' (R₂f βh₂)) / P₁ =
        hotPp 1000 innerC0 βh₂ ν a₁ μ₁ (lam₂f βh₂) (s₂f βh₂) -
        hotU 1000 innerC0 βh₂ ν a₁ μ₁ (lam₂f βh₂) (s₂f βh₂) * hotA βh₂ (lam₂f βh₂) (s₂f βh₂)
      rw [← hf₁_R₂]; unfold hotPp hotU
      change (w₁' (R₂f βh₂) + f₁' (R₂f βh₂)) / P₁ =
        (hPiece K βh₂ ν (y₂f βh₂)).2.2.2 (R₂f βh₂) / P₁ -
        -(hPiece K βh₂ ν (y₂f βh₂)).2.1 (R₂f βh₂) /
          (P₁ * (hPiece K βh₂ ν (y₂f βh₂)).1 (R₂f βh₂)) * f₁ (R₂f βh₂)
      rw [HI0, HI1, HI3]; field_simp [hP₁0.ne', (hf₁pos (R₂f βh₂) (by linarith)).ne']; ring)
  -- (5) Five matching equations `(matchDataF K K' β βh₂ ν).Gt (y₂f βh₂) = 0`
  obtain ⟨CU, CU', Cw, Cw'⟩ := hCI (ℓ₂f βh₂) ⟨hℓ₂0.le, le_rfl⟩
  obtain ⟨ZF, ZF', ZD, ZD'⟩ := hZI (-cutZ βh₂) ⟨le_rfl, by linarith⟩
  rw [← hP₁_def] at ZF ZF' ZD ZD'
  rw [eXiℓ₂] at ZF ZF' ZD ZD'
  change (mPiece K βh₂ ν (y₂f βh₂)).1 (-cutZ βh₂) = f₁ (ℓ₂f βh₂) at ZF
  change (mPiece K βh₂ ν (y₂f βh₂)).2.1 (-cutZ βh₂) = f₁' (ℓ₂f βh₂) / P₁ at ZF'
  change (mPiece K βh₂ ν (y₂f βh₂)).2.2.1 (-cutZ βh₂) =
    w₁ (ℓ₂f βh₂) - log (ν * P₁ ^ 2 / 2) + f₁ (ℓ₂f βh₂) at ZD
  change (mPiece K βh₂ ν (y₂f βh₂)).2.2.2 (-cutZ βh₂) = (w₁' (ℓ₂f βh₂) + f₁' (ℓ₂f βh₂)) / P₁ at ZD'
  have hz₁_box : |z₁ - innerC0| ≤ 1 := hy₁.2.2.1
  have hxi₁ : 0 < xiM innerC0 a₁ z₁ := by
    unfold xiM
    have h3 : -1 / P₁ ≤ (z₁ - innerC0) / P₁ :=
      div_le_div_of_nonneg_right (by linarith [(abs_le.mp hz₁_box).1]) hP₁0.le
    have h4 : 1 / P₁ < 1 := by
      rw [div_lt_one hP₁0]
      have := (I₁.S.hPwin _ (I₁.box_mem hy₁).2.2.2.1).1
      have := I₁.S.hPc₁; have := I₁.S.ac_ge; nlinarith [hb0]
    rw [neg_div] at h3; linarith
  have hk₁ := (ColdFamily.edge_ivp_regime hF (c₀ := innerC0) (a := a₁) (z := z₁)
    (T := 0) hν (by linarith [I₁.S.ac_ge, (I₁.box_mem hy₁).2.2.2.1.1]) hz₁_box le_rfl
    (by positivity)).1
  have hM₂ := match_of_values (matchDataF K K' β βh₂ ν) (y₂f βh₂)
    (P := P₁) (b := β * ν) (k := -UKc' K K' ν innerC0 a₁ z₁ (xiM innerC0 a₁ z₁))
    (U₀ := (cPieceF K K' β βh₂ ν (y₂f βh₂)).1 (ℓ₂f βh₂))
    (U₁ := (cPieceF K K' β βh₂ ν (y₂f βh₂)).2.1 (ℓ₂f βh₂))
    (W₀ := (cPieceF K K' β βh₂ ν (y₂f βh₂)).2.2.1 (ℓ₂f βh₂))
    (W₁ := (cPieceF K K' β βh₂ ν (y₂f βh₂)).2.2.2 (ℓ₂f βh₂))
    (F₀ := (mPiece K βh₂ ν (y₂f βh₂)).1 (-cutZ βh₂))
    (F₁ := (mPiece K βh₂ ν (y₂f βh₂)).2.1 (-cutZ βh₂))
    (D₀ := (mPiece K βh₂ ν (y₂f βh₂)).2.2.1 (-cutZ βh₂))
    (D₁ := (mPiece K βh₂ ν (y₂f βh₂)).2.2.2 (-cutZ βh₂))
    hP₁0 (mul_pos hb0 hν0) hk₁ (by rw [CU]; exact div_pos (hf₁pos _ hℓ₂0.le) (mul_pos hb0 hν0))
    (by show 0 < z₁ + cutZ βh₂; linarith [(abs_le.mp hz₁_box).1, innerC0_bounds, I₂.S.Z_ge])
    hlam₂0
    (by show cL1F K K' ν β βh₂ a₁ z₁ (cutZ βh₂ * (y₂f βh₂).2.2.2.2) = _; rw [cL1F_eq]; rfl)
    (by show cL2F K K' ν β βh₂ a₁ z₁ (cutZ βh₂ * (y₂f βh₂).2.2.2.2) = _; rw [cL2F_eq]; rfl)
    (by show cL3F K K' ν β βh₂ a₁ z₁ (cutZ βh₂ * (y₂f βh₂).2.2.2.2) = _; rw [cL3F_eq]; rfl)
    rfl rfl rfl rfl (cold_flux_normalization hb0 hν0 ha₁0 hxi₁ hk₁)
    (by rw [CU, ZF]; field_simp [hb0.ne', hν0.ne'])
    (by rw [CU', ZF']; field_simp [hb0.ne', hν0.ne', hP₁0.ne'])
    (by show (cPieceF K K' β βh₂ ν (y₂f βh₂)).2.2.1 (ℓ₂f βh₂) =
          log (ν * P₁ ^ 2 / 2) - (mPiece K βh₂ ν (y₂f βh₂)).1 (-cutZ βh₂) +
          (mPiece K βh₂ ν (y₂f βh₂)).2.2.1 (-cutZ βh₂)
        rw [Cw, ZF, ZD]; ring)
    (by rw [Cw', ZF', ZD']; field_simp [hP₁0.ne']; ring)
    (by show cutZ βh₂ * (y₂f βh₂).2.2.2.2 = _; rw [hθ₂_eq, Cw])
  obtain ⟨hG2_1, hG2_2, hG2_3, hG2_4⟩ := hM₂
  have hG2_5 : (matchDataF K K' β βh₂ ν).G5 (y₂f βh₂) = 0 := by
    let g : ℝ → ℝ := fun ξ => (ξ - 1) * (1 / ν * exp (w₁ ξ) * f₁ ξ)
    have hgc : ContinuousOn g (Icc 0 2) := fun ξ hξ =>
      ((continuousAt_id.sub continuousAt_const).mul
        ((continuousAt_const.mul (hode₁ ξ hξ.1).2.2.1.continuousAt.rexp).mul
          (hode₁ ξ hξ.1).1.continuousAt)).continuousWithinAt
    have i1 : IntervalIntegrable g volume 0 (ℓ₂f βh₂) :=
      (hgc.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hℓ₂0.le
    have i2 : IntervalIntegrable g volume (ℓ₂f βh₂) (R₂f βh₂) :=
      (hgc.mono (Icc_subset_Icc hℓ₂0.le hR₂2)).intervalIntegrable_of_Icc hℓ₂R₂.le
    have i3 : IntervalIntegrable g volume (R₂f βh₂) 2 :=
      (hgc.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hR₂2
    have hsplit : (∫ ξ in (0 : ℝ)..2, g ξ) = (∫ ξ in (0 : ℝ)..ℓ₂f βh₂, g ξ) +
        (∫ ξ in (ℓ₂f βh₂)..(R₂f βh₂), g ξ) + ∫ ξ in (R₂f βh₂)..2, g ξ := by
      rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
        intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3]
    have icold : cGF K K' ν β βh₂ a₁ z₁ (cutZ βh₂ * (y₂f βh₂).2.2.2.2) =
        ∫ ξ in (0 : ℝ)..ℓ₂f βh₂, g ξ := by
      rw [cGF_eq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ hξ => ?_
      rw [uIcc_of_le hℓ₂0.le] at hξ
      obtain ⟨c1, -, c3, -⟩ := hCI ξ hξ
      show β * ((ξ - 1) * exp ((cPieceF K K' β βh₂ ν (y₂f βh₂)).2.2.1 ξ) *
        (cPieceF K K' β βh₂ ν (y₂f βh₂)).1 ξ) = _
      rw [c1, c3]; simp only [g]; field_simp [hb0.ne', hν0.ne']
    have imid : zMid 1000 innerC0 βh₂ ν a₁ μ₁ (lam₂f βh₂) (s₂f βh₂) =
        ∫ ξ in (ℓ₂f βh₂)..(R₂f βh₂), g ξ := by
      unfold zMid
      rw [← middle_centroid hP₁0 hν0]
      refine intervalIntegral.integral_congr fun ξ hξ => ?_
      change ξ ∈ uIcc (ℓ₂f βh₂) (R₂f βh₂) at hξ
      rw [uIcc_of_le hℓ₂R₂.le] at hξ
      have hη : innerC0 + P₁ * (ξ - 1) ∈ Icc (-cutZ βh₂) (cutZ βh₂) := by
        have eℓ : innerC0 + P₁ * (ℓ₂f βh₂ - 1) = -cutZ βh₂ := by
          unfold ℓ₂f ellZ; rw [← hP₁_def]; field_simp [hP₁0.ne']; ring
        have eR : innerC0 + P₁ * (R₂f βh₂ - 1) = cutZ βh₂ := by
          unfold R₂f hotR; rw [← hP₁_def]; field_simp [hP₁0.ne']; ring
        exact ⟨by linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hξ.1 1) hP₁0.le],
          by linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hξ.2 1) hP₁0.le]⟩
      have hxi' : zXi P₁ innerC0 (innerC0 + P₁ * (ξ - 1)) = ξ := by
        unfold zXi; field_simp [hP₁0.ne']; ring
      obtain ⟨z1', -, z3', -⟩ := hZI _ hη
      rw [← hP₁_def, hxi'] at z1' z3'
      simp only [g]; rw [z1', z3']
      have hexp : log (ν * P₁ ^ 2 / 2) - f₁ ξ + (w₁ ξ - log (ν * P₁ ^ 2 / 2) + f₁ ξ) = w₁ ξ := by
        ring
      rw [hexp]
    have ihot : hotCent 1000 innerC0 βh₂ ν a₁ μ₁ (lam₂f βh₂) (s₂f βh₂) =
        ∫ ξ in (R₂f βh₂)..2, g ξ := by
      unfold hotCent
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ hξ => ?_
      rw [uIcc_of_le hR₂2] at hξ
      obtain ⟨h1', -, h3', -⟩ := hHI ξ hξ.1
      simp only [g]
      change 1 / ν * ((ξ - 1) * exp ((hPiece K βh₂ ν (y₂f βh₂)).2.2.1 ξ) *
        (hPiece K βh₂ ν (y₂f βh₂)).1 ξ) = _
      rw [h1', h3']; ring
    have e5 : (matchDataF K K' β βh₂ ν).G5 (y₂f βh₂) = mG5F K K' β βh₂ ν (y₂f βh₂) := by
      show (y₂f βh₂).1 * ((y₂f βh₂).2.1 - innerC0) + innerC0 +
        (mG5F K K' β βh₂ ν (y₂f βh₂) - ((y₂f βh₂).1 * ((y₂f βh₂).2.1 - innerC0) + innerC0)) = _
      ring
    rw [e5]; unfold mG5F; simp only [y₂f]
    rw [icold, imid, ihot, ← hsplit]
    exact hcent₁
  have hGt₂ : (matchDataF K K' β βh₂ ν).Gt (y₂f βh₂) = 0 := by
    show ((matchDataF K K' β βh₂ ν).G4 (y₂f βh₂), (matchDataF K K' β βh₂ ν).G5 (y₂f βh₂),
      cutZ βh₂ * (matchDataF K K' β βh₂ ν).G2 (y₂f βh₂), (matchDataF K K' β βh₂ ν).G1 (y₂f βh₂),
      (matchDataF K K' β βh₂ ν).G3 (y₂f βh₂) / cutZ βh₂) = 0
    rw [hG2_4, hG2_5, hG2_2, hG2_1, hG2_3]; simp
  -- (6) Uniqueness in box identifies `mZeroF K K' β βh₂ ν = y₂f βh₂` and the assembled profile!
  have hy₂_eq : y₂f βh₂ = mZeroF K K' β βh₂ ν :=
    (mZeroF_spec_of_hyp H₂).2.2.2 (y₂f βh₂) hy₂_box hGt₂
  rw [← hy₂_eq]
  refine ⟨rfl, rfl, fun ξ hξ => ?_⟩
  rcases le_or_gt ξ (ℓ₂f βh₂) with hle | hgt
  · obtain ⟨a1, a2, a3, a4⟩ := asmFF_cold (K := K) (K' := K') (β := β) (βh := βh₂) (ν := ν)
      (y := y₂f βh₂) hle
    obtain ⟨c1, c2, c3, c4⟩ := hCI ξ ⟨hξ, hle⟩
    rw [a1, a2, a3, a4, c1, c2, c3, c4]
    exact ⟨by field_simp [hb0.ne', hν0.ne'], by field_simp [hb0.ne', hν0.ne'], rfl, rfl⟩
  · rcases le_or_gt ξ (R₂f βh₂) with hle2 | hgt2
    · obtain ⟨a1, a2, a3, a4⟩ := asmFF_mid (K := K) (K' := K') (β := β) (βh := βh₂) (ν := ν)
        (y := y₂f βh₂) hgt hle2
      have hη : innerC0 + P₁ * (ξ - 1) ∈ Icc (-cutZ βh₂) (cutZ βh₂) := by
        have eℓ : innerC0 + P₁ * (ℓ₂f βh₂ - 1) = -cutZ βh₂ := by
          unfold ℓ₂f ellZ; rw [← hP₁_def]; field_simp [hP₁0.ne']; ring
        have eR : innerC0 + P₁ * (R₂f βh₂ - 1) = cutZ βh₂ := by
          unfold R₂f hotR; rw [← hP₁_def]; field_simp [hP₁0.ne']; ring
        exact ⟨by linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hgt.le 1) hP₁0.le],
          by linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hle2 1) hP₁0.le]⟩
      have hxi' : zXi P₁ innerC0 (innerC0 + P₁ * (ξ - 1)) = ξ := by
        unfold zXi; field_simp [hP₁0.ne']; ring
      obtain ⟨z1', z2', z3', z4'⟩ := hZI _ hη
      rw [← hP₁_def, hxi'] at z1' z2' z3' z4'
      change (mPiece K βh₂ ν (y₂f βh₂)).1 (innerC0 + P₁ * (ξ - 1)) = _ at z1'
      change (mPiece K βh₂ ν (y₂f βh₂)).2.1 (innerC0 + P₁ * (ξ - 1)) = _ at z2'
      change (mPiece K βh₂ ν (y₂f βh₂)).2.2.1 (innerC0 + P₁ * (ξ - 1)) = _ at z3'
      change (mPiece K βh₂ ν (y₂f βh₂)).2.2.2 (innerC0 + P₁ * (ξ - 1)) = _ at z4'
      rw [a1, a2, a3, a4]
      change (mPiece K βh₂ ν (y₂f βh₂)).1 (innerC0 + P₁ * (ξ - 1)) = f₁ ξ ∧
        P₁ * (mPiece K βh₂ ν (y₂f βh₂)).2.1 (innerC0 + P₁ * (ξ - 1)) = f₁' ξ ∧
        log (ν * P₁ ^ 2 / 2) - (mPiece K βh₂ ν (y₂f βh₂)).1 (innerC0 + P₁ * (ξ - 1)) +
          (mPiece K βh₂ ν (y₂f βh₂)).2.2.1 (innerC0 + P₁ * (ξ - 1)) = w₁ ξ ∧
        P₁ * (-(mPiece K βh₂ ν (y₂f βh₂)).2.1 (innerC0 + P₁ * (ξ - 1)) +
          (mPiece K βh₂ ν (y₂f βh₂)).2.2.2 (innerC0 + P₁ * (ξ - 1))) = w₁' ξ
      rw [z1', z2', z3', z4']
      exact ⟨rfl, by field_simp [hP₁0.ne'], by ring, by field_simp [hP₁0.ne']; ring⟩
    · obtain ⟨a1, a2, a3, a4⟩ := asmFF_hot (K := K) (K' := K') (β := β) (βh := βh₂) (ν := ν)
        (y := y₂f βh₂) hℓ₂R₂.le hgt2
      obtain ⟨h1', h2', h3', h4'⟩ := hHI ξ hgt2.le
      exact ⟨a1.trans h1', a2.trans h2', a3.trans h3', a4.trans h4'⟩

/-- **Complete Lemma `cutv3:overlap` (Identification of neighboring cuts — BOTH inward & outward)**
(`paper.txt` lines 2597–2716):
For every sufficiently large `β` and every `ν ∈ [1/2, 1]`, across the ENTIRE admissible cut
interval `|log βh - log β| ≤ 1/12` (i.e. `|cutZ βh - cutZ β| ≤ 1/2`, covering BOTH outward
`β < βh ≤ β e^{1/12}` AND inward `β e^{-1/12} ≤ βh < β` as well as `βh = β`):
1. The assembled matching profile `(asmFF, asmFF', asmWF, asmWF')` and matching parameters
   `(a, η_z, μ)` of the cut `βh` are **independent of `βh`**, and coincide on all of `[0, ∞)` with
   the standard-cut matching profile `(asmF, asmF', asmW, asmW')` at `y = mZero K K' β ν`;
2. The unique matching zero `mZeroF K K' β βh ν` of `(matchDataF K K' β βh ν)` equals the recut
   parameter vector `rcY K K' β βh ν (mZero K K' β ν)` (for BOTH inward and outward cuts!), so
   `rcY K K' β βh ν y ∈ (matchDataF K K' β βh ν).box` and
   `(matchDataF K K' β βh ν).Gt (rcY K K' β βh ν y) = 0`;
3. For any two admissible cuts `βh₁, βh₂` with `|log βh₁ - log β| ≤ 1/12` and
   `|log βh₂ - log β| ≤ 1/12`, their assembled matching solutions `(f, f', w, w'; a, μ)` are
   identical on `[0, ∞)`. -/
theorem cutv3_overlap (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let y := mZero K K' β ν
      ∀ βh : ℝ, 0 < βh → |log βh - log β| ≤ 1 / 12 →
        -- (1) Cut independence of `(a, η_z, μ)` and `(f, f', w, w')` on `[0, ∞)` (inward & outward!)
        (mZeroF K K' β βh ν).2.2.1 = y.2.2.1 ∧
        (mZeroF K K' β βh ν).2.2.2.1 = y.2.2.2.1 ∧
        mMu K ν (mZeroF K K' β βh ν).2.2.2.1 (mZeroF K K' β βh ν).2.2.1 =
          mMu K ν y.2.2.2.1 y.2.2.1 ∧
        (∀ ξ ≥ 0,
          asmFF K K' β βh ν (mZeroF K K' β βh ν) ξ = asmF K K' β ν y ξ ∧
          asmFF' K K' β βh ν (mZeroF K K' β βh ν) ξ = asmF' K K' β ν y ξ ∧
          asmWF K K' β βh ν (mZeroF K K' β βh ν) ξ = asmW K K' β ν y ξ ∧
          asmWF' K K' β βh ν (mZeroF K K' β βh ν) ξ = asmW' K K' β ν y ξ) ∧
        -- (2) Recut parameter vector `rcY` IS the unique matching zero (both inward & outward!)
        mZeroF K K' β βh ν = rcY K K' β βh ν y ∧
        rcY K K' β βh ν y ∈ (matchDataF K K' β βh ν).box ∧
        (matchDataF K K' β βh ν).Gt (rcY K K' β βh ν y) = 0 ∧
        (∀ ξ ≥ 0,
          asmFF K K' β βh ν (rcY K K' β βh ν y) ξ = asmF K K' β ν y ξ ∧
          asmFF' K K' β βh ν (rcY K K' β βh ν y) ξ = asmF' K K' β ν y ξ ∧
          asmWF K K' β βh ν (rcY K K' β βh ν y) ξ = asmW K K' β ν y ξ ∧
          asmWF' K K' β βh ν (rcY K K' β βh ν y) ξ = asmW' K K' β ν y ξ) := by
  obtain ⟨βL, hL⟩ := cut_locally_constant hF
  obtain ⟨βA, hA⟩ := assembled_profileF hF
  obtain ⟨βI, hI⟩ := input_factsF hF
  refine ⟨max (max βL βA) (max βI 2), fun β hβ ν hν => ?_⟩
  intro y βh hβh0 hlogh
  have hβL : βL ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβA : βA ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβI : βI ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβ2 : 2 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  have hb0 : 0 < β := by linarith
  -- Connected interval `I = [β e^{-1/12}, β e^{1/12}]`
  let I : Set ℝ := Icc (β * exp (-(1 / 12 : ℝ))) (β * exp (1 / 12 : ℝ))
  have hβ_mem : β ∈ I := by
    refine ⟨?_, ?_⟩
    · calc β * exp (-(1 / 12 : ℝ)) ≤ β * 1 :=
            mul_le_mul_of_nonneg_left (exp_le_one_iff.mpr (by norm_num)) hb0.le
        _ = β := mul_one _
    · calc β = β * 1 := (mul_one _).symm
        _ ≤ β * exp (1 / 12 : ℝ) :=
            mul_le_mul_of_nonneg_left (one_le_exp (by norm_num)) hb0.le
  have hβh_mem : βh ∈ I := by
    obtain ⟨h1, h2⟩ := abs_le.mp hlogh
    refine ⟨?_, ?_⟩
    · rw [← exp_log hβh0, ← exp_log hb0, ← exp_add]
      exact exp_le_exp.mpr (by linarith)
    · rw [← exp_log hβh0, ← exp_log hb0, ← exp_add]
      exact exp_le_exp.mpr (by linarith)
  -- Define `P b` = "the cut `b` has the exact same `(a, η_z)` and assembled profile as `β`"
  let P : ℝ → Prop := fun b =>
    (mZeroF K K' β b ν).2.2.1 = y.2.2.1 ∧
    (mZeroF K K' β b ν).2.2.2.1 = y.2.2.2.1 ∧
    (∀ ξ ≥ 0,
      asmFF K K' β b ν (mZeroF K K' β b ν) ξ = asmF K K' β ν y ξ ∧
      asmFF' K K' β b ν (mZeroF K K' β b ν) ξ = asmF' K K' β ν y ξ ∧
      asmWF K K' β b ν (mZeroF K K' β b ν) ξ = asmW K K' β ν y ξ ∧
      asmWF' K K' β b ν (mZeroF K K' β b ν) ξ = asmW' K K' β ν y ξ)
  have hPβ : P β := by
    refine ⟨by rw [mZeroF_self], by rw [mZeroF_self], fun ξ _ => ?_⟩
    rw [mZeroF_self]
    obtain ⟨e1, e2, e3, e4⟩ := asmFF_self K K' β ν y
    rw [e1, e2, e3, e4]; exact ⟨rfl, rfl, rfl, rfl⟩
  -- Connectedness: both `{b | P b}` and `{b | ¬ P b}` are open relative to `I`!
  let U₁ : Set ℝ := { b | ∃ V, IsOpen V ∧ b ∈ V ∧ ∀ x ∈ V ∩ I, P x }
  let U₂ : Set ℝ := { b | ∃ V, IsOpen V ∧ b ∈ V ∧ ∀ x ∈ V ∩ I, ¬ P x }
  have hU₁_open : IsOpen U₁ := isOpen_iff_mem_nhds.mpr fun b ⟨V, hVo, hbV, hVP⟩ =>
    Filter.mem_of_superset (hVo.mem_nhds hbV) fun x hx => ⟨V, hVo, hx, hVP⟩
  have hU₂_open : IsOpen U₂ := isOpen_iff_mem_nhds.mpr fun b ⟨V, hVo, hbV, hVP⟩ =>
    Filter.mem_of_superset (hVo.mem_nhds hbV) fun x hx => ⟨V, hVo, hx, hVP⟩
  have hcover : I ⊆ U₁ ∪ U₂ := by
    intro b hb
    obtain ⟨V, hVloc, hVo, hVb⟩ := _root_.eventually_nhds_iff.mp (hL β hβL ν hν b hb)
    by_cases hPb : P b
    · left
      refine ⟨V, hVo, hVb, fun x hx => ?_⟩
      obtain ⟨e1, e2, e3⟩ := hVloc x hx.1 hx.2
      exact ⟨e1.trans hPb.1, e2.trans hPb.2.1, fun ξ hξ =>
        ⟨(e3 ξ hξ).1.trans (hPb.2.2 ξ hξ).1, (e3 ξ hξ).2.1.trans (hPb.2.2 ξ hξ).2.1,
         (e3 ξ hξ).2.2.1.trans (hPb.2.2 ξ hξ).2.2.1, (e3 ξ hξ).2.2.2.trans (hPb.2.2 ξ hξ).2.2.2⟩⟩
    · right
      refine ⟨V, hVo, hVb, fun x hx hPx => hPb ?_⟩
      obtain ⟨e1, e2, e3⟩ := hVloc x hx.1 hx.2
      exact ⟨e1.symm.trans hPx.1, e2.symm.trans hPx.2.1, fun ξ hξ =>
        ⟨(e3 ξ hξ).1.symm.trans (hPx.2.2 ξ hξ).1, (e3 ξ hξ).2.1.symm.trans (hPx.2.2 ξ hξ).2.1,
         (e3 ξ hξ).2.2.1.symm.trans (hPx.2.2 ξ hξ).2.2.1,
         (e3 ξ hξ).2.2.2.symm.trans (hPx.2.2 ξ hξ).2.2.2⟩⟩
  have hU₁_ne : (I ∩ U₁).Nonempty := by
    obtain ⟨V, hVloc, hVo, hVb⟩ := _root_.eventually_nhds_iff.mp (hL β hβL ν hν β hβ_mem)
    refine ⟨β, hβ_mem, V, hVo, hVb, fun x hx => ?_⟩
    obtain ⟨e1, e2, e3⟩ := hVloc x hx.1 hx.2
    exact ⟨e1.trans hPβ.1, e2.trans hPβ.2.1, fun ξ hξ =>
      ⟨(e3 ξ hξ).1.trans (hPβ.2.2 ξ hξ).1, (e3 ξ hξ).2.1.trans (hPβ.2.2 ξ hξ).2.1,
       (e3 ξ hξ).2.2.1.trans (hPβ.2.2 ξ hξ).2.2.1, (e3 ξ hξ).2.2.2.trans (hPβ.2.2 ξ hξ).2.2.2⟩⟩
  have hdisj : ¬ (I ∩ (U₁ ∩ U₂)).Nonempty := by
    rintro ⟨x, hxI, ⟨V₁, _, hxV₁, hP1⟩, ⟨V₂, _, hxV₂, hP2⟩⟩
    exact hP2 x ⟨hxV₂, hxI⟩ (hP1 x ⟨hxV₁, hxI⟩)
  have hPβh : P βh := by
    by_contra hnot
    have hU₂_ne : (I ∩ U₂).Nonempty := by
      rcases hcover hβh_mem with ⟨V, _, hbV, hVP⟩ | h2
      · exact absurd (hVP βh ⟨hbV, hβh_mem⟩) hnot
      · exact ⟨βh, hβh_mem, h2⟩
    exact hdisj (isPreconnected_Icc U₁ U₂ hU₁_open hU₂_open hcover hU₁_ne hU₂_ne)
  -- Deduce `mZeroF K K' β βh ν = rcY K K' β βh ν y` from `P βh`!
  obtain ⟨ez, ea, hprof⟩ := hPβh
  have I_h := hI β hβI βh hβh0 hlogh ν hν
  obtain ⟨hyh_box, hGh_0, -, -⟩ := mZeroF_spec_of_hyp I_h.matchHyp
  obtain ⟨-, -, -, -, -, -, hCh, hregh, hℓh0, hℓhR, -, -⟩ :=
    hA β hβA βh hβh0 hlogh ν hν (mZeroF K K' β βh ν) hyh_box hGh_0
  set yh := mZeroF K K' β βh ν with hyh_def
  have hH_h := hotSol_spec hregh
  have ha0 : 0 < y.2.2.2.1 := by
    rw [← ea]; exact I_h.S.a_pos (I_h.box_mem hyh_box).2.2.2.1
  have hP0 : 0 < Pstar y.2.2.2.1 := Pstar_pos ha0
  have hν0 : 0 < ν := by linarith [hν.1]
  have hZh0 : 0 < cutZ βh := I_h.S.Z_pos
  have hlamh0 : 0 < yh.1 := by linarith [(abs_le.mp hyh_box.1).1]
  have heq_ℓ : aEll βh yh = rcEll βh y := by unfold aEll rcEll; rw [ea]
  have heq_R : aR βh yh = rcR βh y := by unfold aR rcR; rw [ea]
  have hfR_eq : asmF K K' β ν y (rcR βh y) = hotA βh yh.1 yh.2.1 := by
    rw [← (hprof (rcR βh y) (by linarith [heq_ℓ, heq_R])).1, ← heq_R,
      (asmFF_mid hℓhR le_rfl).1]
    exact (match_middle_hot hregh).1.trans hH_h.2.1
  have hwR_eq : asmW K K' β ν y (rcR βh y) = hotwp ν y.2.2.2.1 βh yh.1 yh.2.1 := by
    rw [← (hprof (rcR βh y) (by linarith [heq_ℓ, heq_R])).2.2.1, ← heq_R,
      (asmFF_mid hℓhR le_rfl).2.2.1, ← ea]
    exact (match_middle_hot hregh).2.2.1.trans hH_h.2.2.1
  have hwℓ_eq : asmW K K' β ν y (rcEll βh y) = cutZ βh * yh.2.2.2.2 := by
    rw [← (hprof (rcEll βh y) (by linarith [heq_ℓ])).2.2.1, ← heq_ℓ, (asmFF_cold le_rfl).2.2.1]
    have h1 := hCh.2.2.2.2.1
    have hell_eq : ellC (innerC0 + (cutZ βh - cutZ β)) β yh.2.2.2.1 = aEll βh yh := by
      unfold ellC aEll ellZ; ring_nf
    rwa [hell_eq] at h1
  have e_lam : yh.1 = rcLam K K' β βh ν y := by
    unfold rcLam
    rw [hfR_eq, hwR_eq, hotwp, hotq]
    have hA_eq : ν * Pstar y.2.2.2.1 ^ 2 * (yh.1 ^ 2 * exp (-hotA βh yh.1 yh.2.1) / 2) =
        (ν * Pstar y.2.2.2.1 ^ 2 / 2) * (yh.1 ^ 2 * exp (-hotA βh yh.1 yh.2.1)) := by ring
    rw [hA_eq, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (pow_pos hlamh0 2).ne' (exp_pos _).ne', Real.log_pow, Real.log_exp]
    push_cast
    rw [show (hotA βh yh.1 yh.2.1 + (log (ν * Pstar y.2.2.2.1 ^ 2 / 2) +
      (2 * log yh.1 + -hotA βh yh.1 yh.2.1)) - log (ν * Pstar y.2.2.2.1 ^ 2 / 2)) / 2 =
      log yh.1 by ring, exp_log hlamh0]
  have e_s : yh.2.1 = rcS K K' β βh ν y := by
    unfold rcS
    rw [hfR_eq, ← e_lam, hotA, thetaInv_innerTheta]
    field_simp [hlamh0.ne']; ring
  have e_θ : yh.2.2.2.2 = asmW K K' β ν y (rcEll βh y) / cutZ βh := by
    rw [hwℓ_eq]; field_simp [hZh0.ne']
  have hrc_eq : yh = rcY K K' β βh ν y :=
    Prod.ext e_lam (Prod.ext e_s (Prod.ext ez (Prod.ext ea e_θ)))
  refine ⟨ez, ea, by rw [ea, ez], hprof, hrc_eq, hrc_eq ▸ hyh_box, hrc_eq ▸ hGh_0,
    fun ξ hξ => hrc_eq ▸ hprof ξ hξ⟩

end ThermoBlowup.ProfileC1
