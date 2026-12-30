import ThermoBlowup.FinalAdmissible
import ThermoBlowup.InitNormB
import ThermoBlowup.FinC3

/-!
# The perturbation in the datum is small compared with the profile

The datum `(rc9:datum)` contains the combination `z = (z_u, z_v)` of four fixed columns and the phase `h₀`. For the final
family and all coefficients in the range `(rc9:ranges)`, as `β₀ → ∞`: `|z_u| ≤ εf` (`familyZ_fuel_small`, from Corollary
`rc9:relfour`), `|z_v| ≤ ε(1 + d₀)` with the depth `d₀ = max w₀ − w₀`, `z = 0` for `x ≥ X_c + 1`, and `|h₀| ≤ ε`
(`familyZ_temp_small`, from Theorem `rc9:admissible`).
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.DatumShape

open ThermoBlowup ThermoBlowup.Dyn.Final

/-- `|a₁b₁ + a₂b₂ + a₃b₃ + a₄b₄| ≤ Σ|aᵢ||bᵢ|`. -/
private lemma abs_sum4 (a b c d a' b' c' d' : ℝ) :
    |a * a' + b * b' + c * c' + d * d'| ≤ |a| * |a'| + |b| * |b'| + |c| * |c'| + |d| * |d'| := by
  have h1 := abs_add_le (a * a' + b * b' + c * c') (d * d')
  have h2 := abs_add_le (a * a' + b * b') (c * c')
  have h3 := abs_add_le (a * a') (b * b')
  rw [abs_mul] at h1 h2 h3
  rw [abs_mul] at h3
  linarith only [h1, h2, h3]

private lemma colScale_nonneg {ν β : ℝ} {Np N : PosPoly} {e c1 c2 : ℝ} (ha : 0 ≤ refA ν β) (hP : 0 ≤ refP ν β)
    (hϖ : 0 ≤ frameVarpi ν β e Np) (i : ModeIdx) : 0 ≤ colScale ν β Np N e c1 c2 i := by
  have hN := N.eval_nonneg ha
  cases i <;> unfold colScale <;> dsimp only <;> positivity

/-- `N(a)·Δ → 0`. -/
lemma ev_poly_delta {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) (M₀ N : PosPoly) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in atTop, N.eval (refA ν β) * deltaScale M₀ ρ (refA ν β) β ≤ ε := by
  have hp : 0 < pExp ρ - 1 := by
    have := one_lt_pExp (by exact_mod_cast (by omega : 1 < ρ) : (1 : ℝ) < ρ)
    linarith only [this]
  filter_upwards [Terminal.ev_poly hν (N.mul M₀) hp hε] with β h
  rw [PosPoly.eval_mul] at h
  unfold deltaScale
  have e : (1 : ℝ) - pExp ρ = -(pExp ρ - 1) := by ring
  rw [e, ← mul_assoc]
  exact h

set_option maxHeartbeats 1000000 in
/-- **The fuel part of the perturbation is small compared with the profile**: `|z_u| ≤ εf` on `[0, ∞)`. -/
theorem familyZ_fuel_small {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (hF : FinalColumns Φ.PF) {ρ : ℕ} (hρ : 2 ≤ ρ)
    (C : CutsData) (M₀ Pf Pamp : PosPoly) (hPf : 1 ≤ Pf.coeff 0) (hPamp : 1 ≤ Pamp.coeff 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in atTop, ∀ hβ : Φ.β₁ ≤ β, ∀ α : Fin 4 → ℝ, InAlphaRange ρ M₀ Pf Pamp (refA ν β) (refP ν β) β α →
      ∀ x ≥ 0, |(familyZ Φ.PF C β hβ α).1 x| ≤ ε * profF ν β x := by
  have hν := hνI Φ
  have h23 : 2 / 3 ≤ ν := Φ.two_thirds_lt.le
  obtain ⟨Np, hNp⟩ := PF.profileHypH1_H9_unif
  obtain ⟨Ke, hKe⟩ : ∃ Ke : ℝ, Ke = 2 * C.Kf + 1 := ⟨_, rfl⟩
  have hKe0 : 0 < Ke := by rw [hKe]; linarith only [C.hKf]
  obtain ⟨Kstar, -, hR⟩ := hF.relfour h23 Φ.hν2 Np (1 / 800) 40000 (1 / 100) 21 Ke (by norm_num) (by norm_num) (by norm_num)
    hKe0
  obtain ⟨Cb, -, -, hCb, -⟩ := Datum.bigCuts (max (4 * Ke) Kstar)
  obtain ⟨η₀, N, βR, hη₀, -, hR⟩ := hR Cb hCb
  obtain ⟨βH, hH⟩ := hNp Cb
  obtain ⟨βe, -, he⟩ := _root_.ThermoBlowup.Dyn.Final.C.finalData_alphaEpsStar_le Φ hρ M₀ Pf Pamp Np N hPf hPamp
  -- `8N(a)(1 + Kea + η₀)Δ ≤ ε`
  let Q : PosPoly := (N.mul (PosPoly.linear (1 + η₀) Ke (by linarith only [hη₀]) hKe0.le)).mul (PosPoly.const 8 (by norm_num))
  filter_upwards [eventually_ge_atTop βR, eventually_ge_atTop βH, eventually_ge_atTop βe, Terminal.ev_scales hν,
    ev_poly_delta hν hρ M₀ Q hε, ev_profF_nonneg hν Φ.hν2] with β b1 b2 b3 ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ hQ hf0 hβ α hα x hx
  have ha0 : 0 < refA ν β := by linarith only [s2, s3]
  have hP0 : 0 < refP ν β := by linarith only [s1, s5]
  have hlogP3 : 3 ≤ Real.log (refP ν β) := by
    have := Real.log_le_log (by linarith only [s1]) s5
    linarith only [this, s2]
  have hrel := hR β hβ b1 (hH β b2 ν hν)
  have heps := he β hβ b3 α hα
  dsimp only at hrel heps
  have hΔ0 : 0 < deltaScale M₀ ρ (refA ν β) β :=
    mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos (by linarith only [s1]) _)
  set S := Φ.PF.five β hβ with hS
  set Δ := deltaScale M₀ ρ (refA ν β) β with hΔ
  set e1 := S.eig .frame1
  set c1 := S.pinCoeff .frame1
  set c2 := S.pinCoeff .frame2
  have hϖ : 0 ≤ frameVarpi ν β e1 Np := by
    unfold frameVarpi
    exact Real.rpow_nonneg (mul_nonneg (Np.eval_nonneg ha0.le) hP0.le) _
  -- the cutoffs
  have hz : |(familyZ Φ.PF C β hβ α).1 x| ≤ |kappa2Cutoff (C.Kf * Real.log (refP ν β)) (etaCoord (refP ν β) x)| *
      |α 0 * S.chiU .frame1 x + α 1 * S.chiU .frame2 x + α 2 * S.chiU .fast x + α 3 * S.chiU .amp x| := by
    show |kappa1Cutoff C.Xc x * kappa2Cutoff (C.Kf * Real.log (refP ν β)) (innerC0 + refP ν β * (x - 1)) *
      (α 0 * S.chiU .frame1 x + α 1 * S.chiU .frame2 x + α 2 * S.chiU .fast x + α 3 * S.chiU .amp x)| ≤ _
    rw [abs_mul, abs_mul]
    have h1 := (isKappa1_kappa1Cutoff C.Xc).2.1 x
    have h2 : |kappa1Cutoff C.Xc x| ≤ 1 := by rw [abs_of_nonneg h1.1]; exact h1.2
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact mul_le_of_le_one_left (abs_nonneg _) h2
  refine hz.trans ?_
  have hfx := hf0 x
  by_cases hη : Ke * Real.log (refP ν β) ≤ etaCoord (refP ν β) x
  · have h3 : kappa2Cutoff (C.Kf * Real.log (refP ν β)) (etaCoord (refP ν β) x) = 0 := by
      refine (isKappa2_kappa2Cutoff _).2.2.2 _ (le_trans ?_ hη)
      rw [hKe]; nlinarith only [hlogP3]
    rw [h3, abs_zero, zero_mul]
    exact mul_nonneg hε.le hfx
  · push Not at hη
    have h2 := (isKappa2_kappa2Cutoff (C.Kf * Real.log (refP ν β))).2.1 (etaCoord (refP ν β) x)
    have h3 : |kappa2Cutoff (C.Kf * Real.log (refP ν β)) (etaCoord (refP ν β) x)| ≤ 1 := by
      rw [abs_of_nonneg h2.1]; exact h2.2
    refine (mul_le_of_le_one_left (abs_nonneg _) h3).trans ?_
    set W : ℝ := 1 + η₀ + Ke * refA ν β with hW
    have hW1 : 1 ≤ W := by
      have := mul_nonneg hKe0.le ha0.le
      linarith only [hη₀, this]
    have hcol : ∀ i ∈ selectedModes, |S.chiU i x| ≤ colScale ν β Np N e1 c1 c2 i * W * profF ν β x := by
      intro i hi
      have hcs := colScale_nonneg (N := N) (c1 := c1) (c2 := c2) ha0.le hP0.le hϖ i
      rcases le_total (etaCoord (refP ν β) x) η₀ with h | h
      · refine ((hrel i hi).2 x hx h).trans (mul_le_mul_of_nonneg_right ?_ hfx)
        exact le_mul_of_one_le_right hcs hW1
      · refine ((hrel i hi).1 x hx h hη.le).trans (mul_le_mul_of_nonneg_right ?_ hfx)
        refine mul_le_mul_of_nonneg_left ?_ hcs
        have h4 := mul_le_mul_of_nonneg_left s8 hKe0.le
        linarith only [hη, h4, hη₀]
    refine (abs_sum4 _ _ _ _ _ _ _ _).trans ?_
    have m0 := mul_le_mul_of_nonneg_left (hcol .frame1 (by simp [selectedModes])) (abs_nonneg (α 0))
    have m1 := mul_le_mul_of_nonneg_left (hcol .frame2 (by simp [selectedModes])) (abs_nonneg (α 1))
    have m2 := mul_le_mul_of_nonneg_left (hcol .fast (by simp [selectedModes])) (abs_nonneg (α 2))
    have m3 := mul_le_mul_of_nonneg_left (hcol .amp (by simp [selectedModes])) (abs_nonneg (α 3))
    have hsum : |α 0| * colScale ν β Np N e1 c1 c2 .frame1 + |α 1| * colScale ν β Np N e1 c1 c2 .frame2 +
        |α 2| * colScale ν β Np N e1 c1 c2 .fast + |α 3| * colScale ν β Np N e1 c1 c2 .amp ≤
        8 * N.eval (refA ν β) * Δ := by
      have h5 : alphaEpsStar ν β ρ M₀ Np N e1 c1 c2 α = Δ⁻¹ * (|α 0| * colScale ν β Np N e1 c1 c2 .frame1 +
          |α 1| * colScale ν β Np N e1 c1 c2 .frame2 + |α 2| * colScale ν β Np N e1 c1 c2 .fast +
          |α 3| * colScale ν β Np N e1 c1 c2 .amp) := rfl
      have h6 : alphaEpsStar ν β ρ M₀ Np N e1 c1 c2 α ≤ 8 * N.eval (refA ν β) := heps
      rw [h5, inv_mul_le_iff₀ hΔ0] at h6
      linarith only [h6]
    have hQe : Q.eval (refA ν β) = N.eval (refA ν β) * W * 8 := by
      simp only [Q, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_linear, hW]
    rw [hQe] at hQ
    calc _ ≤ (|α 0| * colScale ν β Np N e1 c1 c2 .frame1 + |α 1| * colScale ν β Np N e1 c1 c2 .frame2 +
        |α 2| * colScale ν β Np N e1 c1 c2 .fast + |α 3| * colScale ν β Np N e1 c1 c2 .amp) * W * profF ν β x := by
          linarith only [m0, m1, m2, m3]
      _ ≤ 8 * N.eval (refA ν β) * Δ * W * profF ν β x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum (by linarith only [hW1])) hfx
      _ = N.eval (refA ν β) * W * 8 * Δ * profF ν β x := by ring
      _ ≤ ε * profF ν β x := mul_le_mul_of_nonneg_right hQ hfx

/-- The depth of the profile is `max w₀ − w₀`. -/
lemma refDepth_eq (ν β x : ℝ) :
    refDepth ν β x = ThermoBlowup.refWmax canonK canonK' ν β - ThermoBlowup.refW canonK canonK' ν β x := by
  have e2 : ThermoBlowup.refW canonK canonK' ν β x = profW ν β x := rfl
  have e3 : ThermoBlowup.refWmax canonK canonK' ν β = sSup (profW ν β '' Ici 0) := by
    unfold ThermoBlowup.refWmax
    congr 1
    ext t
    constructor
    · rintro ⟨ξ, rfl⟩
      refine ⟨|ξ|, abs_nonneg ξ, ?_⟩
      show profW ν β |ξ| = profW ν β ξ
      unfold profW; rw [abs_abs]
    · rintro ⟨ξ, -, rfl⟩
      exact ⟨ξ, rfl⟩
  rw [e2, e3]; rfl

private lemma eta_cut {k P : ℝ} (hP : 0 < P) : etaCoord P (cutPoint k P) = k * Real.log P := by
  unfold etaCoord cutPoint; field_simp; ring

private lemma le_cut {k P x : ℝ} (hP : 0 < P) (h : etaCoord P x ≤ k * Real.log P) : x ≤ cutPoint k P := by
  rw [← eta_cut (k := k) hP] at h
  unfold etaCoord at h
  have : P * (x - 1) ≤ P * (cutPoint k P - 1) := by linarith only [h]
  linarith only [le_of_mul_le_mul_left this hP]

private lemma cut_le {k P x : ℝ} (hP : 0 < P) (h : k * Real.log P ≤ etaCoord P x) : cutPoint k P ≤ x := by
  rw [← eta_cut (k := k) hP] at h
  unfold etaCoord at h
  have : P * (cutPoint k P - 1) ≤ P * (x - 1) := by linarith only [h]
  linarith only [le_of_mul_le_mul_left this hP]

/-- **The temperature part of the perturbation and the phase are small**: `|z_v| ≤ ε(1 + d₀)` with the depth
`d₀ = max w₀ − w₀` of the profile, `z = 0` for `x ≥ X_c + 1`, and `|h₀| ≤ ε`. -/
theorem familyZ_temp_small {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) {ρ : ℕ} (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹)
    (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (hadm : rc9_admissible_statement' Φ.PF ρ C χ)
    (M₀ Pf Pamp : PosPoly) (hPf : 1 ≤ Pf.coeff 0) (hPamp : 1 ≤ Pamp.coeff 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in atTop, ∀ hβ : Φ.β₁ ≤ β, ∀ α : Fin 4 → ℝ, InAlphaRange ρ M₀ Pf Pamp (refA ν β) (refP ν β) β α →
      (∀ x ≥ 0, |(familyZ Φ.PF C β hβ α).2 x| ≤ ε * (1 + refDepth ν β x)) ∧
      (∀ x ≥ C.Xc + 1, (familyZ Φ.PF C β hβ α).1 x = 0 ∧ (familyZ Φ.PF C β hβ α).2 x = 0) ∧
      |familyH0 Φ.PF β hβ α| ≤ ε := by
  have hν := hνI Φ
  obtain ⟨Cbd, N, Ninit, Np, βs, -, -, H⟩ := hadm Φ.two_thirds_lt Φ.hν2 hρ hp hχ hK2 M₀ Pf Pamp hPf hPamp
  obtain ⟨βe, -, he⟩ := _root_.ThermoBlowup.Dyn.Final.C.finalData_alphaEpsStar_le Φ hρ M₀ Pf Pamp Np N hPf hPamp
  let Q : PosPoly := (N.mul (N.add (PosPoly.const 1 one_pos))).mul (PosPoly.const 8 (by norm_num))
  let Q2 : PosPoly := N.add (PosPoly.const 1 one_pos)
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = min ε (1 / 4) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; exact lt_min hε (by norm_num)
  have hε'1 : ε' ≤ ε := by rw [hε']; exact min_le_left _ _
  have hε'2 : ε' ≤ 1 / 4 := by rw [hε']; exact min_le_right _ _
  obtain ⟨βcf, hcf⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  filter_upwards [eventually_ge_atTop βs, eventually_ge_atTop βe, eventually_ge_atTop βcf, Terminal.ev_scales hν,
    ev_poly_delta hν hρ M₀ Q hε, ev_poly_delta hν hρ M₀ Q2 (half_pos hε'0)] with
    β b1 b2 b3 ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ hQ hQ2 hβ α hα
  have ha0 : 0 < refA ν β := by linarith only [s2, s3]
  have hP0 : 0 < refP ν β := by linarith only [s1, s5]
  have hP1 : 1 < refP ν β := by linarith only [s1, s5]
  have hlogP : 1 ≤ Real.log (refP ν β) := by
    have := Real.log_le_log (by linarith only [s1]) s5
    linarith only [this, s2]
  have hΔ0 : 0 < deltaScale M₀ ρ (refA ν β) β :=
    mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos (by linarith only [s1]) _)
  have heps := he β hβ b2 α hα
  have H' := (H β C.Kminus hβ b1 le_rfl C.hKmp).2 α hα
  dsimp only at H' heps
  obtain ⟨-, -, -, -, -, hb, hc, hd, he1, -, he3, -, -, hb0, -⟩ := H'
  have hd0 : ∀ x ≥ 0, 0 ≤ refDepth ν β x := by
    intro x _
    rw [refDepth_eq]
    exact (hcf β b3 ν hν).hd0 x
  set Δ := deltaScale M₀ ρ (refA ν β) β with hΔ
  have hN0 : 0 ≤ N.eval (refA ν β) := N.eval_nonneg ha0.le
  -- `ε_*Δ(1 + N) ≤ ε`
  obtain ⟨es, hes⟩ : ∃ es, es = alphaEpsStar ν β ρ M₀ Np N ((Φ.PF.five β hβ).eig .frame1)
      ((Φ.PF.five β hβ).pinCoeff .frame1) ((Φ.PF.five β hβ).pinCoeff .frame2) α := ⟨_, rfl⟩
  rw [← hes] at heps hb hc he1
  have hQe : Q.eval (refA ν β) = N.eval (refA ν β) * (N.eval (refA ν β) + 1) * 8 := by
    simp only [Q, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_add]
  rw [hQe] at hQ
  have hsmall : es * Δ * (N.eval (refA ν β) + 1) ≤ ε := by
    refine le_trans ?_ hQ
    have h1 : es * (Δ * (N.eval (refA ν β) + 1)) ≤ 8 * N.eval (refA ν β) * (Δ * (N.eval (refA ν β) + 1)) :=
      mul_le_mul_of_nonneg_right heps (by positivity)
    linarith only [h1]
  have hstrip : ∀ x ≥ 0, |etaCoord (refP ν β) x| ≤ C.K * Real.log (refP ν β) →
      |(familyZ Φ.PF C β hβ α).2 x| ≤ es * Δ := fun x hx h => by
    have h1 := (hc x hx h).1
    have h2 := abs_nonneg ((familyZ Φ.PF C β hβ α).1 x)
    linarith only [h1, h2]
  have hK8 : (8 : ℝ) ≤ C.K := by linarith only [C.hK_ge_Kf, C.hKf]
  have hsum0 : 0 ≤ es * Δ := by
    refine (abs_nonneg _).trans (hstrip 1 (by norm_num) ?_)
    have h2 : etaCoord (refP ν β) 1 = innerC0 := by unfold etaCoord; ring
    rw [h2]
    have h3 := innerC0_bounds
    rw [abs_le]
    constructor <;> nlinarith only [h3.1, h3.2, hK8, hlogP]
  have hsN0 : 0 ≤ es * Δ * N.eval (refA ν β) := mul_nonneg hsum0 hN0
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have hdx := hd0 x hx
    have h1 : es * Δ ≤ ε := by linarith only [hsmall, hsN0]
    rcases le_or_gt (etaCoord (refP ν β) x) (-C.K * Real.log (refP ν β)) with h | h
    · refine ((hb x ⟨hx, le_cut hP0 h⟩).1).trans ?_
      exact mul_le_mul_of_nonneg_right h1 (by linarith only [hdx])
    · rcases le_or_gt (etaCoord (refP ν β) x) (C.K * Real.log (refP ν β)) with h' | h'
      · refine (hstrip x hx (abs_le.mpr ⟨by linarith only [h], h'⟩)).trans (h1.trans ?_)
        exact le_mul_of_one_le_right hε.le (by linarith only [hdx])
      · refine ((he1 x (cut_le hP0 h'.le)).1).trans ?_
        have h2 : N.eval (refA ν β) * es * Δ ≤ ε := by
          have e : N.eval (refA ν β) * es * Δ = es * Δ * N.eval (refA ν β) := by ring
          rw [e]; linarith only [hsmall, hsum0]
        exact h2.trans (le_mul_of_one_le_right hε.le (by linarith only [hdx]))
  · refine ⟨?_, he3 x hx⟩
    show kappa1Cutoff C.Xc x * kappa2Cutoff (C.Kf * Real.log (refP ν β)) (innerC0 + refP ν β * (x - 1)) * _ = 0
    rw [(isKappa1_kappa1Cutoff C.Xc).2.2.2 x hx, zero_mul, zero_mul]
  · -- the phase
    have hPr : Pamp.recip (refA ν β) ≤ 1 := by
      unfold PosPoly.recip
      have h1 := Pamp.eval_ge_const ha0.le
      exact inv_le_one_of_one_le₀ (hPamp.trans h1)
    have hQ2e : Q2.eval (refA ν β) = N.eval (refA ν β) + 1 := by
      simp only [Q2, PosPoly.eval_const, PosPoly.eval_add]
    rw [hQ2e] at hQ2
    have hb1 : |familyB0 Φ.PF β hβ α| ≤ ε' / 2 := by
      refine hb0.trans (le_trans (mul_le_mul_of_nonneg_right ?_ hΔ0.le) hQ2)
      have h1 : N.eval (refA ν β) * Pamp.recip (refA ν β) ≤ N.eval (refA ν β) * 1 := mul_le_mul_of_nonneg_left hPr hN0
      linarith only [h1]
    obtain ⟨b, hbdef⟩ : ∃ b, b = familyB0 Φ.PF β hβ α := ⟨_, rfl⟩
    rw [← hbdef] at hb1
    have e1 : familyH0 Φ.PF β hβ α = Real.log (1 + 2 * b) / 2 := by rw [hbdef]; rfl
    obtain ⟨hb2, hb3⟩ := abs_le.mp hb1
    have h1 : 0 < 1 + 2 * b := by linarith only [hb2, hε'2]
    have h2 := Real.log_le_sub_one_of_pos h1
    have h3 := Real.one_sub_inv_le_log_of_pos h1
    have h4 : -(2 * ε') ≤ 1 - (1 + 2 * b)⁻¹ := by
      have h5 : (1 + 2 * b)⁻¹ ≤ 1 + 2 * ε' := by
        rw [inv_le_comm₀ h1 (by linarith only [hε'0])]
        rw [inv_le_iff_one_le_mul₀ (by linarith only [hε'0])]
        nlinarith only [hb2, hε'2, hε'0]
      linarith only [h5]
    rw [e1, abs_le]
    constructor
    · linarith only [h3, h4, hε'1]
    · linarith only [h2, hb3, hε'1, hε'0]

end ThermoBlowup.Dyn.DatumShape
