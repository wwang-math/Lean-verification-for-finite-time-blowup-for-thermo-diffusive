import ThermoBlowup.InitNormB

/-!
# Proposition `rc9:initialstate`: the remainder `u₀ = U₀ − Σα_iφ_i` of the datum on the observation strip
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.Datum

open ThermoBlowup.Dyn ThermoBlowup.DynCold ThermoBlowup.ChartC1 ThermoBlowup.Terminal ThermoBlowup.Dyn.Final
open ThermoBlowup.Exact

/-- `N(a) ≤ √P·Δ` when `p < 3/2`. -/
lemma ev_sqrtP_delta {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hp : pExp ρ < 3 / 2) (M₀ N : PosPoly) :
    ∀ᶠ β in atTop, N.eval (refA ν β) ≤ √(Dyn.refP ν β) * deltaScale M₀ ρ (refA ν β) β := by
  have hκ : 0 < 3 / 2 - pExp ρ := by linarith
  have hm0 : 0 < M₀.coeff 0 := M₀.pos_zero
  filter_upwards [ev_scales hν, ev_poly hν N hκ (η := M₀.coeff 0) hm0] with β ⟨s1, s2, s3, s4, s5, _⟩ q3
  have hβ0 : 0 < β := by linarith
  have ha0 : 0 ≤ refA ν β := by linarith
  have hN0 := N.eval_nonneg ha0
  have h3 : M₀.coeff 0 ≤ M₀.eval (refA ν β) := posPoly_coeff0_le_eval M₀ ha0
  have h4 : 0 < β ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hβ0 _
  have e1 : N.eval (refA ν β) = N.eval (refA ν β) * β ^ (-(3 / 2 - pExp ρ)) * (√β * β ^ (1 - pExp ρ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hβ0, mul_assoc, ← Real.rpow_add hβ0]
    have : -(3 / 2 - pExp ρ) + (1 / 2 + (1 - pExp ρ)) = 0 := by ring
    rw [this, Real.rpow_zero, mul_one]
  have h5 : √β ≤ √(Dyn.refP ν β) := Real.sqrt_le_sqrt s5
  have h6 : 0 ≤ √β := Real.sqrt_nonneg _
  unfold deltaScale
  rw [e1]
  calc N.eval (refA ν β) * β ^ (-(3 / 2 - pExp ρ)) * (√β * β ^ (1 - pExp ρ)) ≤
        M₀.eval (refA ν β) * (√(Dyn.refP ν β) * β ^ (1 - pExp ρ)) :=
        mul_le_mul (q3.trans h3) (mul_le_mul_of_nonneg_right h5 h4.le) (mul_nonneg h6 h4.le) (hm0.le.trans h3)
    _ = _ := by ring

/-- The weights `|α_i|θ_i` on the parameter box. -/
lemma alpha_scale {ν β : ℝ} {ρ : ℕ} {M₀ Np N Pf Pamp : PosPoly} {eig1 c1 c2 : ℝ} {α : Fin 4 → ℝ}
    (hPf : 1 ≤ Pf.coeff 0) (hPamp : 1 ≤ Pamp.coeff 0) (ha : 0 ≤ refA ν β) (hP : 1 ≤ Dyn.refP ν β)
    (hΔ : 0 < deltaScale M₀ ρ (refA ν β) β) (hΔ1 : deltaScale M₀ ρ (refA ν β) β ≤ 1) (hω : 0 ≤ omega0 ρ)
    (h1 : c1 = 1) (h2 : c2 = 1) (hϖ : frameVarpi ν β eig1 Np ≤ Dyn.refP ν β)
    (hα : InAlphaRange ρ M₀ Pf Pamp (refA ν β) (Dyn.refP ν β) β α) :
    |α 0| * colScale ν β Np N eig1 c1 c2 .frame1 ≤ 2 * (N.eval (refA ν β) * Dyn.refP ν β) ∧
    |α 1| * colScale ν β Np N eig1 c1 c2 .frame2 ≤ 2 * (N.eval (refA ν β) * Dyn.refP ν β) ∧
    |α 2| * colScale ν β Np N eig1 c1 c2 .fast ≤ 2 * (N.eval (refA ν β) * Dyn.refP ν β) ∧
    |α 3| * colScale ν β Np N eig1 c1 c2 .amp ≤ 2 * (N.eval (refA ν β) * Dyn.refP ν β) := by
  obtain ⟨a0, a1, a2, a3⟩ := hα
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hN0 := N.eval_nonneg ha
  have hNp0 := Np.eval_nonneg ha
  have hNP : N.eval (refA ν β) ≤ N.eval (refA ν β) * Dyn.refP ν β := le_mul_of_one_le_right hN0 hP
  have hb : deltaFlat ρ (Dyn.refP ν β) (deltaScale M₀ ρ (refA ν β) β) ≤ 1 := by
    unfold deltaFlat
    have k : Dyn.refP ν β ^ (-omega0 ρ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by linarith)
    exact mul_le_one₀ hΔ1 (Real.rpow_nonneg hP0.le _) k
  have hb0 : 0 ≤ deltaFlat ρ (Dyn.refP ν β) (deltaScale M₀ ρ (refA ν β) β) := by
    unfold deltaFlat; exact mul_nonneg hΔ.le (Real.rpow_nonneg hP0.le _)
  have hϖ0 : 0 ≤ frameVarpi ν β eig1 Np := Real.rpow_nonneg (mul_nonneg hNp0 hP0.le) _
  have rf := Pf.recip_le_one hPf ha
  have rf0 := (Pf.recip_pos ha).le
  have ra := Pamp.recip_le_one hPamp ha
  have ra0 := (Pamp.recip_pos ha).le
  refine ⟨?_, ?_, ?_, ?_⟩
  · show |α 0| * (N.eval (refA ν β) * frameVarpi ν β eig1 Np * |c1|) ≤ _
    rw [h1, abs_one, mul_one]
    exact mul_le_mul (a0.trans (by linarith)) (mul_le_mul_of_nonneg_left hϖ hN0) (mul_nonneg hN0 hϖ0) two_pos.le
  · show |α 1| * (N.eval (refA ν β) * |c2|) ≤ _
    rw [h2, abs_one, mul_one]
    exact mul_le_mul (a1.trans (by linarith)) hNP hN0 two_pos.le
  · show |α 2| * (N.eval (refA ν β) * Dyn.refP ν β) ≤ _
    refine mul_le_mul_of_nonneg_right (a2.trans ?_) (mul_nonneg hN0 hP0.le)
    rw [div_le_iff₀ hP0]
    have k := mul_le_mul rf hΔ1 hΔ.le zero_le_one
    linarith
  · show |α 3| * (N.eval (refA ν β) / Dyn.refP ν β) ≤ _
    have k1 : |α 3| ≤ 2 * Dyn.refP ν β := by
      refine a3.trans ?_
      have k := mul_le_mul (mul_le_mul ra (le_refl (Dyn.refP ν β)) hP0.le zero_le_one) hΔ1 hΔ.le (by linarith)
      linarith
    calc |α 3| * (N.eval (refA ν β) / Dyn.refP ν β) ≤ 2 * Dyn.refP ν β * (N.eval (refA ν β) / Dyn.refP ν β) :=
          mul_le_mul_of_nonneg_right k1 (div_nonneg hN0 hP0.le)
      _ = 2 * N.eval (refA ν β) := by field_simp
      _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in
/-- **The remainder `u₀ = U₀ − Σα_iφ_i` of the datum on the observation strip**: `|u₀| ≤ N(a)P^{−8}`. -/
theorem datum_strip {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) {ρ : ℕ} (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹)
    (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ) (M₀ Pf Pamp : PosPoly) (hPf : 1 ≤ Pf.coeff 0)
    (hPamp : 1 ≤ Pamp.coeff 0) (M : ℝ) :
    ∃ N : PosPoly, ∀ᶠ β₀ in atTop, ∀ hβ₀ : Φ.β₁ ≤ β₀, ∀ K₀, C.Kminus ≤ K₀ → K₀ ≤ C.Kplus → ∀ α : Fin 4 → ℝ,
      InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (Dyn.refP ν β₀) β₀ α → ∀ (k : ℝ) (y : ChartState) (F T : ℝ → ℝ → ℝ),
      y = yD Φ.PF K₀ hβ₀ α k → (F = fun _ X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
      (T = fun _ X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) → ∀ x ∈ stripSet (Dyn.refP ν β₀) M,
        |y.augUu ν ρ χ F x - (α 0 * (Φ.PF.five β₀ hβ₀).phiU .frame1 x + α 1 * (Φ.PF.five β₀ hβ₀).phiU .frame2 x +
          α 2 * (Φ.PF.five β₀ hβ₀).phiU .fast x + α 3 * (Φ.PF.five β₀ hβ₀).phiU .amp x)| ≤
          N.eval (refA ν β₀) * Dyn.refP ν β₀ ^ (-(8 : ℝ)) ∧
        y.augUv ν ρ χ T x - (α 0 * (Φ.PF.five β₀ hβ₀).phiV .frame1 x + α 1 * (Φ.PF.five β₀ hβ₀).phiV .frame2 x +
          α 2 * (Φ.PF.five β₀ hβ₀).phiV .fast x + α 3 * (Φ.PF.five β₀ hβ₀).phiV .amp x) = 0 := by
  have hν := hνI Φ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  obtain ⟨N3, h3⟩ := datum_norms Φ hρ hp C hχ hK2 hAdm M₀ Pf Pamp hPf hPamp (H := 1) zero_le_one
  obtain ⟨Np, Nc, βc, -, hK⟩ := hK2
  have hω : 0 ≤ omega0 ρ := by
    have := (pExp_nat_bounds hρ).1
    unfold omega0; linarith
  have hXc : 2 ≤ C.Xc := by
    have h1 := C.hXc_sq
    have h2 := C.hXc_pos
    have h4 := C.hH
    have h5 := C.hH0
    nlinarith only [h1, h2, h4, h5]
  refine ⟨(PosPoly.const 216 (by norm_num)).mul Nc, ?_⟩
  filter_upwards [h3, eventually_ge_atTop βc, ev_scales hν, frameVarpi_frame1_le Φ Np (κ := 1) one_pos,
    ev_deltaScale hν hρ M₀ (PosPoly.const 1 one_pos) (η := 1) one_pos, ev_cut hν (k := max M 1) (le_max_right _ _)]
    with β₀ q3 q4 ⟨s1, s2, s3, _, s5, _⟩ q6 ⟨d0, d1⟩ ⟨_, c2⟩ hβ₀ K₀ hK1 hK2' α hα k y F T hy hF hT x hx
  obtain ⟨-, hh1, hb, -, hXi, -⟩ := q3 hβ₀ K₀ hK1 hK2' α hα k y F T hy hF hT
  have hβ0 : 0 < β₀ := by linarith
  have hK0 : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hK1
  have ha0 : 0 ≤ refA ν β₀ := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β₀ := by linarith
  have hP0 : 0 < Dyn.refP ν β₀ := by linarith
  have hyβ : y.β = β₀ := by rw [hy]; rfl
  obtain ⟨hx0, hxs⟩ := hx
  have hlog : 0 ≤ Real.log (Dyn.refP ν β₀) := Real.log_nonneg hP1
  have hx2 : x ≤ 2 := by
    refine le_trans ?_ c2
    have h1 := (abs_le.mp hxs).2
    have h2 : M * Real.log (Dyn.refP ν β₀) ≤ max M 1 * Real.log (Dyn.refP ν β₀) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hlog
    unfold cutPoint
    unfold Dyn.etaCoord at h1
    have h3 : Dyn.refP ν β₀ * (x - 1) ≤ max M 1 * Real.log (Dyn.refP ν β₀) - innerC0 := by linarith
    have h4 : x - 1 ≤ (max M 1 * Real.log (Dyn.refP ν β₀) - innerC0) / Dyn.refP ν β₀ := by
      rw [le_div_iff₀ hP0]; linarith
    linarith
  have hcut := datum_cut Φ.PF ρ C hχ hν0 hβ₀ hβ0 hK0 α k (by rw [← hy]; exact hXi) hx0
  rw [← hy, ← hF, ← hT] at hcut
  have hlam : y.lam ρ * x ≤ C.R ∧ 0 ≤ y.lam ρ * x := by
    have hl : 0 < y.lam ρ := by unfold ChartState.lam; exact Real.exp_pos _
    have h1 : x ≤ y.Xi ρ C.R := by linarith
    unfold ChartState.Xi at h1
    rw [le_div_iff₀ hl] at h1
    exact ⟨by linarith, mul_nonneg hl.le hx0⟩
  have hχ1 : χ (y.lam ρ * x) = 1 := hχ.2.2.2.1 _ (by rw [abs_of_nonneg hlam.2]; exact hlam.1)
  have ho1 : omU ν ρ χ y x = 0 := by unfold omU; rw [hχ1]; ring
  have ho2 : omV ν ρ χ y x = 0 := by unfold omV; rw [hχ1]; ring
  rw [ho1, ho2, add_zero, add_zero] at hcut
  have hk1 : kappa1Cutoff C.Xc x = 1 := (isKappa1_kappa1Cutoff C.Xc).2.2.1 x (hx2.trans hXc)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = kappa2Cutoff (C.Kf * Real.log (Dyn.refP ν β₀)) (innerC0 + Dyn.refP ν β₀ * (x - 1)) := ⟨_, rfl⟩
  obtain ⟨sU, hsU⟩ : ∃ sU, sU = α 0 * (Φ.PF.five β₀ hβ₀).chiU .frame1 x + α 1 * (Φ.PF.five β₀ hβ₀).chiU .frame2 x +
      α 2 * (Φ.PF.five β₀ hβ₀).chiU .fast x + α 3 * (Φ.PF.five β₀ hβ₀).chiU .amp x := ⟨_, rfl⟩
  have hz1 : (familyZ Φ.PF C β₀ hβ₀ α).1 x = κ * sU := by
    rw [hκ, hsU]
    show kappa1Cutoff C.Xc x * _ * _ = _
    rw [hk1, one_mul]
  have hz2 : (familyZ Φ.PF C β₀ hβ₀ α).2 x = α 0 * (Φ.PF.five β₀ hβ₀).chiV .frame1 x + α 1 * (Φ.PF.five β₀ hβ₀).chiV .frame2 x +
      α 2 * (Φ.PF.five β₀ hβ₀).chiV .fast x + α 3 * (Φ.PF.five β₀ hβ₀).chiV .amp x := by
    show kappa1Cutoff C.Xc x * _ = _
    rw [hk1, one_mul]
  have hbf : y.b = α 0 * (Φ.PF.five β₀ hβ₀).pinCoeff .frame1 + α 1 * (Φ.PF.five β₀ hβ₀).pinCoeff .frame2 +
      α 2 * (Φ.PF.five β₀ hβ₀).pinCoeff .fast + α 3 * (Φ.PF.five β₀ hβ₀).pinCoeff .amp := hb
  constructor
  · have e1 : y.augUu ν ρ χ F x - (α 0 * (Φ.PF.five β₀ hβ₀).phiU .frame1 x + α 1 * (Φ.PF.five β₀ hβ₀).phiU .frame2 x +
        α 2 * (Φ.PF.five β₀ hβ₀).phiU .fast x + α 3 * (Φ.PF.five β₀ hβ₀).phiU .amp x) = (κ - 1) * sU := by
      unfold ChartState.augUu
      rw [hcut.1, hz1, hbf, hyβ, hsU]
      unfold FiveModeData.chiU
      ring
    rw [e1]
    have hκ01 : 0 ≤ κ ∧ κ ≤ 1 := by rw [hκ]; exact (isKappa2_kappa2Cutoff _).2.1 _
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = C.Kf * Real.log (Dyn.refP ν β₀) := ⟨_, rfl⟩
    have hZ0 : 0 ≤ Z := by rw [hZ]; exact mul_nonneg C.hKf.le hlog
    have hNc : 0 ≤ Nc.eval (refA ν β₀) := Nc.eval_nonneg ha0
    have hrhs : 0 ≤ ((PosPoly.const 216 (by norm_num)).mul Nc).eval (refA ν β₀) * Dyn.refP ν β₀ ^ (-(8 : ℝ)) :=
      mul_nonneg (PosPoly.eval_nonneg _ ha0) (Real.rpow_nonneg hP0.le _)
    by_cases hη : innerC0 + Dyn.refP ν β₀ * (x - 1) ≤ 2 * Z
    · have h1 : κ = 1 := by rw [hκ, ← hZ]; exact (isKappa2_kappa2Cutoff Z).2.2.1 _ hη
      rw [h1, sub_self, zero_mul, abs_zero]; exact hrhs
    · have hη' : Z ≤ Dyn.etaCoord (Dyn.refP ν β₀) x := by
        unfold Dyn.etaCoord; push Not at hη; linarith
      have hkk := hK β₀ hβ₀ q4
      have hc1 : (Φ.PF.five β₀ hβ₀).pinCoeff .frame1 = 1 := (Φ.PF.five β₀ hβ₀).hnorm_frame1
      have hc2 : (Φ.PF.five β₀ hβ₀).pinCoeff .frame2 = 1 := (Φ.PF.five β₀ hβ₀).hnorm_frame2
      have hϖ := q6 hβ₀
      rw [Real.rpow_one] at hϖ
      rw [PosPoly.eval_const, one_mul] at d1
      obtain ⟨w1, w2, w3, w4⟩ := alpha_scale (N := Nc) hPf hPamp ha0 hP1 d0 d1 hω hc1 hc2 hϖ hα
      obtain ⟨l, hl⟩ : ∃ l, l = Dyn.refP ν β₀ ^ (-(C.H0 + C.H + 12)) := ⟨_, rfl⟩
      have hl0 : 0 ≤ l := by rw [hl]; exact Real.rpow_nonneg hP0.le _
      have h27 : (1 + x) ^ 3 ≤ 27 := by
        have := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + x) (by linarith : 1 + x ≤ 3) 3
        linarith
      have hterm : ∀ (i : Fin 4) (j : ModeIdx), j ∈ selectedModes →
          |α i| * colScale ν β₀ Np Nc ((Φ.PF.five β₀ hβ₀).eig .frame1) ((Φ.PF.five β₀ hβ₀).pinCoeff .frame1)
            ((Φ.PF.five β₀ hβ₀).pinCoeff .frame2) j ≤ 2 * (Nc.eval (refA ν β₀) * Dyn.refP ν β₀) →
          |α i * (Φ.PF.five β₀ hβ₀).chiU j x| ≤ 54 * (Nc.eval (refA ν β₀) * Dyn.refP ν β₀) * l := by
        intro i j hj hw
        have h1 := hkk j hj x hx0 (by rw [← hZ]; exact hη')
        have h2 : |(Φ.PF.five β₀ hβ₀).chiU j x| ≤ colScale ν β₀ Np Nc ((Φ.PF.five β₀ hβ₀).eig .frame1)
            ((Φ.PF.five β₀ hβ₀).pinCoeff .frame1) ((Φ.PF.five β₀ hβ₀).pinCoeff .frame2) j * l * (1 + x) ^ 3 := by
          rw [hl]
          refine le_trans ?_ h1
          have g1 := abs_nonneg (deriv ((Φ.PF.five β₀ hβ₀).chiU j) x)
          have g2 := abs_nonneg (deriv (deriv ((Φ.PF.five β₀ hβ₀).chiU j)) x)
          have g3 := abs_nonneg (Dyn.dilOp ((Φ.PF.five β₀ hβ₀).chiU j) x)
          linarith
        rw [abs_mul]
        have h3 : 0 ≤ l * (1 + x) ^ 3 := mul_nonneg hl0 (by positivity)
        calc |α i| * |(Φ.PF.five β₀ hβ₀).chiU j x| ≤ |α i| * (colScale ν β₀ Np Nc ((Φ.PF.five β₀ hβ₀).eig .frame1)
            ((Φ.PF.five β₀ hβ₀).pinCoeff .frame1) ((Φ.PF.five β₀ hβ₀).pinCoeff .frame2) j * l * (1 + x) ^ 3) :=
              mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          _ = |α i| * colScale ν β₀ Np Nc ((Φ.PF.five β₀ hβ₀).eig .frame1) ((Φ.PF.five β₀ hβ₀).pinCoeff .frame1)
            ((Φ.PF.five β₀ hβ₀).pinCoeff .frame2) j * (l * (1 + x) ^ 3) := by ring
          _ ≤ 2 * (Nc.eval (refA ν β₀) * Dyn.refP ν β₀) * (l * 27) := by
              refine mul_le_mul hw (mul_le_mul_of_nonneg_left h27 hl0) h3 ?_
              exact mul_nonneg two_pos.le (mul_nonneg hNc hP0.le)
          _ = _ := by ring
      have t1 := hterm 0 .frame1 (by simp [selectedModes]) w1
      have t2 := hterm 1 .frame2 (by simp [selectedModes]) w2
      have t3 := hterm 2 .fast (by simp [selectedModes]) w3
      have t4 := hterm 3 .amp (by simp [selectedModes]) w4
      have hs : |sU| ≤ 216 * (Nc.eval (refA ν β₀) * Dyn.refP ν β₀) * l := by
        rw [hsU]
        have g1 := abs_add_le (α 0 * (Φ.PF.five β₀ hβ₀).chiU .frame1 x + α 1 * (Φ.PF.five β₀ hβ₀).chiU .frame2 x +
          α 2 * (Φ.PF.five β₀ hβ₀).chiU .fast x) (α 3 * (Φ.PF.five β₀ hβ₀).chiU .amp x)
        have g2 := abs_add_le (α 0 * (Φ.PF.five β₀ hβ₀).chiU .frame1 x + α 1 * (Φ.PF.five β₀ hβ₀).chiU .frame2 x)
          (α 2 * (Φ.PF.five β₀ hβ₀).chiU .fast x)
        have g3 := abs_add_le (α 0 * (Φ.PF.five β₀ hβ₀).chiU .frame1 x) (α 1 * (Φ.PF.five β₀ hβ₀).chiU .frame2 x)
        linarith
      have hPl : Dyn.refP ν β₀ * l ≤ Dyn.refP ν β₀ ^ (-(8 : ℝ)) := by
        rw [hl]
        nth_rewrite 1 [← Real.rpow_one (Dyn.refP ν β₀)]
        rw [← Real.rpow_add hP0]
        exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith [C.hH, C.hH0])
      rw [abs_mul, PosPoly.eval_mul, PosPoly.eval_const]
      have hκ1 : |κ - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hκ01.1, hκ01.2]
      calc |κ - 1| * |sU| ≤ 1 * |sU| := mul_le_mul_of_nonneg_right hκ1 (abs_nonneg _)
        _ ≤ 216 * Nc.eval (refA ν β₀) * (Dyn.refP ν β₀ * l) := by rw [one_mul]; exact hs.trans (le_of_eq (by ring))
        _ ≤ _ := mul_le_mul_of_nonneg_left hPl (by linarith)
  · unfold ChartState.augUv
    rw [hcut.2, hz2, hbf, hyβ]
    unfold FiveModeData.chiV
    ring

end ThermoBlowup.Datum
