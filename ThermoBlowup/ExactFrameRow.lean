import ThermoBlowup.ExactFrameDrift

/-!
# Proposition `uc8:E3frame`: the row-derivative estimate for the frame rows

`uc8_E3frame_family`: for the constructed family, `j ∈ {1, 2}` and `R ∈ ran Q`,
`‖Φ_j‖_𝒴|ψ_j(𝓛̇S_jR)| ≤ N(a)[‖(1 + x)R‖_{X²} + ‖R‖_𝒢/√P]`.

The three contributions are those of the paper: the drift term (`frame_drift_family`), the reaction term (the burning
residue bound `frame_burn_residue_family` and the reaction density `react_density_family`), and the scaling column
(`LdotFa_family`).
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.HalfDisc

/-! ### Proposition `uc8:E3frame` -/

/-- Arithmetic of the row estimate. -/
lemma frame_arith {K P T A G Yn p d y b η xu xv q₂ c q : ℝ} (hK : 1 ≤ K) (hP : 1 ≤ P) (hT : 1 ≤ T)
    (hTP : T * T = P) (hA : 0 ≤ A) (hG : 0 ≤ G) (hYn : 0 ≤ Yn) (hc0 : 0 ≤ c)
    (h1 : Yn * p ≤ K / T) (hp : 0 ≤ p) (hd : d ≤ K * (T * A + G)) (hy : y ≤ K * (A + G))
    (hxu : xu ≤ K * (T * A + G)) (hxv : xv ≤ K * (T * A + G)) (hc : c ≤ K / P * G)
    (hη : η ≤ K * (K / P * G) + 32 / P ^ 3 * (2 * y + xu + xv)) (hb : Yn * b ≤ K * η)
    (hq₂ : q₂ ≤ p * (K ^ 2 * P)) (hq : q ≤ p * (3 * d + 5 * y) + b + c * q₂) :
    Yn * q ≤ 138 * K ^ 4 * (A + G / T) := by
  have hT0 : 0 < T := by linarith
  have hP0 : 0 < P := by linarith
  have hK0 : 0 < K := by linarith
  have hX0 : 0 ≤ A + G / T := by positivity
  have hTX : T * A + G = T * (A + G / T) := by field_simp
  have hAX : A + G ≤ T * (A + G / T) := by
    rw [← hTX]
    have := le_mul_of_one_le_left hA hT
    linarith
  obtain ⟨X, hX⟩ : ∃ X, X = A + G / T := ⟨_, rfl⟩
  rw [← hX] at hX0 hTX hAX ⊢
  rw [hTX] at hd hxu hxv
  have hy' : y ≤ K * (T * X) := hy.trans (mul_le_mul_of_nonneg_left hAX hK0.le)
  -- drift
  have s1 : Yn * p * (3 * d + 5 * y) ≤ 8 * K ^ 2 * X := by
    have k1 : 3 * d + 5 * y ≤ 8 * K * (T * X) := by linarith
    calc Yn * p * (3 * d + 5 * y) ≤ Yn * p * (8 * K * (T * X)) := mul_le_mul_of_nonneg_left k1 (mul_nonneg hYn hp)
      _ ≤ K / T * (8 * K * (T * X)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 8 * K ^ 2 * X := by field_simp
  -- reaction
  have hGT : G / T ≤ X := by rw [hX]; linarith
  have hPT : T ≤ P := by rw [← hTP]; exact le_mul_of_one_le_left hT0.le hT
  have hGP : G / P ≤ X := (div_le_div_of_nonneg_left hG hT0 hPT).trans hGT
  have hTP3 : T / P ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hPT.trans (le_self_pow₀ hP (by norm_num))
  have s2 : Yn * b ≤ K ^ 3 * X + 128 * K ^ 2 * X := by
    have k1 : 32 / P ^ 3 * (2 * y + xu + xv) ≤ 128 * K * X := by
      calc 32 / P ^ 3 * (2 * y + xu + xv) ≤ 32 / P ^ 3 * (4 * K * (T * X)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 128 * K * X * (T / P ^ 3) := by ring
        _ ≤ 128 * K * X * 1 := mul_le_mul_of_nonneg_left hTP3 (by positivity)
        _ = _ := mul_one _
    have k2 : K * (K / P * G) ≤ K ^ 2 * X := by
      calc K * (K / P * G) = K ^ 2 * (G / P) := by ring
        _ ≤ K ^ 2 * X := mul_le_mul_of_nonneg_left hGP (by positivity)
    calc Yn * b ≤ K * η := hb
      _ ≤ K * (K ^ 2 * X + 128 * K * X) := mul_le_mul_of_nonneg_left (hη.trans (add_le_add k2 k1)) hK0.le
      _ = _ := by ring
  -- the scaling column
  have s3 : Yn * (c * q₂) ≤ K ^ 4 * X := by
    calc Yn * (c * q₂) ≤ Yn * (c * (p * (K ^ 2 * P))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq₂ hc0) hYn
      _ = c * (Yn * p) * (K ^ 2 * P) := by ring
      _ ≤ K / P * G * (K / T) * (K ^ 2 * P) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hc h1 (mul_nonneg hYn hp) (by positivity)
      _ = K ^ 4 * (G / T) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hGT (by positivity)
  have s4 : Yn * q ≤ Yn * p * (3 * d + 5 * y) + Yn * b + Yn * (c * q₂) := by
    have := mul_le_mul_of_nonneg_left hq hYn
    linarith
  have hK2 : K ^ 2 * X ≤ K ^ 4 * X := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) hX0
  have hK3 : K ^ 3 * X ≤ K ^ 4 * X := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) hX0
  linarith

set_option maxHeartbeats 2000000 in
/-- **Proposition `uc8:E3frame`** (paper lines 27551–27605) at the level of the profile family: for `j ∈ {1, 2}` and
`R ∈ ran Q` continuous with `(1 + x)R ∈ X²`,
`‖Φ_j‖_𝒴|ψ_j(𝓛̇S_jR)| ≤ N(a)[‖(1 + x)R‖ + ‖R‖_𝒢/√P]`. -/
theorem frame_row_deriv_family {ν : ℝ} (hν23 : 2 / 3 ≤ ν) {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin}
    {lam : ModeIdx → ℝ → ℝ} (hN : IsNamed PF lam) {M H J Kg : ℝ} (hM : 801 ≤ M) (hH : 6 ≤ H) (hJ : 0 ≤ J)
    (hKg : 0 ≤ Kg)
    (hrow : ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₁ : ℝ, ∀ β (hβ : βmin ≤ β), β₁ ≤ β →
      ∀ j : ModeIdx, (j = .frame1 ∨ j = .frame2) →
        augNorm (PF.coupled β hβ) ω M ((PF.five β hβ).phi j : H2Space (refA ν β)) ((PF.five β hβ).eig j) ≤
          C * refA ν β ^ n ∧
        augNorm (PF.coupled β hβ) ω M ((PF.five β hβ).phi j : H2Space (refA ν β)) ((PF.five β hβ).eig j) *
          ‖(PF.five β hβ).psi j‖ ≤ C * refA ν β ^ n / √(Dyn.refP ν β) ∧
        ‖(PF.five β hβ).psi j‖ ≤ C * refA ν β ^ n / √(Dyn.refP ν β)) :
    ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₁ : ℝ, ∀ β (hβ : βmin ≤ β), β₁ ≤ β →
      ∀ j : ModeIdx, (j = .frame1 ∨ j = .frame2) → ∀ N P : ℝ, N = C * refA ν β ^ n → P = Dyn.refP ν β →
      ∀ (R V : H2Space (refA ν β)) (Ru Rv : ℝ → ℂ) (A G : ℝ), (PF.five β hβ).projCentral R = 0 →
        ContinuousOn Ru (Ici 0) → ContinuousOn Rv (Ici 0) →
        (R.1 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] Ru → (R.2 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] Rv →
        MemLp (wt Ru) 2 (ouMeasure (refA ν β)) → MemLp (wt Rv) 2 (ouMeasure (refA ν β)) →
        A = ‖R10.toLpOU (refA ν β) (wt Ru)‖ + ‖R10.toLpOU (refA ν β) (wt Rv)‖ →
        R10.PreparedLow P H J Kg G R →
        V = cauchyRes (PF.coupled β hβ).res ((PF.five β hβ).eig j : ℂ) ((PF.five β hβ).rad j)
          ((PF.five β hβ).eig j : ℂ) R →
        ∀ hV : V ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha),
        augNorm (PF.coupled β hβ) ω M ((PF.five β hβ).phi j : H2Space (refA ν β)) ((PF.five β hβ).eig j) *
          ‖(PF.five β hβ).psi j (opDot (PF.coupled β hβ) (dom0OfDom (PF.coupled β hβ).ha ⟨V, hV⟩))‖ ≤
            N * (A + G / √P) := by
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hn := hN.named
  obtain ⟨C₁, n₁, hC₁, β₁, h1⟩ := frame_drift_family hν23 hN hM hH hJ hKg (by
    obtain ⟨C, n, hC, β₁, h⟩ := hrow
    exact ⟨C, n, hC, β₁, fun β hβ hb j hj => (h β hβ hb j hj).2.2⟩)
  obtain ⟨C₂, n₂, hC₂, β₂, h2⟩ := hrow
  obtain ⟨C₃, n₃, hC₃, β₃, h3⟩ := frame_burn_residue_family hN (M := M) (by linarith)
  obtain ⟨β₄, h4⟩ := react_density_family
  obtain ⟨β₅, h5⟩ := opDot_split_family
  obtain ⟨β₆, h6⟩ := LdotFa_family hνI (B := βmin) fun β hβ => ⟨PF.coupled β hβ⟩
  obtain ⟨C₇, β₇, hC₇, h7⟩ := FaDot_norm_family
  obtain ⟨C₈, hC₈, h8⟩ := F0_norm_family
  obtain ⟨β₈, h8'⟩ := h8 ν hνI
  obtain ⟨C₉, β₉, hC₉, h9⟩ := weighted_columns_family hνI
  obtain ⟨β₁₀, h10⟩ := frame_poles_family hνI hn 1
  obtain ⟨β₁₁, h11⟩ := family_a_mu_large canonColdFamily 1 one_pos
  obtain ⟨β₁₂, h12⟩ := ampv4_family_column canonColdFamily hν1 hν2
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = C₁ + C₂ + C₃ + C₇ + C₈ + C₉ + 10 ^ 19 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = n₁ + n₂ + n₃ + 7 := ⟨_, rfl⟩
  have hC₀1 : 1 ≤ C₀ := by rw [hC₀]; linarith
  refine ⟨138 * C₀ ^ 4, 4 * m, by nlinarith [one_le_pow₀ hC₀1 (n := 4)],
    max (max (max β₁ β₂) (max β₃ β₄)) (max (max (max β₅ (β₆ + 1)) (max β₇ (β₈ + 1)))
      (max (max (β₉ + 1) β₁₀) (max (max β₁₁ β₁₂) βa))),
    fun β hβ hb j hj N P hNd hPd R V Ru Rv A G hQ cu cv ru rv mu mv hA hG hV hVm => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨⟨b5, b6⟩, b7, b8⟩, ⟨b9, b10⟩, ⟨b11, b12⟩, ba⟩ := hb
  subst hPd
  obtain ⟨ha5, haP⟩ := hβa β ba ν hνI
  have ha0 : 0 < refA ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β := by linarith
  -- one polynomial for all bounds
  obtain ⟨K, hKd⟩ : ∃ K, K = C₀ * refA ν β ^ m := ⟨_, rfl⟩
  have hC₀0 : 0 ≤ C₀ := by linarith
  have hKm : ∀ {C : ℝ} {k : ℕ}, 0 ≤ C → C ≤ C₀ → k ≤ m → C * refA ν β ^ k ≤ K := by
    intro C k h10 h11 h12
    rw [hKd]
    exact mul_le_mul h11 (pow_le_pow_right₀ ha1 h12) (by positivity) hC₀0
  have hK1 : 1 ≤ K := by
    have := hKm (C := 1) (k := 0) zero_le_one hC₀1 (Nat.zero_le _)
    simpa using this
  have K1 : C₁ * refA ν β ^ n₁ ≤ K := hKm (by linarith) (by rw [hC₀]; linarith) (by omega)
  have K2 : C₂ * refA ν β ^ n₂ ≤ K := hKm (by linarith) (by rw [hC₀]; linarith) (by omega)
  have K3 : C₃ * refA ν β ^ n₃ ≤ K := hKm (by linarith) (by rw [hC₀]; linarith) (by omega)
  have K4 : 10 ^ 19 * refA ν β ^ 5 ≤ K := hKm (by norm_num) (by rw [hC₀]; linarith) (by omega)
  have K7 : C₇ * refA ν β ^ 7 ≤ K := hKm hC₇ (by rw [hC₀]; linarith) (by omega)
  have K8 : C₈ * refA ν β ≤ K := by
    have := hKm (C := C₈) (k := 1) (by linarith) (by rw [hC₀]; linarith) (by omega)
    simpa using this
  have K9 : C₉ ≤ K := by
    have := hKm (C := C₉) (k := 0) (by linarith) (by rw [hC₀]; linarith) (Nat.zero_le _)
    simpa using this
  have K0 : 10 ^ 19 * refA ν β ≤ K := by
    have := hKm (C := 10 ^ 19) (k := 1) (by norm_num) (by rw [hC₀]; linarith) (by omega)
    simpa using this
  obtain ⟨T, hT⟩ : ∃ T, T = √(Dyn.refP ν β) := ⟨_, rfl⟩
  have hTT : T * T = Dyn.refP ν β := by rw [hT]; exact Real.mul_self_sqrt hP0.le
  have hT1 : 1 ≤ T := by rw [hT]; exact Real.one_le_sqrt.mpr hP1
  have hG0 : 0 ≤ G := FimiRed.preparedLow_nonneg hP0 hG
  have hA0 : 0 ≤ A := by rw [hA]; exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  obtain ⟨-, r1, r2, -, h10'⟩ := h10 β b10
  have r1' := abs_le.mp r1
  have r2' := abs_le.mp r2
  have he : (PF.five β hβ).eig j = lam j β := hN.eig_eq β hβ j
  have hl : |2 * refA ν β - lam j β| ≤ 2 * refA ν β := by
    rcases hj with rfl | rfl
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨-, hμ0, hμ1⟩ := h11 β b11 ν hνI
  have hμ0' : 0 < refMu ν β := hμ0
  have hμ1' : refMu ν β ≤ 1 := hμ1
  obtain ⟨-, -, -, -, da1, da2, dm, -⟩ := h12 β b12
  have hda : |β * deriv (refA ν) β| ≤ 3 := by
    have d1 : 9 / 5 ≤ β * deriv (refA ν) β := da1
    have d2 : β * deriv (refA ν) β ≤ 11 / 5 := da2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdm : |β * deriv (refMu ν) β| ≤ 5 := by
    have d1 : |β * deriv (refMu ν) β| ≤ 5 * refMu ν β := dm
    linarith
  obtain ⟨-, y2, y3⟩ := h2 β hβ b2 j hj
  have hburn := h3 β hβ b3 j hj
  obtain ⟨c, Y, hVY, hc, hy, hYn, hd, hxu, hxv⟩ := h1 β hβ b1 j hj _ _ rfl rfl R V Ru Rv A G hQ cu cv ru rv mu mv hA
    hG hV
  have hYf : (0 : ℝ) ≤ augNorm (PF.coupled β hβ) ω M ((PF.five β hβ).phi j : H2Space (refA ν β))
      ((PF.five β hβ).eig j) := augNorm_nonneg _ _ _ _ _
  -- the decomposition of the element of the fixed domain
  have hFd : refColAt ν β (refA ν β) ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha) :=
    (PF.five β hβ).hFa_dom
  have hw : dom0OfDom (PF.coupled β hβ).ha ⟨V, hVm⟩ = dom0OfDom (PF.coupled β hβ).ha Y +
      c • dom0OfDom (PF.coupled β hβ).ha ⟨refColAt ν β (refA ν β), hFd⟩ := by
    apply dom0Incl_injective
    rw [map_add, map_smul, dom0Incl_dom0OfDom, dom0Incl_dom0OfDom, dom0Incl_dom0OfDom]
    exact hVY
  rw [hw, map_add, map_smul, map_add, map_smul]
  -- the reaction density
  obtain ⟨Hd, hHd⟩ : ∃ Hd : ℝ → ℂ, Hd = fun x => hDensC ν β (ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).1 x)
    (ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).2 x) x := ⟨_, rfl⟩
  obtain ⟨hHm, hHn⟩ := h4 β b4 ν hνI (PF.coupled β hβ) M hM Y Hd hHd
  have hsplit := h5 ν hνI β b5 (PF.coupled β hβ) (dom0OfDom (PF.coupled β hβ).ha Y) (R10.toLpOU (refA ν β) Hd) (by
    refine (toLpOU_ae hHm).trans (ae_of_all _ fun x => ?_)
    rw [hHd]; rfl)
  rw [dom0ToDom_dom0OfDom, dom0Incl_dom0OfDom] at hsplit
  obtain ⟨h, hh⟩ : ∃ h, h = R10.toLpOU (refA ν β) Hd := ⟨_, rfl⟩
  rw [← hh] at hsplit hHn
  have hq1 : ‖(PF.five β hβ).psi j (opDot (PF.coupled β hβ) (dom0OfDom (PF.coupled β hβ).ha Y))‖ ≤
      ‖(PF.five β hβ).psi j‖ * (3 * ‖dilProd (PF.coupled β hβ).ha Y‖ + 5 * ‖(Y : H2Space (refA ν β))‖) +
        ‖(PF.five β hβ).psi j (R10.burnSource ν (PF.coupled β hβ).prof h)‖ := by
    rw [hsplit, map_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hda (norm_nonneg _)
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul hdm ?_ (norm_nonneg _) (by norm_num)
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact norm_fst_le (Y : H2Space (refA ν β))
  -- the scaling column
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ ∈ nonEig (PF.coupled β hβ).linOp := by
    obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty (x := ((PF.five β hβ).eig j : ℂ))).mpr
      ((PF.five β hβ).hrad_pos j).le
    exact ⟨z, sphere_sub (PF.five β hβ) j hz⟩
  have hLF := h6 β (by linarith) (PF.coupled β hβ) z₀ hz₀ hFd ((PF.five β hβ).psi j) ((PF.five β hβ).eig j : ℂ)
    fun w => psi_linOp (PF.five β hβ) j w
  have nF : ‖refColAt ν β (refA ν β)‖ ≤ K * Dyn.refP ν β :=
    (h9 β (by linarith)).2.2.2.2.trans (mul_le_mul_of_nonneg_right K9 hP0.le)
  have nFd : ‖refFaDotAt ν β (refA ν β)‖ ≤ K * Dyn.refP ν β :=
    (h7 β b7 ν hνI).trans (mul_le_mul_of_nonneg_right K7 hP0.le)
  obtain ⟨nG, nGd⟩ := h8' β (by linarith)
  have nG' := nG.trans (mul_le_mul_of_nonneg_right K8 hP0.le)
  have nGd' := nGd.trans (mul_le_mul_of_nonneg_right K8 hP0.le)
  have hq2 : ‖(PF.five β hβ).psi j (opDot (PF.coupled β hβ)
      (dom0OfDom (PF.coupled β hβ).ha ⟨refColAt ν β (refA ν β), hFd⟩))‖ ≤
      ‖(PF.five β hβ).psi j‖ * (K ^ 2 * Dyn.refP ν β) := by
    have hp := norm_nonneg ((PF.five β hβ).psi j)
    have hKP0 : 0 ≤ K * Dyn.refP ν β := by positivity
    have app : ∀ (t : ℂ) (B : ℝ) (U : H2Space (refA ν β)), ‖t‖ ≤ B → 0 ≤ B → ‖U‖ ≤ K * Dyn.refP ν β →
        ‖t * (PF.five β hβ).psi j U‖ ≤ B * (‖(PF.five β hβ).psi j‖ * (K * Dyn.refP ν β)) := by
      intro t B U k1 k2 k3
      rw [norm_mul]
      exact mul_le_mul k1 ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left k3 hp))
        (norm_nonneg _) k2
    have t1 := app (((2 * refA ν β : ℝ) : ℂ) - ((PF.five β hβ).eig j : ℂ)) (2 * refA ν β)
      (refFaDotAt ν β (refA ν β)) (by
        rw [he, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hl) (by linarith) nFd
    have t2 := app ((2 * (β * deriv (refA ν) β) : ℝ) : ℂ) 6 (refColAt ν β (refA ν β)) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
      (by norm_num) nF
    have t3 := app ((2 * (β * deriv (refMu ν) β) : ℝ) : ℂ) 10 (FimiTwo.refF0At ν β (refA ν β)) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
      (by norm_num) nG'
    have t4 := app ((2 * refMu ν β : ℝ) : ℂ) 2 (refF0DotAt ν β (refA ν β)) (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hμ0']; linarith) (by norm_num) nGd'
    rw [hLF]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add t1 t2)) t3)) t4).trans ?_)
    have hKa : 2 * refA ν β + 18 ≤ K := by linarith
    have hW : 0 ≤ ‖(PF.five β hβ).psi j‖ * (K * Dyn.refP ν β) := mul_nonneg hp hKP0
    calc _ = (2 * refA ν β + 18) * (‖(PF.five β hβ).psi j‖ * (K * Dyn.refP ν β)) := by ring
      _ ≤ K * (‖(PF.five β hβ).psi j‖ * (K * Dyn.refP ν β)) := mul_le_mul_of_nonneg_right hKa hW
      _ = _ := by ring
  -- arithmetic
  rw [← hT] at y2 hd hxu hxv ⊢
  have hNK : N = 138 * K ^ 4 := by rw [hNd, hKd]; ring
  rw [hNK]
  have hTAG : 0 ≤ T * A + G := by positivity
  have hAG : 0 ≤ A + G := by positivity
  refine frame_arith (K := K) (P := Dyn.refP ν β) (T := T) (p := ‖(PF.five β hβ).psi j‖)
    (d := ‖dilProd (PF.coupled β hβ).ha Y‖) (y := ‖(Y : H2Space (refA ν β))‖)
    (b := ‖(PF.five β hβ).psi j (R10.burnSource ν (PF.coupled β hβ).prof h)‖) (η := ‖h‖)
    (c := ‖c‖) hK1 hP1 hT1 hTT hA0 hG0 hYf (norm_nonneg _)
    (y2.trans (div_le_div_of_nonneg_right K2 (by linarith))) (norm_nonneg _)
    (hd.trans (mul_le_mul_of_nonneg_right K1 hTAG)) (hYn.trans (mul_le_mul_of_nonneg_right K1 hAG))
    (hxu.trans (mul_le_mul_of_nonneg_right K1 hTAG)) (hxv.trans (mul_le_mul_of_nonneg_right K1 hTAG))
    (hc.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right K1 hP0.le) hG0))
    (hHn.trans (add_le_add (mul_le_mul K4 (hy.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right K1 hP0.le) hG0)) (R10.y0Norm_nonneg _ _ _ _ _) (by linarith)) le_rfl))
    ((hburn h).trans (mul_le_mul_of_nonneg_right K3 (norm_nonneg _))) hq2 ?_
  refine (norm_add_le _ _).trans (add_le_add hq1 ?_)
  rw [smul_eq_mul, norm_mul]

/-- The norm of the augmented column scales with the normalization. -/
lemma augNorm_gauge {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}
    (hN : IsNamed PF lam) (G : SmoothModes PF lam) (j : ModeIdx) {β : ℝ} (h₀ : βmin ≤ β) (hb : G.βs < β)
    (hP : 0 < Dyn.refP ν β) (M : ℝ) :
    R10.y0C2Norm (PF.coupled β h₀).ha (PF.coupled β h₀).prof (Dyn.refP ν β) M
        ((G.PhiA j h₀).1, (G.PhiA j h₀).2, (lam j β : ℂ) * (G.PhiA j h₀).2) =
      |G.g j β| * augNorm (PF.coupled β h₀) ω M ((PF.five β h₀).phi j : H2Space (refA ν β))
        ((PF.five β h₀).eig j) := by
  have hω := PF.hwPin
  have hφd : ((PF.five β h₀).phi j : H2Space (refA ν β)) ∈
      (ouDomain (PF.coupled β h₀).ha).prod (ouDomain (PF.coupled β h₀).ha) := ((PF.five β h₀).phi j).2
  have hφf := R10.pairFormDomain.of_ouDomain hφd
  have hFf : R10.pairFormDomain (PF.coupled β h₀).ha (refColAt ν β (refA ν β)) :=
    R10.pairFormDomain.of_ouDomain (PF.five β h₀).hFa_dom
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t = (G.g j β : ℂ) := ⟨_, rfl⟩
  have hφe : G.phi j h₀ = t • ((PF.five β h₀).phi j : H2Space (refA ν β)) := by rw [ht]; exact G.phi_eq j h₀ hb
  have hφD : G.phi j h₀ ∈ (ouDomain (PF.coupled β h₀).ha).prod (ouDomain (PF.coupled β h₀).ha) := by
    rw [hφe]; exact Submodule.smul_mem _ _ hφd
  obtain ⟨c, hc⟩ : ∃ c, c = R10.pinX (PF.coupled β h₀).ha ω (Dyn.refP ν β) (profW' ν β)
    ((PF.five β h₀).phi j : H2Space (refA ν β)) := ⟨_, rfl⟩
  have hcp : G.cPin j h₀ = t * c := by
    unfold SmoothModes.cPin
    rw [pinH_eq_pinX (PF.coupled β h₀).ha hω hP hφD, hφe,
      R10.pinX_smul hP hω.1.continuous hω.2.1 t hφf.2, hc]
  obtain ⟨k, hk⟩ : ∃ k, k = (Dyn.refP ν β : ℂ) * c / ((lam j β : ℂ) + (Dyn.refP ν β : ℂ)) := ⟨_, rfl⟩
  have hkA : G.kA j h₀ = t * k := by
    unfold SmoothModes.kA
    rw [hcp, hk]; ring
  have e1 : (G.PhiA j h₀).1 = t • (((PF.five β h₀).phi j : H2Space (refA ν β)) - k • refColAt ν β (refA ν β)) := by
    show G.phi j h₀ - G.kA j h₀ • refColAt ν β (refA ν β) = _
    rw [hφe, hkA, smul_sub, smul_smul]
  have e2 : (G.PhiA j h₀).2 = t * k := hkA
  have e3 : augNorm (PF.coupled β h₀) ω M ((PF.five β h₀).phi j : H2Space (refA ν β)) ((PF.five β h₀).eig j) =
      R10.y0Norm (PF.coupled β h₀).ha (PF.coupled β h₀).prof (Dyn.refP ν β) M
        (((PF.five β h₀).phi j : H2Space (refA ν β)) - k • refColAt ν β (refA ν β)) + ‖k‖ + ‖(lam j β : ℂ) * k‖ := by
    rw [hN.eig_eq, hk, hc]; rfl
  have e4 : ‖t‖ = |G.g j β| := by rw [ht, Complex.norm_real, Real.norm_eq_abs]
  rw [e3, e1, e2, ← e4]
  show R10.y0Norm _ _ _ M (t • _) + ‖t * k‖ + ‖(lam j β : ℂ) * (t * k)‖ = _
  rw [FimiRed.y0Norm_smul _ _ hP t (hφf.sub (hFf.smul k)), norm_mul, norm_mul, norm_mul, norm_mul]
  ring

set_option maxHeartbeats 1000000 in
/-- **Proposition `uc8:E3frame`** (paper lines 27551–27605), for the constructed family. Let `M ≥ 801` (the width of the
observation strip) and let the prepared class have `H ≥ 6`. For `j ∈ {1, 2}`, in any normalization of the modes, and
for every `R ∈ ran Q` which is continuous on `[0, ∞)` with `(1 + x)R ∈ X²` and `‖R‖_𝒢 ≤ G`,
`‖Φ_j‖_𝒴|ψ_j(𝓛̇S_jR)| ≤ N(a)[‖(1 + x)R‖_{X²} + ‖R‖_𝒢/√P]`.

The factor `ϖ_j ≥ 1` of the paper is not needed. The growth hypotheses of the paper (`R, R′` polynomially bounded and
the columns of polynomial growth) are not needed either: only continuity and `(1 + x)R ∈ X²` are used. -/
theorem uc8_E3frame_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∀ {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ},
      IsNamed PF lam → ∀ G : SmoothModes PF lam, ∀ M H J Kg : ℝ, 801 ≤ M → 6 ≤ H → 0 ≤ J → 0 ≤ Kg →
      ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ β, β₁ < β → ∀ (h₀ : βmin ≤ β) (N P : ℝ),
        N = C * refA ν β ^ n → P = Dyn.refP ν β →
      ∀ j : ModeIdx, (j = .frame1 ∨ j = .frame2) →
        ∀ (R : H2Space (refA ν β)) (Ru Rv : ℝ → ℂ) (Gp : ℝ), (PF.five β h₀).projCentral R = 0 →
          ContinuousOn Ru (Ici 0) → ContinuousOn Rv (Ici 0) →
          (R.1 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] Ru → (R.2 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] Rv →
          MemLp (fun x => ((1 + x : ℝ) : ℂ) * Ru x) 2 (ouMeasure (refA ν β)) →
          MemLp (fun x => ((1 + x : ℝ) : ℂ) * Rv x) 2 (ouMeasure (refA ν β)) →
          R10.PreparedLow P H J Kg Gp R →
          R10.y0C2Norm (PF.coupled β h₀).ha (PF.coupled β h₀).prof P M
              ((G.PhiA j h₀).1, (G.PhiA j h₀).2, (lam j β : ℂ) * (G.PhiA j h₀).2) *
            ‖G.psi j h₀ (opDot (PF.coupled β h₀) (G.redSD j h₀ R))‖ ≤
          N * (‖R10.toLpOU (refA ν β) (fun x => ((1 + x : ℝ) : ℂ) * Ru x)‖ +
            ‖R10.toLpOU (refA ν β) (fun x => ((1 + x : ℝ) : ℂ) * Rv x)‖ + Gp / √P) := by
  obtain ⟨ε₁, hε₁, h1⟩ := frame_row_size_family
  refine ⟨min ε₁ (1 / 5), lt_min hε₁ (by norm_num), fun {ν} hL1 hL2 => ?_⟩
  intro ω βmin PF lam hN G M H J Kg hM hH hJ hKg
  have hν0 : 0 < ν := by linarith [PF.hν1]
  have hν23 : 2 / 3 ≤ ν := by
    have h5 : ν⁻¹ < 6 / 5 := by
      have := min_le_right ε₁ (1 / 5 : ℝ); linarith
    rw [inv_lt_comm₀ hν0 (by norm_num)] at h5
    have h6 : ((6 : ℝ) / 5)⁻¹ = 5 / 6 := by norm_num
    rw [h6] at h5; linarith
  have hrow := h1 hL1 (lt_of_lt_of_le hL2 (by linarith [min_le_left ε₁ (1 / 5 : ℝ)])) hN M (by linarith)
  obtain ⟨C, n, hC, β₁, h2⟩ := frame_row_deriv_family hν23 hN hM hH hJ hKg hrow
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  refine ⟨C, n, hC, max (max β₁ G.βs) βa, (le_max_right _ _).trans (le_max_left _ _),
    fun β hβ h₀ N P hNd hPd j hj R Ru Rv Gp hQ cu cv ru rv mu mv hG => ?_⟩
  simp only [max_lt_iff] at hβ
  obtain ⟨⟨b1, b2⟩, ba⟩ := hβ
  obtain ⟨ha5, haP⟩ := hβa β ba.le ν ⟨PF.hν1, PF.hν2.le⟩
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have h3 := h2 β h₀ b1.le j hj N P hNd hPd R (G.redS j h₀ R) Ru Rv _ Gp hQ cu cv ru rv mu mv rfl hG rfl
    (redS_eq G j h₀ R).choose
  subst hPd
  rw [augNorm_gauge hN G j h₀ b2 hP0 M, G.psi_eq j h₀ b2, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have hg : 0 < |G.g j β| := abs_pos.mpr (G.g_ne j β)
  refine le_trans (le_of_eq ?_) h3
  have e : opDot (PF.coupled β h₀) (G.redSD j h₀ R) = opDot (PF.coupled β h₀)
      (dom0OfDom (PF.coupled β h₀).ha ⟨G.redS j h₀ R, (redS_eq G j h₀ R).choose⟩) := rfl
  rw [e]
  field_simp

end ThermoBlowup.Exact
