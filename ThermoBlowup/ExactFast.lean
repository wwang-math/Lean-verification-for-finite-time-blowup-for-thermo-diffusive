/-
Copyright (c) 2026. All rights reserved.

# Lemma `uc8:fast`: the fast eigenpair in the Hilbert normalization

**`uc8_fast_family`**: for the constructed family and the normalization `‖φ_f‖ = 1` of the paper,
`‖ψ_f‖ ≤ C`, `‖S_f‖ ≤ CP⁻²`, `‖Φ_f‖_𝒴 ≤ N(a)P`, `|γ_f| ≤ N(a)` and `|ψ_f(𝓛̇S_fR)| ≤ N(a)‖R‖ ≤ N(a)‖(1 + x)R‖`.
-/
import ThermoBlowup.ExactFastGraph

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold

/-- `‖g‖ ≤ ‖(1 + x)g‖` in `L²(e^{−ax²/2})`. -/
lemma toLpOU_le_weighted {a : ℝ} {g : ℝ → ℝ}
    (hg : MemLp (fun x => (((1 + x) * g x : ℝ) : ℂ)) 2 (ouMeasure a)) :
    ‖R10.toLpOU a (fun x => (g x : ℂ))‖ ≤ ‖R10.toLpOU a (fun x => (((1 + x) * g x : ℝ) : ℂ))‖ := by
  by_cases h : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a)
  · rw [R10.toLpOU_eq_of_memLp h, R10.toLpOU_eq_of_memLp hg]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h.coeFn_toLp, hg.coeFn_toLp, ae_pos_ouMeasure a] with x h1 h2 hx
    rw [h1, h2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by linarith : 0 < 1 + x)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
  · have : R10.toLpOU a (fun x => (g x : ℂ)) = 0 := by unfold R10.toLpOU; exact dite_eq_right h
    rw [this, norm_zero]; exact norm_nonneg _

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- The Hilbert norm of the normalized column. -/
lemma SmoothModes.phi_normalized (G : SmoothModes PF lam) {i : ModeIdx}
    (hG : ∀ β (hβ : βmin ≤ β), G.g i β ^ 2 * (‖((PF.five β hβ).phi i : H2Space (refA ν β)).1‖ ^ 2 +
      ‖((PF.five β hβ).phi i : H2Space (refA ν β)).2‖ ^ 2) = 1) {β : ℝ} (h₀ : βmin ≤ β) (hb : G.βs < β) :
    ‖(G.phi i h₀).1‖ ^ 2 + ‖(G.phi i h₀).2‖ ^ 2 = 1 ∧ ‖G.phi i h₀‖ ≤ 1 := by
  have h9 : ‖(G.phi i h₀).1‖ ^ 2 + ‖(G.phi i h₀).2‖ ^ 2 = 1 := by
    rw [← hG β h₀, G.phi_eq i h₀ hb]
    show ‖(G.g i β : ℂ) • ((PF.five β h₀).phi i : H2Space (refA ν β)).1‖ ^ 2 +
      ‖(G.g i β : ℂ) • ((PF.five β h₀).phi i : H2Space (refA ν β)).2‖ ^ 2 = _
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    ring
  obtain ⟨n1, n2⟩ := norm_le_one_of_sq (norm_nonneg _) (norm_nonneg _) h9.le
  exact ⟨h9, by rw [Prod.norm_def]; exact max_le n1 n2⟩

/-- **`‖xφ_f‖² ≤ K`** for the normalized fast column. -/
theorem fast_xnorm_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∀ {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ},
      IsNamed PF lam → ∀ G : SmoothModes PF lam,
      (∀ β (hβ : βmin ≤ β), G.g .fast β ^ 2 * (‖((PF.five β hβ).phi .fast : H2Space (refA ν β)).1‖ ^ 2 +
        ‖((PF.five β hβ).phi .fast : H2Space (refA ν β)).2‖ ^ 2) = 1) →
      ∃ K β₀ : ℝ, 0 ≤ K ∧ G.βs ≤ β₀ ∧ ∀ β, β₀ < β → ∀ h₀ : βmin ≤ β,
        0 ≤ (∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * (x ^ 2 *
          ((G.g .fast β * (PF.five β h₀).phiU .fast x) ^ 2 + (G.g .fast β * (PF.five β h₀).phiV .fast x) ^ 2))) ∧
        (∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * (x ^ 2 *
          ((G.g .fast β * (PF.five β h₀).phiU .fast x) ^ 2 + (G.g .fast β * (PF.five β h₀).phiV .fast x) ^ 2))) ≤ K := by
  obtain ⟨ε_star, hε, hQ⟩ := uc8_fastcol_family
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨Ω₁, lF, hlF, h2⟩ := hQ hL1 hL2
  intro ω βmin PF lam h G hG
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨C, hC, h2'⟩ := h2 PF.hwPin
  obtain ⟨K₂, hK₂, h2''⟩ := h2' 0 2 0 le_rfl le_rfl le_rfl
  obtain ⟨β₁, b1⟩ := h2'' K₂ le_rfl
  obtain ⟨β₂, b2⟩ := h.named.eq_fast hlF
  obtain ⟨β₃, b3⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₄, b4⟩ := h.columns_classical
  have hw0 : 0 ≤ ∫ x in Ioi (0 : ℝ), ouW 2 x * (x * (1 + x)) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (ouW_pos 2 x).le (sq_nonneg _)
  refine ⟨4 + 2 * C ^ 2 * Real.exp 4 * ∫ x in Ioi (0 : ℝ), ouW 2 x * (x * (1 + x)) ^ 2,
    max (max G.βs β₁) (max β₂ (max β₃ β₄)), by positivity, (le_max_left _ _).trans (le_max_left _ _),
    fun β hβ h₀ => ?_⟩
  simp only [max_lt_iff] at hβ
  obtain ⟨⟨hb, g1⟩, g2, g3, g4⟩ := hβ
  have hfac := b3 β g3.le ν hνI
  have ha5 : (50000 : ℝ) ≤ refA ν β := hfac.ha
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := hfac.hPb
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hPe : Dyn.refP ν β ≤ Real.exp (refA ν β) := by
    have h5 : Real.log (Dyn.refP ν β) ≤ refA ν β := hfac.hlogP
    rwa [Real.log_le_iff_le_exp hP0] at h5
  have ha := (PF.coupled β h₀).ha
  obtain ⟨c1, c2⟩ := b4 β h₀ g4.le .fast
  obtain ⟨n1, n2⟩ := G.phi_normalized hG h₀ hb
  have heig : (PF.coupled β h₀).linOp (dom0ToDom (PF.coupled β h₀).ha (G.phiD .fast h₀)) =
      (lF β : ℂ) • G.phi .fast h₀ := by
    rw [G.op_phi .fast h₀ hb, b2 β g2.le]
  obtain ⟨k1, -⟩ := b1 β g1.le (PF.coupled β h₀)
    (dom0ToDom (PF.coupled β h₀).ha (G.phiD .fast h₀)) heig n1.le (Dyn.refP ν β) _ _ _ _ _ _ rfl
    rfl rfl rfl rfl rfl rfl
  have hval : ∀ x, 0 ≤ x → |G.g .fast β * (PF.five β h₀).phiU .fast x| ≤ C * Dyn.refP ν β * (1 + x) ∧
      |G.g .fast β * (PF.five β h₀).phiV .fast x| ≤ C * Dyn.refP ν β * (1 + x) := by
    intro x hx
    have h5 := k1 x hx
    have h6 : ((dom0ToDom (PF.coupled β h₀).ha (G.phiD .fast h₀) : _) : H2Space (refA ν β)) =
        (G.g .fast β : ℂ) • ((PF.five β h₀).phi .fast : H2Space (refA ν β)) := G.phi_eq .fast h₀ hb
    rw [h6] at h5
    obtain ⟨q1, q2⟩ := ouRep_smul_dom ha (G.g .fast β : ℂ) ((PF.five β h₀).phi .fast) hx
    rw [q1, q2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h5
    have r1 : |(PF.five β h₀).phiU .fast x| ≤
        ‖ouRep ha ((PF.five β h₀).phi .fast : H2Space (refA ν β)).1 x‖ := by
      unfold FiveModeData.phiU; rw [abs_of_nonneg hx]; exact Complex.abs_re_le_norm _
    have r2 : |(PF.five β h₀).phiV .fast x| ≤
        ‖ouRep ha ((PF.five β h₀).phi .fast : H2Space (refA ν β)).2 x‖ := by
      unfold FiveModeData.phiV; rw [abs_of_nonneg hx]; exact Complex.abs_re_le_norm _
    have r3 := mul_le_mul_of_nonneg_left r1 (abs_nonneg (G.g .fast β))
    have r4 := mul_le_mul_of_nonneg_left r2 (abs_nonneg (G.g .fast β))
    have r5 := mul_nonneg (abs_nonneg (G.g .fast β)) (abs_nonneg ((PF.five β h₀).phiU .fast x))
    have r6 := mul_nonneg (abs_nonneg (G.g .fast β)) (abs_nonneg ((PF.five β h₀).phiV .fast x))
    rw [abs_mul, abs_mul]
    exact ⟨by linarith, by linarith⟩
  refine xnorm_bound (by linarith) hP0 hPe (continuousOn_const.mul c1.cont0) (continuousOn_const.mul c2.cont0)
    (fun x hx => (hval x hx.le).1) (fun x hx => (hval x hx.le).2) (le_of_eq ?_)
  have hg0 := G.g_ne .fast β
  have henv : ∀ {f : ℝ → ℝ}, (∀ x, 0 ≤ x → |G.g .fast β * f x| ≤ C * Dyn.refP ν β * (1 + x)) →
      ∀ x, 0 < x → |f x| ≤ C * Dyn.refP ν β / |G.g .fast β| * (1 + x) ^ 1 := by
    intro f hf x hx
    have h5 := hf x hx.le
    rw [abs_mul] at h5
    rw [pow_one, div_mul_eq_mul_div, le_div_iff₀ (abs_pos.mpr hg0)]
    linarith
  obtain ⟨-, m1⟩ := sq_int ha c1.cont0 (henv fun x hx => (hval x hx).1)
  obtain ⟨-, m2⟩ := sq_int ha c2.cont0 (henv fun x hx => (hval x hx).2)
  have e1 : ((PF.five β h₀).phi .fast : H2Space (refA ν β)).1 =
      R10.toLpOU (refA ν β) (fun x => ((PF.five β h₀).phiU .fast x : ℂ)) := by
    rw [phi_eq_toX2 (PF.five β h₀) .fast]; rfl
  have e2 : ((PF.five β h₀).phi .fast : H2Space (refA ν β)).2 =
      R10.toLpOU (refA ν β) (fun x => ((PF.five β h₀).phiV .fast x : ℂ)) := by
    rw [phi_eq_toX2 (PF.five β h₀) .fast]; rfl
  have h7 := hG β h₀
  rw [e1, e2, m1, m2, mul_add, ← integral_const_mul, ← integral_const_mul] at h7
  rw [← h7]
  congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  · show ouW (refA ν β) x * (G.g .fast β * (PF.five β h₀).phiU .fast x) ^ 2 =
      G.g .fast β ^ 2 * (ouW (refA ν β) x * (PF.five β h₀).phiU .fast x ^ 2)
    ring
  · show ouW (refA ν β) x * (G.g .fast β * (PF.five β h₀).phiV .fast x) ^ 2 =
      G.g .fast β ^ 2 * (ouW (refA ν β) x * (PF.five β h₀).phiV .fast x ^ 2)
    ring

/-- The arithmetic of the bound of `𝓛̇`. -/
lemma dot_arith {a P Λ D W T : ℝ} (ha : 4 ≤ a) (hP : 0 < P) (hT : 0 ≤ T) (hΛ : 0 ≤ Λ)
    (hW0 : 0 ≤ W) (hW : W * P ^ 2 ≤ Λ * T) (hD : D ≤ 4 / a * (Λ * T + 400 * P ^ 2 * W)) :
    3 * D + 10 ^ 14 * (a + 1) ^ 3 * P ^ 2 * W ≤ 10 ^ 16 * Λ * a ^ 3 * T := by
  have h1 : 4 / a ≤ 1 := by rw [div_le_one (by linarith)]; exact ha
  have hLT : 0 ≤ Λ * T := mul_nonneg hΛ hT
  have h2 : Λ * T + 400 * P ^ 2 * W ≤ 401 * (Λ * T) := by linarith
  have h0 : 0 ≤ Λ * T + 400 * P ^ 2 * W := by positivity
  have h3 : D ≤ 401 * (Λ * T) := hD.trans ((mul_le_of_le_one_left h0 h1).trans h2)
  have h4 : (a + 1) ^ 3 ≤ 8 * a ^ 3 := by
    have := pow_le_pow_left₀ (by linarith : 0 ≤ a + 1) (by linarith : a + 1 ≤ 2 * a) 3
    calc (a + 1) ^ 3 ≤ (2 * a) ^ 3 := this
      _ = 8 * a ^ 3 := by ring
  have h5 : 10 ^ 14 * (a + 1) ^ 3 * P ^ 2 * W ≤ 8 * 10 ^ 14 * a ^ 3 * (Λ * T) := by
    calc 10 ^ 14 * (a + 1) ^ 3 * P ^ 2 * W = 10 ^ 14 * (a + 1) ^ 3 * (W * P ^ 2) := by ring
      _ ≤ 10 ^ 14 * (8 * a ^ 3) * (Λ * T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num)) hW (by positivity) (by positivity)
      _ = _ := by ring
  have h6 : (1 : ℝ) ≤ a ^ 3 := one_le_pow₀ (by linarith)
  have h7 : Λ * T ≤ a ^ 3 * (Λ * T) := le_mul_of_one_le_left hLT h6
  have h8 : 0 ≤ a ^ 3 * (Λ * T) := by positivity
  calc 3 * D + 10 ^ 14 * (a + 1) ^ 3 * P ^ 2 * W ≤ 1203 * (a ^ 3 * (Λ * T)) +
        8 * 10 ^ 14 * a ^ 3 * (Λ * T) := by linarith
    _ ≤ 10 ^ 16 * (a ^ 3 * (Λ * T)) := by linarith
    _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- **Lemma `uc8:fast` (the fast eigenpair in the `X`-gauge) for the constructed family.** Let `φ_f` be
normalized by `‖φ_f‖_{X²_β} = 1` (Hilbert norm) with a `C¹` choice of the sign in `β`, `ψ_fφ_f = 1`,
`γ_f = ψ_f(φ̇_f)`, `S_f = (λ_f − 𝓛)⁻¹(I − Π_f)`, `Φ_f = (φ_f − k_fF_a, k_f)`, `N = Ca^n`, `P = P_b`. For all
large `β`:

* `‖ψ_f‖ ≤ C` and `‖S_f‖_{X² → X²} ≤ CP⁻²`;
* `‖Φ_f‖_𝒴 ≤ NP` (strip `|η| ≤ M log P`);
* `|γ_f| ≤ N`;
* `|ψ_f(𝓛̇S_fR)| ≤ N‖R‖_{X²}` for every `R ∈ X²`; in particular `|ψ_f(𝓛̇S_fR)| ≤ N‖(1 + x)R‖_{X²}` for real
  `R = (u, v)` with `(1 + x)R ∈ X²` (inequality `(uc8:E3fast)`). -/
theorem uc8_fast_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∀ {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ},
      IsNamed PF lam → ∀ G : SmoothModes PF lam,
      (∀ β (hβ : βmin ≤ β), G.g .fast β ^ 2 * (‖((PF.five β hβ).phi .fast : H2Space (refA ν β)).1‖ ^ 2 +
        ‖((PF.five β hβ).phi .fast : H2Space (refA ν β)).2‖ ^ 2) = 1) →
      ∀ M : ℝ, 0 ≤ M → ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₁ : ℝ, G.βs ≤ β₁ ∧
      ∀ β, β₁ < β → ∀ (h₀ : βmin ≤ β) (N P : ℝ), N = C * refA ν β ^ n → P = Dyn.refP ν β →
        ‖G.psi .fast h₀‖ ≤ C ∧ ‖G.redS .fast h₀‖ ≤ C / P ^ 2 ∧
        R10.y0C2Norm (PF.coupled β h₀).ha (PF.coupled β h₀).prof P M
          ((G.PhiA .fast h₀).1, (G.PhiA .fast h₀).2, (lam .fast β : ℂ) * (G.PhiA .fast h₀).2) ≤ N * P ∧
        ‖G.gam .fast h₀‖ ≤ N ∧
        (∀ R : H2Space (refA ν β),
          ‖G.psi .fast h₀ (opDot (PF.coupled β h₀) (G.redSD .fast h₀ R))‖ ≤ N * ‖R‖) ∧
        ∀ u v : ℝ → ℝ, MemLp (fun x => (((1 + x) * u x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)) →
          MemLp (fun x => (((1 + x) * v x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)) →
          ‖G.psi .fast h₀ (opDot (PF.coupled β h₀) (G.redSD .fast h₀ (toX2 (refA ν β) u v)))‖ ≤
            N * ‖toX2 (refA ν β) (fun x => (1 + x) * u x) (fun x => (1 + x) * v x)‖ := by
  obtain ⟨ε₁, hε₁, hrow⟩ := fast_row_family
  obtain ⟨ε₂, hε₂, hx⟩ := fast_xnorm_family
  obtain ⟨ε₃, hε₃, hpp⟩ := pplus_family
  refine ⟨min (min ε₁ ε₂) (min ε₃ (1 / 5)), lt_min (lt_min hε₁ hε₂) (lt_min hε₃ (by norm_num)),
    fun {ν} hL1 hL2 => ?_⟩
  have m1 := min_le_left (min ε₁ ε₂) (min ε₃ (1 / 5))
  have m2 := min_le_right (min ε₁ ε₂) (min ε₃ (1 / 5))
  intro ω βmin PF lam h G hG M hM
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν56 : ν ∈ Icc (5 / 6 : ℝ) 1 := by
    refine ⟨?_, hν2.le⟩
    have h5 : ν⁻¹ < 6 / 5 := by
      have := m2.trans (min_le_right ε₃ (1 / 5)); linarith
    rw [inv_lt_comm₀ hν0 (by norm_num)] at h5
    have h6 : ((6 : ℝ) / 5)⁻¹ = 5 / 6 := by norm_num
    rw [h6] at h5; exact h5.le
  obtain ⟨C₁, β₁, hC₁, hβ₁, h1⟩ := hrow hL1
    (lt_of_lt_of_le hL2 (by linarith [m1.trans (min_le_left ε₁ ε₂)])) h G hG
  obtain ⟨K, β₂, hK, -, h2⟩ := hx hL1
    (lt_of_lt_of_le hL2 (by linarith [m1.trans (min_le_right ε₁ ε₂)])) h G hG
  obtain ⟨N₀, -⟩ := DynCold.exists_posPoly_ge 1 1
  obtain ⟨C₃, n₃, hC₃, β₃, -, h3⟩ := hpp hL1
    (lt_of_lt_of_le hL2 (by linarith [m2.trans (min_le_left ε₃ (1 / 5))])) h G hG N₀ M hM
  obtain ⟨Ω, hl⟩ := h.named.fast
  obtain ⟨hcΩ, β₄, h4⟩ := hl.bounds hνI
  obtain ⟨β₅, -, h5⟩ := SmoothModes.gam_formula h G hG
  obtain ⟨β₆, h6⟩ := opDot_bound_family
  obtain ⟨β₇, h7⟩ := dil_family
  obtain ⟨β₈, h8⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = max (2 * Ω) 100 := ⟨_, rfl⟩
  have hΛ1 : 100 ≤ Λ := by rw [hΛ]; exact le_max_right _ _
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = Λ * C₁ + 1 + C₁ := ⟨_, rfl⟩
  have hC₂1 : 1 ≤ C₂ := by rw [hC₂]; nlinarith
  have hC₂C₁ : C₁ ≤ C₂ := by rw [hC₂]; nlinarith
  refine ⟨C₃ + C₁ + K + 10 ^ 17 * (C₁ + 1) * (C₂ + Λ), n₃ + 3, by nlinarith,
    max (max β₁ β₂) (max (max β₃ β₄) (max (max β₅ β₆) (max β₇ β₈))),
    hβ₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun β hβ h₀ N P hN hP => ?_⟩
  simp only [max_lt_iff] at hβ
  obtain ⟨⟨g1, g2⟩, ⟨g3, g4⟩, ⟨g5, g6⟩, g7, g8⟩ := hβ
  have hb : G.βs < β := hβ₁.trans_lt g1
  have hfac := h8 β g8.le ν hνI
  have ha5 : (50000 : ℝ) ≤ refA ν β := hfac.ha
  have hP8 : (10 : ℝ) ^ 8 ≤ P := by rw [hP]; exact hfac.hPb
  have hP0 : 0 < P := by linarith
  have ha := (PF.coupled β h₀).ha
  have hda : |β * deriv (refA ν) β| ≤ 3 := by
    obtain ⟨a', h9, h10, h11⟩ := hfac.hda
    have e : deriv (refA ν) β = a' := h9.deriv
    rw [e, abs_le]; constructor <;> linarith
  obtain ⟨r1, r2, r3⟩ := h1 β g1 h₀
  rw [← hP] at r2
  have hS : ∀ X, ‖G.redS .fast h₀ X‖ * P ^ 2 ≤ C₁ * ‖X‖ := fun X => by
    have h9 := (ContinuousLinearMap.le_opNorm (G.redS .fast h₀) X).trans
      (mul_le_mul_of_nonneg_right r2 (norm_nonneg X))
    calc ‖G.redS .fast h₀ X‖ * P ^ 2 ≤ C₁ / P ^ 2 * ‖X‖ * P ^ 2 :=
          mul_le_mul_of_nonneg_right h9 (by positivity)
      _ = C₁ * ‖X‖ := by field_simp
  have hC₂0 : 0 ≤ C₂ := by linarith
  have hC₁0 := hC₁.le
  have han : ∀ m : ℕ, (1 : ℝ) ≤ refA ν β ^ m := fun m => one_le_pow₀ (by linarith)
  -- `N` dominates
  have hprod : 0 ≤ 10 ^ 17 * (C₁ + 1) * (C₂ + Λ) := by positivity
  have hN1 : C₁ ≤ C₃ + C₁ + K + 10 ^ 17 * (C₁ + 1) * (C₂ + Λ) := by linarith
  have hN2 : C₃ * refA ν β ^ n₃ ≤ N := by
    rw [hN, pow_add]
    have h9 : refA ν β ^ n₃ ≤ refA ν β ^ n₃ * refA ν β ^ 3 :=
      le_mul_of_one_le_right (by linarith [han n₃]) (han 3)
    exact mul_le_mul (by linarith) h9 (by linarith [han n₃]) (by linarith)
  have hN3 : K + 10 ^ 17 * (C₁ + 1) * (C₂ + Λ) * refA ν β ^ 3 ≤ N := by
    rw [hN, pow_add]
    have h9 : refA ν β ^ 3 ≤ refA ν β ^ n₃ * refA ν β ^ 3 :=
      le_mul_of_one_le_left (by linarith [han 3]) (han n₃)
    have h10 : K ≤ K * (refA ν β ^ n₃ * refA ν β ^ 3) := le_mul_of_one_le_right hK (by linarith [han 3])
    have h11 := mul_le_mul_of_nonneg_left h9 hprod
    have h12 : 0 ≤ (C₃ + C₁) * (refA ν β ^ n₃ * refA ν β ^ 3) := by
      have := han n₃; have := han 3; positivity
    linarith
  obtain ⟨n1, n2⟩ := G.phi_normalized hG h₀ hb
  -- the fast eigenvalue
  obtain ⟨l1, l2⟩ := h4 β g4.le
  rw [← hP] at l1 l2
  rw [← hΛ] at l2
  have hl0 : 0 ≤ lam .fast β := le_trans (by positivity) l1
  -- `(uc8:E3fast)`
  have hE3 : ∀ R : H2Space (refA ν β),
      ‖G.psi .fast h₀ (opDot (PF.coupled β h₀) (G.redSD .fast h₀ R))‖ ≤
        10 ^ 16 * C₁ * C₂ * refA ν β ^ 3 * ‖R‖ := by
    intro R
    obtain ⟨hm, e1⟩ := redS_eq G .fast h₀ R
    have e2 : dom0ToDom ha (G.redSD .fast h₀ R) = ⟨G.redS .fast h₀ R, hm⟩ := Subtype.ext rfl
    have e3 : (PF.coupled β h₀).linOp ⟨G.redS .fast h₀ R, hm⟩ = (lam .fast β : ℂ) • G.redS .fast h₀ R -
        (R - rieszP (PF.coupled β h₀).res ((PF.five β h₀).eig .fast : ℂ) ((PF.five β h₀).rad .fast) R) := by
      rw [(PF.five β h₀).hpsi_riesz, ← e1, h.eig_eq]; abel
    have e4 : ‖(PF.coupled β h₀).linOp ⟨G.redS .fast h₀ R, hm⟩‖ ≤ C₂ * ‖R‖ := by
      rw [e3]
      refine (norm_sub_le _ _).trans ?_
      have h9 := norm_sub_le R (rieszP (PF.coupled β h₀).res ((PF.five β h₀).eig .fast : ℂ)
        ((PF.five β h₀).rad .fast) R)
      have h10 := (ContinuousLinearMap.le_opNorm (rieszP (PF.coupled β h₀).res
        ((PF.five β h₀).eig .fast : ℂ) ((PF.five β h₀).rad .fast)) R).trans
        (mul_le_mul_of_nonneg_right r3 (norm_nonneg R))
      have h11 : ‖(lam .fast β : ℂ) • G.redS .fast h₀ R‖ ≤ Λ * C₁ * ‖R‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
        calc lam .fast β * ‖G.redS .fast h₀ R‖ ≤ Λ * P ^ 2 * ‖G.redS .fast h₀ R‖ :=
              mul_le_mul_of_nonneg_right l2 (norm_nonneg _)
          _ = Λ * (‖G.redS .fast h₀ R‖ * P ^ 2) := by ring
          _ ≤ Λ * (C₁ * ‖R‖) := mul_le_mul_of_nonneg_left (hS R) (by linarith)
          _ = _ := by ring
      rw [hC₂]; linarith
    have h9 := h7 ν hν56 β g7.le (PF.coupled β h₀) ⟨G.redS .fast h₀ R, hm⟩
    rw [← hP] at h9
    have h10 := h6 ν hνI β g6.le (PF.coupled β h₀) (G.redSD .fast h₀ R)
    rw [e2, ← hP, redSD_incl] at h10
    have h11 := dot_arith (a := refA ν β) (P := P) (Λ := C₂) (T := ‖R‖) (W := ‖G.redS .fast h₀ R‖)
      (D := ‖dilProd ha ⟨G.redS .fast h₀ R, hm⟩‖) (by linarith) hP0 (norm_nonneg _) hC₂0 (norm_nonneg _)
      ((hS R).trans (mul_le_mul_of_nonneg_right hC₂C₁ (norm_nonneg _)))
      (h9.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    have h12 := (ContinuousLinearMap.le_opNorm (G.psi .fast h₀)
      (opDot (PF.coupled β h₀) (G.redSD .fast h₀ R))).trans
      (mul_le_mul r1 (h10.trans h11) (norm_nonneg _) hC₁0)
    refine h12.trans (le_of_eq (by ring))
  have hE3N : ∀ R : H2Space (refA ν β),
      ‖G.psi .fast h₀ (opDot (PF.coupled β h₀) (G.redSD .fast h₀ R))‖ ≤ N * ‖R‖ := fun R => by
    refine (hE3 R).trans (mul_le_mul_of_nonneg_right (le_trans ?_ hN3) (norm_nonneg _))
    have h9 : 10 ^ 16 * C₁ * C₂ ≤ 10 ^ 17 * (C₁ + 1) * (C₂ + Λ) := by nlinarith
    have h10 := mul_le_mul_of_nonneg_right h9 (by linarith [han 3] : 0 ≤ refA ν β ^ 3)
    linarith
  refine ⟨r1.trans hN1, r2.trans (div_le_div_of_nonneg_right hN1 (by positivity)), ?_, ?_, hE3N, ?_⟩
  · -- the prepared norm
    obtain ⟨-, -, -, q1, -⟩ := h3 β g3 h₀ (G.phi .fast h₀) 0 _ P _ _ rfl hP (fun j => rfl) rfl
    rw [G.psi_phi .fast h₀ hb, ite_eq_left rfl, one_smul, norm_one,
      mul_one (C₃ * refA ν β ^ n₃ * P)] at q1
    exact q1.trans (mul_le_mul_of_nonneg_right hN2 hP0.le)
  · -- the connection coefficient
    obtain ⟨z1, z2⟩ := h5 β h₀ g5
    obtain ⟨x1, x2⟩ := h2 β g2 h₀
    have e1 : ‖(PF.coupled β h₀).linOp (dom0ToDom ha (G.phiD .fast h₀))‖ ≤ (Λ + 1) * P ^ 2 := by
      rw [G.op_phi .fast h₀ hb, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
      have := mul_le_mul l2 n2 (norm_nonneg _) (by positivity)
      linarith [sq_nonneg P]
    have h9 := h7 ν hν56 β g7.le (PF.coupled β h₀) (dom0ToDom ha (G.phiD .fast h₀))
    rw [← hP] at h9
    have h10 := h6 ν hνI β g6.le (PF.coupled β h₀) (G.phiD .fast h₀)
    rw [← hP] at h10
    have hn0 : ‖dom0Incl ha (G.phiD .fast h₀)‖ ≤ 1 := n2
    have h11 := dot_arith (a := refA ν β) (P := P) (Λ := Λ + 1) (T := P ^ 2)
      (W := ‖dom0Incl ha (G.phiD .fast h₀)‖) (D := ‖dilProd ha (dom0ToDom ha (G.phiD .fast h₀))‖)
      (by linarith) hP0 (by positivity) (by linarith) (norm_nonneg _)
      (by
        have := mul_le_mul_of_nonneg_right hn0 (sq_nonneg P)
        have h12 : 0 ≤ Λ * P ^ 2 := by positivity
        linarith)
      (h9.trans (mul_le_mul_of_nonneg_left (add_le_add e1 le_rfl) (by positivity)))
    have h12 : ‖G.redS .fast h₀ (opDot (PF.coupled β h₀) (G.phiD .fast h₀))‖ ≤
        10 ^ 16 * C₁ * (Λ + 1) * refA ν β ^ 3 := by
      have h13 := hS (opDot (PF.coupled β h₀) (G.phiD .fast h₀))
      have h14 := h13.trans (mul_le_mul_of_nonneg_left (h10.trans h11) hC₁0)
      have h15 : C₁ * (10 ^ 16 * (Λ + 1) * refA ν β ^ 3 * P ^ 2) =
          10 ^ 16 * C₁ * (Λ + 1) * refA ν β ^ 3 * P ^ 2 := by ring
      rw [h15] at h14
      exact le_of_mul_le_mul_right h14 (by positivity)
    have h13 := norm_hip_le (G.phi .fast h₀) (G.redS .fast h₀ (opDot (PF.coupled β h₀) (G.phiD .fast h₀)))
    have h14 := (Complex.abs_re_le_norm _).trans h13
    have h15 : ‖G.phi .fast h₀‖ * ‖G.redS .fast h₀ (opDot (PF.coupled β h₀) (G.phiD .fast h₀))‖ ≤
        1 * (10 ^ 16 * C₁ * (Λ + 1) * refA ν β ^ 3) := mul_le_mul n2 h12 (norm_nonneg _) zero_le_one
    have e2 : ‖G.gam .fast h₀‖ = |(G.gam .fast h₀).re| := by
      have : G.gam .fast h₀ = (((G.gam .fast h₀).re : ℝ) : ℂ) :=
        Complex.ext (by rw [Complex.ofReal_re]) (by rw [Complex.ofReal_im]; exact z1)
      rw [this, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
    rw [e2, z2]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_div, abs_of_nonneg x1, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h16 : |β * deriv (refA ν) β| / 4 * (∫ x in Ioi (0 : ℝ), ouW (refA ν β) x * (x ^ 2 *
          ((G.g .fast β * (PF.five β h₀).phiU .fast x) ^ 2 +
            (G.g .fast β * (PF.five β h₀).phiV .fast x) ^ 2))) ≤ 1 * K :=
      mul_le_mul (by linarith) x2 x1 zero_le_one
    refine le_trans ?_ hN3
    have h17 : 2 * (10 ^ 16 * C₁ * (Λ + 1)) ≤ 10 ^ 17 * (C₁ + 1) * (C₂ + Λ) := by nlinarith
    have h18 := mul_le_mul_of_nonneg_right h17 (by linarith [han 3] : 0 ≤ refA ν β ^ 3)
    linarith
  · intro u v hu hv
    refine (hE3N _).trans (mul_le_mul_of_nonneg_left ?_ (le_trans (by positivity) hN3))
    unfold toX2
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le_max (toLpOU_le_weighted hu) (toLpOU_le_weighted hv)

end ThermoBlowup.Exact
