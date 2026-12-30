import ThermoBlowup.ExactDbound
import ThermoBlowup.ExactFaDot
import ThermoBlowup.ExactPplus
import ThermoBlowup.ReducedFrame

/-!
# The frame rows: sizes, burning residues, and the pinned part of the reduced resolvent

* `weighted_columns_family`, `FaDot_norm_family`: `‖(1 + x)F_a‖ + ‖(1 + x)F₀‖ ≤ N(a)P`, `‖Ḟ_a‖ ≤ N(a)P`;
* `augNorm`, `frame_row_size_family`: `‖Φ_j‖_𝒴 ≤ N(a)` and `‖Φ_j‖_𝒴‖ψ_j‖ ≤ N(a)/√P` for the frame modes;
* `frame_burn_residue_family`: `‖Φ_j‖_𝒴|ψ_j(C_rh)| ≤ N(a)‖h‖`;
* `frame_drift_family`: `S_jR = Y + ϖ₀F_a` with the bounds of step (1) in the proof of Proposition `uc8:E3frame`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.HalfDisc

/-! ### Weighted norms of the reference columns -/

/-- Polynomial envelopes in the Gaussian spaces, uniformly in `a ≥ 1`. -/
lemma wpoly_family (n : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ a : ℝ, 1 ≤ a → ∀ (A : ℝ) (g : ℝ → ℂ), 0 ≤ A →
    ContinuousOn g (Ici 0) → (∀ x, 0 < x → ‖g x‖ ≤ A * (1 + x) ^ n) →
    MemLp g 2 (ouMeasure a) ∧ ‖R10.toLpOU a g‖ ≤ A * M := by
  have hI : IntegrableOn (fun x : ℝ => (1 + x) ^ (2 * n) * gw 1 x) (Ioi 0) := by
    have h := integrableOn_poly_gw' (r := ((2 * n : ℕ) : ℝ)) (b := 1) (Nat.cast_nonneg _) one_pos
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    show (1 + x) ^ (((2 * n : ℕ) : ℝ)) * gw 1 x = _
    rw [Real.rpow_natCast]
  obtain ⟨I, hId⟩ : ∃ I, I = ∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * n) * gw 1 x := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by
    rw [hId]
    exact setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (pow_nonneg (by linarith [mem_Ioi.mp hx]) _) (gw_pos 1 x).le
  refine ⟨√I + 1, by linarith [Real.sqrt_nonneg I], fun a ha A g hA hg hb => ?_⟩
  have hm : MemLp g 2 (ouMeasure a) := memLp_poly (by linarith) hg hb
  refine ⟨hm, ?_⟩
  obtain ⟨h1, h2⟩ := EnergyDom.norm_sq_int hm
  have h3 : ‖R10.toLpOU a g‖ ^ 2 ≤ A ^ 2 * I := by
    rw [h2, hId, ← integral_const_mul]
    refine setIntegral_mono_on h1 (hI.const_mul _) measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have h4 : gw a x ≤ gw 1 x := by
      unfold gw
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
      linarith
    have h5 : ‖g x‖ ^ 2 ≤ (A * (1 + x) ^ n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb x hx0) 2
    calc ‖g x‖ ^ 2 * gw a x ≤ (A * (1 + x) ^ n) ^ 2 * gw 1 x :=
          mul_le_mul h5 h4 (gw_pos a x).le (sq_nonneg _)
      _ = _ := by ring
  have h6 : ‖R10.toLpOU a g‖ ≤ A * √I := by
    have h7 := Real.sqrt_le_sqrt h3
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA] at h7
  exact h6.trans (mul_le_mul_of_nonneg_left (by linarith) hA)

/-- `‖Ḟ_a‖ ≤ Ca⁷P`. -/
theorem FaDot_norm_family : ∃ (C β₁ : ℝ), 0 ≤ C ∧ ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
    ‖refFaDotAt ν β (refA ν β)‖ ≤ C * refA ν β ^ 7 * Dyn.refP ν β := by
  obtain ⟨C, hC, β₁, -, h1⟩ := H7_family canonColdFamily
  refine ⟨C, β₁, hC, fun β hβ ν hν => ?_⟩
  obtain ⟨-, hi, hs, -⟩ := h1 β hβ ν hν
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ, p = fun x => x * (β * deriv (fun s => asmF' canonK canonK' s ν
    (mZero canonK canonK' s ν) x) β) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, q = fun x => x * (β * deriv (fun s => asmW' canonK canonK' s ν
    (mZero canonK canonK' s ν) x) β) := ⟨_, rfl⟩
  have eu : ∀ x, 0 < x → refFaDotU ν β x ^ 2 = p x ^ 2 := by
    intro x hx
    have e : (fun s => refFaU ν s x) = fun s => -(x * asmF' canonK canonK' s ν (mZero canonK canonK' s ν) x) :=
      funext fun s => refFaU_eq hx.le
    have e2 : refFaDotU ν β x = -(p x) := by
      unfold refFaDotU refDot
      rw [e, hp, deriv.fun_neg, deriv_const_mul_field]; ring
    rw [e2, neg_sq]
  have ev : ∀ x, 0 < x → refFaDotV ν β x ^ 2 = q x ^ 2 := by
    intro x hx
    have e : (fun s => refFaV ν s x) = fun s =>
        -(x * asmW' canonK canonK' s ν (mZero canonK canonK' s ν) x) - 2 := funext fun s => by
      unfold refFaV Dyn.profW'; simp only [hx.le, ↓reduceIte]
    have e2 : refFaDotV ν β x = -(q x) := by
      unfold refFaDotV refDot
      rw [e, hq, deriv_sub_const, deriv.fun_neg, deriv_const_mul_field]; ring
    rw [e2, neg_sq]
  have hi' : IntegrableOn (fun x => (p x ^ 2 + q x ^ 2) * gw (refA ν β) x) (Ioi 0) := by
    rw [hp, hq]; exact hi
  have hs' : √(∫ x in Ioi 0, (p x ^ 2 + q x ^ 2) * gw (refA ν β) x) ≤ C * refA ν β ^ 7 * Dyn.refP ν β := by
    rw [hp, hq]; exact hs
  have hR0 : 0 ≤ C * refA ν β ^ 7 * Dyn.refP ν β := (Real.sqrt_nonneg _).trans hs'
  have key : ∀ f : ℝ → ℝ, (∀ x, 0 < x → f x ^ 2 ≤ p x ^ 2 + q x ^ 2) →
      ‖R10.toLpOU (refA ν β) (fun x => ((f x : ℝ) : ℂ))‖ ≤ C * refA ν β ^ 7 * Dyn.refP ν β := by
    intro f hf
    by_cases h : MemLp (fun x => ((f x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β))
    · rw [norm_toLpOU_real h]
      refine le_trans (Real.sqrt_le_sqrt ?_) hs'
      refine integral_mono_of_nonneg ?_ hi' ?_
      · exact ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (gw_pos _ x).le
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
        exact mul_le_mul_of_nonneg_right (hf x hx) (gw_pos _ x).le
    · have e : R10.toLpOU (refA ν β) (fun x => ((f x : ℝ) : ℂ)) = 0 := by
        unfold R10.toLpOU; exact dite_eq_right h
      rw [e, norm_zero]; exact hR0
  unfold refFaDotAt toX2
  rw [Prod.norm_def]
  refine max_le (key _ fun x hx => ?_) (key _ fun x hx => ?_)
  · rw [eu x hx]; linarith [sq_nonneg (q x)]
  · rw [ev x hx]; linarith [sq_nonneg (p x)]

/-- The weight `1 + x`. -/
noncomputable def wt (g : ℝ → ℂ) (x : ℝ) : ℂ := ((1 + x : ℝ) : ℂ) * g x

/-- **Weighted norms of `F_a` and `F₀`**: `‖(1 + x)F_a‖ + ‖(1 + x)F₀‖ ≤ CP`. -/
theorem weighted_columns_family {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ (C β₁ : ℝ), 1 ≤ C ∧ ∀ β, β₁ < β →
    (ContinuousOn (fun x => ((refFaU ν β x : ℝ) : ℂ)) (Ici 0) ∧
      ContinuousOn (fun x => ((refFaV ν β x : ℝ) : ℂ)) (Ici 0) ∧
      ContinuousOn (fun x => ((Dyn.profF ν β x : ℝ) : ℂ)) (Ici 0)) ∧
    (MemLp (wt fun x => ((refFaU ν β x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)) ∧
      ‖R10.toLpOU (refA ν β) (wt fun x => ((refFaU ν β x : ℝ) : ℂ))‖ ≤ C * Dyn.refP ν β) ∧
    (MemLp (wt fun x => ((refFaV ν β x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)) ∧
      ‖R10.toLpOU (refA ν β) (wt fun x => ((refFaV ν β x : ℝ) : ℂ))‖ ≤ C * Dyn.refP ν β) ∧
    (MemLp (wt fun x => ((Dyn.profF ν β x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)) ∧
      ‖R10.toLpOU (refA ν β) (wt fun x => ((Dyn.profF ν β x : ℝ) : ℂ))‖ ≤ C * refA ν β * Dyn.refP ν β) ∧
    ‖refColAt ν β (refA ν β)‖ ≤ C * Dyn.refP ν β := by
  obtain ⟨M, hM, h0⟩ := wpoly_family 4
  obtain ⟨_, -, β₁, h1⟩ := Fa_family canonColdFamily
  obtain ⟨β₂, h2⟩ := refFa_classical
  obtain ⟨β₃, -, h3⟩ := F0_cont_family hν
  obtain ⟨β₄, -, h4⟩ := F0_pt_family
  obtain ⟨β₅, h5⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨720000 * M, max (max β₁ β₂) (max β₃ (max β₄ β₅)), by linarith, fun β hβ => ?_⟩
  simp only [max_lt_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hβ
  have hfac := h5 β b5.le ν hν
  have ha1 : (1 : ℝ) ≤ refA ν β := by
    have : (50000 : ℝ) ≤ refA ν β := hfac.ha
    linarith
  have hP0 : 0 < Dyn.refP ν β := by
    have : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := hfac.hPb
    linarith
  obtain ⟨⟨u₁, u₂, cu⟩, v₁, v₂, cv⟩ := h2 β b2.le ν hν
  have c1 : ContinuousOn (fun x => ((refFaU ν β x : ℝ) : ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn cu.cont0
  have c2 : ContinuousOn (fun x => ((refFaV ν β x : ℝ) : ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn cv.cont0
  have c3 : ContinuousOn (fun x => ((Dyn.profF ν β x : ℝ) : ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn (h3 β b3).1
  have cw : ∀ {g : ℝ → ℂ}, ContinuousOn g (Ici 0) → ContinuousOn (wt g) (Ici 0) := fun hg => by
    unfold wt
    exact (by fun_prop : Continuous fun x : ℝ => ((1 + x : ℝ) : ℂ)).continuousOn.mul hg
  have pw : ∀ {f : ℝ → ℝ} {A : ℝ} {x : ℝ}, 0 < x → |f x| ≤ A * (1 + x) ^ 3 →
      ‖wt (fun x => ((f x : ℝ) : ℂ)) x‖ ≤ A * (1 + x) ^ 4 := by
    intro f A x hx hf
    unfold wt
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < 1 + x)]
    calc (1 + x) * |f x| ≤ (1 + x) * (A * (1 + x) ^ 3) := mul_le_mul_of_nonneg_left hf (by linarith)
      _ = _ := by ring
  have hx13 : ∀ {x : ℝ}, 0 < x → 1 + x ≤ (1 + x) ^ 3 := fun hx => le_self_pow₀ (by linarith) (by norm_num)
  have bU : ∀ x, 0 < x → |refFaU ν β x| ≤ 30 * Dyn.refP ν β * (1 + x) ∧
      |refFaV ν β x| ≤ 30 * Dyn.refP ν β * (1 + x) := by
    intro x hx
    obtain ⟨k1, k2⟩ := (h1 β b1.le ν hν).1 x hx.le
    refine ⟨?_, ?_⟩
    · rw [refFaU_eq hx.le, abs_neg]; exact k1
    · have e : refFaV ν β x = -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x + 2) := by
        unfold refFaV Dyn.profW'; simp only [hx.le, ↓reduceIte]; ring
      rw [e, abs_neg]; exact k2
  have h30 : 0 ≤ 30 * Dyn.refP ν β := by positivity
  obtain ⟨m1, n1⟩ := h0 (refA ν β) ha1 (30 * Dyn.refP ν β) _ h30 (cw c1) fun x hx =>
    pw hx ((bU x hx).1.trans (mul_le_mul_of_nonneg_left (hx13 hx) h30))
  obtain ⟨m2, n2⟩ := h0 (refA ν β) ha1 (30 * Dyn.refP ν β) _ h30 (cw c2) fun x hx =>
    pw hx ((bU x hx).2.trans (mul_le_mul_of_nonneg_left (hx13 hx) h30))
  obtain ⟨m3, n3⟩ := h0 (refA ν β) ha1 (720000 * (refA ν β * Dyn.refP ν β)) _ (by positivity) (cw c3) fun x hx =>
    pw hx (h4 β b4.le ν hν x hx.le).1
  have hPM : 0 ≤ Dyn.refP ν β * M := by positivity
  have hx14 : ∀ {x : ℝ}, 0 < x → 1 + x ≤ (1 + x) ^ 4 := fun hx => le_self_pow₀ (by linarith) (by norm_num)
  obtain ⟨-, n4⟩ := h0 (refA ν β) ha1 (30 * Dyn.refP ν β) _ h30 c1 fun x hx => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (bU x hx).1.trans (mul_le_mul_of_nonneg_left (hx14 hx) h30)
  obtain ⟨-, n5⟩ := h0 (refA ν β) ha1 (30 * Dyn.refP ν β) _ h30 c2 fun x hx => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (bU x hx).2.trans (mul_le_mul_of_nonneg_left (hx14 hx) h30)
  have hfin : 30 * Dyn.refP ν β * M ≤ 720000 * M * Dyn.refP ν β := by linarith
  refine ⟨⟨c1, c2, c3⟩, ⟨m1, n1.trans hfin⟩, ⟨m2, n2.trans hfin⟩, ⟨m3, n3.trans (le_of_eq (by ring))⟩, ?_⟩
  show ‖toX2 (refA ν β) (refFaU ν β) (refFaV ν β)‖ ≤ _
  unfold toX2
  rw [Prod.norm_def]
  exact max_le (n4.trans hfin) (n5.trans hfin)

/-! ### The size of the frame rows -/

/-- `‖Φ‖_𝒴` of the augmented column `Φ = (φ − kF_a, k)`, `k = Pℓφ/(λ + P)`, with the filter derivative `λk`. -/
noncomputable def augNorm {ν β : ℝ} (D : ProfileCoupledData ν β (refA ν β)) (ω : ℝ → ℝ) (M : ℝ)
    (φ : H2Space (refA ν β)) (lam : ℝ) : ℝ :=
  R10.y0C2Norm D.ha D.prof (Dyn.refP ν β) M
    (φ - ((Dyn.refP ν β : ℂ) * R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) φ / ((lam : ℂ) + (Dyn.refP ν β : ℂ))) •
        refColAt ν β (refA ν β),
      (Dyn.refP ν β : ℂ) * R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) φ / ((lam : ℂ) + (Dyn.refP ν β : ℂ)),
      (lam : ℂ) * ((Dyn.refP ν β : ℂ) * R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) φ /
        ((lam : ℂ) + (Dyn.refP ν β : ℂ))))

lemma augNorm_nonneg {ν β : ℝ} (D : ProfileCoupledData ν β (refA ν β)) (ω : ℝ → ℝ) (M : ℝ)
    (φ : H2Space (refA ν β)) (lam : ℝ) : 0 ≤ augNorm D ω M φ lam := R10.y0C2Norm_nonneg _ _ _ _ _

/-- **The frame rows are small**: `‖Φ_j‖_𝒴 ≤ N(a)`, `‖Φ_j‖_𝒴‖ψ_j‖ ≤ N(a)/√P`, `‖ψ_j‖ ≤ N(a)/√P` in the
normalization `ℓφ_j = 1`. -/
theorem frame_row_size_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∀ {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}, IsNamed PF lam →
      ∀ M : ℝ, 0 ≤ M → ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₁ : ℝ, ∀ β (hβ : βmin ≤ β), β₁ ≤ β →
        ∀ j : ModeIdx, (j = .frame1 ∨ j = .frame2) →
          augNorm (PF.coupled β hβ) ω M ((PF.five β hβ).phi j : H2Space (refA ν β)) ((PF.five β hβ).eig j) ≤
            C * refA ν β ^ n ∧
          augNorm (PF.coupled β hβ) ω M ((PF.five β hβ).phi j : H2Space (refA ν β)) ((PF.five β hβ).eig j) *
            ‖(PF.five β hβ).psi j‖ ≤ C * refA ν β ^ n / √(Dyn.refP ν β) ∧
          ‖(PF.five β hβ).psi j‖ ≤ C * refA ν β ^ n / √(Dyn.refP ν β) := by
  obtain ⟨ε, hε, h1⟩ := uc8_pinned_family
  refine ⟨ε, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨l, hl, h2⟩ := h1 hL1 hL2
  intro ω βmin PF lam h M hM
  obtain ⟨N₀, -⟩ := DynCold.exists_posPoly_ge 1 1
  obtain ⟨K₀, h3⟩ := h2 PF.hwPin N₀ 0 1 M le_rfl le_rfl hM
  obtain ⟨C, n, hC, β₁, h4⟩ := h3 K₀ le_rfl
  obtain ⟨β₂, h5⟩ := h.named.eq_frame hl
  refine ⟨2 * C, n, by linarith, max β₁ β₂, fun β hβ hb j hj => ?_⟩
  obtain ⟨b1, b2⟩ := max_le_iff.mp hb
  obtain ⟨i, hi, hie⟩ : ∃ i ∈ ({1, 2} : Finset ℕ), lam j β = l i β := by
    obtain ⟨k1, k2⟩ := h5 β b2
    rcases hj with rfl | rfl
    · exact ⟨1, by simp, k1⟩
    · exact ⟨2, by simp, k2⟩
  have he : (PF.five β hβ).eig j = l i β := (h.eig_eq β hβ j).trans hie
  have hc : R10.pinX (PF.coupled β hβ).ha ω (Dyn.refP ν β) (profW' ν β)
      ((PF.five β hβ).phi j : H2Space (refA ν β)) = 1 := pin_frame (PF.five β hβ) hj
  have hne : ((PF.five β hβ).phi j : H2Space (refA ν β)) ≠ 0 := fun h0 => by
    have h6 := (PF.five β hβ).hbiorth j j
    rw [h0, map_zero, ite_eq_left rfl] at h6
    exact zero_ne_one h6
  obtain ⟨-, h6⟩ := h4 β b1 (PF.coupled β hβ) i hi
  obtain ⟨-, -, -, -, -, h7, h8, -, h9⟩ := h6 ((PF.five β hβ).phi j)
    (by rw [(PF.five β hβ).hphi_eig, he]) hne (Dyn.refP ν β) (C * refA ν β ^ n) _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl
  have h10 := h9 ((PF.five β hβ).psi j) (fun w => by rw [psi_linOp, he]) (by
    rw [(PF.five β hβ).hbiorth, ite_eq_left rfl])
  have hY : augNorm (PF.coupled β hβ) ω M ((PF.five β hβ).phi j : H2Space (refA ν β)) ((PF.five β hβ).eig j) =
      augNorm (PF.coupled β hβ) ω M ((PF.five β hβ).phi j : H2Space (refA ν β)) (l i β) := by rw [he]
  rw [hY]
  have h7' : 1 / 2 * ‖R10.pinX (PF.coupled β hβ).ha ω (Dyn.refP ν β) (profW' ν β)
      ((PF.five β hβ).phi j : H2Space (refA ν β))‖ ≤
      augNorm (PF.coupled β hβ) ω M ((PF.five β hβ).phi j : H2Space (refA ν β)) (l i β) := h7
  have h8' : augNorm (PF.coupled β hβ) ω M ((PF.five β hβ).phi j : H2Space (refA ν β)) (l i β) ≤
      C * refA ν β ^ n * ‖R10.pinX (PF.coupled β hβ).ha ω (Dyn.refP ν β) (profW' ν β)
        ((PF.five β hβ).phi j : H2Space (refA ν β))‖ := h8
  have h10' : augNorm (PF.coupled β hβ) ω M ((PF.five β hβ).phi j : H2Space (refA ν β)) (l i β) *
      ‖(PF.five β hβ).psi j‖ ≤ C * refA ν β ^ n / √(Dyn.refP ν β) := h10
  rw [hc, norm_one, mul_one] at h7' h8'
  clear h7 h8 h10 h9 h6 h4
  generalize augNorm (PF.coupled β hβ) ω M ((PF.five β hβ).phi j : H2Space (refA ν β)) (l i β) = Y at *
  have hq0 : 0 ≤ C * refA ν β ^ n / √(Dyn.refP ν β) := le_trans (mul_nonneg (by linarith) (norm_nonneg _)) h10'
  have hq1 : 0 ≤ C * refA ν β ^ n := by linarith
  have e : 2 * C * refA ν β ^ n / √(Dyn.refP ν β) = 2 * (C * refA ν β ^ n / √(Dyn.refP ν β)) := by ring
  rw [e]
  have h11 := mul_le_mul_of_nonneg_right h7' (norm_nonneg ((PF.five β hβ).psi j))
  exact ⟨by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 1000000 in
/-- **The burning residues of the frame modes**: `‖Φ_j‖_𝒴|ψ_j(C_rh)| ≤ N(a)‖h‖`. -/
theorem frame_burn_residue_family {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin}
    {lam : ModeIdx → ℝ → ℝ} (hN : IsNamed PF lam) {M : ℝ} (hM : 0 ≤ M) :
    ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₁ : ℝ, ∀ β (hβ : βmin ≤ β), β₁ ≤ β →
      ∀ j : ModeIdx, (j = .frame1 ∨ j = .frame2) → ∀ h : HSpace (refA ν β),
        augNorm (PF.coupled β hβ) ω M ((PF.five β hβ).phi j : H2Space (refA ν β)) ((PF.five β hβ).eig j) *
          ‖(PF.five β hβ).psi j (R10.burnSource ν (PF.coupled β hβ).prof h)‖ ≤ C * refA ν β ^ n * ‖h‖ := by
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hω := PF.hwPin
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hn := hN.named
  obtain ⟨C₁, d₁, β₁, hC₁, hd₁, h1⟩ := burn_reduced_family hω hν1 hν2 hn hM
  obtain ⟨C₂, hC₂, β₂, h2⟩ := frame_norms_family hω.1.continuous hω.2.1 hω.2.2 (H := 0) (J := 1)
    (Mo := M) (K := max 2900 M) le_rfl le_rfl (by simp) (le_max_right _ _)
  obtain ⟨β₃, h3⟩ := frame_poles_family hνI hn 1
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  refine ⟨(C₁ + 1) * (C₂ + 5), ⌈d₁⌉₊ + 11, by nlinarith, max (max β₁ β₂) (max β₃ βa), fun β hβ hb j hj h => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨⟨b1, b2⟩, b3, ba⟩ := hb
  obtain ⟨ha5, haP⟩ := hβa β ba ν hνI
  have ha0 : 0 < refA ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β := by linarith
  obtain ⟨-, r1, r2, -, h3'⟩ := h3 β b3
  have r1' := abs_le.mp r1
  have r2' := abs_le.mp r2
  have he : (PF.five β hβ).eig j = lam j β := hN.eig_eq β hβ j
  have hl : 0 ≤ lam j β ∧ lam j β ≤ 3 * refA ν β := by
    rcases hj with rfl | rfl <;> constructor <;> linarith
  have hjs : j ≠ .weak := by rcases hj with rfl | rfl <;> decide
  have hja : j ≠ .amp := by rcases hj with rfl | rfl <;> decide
  have hrad := hN.rad_eq β hβ
  have hrj : rieszP (PF.coupled β hβ).res ((PF.five β hβ).eig j : ℂ) ((PF.five β hβ).rad j) =
      rieszP (PF.coupled β hβ).res ((PF.five β hβ).eig j : ℂ) (refA ν β / 8) :=
    (mode_circle (PF.five β hβ) j (by rw [he]; exact (h3' (PF.coupled β hβ)).2 j hj)).1
  have hPc : (PF.five β hβ).projCentral = rieszP (PF.coupled β hβ).res 0 (refA ν β / 32) := by
    unfold FiveModeData.projCentral; rw [hrad]
  obtain ⟨S, hS⟩ : ∃ S, S = PF.five β hβ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = R10.burnSource ν (PF.coupled β hβ).prof h := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t = S.psi j X := ⟨_, rfl⟩
  rw [← hS] at he hrj hPc ⊢
  rw [← hX, ← ht]
  -- the residue
  have hV : t • (S.phi j : H2Space (refA ν β)) = rieszP (PF.coupled β hβ).res (lam j β : ℂ) (refA ν β / 8)
      ((1 - rieszP (PF.coupled β hβ).res 0 (refA ν β / 32)) X) := by
    rw [← he, ← hrj, S.hpsi_riesz, ← hPc]
    have e1 : (1 - S.projCentral) X = X - S.projCentral X := rfl
    have e2 : S.psi j (S.projCentral X) = 0 := by
      rw [central_apply, map_add, map_smul, map_smul, S.hbiorth, S.hbiorth, ite_eq_right hjs, ite_eq_right hja,
        smul_zero, smul_zero, add_zero]
    rw [e1, map_sub, e2, sub_zero, ht]
  obtain ⟨-, -, k1, k2⟩ := h1 β b1 (PF.coupled β hβ) j hj h _ (t • (S.phi j : H2Space (refA ν β))) rfl
    (Or.inr (hX ▸ hV))
  have hφf : R10.pairFormDomain (PF.coupled β hβ).ha (S.phi j : H2Space (refA ν β)) :=
    R10.pairFormDomain.of_ouDomain (S.phi j).2
  have hFf : R10.pairFormDomain (PF.coupled β hβ).ha (refColAt ν β (refA ν β)) :=
    R10.pairFormDomain.of_ouDomain S.hFa_dom
  have hFY := (h2 β b2 ν hν1 hν2 (PF.coupled β hβ)).1
  rw [FimiRed.y0Norm_smul _ _ hP0 t hφf] at k1
  rw [R10.pinX_smul hP0 hω.1.continuous hω.2.1 t hφf.2, norm_mul] at k2
  -- the filter component
  obtain ⟨c, hc⟩ : ∃ c, c = R10.pinX (PF.coupled β hβ).ha ω (Dyn.refP ν β) (profW' ν β)
    (S.phi j : H2Space (refA ν β)) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (Dyn.refP ν β : ℂ) * c / ((lam j β : ℂ) + (Dyn.refP ν β : ℂ)) := ⟨_, rfl⟩
  have hkc : ‖k‖ ≤ ‖c‖ := by
    have e3 : ((lam j β : ℂ) + (Dyn.refP ν β : ℂ)) = ((lam j β + Dyn.refP ν β : ℝ) : ℂ) := by push_cast; ring
    rw [hk, norm_div, norm_mul, e3, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hP0, abs_of_pos (by linarith [hl.1] : 0 < lam j β + Dyn.refP ν β), div_le_iff₀ (by linarith [hl.1])]
    have := mul_le_mul_of_nonneg_left (by linarith [hl.1] : Dyn.refP ν β ≤ lam j β + Dyn.refP ν β) (norm_nonneg c)
    linarith
  have hY : augNorm (PF.coupled β hβ) ω M (S.phi j : H2Space (refA ν β)) (S.eig j) =
      R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof (Dyn.refP ν β) M
        ((S.phi j : H2Space (refA ν β)) - k • refColAt ν β (refA ν β)) + ‖k‖ + ‖(lam j β : ℂ) * k‖ := by
    rw [he, hk, hc]; rfl
  have hY2 : R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof (Dyn.refP ν β) M
        ((S.phi j : H2Space (refA ν β)) - k • refColAt ν β (refA ν β)) ≤
      R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof (Dyn.refP ν β) M (S.phi j : H2Space (refA ν β)) +
        ‖k‖ * R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof (Dyn.refP ν β) M
          (refColAt ν β (refA ν β)) := by
    refine (R10.y0Norm_sub_le (Pr := (PF.coupled β hβ).prof) (P := Dyn.refP ν β) (M := M) hP0 hφf
      (hFf.smul k)).trans (add_le_add le_rfl ?_)
    exact R10.y0Norm_smul_le (Pr := (PF.coupled β hβ).prof) (P := Dyn.refP ν β) (M := M) hP0 k hFf
  have hlk : ‖(lam j β : ℂ) * k‖ ≤ 3 * refA ν β * ‖k‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl.1]
    exact mul_le_mul_of_nonneg_right hl.2 (norm_nonneg _)
  rw [← hc] at k2
  rw [hY]
  generalize R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof (Dyn.refP ν β) M
    ((S.phi j : H2Space (refA ν β)) - k • refColAt ν β (refA ν β)) = Y₁ at *
  generalize R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof (Dyn.refP ν β) M
    (S.phi j : H2Space (refA ν β)) = Y₂ at *
  generalize R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof (Dyn.refP ν β) M
    (refColAt ν β (refA ν β)) = Y₃ at *
  -- arithmetic
  have hh0 := norm_nonneg h
  have ht0 := norm_nonneg t
  have hk0 := norm_nonneg k
  obtain ⟨E, hE⟩ : ∃ E, E = C₁ * refA ν β ^ d₁ * ‖h‖ := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; have := Real.rpow_nonneg ha0.le d₁; positivity
  have k2' : ‖t‖ * ‖c‖ ≤ E / Dyn.refP ν β := k2.trans (le_of_eq (by rw [hE]; ring))
  have htk : ‖t‖ * ‖k‖ ≤ E / Dyn.refP ν β := (mul_le_mul_of_nonneg_left hkc ht0).trans k2'
  have htk1 : ‖t‖ * ‖k‖ ≤ E := htk.trans (div_le_self hE0 hP1)
  have htk0 : 0 ≤ ‖t‖ * ‖k‖ := mul_nonneg ht0 hk0
  have a11 : 1 ≤ refA ν β ^ 11 := one_le_pow₀ ha1
  have a1' : refA ν β ≤ refA ν β ^ 11 := le_self_pow₀ ha1 (by norm_num)
  have s1 : ‖t‖ * ‖k‖ * Y₃ ≤ C₂ * refA ν β ^ 11 * E := by
    calc ‖t‖ * ‖k‖ * Y₃ ≤ ‖t‖ * ‖k‖ * (C₂ * refA ν β ^ 11 * Dyn.refP ν β) := mul_le_mul_of_nonneg_left hFY htk0
      _ ≤ E / Dyn.refP ν β * (C₂ * refA ν β ^ 11 * Dyn.refP ν β) :=
          mul_le_mul_of_nonneg_right htk (by positivity)
      _ = _ := by field_simp
  have s2 : ‖t‖ * ‖(lam j β : ℂ) * k‖ ≤ 3 * refA ν β ^ 11 * E := by
    calc ‖t‖ * ‖(lam j β : ℂ) * k‖ ≤ ‖t‖ * (3 * refA ν β * ‖k‖) := mul_le_mul_of_nonneg_left hlk ht0
      _ = 3 * refA ν β * (‖t‖ * ‖k‖) := by ring
      _ ≤ _ := mul_le_mul (by linarith) htk1 htk0 (by positivity)
  have s3 : ‖t‖ * Y₁ ≤ ‖t‖ * Y₂ + ‖t‖ * ‖k‖ * Y₃ := by
    have := mul_le_mul_of_nonneg_left hY2 ht0
    linarith
  have s4 : ‖t‖ * Y₂ ≤ E := k1.trans (le_of_eq hE.symm)
  have s5 : E ≤ refA ν β ^ 11 * E := le_mul_of_one_le_left hE0 a11
  have s6 : (Y₁ + ‖k‖ + ‖(lam j β : ℂ) * k‖) * ‖t‖ ≤ (C₂ + 5) * refA ν β ^ 11 * E := by
    have e4 : (Y₁ + ‖k‖ + ‖(lam j β : ℂ) * k‖) * ‖t‖ = ‖t‖ * Y₁ + ‖t‖ * ‖k‖ + ‖t‖ * ‖(lam j β : ℂ) * k‖ := by ring
    rw [e4]; linarith
  refine s6.trans ?_
  have s7 : C₁ * refA ν β ^ d₁ ≤ (C₁ + 1) * refA ν β ^ ⌈d₁⌉₊ :=
    rpow_le_natPow ha1 hC₁ (by linarith) (Nat.le_ceil _)
  have hc5 : 0 ≤ (C₂ + 5) * refA ν β ^ 11 := by positivity
  calc (C₂ + 5) * refA ν β ^ 11 * E ≤ (C₂ + 5) * refA ν β ^ 11 * ((C₁ + 1) * refA ν β ^ ⌈d₁⌉₊ * ‖h‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hc5
        rw [hE]; exact mul_le_mul_of_nonneg_right s7 hh0
    _ = _ := by rw [pow_add]; ring

/-! ### Bookkeeping for weighted classes -/

section WB

variable {a : ℝ}

/-- `g ∈ L²(e^{−ax²/2})` with `‖g‖ ≤ B`. -/
def WB (a : ℝ) (g : ℝ → ℂ) (B : ℝ) : Prop := MemLp g 2 (ouMeasure a) ∧ ‖R10.toLpOU a g‖ ≤ B

lemma WB.sub {g g' : ℝ → ℂ} {B B' : ℝ} (h : WB a g B) (h' : WB a g' B') :
    WB a (fun x => g x - g' x) (B + B') := by
  have hm : MemLp (fun x => g x - g' x) 2 (ouMeasure a) := h.1.sub h'.1
  refine ⟨hm, ?_⟩
  have e : R10.toLpOU a (fun x => g x - g' x) = R10.toLpOU a g - R10.toLpOU a g' := by
    rw [R10.toLpOU_eq_of_memLp hm, R10.toLpOU_eq_of_memLp h.1, R10.toLpOU_eq_of_memLp h'.1]
    exact MemLp.toLp_sub h.1 h'.1
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add h.2 h'.2)

lemma WB.smul (c : ℂ) {g : ℝ → ℂ} {B : ℝ} (h : WB a g B) : WB a (fun x => c * g x) (‖c‖ * B) := by
  have hm : MemLp (fun x => c * g x) 2 (ouMeasure a) := h.1.const_mul c
  refine ⟨hm, ?_⟩
  have e : R10.toLpOU a (fun x => c * g x) = c • R10.toLpOU a g := by
    rw [R10.toLpOU_eq_of_memLp hm, R10.toLpOU_eq_of_memLp h.1]
    exact MemLp.toLp_const_smul c h.1
  rw [e, norm_smul]
  exact mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)

lemma WB.congr {g g' : ℝ → ℂ} {B : ℝ} (h : WB a g B) (e : ∀ x, g' x = g x) : WB a g' B := by
  have : g' = g := funext e
  rw [this]; exact h

lemma rep_sub {U V : HSpace a} {u v : ℝ → ℂ} (hU : (U : ℝ → ℂ) =ᵐ[ouMeasure a] u)
    (hV : (V : ℝ → ℂ) =ᵐ[ouMeasure a] v) :
    ((U - V : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => u x - v x := by
  filter_upwards [Lp.coeFn_sub U V, hU, hV] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3]

lemma rep_smul (c : ℂ) {U : HSpace a} {u : ℝ → ℂ} (hU : (U : ℝ → ℂ) =ᵐ[ouMeasure a] u) :
    ((c • U : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => c * u x := by
  filter_upwards [Lp.coeFn_smul c U, hU] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]

lemma toLpOU_ae {u : ℝ → ℂ} (h : MemLp u 2 (ouMeasure a)) :
    (R10.toLpOU a u : ℝ → ℂ) =ᵐ[ouMeasure a] u := by
  rw [R10.toLpOU_eq_of_memLp h]; exact h.coeFn_toLp

/-- `‖U‖ ≤ ‖(1 + x)U‖`. -/
lemma norm_le_wt {U : HSpace a} {u : ℝ → ℂ} (hU : (U : ℝ → ℂ) =ᵐ[ouMeasure a] u)
    (h : MemLp (wt u) 2 (ouMeasure a)) : ‖U‖ ≤ ‖R10.toLpOU a (wt u)‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [hU, toLpOU_ae h, ae_pos_ouMeasure a] with x h1 h2 hx
  rw [h1, h2]
  unfold wt
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + x)]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)

/-- `g ∈ X` when `(1 + x)g ∈ X`. -/
lemma memLp_of_wt {u : ℝ → ℂ} (hu : ContinuousOn u (Ici 0)) (h : MemLp (wt u) 2 (ouMeasure a)) :
    MemLp u 2 (ouMeasure a) := by
  refine h.mono ?_ ?_
  · exact (hu.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi |>.mono_ac
      (withDensity_absolutelyContinuous _ _)
  · filter_upwards [ae_pos_ouMeasure a] with x hx
    unfold wt
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + x)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)

end WB

/-! ### The drift step -/

/-- Arithmetic of the drift step. -/
lemma drift_arith {K a P T A G ψR ϖ : ℝ} (hK : 1 ≤ K) (ha : 1 ≤ a) (hP : 0 < P) (hT : 1 ≤ T) (hTP : T * T = P)
    (hA : 0 ≤ A) (hG : 0 ≤ G) (h1 : ψR ≤ K / T * A) (h2 : ϖ ≤ K / P * G)
    {Bu Bv Y y : ℝ} (hBu : Bu = A + ψR * (K * P) + ϖ * (2 * a * (K * P) + 2 * (K * P)))
    (hBv : Bv = A + ψR * (K * P) + ϖ * (2 * a * (K * P)))
    (hY : Y ≤ K * A + ϖ * (K * P)) (hy : y ≤ K / P * G) :
    Bu + Bv + Y + P * y ≤ 12 * a * K ^ 2 * (T * A + G) := by
  have hT0 : 0 < T := by linarith
  have hK0 : 0 ≤ K := by linarith
  have ha0 : 0 ≤ a := by linarith
  have e1 : ψR * (K * P) ≤ K ^ 2 * (T * A) := by
    calc ψR * (K * P) ≤ K / T * A * (K * P) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = K ^ 2 * (T * A) := by rw [← hTP]; field_simp
  have e2 : ϖ * (K * P) ≤ K ^ 2 * G := by
    calc ϖ * (K * P) ≤ K / P * G * (K * P) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = K ^ 2 * G := by field_simp
  have e3 : P * y ≤ K * G := by
    calc P * y ≤ P * (K / P * G) := mul_le_mul_of_nonneg_left hy hP.le
      _ = K * G := by field_simp
  have hA1 : A ≤ T * A := le_mul_of_one_le_left hA hT
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hKK : K ≤ K ^ 2 := le_self_pow₀ hK (by norm_num)
  have hTA : 0 ≤ T * A := by positivity
  have e4 : T * A ≤ K ^ 2 * (T * A) := le_mul_of_one_le_left hTA hK2
  have e5 : K * A ≤ K ^ 2 * (T * A) := mul_le_mul hKK hA1 hA (by positivity)
  have e6 : K * G ≤ K ^ 2 * G := mul_le_mul_of_nonneg_right hKK hG
  have e7 : a * (ϖ * (K * P)) ≤ a * (K ^ 2 * G) := mul_le_mul_of_nonneg_left e2 ha0
  have e8 : K ^ 2 * G ≤ a * (K ^ 2 * G) := le_mul_of_one_le_left (by positivity) ha
  have e9 : K ^ 2 * (T * A) ≤ a * (K ^ 2 * (T * A)) := le_mul_of_one_le_left (by positivity) ha
  have e10 : 0 ≤ a * (K ^ 2 * (T * A)) := by positivity
  have e11 : 0 ≤ a * (K ^ 2 * G) := by positivity
  rw [hBu, hBv]
  have f1 : A + ψR * (K * P) + ϖ * (2 * a * (K * P) + 2 * (K * P)) + (A + ψR * (K * P) + ϖ * (2 * a * (K * P))) +
      Y + P * y = 2 * A + 2 * (ψR * (K * P)) + 4 * (a * (ϖ * (K * P))) + 2 * (ϖ * (K * P)) + Y + P * y := by ring
  rw [f1]
  have f2 : 12 * a * K ^ 2 * (T * A + G) = 12 * (a * (K ^ 2 * (T * A))) + 12 * (a * (K ^ 2 * G)) := by ring
  rw [f2]
  linarith

set_option maxHeartbeats 2000000 in
/-- **The pinned part of `S_jR`**: for `R ∈ ran Q` continuous with `(1 + x)R ∈ X²`, `S_jR = Y + ϖ₀F_a` with
`|ϖ₀| + ‖Y‖_{Y₀} ≤ NP^{−1}‖R‖_𝒢`, `‖Y‖ ≤ N(𝔞_X + 𝔞_𝒢)` and `‖DY‖ + ‖xY‖ ≤ N(√P𝔞_X + 𝔞_𝒢)`, where
`𝔞_X = ‖(1 + x)R‖` and `𝔞_𝒢 = ‖R‖_𝒢`. -/
theorem frame_drift_family {ν : ℝ} (hν23 : 2 / 3 ≤ ν) {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin}
    {lam : ModeIdx → ℝ → ℝ} (hN : IsNamed PF lam) {M H J Kg : ℝ} (hM : 801 ≤ M) (hH : 6 ≤ H) (hJ : 0 ≤ J)
    (hKg : 0 ≤ Kg)
    (hrow : ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₁ : ℝ, ∀ β (hβ : βmin ≤ β), β₁ ≤ β →
      ∀ j : ModeIdx, (j = .frame1 ∨ j = .frame2) →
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
        ∃ (c : ℂ) (Y : (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha)),
          V = (Y : H2Space (refA ν β)) + c • refColAt ν β (refA ν β) ∧ ‖c‖ ≤ N / P * G ∧
          R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof P M (Y : H2Space (refA ν β)) ≤ N / P * G ∧
          ‖(Y : H2Space (refA ν β))‖ ≤ N * (A + G) ∧
          ‖dilProd (PF.coupled β hβ).ha Y‖ ≤ N * (√P * A + G) ∧
          ‖R10.toLpOU (refA ν β) (fun x : ℝ => (x : ℂ) * ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).1 x)‖ ≤
            N * (√P * A + G) ∧
          ‖R10.toLpOU (refA ν β) (fun x : ℝ => (x : ℂ) * ouRep (PF.coupled β hβ).ha (Y : H2Space (refA ν β)).2 x)‖ ≤
            N * (√P * A + G) := by
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hω := PF.hwPin
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hn := hN.named
  obtain ⟨C₂, n₂, hC₂, β₂, h2⟩ := hrow
  obtain ⟨C₁, n₁, β₁, hC₁, h1⟩ := uc8_Sj_family hN (M := M) (by linarith) hH hJ hKg
  obtain ⟨C₃, β₃, hC₃, h3⟩ := weighted_columns_family hνI
  obtain ⟨C₄, n₄, β₄, hC₄, h4⟩ := hN.mode_bounds
  obtain ⟨M₀, hM₀, h0⟩ := wpoly_family 2
  obtain ⟨C₅, β₅, hC₅, h5⟩ := dom_dbound_family
  obtain ⟨β₆, h6⟩ := frame_poles_family hνI hn 1
  obtain ⟨β₇, h7⟩ := hN.columns_classical
  obtain ⟨β₈, h8⟩ := family_a_mu_large canonColdFamily 1 one_pos
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  obtain ⟨β₉, h9⟩ := FimiTwo.linOp_refCol
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = C₁ + C₂ + C₃ + C₄ * M₀ := ⟨_, rfl⟩
  have hC4M : 1 ≤ C₄ * M₀ := one_le_mul_of_one_le_of_one_le hC₄ hM₀
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = n₁ + n₂ + n₄ + 1 := ⟨_, rfl⟩
  have hC₀1 : 1 ≤ C₀ := by rw [hC₀]; linarith
  refine ⟨12 * C₅ * C₀ ^ 2, 2 * m + 5, by nlinarith [one_le_pow₀ hC₀1 (n := 2)],
    max (max (max β₁ β₂) (max (β₃ + 1) β₄)) (max (max β₅ β₆) (max (max β₇ β₈) (max βa β₉))),
    fun β hβ hb j hj N P hNd hPd R V Ru Rv A G hQ cu cv ru rv mu mv hA hG hV => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨b5, b6⟩, ⟨b7, b8⟩, ba, b9⟩ := hb
  subst hPd
  obtain ⟨ha5, haP⟩ := hβa β ba ν hνI
  have ha0 : 0 < refA ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β := by linarith
  obtain ⟨-, r1, r2, -, h6'⟩ := h6 β b6
  have r1' := abs_le.mp r1
  have r2' := abs_le.mp r2
  have he : (PF.five β hβ).eig j = lam j β := hN.eig_eq β hβ j
  have hl : 9 / 10 * refA ν β ≤ lam j β ∧ |lam j β - 2 * refA ν β| ≤ 2 * refA ν β := by
    rcases hj with rfl | rfl
    · exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨-, hμ0, hμ1⟩ := h8 β b8 ν hνI
  have hμ0' : 0 < refMu ν β := hμ0
  have hμ1' : refMu ν β ≤ 1 := hμ1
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
  have K3 : C₃ ≤ K := by
    have := hKm (C := C₃) (k := 0) (by linarith) (by rw [hC₀]; linarith) (Nat.zero_le _)
    simpa using this
  have K3' : C₃ * refA ν β ≤ K := by
    have := hKm (C := C₃) (k := 1) (by linarith) (by rw [hC₀]; linarith) (by omega)
    simpa using this
  have K4 : C₄ * M₀ * refA ν β ^ n₄ ≤ K := hKm (by linarith) (by rw [hC₀]; linarith) (by omega)
  obtain ⟨T, hT⟩ : ∃ T, T = √(Dyn.refP ν β) := ⟨_, rfl⟩
  have hTT : T * T = Dyn.refP ν β := by rw [hT]; exact Real.mul_self_sqrt hP0.le
  have hT1 : 1 ≤ T := by rw [hT]; exact Real.one_le_sqrt.mpr hP1
  have hT0 : 0 < T := by linarith
  have hG0 : 0 ≤ G := FimiRed.preparedLow_nonneg hP0 hG
  have hA0 : 0 ≤ A := by rw [hA]; exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  -- the reduced resolvent
  obtain ⟨⟨hred, -⟩, -, -, hSAQ, hprep, -, hSAn⟩ := h1 β hβ b1 j hj _ _ rfl rfl _ _ rfl rfl
  obtain ⟨hVm, hVe⟩ : ∃ hm : V ∈ (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha),
      ((PF.five β hβ).eig j : ℂ) • V - (PF.coupled β hβ).linOp ⟨V, hm⟩ =
        R - projMode (PF.five β hβ) j R := by rw [hV]; exact hred R
  have hSV := hSAQ R hQ
  rw [← hV] at hSV
  obtain ⟨hVf, hVo⟩ := hprep G R hG
  rw [hSV] at hVf hVo
  have hRn : ‖R‖ ≤ A := by
    rw [Prod.norm_def, hA]
    exact max_le ((norm_le_wt ru mu).trans (le_add_of_nonneg_right (norm_nonneg _)))
      ((norm_le_wt rv mv).trans (le_add_of_nonneg_left (norm_nonneg _)))
  have hVn : ‖V‖ ≤ K * A := by
    rw [← hSV]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hSAn.trans K1) hRn (norm_nonneg _) (by linarith))
  clear hSAQ hprep hSAn hSV hred
  -- the reference columns
  obtain ⟨⟨cU, cV, cF⟩, wU, wV, wF, hFan⟩ := h3 β (by linarith)
  obtain ⟨hFd, hFe⟩ := h9 β b9 ν hνI (PF.coupled β hβ)
  obtain ⟨cφu, cφv⟩ := h7 β hβ b7 j
  have hψ : ‖(PF.five β hβ).psi j‖ ≤ K / T := by
    rw [hT]; exact (h2 β hβ b2 j hj).trans (div_le_div_of_nonneg_right K2 (Real.sqrt_nonneg _))
  have hφb := h4 β hβ b4 j
  have hφX := phi_eq_toX2 (PF.five β hβ) j
  -- the weighted columns
  have cwt : ∀ {g : ℝ → ℂ}, ContinuousOn g (Ici 0) → ContinuousOn (wt g) (Ici 0) := fun hg => by
    unfold wt
    exact (by fun_prop : Continuous fun x : ℝ => ((1 + x : ℝ) : ℂ)).continuousOn.mul hg
  have hKP : C₄ * M₀ * refA ν β ^ n₄ * Dyn.refP ν β ≤ K * Dyn.refP ν β := mul_le_mul_of_nonneg_right K4 hP0.le
  have hφw : ∀ f : ℝ → ℝ, ContinuousOn f (Ici 0) →
      (∀ x, 0 ≤ x → |f x| ≤ C₄ * refA ν β ^ n₄ * Dyn.refP ν β * (1 + x)) →
      WB (refA ν β) (wt fun x => ((f x : ℝ) : ℂ)) (K * Dyn.refP ν β) := by
    intro f hf hfb
    have hc : 0 ≤ C₄ * refA ν β ^ n₄ * Dyn.refP ν β := by positivity
    obtain ⟨k1, k2⟩ := h0 (refA ν β) ha1 (C₄ * refA ν β ^ n₄ * Dyn.refP ν β) _ hc
      (cwt (Complex.continuous_ofReal.comp_continuousOn hf)) fun x hx => by
        unfold wt
        rw [norm_mul, Function.comp_apply, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < 1 + x)]
        calc (1 + x) * |f x| ≤ (1 + x) * (C₄ * refA ν β ^ n₄ * Dyn.refP ν β * (1 + x)) :=
              mul_le_mul_of_nonneg_left (hfb x hx.le) (by linarith)
          _ = _ := by ring
    exact ⟨k1, k2.trans (le_trans (le_of_eq (by ring)) hKP)⟩
  have wφu := hφw _ cφu.cont0 fun x hx =>
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hφb x hx).1
  have wφv := hφw _ cφv.cont0 fun x hx =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hφb x hx).1
  have wU' : WB (refA ν β) (wt fun x => ((refFaU ν β x : ℝ) : ℂ)) (K * Dyn.refP ν β) :=
    ⟨wU.1, wU.2.trans (mul_le_mul_of_nonneg_right K3 hP0.le)⟩
  have wV' : WB (refA ν β) (wt fun x => ((refFaV ν β x : ℝ) : ℂ)) (K * Dyn.refP ν β) :=
    ⟨wV.1, wV.2.trans (mul_le_mul_of_nonneg_right K3 hP0.le)⟩
  have wF' : WB (refA ν β) (wt fun x => ((Dyn.profF ν β x : ℝ) : ℂ)) (K * Dyn.refP ν β) :=
    ⟨wF.1, wF.2.trans (mul_le_mul_of_nonneg_right K3' hP0.le)⟩
  have hFan' : ‖refColAt ν β (refA ν β)‖ ≤ K * Dyn.refP ν β := hFan.trans (mul_le_mul_of_nonneg_right K3 hP0.le)
  -- the pinned part
  obtain ⟨c, hc⟩ : ∃ c, c = R10.pinX (PF.coupled β hβ).ha ω (Dyn.refP ν β) (profW' ν β) V := ⟨_, rfl⟩
  have hYm : V - c • refColAt ν β (refA ν β) ∈
      (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha) :=
    Submodule.sub_mem _ hVm (Submodule.smul_mem _ _ hFd)
  have hpp : R10.pinProj (PF.coupled β hβ).ha ω (Dyn.refP ν β) (profW' ν β) (refColAt ν β (refA ν β)) V =
      V - c • refColAt ν β (refA ν β) := by rw [hc]; rfl
  rw [hpp, ← hc] at hVo
  have hVo' : R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof (Dyn.refP ν β) M
      (V - c • refColAt ν β (refA ν β)) + ‖c‖ ≤ K / Dyn.refP ν β * G :=
    hVo.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right K1 hP0.le) hG0)
  have hy0 := R10.y0Norm_nonneg (PF.coupled β hβ).ha (PF.coupled β hβ).prof (Dyn.refP ν β) M
    (V - c • refColAt ν β (refA ν β))
  have hcG : ‖c‖ ≤ K / Dyn.refP ν β * G := by linarith
  have hyG : R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof (Dyn.refP ν β) M
      (V - c • refColAt ν β (refA ν β)) ≤ K / Dyn.refP ν β * G := by linarith [norm_nonneg c]
  -- the equation of the pinned part
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r = (PF.five β hβ).psi j R := ⟨_, rfl⟩
  have hrA : ‖r‖ ≤ K / T * A := by
    rw [hr]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hψ hRn (norm_nonneg _) (by positivity))
  have hpm : projMode (PF.five β hβ) j R = r • ((PF.five β hβ).phi j : H2Space (refA ν β)) := by rw [hr]; rfl
  rw [hpm, hφX] at hVe
  obtain ⟨g, hg⟩ : ∃ g : H2Space (refA ν β), g =
      R - r • toX2 (refA ν β) ((PF.five β hβ).phiU j) ((PF.five β hβ).phiV j) -
        c • (((lam j β - 2 * refA ν β : ℝ) : ℂ) • toX2 (refA ν β) (refFaU ν β) (refFaV ν β) -
          ((2 * refMu ν β : ℝ) : ℂ) • FimiTwo.refF0At ν β (refA ν β)) := ⟨_, rfl⟩
  have hFX : refColAt ν β (refA ν β) = toX2 (refA ν β) (refFaU ν β) (refFaV ν β) := rfl
  have hEq : (lam j β : ℂ) • (V - c • refColAt ν β (refA ν β)) - (PF.coupled β hβ).linOp ⟨_, hYm⟩ = g := by
    have e1 : (⟨V - c • refColAt ν β (refA ν β), hYm⟩ :
        (ouDomain (PF.coupled β hβ).ha).prod (ouDomain (PF.coupled β hβ).ha)) =
        ⟨V, hVm⟩ - c • ⟨refColAt ν β (refA ν β), hFd⟩ := Subtype.ext rfl
    rw [he] at hVe
    rw [e1, map_sub, map_smul, hFe, hg, ← hVe, hFX]
    push_cast
    module
  -- continuous representatives of the source
  obtain ⟨gu, hgu⟩ : ∃ gu : ℝ → ℂ, gu = fun x => Ru x - r * (((PF.five β hβ).phiU j x : ℝ) : ℂ) -
      c * (((lam j β - 2 * refA ν β : ℝ) : ℂ) * ((refFaU ν β x : ℝ) : ℂ) -
        ((2 * refMu ν β : ℝ) : ℂ) * ((Dyn.profF ν β x : ℝ) : ℂ)) := ⟨_, rfl⟩
  obtain ⟨gv, hgv⟩ : ∃ gv : ℝ → ℂ, gv = fun x => Rv x - r * (((PF.five β hβ).phiV j x : ℝ) : ℂ) -
      c * (((lam j β - 2 * refA ν β : ℝ) : ℂ) * ((refFaV ν β x : ℝ) : ℂ)) := ⟨_, rfl⟩
  have cpu : ContinuousOn (fun x => (((PF.five β hβ).phiU j x : ℝ) : ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn cφu.cont0
  have cpv : ContinuousOn (fun x => (((PF.five β hβ).phiV j x : ℝ) : ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn cφv.cont0
  have cgu : ContinuousOn gu (Ici 0) := by
    rw [hgu]
    exact (cu.sub (continuousOn_const.mul cpu)).sub (continuousOn_const.mul
      ((continuousOn_const.mul cU).sub (continuousOn_const.mul cF)))
  have cgv : ContinuousOn gv (Ici 0) := by
    rw [hgv]
    exact (cv.sub (continuousOn_const.mul cpv)).sub (continuousOn_const.mul (continuousOn_const.mul cV))
  have agu : (g.1 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] gu := by
    have e1 : g.1 = R.1 - r • R10.toLpOU (refA ν β) (fun x => (((PF.five β hβ).phiU j x : ℝ) : ℂ)) -
        c • (((lam j β - 2 * refA ν β : ℝ) : ℂ) • R10.toLpOU (refA ν β) (fun x => ((refFaU ν β x : ℝ) : ℂ)) -
          ((2 * refMu ν β : ℝ) : ℂ) • R10.toLpOU (refA ν β) (fun x => ((Dyn.profF ν β x : ℝ) : ℂ))) := by
      rw [hg]; rfl
    rw [e1, hgu]
    exact rep_sub (rep_sub ru (rep_smul r (toLpOU_ae (memLp_of_wt cpu wφu.1))))
      (rep_smul c (rep_sub (rep_smul _ (toLpOU_ae (memLp_of_wt cU wU.1)))
        (rep_smul _ (toLpOU_ae (memLp_of_wt cF wF.1)))))
  have agv : (g.2 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] gv := by
    have e1 : g.2 = R.2 - r • R10.toLpOU (refA ν β) (fun x => (((PF.five β hβ).phiV j x : ℝ) : ℂ)) -
        c • (((lam j β - 2 * refA ν β : ℝ) : ℂ) • R10.toLpOU (refA ν β) (fun x => ((refFaV ν β x : ℝ) : ℂ))) := by
      have e2 : g.2 = R.2 - r • R10.toLpOU (refA ν β) (fun x => (((PF.five β hβ).phiV j x : ℝ) : ℂ)) -
        c • (((lam j β - 2 * refA ν β : ℝ) : ℂ) • R10.toLpOU (refA ν β) (fun x => ((refFaV ν β x : ℝ) : ℂ)) -
          ((2 * refMu ν β : ℝ) : ℂ) • (0 : HSpace (refA ν β))) := by rw [hg]; rfl
      rw [e2, smul_zero, sub_zero]
    rw [e1, hgv]
    exact rep_sub (rep_sub rv (rep_smul r (toLpOU_ae (memLp_of_wt cpv wφv.1))))
      (rep_smul c (rep_smul _ (toLpOU_ae (memLp_of_wt cV wV.1))))
  have nl : ‖((lam j β - 2 * refA ν β : ℝ) : ℂ)‖ ≤ 2 * refA ν β := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hl.2
  have nm : ‖((2 * refMu ν β : ℝ) : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hKP0 : 0 ≤ K * Dyn.refP ν β := by positivity
  have wgu : WB (refA ν β) (wt gu) (‖R10.toLpOU (refA ν β) (wt Ru)‖ + ‖r‖ * (K * Dyn.refP ν β) +
      ‖c‖ * (‖((lam j β - 2 * refA ν β : ℝ) : ℂ)‖ * (K * Dyn.refP ν β) +
        ‖((2 * refMu ν β : ℝ) : ℂ)‖ * (K * Dyn.refP ν β))) := by
    refine ((WB.sub ⟨mu, le_rfl⟩ (wφu.smul r)).sub (((wU'.smul _).sub (wF'.smul _)).smul c)).congr fun x => ?_
    rw [hgu]; unfold wt; ring
  have wgv : WB (refA ν β) (wt gv) (‖R10.toLpOU (refA ν β) (wt Rv)‖ + ‖r‖ * (K * Dyn.refP ν β) +
      ‖c‖ * (‖((lam j β - 2 * refA ν β : ℝ) : ℂ)‖ * (K * Dyn.refP ν β))) := by
    refine ((WB.sub ⟨mv, le_rfl⟩ (wφv.smul r)).sub ((wV'.smul _).smul c)).congr fun x => ?_
    rw [hgv]; unfold wt; ring
  have hD := h5 β b5 ν hν23 hν2 (PF.coupled β hβ) M hM (lam j β) hl.1 ⟨_, hYm⟩ g hEq gu gv cgu cgv agu agv
    wgu.1 wgv.1 _ rfl
  -- the bounds
  have hYn : ‖V - c • refColAt ν β (refA ν β)‖ ≤ K * A + ‖c‖ * (K * Dyn.refP ν β) := by
    refine (norm_sub_le _ _).trans (add_le_add hVn ?_)
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left hFan' (norm_nonneg _)
  have hA1 : ‖R10.toLpOU (refA ν β) (wt Ru)‖ ≤ A := by rw [hA]; exact le_add_of_nonneg_right (norm_nonneg _)
  have hA2 : ‖R10.toLpOU (refA ν β) (wt Rv)‖ ≤ A := by rw [hA]; exact le_add_of_nonneg_left (norm_nonneg _)
  have hsum := drift_arith (Y := ‖V - c • refColAt ν β (refA ν β)‖) hK1 ha1 hP0 hT1 hTT hA0 hG0 hrA hcG rfl rfl
    hYn hyG
  have hBle : ‖R10.toLpOU (refA ν β) (wt gu)‖ + ‖R10.toLpOU (refA ν β) (wt gv)‖ +
      ‖V - c • refColAt ν β (refA ν β)‖ + Dyn.refP ν β * R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof
        (Dyn.refP ν β) M (V - c • refColAt ν β (refA ν β)) ≤ 12 * refA ν β * K ^ 2 * (T * A + G) := by
    refine le_trans ?_ hsum
    refine add_le_add (add_le_add (add_le_add ?_ ?_) le_rfl) le_rfl
    · refine wgu.2.trans (add_le_add (add_le_add hA1 le_rfl) (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
      exact add_le_add (mul_le_mul_of_nonneg_right nl hKP0) (mul_le_mul_of_nonneg_right nm hKP0)
    · exact wgv.2.trans (add_le_add (add_le_add hA2 le_rfl) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right nl hKP0) (norm_nonneg _)))
  have hNK : N = 12 * C₅ * refA ν β ^ 5 * K ^ 2 := by rw [hNd, hKd]; ring
  have hTAG : 0 ≤ T * A + G := by positivity
  have hB : C₅ * refA ν β ^ 4 * (‖R10.toLpOU (refA ν β) (fun x => ((1 + x : ℝ) : ℂ) * gu x)‖ +
      ‖R10.toLpOU (refA ν β) (fun x => ((1 + x : ℝ) : ℂ) * gv x)‖ + ‖V - c • refColAt ν β (refA ν β)‖ +
      Dyn.refP ν β * R10.y0Norm (PF.coupled β hβ).ha (PF.coupled β hβ).prof
        (Dyn.refP ν β) M (V - c • refColAt ν β (refA ν β))) ≤ N * (√(Dyn.refP ν β) * A + G) := by
    refine (mul_le_mul_of_nonneg_left hBle (by positivity)).trans (le_of_eq ?_)
    rw [hNK, ← hT]; ring
  have a5 : 1 ≤ refA ν β ^ 5 := one_le_pow₀ ha1
  have hKN : K ^ 2 ≤ N := by
    rw [hNK]
    have h10 : 1 ≤ 12 * C₅ * refA ν β ^ 5 := by nlinarith
    exact le_mul_of_one_le_left (sq_nonneg K) h10
  have hKN' : K ≤ N := (le_self_pow₀ hK1 (by norm_num)).trans hKN
  have hKPN : K / Dyn.refP ν β * G ≤ N / Dyn.refP ν β * G :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hKN' hP0.le) hG0
  refine ⟨c, ⟨_, hYm⟩, (sub_add_cancel _ _).symm, hcG.trans hKPN, hyG.trans hKPN, ?_, hD.1.trans hB,
    hD.2.1.trans hB, hD.2.2.trans hB⟩
  refine hYn.trans ?_
  have h11 : ‖c‖ * (K * Dyn.refP ν β) ≤ K ^ 2 * G := by
    calc ‖c‖ * (K * Dyn.refP ν β) ≤ K / Dyn.refP ν β * G * (K * Dyn.refP ν β) :=
          mul_le_mul_of_nonneg_right hcG hKP0
      _ = _ := by field_simp
  have h12 : K * A ≤ N * A := mul_le_mul_of_nonneg_right hKN' hA0
  have h13 : K ^ 2 * G ≤ N * G := mul_le_mul_of_nonneg_right hKN hG0
  rw [mul_add]
  linarith

end ThermoBlowup.Exact
