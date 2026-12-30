/-
Copyright (c) 2026. All rights reserved.

# The exact central equations (Lemma `uc8:centralODE`)

* `redS_central`: `S_iU = R_c(λ_i)U + (λ_i − λ_{i'})⁻¹ψ_{i'}(U)φ_{i'} − ψ_i(R_c(λ_i)U)φ_i` for `{i, i'} = {s, amp}`;
* `central_dot_bounds`: `‖ψ̇_i‖ ≤ N`, `|γ_amp| ≤ NμP`, `|γ_s| ≤ N`;
* **`uc8_centralODE_family`**: Lemma `uc8:centralODE` for the constructed family along the chart.
-/
import ThermoBlowup.CentralDots

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- **The reduced resolvent of a central mode through the two-mode resolvent**: for `{i, j} = {s, amp}`,
`S_iU = R_c(λ_i)U + (λ_i − λ_j)⁻¹ψ_j(U)φ_j − ψ_i(R_c(λ_i)U)φ_i`. -/
theorem redS_central (h : IsNamed PF lam) (G : SmoothModes PF lam) {β : ℝ} (h₀ : βmin ≤ β) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hS : sphere (0 : ℂ) r₀ ⊆ nonEig (PF.coupled β h₀).linOp) {i j : ModeIdx}
    (hP : ∀ U, rieszP (PF.coupled β h₀).res 0 r₀ U = (PF.five β h₀).psi i U •
        ((PF.five β h₀).phi i : H2Space (refA ν β)) + (PF.five β h₀).psi j U •
        ((PF.five β h₀).phi j : H2Space (refA ν β)))
    (hij : i ≠ j) (hl : lam i β ≠ lam j β) (hd : dist (lam i β : ℂ) 0 < r₀) (U : H2Space (refA ν β)) :
    ∃ hm : cauchyRes (PF.coupled β h₀).res 0 r₀ (lam i β : ℂ) U ∈
        (ouDomain (PF.coupled β h₀).ha).prod (ouDomain (PF.coupled β h₀).ha),
      G.redSD i h₀ U = dom0OfDom (PF.coupled β h₀).ha ⟨_, hm⟩ +
        (((lam i β - lam j β : ℝ) : ℂ)⁻¹ * (PF.five β h₀).psi j U) •
          dom0OfDom (PF.coupled β h₀).ha ((PF.five β h₀).phi j) -
        (PF.five β h₀).psi i (cauchyRes (PF.coupled β h₀).res 0 r₀ (lam i β : ℂ) U) •
          dom0OfDom (PF.coupled β h₀).ha ((PF.five β h₀).phi i) := by
  obtain ⟨S, hSdef⟩ : ∃ S, S = PF.five β h₀ := ⟨_, rfl⟩
  have ha := (PF.coupled β h₀).ha
  rw [← hSdef] at hP ⊢
  have hRc : ContinuousOn (PF.coupled β h₀).res (sphere (0 : ℂ) r₀) :=
    (PF.coupled β h₀).hres_diff.continuousOn.mono hS
  obtain ⟨hm, e1⟩ := cauchyRes_T (PF.coupled β h₀).hres hr₀ hS hRc hd U
  refine ⟨hm, ?_⟩
  obtain ⟨hm2, e2⟩ := redS_eq G i h₀ U
  rw [← hSdef] at e2
  have el : ∀ k, S.eig k = lam k β := fun k => by rw [hSdef]; exact h.eig_eq β h₀ k
  rw [el i] at e2
  have eφ : ∀ k, (PF.coupled β h₀).linOp (S.phi k) = (lam k β : ℂ) • (S.phi k : H2Space (refA ν β)) :=
    fun k => by rw [← el k]; exact S.hphi_eig k
  have hne : ((lam i β - lam j β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hl)
  obtain ⟨c, hc⟩ : ∃ c, c = ((lam i β - lam j β : ℝ) : ℂ)⁻¹ * S.psi j U := ⟨_, rfl⟩
  have hc' : c * ((lam i β : ℂ) - (lam j β : ℂ)) = S.psi j U := by
    rw [hc, ← Complex.ofReal_sub]; field_simp
  -- the difference `w`
  obtain ⟨w, hw⟩ : ∃ w : (ouDomain ha).prod (ouDomain ha), w =
      (⟨G.redS i h₀ U, hm2⟩ : (ouDomain ha).prod (ouDomain ha)) - ⟨_, hm⟩ - c • S.phi j := ⟨_, rfl⟩
  have hwL : (PF.coupled β h₀).linOp w = (lam i β : ℂ) • (w : H2Space (refA ν β)) := by
    have e3 : (w : H2Space (refA ν β)) = G.redS i h₀ U - cauchyRes (PF.coupled β h₀).res 0 r₀ (lam i β : ℂ) U -
        c • (S.phi j : H2Space (refA ν β)) := by rw [hw]; rfl
    rw [e3, hw, map_sub, map_sub, map_smul, eφ]
    rw [hP U] at e1
    have e4 : c • (lam i β : ℂ) • (S.phi j : H2Space (refA ν β)) - c • (lam j β : ℂ) •
        (S.phi j : H2Space (refA ν β)) = S.psi j U • (S.phi j : H2Space (refA ν β)) := by
      rw [← hc']; module
    linear_combination (norm := module) (-1 : ℂ) • e2 + e1 + e4
  -- `w` is a multiple of `φ_i`
  have hS0 : sphere (S.eig i : ℂ) (S.rad i) ⊆ nonEig (PF.coupled β h₀).linOp := sphere_sub S i
  have e5 : (w : H2Space (refA ν β)) = S.psi i (w : H2Space (refA ν β)) • (S.phi i : H2Space (refA ν β)) := by
    have hwL' : (PF.coupled β h₀).linOp w = (S.eig i : ℂ) • (w : H2Space (refA ν β)) := by
      rw [el i]; exact hwL
    have e6 := rieszP_eigen_in (PF.coupled β h₀).hres (S.hrad_pos i).le hS0
      ((PF.coupled β h₀).hres_diff.continuousOn.mono hS0) w hwL'
      (by rw [dist_self]; exact S.hrad_pos i)
    rw [S.hpsi_riesz] at e6
    exact e6.symm
  have e7 : S.psi i (w : H2Space (refA ν β)) =
      -S.psi i (cauchyRes (PF.coupled β h₀).res 0 r₀ (lam i β : ℂ) U) := by
    have e8 : (w : H2Space (refA ν β)) = G.redS i h₀ U - cauchyRes (PF.coupled β h₀).res 0 r₀ (lam i β : ℂ) U -
        c • (S.phi j : H2Space (refA ν β)) := by rw [hw]; rfl
    have e9 : S.psi i (G.redS i h₀ U) = 0 := by rw [hSdef]; exact (redS_zero G i h₀).1 U
    rw [e8, map_sub, map_sub, map_smul, e9, S.hbiorth, ite_eq_right hij, smul_zero, sub_zero, zero_sub]
  apply dom0Incl_injective ha
  rw [map_sub, map_add, map_smul, map_smul, dom0Incl_dom0OfDom, dom0Incl_dom0OfDom, dom0Incl_dom0OfDom,
    redSD_incl, ← hc]
  rw [e7] at e5
  have e8 : (w : H2Space (refA ν β)) = G.redS i h₀ U - cauchyRes (PF.coupled β h₀).res 0 r₀ (lam i β : ℂ) U -
      c • (S.phi j : H2Space (refA ν β)) := by rw [hw]; rfl
  rw [e8] at e5
  linear_combination (norm := module) e5

/-! ### All bounds with one polynomial -/

/-- `C₁a^{n₁} ≤ Ca^n` for `C₁ ≤ C`, `n₁ ≤ n`, `a ≥ 1`. -/
lemma pow_dom {a C₁ C : ℝ} {n₁ n : ℕ} (ha : 1 ≤ a) (hC : 0 ≤ C) (h1 : C₁ ≤ C) (h2 : n₁ ≤ n) :
    C₁ * a ^ n₁ ≤ C * a ^ n :=
  (mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha h2) hC)

/-- The bounds of one central mode `i` against the other one `j`. -/
structure CentralBounds {β : ℝ} (PF : ProfileFamily ν ω βmin) (lam : ModeIdx → ℝ → ℝ) (h₀ : βmin ≤ β)
    (M : ℝ) (i j : ModeIdx) : Prop where
  ne : i ≠ j
  lam_ne : lam i β ≠ lam j β
  left : ∀ w : dom0Submodule (PF.coupled β h₀).ha,
    ‖(PF.five β h₀).psi i (opDot (PF.coupled β h₀) w)‖ ≤ M * ‖dom0Incl (PF.coupled β h₀).ha w‖
  diag : ‖(PF.five β h₀).psi i (opDot (PF.coupled β h₀) (dom0OfDom (PF.coupled β h₀).ha
    ((PF.five β h₀).phi i)))‖ ≤ M
  off : |lam i β - lam j β|⁻¹ * ‖(PF.five β h₀).psi i (opDot (PF.coupled β h₀)
    (dom0OfDom (PF.coupled β h₀).ha ((PF.five β h₀).phi j)))‖ ≤ M ^ 2
  off' : |lam i β - lam j β|⁻¹ * ‖(PF.five β h₀).psi j (opDot (PF.coupled β h₀)
    (dom0OfDom (PF.coupled β h₀).ha ((PF.five β h₀).phi i)))‖ ≤ M ^ 2
  circ : sphere (0 : ℂ) (1 / 32 * refA ν β) ⊆ nonEig (PF.coupled β h₀).linOp
  dist0 : dist (lam i β : ℂ) 0 < 1 / 32 * refA ν β
  proj : ∀ U, rieszP (PF.coupled β h₀).res 0 (1 / 32 * refA ν β) U = (PF.five β h₀).psi i U •
    ((PF.five β h₀).phi i : H2Space (refA ν β)) + (PF.five β h₀).psi j U •
    ((PF.five β h₀).phi j : H2Space (refA ν β))
  red : ‖cauchyRes (PF.coupled β h₀).res 0 (1 / 32 * refA ν β) (lam i β : ℂ)‖ ≤ M
  redDot : ‖cauchyRes (PF.coupled β h₀).res 0 (1 / 32 * refA ν β) (lam i β : ℂ)
    (opDot (PF.coupled β h₀) (dom0OfDom (PF.coupled β h₀).ha ((PF.five β h₀).phi i)))‖ ≤ M
  psi_le : ‖(PF.five β h₀).psi i‖ ≤ M
  psi_le' : ‖(PF.five β h₀).psi j‖ ≤ M
  phi_le : ‖((PF.five β h₀).phi i : H2Space (refA ν β))‖ ≤ M
  phi_le' : ‖((PF.five β h₀).phi j : H2Space (refA ν β))‖ ≤ M

set_option maxHeartbeats 2000000 in
/-- **The bounds of the central modes of a named family** with one polynomial `M = Ca^n`. -/
theorem central_common (h : IsNamed PF lam) :
    ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₁ : ℝ, ∀ β (h₀ : βmin ≤ β), β₁ ≤ β → ∀ M : ℝ, M = C * refA ν β ^ n →
      1 ≤ M ∧ refMu ν β * Dyn.refP ν β ≤ M ∧
      CentralBounds PF lam h₀ M .weak .amp ∧ CentralBounds PF lam h₀ M .amp .weak ∧
      ∀ (φd : dom0Submodule (PF.coupled β h₀).ha) (c : ℂ),
        opDot (PF.coupled β h₀) (dom0OfDom (PF.coupled β h₀).ha ((PF.five β h₀).phi .amp)) +
          (PF.coupled β h₀).linOp (dom0ToDom (PF.coupled β h₀).ha φd) =
          c • ((PF.five β h₀).phi .amp : H2Space (refA ν β)) +
            (lam .amp β : ℂ) • dom0Incl (PF.coupled β h₀).ha φd →
        dom0EvalU0 (PF.coupled β h₀).ha φd = 0 →
        ‖(PF.five β h₀).psi .amp (dom0Incl (PF.coupled β h₀).ha φd)‖ ≤
          M * (refMu ν β * Dyn.refP ν β) := by
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hcen := h.named.central
  obtain ⟨C₁, n₁, hC₁, β₁, h1⟩ := central_left_family hν1 hν2 hcen
  obtain ⟨C₂, n₂, hC₂, β₂, h2⟩ := central_num_family hν1 hν2 hcen
  obtain ⟨C₃, n₃, hC₃, β₃, h3⟩ := central_red_family hν1 hν2 hcen
  obtain ⟨C₄, n₄, hC₄, β₄, h4⟩ := central_diag_family hν1 hν2 hcen
  obtain ⟨C₅, n₅, hC₅, β₅, h5⟩ := central_rows_family hν1 hν2 hcen
  obtain ⟨_, C₆, _, hC₆, β₆, h6⟩ := central_raw_family hν1 hν2 hcen (H₁ := 1) (K₁ := 101) le_rfl le_rfl
  obtain ⟨β₇, h7⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₈, h8⟩ := family_a_mu_large canonColdFamily 1 (μ₀ := 1) one_pos
  have t9 : ∀ᶠ β in atTop, lam .weak β * ((1 - ν) * Dyn.refP ν β / refA ν β ^ 4) < -(1 / 2) :=
    hcen.asympS.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨β₉, h9⟩ := eventually_atTop.mp t9
  obtain ⟨β₀', h10⟩ := central_basic hcen
  obtain ⟨C₇, hC₇⟩ : ∃ C₇, C₇ = 16 * Real.exp 7 := ⟨_, rfl⟩
  have hC₇0 : 0 ≤ C₇ := by rw [hC₇]; positivity
  refine ⟨C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + C₇, n₁ + n₂ + n₃ + n₄ + n₅ + 35, by linarith,
    max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (max (max β₇ β₈) (max β₉ β₀'))),
    fun β h₀ hβ M hM => ?_⟩
  simp only [max_le_iff] at hβ
  obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨b5, b6⟩, ⟨b7, b8⟩, b9, b10⟩ := hβ
  have hfac := h7 β b7 ν hνI
  have ha5 : (50000 : ℝ) ≤ refA ν β := hfac.ha
  have ha1 : (1 : ℝ) ≤ refA ν β := by linarith
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := hfac.hPb
  have hP0 : 0 < Dyn.refP ν β := by linarith
  obtain ⟨-, hμ0, hμ1⟩ := h8 β b8 ν hνI
  have hμ0' : 0 < refMu ν β := hμ0
  have hμ1' : refMu ν β ≤ 1 := hμ1
  have hC0 : 0 ≤ C₁ + C₂ + C₃ + C₄ + C₅ + C₆ + C₇ := by linarith
  have q1 : C₁ * refA ν β ^ n₁ ≤ M := by rw [hM]; exact pow_dom ha1 hC0 (by linarith) (by omega)
  have q2 : C₂ * refA ν β ^ n₂ ≤ M := by rw [hM]; exact pow_dom ha1 hC0 (by linarith) (by omega)
  have q3 : C₃ * refA ν β ^ n₃ ≤ M := by rw [hM]; exact pow_dom ha1 hC0 (by linarith) (by omega)
  have q4 : C₄ * refA ν β ^ n₄ ≤ M := by rw [hM]; exact pow_dom ha1 hC0 (by linarith) (by omega)
  have q5 : C₅ * refA ν β ^ n₅ ≤ M := by rw [hM]; exact pow_dom ha1 hC0 (by linarith) (by omega)
  have q6 : C₆ * refA ν β ^ 35 ≤ M := by rw [hM]; exact pow_dom ha1 hC0 (by linarith) (by omega)
  have q7 : C₇ * refA ν β ^ 3 ≤ M := by rw [hM]; exact pow_dom ha1 hC0 (by linarith) (by omega)
  have hM1 : 1 ≤ M := le_trans (one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ ha1)) q1
  have hM0 : 0 ≤ M := by linarith
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hμP : refMu ν β * Dyn.refP ν β ≤ M := by
    refine le_trans ?_ q7
    have h11 : refMu ν β * Dyn.refP ν β ≤ 16 * Real.exp 7 * refA ν β ^ 3 * β ^ (1 - 1 / ν) := hfac.hmuP
    have h12 : β ^ (1 - 1 / ν) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos hfac.hβ.le ?_
      rw [sub_nonpos, one_div]
      exact (one_le_inv₀ hν0).mpr hν2.le
    rw [hC₇]
    exact h11.trans (mul_le_of_le_one_right (by positivity) h12)
  -- the gap of the two eigenvalues
  obtain ⟨hlS, hlA, -⟩ := h10 β b10
  have hgap : (Dyn.refP ν β)⁻¹ ≤ lam .amp β - lam .weak β := by
    have h11 := h9 β b9
    have h12 : 0 < (1 - ν) * Dyn.refP ν β / refA ν β ^ 4 := by
      have : 0 < 1 - ν := by linarith
      positivity
    have h13 : (1 / 2 : ℝ) / ((1 - ν) * Dyn.refP ν β / refA ν β ^ 4) < -lam .weak β := by
      rw [div_lt_iff₀ h12]; linarith
    have h14 : (Dyn.refP ν β)⁻¹ ≤ (1 / 2 : ℝ) / ((1 - ν) * Dyn.refP ν β / refA ν β ^ 4) := by
      rw [le_div_iff₀ h12]
      have h15 : (Dyn.refP ν β)⁻¹ * ((1 - ν) * Dyn.refP ν β / refA ν β ^ 4) = (1 - ν) / refA ν β ^ 4 := by
        field_simp
      rw [h15, div_le_iff₀ (by positivity)]
      have h16 : (1 : ℝ) ≤ refA ν β ^ 4 := one_le_pow₀ ha1
      linarith
    linarith
  have hgap0 : 0 < lam .amp β - lam .weak β := lt_of_lt_of_le (inv_pos.mpr hP0) hgap
  have hinv1 : |lam .amp β - lam .weak β|⁻¹ ≤ Dyn.refP ν β := by
    rw [abs_of_pos hgap0]
    exact inv_le_of_inv_le₀ hP0 hgap
  have hinv2 : |lam .weak β - lam .amp β|⁻¹ ≤ Dyn.refP ν β := by rw [abs_sub_comm]; exact hinv1
  have H := h.centralPair β h₀
  have s1 := h1 β b1 (PF.coupled β h₀) _ _ _ _ H
  obtain ⟨u1, u2, u3, u4⟩ := h2 β b2 (PF.coupled β h₀) _ _ _ _ H
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := h3 β b3 (PF.coupled β h₀) _ _ _ _ H
  have s4 := h4 β b4 (PF.coupled β h₀) _ _ _ _ H
  obtain ⟨-, -, s5⟩ := h5 β b5 (PF.coupled β h₀)
  obtain ⟨-, -, r1, r2, -, -⟩ := s5 _ _ _ _ H
  obtain ⟨-, s6⟩ := h6 β b6 (PF.coupled β h₀)
  obtain ⟨w1, -⟩ := s6 _ _ H.eigS (Or.inl ⟨rfl, H.normS⟩)
  obtain ⟨w2, -⟩ := s6 _ _ H.eigA (Or.inr ⟨rfl, H.normA⟩)
  have hdivP : ∀ {x : ℝ}, x ≤ C₂ * refA ν β ^ n₂ / Dyn.refP ν β → Dyn.refP ν β * x ≤ M ∧ x ≤ M := by
    intro x hx
    have h11 : Dyn.refP ν β * x ≤ C₂ * refA ν β ^ n₂ := by
      rw [le_div_iff₀ hP0] at hx; linarith
    refine ⟨h11.trans q2, hx.trans (le_trans ?_ q2)⟩
    exact div_le_self (by positivity) (by linarith)
  have hmu : ∀ {x : ℝ}, x ≤ C₂ * refA ν β ^ n₂ * refMu ν β → Dyn.refP ν β * x ≤ M ^ 2 ∧ x ≤ M := by
    intro x hx
    constructor
    · calc Dyn.refP ν β * x ≤ Dyn.refP ν β * (C₂ * refA ν β ^ n₂ * refMu ν β) :=
            mul_le_mul_of_nonneg_left hx hP0.le
        _ = (C₂ * refA ν β ^ n₂) * (refMu ν β * Dyn.refP ν β) := by ring
        _ ≤ M * M := mul_le_mul q2 hμP (by positivity) hM0
        _ = M ^ 2 := by ring
    · exact hx.trans ((mul_le_of_le_one_right (by positivity) hμ1').trans q2)
  refine ⟨hM1, hμP, ⟨by decide, by linarith, fun w => ?_, ?_, ?_, ?_, v1, v2, v4, v5.trans q3, v7.trans q3,
    r1.trans q5, r2.trans q5, w1.trans q6, w2.trans q6⟩, ⟨by decide, by linarith, fun w => ?_, ?_, ?_, ?_, v1, v3,
    fun U => ?_, v6.trans q3, v8.trans q3, r2.trans q5, r1.trans q5, w2.trans q6, w1.trans q6⟩,
    fun φd c e1 e2 => ?_⟩
  · exact ((s1 w).1).trans (mul_le_mul_of_nonneg_right q1 (norm_nonneg _))
  · exact (hdivP u1).2
  · exact (mul_le_mul_of_nonneg_right hinv2 (norm_nonneg _)).trans ((hdivP u2).1.trans hMM)
  · exact (mul_le_mul_of_nonneg_right hinv2 (norm_nonneg _)).trans (hmu u3).1
  · exact ((s1 w).2).trans (mul_le_mul_of_nonneg_right q1 (norm_nonneg _))
  · exact (hmu u4).2
  · exact (mul_le_mul_of_nonneg_right hinv1 (norm_nonneg _)).trans (hmu u3).1
  · exact (mul_le_mul_of_nonneg_right hinv1 (norm_nonneg _)).trans ((hdivP u2).1.trans hMM)
  · rw [v4 U, add_comm]
  · exact (s4 φd c e1 e2).trans (mul_le_mul_of_nonneg_right q4 (by positivity))

/-! ### The differentiated rows -/

/-- **`‖ψ_i(𝓛̇S_iU)‖ ≤ 3M³‖U‖`** for the central rows. -/
lemma CentralBounds.row_red (h : IsNamed PF lam) (G : SmoothModes PF lam) {β : ℝ} {h₀ : βmin ≤ β} {M : ℝ}
    {i j : ModeIdx} (B : CentralBounds PF lam h₀ M i j) (hM : 1 ≤ M) (U : H2Space (refA ν β)) :
    ‖(PF.five β h₀).psi i (opDot (PF.coupled β h₀) (G.redSD i h₀ U))‖ ≤ 3 * M ^ 3 * ‖U‖ := by
  have ha := (PF.coupled β h₀).ha
  obtain ⟨hm, e⟩ := redS_central h G h₀ (r₀ := 1 / 32 * refA ν β) (by linarith) B.circ B.proj B.ne B.lam_ne
    B.dist0 U
  have hM0 : 0 ≤ M := by linarith
  have hU := norm_nonneg U
  obtain ⟨Y, hY⟩ : ∃ Y, Y = cauchyRes (PF.coupled β h₀).res 0 (1 / 32 * refA ν β) (lam i β : ℂ) U := ⟨_, rfl⟩
  have hYn : ‖Y‖ ≤ M * ‖U‖ := by
    rw [hY]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right B.red hU)
  have t1 : ‖(PF.five β h₀).psi i (opDot (PF.coupled β h₀) (dom0OfDom ha ⟨_, hm⟩))‖ ≤ M * (M * ‖U‖) := by
    refine (B.left _).trans (mul_le_mul_of_nonneg_left ?_ hM0)
    rw [dom0Incl_dom0OfDom]
    show ‖cauchyRes (PF.coupled β h₀).res 0 (1 / 32 * refA ν β) (lam i β : ℂ) U‖ ≤ _
    rw [← hY]; exact hYn
  have t2 : ‖(((lam i β - lam j β : ℝ) : ℂ)⁻¹ * (PF.five β h₀).psi j U) *
      (PF.five β h₀).psi i (opDot (PF.coupled β h₀) (dom0OfDom ha ((PF.five β h₀).phi j)))‖ ≤
      M ^ 3 * ‖U‖ := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖(PF.five β h₀).psi j U‖ ≤ M * ‖U‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right B.psi_le' hU)
    calc |lam i β - lam j β|⁻¹ * ‖(PF.five β h₀).psi j U‖ * ‖(PF.five β h₀).psi i
          (opDot (PF.coupled β h₀) (dom0OfDom ha ((PF.five β h₀).phi j)))‖ =
        ‖(PF.five β h₀).psi j U‖ * (|lam i β - lam j β|⁻¹ * ‖(PF.five β h₀).psi i
          (opDot (PF.coupled β h₀) (dom0OfDom ha ((PF.five β h₀).phi j)))‖) := by ring
      _ ≤ (M * ‖U‖) * M ^ 2 := mul_le_mul h1 B.off (by positivity) (by positivity)
      _ = M ^ 3 * ‖U‖ := by ring
  have t3 : ‖(PF.five β h₀).psi i Y * (PF.five β h₀).psi i (opDot (PF.coupled β h₀)
      (dom0OfDom ha ((PF.five β h₀).phi i)))‖ ≤ M ^ 3 * ‖U‖ := by
    rw [norm_mul]
    have h1 : ‖(PF.five β h₀).psi i Y‖ ≤ M * (M * ‖U‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul B.psi_le hYn (norm_nonneg _) hM0)
    calc ‖(PF.five β h₀).psi i Y‖ * ‖(PF.five β h₀).psi i (opDot (PF.coupled β h₀)
          (dom0OfDom ha ((PF.five β h₀).phi i)))‖ ≤ (M * (M * ‖U‖)) * M :=
          mul_le_mul h1 B.diag (norm_nonneg _) (by positivity)
      _ = M ^ 3 * ‖U‖ := by ring
  subst hY
  rw [e, map_sub, map_add, map_smul, map_smul, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h5 := norm_sub_le ((PF.five β h₀).psi i (opDot (PF.coupled β h₀) (dom0OfDom ha ⟨_, hm⟩)) +
    (((lam i β - lam j β : ℝ) : ℂ)⁻¹ * (PF.five β h₀).psi j U) *
      (PF.five β h₀).psi i (opDot (PF.coupled β h₀) (dom0OfDom ha ((PF.five β h₀).phi j))))
    ((PF.five β h₀).psi i (cauchyRes (PF.coupled β h₀).res 0 (1 / 32 * refA ν β) (lam i β : ℂ) U) *
      (PF.five β h₀).psi i (opDot (PF.coupled β h₀) (dom0OfDom ha ((PF.five β h₀).phi i))))
  have h6 := norm_add_le ((PF.five β h₀).psi i (opDot (PF.coupled β h₀) (dom0OfDom ha ⟨_, hm⟩)))
    ((((lam i β - lam j β : ℝ) : ℂ)⁻¹ * (PF.five β h₀).psi j U) *
      (PF.five β h₀).psi i (opDot (PF.coupled β h₀) (dom0OfDom ha ((PF.five β h₀).phi j))))
  have h7 : M * (M * ‖U‖) ≤ M ^ 3 * ‖U‖ := by
    have h8 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
    calc M * (M * ‖U‖) = M ^ 2 * ‖U‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h8 hU
  linarith

/-- **`‖S_i𝓛̇φ_i‖ ≤ 3M³`** for the central modes. -/
lemma CentralBounds.red_dot (h : IsNamed PF lam) (G : SmoothModes PF lam) {β : ℝ} {h₀ : βmin ≤ β} {M : ℝ}
    {i j : ModeIdx} (B : CentralBounds PF lam h₀ M i j) (hM : 1 ≤ M) :
    ‖G.redS i h₀ (opDot (PF.coupled β h₀) (dom0OfDom (PF.coupled β h₀).ha ((PF.five β h₀).phi i)))‖ ≤
      3 * M ^ 3 := by
  have ha := (PF.coupled β h₀).ha
  obtain ⟨X, hX⟩ : ∃ X, X = opDot (PF.coupled β h₀) (dom0OfDom ha ((PF.five β h₀).phi i)) := ⟨_, rfl⟩
  obtain ⟨hm, e⟩ := redS_central h G h₀ (r₀ := 1 / 32 * refA ν β) (by linarith) B.circ B.proj B.ne B.lam_ne
    B.dist0 X
  have hM0 : 0 ≤ M := by linarith
  have e1 := congrArg (dom0Incl ha) e
  rw [redSD_incl, map_sub, map_add, map_smul, map_smul, dom0Incl_dom0OfDom, dom0Incl_dom0OfDom,
    dom0Incl_dom0OfDom] at e1
  have hY : ‖cauchyRes (PF.coupled β h₀).res 0 (1 / 32 * refA ν β) (lam i β : ℂ) X‖ ≤ M := by
    rw [hX]; exact B.redDot
  have t2 : ‖(((lam i β - lam j β : ℝ) : ℂ)⁻¹ * (PF.five β h₀).psi j X) •
      ((PF.five β h₀).phi j : H2Space (refA ν β))‖ ≤ M ^ 3 := by
    rw [norm_smul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    calc |lam i β - lam j β|⁻¹ * ‖(PF.five β h₀).psi j X‖ * ‖((PF.five β h₀).phi j : H2Space (refA ν β))‖ ≤
          M ^ 2 * M := mul_le_mul (by rw [hX]; exact B.off') B.phi_le' (norm_nonneg _) (by positivity)
      _ = M ^ 3 := by ring
  have t3 : ‖(PF.five β h₀).psi i (cauchyRes (PF.coupled β h₀).res 0 (1 / 32 * refA ν β) (lam i β : ℂ) X) •
      ((PF.five β h₀).phi i : H2Space (refA ν β))‖ ≤ M ^ 3 := by
    rw [norm_smul]
    have h1 : ‖(PF.five β h₀).psi i (cauchyRes (PF.coupled β h₀).res 0 (1 / 32 * refA ν β) (lam i β : ℂ) X)‖ ≤
        M * M := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul B.psi_le hY (norm_nonneg _) hM0)
    calc _ ≤ (M * M) * M := mul_le_mul h1 B.phi_le (norm_nonneg _) (by positivity)
      _ = M ^ 3 := by ring
  rw [← hX, e1]
  have h5 := norm_sub_le ((cauchyRes (PF.coupled β h₀).res 0 (1 / 32 * refA ν β) (lam i β : ℂ) X) +
    (((lam i β - lam j β : ℝ) : ℂ)⁻¹ * (PF.five β h₀).psi j X) • ((PF.five β h₀).phi j : H2Space (refA ν β)))
    ((PF.five β h₀).psi i (cauchyRes (PF.coupled β h₀).res 0 (1 / 32 * refA ν β) (lam i β : ℂ) X) •
      ((PF.five β h₀).phi i : H2Space (refA ν β)))
  have h6 := norm_add_le (cauchyRes (PF.coupled β h₀).res 0 (1 / 32 * refA ν β) (lam i β : ℂ) X)
    ((((lam i β - lam j β : ℝ) : ℂ)⁻¹ * (PF.five β h₀).psi j X) • ((PF.five β h₀).phi j : H2Space (refA ν β)))
  have h7 : M ≤ M ^ 3 := le_self_pow₀ hM (by norm_num)
  refine h5.trans ?_
  linarith

/-- `φ̇_{amp,u}(0) = 0` in the normalization `φ_{amp,u}(0) = 1`. -/
lemma SmoothModes.eval_phiDot_amp (h : IsNamed PF lam) (G : SmoothModes PF lam) (hg : ∀ β, G.g .amp β = 1) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ β₀ (h₀ : βmin ≤ β₀), β₁ < β₀ →
      dom0EvalU0 (PF.coupled β₀ h₀).ha (G.phiDot .amp h₀) = 0 := by
  obtain ⟨β₂, h2⟩ := h.columns_classical
  refine ⟨max G.βs β₂, le_max_left _ _, fun β₀ h₀ hβ₀ => ?_⟩
  simp only [max_lt_iff] at hβ₀
  obtain ⟨hb, hb2⟩ := hβ₀
  have ha₀ := (PF.coupled β₀ h₀).ha
  have hev : (fun β => dom0EvalU0 ha₀ (G.Φ .amp β₀ h₀ β)) =ᶠ[𝓝 β₀] fun _ => (1 : ℂ) := by
    filter_upwards [G.Φ_rep .amp β₀ h₀ hb, lt_mem_nhds hb, lt_mem_nhds hb2] with β q r1 r2
    have hβ : βmin ≤ β := G.hβs.trans (le_of_lt r1)
    obtain ⟨c1, c2⟩ := h2 β hβ (le_of_lt r2) .amp
    show ouRep ha₀ (dom0Incl ha₀ (G.Φ .amp β₀ h₀ β)).1 0 = 1
    rw [q hβ, (ouRep_smul_colIn (PF.five β hβ) .amp ha₀ c1 c2 (G.g .amp β : ℂ) 0 le_rfl).1, hg,
      Complex.ofReal_one, one_mul]
    have h5 := (PF.five β hβ).hnorm_amp
    unfold FiveModeData.phiU
    rw [abs_zero]
    exact_mod_cast h5
  have d1 := hasDerivAt_clm_const (T := dom0EvalU0 ha₀) (G.hasDerivAt_Φ .amp h₀ hb)
  have e1 := d1.unique ((hasDerivAt_const β₀ (1 : ℂ)).congr_of_eventuallyEq hev)
  unfold SmoothModes.phiDot
  rw [map_smul, e1, smul_zero]

/-- The factor of the Hilbert normalization of the weak mode. -/
lemma weak_factor {a g : ℝ} {φ : H2Space a} (hφ : ‖φ‖ = 1) (h : g ^ 2 * (‖φ.1‖ ^ 2 + ‖φ.2‖ ^ 2) = 1) :
    |g| ≤ 1 ∧ |g|⁻¹ ≤ 2 := by
  have n1 : ‖φ.1‖ ≤ 1 := hφ ▸ norm_fst_le φ
  have n2 : ‖φ.2‖ ≤ 1 := hφ ▸ norm_snd_le φ
  have p1 := norm_nonneg φ.1
  have p2 := norm_nonneg φ.2
  have s1 : 1 ≤ ‖φ.1‖ ^ 2 + ‖φ.2‖ ^ 2 := by
    rw [Prod.norm_def] at hφ
    rcases max_choice ‖φ.1‖ ‖φ.2‖ with h1 | h1
    · rw [h1] at hφ; rw [hφ]; nlinarith
    · rw [h1] at hφ; rw [hφ]; nlinarith
  have s2 : ‖φ.1‖ ^ 2 + ‖φ.2‖ ^ 2 ≤ 2 := by nlinarith
  have hg2 : 1 / 2 ≤ g ^ 2 := by nlinarith [sq_nonneg g]
  have hg1 : g ^ 2 ≤ 1 := by nlinarith [sq_nonneg g]
  have h3 : 1 / 2 ≤ |g| := by
    by_contra h4
    push Not at h4
    have := pow_lt_pow_left₀ h4 (abs_nonneg g) two_ne_zero
    rw [sq_abs] at this
    norm_num at this
    linarith
  constructor
  · rw [← sq_abs] at hg1
    exact (sq_le_one_iff₀ (abs_nonneg g)).mp hg1
  · rw [inv_le_comm₀ (by linarith) two_pos]; linarith

set_option maxHeartbeats 2000000 in
/-- **The differentiated central rows and the connection coefficients** (`centralgraphv4:rows`,
`weakgaugev4:bounds`, `ampdiagv4:theorem`) in the normalizations `φ_{amp,u}(0) = 1`, `‖φ_s‖ = 1`:
`‖ψ̇_i‖ ≤ N`, `|γ_amp| ≤ NμP`, `|γ_s| ≤ N`, `‖φ_i‖, ‖ψ_i‖ ≤ N`. -/
theorem central_dot_family (h : IsNamed PF lam) (G : SmoothModes PF lam) (hg : ∀ β, G.g .amp β = 1)
    (hG : ∀ β (hβ : βmin ≤ β), G.g .weak β ^ 2 * (‖((PF.five β hβ).phi .weak : H2Space (refA ν β)).1‖ ^ 2 +
      ‖((PF.five β hβ).phi .weak : H2Space (refA ν β)).2‖ ^ 2) = 1) :
    ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ β, β₁ < β → ∀ (h₀ : βmin ≤ β) (N : ℝ),
      N = C * refA ν β ^ n →
      ‖G.psiDot .amp h₀‖ ≤ N ∧ ‖G.psiDot .weak h₀‖ ≤ N ∧
      ‖G.gam .amp h₀‖ ≤ N * (refMu ν β * Dyn.refP ν β) ∧ ‖G.gam .weak h₀‖ ≤ N ∧
      ‖G.phi .amp h₀‖ ≤ N ∧ ‖G.phi .weak h₀‖ ≤ N ∧ ‖G.psi .amp h₀‖ ≤ N ∧ ‖G.psi .weak h₀‖ ≤ N := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨C₀, n₀, hC₀, β₁, h1⟩ := central_common h
  obtain ⟨Cb, nb, β₂, hCb, h2⟩ := h.mode_bounds
  obtain ⟨β₃, h3⟩ := h.columns_classical
  obtain ⟨β₄, -, h4⟩ := SmoothModes.gam_formula h G hG
  obtain ⟨β₅, -, h5⟩ := SmoothModes.deriv_formulas h G
  obtain ⟨β₆, -, h6⟩ := G.eig_dot
  obtain ⟨β₇, hβ₇, h7⟩ := SmoothModes.eval_phiDot_amp h G hg
  obtain ⟨β₈, h8⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = ∫ x in Ioi (0 : ℝ), ouW 2 x * (x * (1 + x)) ^ 2 := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by
    rw [hK₂]
    exact setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (ouW_pos 2 x).le (sq_nonneg _)
  obtain ⟨Xc, hXc⟩ : ∃ Xc, Xc = 4 + 2 * Cb ^ 2 * Real.exp 4 * K₂ := ⟨_, rfl⟩
  have hXc0 : 4 ≤ Xc := by
    have : 0 ≤ 2 * Cb ^ 2 * Real.exp 4 * K₂ := by positivity
    rw [hXc]; linarith
  have hCX : 1 ≤ C₀ + Xc := by linarith
  refine ⟨20 * (C₀ + Xc) ^ 4, (n₀ + 2 * nb) * 4, by nlinarith [one_le_pow₀ hCX (n := 4)],
    max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (max β₇ β₈)),
    hβ₇.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    fun β hβ h₀ N hN => ?_⟩
  simp only [max_lt_iff] at hβ
  obtain ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨b5, b6⟩, b7, b8⟩ := hβ
  have hb : G.βs < β := hβ₇.trans_lt b7
  have hfac := h8 β b8.le ν hνI
  have ha5 : (50000 : ℝ) ≤ refA ν β := hfac.ha
  have ha1 : (1 : ℝ) ≤ refA ν β := by linarith
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := hfac.hPb
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hμ0 : 0 < refMu ν β := hfac.hmu
  have ha := (PF.coupled β h₀).ha
  obtain ⟨M, hM⟩ : ∃ M, M = C₀ * refA ν β ^ n₀ := ⟨_, rfl⟩
  obtain ⟨hM1, hμP, BS, BA, hdiag⟩ := h1 β h₀ b1.le M hM
  have hM0 : 0 ≤ M := by linarith
  -- the comparison quantity
  obtain ⟨T, hT⟩ : ∃ T, T = (C₀ + Xc) * refA ν β ^ (n₀ + 2 * nb) := ⟨_, rfl⟩
  have hMT : M ≤ T := by rw [hM, hT]; exact pow_dom ha1 (by linarith) (by linarith) (by omega)
  have hXT : Xc * refA ν β ^ (2 * nb) ≤ T := by
    rw [hT]; exact pow_dom ha1 (by linarith) (by linarith) (by omega)
  have hT1 : 1 ≤ T := hM1.trans hMT
  have hT0 : 0 ≤ T := by linarith
  have hNT : N = 20 * T ^ 4 := by rw [hN, hT, mul_pow, ← pow_mul]; ring
  have hTp : ∀ k : ℕ, k ≤ 4 → T ^ k ≤ T ^ 4 := fun k hk => pow_le_pow_right₀ hT1 hk
  have hM3 : M ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ hM0 hMT 3
  have hT3 := hTp 3 (by norm_num)
  have hT2 := hTp 2 (by norm_num)
  have hT4 : T ≤ T ^ 4 := le_self_pow₀ hT1 (by norm_num)
  have hT40 : 1 ≤ T ^ 4 := one_le_pow₀ hT1
  -- the normalization factors
  obtain ⟨g1, g2⟩ := weak_factor (PF.five β h₀).hnorm_weak (hG β h₀)
  obtain ⟨-, nS⟩ := G.phi_normalized hG h₀ hb
  have hda : |β * deriv (refA ν) β| ≤ 3 := by
    obtain ⟨a', h9, h10, h11⟩ := hfac.hda
    have e : deriv (refA ν) β = a' := h9.deriv
    rw [e, abs_le]; constructor <;> linarith
  -- the rows
  have psA : ∀ U, G.psi .amp h₀ U = (PF.five β h₀).psi .amp U := fun U => by
    rw [G.psi_eq .amp h₀ hb, hg, Complex.ofReal_one, inv_one, one_mul]
  have psS : ∀ U, ‖G.psi .weak h₀ U‖ ≤ 2 * ‖(PF.five β h₀).psi .weak U‖ := fun U => by
    rw [G.psi_eq .weak h₀ hb, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right g2 (norm_nonneg _)
  have phA : G.phi .amp h₀ = ((PF.five β h₀).phi .amp : H2Space (refA ν β)) := by
    rw [G.phi_eq .amp h₀ hb, hg, Complex.ofReal_one, one_smul]
  have nψA : ‖G.psi .amp h₀‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun U => ?_
    rw [psA]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right BA.psi_le (norm_nonneg _))
  have nψS : ‖G.psi .weak h₀‖ ≤ 2 * M := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun U => ?_
    refine (psS U).trans ?_
    have := (ContinuousLinearMap.le_opNorm ((PF.five β h₀).psi .weak) U).trans
      (mul_le_mul_of_nonneg_right BS.psi_le (norm_nonneg _))
    linarith
  -- the amplitude connection
  have hγA : ‖G.gam .amp h₀‖ ≤ M * (refMu ν β * Dyn.refP ν β) := by
    have e1 := (h6 β h₀ b6 .amp).1
    have e2 : G.phiD .amp h₀ = dom0OfDom ha ((PF.five β h₀).phi .amp) := by
      apply dom0Incl_injective ha
      rw [dom0Incl_dom0OfDom]; exact phA
    rw [e2, phA] at e1
    have e3 := hdiag (G.phiDot .amp h₀) _ e1 (h7 β h₀ b7)
    unfold SmoothModes.gam
    rw [psA]
    exact e3
  -- the weak connection
  obtain ⟨z1, z2⟩ := h4 β h₀ b4
  obtain ⟨c1, c2⟩ := h3 β h₀ b3.le .weak
  have hPe : Dyn.refP ν β ≤ Real.exp (refA ν β) := by
    have h9 : Real.log (Dyn.refP ν β) ≤ refA ν β := hfac.hlogP
    rwa [Real.log_le_iff_le_exp hP0] at h9
  have hval : ∀ x, 0 < x →
      |G.g .weak β * (PF.five β h₀).phiU .weak x| ≤ Cb * refA ν β ^ nb * Dyn.refP ν β * (1 + x) ∧
      |G.g .weak β * (PF.five β h₀).phiV .weak x| ≤ Cb * refA ν β ^ nb * Dyn.refP ν β * (1 + x) := by
    intro x hx
    have h9 := (h2 β h₀ b2.le .weak x hx.le).1
    have p1 := abs_nonneg ((PF.five β h₀).phiU .weak x)
    have p2 := abs_nonneg ((PF.five β h₀).phiV .weak x)
    rw [abs_mul, abs_mul]
    have q1 := mul_le_mul_of_nonneg_right g1 p1
    have q2 := mul_le_mul_of_nonneg_right g1 p2
    exact ⟨by linarith, by linarith⟩
  have hx := xnorm_bound (a := refA ν β) (C := Cb * refA ν β ^ nb) (P := Dyn.refP ν β)
    (f := fun x => G.g .weak β * (PF.five β h₀).phiU .weak x)
    (g := fun x => G.g .weak β * (PF.five β h₀).phiV .weak x) (by linarith) hP0 hPe
    (continuousOn_const.mul c1.cont0) (continuousOn_const.mul c2.cont0) (fun x hx => (hval x hx).1)
    (fun x hx => (hval x hx).2) (by
      refine le_of_eq ?_
      have henv : ∀ x, 0 < x → |(PF.five β h₀).phiU .weak x| ≤
            Cb * refA ν β ^ nb * Dyn.refP ν β * (1 + x) ^ 1 ∧
          |(PF.five β h₀).phiV .weak x| ≤ Cb * refA ν β ^ nb * Dyn.refP ν β * (1 + x) ^ 1 := by
        intro x hx
        have h9 := (h2 β h₀ b2.le .weak x hx.le).1
        have p1 := abs_nonneg ((PF.five β h₀).phiU .weak x)
        have p2 := abs_nonneg ((PF.five β h₀).phiV .weak x)
        rw [pow_one]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨-, m1⟩ := sq_int ha c1.cont0 fun x hx => (henv x hx).1
      obtain ⟨-, m2⟩ := sq_int ha c2.cont0 fun x hx => (henv x hx).2
      have e1 : ((PF.five β h₀).phi .weak : H2Space (refA ν β)).1 =
          R10.toLpOU (refA ν β) (fun x => ((PF.five β h₀).phiU .weak x : ℂ)) := by
        rw [phi_eq_toX2 (PF.five β h₀) .weak]; rfl
      have e2 : ((PF.five β h₀).phi .weak : H2Space (refA ν β)).2 =
          R10.toLpOU (refA ν β) (fun x => ((PF.five β h₀).phiV .weak x : ℂ)) := by
        rw [phi_eq_toX2 (PF.five β h₀) .weak]; rfl
      have h9 := hG β h₀
      rw [e1, e2, m1, m2, mul_add, ← integral_const_mul, ← integral_const_mul] at h9
      rw [← h9]
      congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      · show ouW (refA ν β) x * (G.g .weak β * (PF.five β h₀).phiU .weak x) ^ 2 =
          G.g .weak β ^ 2 * (ouW (refA ν β) x * (PF.five β h₀).phiU .weak x ^ 2)
        ring
      · show ouW (refA ν β) x * (G.g .weak β * (PF.five β h₀).phiV .weak x) ^ 2 =
          G.g .weak β ^ 2 * (ouW (refA ν β) x * (PF.five β h₀).phiV .weak x ^ 2)
        ring)
  beta_reduce at hx
  obtain ⟨x1, x2⟩ := hx
  have hX : 4 + 2 * (Cb * refA ν β ^ nb) ^ 2 * Real.exp 4 * (∫ x in Ioi (0 : ℝ), ouW 2 x * (x * (1 + x)) ^ 2) ≤
      T := by
    refine le_trans ?_ hXT
    rw [← hK₂, hXc, mul_pow, ← pow_mul, mul_comm nb 2]
    have h9 : (1 : ℝ) ≤ refA ν β ^ (2 * nb) := one_le_pow₀ ha1
    have h10 : 0 ≤ 2 * Cb ^ 2 * Real.exp 4 * K₂ := by positivity
    calc 4 + 2 * (Cb ^ 2 * refA ν β ^ (2 * nb)) * Real.exp 4 * K₂ ≤
        4 * refA ν β ^ (2 * nb) + 2 * (Cb ^ 2 * refA ν β ^ (2 * nb)) * Real.exp 4 * K₂ := by linarith
      _ = _ := by ring
  have hred : ‖G.redS .weak h₀ (opDot (PF.coupled β h₀) (G.phiD .weak h₀))‖ ≤ 3 * M ^ 3 := by
    have e2 : G.phiD .weak h₀ = (G.g .weak β : ℂ) • dom0OfDom ha ((PF.five β h₀).phi .weak) := by
      apply dom0Incl_injective ha
      rw [map_smul, dom0Incl_dom0OfDom]; exact G.phi_eq .weak h₀ hb
    rw [e2, map_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) g1).trans (BS.red_dot h G hM1)
  have hγS : ‖G.gam .weak h₀‖ ≤ T + 6 * M ^ 3 := by
    have e2 : ‖G.gam .weak h₀‖ = |(G.gam .weak h₀).re| := by
      have : G.gam .weak h₀ = (((G.gam .weak h₀).re : ℝ) : ℂ) :=
        Complex.ext (by rw [Complex.ofReal_re]) (by rw [Complex.ofReal_im]; exact z1)
      rw [this, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
    rw [e2, z2]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_div, abs_of_nonneg x1, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h13 := norm_hip_le (G.phi .weak h₀) (G.redS .weak h₀ (opDot (PF.coupled β h₀) (G.phiD .weak h₀)))
    have h14 := (Complex.abs_re_le_norm _).trans h13
    have h15 := mul_le_mul nS hred (norm_nonneg _) zero_le_one
    have h16 := mul_le_mul (by linarith : |β * deriv (refA ν) β| / 4 ≤ 1) (x2.trans hX) x1 zero_le_one
    linarith
  -- the differentiated rows
  have hdA : ‖G.psiDot .amp h₀‖ ≤ 4 * M ^ 3 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun U => ?_
    rw [(h5 β h₀ b5 .amp).1 U]
    refine (norm_sub_le _ _).trans ?_
    rw [psA, norm_mul]
    have q1 := BA.row_red h G hM1 U
    have q2 : ‖G.gam .amp h₀‖ * ‖G.psi .amp h₀ U‖ ≤ (M * M) * (M * ‖U‖) :=
      mul_le_mul (hγA.trans (mul_le_mul_of_nonneg_left hμP hM0))
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right nψA (norm_nonneg _)))
        (norm_nonneg _) (by positivity)
    have q3 : (M * M) * (M * ‖U‖) = M ^ 3 * ‖U‖ := by ring
    linarith
  have hdS : ‖G.psiDot .weak h₀‖ ≤ 6 * M ^ 3 + (T + 6 * M ^ 3) * (2 * M) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun U => ?_
    rw [(h5 β h₀ b5 .weak).1 U]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have q1 := (psS (opDot (PF.coupled β h₀) (G.redSD .weak h₀ U))).trans
      (mul_le_mul_of_nonneg_left (BS.row_red h G hM1 U) two_pos.le)
    have q2 : ‖G.gam .weak h₀‖ * ‖G.psi .weak h₀ U‖ ≤ (T + 6 * M ^ 3) * (2 * M * ‖U‖) :=
      mul_le_mul hγS ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right nψS (norm_nonneg _))) (norm_nonneg _) (by positivity)
    have q3 : (T + 6 * M ^ 3) * (2 * M * ‖U‖) = (T + 6 * M ^ 3) * (2 * M) * ‖U‖ := by ring
    linarith
  have hdS' : 6 * M ^ 3 + (T + 6 * M ^ 3) * (2 * M) ≤ 20 * T ^ 4 := by
    have q1 : (T + 6 * M ^ 3) * (2 * M) ≤ (T + 6 * T ^ 3) * (2 * T) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have q2 : (T + 6 * T ^ 3) * (2 * T) = 2 * T ^ 2 + 12 * T ^ 4 := by ring
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hNT]; linarith
  · rw [hNT]; linarith
  · refine hγA.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [hNT]; linarith
  · rw [hNT]; linarith
  · rw [hNT, phA]; linarith [BA.phi_le]
  · rw [hNT]; linarith
  · rw [hNT]; linarith
  · rw [hNT]; linarith

/-! ### The equations along the chart -/

set_option maxHeartbeats 1600000 in
/-- **Lemma `uc8:centralODE` (exact central equations) for the constructed family.** Normalize
`φ_{amp,u}(0) = 1` and `‖φ_s‖_{X²_β} = 1` (Hilbert norm), rows by `ψ_iφ_j = δ_ij`. Along the chart of a physical
solution let `q_i = ψ_i(U)` and `U = q_sφ_s + q_ampφ_amp + R`. For all large `β(s)`, with `N = Ca^n`:

* `q_i' = (λ_i + ε)q_i + ψ_i(𝒢_U) + e[Σ_{i'}q_{i'}ψ̇_i(φ_{i'}) + ψ̇_i(R)]` for `i ∈ {s, amp}`, where `ψ̇_i` is the
  parameter derivative of the row;
* `ψ̇_amp(φ_amp) = −γ_amp`, `|γ_amp| ≤ NμP`;
* `|ψ̇_amp(φ_s)| + |ψ̇_s(φ_s)| + |ψ̇_s(φ_amp)| ≤ N`;
* `|ψ̇_i(X)| ≤ N‖X‖_{X²}` for every `X`, in particular for `X = R`. -/
theorem uc8_centralODE_family (h : IsNamed PF lam) (G : SmoothModes PF lam) (hg : ∀ β, G.g .amp β = 1)
    (hG : ∀ β (hβ : βmin ≤ β), G.g .weak β ^ 2 * (‖((PF.five β hβ).phi .weak : H2Space (refA ν β)).1‖ ^ 2 +
      ‖((PF.five β hβ).phi .weak : H2Space (refA ν β)).2‖ ^ 2) = 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₁ : ℝ, G.βs ≤ β₁ ∧
      ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ →
      ∀ s ∈ Ioo s₀ s₁, ∀ (h₀ : βmin ≤ y.β s) (N : ℝ) (U Rs : H2Space (refA ν (y.β s))),
        N = C * refA ν (y.β s) ^ n →
        U = toX2 (refA ν (y.β s)) ((y.state s).augUu ν ρ χ F) ((y.state s).augUv ν ρ χ T) →
        Rs = remCurve PF ρ χ F T y (refA ν (y.β s)) s →
        (∀ i ∈ centralModes, ((G.coef ρ χ F T y i s : ℝ) : ℂ) = G.psi i h₀ U) ∧
        U = ((G.coef ρ χ F T y .weak s : ℝ) : ℂ) • G.phi .weak h₀ +
          ((G.coef ρ χ F T y .amp s : ℝ) : ℂ) • G.phi .amp h₀ + Rs ∧
        (∀ i ∈ centralModes, HasDerivAt (fun t => ((G.coef ρ χ F T y i t : ℝ) : ℂ))
          (((lam i (y.β s) + (y.state s).eps ν ρ : ℝ) : ℂ) * ((G.coef ρ χ F T y i s : ℝ) : ℂ) +
            (G.psi i h₀ (toX2 (refA ν (y.β s)) (sourceGUc_u ν ρ χ F T y s) (sourceGUc_v ν ρ χ F T y s)) +
              (((y.state s).speedE ν ρ : ℝ) : ℂ) *
                (((G.coef ρ χ F T y .weak s : ℝ) : ℂ) * G.psiDot i h₀ (G.phi .weak h₀) +
                  ((G.coef ρ χ F T y .amp s : ℝ) : ℂ) * G.psiDot i h₀ (G.phi .amp h₀) +
                  G.psiDot i h₀ Rs))) s) ∧
        G.psiDot .amp h₀ (G.phi .amp h₀) = -G.gam .amp h₀ ∧
        ‖G.gam .amp h₀‖ ≤ N * (refMu ν (y.β s) * Dyn.refP ν (y.β s)) ∧
        ‖G.psiDot .amp h₀ (G.phi .weak h₀)‖ + ‖G.psiDot .weak h₀ (G.phi .weak h₀)‖ +
          ‖G.psiDot .weak h₀ (G.phi .amp h₀)‖ ≤ N ∧
        ∀ i ∈ centralModes, ∀ X : H2Space (refA ν (y.β s)), ‖G.psiDot i h₀ X‖ ≤ N * ‖X‖ := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨C, n, hC, β₁, hβ₁, h1⟩ := central_dot_family h G hg hG
  obtain ⟨β₂, -, h2⟩ := G.coef_deriv hρ
  obtain ⟨β₃, -, h3⟩ := SmoothModes.rem_eq h G
  obtain ⟨β₄, -, h4⟩ := SmoothModes.biorth_dot h G
  obtain ⟨β₅, h5⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨3 * C ^ 2, n * 2, by nlinarith, max (max β₁ β₂) (max (max β₃ β₄) β₅),
    hβ₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ H s hs h₀ N U Rs hN hU hRs
  have H1 := H.mono ((le_max_left β₁ β₂).trans (le_max_left _ (max (max β₃ β₄) β₅)))
  have H2 := H.mono ((le_max_right β₁ β₂).trans (le_max_left _ (max (max β₃ β₄) β₅)))
  have H3 := H.mono ((le_max_left β₃ β₄).trans ((le_max_left _ β₅).trans (le_max_right (max β₁ β₂) _)))
  have H4 := H.mono ((le_max_right β₃ β₄).trans ((le_max_left _ β₅).trans (le_max_right (max β₁ β₂) _)))
  have H5 := H.mono ((le_max_right (max β₃ β₄) β₅).trans (le_max_right (max β₁ β₂) _))
  have b1 := (H1.large s hs).1
  have hb : G.βs < y.β s := hβ₁.trans_lt b1
  have ha5 : (50000 : ℝ) ≤ refA ν (y.β s) := (h5 (y.β s) (H5.large s hs).1.le ν hνI).ha
  have ha1 : (1 : ℝ) ≤ refA ν (y.β s) := by linarith
  have hμP0 : 0 ≤ refMu ν (y.β s) * Dyn.refP ν (y.β s) := by
    have q1 : 0 < refMu ν (y.β s) := (h5 (y.β s) (H5.large s hs).1.le ν hνI).hmu
    have q2 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν (y.β s) := (h5 (y.β s) (H5.large s hs).1.le ν hνI).hPb
    have q3 : 0 < Dyn.refP ν (y.β s) := by linarith
    positivity
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, N₁ = C * refA ν (y.β s) ^ n := ⟨_, rfl⟩
  have hN11 : 1 ≤ N₁ := by rw [hN₁]; exact one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ ha1)
  have hNN : N = 3 * N₁ ^ 2 := by rw [hN, hN₁, mul_pow, ← pow_mul]; ring
  have hN1N : N₁ ≤ N := by rw [hNN]; nlinarith
  obtain ⟨d1, d2, d3, -, d5, d6, -, -⟩ := h1 (y.β s) b1 h₀ N₁ hN₁
  have hR := (h3 H3 s hs h₀).self_of_nhds
  rw [← hRs, ← hU] at hR
  have hR' : Rs = U - ((G.coef ρ χ F T y .weak s : ℝ) : ℂ) • G.phi .weak h₀ -
      ((G.coef ρ χ F T y .amp s : ℝ) : ℂ) • G.phi .amp h₀ := hR
  have hdec : U = ((G.coef ρ χ F T y .weak s : ℝ) : ℂ) • G.phi .weak h₀ +
      ((G.coef ρ χ F T y .amp s : ℝ) : ℂ) • G.phi .amp h₀ + Rs := by rw [hR']; abel
  have hN10 : 0 ≤ N₁ := by linarith
  have hmode : ∀ i ∈ centralModes, i = .weak ∨ i = .amp := fun i hi => by
    unfold centralModes at hi; simpa using hi
  refine ⟨fun i _ => ?_, hdec, fun i _ => ?_, ?_, ?_, ?_, fun i hi X => ?_⟩
  · rw [hU]; exact (h2 H2 s hs h₀ i).2.1
  · refine (h2 H2 s hs h₀ i).2.2.1.congr_deriv ?_
    have e1 : G.psiDot i h₀ U = ((G.coef ρ χ F T y .weak s : ℝ) : ℂ) * G.psiDot i h₀ (G.phi .weak h₀) +
        ((G.coef ρ χ F T y .amp s : ℝ) : ℂ) * G.psiDot i h₀ (G.phi .amp h₀) + G.psiDot i h₀ Rs := by
      conv_lhs => rw [hdec]
      rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [← hU, e1]
    ring
  · exact eq_neg_of_add_eq_zero_left (h4 (y.β s) h₀ (H4.large s hs).1 .amp .amp)
  · exact d3.trans (mul_le_mul_of_nonneg_right hN1N hμP0)
  · have e1 := (ContinuousLinearMap.le_opNorm (G.psiDot .amp h₀) (G.phi .weak h₀)).trans
      (mul_le_mul d1 d6 (norm_nonneg _) hN10)
    have e2 := (ContinuousLinearMap.le_opNorm (G.psiDot .weak h₀) (G.phi .weak h₀)).trans
      (mul_le_mul d2 d6 (norm_nonneg _) hN10)
    have e3 := (ContinuousLinearMap.le_opNorm (G.psiDot .weak h₀) (G.phi .amp h₀)).trans
      (mul_le_mul d2 d5 (norm_nonneg _) hN10)
    rw [hNN]
    linarith [sq N₁]
  · rcases hmode i hi with rfl | rfl
    · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (d2.trans hN1N) (norm_nonneg _))
    · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (d1.trans hN1N) (norm_nonneg _))

end ThermoBlowup.Exact
