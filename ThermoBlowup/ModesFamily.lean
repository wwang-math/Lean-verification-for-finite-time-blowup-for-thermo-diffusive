/-
Copyright (c) 2026. All rights reserved.

# The named eigenvalues and the profile family of the constructed family

* `SpectrumAt`, `NamedEigenvalues`, `named_eigenvalues_family`: the five eigenvalues
  `λ_s < 0 < λ_amp < λ_1 < λ_2 < λ_f` of the constructed family with the properties of Theorem
  `frozenallv4:five` used in the dynamic part, and their uniqueness (`NamedEigenvalues.eq_central`,
  `.eq_frame`, `.eq_fast`);
* `fiveModeData_of`, `exists_fiveModeData`: at every large profile the realized operator carries the
  five-mode package `FiveModeData`: real columns with the normalizations of the paper, dual rows, Riesz
  projections, and the sectorial resolvent of the frozen augmented operator;
* `IsNamed`, **`exists_profileFamily`**: for every fixed `ν` with `1 < ν⁻¹ < 1 + ε_*` and every pin weight
  the constructed family is a `ProfileFamily` whose eigenvalues are the named ones.
-/
import ThermoBlowup.FilteredChart

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Modes

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows
open ThermoBlowup.SemigroupReal ThermoBlowup.FrameCol ThermoBlowup.CentralCol

/-- The frame eigenvalues as a function of `j ∈ {1, 2}`. -/
def frameLam (lam : ModeIdx → ℝ → ℝ) (j : ℕ) : ℝ → ℝ :=
  if j = 1 then lam .frame1 else lam .frame2

/-- The facts about the spectrum of `𝓛_β` in `Re z ≥ −a/32` at one profile. -/
structure SpectrumAt {ν β : ℝ} (D : ProfileCoupledData ν β (refA ν β)) (l : ModeIdx → ℝ) : Prop where
  weak_neg : l .weak < 0
  amp_pos : 0 < l .amp
  frame1_gt : refA ν β / 32 < l .frame1
  frame12 : l .frame1 < l .frame2
  frame2_fast : l .frame2 < l .fast
  weak_lt : |l .weak| < refA ν β / 32
  amp_lt : l .amp < refA ν β / 32
  spec : ∀ z : ℂ, -(refA ν β / 32) ≤ z.re → (z ∉ nonEig D.linOp ↔ ∃ i : ModeIdx, z = (l i : ℂ))
  circ : ∀ i, ∃ (c : ℂ) (r : ℝ), 0 < r ∧ sphere c r ⊆ nonEig D.linOp ∧ dist (l i : ℂ) c < r ∧
    Module.finrank ℂ (LinearMap.range (rieszP D.res c r :
      H2Space (refA ν β) →ₗ[ℂ] H2Space (refA ν β))) = 1

/-- **The five eigenvalues of the constructed family** as functions of `β`. -/
structure NamedEigenvalues (ν : ℝ) (lam : ModeIdx → ℝ → ℝ) : Prop where
  central : CentralEigenvalues ν (lam .weak) (lam .amp)
  frame : FrameEigenvalues ν (frameLam lam)
  fast : ∃ Ω₁ : ℝ, FastEigenvalue ν Ω₁ (lam .fast)
  five : ∃ β₀ : ℝ, ∀ β ≥ β₀, Nonempty (ProfileCoupledData ν β (refA ν β)) ∧
    ∀ D : ProfileCoupledData ν β (refA ν β), SpectrumAt D (fun i => lam i β)

/-- Two pairs of central eigenvalues agree for large `β`. -/
lemma central_unique {ν : ℝ} {l₁ l₂ m₁ m₂ : ℝ → ℝ} (h : CentralEigenvalues ν l₁ l₂)
    (h' : CentralEigenvalues ν m₁ m₂) : ∃ β₀ : ℝ, ∀ β ≥ β₀, l₁ β = m₁ β ∧ l₂ β = m₂ β := by
  obtain ⟨C, n, β₁, -, h1⟩ := h.eig
  obtain ⟨C', n', β₂, -, h2⟩ := h'.eig
  refine ⟨max β₁ β₂, fun β hβ => ?_⟩
  obtain ⟨⟨D⟩, a1, a2, a3, a4, a5⟩ := h1 β ((le_max_left _ _).trans hβ)
  obtain ⟨-, b1, b2, b3, b4, b5⟩ := h2 β ((le_max_right _ _).trans hβ)
  obtain ⟨a6, -⟩ := a5 D
  obtain ⟨b6, -⟩ := b5 D
  constructor
  · have e1 : ((l₁ β : ℝ) : ℂ) ∉ nonEig D.linOp :=
      (a6 _ (by rw [Complex.ofReal_re]; exact a3)).mpr (Or.inl rfl)
    rcases (b6 _ (by rw [Complex.ofReal_re]; exact a3)).mp e1 with h3 | h3
    · exact Complex.ofReal_injective h3
    · have := Complex.ofReal_injective h3; linarith
  · have e0 : |((l₂ β : ℂ)).re| ≤ refA ν β / 32 := by
      rw [Complex.ofReal_re, abs_of_pos a2]; exact a4
    have e1 : ((l₂ β : ℝ) : ℂ) ∉ nonEig D.linOp := (a6 _ e0).mpr (Or.inr rfl)
    rcases (b6 _ e0).mp e1 with h3 | h3
    · have := Complex.ofReal_injective h3; linarith
    · exact Complex.ofReal_injective h3

/-- Two families of frame eigenvalues agree for large `β`. -/
lemma frame_unique {ν : ℝ} {l m : ℕ → ℝ → ℝ} (h : FrameEigenvalues ν l) (h' : FrameEigenvalues ν m) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ j ∈ ({1, 2} : Finset ℕ), l j β = m j β := by
  obtain ⟨C, n, β₁, -, h1⟩ := h.eig
  obtain ⟨C', n', β₂, -, h2⟩ := h'.eig
  refine ⟨max β₁ β₂, fun β hβ j hj => ?_⟩
  obtain ⟨⟨D⟩, a1⟩ := h1 β ((le_max_left _ _).trans hβ)
  obtain ⟨-, b1⟩ := h2 β ((le_max_right _ _).trans hβ)
  obtain ⟨a2, a3, -⟩ := a1 D j hj
  obtain ⟨b2, b3, -⟩ := b1 D j hj
  have e1 : ((l j β : ℝ) : ℂ) ∉ nonEig D.linOp := (a2 _ a3.le).mpr rfl
  exact Complex.ofReal_injective ((b2 _ a3.le).mp e1)

/-- Two fast eigenvalues agree for large `β`. -/
lemma fast_unique {ν Ω₁ Ω₂ : ℝ} {l m : ℝ → ℝ} (h : FastEigenvalue ν Ω₁ l) (h' : FastEigenvalue ν Ω₂ m) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, l β = m β := by
  obtain ⟨β₁, h1⟩ := h.eig
  obtain ⟨β₂, h2⟩ := h'.eig
  refine ⟨max β₁ β₂, fun β hβ => ?_⟩
  obtain ⟨⟨D⟩, a1, a2⟩ := h1 β ((le_max_left _ _).trans hβ)
  obtain ⟨-, b1, b2⟩ := h2 β ((le_max_right _ _).trans hβ)
  have e0 : 3 * refA ν β ≤ ((l β : ℂ)).re := by rw [Complex.ofReal_re]; exact a1
  have e1 : ((l β : ℝ) : ℂ) ∉ nonEig D.linOp := ((a2 D).1 _ e0).mpr rfl
  exact Complex.ofReal_injective (((b2 D).1 _ e0).mp e1)

lemma NamedEigenvalues.eq_central {ν : ℝ} {lam : ModeIdx → ℝ → ℝ} (h : NamedEigenvalues ν lam)
    {lS lA : ℝ → ℝ} (h' : CentralEigenvalues ν lS lA) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, lam .weak β = lS β ∧ lam .amp β = lA β := central_unique h.central h'

lemma NamedEigenvalues.eq_frame {ν : ℝ} {lam : ModeIdx → ℝ → ℝ} (h : NamedEigenvalues ν lam)
    {l : ℕ → ℝ → ℝ} (h' : FrameEigenvalues ν l) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, lam .frame1 β = l 1 β ∧ lam .frame2 β = l 2 β := by
  obtain ⟨β₀, h1⟩ := frame_unique h.frame h'
  refine ⟨β₀, fun β hβ => ⟨?_, ?_⟩⟩
  · have := h1 β hβ 1 (by simp)
    rw [frameLam, ite_eq_left rfl] at this
    exact this
  · have := h1 β hβ 2 (by simp)
    rw [frameLam, ite_eq_right (by norm_num)] at this
    exact this

lemma NamedEigenvalues.eq_fast {ν : ℝ} {lam : ModeIdx → ℝ → ℝ} (h : NamedEigenvalues ν lam)
    {Ω : ℝ} {l : ℝ → ℝ} (h' : FastEigenvalue ν Ω l) : ∃ β₀ : ℝ, ∀ β ≥ β₀, lam .fast β = l β := by
  obtain ⟨Ω₁, h1⟩ := h.fast
  exact fast_unique h1 h'

set_option maxHeartbeats 1000000 in
/-- **The named eigenvalues exist** for every fixed `ν` with `1 < ν⁻¹ < 1 + ε_*`. -/
theorem named_eigenvalues_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ν ∈ Ico (1 / 2 : ℝ) 1 ∧ ∃ lam : ModeIdx → ℝ → ℝ, NamedEigenvalues ν lam := by
  obtain ⟨ε₁, hε₁, h1⟩ := central_eigenvalues_family
  obtain ⟨ε₂, hε₂, h2⟩ := frame_eigenvalues_family
  obtain ⟨ε₃, hε₃, h3⟩ := fast_eigenvalue_family
  obtain ⟨ε₄, hε₄, h4⟩ := five_modes_family
  refine ⟨min (min ε₁ ε₂) (min ε₃ ε₄), lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄), fun {ν} hL1 hL2 => ?_⟩
  have m1 : ν⁻¹ < 1 + ε₁ := lt_of_lt_of_le hL2 (by
    linarith [(min_le_left (min ε₁ ε₂) (min ε₃ ε₄)).trans (min_le_left ε₁ ε₂)])
  have m2 : ν⁻¹ < 1 + ε₂ := lt_of_lt_of_le hL2 (by
    linarith [(min_le_left (min ε₁ ε₂) (min ε₃ ε₄)).trans (min_le_right ε₁ ε₂)])
  have m3 : ν⁻¹ < 1 + ε₃ := lt_of_lt_of_le hL2 (by
    linarith [(min_le_right (min ε₁ ε₂) (min ε₃ ε₄)).trans (min_le_left ε₃ ε₄)])
  have m4 : ν⁻¹ < 1 + ε₄ := lt_of_lt_of_le hL2 (by
    linarith [(min_le_right (min ε₁ ε₂) (min ε₃ ε₄)).trans (min_le_right ε₃ ε₄)])
  obtain ⟨hν, lS, lA, hcen⟩ := h1 hL1 m1
  obtain ⟨-, lF, hfr⟩ := h2 hL1 m2
  obtain ⟨-, Ω₁, lf, hfa⟩ := h3 hL1 m3
  obtain ⟨-, Ω₂, β₀, l5, hΩ₂, -, t1, t2, t3, hall⟩ := h4 hL1 m4
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν.1, hν.2.le⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ModeIdx → ℝ → ℝ, lam = fun i => match i with
    | .weak => lS | .amp => lA | .frame1 => lF 1 | .frame2 => lF 2 | .fast => lf := ⟨_, rfl⟩
  have ew : lam .weak = lS := by rw [hlam]
  have ea : lam .amp = lA := by rw [hlam]
  have e1 : lam .frame1 = lF 1 := by rw [hlam]
  have e2 : lam .frame2 = lF 2 := by rw [hlam]
  have ef : lam .fast = lf := by rw [hlam]
  refine ⟨hν, lam, by rw [ew, ea]; exact hcen, ?_, ⟨Ω₁, by rw [ef]; exact hfa⟩, ?_⟩
  · -- the frame eigenvalues
    have e : ∀ j ∈ ({1, 2} : Finset ℕ), frameLam lam j = lF j := by
      intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · rw [frameLam, ite_eq_left h, h, e1]
      · rw [Finset.mem_singleton.mp h, frameLam, ite_eq_right (by norm_num), e2]
    refine ⟨fun j hj => by rw [e j hj]; exact hfr.asymp j hj, ?_⟩
    obtain ⟨C, n, β₁, hC, h5⟩ := hfr.eig
    refine ⟨C, n, β₁, hC, fun β hβ => ⟨(h5 β hβ).1, fun D j hj => ?_⟩⟩
    rw [e j hj]
    exact (h5 β hβ).2 D j hj
  · -- the spectrum: `l5 = lam` for large `β`
    obtain ⟨C, n, β₁, -, c1⟩ := hcen.eig
    obtain ⟨C', n', β₂, -, f1⟩ := hfr.eig
    obtain ⟨β₃, g1⟩ := hfa.eig
    obtain ⟨βa, hβa⟩ := refA_lt_refP
    have t1' := (tendsto_order.1 t1)
    have t2' := (tendsto_order.1 t2)
    obtain ⟨β₄, k1⟩ := eventually_atTop.mp (((t1'.1 (9 / 10) (by norm_num)).and
      (t1'.2 (11 / 10) (by norm_num))).and ((t2'.1 (19 / 10) (by norm_num)).and
      (t2'.2 (21 / 10) (by norm_num))))
    have t3' := (tendsto_order.1 t3).1 (Ω₂ / 2) (by linarith)
    have t4 := (pow_div_scale hνI 1)
    have t5 : ∀ᶠ β in atTop, 3 * refA ν β ≤ l5 .fast β := by
      have t6 := (tendsto_order.1 t4).2 (min (Ω₂ / 6) 1) (lt_min (by linarith) one_pos)
      filter_upwards [t3', t6, eventually_ge_atTop βa] with β q1 q2 q3
      obtain ⟨p1, p2⟩ := hβa β q3 ν hνI
      have hP0 : 0 < Dyn.refP ν β := by linarith
      rw [pow_one, div_lt_iff₀ hP0] at q2
      rw [lt_div_iff₀ (by positivity)] at q1
      have q3 := mul_le_mul_of_nonneg_right (min_le_left (Ω₂ / 6) 1) hP0.le
      have hP1 : 1 ≤ Dyn.refP ν β := by linarith
      have q4 : Dyn.refP ν β ≤ Dyn.refP ν β ^ 2 := by nlinarith
      have q5 := mul_le_mul_of_nonneg_left q4 (by linarith : 0 ≤ Ω₂ / 2)
      linarith
    obtain ⟨β₅, k2⟩ := eventually_atTop.mp t5
    refine ⟨max (max (max β₀ β₁) (max β₂ β₃)) (max (max β₄ β₅) βa), fun β hβ => ?_⟩
    simp only [ge_iff_le, max_le_iff] at hβ
    obtain ⟨⟨⟨b0, b1⟩, b2, b3⟩, ⟨b4, b5⟩, b6⟩ := hβ
    obtain ⟨hne, h5⟩ := hall β b0
    refine ⟨hne, fun D => ?_⟩
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := h5 D
    obtain ⟨⟨⟨q1, q2⟩, q3, q4⟩, q5⟩ := And.intro (k1 β b4) (k2 β b5)
    obtain ⟨p1, p2⟩ := hβa β b6 ν hνI
    have ha0 : 0 < refA ν β := by linarith
    rw [lt_div_iff₀ ha0] at q1 q3
    rw [div_lt_iff₀ ha0] at q2 q4
    -- every `l5 i β` is an eigenvalue
    have hre : ∀ i, -(refA ν β / 32) ≤ ((l5 i β : ℂ)).re := by
      intro i
      rw [Complex.ofReal_re]
      cases i
      · have := (abs_lt.mp s6).1; linarith
      all_goals linarith
    have heig : ∀ i, (l5 i β : ℂ) ∉ nonEig D.linOp := fun i => (s8 _ (hre i)).mpr ⟨i, rfl⟩
    obtain ⟨-, c2, c3, c4, c5, c6⟩ := c1 β b1
    obtain ⟨c7, -⟩ := c6 D
    obtain ⟨-, f2⟩ := f1 β b2
    obtain ⟨-, -, g2⟩ := g1 β b3
    have u1 : l5 .weak β = lS β := by
      rcases (c7 _ (by rw [Complex.ofReal_re]; exact s6.le)).mp (heig .weak) with h | h
      · exact Complex.ofReal_injective h
      · have := Complex.ofReal_injective h; linarith
    have u2 : l5 .amp β = lA β := by
      rcases (c7 _ (by rw [Complex.ofReal_re, abs_of_pos s2]; exact s7.le)).mp (heig .amp) with h | h
      · have := Complex.ofReal_injective h; linarith
      · exact Complex.ofReal_injective h
    have u3 : l5 .frame1 β = lF 1 β := by
      refine Complex.ofReal_injective (((f2 D 1 (by simp)).1 _ ?_).mp (heig .frame1))
      rw [Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq, abs_le]
      push_cast
      constructor <;> linarith
    have u4 : l5 .frame2 β = lF 2 β := by
      refine Complex.ofReal_injective (((f2 D 2 (by simp)).1 _ ?_).mp (heig .frame2))
      rw [Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq, abs_le]
      push_cast
      constructor <;> linarith
    have u5 : l5 .fast β = lf β :=
      Complex.ofReal_injective (((g2 D).1 _ (by rw [Complex.ofReal_re]; exact q5)).mp (heig .fast))
    have hl : (fun i => lam i β) = fun i => l5 i β := by
      funext i
      cases i
      · show lam .weak β = _; rw [ew, u1]
      · show lam .amp β = _; rw [ea, u2]
      · show lam .frame1 β = _; rw [e1, u3]
      · show lam .frame2 β = _; rw [e2, u4]
      · show lam .fast β = _; rw [ef, u5]
    rw [hl]
    exact ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩

variable {ν β : ℝ}

/-- `u` has a real representative. -/
def IsRealPair {a : ℝ} (ha : 0 < a) (u : H2Space a) : Prop :=
  ∀ x, 0 ≤ x → (ouRep ha u.1 x).im = 0 ∧ (ouRep ha u.2 x).im = 0

lemma isRealPair_of_star {a : ℝ} (ha : 0 < a) {u : H2Space a}
    (hu : u ∈ (ouDomain ha).prod (ouDomain ha)) (hs : star u = u) : IsRealPair ha u := by
  intro x hx
  have h1 := ouRep_star ha (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp hu).1⟩) hx
  have h2 := ouRep_star ha (mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp hu).2⟩) hx
  have e1 : star u.1 = u.1 := congrArg Prod.fst hs
  have e2 : star u.2 = u.2 := congrArg Prod.snd hs
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨Complex.conj_eq_iff_im.mp h1.symm, Complex.conj_eq_iff_im.mp h2.symm⟩

lemma ouRep_smul_dom {a : ℝ} (ha : 0 < a) (c : ℂ) (u : (ouDomain ha).prod (ouDomain ha)) {x : ℝ}
    (hx : 0 ≤ x) :
    ouRep ha (c • (u : H2Space a)).1 x = c * ouRep ha (u : H2Space a).1 x ∧
      ouRep ha (c • (u : H2Space a)).2 x = c * ouRep ha (u : H2Space a).2 x := by
  have h1 := (Submodule.mem_prod.mp u.2)
  have h2 := (Submodule.mem_prod.mp (c • u).2)
  exact ⟨ouRep_smul_of_mem ha c (mem_formDomain_of_ouDomain ha ⟨_, h1.1⟩)
      (mem_formDomain_of_ouDomain ha ⟨_, h2.1⟩) hx,
    ouRep_smul_of_mem ha c (mem_formDomain_of_ouDomain ha ⟨_, h1.2⟩)
      (mem_formDomain_of_ouDomain ha ⟨_, h2.2⟩) hx⟩

/-- A real multiple of a real pair is real. -/
lemma IsRealPair.smul {a : ℝ} {ha : 0 < a} {u : (ouDomain ha).prod (ouDomain ha)}
    (h : IsRealPair ha (u : H2Space a)) (t : ℝ) : IsRealPair ha ((t : ℂ) • (u : H2Space a)) := by
  intro x hx
  obtain ⟨e1, e2⟩ := ouRep_smul_dom ha (t : ℂ) u hx
  rw [e1, e2, Complex.im_ofReal_mul, Complex.im_ofReal_mul, (h x hx).1, (h x hx).2, mul_zero]
  exact ⟨rfl, rfl⟩

/-- **A real unit eigenvector** for every real eigenvalue of `𝓛_β`. -/
lemma exists_real_eigen (D : ProfileCoupledData ν β (refA ν β)) {l : ℝ}
    (hl : (l : ℂ) ∉ nonEig D.linOp) :
    ∃ w : (ouDomain D.ha).prod (ouDomain D.ha), D.linOp w = (l : ℂ) • (w : H2Space (refA ν β)) ∧
      ‖(w : H2Space (refA ν β))‖ = 1 ∧ IsRealPair D.ha (w : H2Space (refA ν β)) := by
  simp only [nonEig, mem_ofPred_eq, not_forall] at hl
  obtain ⟨u, hu, hu0⟩ := hl
  obtain ⟨w, h1, h2, h3⟩ := CentralSp.exists_real_unit_eigen D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
    (D.prof.Cm (ν := ν) (by linarith [D.hν1])) (D.prof.Rm (ν := ν) (by linarith [D.hν1])) u hu0 hu
  exact ⟨w, h3, h1, isRealPair_of_star D.ha w.2 h2⟩

set_option maxHeartbeats 1000000 in
/-- **The five-mode package at one profile.** If the spectrum of `𝓛_β` in `Re z ≥ −a/32` consists of the
five simple eigenvalues `l_i`, the amplitude eigenvector has `u(0) ≠ 0` and the frame eigenvectors have a
nonzero pin, then there is a `FiveModeData` with these eigenvalues. -/
theorem fiveModeData_of (D : ProfileCoupledData ν β (refA ν β)) {l : ModeIdx → ℝ}
    (hS : SpectrumAt D l) {ω : ℝ → ℝ} (hω : IsPinWeight ω) (hP : 0 < Dyn.refP ν β)
    (hF : refColAt ν β (refA ν β) ∈ (ouDomain D.ha).prod (ouDomain D.ha))
    (hA : ∀ φ : (ouDomain D.ha).prod (ouDomain D.ha),
      D.linOp φ = (l .amp : ℂ) • (φ : H2Space (refA ν β)) → (φ : H2Space (refA ν β)) ≠ 0 →
      ouRep D.ha (φ : H2Space (refA ν β)).1 0 ≠ 0)
    (hc : ∀ i : ModeIdx, i = .frame1 ∨ i = .frame2 → ∀ φ : (ouDomain D.ha).prod (ouDomain D.ha),
      D.linOp φ = (l i : ℂ) • (φ : H2Space (refA ν β)) → (φ : H2Space (refA ν β)) ≠ 0 →
      R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (φ : H2Space (refA ν β)) ≠ 0) :
    ∃ S : FiveModeData ν β (refA ν β) ω D, (∀ i, S.eig i = l i) ∧ S.centralRad = refA ν β / 32 := by
  have ha0 : 0 < refA ν β := D.ha
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, hspec, hcirc⟩ := hS
  obtain ⟨w1, w2⟩ := abs_lt.mp s6
  -- the eigenvalues
  have hre : ∀ i, -(refA ν β / 32) < l i := by
    intro i; cases i <;> linarith
  have heig : ∀ i, (l i : ℂ) ∉ nonEig D.linOp := fun i =>
    (hspec _ (by rw [Complex.ofReal_re]; exact (hre i).le)).mpr ⟨i, rfl⟩
  -- the radius
  obtain ⟨g, hg⟩ : ∃ g, g = min (min (l .amp - l .weak) (l .frame1 - l .amp))
    (min (min (l .frame2 - l .frame1) (l .fast - l .frame2)) (refA ν β / 32 + l .weak)) := ⟨_, rfl⟩
  have g1 : g ≤ l .amp - l .weak := by rw [hg]; exact (min_le_left _ _).trans (min_le_left _ _)
  have g2 : g ≤ l .frame1 - l .amp := by rw [hg]; exact (min_le_left _ _).trans (min_le_right _ _)
  have g3 : g ≤ l .frame2 - l .frame1 := by
    rw [hg]; exact ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have g4 : g ≤ l .fast - l .frame2 := by
    rw [hg]; exact ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have g5 : g ≤ refA ν β / 32 + l .weak := by
    rw [hg]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hg0 : 0 < g := by
    rw [hg]
    exact lt_min (lt_min (by linarith) (by linarith))
      (lt_min (lt_min (by linarith) (by linarith)) (by linarith))
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = g / 3 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hgap : ∀ i j, i ≠ j → g ≤ |l i - l j| := by
    intro i j hij
    cases i <;> cases j <;> first
      | exact absurd rfl hij
      | exact le_trans (by linarith) (le_abs_self _)
      | exact le_trans (by linarith) (neg_le_abs _)
  have hdist : ∀ i j, dist (l i : ℂ) (l j : ℂ) = |l i - l j| := by
    intro i j
    rw [Complex.dist_of_im_eq (by simp), Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq]
  have hinj : ∀ i j, (l i : ℂ) = (l j : ℂ) → i = j := by
    intro i j h
    by_contra hij
    have h1 := hgap i j hij
    rw [← hdist, h, dist_self] at h1
    linarith
  -- points near an eigenvalue
  have hnear : ∀ i (z : ℂ), dist z (l i : ℂ) ≤ δ → z ∉ nonEig D.linOp → z = (l i : ℂ) := by
    intro i z hz hz'
    have h1 : l i - δ ≤ z.re := by
      have h3 : ‖z - (l i : ℂ)‖ ≤ δ := by rw [← dist_eq_norm]; exact hz
      have h2 := (Complex.abs_re_le_norm (z - (l i : ℂ))).trans h3
      rw [Complex.sub_re, Complex.ofReal_re] at h2
      linarith [(abs_le.mp h2).1]
    have h2 : -(refA ν β / 32) ≤ z.re := by
      have : l .weak ≤ l i := by cases i <;> linarith
      linarith
    obtain ⟨j, hj⟩ := (hspec z h2).mp hz'
    by_contra hne
    have hij : j ≠ i := fun h => hne (by rw [hj, h])
    have h3 := hgap j i hij
    rw [← hdist, ← hj] at h3
    linarith
  have hsph : ∀ i, sphere (l i : ℂ) δ ⊆ nonEig D.linOp := by
    intro i z hz
    by_contra hz'
    have h1 := hnear i z (mem_sphere.mp hz).le hz'
    rw [h1, mem_sphere, dist_self] at hz
    linarith
  -- the eigenvectors
  have hreal : ∀ i, ∃ w : (ouDomain D.ha).prod (ouDomain D.ha),
      D.linOp w = (l i : ℂ) • (w : H2Space (refA ν β)) ∧ (w : H2Space (refA ν β)) ≠ 0 ∧
      IsRealPair D.ha (w : H2Space (refA ν β)) ∧
      (i = .weak ∨ i = .fast → ‖(w : H2Space (refA ν β))‖ = 1) ∧
      (i = .amp → (ouRep D.ha (w : H2Space (refA ν β)).1 0).re = 1) ∧
      (i = .frame1 ∨ i = .frame2 →
        (R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (w : H2Space (refA ν β))).re = 1) := by
    intro i
    obtain ⟨w, hw, hw1, hwr⟩ := exists_real_eigen D (heig i)
    have hw0 : (w : H2Space (refA ν β)) ≠ 0 := norm_pos_iff.mp (by rw [hw1]; exact one_pos)
    have hsm : ∀ t : ℝ, t ≠ 0 →
        D.linOp ((t : ℂ) • w) = (l i : ℂ) • (((t : ℂ) • w :
          (ouDomain D.ha).prod (ouDomain D.ha)) : H2Space (refA ν β)) ∧
        (((t : ℂ) • w : (ouDomain D.ha).prod (ouDomain D.ha)) : H2Space (refA ν β)) ≠ 0 ∧
        IsRealPair D.ha (((t : ℂ) • w : (ouDomain D.ha).prod (ouDomain D.ha)) : H2Space (refA ν β)) := by
      intro t ht
      refine ⟨by rw [map_smul, hw, Submodule.coe_smul, smul_comm], ?_, hwr.smul t⟩
      rw [Submodule.coe_smul]
      exact smul_ne_zero (Complex.ofReal_ne_zero.mpr ht) hw0
    by_cases h1 : i = .amp
    · have h2 := hA w (by rw [← h1]; exact hw) hw0
      have h3 := (hwr 0 le_rfl).1
      obtain ⟨t, ht⟩ : ∃ t, t = (ouRep D.ha (w : H2Space (refA ν β)).1 0).re := ⟨_, rfl⟩
      have ht' : ouRep D.ha (w : H2Space (refA ν β)).1 0 = (t : ℂ) := by
        apply Complex.ext
        · rw [Complex.ofReal_re, ht]
        · rw [Complex.ofReal_im]; exact h3
      have ht0 : t ≠ 0 := by
        intro h; rw [h, Complex.ofReal_zero] at ht'; exact h2 ht'
      obtain ⟨q1, q2, q3⟩ := hsm t⁻¹ (inv_ne_zero ht0)
      refine ⟨_, q1, q2, q3, fun h => ?_, fun _ => ?_, fun h => ?_⟩
      · rcases h with h | h <;> (rw [h1] at h; cases h)
      · rw [Submodule.coe_smul, (ouRep_smul_dom D.ha _ w le_rfl).1, ht', ← Complex.ofReal_mul,
          Complex.ofReal_re, inv_mul_cancel₀ ht0]
      · rcases h with h | h <;> (rw [h1] at h; cases h)
    · by_cases h2 : i = .frame1 ∨ i = .frame2
      · have h3 := hc i h2 w hw hw0
        have h4 := pinX_real D.ha ω (Dyn.refP ν β) (profW' ν β) (w : H2Space (refA ν β))
          (fun x hx => (hwr x hx).2)
        obtain ⟨t, ht⟩ : ∃ t, t = (R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β)
          (w : H2Space (refA ν β))).re := ⟨_, rfl⟩
        rw [← ht] at h4
        have ht0 : t ≠ 0 := by
          intro h; rw [h, Complex.ofReal_zero] at h4; exact h3 h4
        obtain ⟨q1, q2, q3⟩ := hsm t⁻¹ (inv_ne_zero ht0)
        refine ⟨_, q1, q2, q3, fun h => ?_, fun h => absurd h h1, fun _ => ?_⟩
        · rcases h with h | h <;> rcases h2 with h2 | h2 <;> (rw [h2] at h; cases h)
        · have hfw : (w : H2Space (refA ν β)).2 ∈ formDomain D.ha :=
            mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp w.2).2⟩
          have hfw' : (((t⁻¹ : ℝ) : ℂ) • (w : H2Space (refA ν β))).2 ∈ formDomain D.ha :=
            mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp
              ((((t⁻¹ : ℝ) : ℂ) • w : (ouDomain D.ha).prod (ouDomain D.ha))).2).2⟩
          rw [Submodule.coe_smul, R10.pinX_eq_pinCLM (ha := D.ha) (w' := profW' ν β) hP hω.1.continuous
            hω.2.1 hfw', map_smul, ← R10.pinX_eq_pinCLM (ha := D.ha) (w' := profW' ν β) hP
            hω.1.continuous hω.2.1 hfw, h4, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
            inv_mul_cancel₀ ht0]
      · exact ⟨w, hw, hw0, hwr, fun _ => hw1, fun h => absurd h h1, fun h => absurd h h2⟩
  choose φ hφe hφ0 hφr hφn hφA hφF using hreal
  -- the rows
  have hrow : ∀ i, ∃ ψ : H2Space (refA ν β) →L[ℂ] ℂ, ψ (φ i : H2Space (refA ν β)) = 1 ∧
      (∀ u : (ouDomain D.ha).prod (ouDomain D.ha),
        ψ (D.linOp u) = (l i : ℂ) * ψ (u : H2Space (refA ν β))) ∧
      ∀ u : (ouDomain D.ha).prod (ouDomain D.ha), D.linOp u = (l i : ℂ) • (u : H2Space (refA ν β)) →
        ∃ t : ℂ, (u : H2Space (refA ν β)) = t • (φ i : H2Space (refA ν β)) := by
    intro i
    obtain ⟨c, r, hr, hSc, hd, hrank⟩ := hcirc i
    obtain ⟨ψ, h1, h2, -, h4, -⟩ := FimiSpec.exists_row_of_rank_one D.hres D.hres_open D.hres_diff D.hres_cpt
      hr hSc hd hrank (hφ0 i) (hφe i)
    exact ⟨ψ, h1, h2, fun u hu => ⟨ψ u, h4 u hu⟩⟩
  choose ψ hψ1 hψ2 hψ3 using hrow
  -- the Riesz projections
  have hriesz : ∀ i U, rieszP D.res (l i : ℂ) δ U = ψ i U • (φ i : H2Space (refA ν β)) := by
    intro i U
    refine rieszP_eq_of_simple D.hres D.hres_open D.hres_diff D.hres_cpt hδ0 (hsph i)
      (by rw [dist_self]; exact hδ0) (fun u μ hu0 hu hμ => hnear i μ hμ.le fun h => hu0 (h u hu))
      (hφe i) (hψ3 i) (hψ2 i) (hψ1 i) U
  -- the central circle
  have hcS : sphere (0 : ℂ) (refA ν β / 32) ⊆ nonEig D.linOp := by
    intro z hz
    by_contra hz'
    rw [mem_sphere_zero_iff_norm] at hz
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz.le)).1
    obtain ⟨i, hi⟩ := (hspec z h1).mp hz'
    rw [hi, Complex.norm_real, Real.norm_eq_abs] at hz
    cases i
    · linarith
    · rw [abs_of_pos s2] at hz; linarith
    · rw [abs_of_pos (by linarith : (0 : ℝ) < l .frame1)] at hz; linarith
    · rw [abs_of_pos (by linarith : (0 : ℝ) < l .frame2)] at hz; linarith
    · rw [abs_of_pos (by linarith : (0 : ℝ) < l .fast)] at hz; linarith
  have hcent : ∀ U, rieszP D.res 0 (refA ν β / 32) U =
      ∑ i ∈ centralModes, ψ i U • (φ i : H2Space (refA ν β)) := by
    intro U
    refine rieszP_eq_sum_of_simple D.hres D.hres_open D.hres_diff D.hres_cpt (by linarith) hcS
      centralModes (lam := fun i => (l i : ℂ)) (fun i _ j _ h => hinj i j h) ?_ ?_ (fun i _ => hφe i)
      (fun i _ => hψ3 i) (fun i _ => hψ2 i) (fun i _ => hψ1 i) U
    · intro i hi
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      rcases Finset.mem_insert.mp hi with h | h
      · rw [h]; exact s6
      · rw [Finset.mem_singleton.mp h, abs_of_pos s2]; exact s7
    · intro u μ hu0 hu hμ
      rw [dist_zero_right] at hμ
      have h1 := (abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm μ) hμ))
      obtain ⟨i, hi⟩ := (hspec μ h1.1.le).mp fun h => hu0 (h u hu)
      refine ⟨i, ?_, hi⟩
      rw [hi, Complex.ofReal_re] at h1
      cases i
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      all_goals (exfalso; linarith)
  -- the augmented operator
  obtain ⟨RB, ωB, θB, MB, hsec, -⟩ := augmented_isSectorial_nonEig D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
    (D.prof.Cm (ν := ν) (by linarith [D.hν1])) (D.prof.Rm (ν := ν) (by linarith [D.hν1]))
    D.hres_open D.hres D.hres_cpt 0 (refA ν β / 32) (refA ν β : ℂ)
    (R10.pinCLM (refA ν β) ω (Dyn.refP ν β) (profW' ν β) hP hω.1.continuous hω.2.1)
    ⟨refColAt ν β (refA ν β), hF⟩ (Dyn.refP ν β : ℂ)
  refine ⟨⟨hP, hω, hF, {
    eig := l
    rad := fun _ => δ
    hrad_pos := fun _ => hδ0
    hcirc := hsph
    hdisj := fun i j hij => by have := hgap i j hij; linarith
    centralRad := refA ν β / 32
    hcentralRad_pos := by linarith
    hcentralCirc := hcS
    hcentral_in := ?_
    hcentral_out := ?_
    hcentral_split := ?_
    hspec_only := fun u z hu0 hu hz => (hspec z hz).mp fun h => hu0 (h u hu)
    phi := φ
    hphi_eig := hφe
    psi := ψ
    hpsi_riesz := hriesz
    hbiorth := ?_
    hnorm_weak := hφn _ (Or.inl rfl)
    hnorm_amp := hφA _ rfl
    hnorm_frame1 := hφF _ (Or.inl rfl)
    hnorm_frame2 := hφF _ (Or.inr rfl)
    hnorm_fast := hφn _ (Or.inr rfl)
    hphi_real := fun i => hφr i
    heig_weak_neg := s1
    heig_pos := ?_
    resB := RB
    ωB := ωB
    θB := θB
    MB := MB
    hresB := hsec }⟩, fun i => rfl, rfl⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with h | h
    · rw [h]; exact s6
    · rw [Finset.mem_singleton.mp h, abs_of_pos s2]; exact s7
  · intro i hi
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    cases i
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    all_goals linarith
  · refine ContinuousLinearMap.ext fun U => ?_
    rw [add_apply, hriesz, hriesz, hcent]
    exact Finset.sum_pair (by decide)
  · intro i j
    by_cases hij : i = j
    · rw [ite_eq_left hij, hij]; exact hψ1 j
    · rw [ite_eq_right hij]
      exact row_column_eq_zero (hψ2 i) (hφe j) fun h => hij (hinj i j h)
  · intro i hi
    cases i
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    all_goals linarith

set_option maxHeartbeats 1000000 in
/-- **The constructed family carries the five-mode package**: for the named eigenvalues, every pin weight
and all large `β`, every realization of `𝓛_β` has a `FiveModeData` whose eigenvalues are the named ones. -/
theorem exists_fiveModeData {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {lam : ModeIdx → ℝ → ℝ}
    (h : NamedEigenvalues ν lam)
    (hc : ∀ {ω : ℝ → ℝ}, IsPinWeight ω → ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
      ∀ i : ModeIdx, i = .frame1 ∨ i = .frame2 → ∀ φ : (ouDomain D.ha).prod (ouDomain D.ha),
        D.linOp φ = (lam i β : ℂ) • (φ : H2Space (refA ν β)) → (φ : H2Space (refA ν β)) ≠ 0 →
        R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (φ : H2Space (refA ν β)) ≠ 0)
    {ω : ℝ → ℝ} (hω : IsPinWeight ω) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, Nonempty (ProfileCoupledData ν β (refA ν β)) ∧
      ∀ D : ProfileCoupledData ν β (refA ν β),
        ∃ S : FiveModeData ν β (refA ν β) ω D, (∀ i, S.eig i = lam i β) ∧
          S.centralRad = refA ν β / 32 := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β₁, h1⟩ := h.five
  obtain ⟨β₂, h2⟩ := central_columns_exist hν1 hν2 h.central
  obtain ⟨β₃, h3⟩ := hc hω
  obtain ⟨β₄, h4⟩ := refColAt_facts hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨β₅, h5⟩ := refA_lt_refP
  refine ⟨max (max β₁ β₂) (max β₃ (max β₄ β₅)), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hβ
  obtain ⟨hne, hS⟩ := h1 β b1
  refine ⟨hne, fun D => ?_⟩
  obtain ⟨p1, p2⟩ := h5 β b5 ν hνI
  refine fiveModeData_of D (hS D) hω (by linarith) (h4 β b4 ν hνI D.ha).1 ?_ (h3 β b3 D)
  -- the amplitude eigenvector does not vanish at the origin
  intro φ hφ hφ0 h0
  obtain ⟨-, φ₀, t1, t2⟩ := h2 β b2 D
  have hφ₀ : (φ₀ : H2Space (refA ν β)) ≠ 0 := by
    intro h6
    rw [h6, Prod.fst_zero, CentralSp.ouRep_zero D.ha le_rfl] at t2
    exact zero_ne_one t2
  obtain ⟨c, r, hr, hSc, hd, hrank⟩ := (hS D).circ .amp
  obtain ⟨ψ, -, -, -, h7, -⟩ := FimiSpec.exists_row_of_rank_one D.hres D.hres_open D.hres_diff
    D.hres_cpt hr hSc hd hrank hφ₀ t1
  have h8 := h7 φ hφ
  have h9 := (ouRep_smul_dom D.ha (ψ (φ : H2Space (refA ν β))) φ₀ (le_refl (0 : ℝ))).1
  rw [← h8, h0, t2, mul_one] at h9
  rw [← h9, zero_smul] at h8
  exact hφ0 h8

/-- **The frame eigenvectors have a nonzero pin** (Theorem `uc8:pinned`), for the named eigenvalues. -/
theorem frame_pin_ne_zero : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
    ∀ {lam : ModeIdx → ℝ → ℝ}, NamedEigenvalues ν lam → ∀ {ω : ℝ → ℝ}, IsPinWeight ω →
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β),
      ∀ i : ModeIdx, i = .frame1 ∨ i = .frame2 → ∀ φ : (ouDomain D.ha).prod (ouDomain D.ha),
        D.linOp φ = (lam i β : ℂ) • (φ : H2Space (refA ν β)) → (φ : H2Space (refA ν β)) ≠ 0 →
        R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (φ : H2Space (refA ν β)) ≠ 0 := by
  obtain ⟨ε₁, hε₁, h1⟩ := uc8_pinned_family
  refine ⟨ε₁, hε₁, fun {ν} hL1 hL2 {lam} h {ω} hω => ?_⟩
  obtain ⟨l, hl, h2⟩ := h1 hL1 hL2
  obtain ⟨K₀, h3⟩ := h2 hω (PosPoly.const 1 one_pos) 0 1 0 le_rfl le_rfl le_rfl
  obtain ⟨C, n, -, β₁, h4⟩ := h3 K₀ le_rfl
  obtain ⟨β₂, h5⟩ := h.eq_frame hl
  refine ⟨max β₁ β₂, fun β hβ D i hi φ hφ hφ0 => ?_⟩
  obtain ⟨e1, e2⟩ := h5 β ((le_max_right _ _).trans hβ)
  have h6 := h4 β ((le_max_left _ _).trans hβ) D
  rcases hi with h7 | h7
  · rw [h7, e1] at hφ
    exact ((h6 1 (by simp)).2 φ hφ hφ0 _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl).1
  · rw [h7, e2] at hφ
    exact ((h6 2 (by simp)).2 φ hφ hφ0 _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl).1

/-- A profile family of the constructed family whose eigenvalues are the named ones and whose central
circle is `|z| = a/32`. -/
structure IsNamed {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν ω βmin)
    (lam : ModeIdx → ℝ → ℝ) : Prop where
  named : NamedEigenvalues ν lam
  eig_eq : ∀ β (hβ : βmin ≤ β) i, (PF.five β hβ).eig i = lam i β
  rad_eq : ∀ β (hβ : βmin ≤ β), (PF.five β hβ).centralRad = refA ν β / 32

/-- **The constructed family is a profile family**: for every fixed `ν` with `1 < ν⁻¹ < 1 + ε_*` there are
named eigenvalues `λ_i(β)` such that for every pin weight there is a `ProfileFamily` with these
eigenvalues. -/
theorem exists_profileFamily :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ν ∈ Ico (1 / 2 : ℝ) 1 ∧ ∃ lam : ModeIdx → ℝ → ℝ, NamedEigenvalues ν lam ∧
        ∀ {ω : ℝ → ℝ}, IsPinWeight ω → ∃ (βmin : ℝ) (PF : ProfileFamily ν ω βmin), IsNamed PF lam := by
  obtain ⟨ε₁, hε₁, h1⟩ := named_eigenvalues_family
  obtain ⟨ε₂, hε₂, h2⟩ := frame_pin_ne_zero
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {ν} hL1 hL2 => ?_⟩
  have m1 : ν⁻¹ < 1 + ε₁ := lt_of_lt_of_le hL2 (by linarith [min_le_left ε₁ ε₂])
  have m2 : ν⁻¹ < 1 + ε₂ := lt_of_lt_of_le hL2 (by linarith [min_le_right ε₁ ε₂])
  obtain ⟨hν, lam, hlam⟩ := h1 hL1 m1
  refine ⟨hν, lam, hlam, fun {ω} hω => ?_⟩
  obtain ⟨β₀, h3⟩ := exists_fiveModeData hν.1 hν.2 hlam (fun hω' => h2 hL1 m2 hlam hω') hω
  have h4 : ∀ β, max β₀ 2 ≤ β → ∃ S : (Σ D : ProfileCoupledData ν β (refA ν β),
      FiveModeData ν β (refA ν β) ω D), (∀ i, S.2.eig i = lam i β) ∧
        S.2.centralRad = refA ν β / 32 := by
    intro β hβ
    obtain ⟨⟨D⟩, h5⟩ := h3 β ((le_max_left _ _).trans hβ)
    obtain ⟨S, hS⟩ := h5 D
    exact ⟨⟨D, S⟩, hS⟩
  choose S hS using h4
  exact ⟨max β₀ 2, ⟨lt_of_lt_of_le one_lt_two (le_max_right _ _), hν.1, hν.2, hω, S⟩,
    hlam, fun β hβ i => (hS β hβ).1 i, fun β hβ => (hS β hβ).2⟩

end ThermoBlowup.Modes
