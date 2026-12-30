/-
Copyright (c) 2026. All rights reserved.

# Lemma `rc9:reg`(c): the eigenvalues and Riesz projections of the named family are `C¹`

* `ordered_match`: five ordered numbers in five disjoint ordered intervals, at most one value per
  interval, are matched in order;
* **`IsNamed.local_spectrum`**: near every large `β₀` the eigenvalue `λ_i(β)` is the only spectrum of `𝓛_β` in
  a disc about `λ_i(β₀)`, on its own space and on the fixed space, and `λ_i` is `C¹`;
* `SameFn`: two fields of different Gaussian spaces are the same function;
* **`IsNamed.local_projections`**: the Riesz projections extend to `C¹` maps into `ℬ(𝓗₀, 𝒟₀)` that agree with
  the projections of `𝓛_β` on `X²_β` on the common functions.
-/
import ThermoBlowup.RegColumns

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Reg

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol

/-! ### Matching of ordered eigenvalues -/

/-- The position of a mode in the order `λ_s < λ_amp < λ_1 < λ_2 < λ_f`. -/
def modeRank : ModeIdx → ℕ
  | .weak => 0
  | .amp => 1
  | .frame1 => 2
  | .frame2 => 3
  | .fast => 4

lemma modeRank_inj {i j : ModeIdx} (h : modeRank i = modeRank j) : i = j := by
  cases i <;> cases j <;> simp [modeRank] at h ⊢

lemma modeRank_le (i : ModeIdx) : modeRank i ≤ 4 := by cases i <;> simp [modeRank]

/-- `λ_s < λ_amp < λ_1 < λ_2 < λ_f`. -/
def Increasing (l : ModeIdx → ℝ) : Prop :=
  l .weak < l .amp ∧ l .amp < l .frame1 ∧ l .frame1 < l .frame2 ∧ l .frame2 < l .fast

lemma Increasing.lt_of_rank {l : ModeIdx → ℝ} (h : Increasing l) {i j : ModeIdx}
    (hij : modeRank i < modeRank j) : l i < l j := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases i <;> cases j <;> simp [modeRank] at hij <;> linarith

lemma Increasing.rank_of_lt {l : ModeIdx → ℝ} (h : Increasing l) {i j : ModeIdx} (hij : l i < l j) :
    modeRank i < modeRank j := by
  by_contra hc
  rcases (not_lt.mp hc).lt_or_eq with h1 | h1
  · exact absurd (h.lt_of_rank h1) (not_lt.mpr hij.le)
  · rw [modeRank_inj h1] at hij; exact lt_irrefl _ hij

lemma Increasing.injective {l : ModeIdx → ℝ} (h : Increasing l) {i j : ModeIdx} (hij : l i = l j) :
    i = j := by
  rcases lt_trichotomy (modeRank i) (modeRank j) with h1 | h1 | h1
  · exact absurd hij (h.lt_of_rank h1).ne
  · exact modeRank_inj h1
  · exact absurd hij (h.lt_of_rank h1).ne'

/-- **Ordered matching**: five increasing numbers, each within `r` of one of five increasing centres that
are more than `2r` apart, at most one value near each centre: then the `k`-th number is near the `k`-th
centre. -/
theorem ordered_match {l l₀ : ModeIdx → ℝ} (h : Increasing l) (h₀ : Increasing l₀) {r : ℝ}
    (hr : ∀ i j, i ≠ j → 2 * r < |l₀ i - l₀ j|) (hcov : ∀ k, ∃ i, |l k - l₀ i| < r)
    (huniq : ∀ k k' i, |l k - l₀ i| < r → |l k' - l₀ i| < r → l k = l k') (k : ModeIdx) :
    |l k - l₀ k| < r := by
  choose σ hσ using hcov
  have mono : ∀ {i j : ModeIdx}, modeRank i < modeRank j → modeRank (σ i) < modeRank (σ j) := by
    intro i j hij
    have h1 := h.lt_of_rank hij
    have hne : σ i ≠ σ j := by
      intro he
      have h2 := hσ j
      rw [← he] at h2
      exact h1.ne (huniq i j _ (hσ i) h2)
    have h3 := hr _ _ hne
    have h4 := abs_lt.mp (hσ i)
    have h5 := abs_lt.mp (hσ j)
    refine h₀.rank_of_lt ?_
    by_contra hc
    rw [not_lt] at hc
    rw [abs_of_nonneg (sub_nonneg.mpr hc)] at h3
    linarith [h4.1, h4.2, h5.1, h5.2]
  have m1 := mono (i := .weak) (j := .amp) (by simp [modeRank])
  have m2 := mono (i := .amp) (j := .frame1) (by simp [modeRank])
  have m3 := mono (i := .frame1) (j := .frame2) (by simp [modeRank])
  have m4 := mono (i := .frame2) (j := .fast) (by simp [modeRank])
  have m5 := modeRank_le (σ .fast)
  have hk : σ k = k := by
    apply modeRank_inj
    cases k
    · show modeRank (σ .weak) = 0; omega
    · show modeRank (σ .amp) = 1; omega
    · show modeRank (σ .frame1) = 2; omega
    · show modeRank (σ .frame2) = 3; omega
    · show modeRank (σ .fast) = 4; omega
  have := hσ k
  rwa [hk] at this

lemma SpectrumAt.increasing {ν β : ℝ} {D : ProfileCoupledData ν β (refA ν β)} {l : ModeIdx → ℝ}
    (h : SpectrumAt D l) : Increasing l :=
  ⟨h.weak_neg.trans h.amp_pos, h.amp_lt.trans h.frame1_gt, h.frame12, h.frame2_fast⟩

/-! ### The spectrum near a base parameter -/

section Family

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- Bounds for the named eigenvalues: `−1 ≤ λ_i(β) ≤ MP(β)²` for large `β`. -/
lemma eig_bounds (h : NamedEigenvalues ν lam) (hν : ν ∈ Ico (1 / 2 : ℝ) 1) :
    ∃ (M β₁ : ℝ), 0 < M ∧ ∀ β ≥ β₁, 50000 ≤ refA ν β ∧ 0 < Dyn.refP ν β ∧ ∀ i,
      -1 ≤ lam i β ∧ lam i β ≤ M * Dyn.refP ν β ^ 2 := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν.1, hν.2.le⟩
  have h1ν : 0 < 1 - ν := by linarith [hν.2]
  obtain ⟨Ω₁, hf⟩ := h.fast
  obtain ⟨β₁, h1⟩ := h.five
  obtain ⟨β₂, h2⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  have e1 : ∀ᶠ β in atTop, lam .fast β / Dyn.refP ν β ^ 2 < Ω₁ + 1 :=
    hf.asymp.eventually (gt_mem_nhds (by linarith))
  -- the weak eigenvalue tends to zero
  have e2 : Tendsto (fun β => lam .weak β * ((1 - ν) * Dyn.refP ν β / refA ν β ^ 4) *
      (refA ν β ^ 4 / Dyn.refP ν β * (1 - ν)⁻¹)) atTop (𝓝 (-1 * (0 * (1 - ν)⁻¹))) :=
    h.central.asympS.mul ((pow_div_scale hνI 4).mul_const _)
  rw [zero_mul, mul_zero] at e2
  have e3 := e2.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))
  obtain ⟨β₃, h3⟩ := eventually_atTop.mp ((e1.and e3).and
    ((eventually_ge_atTop β₁).and (eventually_ge_atTop β₂)))
  refine ⟨Ω₁ + 1, β₃, by linarith [hf.pos], fun β hβ => ?_⟩
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := h3 β hβ
  have F := h2 β g4 ν hνI
  have ha : 50000 ≤ refA ν β := F.ha
  have ha0 : 0 < refA ν β := by linarith
  have hP : 0 < Dyn.refP ν β := Pstar_pos ha0
  obtain ⟨⟨D⟩, hD⟩ := h1 β g3
  have hI := SpectrumAt.increasing (hD D)
  have w1 : -1 ≤ lam .weak β := by
    have e : lam .weak β * ((1 - ν) * Dyn.refP ν β / refA ν β ^ 4) *
        (refA ν β ^ 4 / Dyn.refP ν β * (1 - ν)⁻¹) = lam .weak β := by
      field_simp
    rw [e] at g2; exact g2.le
  have w2 : lam .fast β ≤ (Ω₁ + 1) * Dyn.refP ν β ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at g1; exact g1.le
  obtain ⟨i1, i2, i3, i4⟩ := hI
  refine ⟨ha, hP, fun i => ?_⟩
  cases i <;> constructor <;> dsimp only at i1 i2 i3 i4 <;> linarith

/-- A radius that is below the five radii and `1`. -/
lemma exists_radius {f : ModeIdx → ℝ} (hf : ∀ i, 0 < f i) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ i, r ≤ f i := by
  refine ⟨min 1 (min (min (f .weak) (f .amp)) (min (f .frame1) (min (f .frame2) (f .fast)))),
    lt_min one_pos (lt_min (lt_min (hf _) (hf _)) (lt_min (hf _) (lt_min (hf _) (hf _)))),
    min_le_left _ _, fun i => ?_⟩
  refine (min_le_right _ _).trans ?_
  cases i
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

lemma dist_ofReal' (x y : ℝ) : dist (x : ℂ) (y : ℂ) = |x - y| := by
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

set_option maxHeartbeats 2000000 in
/-- **The spectrum near a base parameter** (Lemma `rc9:reg`(c), identification): for every large `β₀`
there is a radius `r` such that for `β` near `β₀` the disc of radius `r` about `λ_i(β₀)` contains exactly the
eigenvalue `λ_i(β)` of `𝓛_β` on `X²_β`, its circle lies in the resolvent sets of `𝓛_β` on `X²_β` and on
`𝓗₀ = X²_{β₀}`, and `λ_i` is `C¹` at `β₀`. -/
theorem _root_.ThermoBlowup.Modes.IsNamed.local_spectrum (h : IsNamed PF lam) :
    ∃ β₁ : ℝ, ∀ β₀ (h₀ : βmin ≤ β₀), β₁ < β₀ → ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      (∀ i, r ≤ (PF.five β₀ h₀).rad i) ∧
      (∀ i, sphere (lam i β₀ : ℂ) r ⊆ nonEig (PF.coupled β₀ h₀).linOp) ∧
      (∀ i, ContDiffAt ℝ 1 (lam i) β₀) ∧
      ∃ (z₀ : ℂ) (hz₀ : z₀ ∈ nonEig (PF.coupled β₀ h₀).linOp)
        (K Kd : ℝ → H2Space (refA ν β₀) →L[ℂ] H2Space (refA ν β₀)),
        (∀ β g, K β g = fixedOp (PF.coupled β₀ h₀) β
            ⟨(PF.coupled β₀ h₀).res z₀ g, (PF.coupled β₀ h₀).hres.mem z₀ hz₀ g⟩ -
          (PF.coupled β₀ h₀).linOp
            ⟨(PF.coupled β₀ h₀).res z₀ g, (PF.coupled β₀ h₀).hres.mem z₀ hz₀ g⟩) ∧
        K β₀ = 0 ∧ (∀ᶠ β in 𝓝 β₀, HasDerivAt K (Kd β) β) ∧ (∀ᶠ β in 𝓝 β₀, ContinuousAt Kd β) ∧
        ∀ᶠ β in 𝓝 β₀, ∀ hβ : βmin ≤ β, ∀ i,
          |lam i β - lam i β₀| < r ∧
          sphere (lam i β₀ : ℂ) r ⊆ nonEig (PF.coupled β hβ).linOp ∧
          (∀ z : ℂ, dist z (lam i β₀ : ℂ) < r → z ∉ nonEig (PF.coupled β hβ).linOp →
            z = (lam i β : ℂ)) ∧
          sphere (lam i β₀ : ℂ) r ⊆ {z | z ∈ nonEig (PF.coupled β₀ h₀).linOp ∧
            IsUnit (1 - relComp (PF.coupled β₀ h₀).res (K β) z₀ z)} := by
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨M, β₁, hM, h1⟩ := eig_bounds h.named ⟨hν1, hν2⟩
  obtain ⟨β₂, h2⟩ := h.named.five
  obtain ⟨β₃, h3⟩ := fixedOp_C1 hν1 hν2
  obtain ⟨β₄, h4⟩ := h.columns_fixed
  obtain ⟨β₅, h5⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨hA_cd, -, hP_cd, -⟩ := h5 ν hνI
  refine ⟨max (max (max β₁ β₂) (max β₃ (max β₄ β₅))) βmin, fun β₀ h₀ hβ₀ => ?_⟩
  simp only [max_lt_iff] at hβ₀
  obtain ⟨⟨⟨b1, b2⟩, b3, b4, b5⟩, hlt⟩ := hβ₀
  obtain ⟨ha₀, hP₀, hl₀⟩ := h1 β₀ b1.le
  have hSp₀ := (h2 β₀ b2.le).2 (PF.coupled β₀ h₀)
  have hI₀ := SpectrumAt.increasing hSp₀
  obtain ⟨r, hr, hr1, hrad⟩ := exists_radius fun i => (PF.five β₀ h₀).hrad_pos i
  -- the centres are more than `2r` apart
  have hsep : ∀ i j, i ≠ j → 2 * r < |lam i β₀ - lam j β₀| := by
    intro i j hij
    have := (PF.five β₀ h₀).hdisj i j hij
    rw [h.eig_eq, h.eig_eq] at this
    linarith [hrad i, hrad j]
  -- in the closed discs the only spectrum at `β₀` is the centre
  have hdisc₀ : ∀ i (z : ℂ), dist z (lam i β₀ : ℂ) ≤ r → z ∉ nonEig (PF.coupled β₀ h₀).linOp →
      z = (lam i β₀ : ℂ) := by
    intro i z hz hzn
    have hre : lam i β₀ - r ≤ z.re := by
      have h6 := (Complex.abs_re_le_norm (z - (lam i β₀ : ℂ))).trans
        ((dist_eq_norm z (lam i β₀ : ℂ)).symm.le.trans hz)
      rw [Complex.sub_re, Complex.ofReal_re] at h6
      linarith [(abs_le.mp h6).1]
    obtain ⟨j, hj⟩ := (hSp₀.spec z (by linarith [(hl₀ i).1])).mp hzn
    by_cases hij : j = i
    · rw [hj, hij]
    · exfalso
      have h7 := hsep j i hij
      rw [hj, dist_ofReal'] at hz
      linarith
  have hsph₀ : ∀ i, sphere (lam i β₀ : ℂ) r ⊆ nonEig (PF.coupled β₀ h₀).linOp := by
    intro i z hz
    by_contra hzn
    have h6 := hdisc₀ i z (mem_sphere.mp hz).le hzn
    rw [h6, mem_sphere, dist_self] at hz
    exact hr.ne hz
  -- the Riesz projections have rank one
  have hrank : ∀ i, Module.finrank ℂ (LinearMap.range (rieszP (PF.coupled β₀ h₀).res
      (lam i β₀ : ℂ) r : H2Space (refA ν β₀) →ₗ[ℂ] H2Space (refA ν β₀))) = 1 := by
    intro i
    have h6 := finrank_rieszP_of_simple (PF.coupled β₀ h₀).hres (PF.coupled β₀ h₀).hres_open
      (PF.coupled β₀ h₀).hres_diff (PF.coupled β₀ h₀).hres_cpt hr (hsph₀ i) ({()} : Finset Unit)
      (lam := fun _ => (lam i β₀ : ℂ)) (fun _ _ _ _ _ => rfl)
      (fun _ _ => by rw [dist_self]; exact hr)
      (fun u μ hu he hd => ⟨(), Finset.mem_singleton_self _, hdisc₀ i μ hd.le fun hμ =>
        hu (not_eigen_of_mem_res (PF.coupled β₀ h₀).hres hμ u he)⟩)
      (Φ := fun _ => (PF.five β₀ h₀).phi i) (fun _ _ => by
        have := (PF.five β₀ h₀).hphi_eig i
        rwa [h.eig_eq] at this)
      (fun _ _ u hu => by
        have h7 := (riesz_package (PF.coupled β₀ h₀).hres (PF.coupled β₀ h₀).hres_open
          (PF.coupled β₀ h₀).hres_diff (PF.coupled β₀ h₀).hres_cpt ((PF.five β₀ h₀).hrad_pos i)
          ((PF.five β₀ h₀).hcirc i)).2.2.2.2.2.1 u ((PF.five β₀ h₀).eig i : ℂ)
          (by rw [h.eig_eq]; exact hu) (by rw [dist_self]; exact (PF.five β₀ h₀).hrad_pos i)
        rw [(PF.five β₀ h₀).hpsi_riesz] at h7
        exact ⟨_, h7.symm⟩)
      (Ψ := fun _ => (PF.five β₀ h₀).psi i) (fun _ _ u => by
        have := psi_linOp (PF.five β₀ h₀) i u
        rwa [h.eig_eq] at this)
      (fun _ _ => by rw [(PF.five β₀ h₀).hbiorth, ite_eq_left rfl])
    rw [h6, Finset.card_singleton]
  -- the base point of the resolvent
  obtain ⟨z₀, hz₀s⟩ : ∃ z₀ : ℂ, z₀ ∈ sphere (lam .weak β₀ : ℂ) r :=
    ⟨(lam .weak β₀ : ℂ) + r, by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]⟩
  have hz₀ := hsph₀ .weak hz₀s
  obtain ⟨K, Kd, hK, hK0, -, hKd⟩ := h3 β₀ b3 (PF.coupled β₀ h₀) z₀ hz₀
  have hKd1 : ∀ᶠ β in 𝓝 β₀, HasDerivAt K (Kd β) β := hKd.mono fun β h => h.1
  have hKd2 : ∀ᶠ β in 𝓝 β₀, ContinuousAt Kd β := hKd.mono fun β h => h.2
  have hKc : ContinuousAt K β₀ := hKd1.self_of_nhds.continuousAt
  -- the eigenvalue branches on the fixed space
  have hbr : ∀ i, ∃ δ > 0, ∃ μ : ℝ → ℂ, ContDiffOn ℝ 1 μ (ball β₀ δ) ∧ ∀ β ∈ ball β₀ δ,
      ∀ (u : (ouDomain (PF.coupled β₀ h₀).ha).prod (ouDomain (PF.coupled β₀ h₀).ha)) (z : ℂ),
        (u : H2Space (refA ν β₀)) ≠ 0 →
        fixedOp (PF.coupled β₀ h₀) β u = z • (u : H2Space (refA ν β₀)) →
        dist z (lam i β₀ : ℂ) < r → z = μ β := by
    intro i
    obtain ⟨δ, hδ, μ, hμ, h6⟩ := rank_one_eigen_C1 (PF.coupled β₀ h₀).hres
      (PF.coupled β₀ h₀).hres_open (PF.coupled β₀ h₀).hres_diff (PF.coupled β₀ h₀).hres_cpt hr
      (hsph₀ i) (hrank i) hz₀ hK hK0 hKd1 hKd2
    exact ⟨δ, hδ, μ, hμ, fun β hβ => (h6 β hβ).2.2.2.2⟩
  choose δ hδ μ hμ hμu using hbr
  -- the compact part of the resolvent set
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℝ, Mb = 1 + M * (Dyn.refP ν β₀ + 1) ^ 2 := ⟨_, rfl⟩
  have hMb0 : 0 < Mb := by rw [hMb]; positivity
  obtain ⟨C, hC⟩ : ∃ C : Set ℂ, C = (closedBall 0 Mb ∩ {z : ℂ | -1 ≤ z.re}) \
      ⋃ i, ball (lam i β₀ : ℂ) r := ⟨_, rfl⟩
  have hCc : IsCompact C := by
    rw [hC]
    refine ((isCompact_closedBall 0 Mb).inter_right
      (isClosed_le continuous_const Complex.continuous_re)).diff ?_
    exact isOpen_iUnion fun i => isOpen_ball
  have hCU : C ⊆ nonEig (PF.coupled β₀ h₀).linOp := by
    intro z hz
    rw [hC] at hz
    obtain ⟨⟨-, hz1⟩, hz2⟩ := hz
    by_contra hzn
    have hz1' : -1 ≤ z.re := hz1
    obtain ⟨j, hj⟩ := (hSp₀.spec z (by linarith)).mp hzn
    refine hz2 (mem_iUnion.mpr ⟨j, ?_⟩)
    rw [hj]; exact mem_ball_self hr
  have hsmall := eventually_compact_res (PF.coupled β₀ h₀).hres_diff.continuousOn hCc hCU z₀ hKc hK0
  have hsphsm : ∀ᶠ β in 𝓝 β₀, ∀ i, ∀ z ∈ sphere (lam i β₀ : ℂ) r,
      ‖relComp (PF.coupled β₀ h₀).res (K β) z₀ z‖ < 1 / 2 := by
    rw [eventually_all]
    exact fun i => eventually_compact_res (PF.coupled β₀ h₀).hres_diff.continuousOn
      (isCompact_sphere _ _) (hsph₀ i) z₀ hKc hK0
  -- continuity of the scale
  have hPc : ContinuousAt (Dyn.refP ν) β₀ :=
    (hP_cd.contDiffAt (Ici_mem_nhds b5)).continuousAt
  have hPev : ∀ᶠ β in 𝓝 β₀, Dyn.refP ν β < Dyn.refP ν β₀ + 1 :=
    hPc.eventually (gt_mem_nhds (by linarith))
  have hball : ∀ᶠ β in 𝓝 β₀, ∀ i, β ∈ ball β₀ (δ i) := by
    rw [eventually_all]; exact fun i => isOpen_ball.mem_nhds (mem_ball_self (hδ i))
  -- the main identification
  have hmain : ∀ᶠ β in 𝓝 β₀, ∀ _ : βmin ≤ β, ∀ i, |lam i β - lam i β₀| < r ∧
      (lam i β : ℂ) = μ i β := by
    filter_upwards [hsmall, hPev, hball, Ioi_mem_nhds b1, Ioi_mem_nhds b2, Ioi_mem_nhds b4]
      with β g1 g2 g3 g4 g5 g6 hβ
    obtain ⟨-, hPβ, hlβ⟩ := h1 β (le_of_lt g4)
    have hSp := (h2 β (le_of_lt g5)).2 (PF.coupled β hβ)
    have hI := SpectrumAt.increasing hSp
    have hres := pert_isResolventOn (PF.coupled β₀ h₀).hres hz₀ (hK β)
    -- every named eigenvalue lies in one of the discs
    have hcov : ∀ k, ∃ i, |lam k β - lam i β₀| < r := by
      intro k
      obtain ⟨W, -, hW0, hWe⟩ := h4 β₀ b4.le β hβ (le_of_lt g6) (PF.coupled β₀ h₀) k
      by_contra hc
      push Not at hc
      have hzC : ((lam k β : ℝ) : ℂ) ∈ C := by
        rw [hC]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le, hMb]
          have g7 : Dyn.refP ν β ^ 2 ≤ (Dyn.refP ν β₀ + 1) ^ 2 :=
            pow_le_pow_left₀ hPβ.le g2.le 2
          have g8 := mul_le_mul_of_nonneg_left g7 hM.le
          have g9 : 0 ≤ M * (Dyn.refP ν β₀ + 1) ^ 2 := by positivity
          constructor
          · linarith [(hlβ k).1]
          · linarith [(hlβ k).2]
        · show -1 ≤ ((lam k β : ℝ) : ℂ).re
          rw [Complex.ofReal_re]; exact (hlβ k).1
        · intro hu
          obtain ⟨i, hi⟩ := mem_iUnion.mp hu
          rw [mem_ball, dist_ofReal'] at hi
          exact absurd hi (not_lt.mpr (hc i))
      have hmem : ((lam k β : ℝ) : ℂ) ∈ {z | z ∈ nonEig (PF.coupled β₀ h₀).linOp ∧
          IsUnit (1 - relComp (PF.coupled β₀ h₀).res (K β) z₀ z)} :=
        ⟨hCU hzC, isUnit_one_sub_of_norm_lt_one ((g1 _ hzC).trans (by norm_num))⟩
      exact hW0 (not_eigen_of_mem_res hres hmem W hWe)
    have hval : ∀ k i, |lam k β - lam i β₀| < r → (lam k β : ℂ) = μ i β := by
      intro k i hki
      obtain ⟨W, -, hW0, hWe⟩ := h4 β₀ b4.le β hβ (le_of_lt g6) (PF.coupled β₀ h₀) k
      exact hμu i β (g3 i) W _ hW0 hWe (by rw [dist_ofReal']; exact hki)
    have hmatch := ordered_match hI hI₀ hsep hcov fun k k' i hk hk' =>
      Complex.ofReal_injective ((hval k i hk).trans (hval k' i hk').symm)
    exact fun i => ⟨hmatch i, hval i i (hmatch i)⟩
  refine ⟨r, hr, hr1, hrad, hsph₀, fun i => ?_, z₀, hz₀, K, Kd, hK, hK0, hKd1, hKd2, ?_⟩
  · -- `λ_i` is the real part of a `C¹` branch
    have hμi : ContDiffAt ℝ 1 (μ i) β₀ :=
      (hμ i).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (hδ i)))
    have hre : ContDiffAt ℝ 1 (fun β => (μ i β).re) β₀ :=
      Complex.reCLM.contDiff.contDiffAt.comp β₀ hμi
    refine hre.congr_of_eventuallyEq ?_
    filter_upwards [hmain, Ioi_mem_nhds hlt] with β g1 g2
    have := (g1 (le_of_lt g2) i).2
    rw [← this, Complex.ofReal_re]
  · filter_upwards [hmain, hsphsm, Ioi_mem_nhds b1, Ioi_mem_nhds b2] with β g1 g2 g3 g4 hβ i
    obtain ⟨haβ, -, hlβ⟩ := h1 β (le_of_lt g3)
    have hSp := (h2 β (le_of_lt g4)).2 (PF.coupled β hβ)
    have hmi := g1 hβ
    have honly : ∀ z : ℂ, dist z (lam i β₀ : ℂ) ≤ r → z ∉ nonEig (PF.coupled β hβ).linOp →
        z = (lam i β : ℂ) := by
      intro z hz hzn
      have hre : lam i β₀ - r ≤ z.re := by
        have h6 := (Complex.abs_re_le_norm (z - (lam i β₀ : ℂ))).trans
          ((dist_eq_norm z (lam i β₀ : ℂ)).symm.le.trans hz)
        rw [Complex.sub_re, Complex.ofReal_re] at h6
        linarith [(abs_le.mp h6).1]
      obtain ⟨j, hj⟩ := (hSp.spec z (by linarith [(hl₀ i).1])).mp hzn
      by_cases hij : j = i
      · rw [hj, hij]
      · exfalso
        have h7 := hsep j i hij
        rw [hj, dist_ofReal'] at hz
        have h8 := (hmi j).1
        have h9 := abs_sub_abs_le_abs_sub (lam j β₀ - lam i β₀) (lam j β₀ - lam j β)
        have e : lam j β₀ - lam i β₀ - (lam j β₀ - lam j β) = lam j β - lam i β₀ := by ring
        rw [e] at h9
        rw [abs_sub_comm (lam j β₀) (lam j β)] at h9
        linarith
    refine ⟨(hmi i).1, fun z hz => ?_, fun z hz hzn => honly z hz.le hzn, fun z hz =>
      ⟨hsph₀ i hz, isUnit_one_sub_of_norm_lt_one ((g2 i z hz).trans (by norm_num))⟩⟩
    by_contra hzn
    have h6 := honly z (mem_sphere.mp hz).le hzn
    rw [h6, mem_sphere, dist_ofReal'] at hz
    exact absurd (hmi i).1 (by rw [hz]; exact lt_irrefl r)

end Family

end ThermoBlowup.Reg
