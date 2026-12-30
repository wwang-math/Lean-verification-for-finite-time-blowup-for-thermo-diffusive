import ThermoBlowup.FinalFamily
import ThermoBlowup.FinalDom1
import ThermoBlowup.FinalDom2
import ThermoBlowup.FinalGauge

/-!
# The final family exists

* `increasing_match`: two increasing lists of five numbers, one contained in the other, are equal.
* `five'_match`: the eigenvalues of the canonical five-mode package are the named eigenvalues.
* **`exists_finalData`**: there is `ε_* > 0` such that for every `ν` with `1 < ν⁻¹ < 1 + ε_*` and every pin weight
  there is a final family: the canonical family with signs `σ_i(β)` for the weak and the fast column, with the named
  eigenvalues, and with columns, rows and eigenvalues that are `C¹` in `β`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.Exact ThermoBlowup.Dyn.PF

lemma increasing_match {e l : ModeIdx → ℝ} (he : Increasing e) (hl : Increasing l)
    (h : ∀ k, ∃ i, e k = l i) (k : ModeIdx) : e k = l k := by
  choose σ hσ using h
  have mono : ∀ {i j : ModeIdx}, modeRank i < modeRank j → modeRank (σ i) < modeRank (σ j) := by
    intro i j hij
    have h1 := he.lt_of_rank hij
    rw [hσ i, hσ j] at h1
    exact hl.rank_of_lt h1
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
  rw [hσ k, hk]

/-- **The eigenvalues of the canonical package are the named ones.** -/
lemma five'_match {ν β : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β (refA ν β)}
    (S : FiveModeData' ν β (refA ν β) wPin D) (hr : S.centralRad = 1 / 32 * refA ν β) {l : ModeIdx → ℝ}
    (h : SpectrumAt D l) (k : ModeIdx) : S.eig k = l k := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := S.heig_strict
  have ha := D.ha
  refine increasing_match ⟨h1.trans h2, h3, h4, h5⟩ (Reg.SpectrumAt.increasing h) (fun i => ?_) k
  have hz : ((S.eig i : ℝ) : ℂ) ∉ nonEig D.linOp := fun hn =>
    S.phi_ne_zero i (hn (S.phi i) (S.hphi_eig i))
  have hre : -(refA ν β / 32) ≤ ((S.eig i : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    have hw := S.hcentral_in .weak (by unfold centralModes; simp)
    rw [hr] at hw
    have hw' := (abs_lt.mp hw).1
    have h6 : S.eig .weak ≤ S.eig i := by cases i <;> linarith
    linarith
  obtain ⟨j, hj⟩ := (h.spec _ hre).mp hz
  exact ⟨j, Complex.ofReal_injective hj⟩

/-- The frame pins of the canonical package do not vanish. -/
lemma five'_pin {ν β : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β (refA ν β)}
    (S : FiveModeData' ν β (refA ν β) wPin D) {l : ModeIdx → ℝ} {i : ModeIdx} (he : S.eig i = l i)
    (h : ∀ φ : (ouDomain D.ha).prod (ouDomain D.ha), D.linOp φ = (l i : ℂ) • (φ : H2Space (refA ν β)) →
      (φ : H2Space (refA ν β)) ≠ 0 →
        R10.pinX D.ha wPin (Dyn.refP ν β) (profW' ν β) (φ : H2Space (refA ν β)) ≠ 0) :
    S.pinCoeff i ≠ 0 := by
  intro h0
  refine h (S.phi i) (by rw [← he]; exact S.hphi_eig i) (S.phi_ne_zero i) ?_
  rw [pinX_real D.ha wPin (Dyn.refP ν β) (profW' ν β) (S.phi i : H2Space (refA ν β))
    fun x hx => (S.hphi_real i x hx).2]
  exact Complex.ofReal_eq_zero.mpr h0

set_option maxHeartbeats 1000000 in
/-- **The final family exists.** -/
theorem exists_finalData : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
    ∀ {wPin : ℝ → ℝ}, IsPinWeight wPin → Nonempty (FinalData ν wPin) := by
  obtain ⟨ε₁, hε₁, h1⟩ := named_eigenvalues_family
  obtain ⟨ε₂, hε₂, h2⟩ := frame_pin_ne_zero
  refine ⟨min canonEpsStar (min ε₁ ε₂), lt_min canonEpsStar_pos (lt_min hε₁ hε₂), fun {ν} hL1 hL2 {wPin} hw => ?_⟩
  have m0 : ν⁻¹ < 1 + canonEpsStar := lt_of_lt_of_le hL2 (by linarith [min_le_left canonEpsStar (min ε₁ ε₂)])
  have m1 : ν⁻¹ < 1 + ε₁ := lt_of_lt_of_le hL2
    (by linarith [(min_le_right canonEpsStar (min ε₁ ε₂)).trans (min_le_left ε₁ ε₂)])
  have m2 : ν⁻¹ < 1 + ε₂ := lt_of_lt_of_le hL2
    (by linarith [(min_le_right canonEpsStar (min ε₁ ε₂)).trans (min_le_right ε₁ ε₂)])
  obtain ⟨-, lam, hlam⟩ := h1 hL1 m1
  obtain ⟨β₂, h3⟩ := h2 hL1 m2 hlam hw
  obtain ⟨β₃, h4⟩ := hlam.five
  -- the abstract statement for the canonical package
  have key : ∀ (PF' : ProfileFamily' ν wPin (canonBetaMin ν)),
      (∀ β (hβ : canonBetaMin ν ≤ β), (PF'.five β hβ).centralRad = 1 / 32 * refA ν β) →
      ∃ (β₁ : ℝ) (hβ₁ : canonBetaMin ν ≤ β₁)
        (hpin : ∀ β (hβ : β₁ ≤ β), (PF'.five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
          (PF'.five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0),
        IsNamed (PF'.toProfileFamily hβ₁ hpin) lam := by
    intro PF' hr
    have hm : ∀ β (hβ : canonBetaMin ν ≤ β), β₃ ≤ β → ∀ i, (PF'.five β hβ).eig i = lam i β := fun β hβ hb i =>
      five'_match (PF'.five β hβ) (hr β hβ) ((h4 β hb).2 (PF'.coupled β hβ)) i
    have hβ₁ : canonBetaMin ν ≤ max (canonBetaMin ν) (max β₂ β₃) := le_max_left _ _
    have hp : ∀ β (hβ : max (canonBetaMin ν) (max β₂ β₃) ≤ β),
        (PF'.five β (hβ₁.trans hβ)).pinCoeff .frame1 ≠ 0 ∧
          (PF'.five β (hβ₁.trans hβ)).pinCoeff .frame2 ≠ 0 := by
      intro β hβ
      have hb2 : β₂ ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
      have hb3 : β₃ ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
      exact ⟨five'_pin _ (l := fun i => lam i β) (hm β _ hb3 .frame1) (h3 β hb2 _ .frame1 (Or.inl rfl)),
        five'_pin _ (l := fun i => lam i β) (hm β _ hb3 .frame2) (h3 β hb2 _ .frame2 (Or.inr rfl))⟩
    refine ⟨_, hβ₁, hp, hlam, fun β hβ i => ?_, fun β hβ => ?_⟩
    · exact hm β (hβ₁.trans hβ) (((le_max_right _ _).trans (le_max_right _ _)).trans hβ) i
    · exact (hr β (hβ₁.trans hβ)).trans (by ring)
  obtain ⟨β₁, hβ₁, hpin, hN⟩ := key (canonPF' hL1 m0 hw) fun β hβ => rfl
  obtain ⟨σ, hσ, G, hG⟩ := exists_smooth_flip hN (weak_dominated hN) (fast_dominated hN)
  exact ⟨⟨hL1, m0, hw, β₁, hβ₁, hpin, σ, hσ, lam, flip_isNamed hN hσ, G, hG⟩⟩

end ThermoBlowup.Dyn.Final
