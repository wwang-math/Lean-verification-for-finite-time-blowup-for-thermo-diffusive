/-
Copyright (c) 2026. All rights reserved.

# A globally consistent sign for the normalized columns

* **`exists_global_sign`**: local signs on `[b, ∞)` that are compatible up to constants can be patched to
  one function `σ : ℝ → {±1}`;
* **`IsNamed.kap_cocycle`**: the factors `κ_t(β)` of the columns are compatible.
-/
import ThermoBlowup.RegKappa

open Set Filter Topology MeasureTheory Metric
open scoped Real ComplexConjugate

namespace ThermoBlowup.Reg

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol

section Sign

variable {κ : ℝ → ℝ → ℝ} {b : ℝ}

/-- `σ` agrees with the sign of `κ_t` near `t` up to a constant sign. -/
def GoodAt (κ : ℝ → ℝ → ℝ) (σ : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ᶠ β in 𝓝 t, 0 < c * σ β * κ t β

lemma sq_of_sign {c : ℝ} (hc : c = 1 ∨ c = -1) : c * c = 1 := by
  rcases hc with hc | hc <;> rw [hc] <;> norm_num

lemma sign_mul {c d : ℝ} (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) : c * d = 1 ∨ c * d = -1 := by
  rcases hc with hc | hc <;> rcases hd with hd | hd <;> rw [hc, hd] <;> norm_num

/-- Two good functions differ by a constant sign near `t`. -/
lemma GoodAt.mul_eq {σ σ' : ℝ → ℝ} {t : ℝ} (h : GoodAt κ σ t) (h' : GoodAt κ σ' t)
    (hσ : ∀ β, σ β = 1 ∨ σ β = -1) (hσ' : ∀ β, σ' β = 1 ∨ σ' β = -1) :
    ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ ∀ᶠ β in 𝓝 t, σ β * σ' β = d := by
  obtain ⟨c, hc, h1⟩ := h
  obtain ⟨c', hc', h2⟩ := h'
  refine ⟨c * c', sign_mul hc hc', ?_⟩
  filter_upwards [h1, h2] with β g1 g2
  have g3 := mul_pos g1 g2
  have hk : 0 < κ t β * κ t β := by
    have : κ t β ≠ 0 := by rintro h0; rw [h0, mul_zero] at g1; exact lt_irrefl _ g1
    exact mul_self_pos.mpr this
  have g4 : 0 < (c * σ β * (c' * σ' β)) := by
    have e : c * σ β * κ t β * (c' * σ' β * κ t β) = (c * σ β * (c' * σ' β)) * (κ t β * κ t β) := by ring
    rw [e] at g3
    exact (mul_pos_iff_of_pos_right hk).mp g3
  rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> rcases hσ β with e1 | e1 <;>
    rcases hσ' β with e2 | e2 <;> rw [e1, e2] at g4 ⊢ <;> revert g4 <;> norm_num

/-- Goodness only depends on the values near `t`, up to a constant sign. -/
lemma GoodAt.congr {σ σ' : ℝ → ℝ} {t : ℝ} (h : GoodAt κ σ t) {d : ℝ} (hd : d = 1 ∨ d = -1)
    (he : ∀ᶠ β in 𝓝 t, σ' β = d * σ β) : GoodAt κ σ' t := by
  obtain ⟨c, hc, h1⟩ := h
  refine ⟨c * d, sign_mul hc hd, ?_⟩
  filter_upwards [h1, he] with β g1 g2
  rw [g2]
  have : c * d * (d * σ β) * κ t β = (d * d) * (c * σ β * κ t β) := by ring
  rw [this, sq_of_sign hd, one_mul]
  exact g1

/-- Two good functions agree up to a constant on an interval. -/
lemma good_unique {σ σ' : ℝ → ℝ} (hσ : ∀ β, σ β = 1 ∨ σ β = -1) (hσ' : ∀ β, σ' β = 1 ∨ σ' β = -1)
    {d : ℝ} (hbd : b ≤ d) (h : ∀ t ∈ Icc b d, GoodAt κ σ t) (h' : ∀ t ∈ Icc b d, GoodAt κ σ' t) :
    σ d * σ' d = σ b * σ' b := by
  refine IsPreconnected.induction₂ (s := Icc b d) isPreconnected_Icc
    (fun x y => σ y * σ' y = σ x * σ' x) (fun x hx => ?_) (fun x y z _ _ _ h1 h2 => h2.trans h1)
    (fun x y _ _ h1 => h1.symm) (left_mem_Icc.mpr hbd) (right_mem_Icc.mpr hbd)
  obtain ⟨c, -, h1⟩ := (h x hx).mul_eq (h' x hx) hσ hσ'
  filter_upwards [nhdsWithin_le_nhds h1] with y hy
  rw [hy, h1.self_of_nhds]

/-- **Global signs**: local signs on `[b, ∞)` compatible up to constants patch together. -/
theorem exists_global_sign (h1 : ∀ t, b ≤ t → ∀ᶠ β in 𝓝 t, κ t β ≠ 0)
    (h2 : ∀ t, b ≤ t → ∀ᶠ s in 𝓝 t, b ≤ s → ∀ᶠ β in 𝓝 s, 0 < κ t s * κ t β * κ s β) :
    ∃ σ : ℝ → ℝ, (∀ β, σ β = 1 ∨ σ β = -1) ∧ ∀ t, b < t → GoodAt κ σ t := by
  classical
  -- local existence
  have hloc : ∀ t, b ≤ t → ∃ σ : ℝ → ℝ, (∀ β, σ β = 1 ∨ σ β = -1) ∧
      ∀ᶠ s in 𝓝 t, b ≤ s → GoodAt κ σ s := by
    intro t ht
    refine ⟨fun β => if 0 < κ t β then 1 else -1, fun β => ?_, ?_⟩
    · by_cases h : 0 < κ t β
      · left; exact ite_eq_left h
      · right; exact ite_eq_right h
    · filter_upwards [h2 t ht, (h1 t ht).eventually_nhds, h1 t ht] with s g1 g2 g3 hs
      refine ⟨if 0 < κ t s then 1 else -1, ?_, ?_⟩
      · by_cases h : 0 < κ t s
        · left; exact ite_eq_left h
        · right; exact ite_eq_right h
      · filter_upwards [g1 hs, g2] with β q1 q2
        show 0 < (if 0 < κ t s then (1 : ℝ) else -1) * (if 0 < κ t β then (1 : ℝ) else -1) * κ s β
        rcases lt_or_gt_of_ne g3 with p1 | p1 <;> rcases lt_or_gt_of_ne q2 with p2 | p2
        · rw [ite_eq_right (not_lt.mpr p1.le), ite_eq_right (not_lt.mpr p2.le)]
          have := (mul_pos_iff_of_pos_left (mul_pos_of_neg_of_neg p1 p2)).mp q1
          linarith
        · rw [ite_eq_right (not_lt.mpr p1.le), ite_eq_left p2]
          have := (pos_iff_neg_of_mul_neg (by
            have h3 := mul_neg_of_neg_of_pos p1 p2
            have : κ s β < 0 := by
              by_contra h4
              have := mul_nonpos_of_nonpos_of_nonneg h3.le (not_lt.mp h4)
              linarith
            exact mul_neg_of_pos_of_neg one_pos this)).mp one_pos
          linarith
        · rw [ite_eq_left p1, ite_eq_right (not_lt.mpr p2.le)]
          have h3 := mul_neg_of_pos_of_neg p1 p2
          have : κ s β < 0 := by
            by_contra h4
            have := mul_nonpos_of_nonpos_of_nonneg h3.le (not_lt.mp h4)
            linarith
          linarith
        · rw [ite_eq_left p1, ite_eq_left p2]
          have := (mul_pos_iff_of_pos_left (mul_pos p1 p2)).mp q1
          linarith
  -- gluing at a common good point
  have hglue : ∀ d e (σ σ' : ℝ → ℝ), b ≤ d → d ≤ e → (∀ β, σ β = 1 ∨ σ β = -1) →
      (∀ β, σ' β = 1 ∨ σ' β = -1) → (∀ t ∈ Icc b d, GoodAt κ σ t) → (∀ t ∈ Icc d e, GoodAt κ σ' t) →
      ∃ τ : ℝ → ℝ, (∀ β, τ β = 1 ∨ τ β = -1) ∧ ∀ t ∈ Icc b e, GoodAt κ τ t := by
    intro d e σ σ' hbd hde hσ hσ' g g'
    obtain ⟨c, hc, h3⟩ := (g d (right_mem_Icc.mpr hbd)).mul_eq (g' d (left_mem_Icc.mpr hde)) hσ hσ'
    refine ⟨fun β => if β ≤ d then σ β else c * σ' β, fun β => ?_, fun t ht => ?_⟩
    · by_cases h : β ≤ d
      · show (if β ≤ d then σ β else c * σ' β) = 1 ∨ (if β ≤ d then σ β else c * σ' β) = -1
        rw [ite_eq_left h]; exact hσ β
      · show (if β ≤ d then σ β else c * σ' β) = 1 ∨ (if β ≤ d then σ β else c * σ' β) = -1
        rw [ite_eq_right h]; exact sign_mul hc (hσ' β)
    · rcases lt_trichotomy t d with q | q | q
      · refine (g t ⟨ht.1, q.le⟩).congr (d := 1) (Or.inl rfl) ?_
        filter_upwards [gt_mem_nhds q] with β hβ
        rw [ite_eq_left (le_of_lt hβ), one_mul]
      · subst q
        refine (g t ⟨ht.1, le_rfl⟩).congr (d := 1) (Or.inl rfl) ?_
        filter_upwards [h3] with β hβ
        by_cases h : β ≤ t
        · rw [ite_eq_left h, one_mul]
        · rw [ite_eq_right h, one_mul, ← hβ]
          have := sq_of_sign (hσ' β)
          rw [mul_assoc, this, mul_one]
      · refine (g' t ⟨q.le, ht.2⟩).congr hc ?_
        filter_upwards [lt_mem_nhds q] with β hβ
        rw [ite_eq_right (not_le.mpr hβ)]
  -- existence on every `[b, d]`
  have hex : ∀ d, b ≤ d → ∃ σ : ℝ → ℝ, (∀ β, σ β = 1 ∨ σ β = -1) ∧ ∀ t ∈ Icc b d, GoodAt κ σ t := by
    intro d hbd
    obtain ⟨S, hS⟩ : ∃ S : ℝ → Prop, S = fun d => ∃ σ : ℝ → ℝ, (∀ β, σ β = 1 ∨ σ β = -1) ∧
      ∀ t ∈ Icc b d, GoodAt κ σ t := ⟨_, rfl⟩
    have hSb : S b := by
      rw [hS]
      obtain ⟨σ, q1, q2⟩ := hloc b le_rfl
      refine ⟨σ, q1, fun t ht => ?_⟩
      rw [Icc_self, mem_singleton_iff] at ht
      rw [ht]; exact q2.self_of_nhds le_rfl
    have key : S b ↔ S d := by
      refine IsPreconnected.induction₂ (s := Icc b d) isPreconnected_Icc (fun x y => S x ↔ S y)
        (fun x hx => ?_) (fun x y z _ _ _ h1 h2 => h1.trans h2) (fun x y _ _ h1 => h1.symm)
        (left_mem_Icc.mpr hbd) (right_mem_Icc.mpr hbd)
      obtain ⟨σx, q1, q2⟩ := hloc x hx.1
      obtain ⟨ε, hε, q3⟩ := Metric.eventually_nhds_iff.mp q2
      have step : ∀ y z, b ≤ y → b ≤ z → dist y x < ε → dist z x < ε → S y → S z := by
        intro y z hy hz hyx hzx hSy
        rw [hS] at hSy ⊢
        obtain ⟨σ, p1, p2⟩ := hSy
        rcases le_total z y with h | h
        · exact ⟨σ, p1, fun t ht => p2 t ⟨ht.1, ht.2.trans h⟩⟩
        · refine hglue y z σ σx hy h p1 q1 p2 fun t ht => q3 ?_ (hy.trans ht.1)
          rw [Real.dist_eq] at hyx hzx ⊢
          rw [abs_lt] at hyx hzx ⊢
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hnb : ∀ᶠ y in 𝓝[Icc b d] x, dist y x < ε ∧ y ∈ Icc b d :=
        (Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun {y} hy => hy⟩)).and self_mem_nhdsWithin
      filter_upwards [hnb] with y hy
      have hxx : dist x x < ε := by rw [dist_self]; exact hε
      exact ⟨step x y hx.1 hy.2.1 hxx hy.1, step y x hy.2.1 hx.1 hy.1 hxx⟩
    have := key.mp hSb
    rw [hS] at this
    exact this
  -- the global function
  choose! τ hτ1 hτ2 using hex
  refine ⟨fun β => if b ≤ β then τ β β * τ β b else 1, fun β => ?_, fun t ht => ?_⟩
  · by_cases h : b ≤ β
    · show (if b ≤ β then τ β β * τ β b else 1) = 1 ∨ (if b ≤ β then τ β β * τ β b else 1) = -1
      rw [ite_eq_left h]; exact sign_mul (hτ1 β h β) (hτ1 β h b)
    · exact Or.inl (ite_eq_right h)
  · have hbt : b ≤ t + 1 := by linarith
    refine (hτ2 (t + 1) hbt t ⟨ht.le, by linarith⟩).congr (d := τ (t + 1) b) (hτ1 _ hbt b) ?_
    filter_upwards [lt_mem_nhds ht, gt_mem_nhds (show t < t + 1 by linarith)] with β g1 g2
    have hbβ : b ≤ β := le_of_lt g1
    rw [ite_eq_left hbβ]
    have q := good_unique (κ := κ) (hτ1 β hbβ) (hτ1 (t + 1) hbt) hbβ (hτ2 β hbβ)
      fun s hs => hτ2 (t + 1) hbt s ⟨hs.1, hs.2.trans (le_of_lt g2)⟩
    have e1 := sq_of_sign (hτ1 (t + 1) hbt β)
    have e2 := sq_of_sign (hτ1 β hbβ b)
    calc τ β β * τ β b = τ β β * (τ (t + 1) β * τ (t + 1) β) * τ β b := by rw [e1, mul_one]
      _ = (τ β β * τ (t + 1) β) * τ (t + 1) β * τ β b := by ring
      _ = τ β b * τ (t + 1) b * τ (t + 1) β * τ β b := by rw [q]
      _ = (τ β b * τ β b) * τ (t + 1) b * τ (t + 1) β := by ring
      _ = τ (t + 1) b * τ (t + 1) β := by rw [e2, one_mul]

end Sign

section Family

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- `κ(β)` is the value `ψ_{i,β}(φ_{i,β₀})`. -/
lemma kap_eq (PF : ProfileFamily ν ω βmin) (i : ModeIdx) {β₀ β : ℝ} (h₀ : βmin ≤ β₀) (hβ : βmin ≤ β) :
    ((kap PF i β₀ β : ℝ) : ℂ) = (PF.five β hβ).psi i (colIn (PF.five β₀ h₀) i (refA ν β)) := by
  unfold kap
  rw [dite_eq_left ⟨h₀, hβ⟩]
  exact (psi_toX2_real (PF.five β hβ) i _ _).symm

/-- A column is the same function in all Gaussian spaces. -/
lemma _root_.ThermoBlowup.Modes.IsNamed.sameFn_colIn (h : IsNamed PF lam) : ∃ β₁ : ℝ,
    ∀ β (hβ : βmin ≤ β), β₁ ≤ β → ∀ (i : ModeIdx) (a b : ℝ), 0 < a → 0 < b →
      SameFn (colIn (PF.five β hβ) i a) (colIn (PF.five β hβ) i b) := by
  obtain ⟨β₂, h2⟩ := h.columns_transfer
  refine ⟨β₂, fun β hβ hb i a b ha hb' => ?_⟩
  obtain ⟨q1, q2, -⟩ := (h2 β hβ hb a ha).1 i
  obtain ⟨q3, q4, -⟩ := (h2 β hβ hb b hb').1 i
  exact sameFn_toX2 q1 q2 q3 q4

/-- **The factors of the columns are compatible**: `κ_t(s)κ_t(β)κ_s(β) > 0` for `s` near `t` and `β`
near `s`. -/
theorem _root_.ThermoBlowup.Modes.IsNamed.kap_cocycle (h : IsNamed PF lam) : ∃ β₁ : ℝ, βmin ≤ β₁ ∧
    ∀ i : ModeIdx, (∀ t, β₁ < t → ∀ᶠ β in 𝓝 t, kap PF i t β ≠ 0) ∧
      ∀ t, β₁ < t → ∀ᶠ s in 𝓝 t, ∀ᶠ β in 𝓝 s, 0 < kap PF i t s * kap PF i t β * kap PF i s β := by
  obtain ⟨β₁, hβ₁, h1⟩ := h.kap_spec
  obtain ⟨β₂, h2⟩ := h.sameFn_colIn
  refine ⟨max β₁ β₂, hβ₁.trans (le_max_left _ _), fun i => ⟨fun t ht => ?_, fun t ht => ?_⟩⟩
  · have ht' : βmin ≤ t := hβ₁.trans (le_of_lt ((le_max_left _ _).trans_lt ht))
    obtain ⟨-, P, -, -, -, -, -, h3, -⟩ := h1 t ht' ((le_max_left _ _).trans_lt ht) i
    exact h3
  · have t1 : β₁ < t := (le_max_left _ _).trans_lt ht
    have t2 : β₂ < t := (le_max_right _ _).trans_lt ht
    have ht' : βmin ≤ t := hβ₁.trans t1.le
    obtain ⟨-, P, hP1, -, hP3, hK1, -, hK3, -⟩ := h1 t ht' t1 i
    have hPc : ∀ᶠ s in 𝓝 t, ContinuousAt P s := by
      filter_upwards [hP1.eventually (by simp)] with s hs
      exact hs.continuousAt
    filter_upwards [hPc, hP3.eventually_nhds, hP3, hK1.eventually_nhds, hK1, hK3, Ioi_mem_nhds t1,
      Ioi_mem_nhds t2] with s g1 g2 g3 g4 g5 g6 g7 g8
    have g7' : β₁ < s := g7
    have g8' : β₂ < s := g8
    have hs : βmin ≤ s := hβ₁.trans g7'.le
    have ha₀ : 0 < refA ν t := (PF.coupled t ht').ha
    -- the functional at `s`
    obtain ⟨ℓ, -, l2, l3, -⟩ := g3 hs
    have hcol : ∀ β (hβ : βmin ≤ β), β₂ ≤ β → ∀ s' (hs' : βmin ≤ s') , 
        SameFn (colIn (PF.five β hβ) i (refA ν t)) (colIn (PF.five β hβ) i (refA ν s')) :=
      fun β hβ hb s' hs' => h2 β hβ hb i _ _ ha₀ (PF.coupled s' hs').ha
    have hℓ : ∀ β (hβ : βmin ≤ β), β₂ ≤ β → ℓ (colIn (PF.five β hβ) i (refA ν t)) = kap PF i β s :=
      fun β hβ hb => (l3 _ _ (hcol β hβ hb s hs)).trans (kap_eq PF i hβ hs).symm
    -- the two limits
    have L : ∀ U : H2Space (refA ν t), Tendsto (fun β => ℓ (dom0Incl (PF.coupled t ht').ha (P β U)))
        (𝓝 s) (𝓝 (ℓ (dom0Incl (PF.coupled t ht').ha (P s U)))) := by
      intro U
      have q1 : ContinuousAt (fun β => P β U) s := g1.clm_apply continuousAt_const
      exact (ℓ.continuous.continuousAt.comp
        ((dom0Incl (PF.coupled t ht').ha).continuous.continuousAt.comp q1))
    have L1 := L ((PF.five t ht').phi i : H2Space (refA ν t))
    have L2 := L (colIn (PF.five s hs) i (refA ν t))
    have v1 : ℓ (dom0Incl (PF.coupled t ht').ha (P s ((PF.five t ht').phi i : H2Space (refA ν t)))) =
        kap PF i t s := by
      rw [g5 hs, map_smul, l2, smul_eq_mul, mul_one]
    have v2 : ℓ (dom0Incl (PF.coupled t ht').ha (P s (colIn (PF.five s hs) i (refA ν t)))) = 1 := by
      obtain ⟨Ψ, p1, p2, -, -⟩ := g3 hs
      rw [p1, p2, one_smul, l2]
    rw [v1] at L1
    rw [v2] at L2
    have L3 := (L1.mul L2).const_mul ((kap PF i t s : ℝ) : ℂ)
    rw [mul_one] at L3
    have L4 : Tendsto (fun β => (((kap PF i t s : ℝ) : ℂ) *
        (ℓ (dom0Incl (PF.coupled t ht').ha (P β ((PF.five t ht').phi i : H2Space (refA ν t)))) *
          ℓ (dom0Incl (PF.coupled t ht').ha (P β (colIn (PF.five s hs) i (refA ν t)))))).re)
        (𝓝 s) (𝓝 (kap PF i t s * kap PF i t s)) := by
      have := (Complex.continuous_re.tendsto _).comp L3
      rw [← Complex.ofReal_mul, Complex.ofReal_re] at this
      exact this
    filter_upwards [L4.eventually (lt_mem_nhds (mul_self_pos.mpr g6)), g2, g4, Ioi_mem_nhds g7',
      Ioi_mem_nhds g8'] with β q1 q2 q3 q4 q5
    have hβ : βmin ≤ β := hβ₁.trans (le_of_lt q4)
    obtain ⟨Ψ, p1, p2, p3, -⟩ := q2 hβ
    have e1 : ℓ (dom0Incl (PF.coupled t ht').ha (P β ((PF.five t ht').phi i : H2Space (refA ν t)))) =
        ((kap PF i t β * kap PF i β s : ℝ) : ℂ) := by
      rw [q3 hβ, map_smul, hℓ β hβ (le_of_lt q5), smul_eq_mul, Complex.ofReal_mul]
    have e2 : ℓ (dom0Incl (PF.coupled t ht').ha (P β (colIn (PF.five s hs) i (refA ν t)))) =
        ((kap PF i s β * kap PF i β s : ℝ) : ℂ) := by
      rw [p1, map_smul, hℓ β hβ (le_of_lt q5), p3 _ _ (hcol s hs g8'.le β hβ), ← kap_eq PF i hs hβ,
        smul_eq_mul, Complex.ofReal_mul]
    rw [e1, e2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re] at q1
    have e3 : kap PF i t s * (kap PF i t β * kap PF i β s * (kap PF i s β * kap PF i β s)) =
        (kap PF i t s * kap PF i t β * kap PF i s β) * (kap PF i β s * kap PF i β s) := by ring
    rw [e3] at q1
    exact pos_of_mul_pos_left q1 (mul_self_nonneg _)

end Family

end ThermoBlowup.Reg
