import ThermoBlowup.GradTransport6

/-!
# Theorem `coldgradv5:theorem` for smooth fields

`Dyn.coldgradv5_theorem_statement'` asks for `ContDiffOn ℝ ⊤ z`, which is real analyticity in the present version of
Mathlib. The proof uses three derivatives only.

* `Dyn.coldgradv5_theorem_final_statement`: the statement for fields of class `C³` (in particular for smooth fields, as in
  the paper);
* **`coldgradv5_theorem_final`**: its proof (the proof of `coldgradv5_theorem_proved` with this hypothesis).
-/

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup.Dyn

/-- **Theorem `coldgradv5:theorem` (paper line 21294)** for fields of class `C³`. -/
def coldgradv5_theorem_final_statement : Prop :=
  ∀ (d k γ M : ℝ), 0 < d → d ≤ k → 0 < γ → 0 ≤ M →
    ∃ (a₀ c : ℝ) (N : PosPoly), 1 ≤ a₀ ∧ 0 < c ∧
      ∀ (s₀ s₁ : ℝ) (a ζ A ε H : ℝ → ℝ) (z G : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ)),
        s₀ < s₁ →
        IsOpen U →
        {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ p.2 ∈ Icc 0 (ζ p.1)} ⊆ U →
        ContDiffOn ℝ 3 (Function.uncurry z) U →
        ContDiffOn ℝ 1 a (Icc s₀ s₁) →
        ContDiffOn ℝ 1 ζ (Icc s₀ s₁) →
        ContDiffOn ℝ 1 H (Icc s₀ s₁) →
        ContinuousOn A (Icc s₀ s₁) →
        ContinuousOn ε (Icc s₀ s₁) →
        (∀ s ∈ Icc s₀ s₁, a₀ ≤ a s ∧ 1 / 2 ≤ ζ s ∧ ζ s ≤ 2 ∧ 0 < H s ∧
          |A s - a s| + |ε s| + |derivWithin a (Icc s₀ s₁) s| +
            |derivWithin ζ (Icc s₀ s₁) s| ≤ (a s) ^ M * Real.exp (-(γ * a s))) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ s),
          deriv (fun t => z t x) s =
            d * deriv (deriv (z s)) x - A s * x * deriv (z s) x + ε s * z s x + G s x) →
        (∀ s ∈ Icc s₀ s₁, deriv (z s) 0 = 0 ∧ |deriv (z s) (ζ s)| ≤ H s) →
        -- Independent `r = 1` conclusion (`coldL1Norm`)
        (∀ F1 : ℝ → ℝ,
          ContDiffOn ℝ 1 F1 (Icc s₀ s₁) →
          (∀ s ∈ Icc s₀ s₁, 0 < F1 s ∧
            |derivWithin H (Icc s₀ s₁) s / H s| + |derivWithin F1 (Icc s₀ s₁) s / F1 s| ≤
              (a s) ^ M * Real.exp (-(γ * a s)) ∧
            coldL1Norm (a s) k (ζ s) (G s) ≤ F1 s) →
          ∀ s ∈ Icc s₀ s₁,
            coldL1Norm (a s) k (ζ s) (deriv (z s)) ≤
              N.eval (a s) * (F1 s + H s * Real.exp (-(a s * (ζ s) ^ 2 / (2 * k)))) +
              N.eval (a s₀) * Real.exp (-(c * ∫ σ in s₀..s, a σ)) *
                coldL1Norm (a s₀) k (ζ s₀) (deriv (z s₀))) ∧
        -- Independent `r = ∞` conclusion (`coldSupNorm`)
        (∀ Finf : ℝ → ℝ,
          ContDiffOn ℝ 1 Finf (Icc s₀ s₁) →
          (∀ s ∈ Icc s₀ s₁, 0 < Finf s ∧
            |derivWithin H (Icc s₀ s₁) s / H s| + |derivWithin Finf (Icc s₀ s₁) s / Finf s| ≤
              (a s) ^ M * Real.exp (-(γ * a s)) ∧
            (∀ x ∈ Icc 0 (ζ s), Real.exp (-(a s * x ^ 2 / (2 * k))) * |G s x| ≤ Finf s)) →
          ∀ s ∈ Icc s₀ s₁,
            coldSupNorm (a s) k (ζ s) (deriv (z s)) ≤
              N.eval (a s) * (Finf s + H s * Real.exp (-(a s * (ζ s) ^ 2 / (2 * k)))) +
              N.eval (a s₀) * Real.exp (-(c * ∫ σ in s₀..s, a σ)) *
                coldSupNorm (a s₀) k (ζ s₀) (deriv (z s₀)))

end ThermoBlowup.Dyn

namespace ThermoBlowup.GradTransport

/-- **Theorem `coldgradv5:theorem`** for fields of class `C³`. -/
theorem coldgradv5_theorem_final : ThermoBlowup.Dyn.coldgradv5_theorem_final_statement := by
  intro d k γ M hd hdk hγ _hM
  have hk : 0 < k := lt_of_lt_of_le hd hdk
  obtain ⟨a₀, ha₀2, hthresh⟩ := exists_gradTransport_threshold (M := M) hd hdk hγ
  set C : ℝ := max (smoothSupConst d k) (smoothL1Const d k)
  have hC1 : 1 ≤ C := le_trans (smoothSupConst_ge_one d k) (le_max_left _ _)
  set N : ThermoBlowup.Dyn.PosPoly :=
    ThermoBlowup.Dyn.PosPoly.linear 1 C one_pos (le_trans zero_le_one hC1)
  refine ⟨a₀, d / (4 * k), N, by linarith, by positivity, ?_⟩
  intro s₀ s₁ a ζ A ε H z G U hs01 hU hsub hz ha hζ hH hA hε hdom hpde hbdry
  have hG_eq : ∀ t ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (ζ t),
      G t x = deriv (fun r => z r x) t - d * deriv (deriv (z t)) x +
        A t * x * deriv (z t) x - ε t * z t x := fun t ht x hx => by
    linarith [hpde t ht x hx]
  have hNeval : ∀ r : ℝ, N.eval r = 1 + C * r := fun r =>
    ThermoBlowup.Dyn.PosPoly.eval_linear 1 C one_pos (le_trans zero_le_one hC1) r
  have hL1_conv : ∀ {t : ℝ} {g : ℝ → ℝ}, t ∈ Icc s₀ s₁ →
      ThermoBlowup.Dyn.coldL1Norm (a t) k (ζ t) g =
        ∫ x in (0 : ℝ)..ζ t, coldWeight a k t x * |g x| := fun {t} {g} ht => by
    unfold ThermoBlowup.Dyn.coldL1Norm coldWeight
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [(hdom t ht).2.1])]
  constructor
  · -- Conjunct 1: independent `r = 1` (`coldL1Norm`) conclusion
    intro F1 hF1 hF1_hyp s hs
    rw [hL1_conv hs, hL1_conv (left_mem_Icc.mpr hs01.le)]
    have hcore := coldgradv5_L1_core hd hdk hs01 ha₀2 hthresh hU hsub hz
      ha hζ hH hF1 hA hε
      (fun t ht => ⟨(hdom t ht).1, (hdom t ht).2.1, (hdom t ht).2.2.1, (hdom t ht).2.2.2.1, (hF1_hyp t ht).1⟩)
      (fun t ht => (hdom t ht).2.2.2.2)
      (fun t ht => (hF1_hyp t ht).2.1)
      hG_eq
      (fun t ht => (hbdry t ht).1) (fun t ht => (hbdry t ht).2)
      (fun t ht => by rw [← hL1_conv ht]; exact (hF1_hyp t ht).2.2) s hs
    refine hcore.trans ?_
    have hCL1_le : smoothL1Const d k * a s ≤ N.eval (a s) := by
      rw [hNeval]
      have h1 : smoothL1Const d k ≤ C := le_max_right _ _
      have has_nn : 0 ≤ a s := by linarith [(hdom s hs).1]
      nlinarith
    have hCL1_0 : smoothL1Const d k * a s₀ ≤ N.eval (a s₀) := by
      rw [hNeval]
      have h1 : smoothL1Const d k ≤ C := le_max_right _ _
      have ha0_nn : 0 ≤ a s₀ := by linarith [(hdom s₀ (left_mem_Icc.mpr hs01.le)).1]
      nlinarith
    have hterm1_nn : 0 ≤ F1 s + H s * coldWeight a k s (ζ s) :=
      add_nonneg (hF1_hyp s hs).1.le
        (mul_nonneg (hdom s hs).2.2.2.1.le (coldWeight_pos a k s (ζ s)).le)
    have hterm2_nn : 0 ≤ Real.exp (-(d / (4 * k) * ∫ σ in s₀..s, a σ)) *
        ∫ y in (0 : ℝ)..ζ s₀, coldWeight a k s₀ y * |deriv (z s₀) y| :=
      mul_nonneg (Real.exp_pos _).le
        (intervalIntegral.integral_nonneg (by linarith [(hdom s₀ (left_mem_Icc.mpr hs01.le)).2.1])
          fun y _ => mul_nonneg (coldWeight_pos a k s₀ y).le (abs_nonneg _))
    have h1 := mul_le_mul_of_nonneg_right hCL1_le hterm1_nn
    have h2 := mul_le_mul_of_nonneg_right hCL1_0 hterm2_nn
    unfold coldWeight at h1 h2 ⊢
    linarith [h1, h2]
  · -- Conjunct 2: independent `r = ∞` (`coldSupNorm`) conclusion
    intro Finf hFinf hFinf_hyp s hs
    obtain ⟨_, hzx_c, _, _, _, _, _, _, _, _, _, _, _⟩ := smooth_pde_partials hU hz
    set S₀ := ThermoBlowup.Dyn.coldSupNorm (a s₀) k (ζ s₀) (deriv (z s₀))
    have hbdd0 : BddAbove ((fun x => Real.exp (-(a s₀ * x ^ 2 / (2 * k))) * |deriv (z s₀) x|) '' Icc 0 (ζ s₀)) := by
      have hc : ContinuousOn (fun x => Real.exp (-(a s₀ * x ^ 2 / (2 * k))) * |deriv (z s₀) x|) (Icc 0 (ζ s₀)) :=
        (coldWeight_continuous_x a k s₀).continuousOn.mul
          (ContinuousOn.comp (g := Function.uncurry fun t x => deriv (z t) x) (f := fun x : ℝ => (s₀, x))
            hzx_c (continuousOn_const.prodMk continuousOn_id)
            (fun x hx => hsub ⟨left_mem_Icc.mpr hs01.le, hx⟩)).abs
      exact (isCompact_Icc.image_of_continuousOn hc).bddAbove
    have hS₀_le : ∀ y ∈ Icc 0 (ζ s₀), coldWeight a k s₀ y * |deriv (z s₀) y| ≤ S₀ := fun y hy =>
      le_csSup hbdd0 ⟨y, hy, rfl⟩
    have hcore := coldgradv5_sup_core (S₀ := S₀) hd hdk hs01 ha₀2 hthresh hU hsub hz
      ha hζ hH hFinf hA hε
      (fun t ht => ⟨(hdom t ht).1, (hdom t ht).2.1, (hdom t ht).2.2.1, (hdom t ht).2.2.2.1, (hFinf_hyp t ht).1⟩)
      (fun t ht => (hdom t ht).2.2.2.2)
      (fun t ht => (hFinf_hyp t ht).2.1)
      hG_eq
      (fun t ht => (hbdry t ht).1) (fun t ht => (hbdry t ht).2)
      (fun t ht x hx => (hFinf_hyp t ht).2.2 x hx) hS₀_le s hs
    have hne : ((fun x => Real.exp (-(a s * x ^ 2 / (2 * k))) * |deriv (z s) x|) '' Icc 0 (ζ s)).Nonempty :=
      ⟨_, ⟨0, ⟨le_rfl, by linarith [(hdom s hs).2.1]⟩, rfl⟩⟩
    unfold ThermoBlowup.Dyn.coldSupNorm
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    refine (hcore x hx).trans ?_
    have hCsup_le : smoothSupConst d k * a s ≤ N.eval (a s) := by
      rw [hNeval]
      have h1 : smoothSupConst d k ≤ C := le_max_left _ _
      have has_nn : 0 ≤ a s := by linarith [(hdom s hs).1]
      nlinarith
    have hCsup_0 : smoothSupConst d k * a s₀ ≤ N.eval (a s₀) := by
      rw [hNeval]
      have h1 : smoothSupConst d k ≤ C := le_max_left _ _
      have ha0_nn : 0 ≤ a s₀ := by linarith [(hdom s₀ (left_mem_Icc.mpr hs01.le)).1]
      nlinarith
    have hS₀_nn : 0 ≤ S₀ :=
      le_trans (mul_nonneg (coldWeight_pos a k s₀ 0).le (abs_nonneg _))
        (hS₀_le 0 ⟨le_rfl, by linarith [(hdom s₀ (left_mem_Icc.mpr hs01.le)).2.1]⟩)
    have hterm1_nn : 0 ≤ Finf s + H s * coldWeight a k s (ζ s) :=
      add_nonneg (hFinf_hyp s hs).1.le
        (mul_nonneg (hdom s hs).2.2.2.1.le (coldWeight_pos a k s (ζ s)).le)
    have hterm2_nn : 0 ≤ Real.exp (-(d / (4 * k) * ∫ σ in s₀..s, a σ)) * S₀ :=
      mul_nonneg (Real.exp_pos _).le hS₀_nn
    have h1 := mul_le_mul_of_nonneg_right hCsup_le hterm1_nn
    have h2 := mul_le_mul_of_nonneg_right hCsup_0 hterm2_nn
    unfold coldWeight at h1 h2 ⊢
    linarith [h1, h2]

end ThermoBlowup.GradTransport
