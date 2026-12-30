/-
Copyright (c) 2026. All rights reserved.

# The forward representation along the chart

* `rem_local`, `fcol_local`: near every interior time the projected field `R` and the scaling column, read in
  `X_s²`, have bounded norms, time derivatives and images under `𝓛_s`;
* `forcing_bdd`: the frozen forcing is bounded on compact subintervals;
* **`fimiv7_unstableODE_split`**: equation `(fimiv7:split)`.
-/
import ThermoBlowup.ExactFrozen

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold

/-! ### Local bounds -/

/-- Local bounds on a compact set give a uniform bound. -/
lemma bdd_of_locally {S : Set ℝ} (hS : IsCompact S) {P : ℝ → ℝ → Prop}
    (mono : ∀ t K K', K ≤ K' → P t K → P t K') (hloc : ∀ t₀ ∈ S, ∃ K, ∀ᶠ t in 𝓝 t₀, P t K) :
    ∃ K, ∀ t ∈ S, P t K := by
  refine hS.induction_on (p := fun A => ∃ K, ∀ t ∈ A, P t K) ⟨0, fun t ht => absurd ht (notMem_empty t)⟩
    (fun A B hAB ⟨K, hK⟩ => ⟨K, fun t ht => hK t (hAB ht)⟩)
    (fun A B ⟨K, hK⟩ ⟨K', hK'⟩ => ⟨max K K', fun t ht => ?_⟩) fun t₀ ht₀ => ?_
  · rcases ht with h | h
    · exact mono t K _ (le_max_left _ _) (hK t h)
    · exact mono t K' _ (le_max_right _ _) (hK' t h)
  · obtain ⟨K, hK⟩ := hloc t₀ ht₀
    exact ⟨{t | P t K}, mem_nhdsWithin_of_mem_nhds hK, K, fun t ht => ht⟩

/-- **The realized operator on classical pairs with a polynomial envelope.** -/
theorem linOp_env {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ β₁ : ℝ, ∀ β, β₁ < β →
    ∀ D : ProfileCoupledData ν β (refA ν β), ∃ M : ℝ, 0 ≤ M ∧ ∀ (C : ℝ) (u u₁ u₂ v v₁ v₂ : ℝ → ℝ), 0 ≤ C →
      ClassicalNeumann u u₁ u₂ → ClassicalNeumann v v₁ v₂ →
      (∀ x, 0 ≤ x → (|u x| ≤ C * (1 + x) ^ 4 ∧ |u₁ x| ≤ C * (1 + x) ^ 4 ∧ |u₂ x| ≤ C * (1 + x) ^ 4) ∧
        |v x| ≤ C * (1 + x) ^ 4 ∧ |v₁ x| ≤ C * (1 + x) ^ 4 ∧ |v₂ x| ≤ C * (1 + x) ^ 4) →
      ∀ hm : toX2 (refA ν β) u v ∈ (ouDomain D.ha).prod (ouDomain D.ha),
        ‖D.linOp ⟨toX2 (refA ν β) u v, hm⟩‖ ≤ C * M := by
  obtain ⟨β₁, h1⟩ := prof_env hν
  refine ⟨β₁, fun β hβ D => ?_⟩
  obtain ⟨A, hA, hev⟩ := h1 β hβ
  obtain ⟨qa, qμ, q⟩ := hev.self_of_nhds
  obtain ⟨M, hM, hN⟩ := norm_toX2_le_env D.ha 6
  refine ⟨(1 + 2 * A + 4 * A ^ 2) * M, by positivity, fun C u u₁ u₂ v v₁ v₂ hC cu cv hb hm => ?_⟩
  obtain ⟨-, -, hm', hL⟩ := linOp_classical D cu cv
  have hν1 := hν.1
  have hν2 := hν.2
  have hν0 : 0 < ν := by linarith
  have hνi : |ν⁻¹| ≤ 2 := by
    rw [abs_of_pos (by positivity), inv_le_comm₀ hν0 (by norm_num)]; linarith
  rw [show D.linOp ⟨toX2 (refA ν β) u v, hm⟩ = _ from hL, ← mul_assoc]
  refine hN _ _ _ (by positivity) fun x hx => ?_
  obtain ⟨⟨u0, u1, u2⟩, v0, v1, v2⟩ := hb x hx.le
  obtain ⟨p1, -, -, p4⟩ := q x hx.le
  obtain ⟨d1, d2⟩ := ClassicalNeumann.deriv_eq cu hx
  obtain ⟨d3, d4⟩ := ClassicalNeumann.deriv_eq cv hx
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + x := ⟨_, rfl⟩
  rw [← ht] at u0 u1 u2 v0 v1 v2 p1 ⊢
  have ht1 : 1 ≤ t := by linarith
  have hxt : |x| ≤ t := by rw [abs_of_pos hx]; linarith
  have hE : |profEvalE ν β x| ≤ A := by
    unfold profEvalE; rw [abs_of_pos (Real.exp_pos _)]; exact p4
  have hA0 : 0 ≤ A := by linarith
  have ht0 : 0 ≤ t := by linarith
  have w0 : t ^ 4 ≤ t ^ 6 := pow_le_pow_right₀ ht1 (by norm_num)
  have w1 : t ^ 5 ≤ t ^ 6 := pow_le_pow_right₀ ht1 (by norm_num)
  -- the common pieces
  have b1 := amul (amul qa hxt) u1
  have b1' := amul (amul qa hxt) v1
  have b2 := amul qμ u0
  have b3 := amul p1 v0
  have s1 : A * t * (C * t ^ 4) ≤ A * C * t ^ 6 := by
    calc _ = A * C * t ^ 5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w1 (by positivity)
  have s2 : A * (C * t ^ 4) ≤ A * C * t ^ 6 := by
    calc _ = A * C * t ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w0 (by positivity)
  have s3 : C * t ^ 4 ≤ C * t ^ 6 := mul_le_mul_of_nonneg_left w0 hC
  have s4 : A * t ^ 2 * (C * t ^ 4) = A * C * t ^ 6 := by ring
  have b4 : |u x + Dyn.profF ν β x * v x| ≤ 2 * A * (C * t ^ 6) := by
    have := abs_add_le (u x) (Dyn.profF ν β x * v x)
    rw [s4] at b3
    have h5 : C * t ^ 6 ≤ A * (C * t ^ 6) := le_mul_of_one_le_left (by positivity) hA
    linarith [show A * C * t ^ 6 = A * (C * t ^ 6) by ring]
  have b5 := amul hE b4
  have e5 : A * (2 * A * (C * t ^ 6)) = 2 * A ^ 2 * (C * t ^ 6) := by ring
  rw [e5] at b5
  have etot : C * (1 + 2 * A + 4 * A ^ 2) * t ^ 6 = C * t ^ 6 + 2 * (A * C * t ^ 6) +
      4 * A ^ 2 * (C * t ^ 6) := by ring
  have z1 : 0 ≤ A ^ 2 * (C * t ^ 6) := by positivity
  have z2 : 0 ≤ A * C * t ^ 6 := by positivity
  constructor
  · unfold linOpPtU
    rw [d1, d2, etot]
    have c1 : |ν * u₂ x| ≤ C * t ^ 6 := by
      rw [abs_mul, abs_of_pos hν0]
      calc ν * |u₂ x| ≤ 1 * |u₂ x| := mul_le_mul_of_nonneg_right hν2 (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; linarith
    have q1 := abs_sub (ν * u₂ x - refA ν β * x * u₁ x + refMu ν β * u x)
      (profEvalE ν β x * (u x + Dyn.profF ν β x * v x))
    have q2 := abs_add_le (ν * u₂ x - refA ν β * x * u₁ x) (refMu ν β * u x)
    have q3 := abs_sub (ν * u₂ x) (refA ν β * x * u₁ x)
    linarith
  · unfold linOpPtV
    rw [d3, d4, etot]
    have b6 := amul hνi b5
    have e6 : 2 * (2 * A ^ 2 * (C * t ^ 6)) = 4 * A ^ 2 * (C * t ^ 6) := by ring
    rw [e6, ← mul_assoc] at b6
    have q1 := abs_add_le (v₂ x - refA ν β * x * v₁ x)
      (ν⁻¹ * profEvalE ν β x * (u x + Dyn.profF ν β x * v x))
    have q3 := abs_sub (v₂ x) (refA ν β * x * v₁ x)
    linarith

section Local

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- The three local bounds of a curve `x(t)` in `X_β²`: norm, derivative, image under `𝓛_β`. -/
def LocB {β : ℝ} (D : ProfileCoupledData ν β (refA ν β)) (x : ℝ → H2Space (refA ν β)) (K : ℝ) (t : ℝ) : Prop :=
  ‖x t‖ ≤ K ∧ DifferentiableAt ℝ x t ∧ ‖deriv x t‖ ≤ K ∧
    ∃ hm : x t ∈ (ouDomain D.ha).prod (ouDomain D.ha), ‖D.linOp ⟨x t, hm⟩‖ ≤ K

lemma LocB.mono {β : ℝ} {D : ProfileCoupledData ν β (refA ν β)} {x : ℝ → H2Space (refA ν β)} {K K' t : ℝ}
    (h : LocB D x K t) (hK : K ≤ K') : LocB D x K' t :=
  ⟨h.1.trans hK, h.2.1, h.2.2.1.trans hK, h.2.2.2.choose, h.2.2.2.choose_spec.trans hK⟩

lemma LocB.congr {β : ℝ} {D : ProfileCoupledData ν β (refA ν β)} {x x' : ℝ → H2Space (refA ν β)} {K t : ℝ}
    (h : LocB D x K t) (he : x' =ᶠ[𝓝 t] x) : LocB D x' K t := by
  have e0 := he.self_of_nhds
  obtain ⟨h1, h2, h3, hm, h4⟩ := h
  refine ⟨by rw [e0]; exact h1, h2.congr_of_eventuallyEq he, by rw [he.deriv_eq]; exact h3,
    by rw [e0]; exact hm, ?_⟩
  have e : (⟨x' t, by rw [e0]; exact hm⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) = ⟨x t, hm⟩ :=
    Subtype.ext e0
  rw [e]; exact h4

lemma LocB.sub {β : ℝ} {D : ProfileCoupledData ν β (refA ν β)} {x x' : ℝ → H2Space (refA ν β)} {K K' t : ℝ}
    (h : LocB D x K t) (h' : LocB D x' K' t) : LocB D (fun r => x r - x' r) (K + K') t := by
  obtain ⟨h1, h2, h3, hm, h4⟩ := h
  obtain ⟨k1, k2, k3, km, k4⟩ := h'
  refine ⟨(norm_sub_le _ _).trans (add_le_add h1 k1), h2.sub k2, ?_, Submodule.sub_mem _ hm km, ?_⟩
  · have e : deriv (fun r => x r - x' r) t = deriv x t - deriv x' t :=
      (h2.hasDerivAt.sub k2.hasDerivAt).deriv
    rw [e]; exact (norm_sub_le _ _).trans (add_le_add h3 k3)
  · have e : (⟨x t - x' t, Submodule.sub_mem _ hm km⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) =
      ⟨x t, hm⟩ - ⟨x' t, km⟩ := rfl
    rw [e, map_sub]; exact (norm_sub_le _ _).trans (add_le_add h4 k4)

/-- Multiplication by a differentiable scalar. -/
lemma LocB.smul {β : ℝ} {D : ProfileCoupledData ν β (refA ν β)} {x : ℝ → H2Space (refA ν β)} {K t : ℝ}
    (h : LocB D x K t) {q : ℝ → ℂ} {q' : ℂ} {B B' : ℝ} (hq : HasDerivAt q q' t) (b : ‖q t‖ ≤ B)
    (b' : ‖q'‖ ≤ B') : LocB D (fun r => q r • x r) ((B + B') * K) t := by
  obtain ⟨h1, h2, h3, hm, h4⟩ := h
  have hK : 0 ≤ K := (norm_nonneg _).trans h1
  have hB : 0 ≤ B := (norm_nonneg _).trans b
  have hB' : 0 ≤ B' := (norm_nonneg _).trans b'
  have hd := hq.smul h2.hasDerivAt
  refine ⟨?_, hd.differentiableAt, ?_, Submodule.smul_mem _ _ hm, ?_⟩
  · rw [norm_smul]
    calc _ ≤ B * K := mul_le_mul b h1 (norm_nonneg _) hB
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hK
  · rw [show deriv (fun r => q r • x r) t = _ from hd.deriv]
    calc _ ≤ ‖q t • deriv x t‖ + ‖q' • x t‖ := norm_add_le _ _
      _ ≤ B * K + B' * K := by
          rw [norm_smul, norm_smul]
          exact add_le_add (mul_le_mul b h3 (norm_nonneg _) hB) (mul_le_mul b' h1 (norm_nonneg _) hB')
      _ = _ := by ring
  · have e : (⟨q t • x t, Submodule.smul_mem _ _ hm⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) =
      q t • ⟨x t, hm⟩ := rfl
    rw [e, map_smul, norm_smul]
    calc _ ≤ B * K := mul_le_mul b h4 (norm_nonneg _) hB
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hK

/-- Continuous functions are bounded near a point. -/
lemma bdd_nhds {X : Type*} [NormedAddCommGroup X] {f : ℝ → X} {t₀ : ℝ} (hf : ContinuousAt f t₀) :
    ∀ᶠ t in 𝓝 t₀, ‖f t‖ ≤ ‖f t₀‖ + 1 := by
  filter_upwards [hf.norm.eventually (gt_mem_nhds (show ‖f t₀‖ < ‖f t₀‖ + 1 by linarith))] with t ht
  exact ht.le

/-- **The scaling column along the chart** is locally bounded in the sense of `LocB`. -/
theorem fcol_local (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj}
      {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ → ∀ t₀ ∈ Ioo s₀ s₁, ∀ {β : ℝ}, β₁ < β →
      ∀ D : ProfileCoupledData ν β (refA ν β), ∃ K : ℝ, ∀ᶠ t in 𝓝 t₀,
        LocB D (fun r => refColAt ν (y.β r) (refA ν β)) K t := by
  obtain ⟨β₁, h1⟩ := linOp_env hν
  obtain ⟨β₂, h2⟩ := Fa_env hν
  obtain ⟨CF, β₃, -, -, -, -, h3⟩ := scaling_column_C1 hν
  obtain ⟨β₄, hβ₄, h4⟩ := chart_scalars_C1 hν hρ
  refine ⟨max (max β₁ β₂) (max β₃ β₄), lt_of_lt_of_le hβ₄ ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ H t₀ ht₀ β hβ D
  have B : ∀ t ∈ Ioo s₀ s₁, (β₁ < y.β t ∧ β₂ < y.β t) ∧ β₃ < y.β t ∧ β₄ < y.β t := fun t ht => by
    have := (H.large t ht).1
    simp only [max_lt_iff] at this
    exact this
  simp only [max_lt_iff] at hβ
  obtain ⟨cE, -⟩ := h4 H.ctx H.dh fun t ht => ⟨(B t ht).2.2, (H.large t ht).2⟩
  have hnb : Ioo s₀ s₁ ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  obtain ⟨M, hM, hN⟩ := h1 β hβ.1.1 D
  obtain ⟨M', hM', hN'⟩ := norm_toX2_le_env D.ha 4
  obtain ⟨C, hC, hF⟩ := h2 (y.β t₀) (B t₀ ht₀).1.2
  have hF' := (H.contβ ht₀).eventually hF
  have ce : ContinuousAt (fun t => (y.state t).speedE ν ρ) t₀ := cE.continuousAt hnb
  have hC0 : 0 ≤ C := by linarith
  refine ⟨C * M + C * M' + (‖(y.state t₀).speedE ν ρ‖ + 1) * (C * M'), ?_⟩
  filter_upwards [hF', bdd_nhds ce, hnb] with t q1 q2 ht
  obtain ⟨u₁, u₂, v₁, v₂, cu, cv, k⟩ := q1
  have z0 : 0 ≤ C * M := by positivity
  have z1 : 0 ≤ C * M' := by positivity
  have z2 : 0 ≤ (‖(y.state t₀).speedE ν ρ‖ + 1) * (C * M') := by positivity
  have hm : refColAt ν (y.β t) (refA ν β) ∈ (ouDomain D.ha).prod (ouDomain D.ha) := toX2_mem_dom D.ha cu cv
  have hd : HasDerivAt (fun r => refColAt ν (y.β r) (refA ν β))
      (((y.state t).speedE ν ρ) • toX2 (refA ν β) (refFaDotU ν (y.β t)) (refFaDotV ν (y.β t))) t := by
    have hβ0 : 0 < y.β t := by linarith [(B t ht).2.2]
    have dβ : HasDerivAt y.β (y.β t * (y.state t).speedE ν ρ) t := H.ctx.dβ t ht
    refine (HasDerivAt.scomp (g₁ := fun r => refColAt ν r (refA ν β)) t (h3 _ D.ha (y.β t) (B t ht).2.1).1
      dβ).congr_deriv ?_
    rw [smul_smul, show y.β t * (y.state t).speedE ν ρ * (y.β t)⁻¹ = (y.state t).speedE ν ρ by field_simp]
  refine ⟨?_, hd.differentiableAt, ?_, hm, ?_⟩
  · have : ‖refColAt ν (y.β t) (refA ν β)‖ ≤ C * M' :=
      hN' C _ _ hC0 fun x hx => ⟨(k x hx.le).1.1, (k x hx.le).2.1.1⟩
    linarith
  · rw [hd.deriv, norm_smul]
    have h5 : ‖toX2 (refA ν β) (refFaDotU ν (y.β t)) (refFaDotV ν (y.β t))‖ ≤ C * M' :=
      hN' C _ _ hC0 fun x hx => ⟨(k x hx.le).2.2.1.1, (k x hx.le).2.2.1.2⟩
    have := mul_le_mul q2 h5 (norm_nonneg _) (by positivity)
    linarith
  · have : ‖D.linOp ⟨refColAt ν (y.β t) (refA ν β), hm⟩‖ ≤ C * M :=
      hN C _ _ _ _ _ _ hC0 cu cv (fun x hx => ⟨(k x hx).1, (k x hx).2.1⟩) hm
    linarith

/-- **The augmented field along the chart** is locally bounded in the sense of `LocB`, in every `X_β²`; the
time derivative is also bounded in `L²(e^{−a₀x²/2})²`. -/
theorem aug_local (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj}
      {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ → ∀ t₀ ∈ Ioo s₀ s₁,
      (∀ {β : ℝ}, β₁ < β → ∀ D : ProfileCoupledData ν β (refA ν β), ∃ K : ℝ, ∀ᶠ t in 𝓝 t₀,
        LocB D (fun r => toX2 (refA ν β) ((y.state r).augUu ν ρ χ F) ((y.state r).augUv ν ρ χ T)) K t) ∧
      ∀ b : ℝ, 0 < b → ∃ K : ℝ, ∀ᶠ t in 𝓝 t₀,
        ‖toX2 b ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T)‖ ≤ K ∧
        ∃ U', HasDerivAt (fun r => toX2 b ((y.state r).augUu ν ρ χ F) ((y.state r).augUv ν ρ χ T)) U' t ∧
          ‖U'‖ ≤ K := by
  obtain ⟨β₁, h1⟩ := linOp_env hν
  obtain ⟨β₂, hβ₂, h2⟩ := aug_env hν hρ
  obtain ⟨β₃, -, h3⟩ := aug_field_curve hν hρ
  refine ⟨max β₁ (max β₂ β₃), lt_of_lt_of_le hβ₂ ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ H t₀ ht₀
  have H2 := H.mono ((le_max_left β₂ β₃).trans (le_max_right β₁ _))
  have H3 := H.mono ((le_max_right β₂ β₃).trans (le_max_right β₁ _))
  have hnb : Ioo s₀ s₁ ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  obtain ⟨C, hC, hev⟩ := h2 H2 t₀ ht₀
  have second : ∀ b : ℝ, 0 < b → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝 t₀,
      ‖toX2 b ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T)‖ ≤ K ∧
      ∃ U', HasDerivAt (fun r => toX2 b ((y.state r).augUu ν ρ χ F) ((y.state r).augUv ν ρ χ T)) U' t ∧
        ‖U'‖ ≤ K := by
    intro b hb
    obtain ⟨M', hM', hN'⟩ := norm_toX2_le_env hb 4
    refine ⟨C * M', by positivity, ?_⟩
    filter_upwards [hev, hnb] with t q1 ht
    obtain ⟨u₁, u₂, v₁, v₂, cu, cv, k⟩ := q1
    exact ⟨hN' C _ _ hC fun x hx => ⟨(k x hx.le).1.1, (k x hx.le).2.1.1⟩, _,
      (h3 H3.cut H3.ctx H3.dh H3.large t ht b hb).1,
      hN' C _ _ hC fun x hx => ⟨(k x hx.le).2.2.1, (k x hx.le).2.2.2⟩⟩
  refine ⟨fun {β} hβ D => ?_, fun b hb => ⟨_, (second b hb).choose_spec.2⟩⟩
  simp only [max_lt_iff] at hβ
  obtain ⟨M, hM, hN⟩ := h1 β hβ.1 D
  obtain ⟨K, hK, hev2⟩ := second (refA ν β) D.ha
  refine ⟨K + C * M, ?_⟩
  filter_upwards [hev, hev2] with t q1 q2
  obtain ⟨u₁, u₂, v₁, v₂, cu, cv, k⟩ := q1
  obtain ⟨n1, U', dU, n2⟩ := q2
  have z0 : 0 ≤ C * M := by positivity
  refine ⟨by linarith, dU.differentiableAt, by rw [dU.deriv]; linarith, toX2_mem_dom D.ha cu cv, ?_⟩
  have := hN C _ _ _ _ _ _ hC cu cv (fun x hx => ⟨(k x hx).1, (k x hx).2.1⟩) (toX2_mem_dom D.ha cu cv)
  linarith

/-- A differentiable curve in the fixed domain of `X²_{β₀}`, included into `X_β²`. -/
lemma col_locB {β₀ β : ℝ} {D₀ : ProfileCoupledData ν β₀ (refA ν β₀)} {D : ProfileCoupledData ν β (refA ν β)}
    (hab : refA ν β₀ ≤ refA ν β)
    (hop : ∀ w : dom0Submodule D₀.ha, ∃ hm : incl2 hab (dom0Incl D₀.ha w) ∈ (ouDomain D.ha).prod (ouDomain D.ha),
      D.linOp ⟨_, hm⟩ = incl2 hab (opDom D₀ β w))
    {N₁ N₂ : ℝ} (n1 : 0 ≤ N₁) (n2 : 0 ≤ N₂) (hN₁ : ∀ w, ‖incl2 hab (dom0Incl D₀.ha w)‖ ≤ N₁ * ‖w‖)
    (hN₂ : ∀ w, ‖incl2 hab (opDom D₀ β w)‖ ≤ N₂ * ‖w‖)
    {w : ℝ → dom0Submodule D₀.ha} {w' : dom0Submodule D₀.ha} {t B B' : ℝ} (hw : HasDerivAt w w' t)
    (b : ‖w t‖ ≤ B) (b' : ‖w'‖ ≤ B') :
    LocB D (fun r => incl2 hab (dom0Incl D₀.ha (w r))) ((N₁ + N₂) * (B + B')) t := by
  have hB : 0 ≤ B := (norm_nonneg _).trans b
  have hB' : 0 ≤ B' := (norm_nonneg _).trans b'
  have e : (N₁ + N₂) * (B + B') = N₁ * B + N₁ * B' + N₂ * B + N₂ * B' := by ring
  have z1 : 0 ≤ N₁ * B := mul_nonneg n1 hB
  have z2 : 0 ≤ N₁ * B' := mul_nonneg n1 hB'
  have z3 : 0 ≤ N₂ * B := mul_nonneg n2 hB
  have z4 : 0 ≤ N₂ * B' := mul_nonneg n2 hB'
  have hd : HasDerivAt (fun r => incl2 hab (dom0Incl D₀.ha (w r))) (incl2 hab (dom0Incl D₀.ha w')) t :=
    hasDerivAt_clm_const (T := incl2 hab) (hasDerivAt_clm_const (T := dom0Incl D₀.ha) hw)
  obtain ⟨hm, hL⟩ := hop (w t)
  have h1 := (hN₁ (w t)).trans (mul_le_mul_of_nonneg_left b n1)
  have h2 := (hN₁ w').trans (mul_le_mul_of_nonneg_left b' n1)
  have h3 := (hN₂ (w t)).trans (mul_le_mul_of_nonneg_left b n2)
  rw [e]
  refine ⟨h1.trans (by linarith), hd.differentiableAt, ?_, hm, ?_⟩
  · rw [hd.deriv]; exact h2.trans (by linarith)
  · rw [hL]; exact h3.trans (by linarith)

set_option maxHeartbeats 1600000 in
/-- **The projected field along the chart, read in `X_β²`**, is locally bounded in the sense of `LocB`. -/
theorem rem_local (h : IsNamed PF lam) (G : SmoothModes PF lam) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj}
      {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ → ∀ t₀ ∈ Ioo s₀ s₁,
      ∀ (_ : βmin ≤ y.β t₀) {β : ℝ}, β₁ < β → ∀ (D : ProfileCoupledData ν β (refA ν β)),
        refA ν (y.β t₀) ≤ refA ν β → ∃ K : ℝ, ∀ᶠ t in 𝓝 t₀,
          LocB D (remCurve PF ρ χ F T y (refA ν β)) K t := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, h1⟩ := fixedOp_up hνI
  obtain ⟨β₂, -, h2⟩ := chart_scalars_C1 hνI hρ
  obtain ⟨β₃, hβ₃, h3⟩ := SmoothModes.rem_eq h G
  obtain ⟨β₄, -, h4⟩ := G.coef_eq
  obtain ⟨β₅, -, h5⟩ := aug_local hνI hρ
  obtain ⟨β₆, -, h6⟩ := rem_classical h
  obtain ⟨β₇, h7⟩ := aug_classical
  refine ⟨max (max (max β₁ β₂) (max β₃ β₄)) (max β₅ (max β₆ β₇)),
    hβ₃.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ H t₀ ht₀ h₀ β hβ D hab
  have m1 : max (max β₁ β₂) (max β₃ β₄) ≤ max (max (max β₁ β₂) (max β₃ β₄)) (max β₅ (max β₆ β₇)) :=
    le_max_left _ _
  have m2 : max β₅ (max β₆ β₇) ≤ max (max (max β₁ β₂) (max β₃ β₄)) (max β₅ (max β₆ β₇)) :=
    le_max_right _ _
  have H2 := H.mono (((le_max_right β₁ β₂).trans (le_max_left _ (max β₃ β₄))).trans m1)
  have H3 := H.mono (((le_max_left β₃ β₄).trans (le_max_right (max β₁ β₂) _)).trans m1)
  have H4 := H.mono (((le_max_right β₃ β₄).trans (le_max_right (max β₁ β₂) _)).trans m1)
  have H5 := H.mono ((le_max_left β₅ (max β₆ β₇)).trans m2)
  have H6 := H.mono (((le_max_left β₆ β₇).trans (le_max_right β₅ _)).trans m2)
  have H7 := H.mono (((le_max_right β₆ β₇).trans (le_max_right β₅ _)).trans m2)
  have hnb : Ioo s₀ s₁ ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  have hb0 : G.βs < y.β t₀ := hβ₃.trans_lt (H3.large t₀ ht₀).1
  have hb1 := (H.large t₀ ht₀).1
  simp only [max_lt_iff] at hb1 hβ
  obtain ⟨cE, -⟩ := h2 H2.ctx H2.dh H2.large
  have ha₀ := (PF.coupled (y.β t₀) h₀).ha
  -- the scalars and the derivative of `β`
  have ce : ContinuousAt (fun t => y.β t * (y.state t).speedE ν ρ) t₀ :=
    (H.contβ ht₀).mul (cE.continuousAt hnb)
  have dβ : ∀ t ∈ Ioo s₀ s₁, HasDerivAt y.β (y.β t * (y.state t).speedE ν ρ) t := fun t ht => H.ctx.dβ t ht
  -- the columns
  have hop : ∀ w : dom0Submodule (PF.coupled (y.β t₀) h₀).ha,
      ∃ hm : incl2 hab (dom0Incl (PF.coupled (y.β t₀) h₀).ha w) ∈ (ouDomain D.ha).prod (ouDomain D.ha),
        D.linOp ⟨_, hm⟩ = incl2 hab (opDom (PF.coupled (y.β t₀) h₀) β w) := by
    intro w
    obtain ⟨hm, e⟩ := h1 (y.β t₀) hb1.1.1.1.le β hβ.1.1.1.le (PF.coupled (y.β t₀) h₀) D hab
      (dom0ToDom (PF.coupled (y.β t₀) h₀).ha w)
    exact ⟨hm, by rw [opDom_apply]; exact e⟩
  obtain ⟨N₁, n1, hN₁⟩ : ∃ N : ℝ, 0 ≤ N ∧
      ∀ w, ‖incl2 hab (dom0Incl (PF.coupled (y.β t₀) h₀).ha w)‖ ≤ N * ‖w‖ :=
    ⟨‖incl2 hab‖ * ‖dom0Incl (PF.coupled (y.β t₀) h₀).ha‖, by positivity, fun w => by
      rw [mul_assoc]
      exact ((incl2 hab).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))⟩
  obtain ⟨N₂, n2, hN₂⟩ : ∃ N : ℝ, 0 ≤ N ∧
      ∀ w, ‖incl2 hab (opDom (PF.coupled (y.β t₀) h₀) β w)‖ ≤ N * ‖w‖ :=
    ⟨‖incl2 hab‖ * ‖opDom (PF.coupled (y.β t₀) h₀) β‖, by positivity, fun w => by
      rw [mul_assoc]
      exact ((incl2 hab).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))⟩
  have hcol : ∀ i, ∃ K : ℝ, ∀ᶠ t in 𝓝 t₀, LocB D (fun r => incl2 hab
      (dom0Incl (PF.coupled (y.β t₀) h₀).ha (G.Φ i (y.β t₀) h₀ (y.β r)))) K t := by
    intro i
    have q1 := eventually_of_contDiffAt_one (G.Φ_C1 i (y.β t₀) h₀ hb0)
    have c1 : ContinuousAt (fun t => G.Φ i (y.β t₀) h₀ (y.β t)) t₀ :=
      ContinuousAt.comp (f := y.β) (x := t₀) (g := G.Φ i (y.β t₀) h₀)
        (G.Φ_C1 i (y.β t₀) h₀ hb0).continuousAt (H.contβ ht₀)
    have c2 : ContinuousAt (fun t => deriv (G.Φ i (y.β t₀) h₀) (y.β t)) t₀ :=
      ContinuousAt.comp (f := y.β) (x := t₀) (g := deriv (G.Φ i (y.β t₀) h₀)) q1.self_of_nhds.2 (H.contβ ht₀)
    have c3 : ContinuousAt (fun t => (y.β t * (y.state t).speedE ν ρ) •
        deriv (G.Φ i (y.β t₀) h₀) (y.β t)) t₀ := ce.smul c2
    refine ⟨(N₁ + N₂) * ((‖G.Φ i (y.β t₀) h₀ (y.β t₀)‖ + 1) +
      (‖(y.β t₀ * (y.state t₀).speedE ν ρ) • deriv (G.Φ i (y.β t₀) h₀) (y.β t₀)‖ + 1)), ?_⟩
    filter_upwards [(H.contβ ht₀).eventually q1, bdd_nhds c1, bdd_nhds c3, hnb] with t r1 r2 r3 ht
    exact col_locB hab hop n1 n2 hN₁ hN₂ (HasDerivAt.scomp t r1.1 (dβ t ht)) r2 r3
  -- the coefficients
  have hcoef : ∀ i, ∃ B B' : ℝ, ∀ᶠ t in 𝓝 t₀, ∃ q' : ℂ,
      HasDerivAt (fun r => ((G.coef ρ χ F T y i r : ℝ) : ℂ)) q' t ∧
        ‖((G.coef ρ χ F T y i t : ℝ) : ℂ)‖ ≤ B ∧ ‖q'‖ ≤ B' := by
    intro i
    have q1 := eventually_of_contDiffAt_one (G.Ψ_C1 i (y.β t₀) h₀ hb0)
    have c1 : ContinuousAt (fun t => G.Ψ i (y.β t₀) h₀ (y.β t)) t₀ :=
      ContinuousAt.comp (f := y.β) (x := t₀) (g := G.Ψ i (y.β t₀) h₀)
        (G.Ψ_C1 i (y.β t₀) h₀ hb0).continuousAt (H.contβ ht₀)
    have c2 : ContinuousAt (fun t => deriv (G.Ψ i (y.β t₀) h₀) (y.β t)) t₀ :=
      ContinuousAt.comp (f := y.β) (x := t₀) (g := deriv (G.Ψ i (y.β t₀) h₀)) q1.self_of_nhds.2 (H.contβ ht₀)
    have c3 : ContinuousAt (fun t => (y.β t * (y.state t).speedE ν ρ) •
        deriv (G.Ψ i (y.β t₀) h₀) (y.β t)) t₀ := ce.smul c2
    obtain ⟨K, hK⟩ := (h5 H5 t₀ ht₀).2 (refA ν (y.β t₀)) ha₀
    refine ⟨(‖G.Ψ i (y.β t₀) h₀ (y.β t₀)‖ + 1) * K,
      (‖(y.β t₀ * (y.state t₀).speedE ν ρ) • deriv (G.Ψ i (y.β t₀) h₀) (y.β t₀)‖ + 1) * K +
        (‖G.Ψ i (y.β t₀) h₀ (y.β t₀)‖ + 1) * K, ?_⟩
    filter_upwards [(h4 H4 t₀ ht₀ h₀ i).eventually_nhds, (H.contβ ht₀).eventually q1, bdd_nhds c1, bdd_nhds c3,
      hK, hnb] with t e1 r1 r2 r3 r4 ht
    obtain ⟨n1, U', dU, n2⟩ := r4
    have dΨ : HasDerivAt (fun r => G.Ψ i (y.β t₀) h₀ (y.β r))
        ((y.β t * (y.state t).speedE ν ρ) • deriv (G.Ψ i (y.β t₀) h₀) (y.β t)) t :=
      HasDerivAt.scomp t r1.1 (dβ t ht)
    refine ⟨_, (hasDerivAt_clm_apply dΨ dU).congr_of_eventuallyEq e1, ?_, ?_⟩
    · rw [e1.self_of_nhds]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul r2 n1 (norm_nonneg _) (by positivity))
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul r3 n1 (norm_nonneg _) (by positivity))
      · exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul r2 n2 (norm_nonneg _) (by positivity))
  -- the curve
  have hev : ∀ᶠ r in 𝓝 t₀, remCurve PF ρ χ F T y (refA ν β) r =
      (toX2 (refA ν β) ((y.state r).augUu ν ρ χ F) ((y.state r).augUv ν ρ χ T) -
        ((G.coef ρ χ F T y .weak r : ℝ) : ℂ) • incl2 hab (dom0Incl (PF.coupled (y.β t₀) h₀).ha
          (G.Φ .weak (y.β t₀) h₀ (y.β r)))) -
        ((G.coef ρ χ F T y .amp r : ℝ) : ℂ) • incl2 hab (dom0Incl (PF.coupled (y.β t₀) h₀).ha
          (G.Φ .amp (y.β t₀) h₀ (y.β r))) := by
    filter_upwards [h3 H3 t₀ ht₀ h₀, hnb] with r e1 hr
    have hβr : βmin ≤ y.β r := G.hβs.trans (hβ₃.trans (H3.large r hr).1.le)
    obtain ⟨⟨u₁, u₂, cu⟩, v₁, v₂, cv⟩ := h6 H6 r hr hβr
    obtain ⟨⟨a₁, a₂, ca⟩, b₁, b₂, cb⟩ := h7 ν hνI H7.cut H7.ctx r hr (H7.large r hr).1.le
    have e2 : incl2 hab (remCurve PF ρ χ F T y (refA ν (y.β t₀)) r) =
        remCurve PF ρ χ F T y (refA ν β) r := by
      unfold remCurve
      rw [dite_eq_left hβr, dite_eq_left hβr]
      exact incl2_toX2_classical ha₀ D.ha hab cu cv
    rw [← e2, e1, map_sub, map_sub, map_smul, map_smul, incl2_toX2_classical ha₀ D.ha hab ca cb]
  obtain ⟨K₀, k0⟩ := (h5 H5 t₀ ht₀).1 hβ.2.1 D
  obtain ⟨Ks, ks⟩ := hcol .weak
  obtain ⟨Ka, ka⟩ := hcol .amp
  obtain ⟨Bs, Bs', bs⟩ := hcoef .weak
  obtain ⟨Ba, Ba', ba⟩ := hcoef .amp
  refine ⟨(K₀ + (Bs + Bs') * Ks) + (Ba + Ba') * Ka, ?_⟩
  filter_upwards [hev.eventually_nhds, k0, ks, ka, bs, ba] with t e1 r0 rs ra ⟨q1, d1, n1, n1'⟩ ⟨q2, d2, n2, n2'⟩
  exact LocB.congr ((r0.sub (rs.smul d1 n1 n1')).sub (ra.smul d2 n2 n2')) e1

/-! ### The augmented state -/

/-- `(𝓛 + a)Π` is a bounded operator. -/
lemma cenOp_eq {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) (V : H2Space a) :
    cenOp S V = -(artificialPerturb D.res 0 S.centralRad (a : ℂ) V) := by
  have hPT := (rieszP_mem_T D.hres S.hcentralRad_pos.le S.hcentralCirc
    (D.hres_diff.continuousOn.mono S.hcentralCirc) V).choose_spec
  unfold artificialPerturb cenOp
  show _ = -(-(((2 * π * Complex.I : ℂ)⁻¹ • cInt D.res (fun z => z) 0 S.centralRad) V +
    (a : ℂ) • rieszP D.res 0 S.centralRad V))
  rw [neg_neg]
  congr 1

/-- The frozen augmented operator is controlled by `𝓛w`, `w` and `κ`. -/
lemma augLin_bound {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (X : AugSpace a) (hX : X ∈ augDom D.ha)
      (hw : X.1 ∈ (ouDomain D.ha).prod (ouDomain D.ha)) (K : ℝ), ‖X.1‖ ≤ K → ‖D.linOp ⟨X.1, hw⟩‖ ≤ K →
        ‖X.2‖ ≤ K → ‖S.augLinOp ⟨X, hX⟩‖ ≤ N * K := by
  obtain ⟨Fs, hFs⟩ : ∃ V, V = refColAt ν β a := ⟨_, rfl⟩
  have mF : Fs ∈ (ouDomain D.ha).prod (ouDomain D.ha) := by rw [hFs]; exact S.hFa_dom
  obtain ⟨Nc, hNc⟩ : ∃ N, N = ‖artificialPerturb D.res 0 S.centralRad (a : ℂ)‖ := ⟨_, rfl⟩
  obtain ⟨Nl, hNl⟩ : ∃ N, N = ‖(Dyn.refP ν β : ℂ)‖ * ‖S.ellCLM‖ := ⟨_, rfl⟩
  have n1 : 0 ≤ Nc := by rw [hNc]; exact norm_nonneg _
  have n2 : 0 ≤ Nl := by rw [hNl]; positivity
  have n3 := norm_nonneg Fs
  have n4 := norm_nonneg (D.linOp ⟨Fs, mF⟩)
  refine ⟨(1 + ‖D.linOp ⟨Fs, mF⟩‖ + Nc * (1 + ‖Fs‖) + Nl * ‖Fs‖) + Nl, by positivity,
    fun X hX hw K h1 h2 h3 => ?_⟩
  have hK : 0 ≤ K := (norm_nonneg _).trans h1
  have mρ : X.1 + X.2 • refColAt ν β a ∈ (ouDomain D.ha).prod (ouDomain D.ha) := by
    rw [← hFs]; exact Submodule.add_mem _ hw (Submodule.smul_mem _ _ mF)
  rw [augLinOp_apply S ⟨X, hX⟩ X.1 X.2 rfl rfl mρ, artOp_eq, cenOp_eq]
  have e1 : (⟨X.1 + X.2 • refColAt ν β a, mρ⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) =
      ⟨X.1, hw⟩ + X.2 • ⟨Fs, mF⟩ := Subtype.ext (congrArg (fun V => X.1 + X.2 • V) hFs.symm)
  have e2 : ((⟨X.1 + X.2 • refColAt ν β a, mρ⟩ : (ouDomain D.ha).prod (ouDomain D.ha)) : H2Space a) =
      X.1 + X.2 • Fs := by rw [hFs]
  rw [e2, e1, map_add, map_smul, ← hFs]
  have b0 : ‖X.1 + X.2 • Fs‖ ≤ K * (1 + ‖Fs‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    linarith [mul_le_mul_of_nonneg_right h3 n3]
  have b1 : ‖D.linOp ⟨X.1, hw⟩ + X.2 • D.linOp ⟨Fs, mF⟩‖ ≤ K * (1 + ‖D.linOp ⟨Fs, mF⟩‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    linarith [mul_le_mul_of_nonneg_right h3 n4]
  have b2 : ‖-(artificialPerturb D.res 0 S.centralRad (a : ℂ) (X.1 + X.2 • Fs))‖ ≤ Nc * (K * (1 + ‖Fs‖)) := by
    rw [norm_neg, hNc]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left b0 (norm_nonneg _))
  have b3 : ‖(Dyn.refP ν β : ℂ) * S.ellCLM X.1‖ ≤ Nl * K := by
    rw [norm_mul, hNl, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((S.ellCLM.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))) (norm_nonneg _)
  have z1 : 0 ≤ Nl * K := mul_nonneg n2 hK
  have z2 : 0 ≤ K * (1 + ‖D.linOp ⟨Fs, mF⟩‖) + Nc * (K * (1 + ‖Fs‖)) + Nl * K * ‖Fs‖ := by positivity
  rw [Prod.norm_def]
  refine max_le ?_ (b3.trans ?_)
  · have b4 : ‖((Dyn.refP ν β : ℂ) * S.ellCLM X.1) • Fs‖ ≤ Nl * K * ‖Fs‖ := by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right b3 n3
    have b5 := norm_sub_le (D.linOp ⟨X.1, hw⟩ + X.2 • D.linOp ⟨Fs, mF⟩ -
      -(artificialPerturb D.res 0 S.centralRad (a : ℂ) (X.1 + X.2 • Fs)))
      (((Dyn.refP ν β : ℂ) * S.ellCLM X.1) • Fs)
    have b6 := norm_sub_le (D.linOp ⟨X.1, hw⟩ + X.2 • D.linOp ⟨Fs, mF⟩)
      (-(artificialPerturb D.res 0 S.centralRad (a : ℂ) (X.1 + X.2 • Fs)))
    refine (b5.trans (add_le_add (b6.trans (add_le_add b1 b2)) b4)).trans ?_
    linarith [show (1 + ‖D.linOp ⟨Fs, mF⟩‖ + Nc * (1 + ‖Fs‖) + Nl * ‖Fs‖ + Nl) * K =
      K * (1 + ‖D.linOp ⟨Fs, mF⟩‖) + Nc * (K * (1 + ‖Fs‖)) + Nl * K * ‖Fs‖ + Nl * K by ring]
  · linarith [show (1 + ‖D.linOp ⟨Fs, mF⟩‖ + Nc * (1 + ‖Fs‖) + Nl * ‖Fs‖ + Nl) * K =
      K * (1 + ‖D.linOp ⟨Fs, mF⟩‖) + Nc * (K * (1 + ‖Fs‖)) + Nl * K * ‖Fs‖ + Nl * K by ring]

set_option maxHeartbeats 1600000 in
/-- **The augmented state is locally bounded** with its time derivative and its image under `B_s`. -/
theorem state_local (h : IsNamed PF lam) (G : SmoothModes PF lam) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj}
      {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ →
      (∀ s ∈ Ioo s₀ s₁, ∀ hβ : βmin ≤ y.β s, HasDerivAt y.k ((y.state s).phik PF ρ χ F T hβ) s) →
      ∀ c ∈ Icc s₀ s₁, ∀ t₀ ∈ Ioo s₀ s₁, ∀ (_ : βmin ≤ y.β t₀) {β : ℝ}, β₁ < β → ∀ (hβ : βmin ≤ β),
        refA ν (y.β t₀) ≤ refA ν β → ∃ K : ℝ, ∀ᶠ t in 𝓝 t₀,
          DifferentiableAt ℝ (augCurve PF ρ χ F T y c (refA ν β)) t ∧
          ‖deriv (augCurve PF ρ χ F T y c (refA ν β)) t‖ ≤ K ∧
          ∃ hX : augCurve PF ρ χ F T y c (refA ν β) t ∈ augDom (PF.coupled β hβ).ha,
            ‖(PF.five β hβ).augLinOp ⟨_, hX⟩‖ ≤ K := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hω := PF.hwPin
  obtain ⟨β₁, hβ₁, h1⟩ := rem_local h G hρ
  obtain ⟨β₂, -, h2⟩ := fcol_local hνI hρ
  obtain ⟨β₃, -, h3⟩ := chart_eps_cont hνI hρ
  obtain ⟨β₄, h4⟩ := pinH_C1 hνI hω
  obtain ⟨β₅, -, h5⟩ := rem_classical h
  obtain ⟨β₆, ⟨-, -, hP⟩, -⟩ := scale_locally_bounded hνI
  refine ⟨max (max β₁ β₂) (max (max β₃ β₄) (max β₅ β₆)),
    hβ₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ H Hk c hc t₀ ht₀ h₀ β hβ1 hβ hab
  have m1 : max β₁ β₂ ≤ max (max β₁ β₂) (max (max β₃ β₄) (max β₅ β₆)) := le_max_left _ _
  have m2 : max (max β₃ β₄) (max β₅ β₆) ≤ max (max β₁ β₂) (max (max β₃ β₄) (max β₅ β₆)) := le_max_right _ _
  have H1 := H.mono ((le_max_left β₁ β₂).trans m1)
  have H2 := H.mono ((le_max_right β₁ β₂).trans m1)
  have H3 := H.mono (((le_max_left β₃ β₄).trans (le_max_left _ (max β₅ β₆))).trans m2)
  have H5 := H.mono (((le_max_left β₅ β₆).trans (le_max_right (max β₃ β₄) _)).trans m2)
  have hnb : Ioo s₀ s₁ ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  have hbt := (H.large t₀ ht₀).1
  simp only [max_lt_iff] at hβ1 hbt
  have hb := (PF.coupled β hβ).ha
  obtain ⟨KR, kR⟩ := h1 H1 t₀ ht₀ h₀ hβ1.1.1 (PF.coupled β hβ) hab
  obtain ⟨KF, kF⟩ := h2 H2 t₀ ht₀ hβ1.1.2 (PF.coupled β hβ)
  have cε := h3 H3
  have hεc : ContinuousAt (fun t => (y.state t).eps ν ρ) t₀ := cε.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
  have dJ : ∀ t ∈ Ioo s₀ s₁, HasDerivAt (y.factorJ ν ρ c) ((y.state t).eps ν ρ * y.factorJ ν ρ c t) t :=
    fun t ht => factorJ_deriv cε hc ht
  have hJ0 : ∀ t, 0 < y.factorJ ν ρ c t := fun t => Real.exp_pos _
  -- `J⁻¹` and its derivative
  have dji : ∀ t ∈ Ioo s₀ s₁, HasDerivAt (fun r => ((y.factorJ ν ρ c r)⁻¹ : ℂ))
      (-(((y.state t).eps ν ρ : ℝ) : ℂ) * ((y.factorJ ν ρ c t)⁻¹ : ℂ)) t := by
    intro t ht
    have hJc : ((y.factorJ ν ρ c t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hJ0 t).ne'
    refine ((dJ t ht).ofReal_comp.inv hJc).congr_deriv ?_
    push_cast
    field_simp
  have cj : ContinuousAt (fun r => ((y.factorJ ν ρ c r)⁻¹ : ℂ)) t₀ := (dji t₀ ht₀).continuousAt
  have cj' : ContinuousAt (fun t => -(((y.state t).eps ν ρ : ℝ) : ℂ) * ((y.factorJ ν ρ c t)⁻¹ : ℂ)) t₀ :=
    ((Complex.continuous_ofReal.continuousAt.comp hεc).neg).mul cj
  -- `k` and its derivative
  have hβt : ∀ t ∈ Ioo s₀ s₁, βmin ≤ y.β t := fun t ht => G.hβs.trans (hβ₁.trans (H1.large t ht).1.le)
  have dkc : ∀ t (ht : t ∈ Ioo s₀ s₁), HasDerivAt (fun r => ((y.k r : ℝ) : ℂ))
      (((y.state t).phik PF ρ χ F T (hβt t ht) : ℝ) : ℂ) t := fun t ht => (Hk t ht (hβt t ht)).ofReal_comp
  have ck : ContinuousAt (fun r => ((y.k r : ℝ) : ℂ)) t₀ := (dkc t₀ ht₀).continuousAt
  have cp : ContinuousAt (fun t => pinH ω ν (y.β t) (refA ν β)) t₀ :=
    ContinuousAt.comp (f := y.β) (x := t₀) (g := fun r => pinH ω ν r (refA ν β))
      ((h4 (y.β t₀) hbt.2.1.2).2 _ hb).continuousAt (H.contβ ht₀)
  have cP : ContinuousAt (fun t => (Dyn.refP ν (y.β t) : ℂ)) t₀ :=
    Complex.continuous_ofReal.continuousAt.comp (ContinuousAt.comp (f := y.β) (x := t₀) (g := Dyn.refP ν)
      (hP.contDiffAt (Ici_mem_nhds hbt.2.2.2)).continuousAt (H.contβ ht₀))
  have ephik : ∀ t (ht : t ∈ Ioo s₀ s₁), (((y.state t).phik PF ρ χ F T (hβt t ht) : ℝ) : ℂ) =
      (Dyn.refP ν (y.β t) : ℂ) * (pinH ω ν (y.β t) (refA ν β) (remCurve PF ρ χ F T y (refA ν β) t) -
        ((y.k t : ℝ) : ℂ)) := by
    intro t ht
    obtain ⟨⟨u₁, u₂, cu⟩, v₁, v₂, cv⟩ := h5 H5 t ht (hβt t ht)
    have hbt' := (H.large t ht).1
    simp only [max_lt_iff] at hbt'
    have e1 : remCurve PF ρ χ F T y (refA ν β) t = toX2 (refA ν β)
        ((y.state t).remRu PF ρ χ F T (hβt t ht)) ((y.state t).remRv PF ρ χ F T (hβt t ht)) := by
      unfold remCurve; rw [dite_eq_left (hβt t ht)]
    rw [e1, pinH_toX2 hb hω (h4 (y.β t) hbt'.2.1.2).1 cu cv]
    show ((Dyn.refP ν (y.β t) * (pinFnAt ω ν (y.β t) _ _ - y.k t) : ℝ) : ℂ) = _
    push_cast; rfl
  obtain ⟨Bp, hBp⟩ : ∃ z, z = ‖pinH ω ν (y.β t₀) (refA ν β)‖ + 1 := ⟨_, rfl⟩
  obtain ⟨BP, hBP⟩ : ∃ z, z = ‖(Dyn.refP ν (y.β t₀) : ℂ)‖ + 1 := ⟨_, rfl⟩
  obtain ⟨Bk, hBk⟩ : ∃ z, z = ‖((y.k t₀ : ℝ) : ℂ)‖ + 1 := ⟨_, rfl⟩
  obtain ⟨Bj, hBj⟩ : ∃ z, z = ‖((y.factorJ ν ρ c t₀)⁻¹ : ℂ)‖ + 1 := ⟨_, rfl⟩
  obtain ⟨Bj', hBj'⟩ : ∃ z, z = ‖-(((y.state t₀).eps ν ρ : ℝ) : ℂ) * ((y.factorJ ν ρ c t₀)⁻¹ : ℂ)‖ + 1 :=
    ⟨_, rfl⟩
  obtain ⟨Kw, hKw⟩ : ∃ z, z = (Bj + Bj') * (KR + (Bk + BP * (Bp * KR + Bk)) * KF) := ⟨_, rfl⟩
  obtain ⟨Kκ, hKκ⟩ : ∃ z, z = Bj * Bk + (Bj * (BP * (Bp * KR + Bk)) + Bj' * Bk) := ⟨_, rfl⟩
  obtain ⟨N, hN, hNB⟩ := augLin_bound (PF.five β hβ)
  refine ⟨max (max Kw Kκ) (N * max Kw Kκ), ?_⟩
  filter_upwards [kR, kF, bdd_nhds cp, bdd_nhds cP, bdd_nhds ck, bdd_nhds cj, bdd_nhds cj', hnb] with t rR rF rp
    rP rk rj rj' ht
  rw [← hBp] at rp
  rw [← hBP] at rP
  rw [← hBk] at rk
  rw [← hBj] at rj
  rw [← hBj'] at rj'
  have hKR : 0 ≤ KR := (norm_nonneg _).trans rR.1
  have hBp0 : 0 ≤ Bp := by rw [hBp]; positivity
  have hBP0 : 0 ≤ BP := by rw [hBP]; positivity
  have hBk0 : 0 ≤ Bk := by rw [hBk]; positivity
  have hBj0 : 0 ≤ Bj := by rw [hBj]; positivity
  have hBj'0 : 0 ≤ Bj' := by rw [hBj']; positivity
  have bk' : ‖(((y.state t).phik PF ρ χ F T (hβt t ht) : ℝ) : ℂ)‖ ≤ BP * (Bp * KR + Bk) := by
    rw [ephik t ht, norm_mul]
    refine mul_le_mul rP ((norm_sub_le _ _).trans (add_le_add ?_ rk)) (norm_nonneg _) hBP0
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul rp rR.1 (norm_nonneg _) hBp0)
  -- the field component
  have LW := (rR.sub (rF.smul (dkc t ht) rk bk')).smul (dji t ht) rj rj'
  rw [← hKw] at LW
  obtain ⟨w1, w2, w3, w4, w5⟩ := LW
  -- the scalar component
  have dκ : HasDerivAt (fun r => ((y.k r / y.factorJ ν ρ c r : ℝ) : ℂ))
      (((y.factorJ ν ρ c t)⁻¹ : ℂ) * (((y.state t).phik PF ρ χ F T (hβt t ht) : ℝ) : ℂ) +
        (-(((y.state t).eps ν ρ : ℝ) : ℂ) * ((y.factorJ ν ρ c t)⁻¹ : ℂ)) * ((y.k t : ℝ) : ℂ)) t := by
    have h6 := (dji t ht).mul (dkc t ht)
    refine (h6.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_deriv (by ring)
    show ((y.k r / y.factorJ ν ρ c r : ℝ) : ℂ) = ((y.factorJ ν ρ c r)⁻¹ : ℂ) * ((y.k r : ℝ) : ℂ)
    push_cast; ring
  have dX : HasDerivAt (augCurve PF ρ χ F T y c (refA ν β)) (_, _) t := w2.hasDerivAt.prodMk dκ
  have nκ' := norm_add_le (((y.factorJ ν ρ c t)⁻¹ : ℂ) *
    (((y.state t).phik PF ρ χ F T (hβt t ht) : ℝ) : ℂ))
    ((-(((y.state t).eps ν ρ : ℝ) : ℂ) * ((y.factorJ ν ρ c t)⁻¹ : ℂ)) * ((y.k t : ℝ) : ℂ))
  have nκ1 : ‖((y.factorJ ν ρ c t)⁻¹ : ℂ) * (((y.state t).phik PF ρ χ F T (hβt t ht) : ℝ) : ℂ)‖ ≤
      Bj * (BP * (Bp * KR + Bk)) := by
    rw [norm_mul]; exact mul_le_mul rj bk' (norm_nonneg _) hBj0
  have nκ2 : ‖(-(((y.state t).eps ν ρ : ℝ) : ℂ) * ((y.factorJ ν ρ c t)⁻¹ : ℂ)) * ((y.k t : ℝ) : ℂ)‖ ≤
      Bj' * Bk := by
    rw [norm_mul]; exact mul_le_mul rj' rk (norm_nonneg _) hBj'0
  have nκ : ‖((y.k t / y.factorJ ν ρ c t : ℝ) : ℂ)‖ ≤ Bj * Bk := by
    have e1 : ((y.k t / y.factorJ ν ρ c t : ℝ) : ℂ) = ((y.factorJ ν ρ c t)⁻¹ : ℂ) * ((y.k t : ℝ) : ℂ) := by
      push_cast; ring
    rw [e1, norm_mul]; exact mul_le_mul rj rk (norm_nonneg _) hBj0
  have z1 : 0 ≤ Bj * Bk := mul_nonneg hBj0 hBk0
  have z2 : 0 ≤ Bj * (BP * (Bp * KR + Bk)) + Bj' * Bk := by positivity
  have hXm : augCurve PF ρ χ F T y c (refA ν β) t ∈ augDom (PF.coupled β hβ).ha :=
    Submodule.mem_prod.mpr ⟨w4, Submodule.mem_top⟩
  refine ⟨dX.differentiableAt, ?_, hXm, (hNB _ hXm w4 (max Kw Kκ) (w1.trans (le_max_left _ _))
    (w5.trans (le_max_left _ _)) ((nκ.trans (by rw [hKκ]; linarith)).trans (le_max_right _ _))).trans
      (le_max_right _ _)⟩
  rw [dX.deriv, Prod.norm_def]
  refine (max_le (w3.trans (le_max_left _ _)) (le_trans ?_ (le_max_right Kw Kκ))).trans (le_max_left _ _)
  rw [hKκ]
  exact nκ'.trans (by linarith)

/-! ### The representation -/

open Classical in
/-- **The frozen forcing** `𝔉_s(t) = (H_t + J_st, 0) + (−F_sE_st, E_st)` of Proposition
`fimiv7:representation`, for the output parameter `β = β(s)`; `H_t = J(t)⁻¹H^♮_t`, `J(c₀) = 1`. -/
noncomputable def SmoothModes.frozenForce (G : SmoothModes PF lam) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (c₀ : ℝ) {β : ℝ} (hβ : βmin ≤ β) (t : ℝ) : AugSpace (refA ν β) :=
  if h : ∃ _ : βmin ≤ y.β t, refA ν (y.β t) ≤ refA ν β then
    ((((y.factorJ ν ρ c₀ t)⁻¹ : ℂ) • incl2 h.choose_spec
          (G.Hnat h.choose (toX2 (refA ν (y.β t)) (sourceGUc_u ν ρ χ F T y t) (sourceGUc_v ν ρ χ F T y t))
            (remCurve PF ρ χ F T y (refA ν (y.β t)) t) (((y.state t).speedE ν ρ : ℝ) : ℂ)
            ((G.coef ρ χ F T y .weak t : ℝ) : ℂ) ((G.coef ρ χ F T y .amp t : ℝ) : ℂ)) +
        frozenJ PF ρ y hβ t (augCurve PF ρ χ F T y c₀ (refA ν β) t)) -
      frozenE ω ν ρ y β t (augCurve PF ρ χ F T y c₀ (refA ν β) t) • refColAt ν β (refA ν β),
      frozenE ω ν ρ y β t (augCurve PF ρ χ F T y c₀ (refA ν β) t))
  else 0

/-- `a(β)` is increasing for large `β`. -/
lemma refA_mono_large {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ β₁ : ℝ, ∀ β, β₁ < β → ∀ β', β ≤ β' →
    refA ν β ≤ refA ν β' := by
  obtain ⟨β₁, h1, -, -, h2, -⟩ := scalars_C1 hν
  refine ⟨β₁, fun β hβ β' h => ?_⟩
  have hm : StrictMonoOn (refA ν) (Ioi β₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi β₁) h1.continuousOn fun x hx => ?_
    rw [interior_Ioi] at hx
    exact h2 x hx
  exact hm.monotoneOn hβ (lt_of_lt_of_le hβ h) h

/-- `P⁻` commutes with `B_s` on the domain. -/
lemma projStable_comm {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D)
    (haP : a < Dyn.refP ν β) (hℓ : S.ellCLM (refColAt ν β a) = 1) (X : augDom D.ha) :
    ∃ hm : S.projStable (X : AugSpace a) ∈ augDom D.ha,
      S.augLinOp ⟨_, hm⟩ = S.projStable (S.augLinOp X) := by
  obtain ⟨-, -, -, h4⟩ := five_spectral S haP hℓ
  have hsum : S.projUnstable (X : AugSpace a) =
      ∑ j ∈ unstableModes.attach, S.PsiAug j.1 (X : AugSpace a) • S.PhiAug j.1 := by
    unfold FiveModeData.projUnstable
    rw [sum_apply, ← Finset.sum_attach]
    rfl
  have hsum' : S.projUnstable (S.augLinOp X) =
      ∑ j ∈ unstableModes.attach, S.PsiAug j.1 (S.augLinOp X) • S.PhiAug j.1 := by
    unfold FiveModeData.projUnstable
    rw [sum_apply, ← Finset.sum_attach]
    rfl
  obtain ⟨V, hV⟩ : ∃ V : augDom D.ha, V = X - ∑ j ∈ unstableModes.attach,
      S.PsiAug j.1 (X : AugSpace a) • (⟨S.PhiAug j.1, (h4 j.1 j.2).1.choose⟩ : augDom D.ha) := ⟨_, rfl⟩
  have e0 : (V : AugSpace a) = S.projStable (X : AugSpace a) := by
    show _ = (X : AugSpace a) - S.projUnstable (X : AugSpace a)
    rw [hV, hsum, Submodule.coe_sub, Submodule.coe_sum]
    rfl
  refine ⟨by rw [← e0]; exact V.2, ?_⟩
  have e1 : (⟨S.projStable (X : AugSpace a), by rw [← e0]; exact V.2⟩ : augDom D.ha) = V :=
    Subtype.ext e0.symm
  rw [e1, hV, map_sub, map_sum]
  show _ = S.augLinOp X - S.projUnstable (S.augLinOp X)
  rw [hsum']
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, (h4 j.1 j.2).1.choose_spec, (h4 j.1 j.2).2.1 X, smul_smul, mul_comm]

/-- **The forward representation for one five-mode package**: if `X' = B X + 𝔉` on `(c, s)`, `X` is continuous
on `[c, s]` and `𝔉` is bounded, then `X(s) = e^{B(s−c)}P⁻X(c) + ∫_c^s e^{B(s−t)}P⁻𝔉(t)dt + P⁺X(s)`. -/
theorem five_split {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D)
    (haP : a < Dyn.refP ν β) (hℓ : S.ellCLM (refColAt ν β a) = 1) {X Fc : ℝ → AugSpace a} {c s K : ℝ}
    (hcs : c ≤ s) (hX : ∀ t ∈ Ioo c s, ∃ hX : X t ∈ augDom D.ha,
      HasDerivAt X (S.augLinOp ⟨_, hX⟩ + Fc t) t)
    (hXc : ContinuousOn X (Icc c s)) (hK : ∀ t ∈ Ioo c s, ‖Fc t‖ ≤ K) :
    IntervalIntegrable (fun t => S.augSemigroup (s - t) (S.projStable (Fc t))) volume c s ∧
      X s = S.augSemigroup (s - c) (S.projStable (X c)) +
        (∫ t in c..s, S.augSemigroup (s - t) (S.projStable (Fc t))) + S.projUnstable (X s) := by
  have hDn : Dense ((augDom D.ha : Submodule ℂ (AugSpace a)) : Set (AugSpace a)) :=
    dense_prod_submodule (coupledDomain_dense D.ha) dense_univ
  have huD : ∀ t ∈ Ioo c s, S.projStable (X t) ∈ augDom D.ha := fun t ht => by
    obtain ⟨hX, -⟩ := hX t ht
    exact (projStable_comm S haP hℓ ⟨_, hX⟩).choose
  have hvoc := voc_bdd S.hresB hDn (u := fun t => S.projStable (X t)) (f := fun t => S.projStable (Fc t))
    (K := ‖S.projStable‖ * K) hcs huD (fun t ht => by
      obtain ⟨hX, dX⟩ := hX t ht
      refine (hasDerivAt_clm_const (T := S.projStable) dX).congr_deriv ?_
      rw [map_add]
      congr 1
      exact ((projStable_comm S haP hℓ ⟨_, hX⟩).choose_spec).symm)
    (S.projStable.continuous.comp_continuousOn hXc)
    (fun t ht => (S.projStable.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK t ht) (norm_nonneg _)))
  refine ⟨hvoc.1, ?_⟩
  have hsplit : X s = S.projStable (X s) + S.projUnstable (X s) := by
    show _ = (X s - S.projUnstable (X s)) + S.projUnstable (X s)
    rw [sub_add_cancel]
  have h2 : S.projStable (X s) = S.augSemigroup (s - c) (S.projStable (X c)) +
      ∫ t in c..s, S.augSemigroup (s - t) (S.projStable (Fc t)) := hvoc.2
  rw [← h2]
  exact hsplit

lemma SmoothModes.frozenForce_eq (G : SmoothModes PF lam) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)
    (y : ChartTraj) (c₀ : ℝ) {β : ℝ} (hβ : βmin ≤ β) {t : ℝ} (ht : βmin ≤ y.β t)
    (hab : refA ν (y.β t) ≤ refA ν β) : G.frozenForce ρ χ F T y c₀ hβ t =
    ((((y.factorJ ν ρ c₀ t)⁻¹ : ℂ) • incl2 hab
          (G.Hnat ht (toX2 (refA ν (y.β t)) (sourceGUc_u ν ρ χ F T y t) (sourceGUc_v ν ρ χ F T y t))
            (remCurve PF ρ χ F T y (refA ν (y.β t)) t) (((y.state t).speedE ν ρ : ℝ) : ℂ)
            ((G.coef ρ χ F T y .weak t : ℝ) : ℂ) ((G.coef ρ χ F T y .amp t : ℝ) : ℂ)) +
        frozenJ PF ρ y hβ t (augCurve PF ρ χ F T y c₀ (refA ν β) t)) -
      frozenE ω ν ρ y β t (augCurve PF ρ χ F T y c₀ (refA ν β) t) • refColAt ν β (refA ν β),
      frozenE ω ν ρ y β t (augCurve PF ρ χ F T y c₀ (refA ν β) t)) := by
  unfold SmoothModes.frozenForce
  exact dite_eq_left (show ∃ _ : βmin ≤ y.β t, refA ν (y.β t) ≤ refA ν β from ⟨ht, hab⟩)

/-- `P⁺(W̄_s, k̄_s) = Σ_jζ_j(s)Φ_j` for the state in its own space. -/
lemma state_unstable (h : IsNamed PF lam) (G : SmoothModes PF lam) {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {c₀ s : ℝ} (hβs : βmin ≤ y.β s) (hb : G.βs < y.β s)
    (hq : ∀ j ∈ unstableModes, G.psi j hβs (remCurve PF ρ χ F T y (refA ν (y.β s)) s) =
      ((G.coef ρ χ F T y j s : ℝ) : ℂ)) :
    (PF.five (y.β s) hβs).projUnstable (augCurve PF ρ χ F T y c₀ (refA ν (y.β s)) s) =
      ∑ j ∈ unstableModes, ((G.coef ρ χ F T y j s / y.factorJ ν ρ c₀ s : ℝ) : ℂ) • G.PhiA j hβs := by
  have e1 : augCurve PF ρ χ F T y c₀ (refA ν (y.β s)) s =
      (((y.factorJ ν ρ c₀ s)⁻¹ : ℂ) • remCurve PF ρ χ F T y (refA ν (y.β s)) s -
      ((y.k s / y.factorJ ν ρ c₀ s : ℝ) : ℂ) • refColAt ν (y.β s) (refA ν (y.β s)),
      ((y.k s / y.factorJ ν ρ c₀ s : ℝ) : ℂ)) := by
    refine Prod.ext ?_ rfl
    show ((y.factorJ ν ρ c₀ s)⁻¹ : ℂ) • (remCurve PF ρ χ F T y (refA ν (y.β s)) s -
      ((y.k s : ℝ) : ℂ) • refColAt ν (y.β s) (refA ν (y.β s))) = _
    rw [smul_sub, smul_smul]
    congr 2
    push_cast; ring
  rw [e1, G.projUnstable_eq h hβs hb (PF.five (y.β s) hβs).hP_pos]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_smul, hq j hj, smul_eq_mul]
  congr 1
  push_cast; ring

set_option maxHeartbeats 1600000 in
/-- **Proposition `fimiv7:unstableODE`, equation `(fimiv7:split)`** along the chart of the physical solution.
Let `c₀` be the base time of `J` (`J(c₀) = 1`), `s₀ ≤ c ≤ s < s₁`, and let `β` be nondecreasing. If the state
`X(t) = (W̄_t, k̄_t)`, read in `X_s² × ℂ`, is continuous on `[c, s]` and the forcing is bounded on `(c, s)` (both are
automatic for `c > s₀`, see `split_family`), then
`(W̄, k̄)(s) = e^{B_s(s−c)}P_s⁻(W̄, k̄)(c) + ∫_c^s e^{B_s(s−t)}P_s⁻𝔉_s(t)dt + Σ_jζ_j(s)Φ_j`. -/
theorem split_core (h : IsNamed PF lam) (G : SmoothModes PF lam) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj}
      {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ →
      (∀ s ∈ Ioo s₀ s₁, ∀ hβ : βmin ≤ y.β s, HasDerivAt y.k ((y.state s).phik PF ρ χ F T hβ) s) →
      MonotoneOn y.β (Icc s₀ s₁) → ∀ c₀ ∈ Icc s₀ s₁, ∀ s ∈ Ioo s₀ s₁, ∀ (hs : βmin ≤ y.β s),
      (∀ t ∈ Ioo s₀ s₁, t ≤ s → ∃ hX : augCurve PF ρ χ F T y c₀ (refA ν (y.β s)) t ∈
          augDom (PF.coupled (y.β s) hs).ha,
        HasDerivAt (augCurve PF ρ χ F T y c₀ (refA ν (y.β s)))
          ((PF.five (y.β s) hs).augLinOp ⟨_, hX⟩ + G.frozenForce ρ χ F T y c₀ hs t) t) ∧
      ∀ c ∈ Icc s₀ s, ContinuousOn (augCurve PF ρ χ F T y c₀ (refA ν (y.β s))) (Icc c s) →
        (∃ K, ∀ t ∈ Ioo c s, ‖G.frozenForce ρ χ F T y c₀ hs t‖ ≤ K) →
        IntervalIntegrable (fun t => (PF.five (y.β s) hs).augSemigroup (s - t)
            ((PF.five (y.β s) hs).projStable (G.frozenForce ρ χ F T y c₀ hs t))) volume c s ∧
        augCurve PF ρ χ F T y c₀ (refA ν (y.β s)) s =
          (PF.five (y.β s) hs).augSemigroup (s - c) ((PF.five (y.β s) hs).projStable
              (augCurve PF ρ χ F T y c₀ (refA ν (y.β s)) c)) +
            (∫ t in c..s, (PF.five (y.β s) hs).augSemigroup (s - t)
              ((PF.five (y.β s) hs).projStable (G.frozenForce ρ χ F T y c₀ hs t))) +
            ∑ j ∈ unstableModes, ((G.coef ρ χ F T y j s / y.factorJ ν ρ c₀ s : ℝ) : ℂ) • G.PhiA j hs := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hω := PF.hwPin
  obtain ⟨β₁, hβ₁, h1⟩ := frozen_equation h G hρ
  obtain ⟨β₂, h2⟩ := refA_mono_large hνI
  obtain ⟨β₃, h3⟩ := refColAt_facts hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨β₄, h4⟩ := refA_lt_refP
  obtain ⟨β₅, -, h5⟩ := SmoothModes.unst_deriv h G hρ
  refine ⟨max (max β₁ β₂) (max β₃ (max β₄ β₅)), hβ₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ H Hk hmono c₀ hc₀ s hs hβs
  have H1 := H.mono ((le_max_left β₁ β₂).trans (le_max_left _ (max β₃ (max β₄ β₅))))
  have H5 := H.mono (((le_max_right β₄ β₅).trans (le_max_right β₃ _)).trans (le_max_right (max β₁ β₂) _))
  have hbs := (H.large s hs).1
  simp only [max_lt_iff] at hbs
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hbs
  obtain ⟨-, haP⟩ := h4 (y.β s) b4.le ν hνI
  obtain ⟨-, -, hℓ'⟩ := h3 (y.β s) b3.le ν hνI (PF.coupled (y.β s) hβs).ha
  have hℓ := hℓ' (PF.five (y.β s) hβs).hP_pos
  have hβt : ∀ t ∈ Ioo s₀ s₁, βmin ≤ y.β t := fun t ht => G.hβs.trans (hβ₁.trans (H1.large t ht).1.le)
  have haa : ∀ t ∈ Ioo s₀ s₁, t ≤ s → refA ν (y.β t) ≤ refA ν (y.β s) := fun t ht hts => by
    have hbt := (H.large t ht).1
    simp only [max_lt_iff] at hbt
    exact h2 (y.β t) hbt.1.2 _ (hmono (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs) hts)
  -- the frozen equation
  have hfe : ∀ t ∈ Ioo s₀ s₁, t ≤ s → ∃ hX : augCurve PF ρ χ F T y c₀ (refA ν (y.β s)) t ∈
      augDom (PF.coupled (y.β s) hβs).ha, HasDerivAt (augCurve PF ρ χ F T y c₀ (refA ν (y.β s)))
        ((PF.five (y.β s) hβs).augLinOp ⟨_, hX⟩ + G.frozenForce ρ χ F T y c₀ hβs t) t := by
    intro t ht hts
    obtain ⟨hX, dX⟩ := h1 H1 Hk t ht (hβt t ht) b1 hβs (haa t ht hts) c₀ hc₀ _ _ _ rfl rfl rfl
    refine ⟨hX, ?_⟩
    rw [G.frozenForce_eq ρ χ F T y c₀ hβs (hβt t ht) (haa t ht hts)]
    exact dX
  refine ⟨hfe, fun c hc hXc ⟨K, hK⟩ => ?_⟩
  have hsub : ∀ t ∈ Ioo c s, t ∈ Ioo s₀ s₁ := fun t ht => ⟨lt_of_le_of_lt hc.1 ht.1, ht.2.trans hs.2⟩
  obtain ⟨r1, r2⟩ := five_split (PF.five (y.β s) hβs) haP hℓ hc.2
    (fun t ht => hfe t (hsub t ht) ht.2.le) hXc hK
  refine ⟨r1, ?_⟩
  rw [← state_unstable h G hβs (hβ₁.trans_lt b1) (fun j hj => (h5 H5 s hs hβs j hj _ rfl).1)]
  exact r2

set_option maxHeartbeats 1600000 in
/-- **Equation `(fimiv7:split)` on every closed subinterval of the open chart interval**: for
`s₀ < c ≤ s < s₁` the state is continuous and the frozen forcing is bounded on `[c, s]`, hence the
representation holds with `J(c) = 1`. -/
theorem split_family (h : IsNamed PF lam) (G : SmoothModes PF lam) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, G.βs ≤ β₁ ∧ ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj}
      {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ →
      (∀ s ∈ Ioo s₀ s₁, ∀ hβ : βmin ≤ y.β s, HasDerivAt y.k ((y.state s).phik PF ρ χ F T hβ) s) →
      MonotoneOn y.β (Icc s₀ s₁) → ∀ c₀ ∈ Icc s₀ s₁, ∀ s ∈ Ioo s₀ s₁, ∀ (hs : βmin ≤ y.β s),
      ∀ c ∈ Ioc s₀ s,
        ContinuousOn (augCurve PF ρ χ F T y c₀ (refA ν (y.β s))) (Icc c s) ∧
        (∃ K, ∀ t ∈ Icc c s, ‖G.frozenForce ρ χ F T y c₀ hs t‖ ≤ K) ∧
        IntervalIntegrable (fun t => (PF.five (y.β s) hs).augSemigroup (s - t)
            ((PF.five (y.β s) hs).projStable (G.frozenForce ρ χ F T y c₀ hs t))) volume c s ∧
        augCurve PF ρ χ F T y c₀ (refA ν (y.β s)) s =
          (PF.five (y.β s) hs).augSemigroup (s - c) ((PF.five (y.β s) hs).projStable
              (augCurve PF ρ χ F T y c₀ (refA ν (y.β s)) c)) +
            (∫ t in c..s, (PF.five (y.β s) hs).augSemigroup (s - t)
              ((PF.five (y.β s) hs).projStable (G.frozenForce ρ χ F T y c₀ hs t))) +
            ∑ j ∈ unstableModes, ((G.coef ρ χ F T y j s / y.factorJ ν ρ c₀ s : ℝ) : ℂ) • G.PhiA j hs := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, hβ₁, h1⟩ := split_core h G hρ
  obtain ⟨β₂, -, h2⟩ := state_local h G hρ
  obtain ⟨β₃, h3⟩ := refA_mono_large hνI
  refine ⟨max β₁ (max β₂ β₃), hβ₁.trans (le_max_left _ _), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ H Hk hmono c₀ hc₀ s hs hβs c hc
  have H1 := H.mono (le_max_left β₁ (max β₂ β₃))
  have H2 := H.mono ((le_max_left β₂ β₃).trans (le_max_right β₁ _))
  have hbs := (H.large s hs).1
  simp only [max_lt_iff] at hbs
  obtain ⟨hfe, hrep⟩ := h1 H1 Hk hmono c₀ hc₀ s hs hβs
  have hsub : ∀ t ∈ Icc c s, t ∈ Ioo s₀ s₁ := fun t ht => ⟨lt_of_lt_of_le hc.1 ht.1, lt_of_le_of_lt ht.2 hs.2⟩
  have hβt : ∀ t ∈ Ioo s₀ s₁, βmin ≤ y.β t := fun t ht => G.hβs.trans (hβ₁.trans (H1.large t ht).1.le)
  have hcont : ContinuousOn (augCurve PF ρ χ F T y c₀ (refA ν (y.β s))) (Icc c s) := fun t ht =>
    (hfe t (hsub t ht) ht.2).choose_spec.continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := bdd_of_locally (isCompact_Icc (a := c) (b := s))
    (P := fun t K => t ∈ Icc c s → ‖G.frozenForce ρ χ F T y c₀ hβs t‖ ≤ K)
    (fun t K K' hKK h ht => (h ht).trans hKK) (fun t₀ ht₀ => by
      have hbt := (H.large t₀ (hsub t₀ ht₀)).1
      simp only [max_lt_iff] at hbt
      have hab := h3 (y.β t₀) hbt.2.2 _ (hmono (Ioo_subset_Icc_self (hsub t₀ ht₀)) (Ioo_subset_Icc_self hs)
        ht₀.2)
      obtain ⟨K, hK⟩ := h2 H2 Hk c₀ hc₀ t₀ (hsub t₀ ht₀) (hβt t₀ (hsub t₀ ht₀)) hbs.2.1 hβs hab
      refine ⟨K + K, ?_⟩
      filter_upwards [hK] with t ⟨_, q2, _, q3⟩ ht
      obtain ⟨hX, dX⟩ := hfe t (hsub t ht) ht.2
      have e : G.frozenForce ρ χ F T y c₀ hβs t =
          deriv (augCurve PF ρ χ F T y c₀ (refA ν (y.β s))) t - (PF.five (y.β s) hβs).augLinOp ⟨_, hX⟩ := by
        rw [dX.deriv, add_sub_cancel_left]
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add q2 q3))
  have hK' : ∀ t ∈ Icc c s, ‖G.frozenForce ρ χ F T y c₀ hβs t‖ ≤ K := fun t ht => hK t ht ht
  obtain ⟨r1, r2⟩ := hrep c ⟨hc.1.le, hc.2⟩ hcont ⟨K, fun t ht => hK' t (Ioo_subset_Icc_self ht)⟩
  exact ⟨hcont, ⟨K, hK'⟩, r1, r2⟩

end Local

end ThermoBlowup.Exact
