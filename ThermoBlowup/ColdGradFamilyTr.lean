/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Corollary `coldgradv5:physical` with the trace envelope chosen after the cold cut

`coldgradv5_physical_family_tr`, `coldgradv5_physical_family_full_tr`: the statements and proofs
of `coldgradv5_physical_family`, `coldgradv5_physical_family_full` (`ColdGradFamily.lean`) with
the quantifiers reordered: the threshold `K_{c,0}` of the cold cut is chosen before the envelope
`C_tr a^{D_tr}` of the derivative trace at the cut (it only depends on the data of the cold depth
theorem).  This is the order needed when the trace is supplied by the strip gradient lemma, whose
strip must contain the cold cut.
-/
import ThermoBlowup.ColdGradFamily

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 16000000 in
/-- **Corollary `coldgradv5:physical` for the constructed family: the weighted pointwise
gradient bounds, with the trace envelope chosen after the cold cut** (the statement and proof of
`coldgradv5_physical_family`; the threshold `K_{c,0}` does not depend on the trace envelope).  For the raw perturbations `(u, v)` of a chart with the gauge
`(coldtrajv5:gauge)`, under the hypotheses of the cold-depth theorem, the trace bound
`|u_x| + |v_x| ≤ N(a)P_bΔ` at the cut `x = ζ(s)` and the initial weighted gradient bounds:
`m_ν|u_x| ≤ N(a)μP_bΔ` and `m₁|v_x| ≤ N(a)Δ` on the whole moving cold interval, uniformly in
its time length (`m_k = e^{−ax²/(2k)}`, `Δ = M₀(a)β^{1−p}`). -/
theorem coldgradv5_physical_family_tr (hF : ColdFamily K K') {ρ : ℕ} (hρ : 2 ≤ ρ) {ν L : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hνL : ν * L = 1) (hpL : pExp ρ < L)
    {Km Kp : ℝ} (hKm : 0 < Km) (hKmp : Km ≤ Kp) {Cg : ℝ} (hCg : 0 ≤ Cg) (Dg : ℕ)
    {M₀ : ℝ → ℝ} {aM cM CM : ℝ} (hcM : 0 < cM) (DM : ℕ)
    (hM₀ : ∀ a : ℝ, aM ≤ a → cM ≤ M₀ a ∧ M₀ a ≤ CM * a ^ DM)
    {Cf : ℝ} (hCf : 0 ≤ Cf) {Cbd : ℝ} (hCbd : 0 ≤ Cbd) (Dbd : ℕ) {Cin : ℝ} (hCin : 0 ≤ Cin)
    (Din : ℕ) {Cgi : ℝ} (hCgi : 0 ≤ Cgi) (Dgi : ℕ) :
    ∃ Kc₀ : ℝ, ∀ Kc ≥ Kc₀, ∀ Ctr : ℝ, 0 ≤ Ctr → ∀ Dtr : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∃ β₀ : ℝ,
      ∀ (s₀ s₁ : ℝ) (β Kf h b c e : ℝ → ℝ) (u v : ℝ → ℝ → ℝ), s₀ ≤ s₁ →
      ContinuousOn β (Icc s₀ s₁) → (∀ s ∈ Icc s₀ s₁, β₀ ≤ β s) →
      (∀ s ∈ Ioo s₀ s₁, HasDerivAt β (e s * β s) s) →
      (∀ s ∈ Icc s₀ s₁, Km ≤ Kf s ∧ Kf s ≤ Kp) →
      (∀ s ∈ Icc s₀ s₁, 0 ≤ e s ∧ e s ≤ Cg * famA K K' ν (β s) ^ Dg * β s ^ (-pExp ρ)) →
      (∀ s ∈ Icc s₀ s₁, |b s| + |h s| + |c s| ≤
        Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ s x, v s (-x) = v s x) → (∀ s x, u s (-x) = u s x) →
      ContinuousOn (Function.uncurry u)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧ q.2 ≤ coldZeta Kc (famA K K' ν (β q.1))} →
      ContinuousOn (Function.uncurry v)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧ q.2 ≤ coldZeta Kc (famA K K' ν (β q.1))} →
      (∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (u s) x ∧ DifferentiableAt ℝ (v s) x) →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (fun σ => u σ x) s ∧ DifferentiableAt ℝ (fun σ => v σ x) s) →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, 0 < x → x < coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (deriv (u s)) x ∧
        deriv (fun σ => u σ x) s =
          ν * deriv (deriv (u s)) x - (famA K K' ν (β s) + c s) * x * deriv (u s) x +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * u s x +
            e s * (refF K K' ν (β s) x - β s * deriv (fun β' => refF K K' ν β' x) (β s)) +
            2 * famMu K K' ν (β s) * b s * refF K K' ν (β s) x +
            c s * (-(x * refF' K K' ν (β s) x)) -
            exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x)) →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, 0 ≤ x → x < coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (fun σ => v σ x) s ∧ DifferentiableAt ℝ (v s) x ∧
        DifferentiableAt ℝ (deriv (v s)) x ∧
        deriv (fun σ => v σ x) s =
          deriv (deriv (v s)) x - (famA K K' ν (β s) + c s) * x * deriv (v s) x +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * v s x +
            c s * (-(x * refW' K K' ν (β s) x) - 2) +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
              (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
            e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
            L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x))) →
      (∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        0 ≤ refF K K' ν (β s) x + u s x ∧ refF K K' ν (β s) x + u s x ≤ Cf * β s) →
      (∀ s ∈ Icc s₀ s₁,
        |v s (coldZeta Kc (famA K K' ν (β s)))| ≤ Cbd * famA K K' ν (β s) ^ Dbd *
          (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s₀)) →
        |v s₀ x| ≤ Cin * famA K K' ν (β s₀) ^ Din *
          (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)) *
          (1 + (refWmax K K' ν (β s₀) - refW K K' ν (β s₀) x))) →
      (∀ s ∈ Ioo s₀ s₁, |deriv (u s) (coldZeta Kc (famA K K' ν (β s)))| + |deriv (v s) (coldZeta Kc (famA K K' ν (β s)))|
        ≤ Ctr * famA K K' ν (β s) ^ Dtr * Pstar (famA K K' ν (β s)) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s₀)) →
        exp (-(famA K K' ν (β s₀) * x ^ 2 / (2 * ν))) * |deriv (u s₀) x| ≤ (Cgi * famA K K' ν (β s₀) ^ Dgi * (famMu K K' ν (β s₀) * Pstar (famA K K' ν (β s₀))) * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))) ∧
        exp (-(famA K K' ν (β s₀) * x ^ 2 / 2)) * |deriv (v s₀) x| ≤ (Cgi * famA K K' ν (β s₀) ^ Dgi * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)))) →
      ∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        exp (-(famA K K' ν (β s) * x ^ 2 / (2 * ν))) * |deriv (u s) x|
          ≤ C * famA K K' ν (β s) ^ D * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) ∧
        exp (-(famA K K' ν (β s) * x ^ 2 / 2)) * |deriv (v s) x|
          ≤ C * famA K K' ν (β s) ^ D * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by
  obtain ⟨hp1, hp2⟩ := pExp_nat_bounds hρ
  have hν0 : 0 < ν := by linarith
  have hL : L = 1 / ν := by field_simp; linarith
  have hL2 : L ≤ 2 := by rw [hL, div_le_iff₀ hν0]; linarith
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hCM : 0 < CM := by
    obtain ⟨h1, h2⟩ := hM₀ (max aM 1) (le_max_left _ _)
    have h4 : (0 : ℝ) < max aM 1 ^ DM := by positivity
    by_contra hcon
    push Not at hcon
    nlinarith
  obtain ⟨Kd, hdepth⟩ := coldtrajv5_depth_family_even hF hρ hν1 hν2 hνL hpL hKm hKmp hCg Dg hcM
    DM hM₀ hCf hCbd Dbd hCin Din (J := 4) (by norm_num)
  obtain ⟨CH, hCH, hfacts⟩ := cold_grad_facts hF
  refine ⟨max Kd 21, fun Kc hKc Ctr hCtr Dtr => ?_⟩
  have hKc21 : 21 ≤ Kc := le_trans (le_max_right _ _) hKc
  have hKcd : Kd ≤ Kc := le_trans (le_max_left _ _) hKc
  have hKc0 : 0 ≤ Kc := by linarith
  obtain ⟨Cdep, hCdep, Ddep, hδdep⟩ := hdepth Kc hKcd
  obtain ⟨βdep, hdep⟩ := hδdep 1 one_pos
  obtain ⟨βF, hFs⟩ := hfacts Kc hKc21
  obtain ⟨nmax, hnmax⟩ : ∃ n : ℕ, n = Dg + DM + Dtr + Dgi + 4 := ⟨_, rfl⟩
  obtain ⟨Cδ, hCδ⟩ : ∃ C : ℝ, C = (Cg * CM + 4 * Cg + 48 * exp 7 + 6 * Kc * Cg)
      + (3 * (nmax : ℝ) + 4) * Cg := ⟨_, rfl⟩
  obtain ⟨Cu, hCu⟩ : ∃ C : ℝ, C = 8 * Cg * CH + 64 * Cg * CM + 1 := ⟨_, rfl⟩
  obtain ⟨Cv, hCv⟩ : ∃ C : ℝ, C = 4 * Cg * CM + 604 * Cg + 96 * exp 7 + 1 := ⟨_, rfl⟩
  obtain ⟨Ct, hCt⟩ : ∃ C : ℝ, C = 4 * Ctr * CM + 1 := ⟨_, rfl⟩
  obtain ⟨C0u, hC0u⟩ : ∃ C : ℝ, C = 8 * Cgi * CM := ⟨_, rfl⟩
  obtain ⟨C0v, hC0v⟩ : ∃ C : ℝ, C = Cgi * CM := ⟨_, rfl⟩
  have hCu0 : 0 < Cu := by rw [hCu]; positivity
  have hCv0 : 0 < Cv := by rw [hCv]; positivity
  have hCt0 : 0 < Ct := by rw [hCt]; positivity
  have hC0u0 : 0 ≤ C0u := by rw [hC0u]; positivity
  have hC0v0 : 0 ≤ C0v := by rw [hC0v]; positivity
  have E1 := eventually_poly_le_rpow (3808 * Cδ) (Dg + DM + 3 + 2) (sub_pos.mpr hp1)
  obtain ⟨βE, hβE⟩ := Filter.eventually_atTop.mp E1
  have hCfu0 : 0 ≤ (80 * Cu + 60 * Ct + exp 4 * C0u) / cM := by positivity
  have hCfv0 : 0 ≤ (24 * Cv + 36 * Ct + exp 4 * C0v) / cM := by positivity
  refine ⟨(80 * Cu + 60 * Ct + exp 4 * C0u) / cM + (24 * Cv + 36 * Ct + exp 4 * C0v) / cM,
    by positivity, nmax + 1, max (max βdep βF) (max βE (exp aM)), ?_⟩
  intro s₀ s₁ β Kf h b c e u v h01 hβc hββ hβd hK he hg hve hue huc hvc hD1 hD2 hueq hveq hfu hbd
    hinit htr hgi
  have hIoo : ∀ s, s ∈ Ioo s₀ s₁ → s ∈ Icc s₀ s₁ := fun s hs => ⟨hs.1.le, hs.2.le⟩
  have hs₀ : s₀ ∈ Icc s₀ s₁ := left_mem_Icc.mpr h01
  have hβ_dep : ∀ s ∈ Icc s₀ s₁, βdep ≤ β s := fun s hs =>
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hββ s hs)
  have hβ_F : ∀ s ∈ Icc s₀ s₁, βF ≤ β s := fun s hs =>
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hββ s hs)
  have hβ_E : ∀ s ∈ Icc s₀ s₁, βE ≤ β s := fun s hs =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hββ s hs)
  have hβ_M : ∀ s ∈ Icc s₀ s₁, exp aM ≤ β s := fun s hs =>
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hββ s hs)
  have hFS : ∀ s ∈ Icc s₀ s₁, ColdGradFacts K K' ν Kc CH (β s) := fun s hs =>
    hFs (β s) (hβ_F s hs) ν ⟨hν1, hν2.le⟩
  have ha1 : ∀ s ∈ Icc s₀ s₁, 1 ≤ famA K K' ν (β s) := fun s hs => by linarith [(hFS s hs).cf.ha]
  have hβ1 : ∀ s ∈ Icc s₀ s₁, 1 ≤ β s := fun s hs => (hFS s hs).cf.hβ.le
  have hR0 : ∀ s ∈ Icc s₀ s₁, 0 < β s ^ (1 - pExp ρ) := fun s hs =>
    Real.rpow_pos_of_pos (by linarith [hβ1 s hs]) _
  have hPb0 : ∀ s ∈ Icc s₀ s₁, 0 < Pstar (famA K K' ν (β s)) := fun s hs => by linarith [(hFS s hs).cf.hPb]
  have haM : ∀ s ∈ Icc s₀ s₁, aM ≤ famA K K' ν (β s) := by
    intro s hs
    have h1 : aM ≤ log (β s) := by
      have := Real.log_le_log (exp_pos _) (hβ_M s hs)
      rwa [Real.log_exp] at this
    linarith [(hFS s hs).cf.hloga]
  have hM₀' : ∀ s ∈ Icc s₀ s₁, cM ≤ M₀ (famA K K' ν (β s)) ∧ M₀ (famA K K' ν (β s)) ≤ CM * famA K K' ν (β s) ^ DM :=
    fun s hs => hM₀ _ (haM s hs)
  have hsmall : ∀ s ∈ Icc s₀ s₁,
      3808 * Cδ * famA K K' ν (β s) ^ (Dg + DM + 3 + 2) * β s ^ (1 - pExp ρ) ≤ 1 := by
    intro s hs
    have Fs := (hFS s hs).cf
    have h1 := hβE (β s) (hβ_E s hs) (famA K K' ν (β s)) (by linarith [ha1 s hs]) Fs.halog
    have hβ0 : 0 < β s := by linarith [hβ1 s hs]
    have h2 := mul_le_mul_of_nonneg_right h1 (hR0 s hs).le
    have h3 : β s ^ (pExp ρ - 1) * β s ^ (1 - pExp ρ) = 1 := by
      rw [← Real.rpow_add hβ0, show pExp ρ - 1 + (1 - pExp ρ) = 0 by ring, Real.rpow_zero]
    linarith
  obtain ⟨haSc, hζc, had, hζd, hgb, hslow, henv⟩ := cold_grad_chart_data (K := K) (K' := K')
    (Dg := Dg) (DM := DM) (M₀ := M₀) hρ hL hpL hKc21 hCg hCM.le hCδ hβc hβd hFS hsmall
    (fun s hs => (hM₀' s hs).2) he hg
  have hκu : |(1 / 2 - 1 / (2 * ν))| ≤ 1 / 2 := by
    have h1 : 1 / (2 * ν) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : 0 < 1 / (2 * ν) := by positivity
    have h3 : 1 / 2 ≤ 1 / (2 * ν) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    rw [abs_le]
    constructor <;> linarith
  -- the reaction remainder from the cold-depth theorem
  have hNN : ∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
      |exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x)| ≤ 16 / Pstar (famA K K' ν (β s)) ^ 4 := by
    intro s hs x hx0 hx
    have h1 := (hdep s₀ s₁ β Kf h b c e u v hβc hβ_dep hβd hK he hg hve hue hvc hveq hfu hbd
      hinit s hs x hx0 hx).2.1
    have Fs := (hFS s hs).cf
    obtain ⟨hP1, hP2⟩ := Fs.hP
    have hPb := hPb0 s hs
    have hrP0 : 0 < refP K K' ν (β s) := by linarith
    have h2 : refP K K' ν (β s) ^ (-(4 : ℝ)) ≤ 16 / Pstar (famA K K' ν (β s)) ^ 4 := by
      rw [Real.rpow_neg hrP0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : (Pstar (famA K K' ν (β s)) / 2) ^ 4 ≤ refP K K' ν (β s) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hP1 4
      have e4 : (Pstar (famA K K' ν (β s)) / 2) ^ 4 = Pstar (famA K K' ν (β s)) ^ 4 / 16 := by ring
      rw [e4] at h3
      linarith
    exact h1.trans h2
  -- the trace envelope
  have htrace : ∀ s ∈ Icc s₀ s₁,
      Ctr * famA K K' ν (β s) ^ Dtr * Pstar (famA K K' ν (β s)) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
        ≤ Ct * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) := by
    intro s hs
    have Fs := hFS s hs
    have ha := ha1 s hs
    have hR := hR0 s hs
    have hPb := hPb0 s hs
    have hhalf : exp (1 / 2 * famA K K' ν (β s)) = exp (famA K K' ν (β s) / 2) := by congr 1; ring
    rw [hhalf]
    have h1 : Pstar (famA K K' ν (β s)) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
        ≤ 4 * famA K K' ν (β s) * exp (famA K K' ν (β s) / 2) * (CM * famA K K' ν (β s) ^ DM * β s ^ (1 - pExp ρ)) :=
      mul_le_mul Fs.hPb_hi (mul_le_mul_of_nonneg_right (hM₀' s hs).2 hR.le)
        (mul_nonneg (le_trans hcM.le (hM₀' s hs).1) hR.le) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Ctr * famA K K' ν (β s) ^ Dtr)
    have e3 : Ctr * famA K K' ν (β s) ^ Dtr * (4 * famA K K' ν (β s) * exp (famA K K' ν (β s) / 2)
          * (CM * famA K K' ν (β s) ^ DM * β s ^ (1 - pExp ρ)))
        = 4 * Ctr * CM * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp (famA K K' ν (β s) / 2) * β s ^ (1 - pExp ρ) := by ring
    have h4 : 4 * Ctr * CM * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp (famA K K' ν (β s) / 2) * β s ^ (1 - pExp ρ)
        ≤ Ct * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp (famA K K' ν (β s) / 2) * β s ^ (1 - pExp ρ) := by
      rw [hCt]
      have h5 : 0 ≤ famA K K' ν (β s) ^ (Dtr + DM + 1) * exp (famA K K' ν (β s) / 2) * β s ^ (1 - pExp ρ) := by positivity
      nlinarith
    have e5 : Ctr * famA K K' ν (β s) ^ Dtr * Pstar (famA K K' ν (β s)) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
        = Ctr * famA K K' ν (β s) ^ Dtr * (Pstar (famA K K' ν (β s)) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) := by ring
    rw [e5]
    linarith
    -- facts common to both applications
  have hζ1 : ∀ s ∈ Icc s₀ s₁, 1 / 2 ≤ coldZeta Kc (famA K K' ν (β s)) := fun s hs => (hFS s hs).cf.hζ0
  have hζ2 : ∀ s ∈ Icc s₀ s₁, coldZeta Kc (famA K K' ν (β s)) ≤ 2 := fun s hs => by
    linarith [(hFS s hs).cf.hζ1]
  have ha2 : ∀ s ∈ Icc s₀ s₁, 2 ≤ famA K K' ν (β s) := fun s hs => by linarith [(hFS s hs).cf.ha]
  have hδa : ∀ s ∈ Ioo s₀ s₁, Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) ≤ famA K K' ν (β s) / 4 := fun s hs => by
    have h1 := (hgb s (hIoo s hs)).2.2.2.1
    have h2 := ha1 s (hIoo s hs)
    linarith
  have hslowA : ∀ s ∈ Ioo s₀ s₁,
      |famA K K' ν (β s) + c s - famA K K' ν (β s)| + |(e s + (1 + 2 * b s) * famMu K K' ν (β s))|
        + |deriv (fun σ => famA K K' ν (β σ)) s| + |deriv (fun σ => coldZeta Kc (famA K K' ν (β σ))) s| ≤ Cδ * famA K K' ν (β s) ^ (Dg + DM + 3) * β s ^ (1 - pExp ρ) := fun s hs => by
    rw [add_sub_cancel_left]
    exact hslow s hs
  have hEnvPos : ∀ (C : ℝ) (n : ℕ) (κ : ℝ), 0 ≤ C → ∀ s ∈ Icc s₀ s₁,
      0 ≤ C * famA K K' ν (β s) ^ n * exp (κ * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) := fun C n κ hC s hs => by
    have h1 := hR0 s hs
    have h2 := ha1 s hs
    positivity
  have hEnvPos' : ∀ (C : ℝ) (n : ℕ) (κ : ℝ), 0 < C → ∀ s ∈ Icc s₀ s₁,
      0 < C * famA K K' ν (β s) ^ n * exp (κ * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) := fun C n κ hC s hs => by
    have h1 := hR0 s hs
    have h2 := ha1 s hs
    positivity
  obtain ⟨hHc, hHd⟩ := henv Ct (Dtr + DM + 1) (1 / 2) hCt0.le (by omega)
    (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)])
  have hEu := henv Cu (Dg + DM + 4) (1 / 2 - 1 / (2 * ν)) hCu0.le (by omega) hκu
  have hE0u := henv C0u (Dgi + DM + 4) (1 / 2 - 1 / (2 * ν)) hC0u0 (by omega) hκu
  have hEv := henv Cv (Dg + DM + 3) 0 hCv0.le (by omega) (by norm_num)
  have hE0v := henv C0v (Dgi + DM + 1) 0 hC0v0 (by omega) (by norm_num)
  have hzζ : ∀ s ∈ Ioo s₀ s₁, |deriv (u s) (coldZeta Kc (famA K K' ν (β s)))| ≤ Ct * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) ∧
      |deriv (v s) (coldZeta Kc (famA K K' ν (β s)))| ≤ Ct * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) := by
    intro s hs
    have h1 := htr s hs
    have h2 := htrace s (hIoo s hs)
    have h3 := abs_nonneg (deriv (u s) (coldZeta Kc (famA K K' ν (β s))))
    have h4 := abs_nonneg (deriv (v s) (coldZeta Kc (famA K K' ν (β s))))
    constructor <;> linarith
  -- the forcing of the fuel equation
  have hGu : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (coldZeta Kc (famA K K' ν (β s))),
      exp (-(famA K K' ν (β s) * x ^ 2 / (2 * ν))) * |e s * (refF K K' ν (β s) x - β s * deriv (fun β' => refF K K' ν β' x) (β s)) +
            2 * famMu K K' ν (β s) * b s * refF K K' ν (β s) x +
            c s * (-(x * refF' K K' ν (β s) x)) -
            exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x)| ≤ Cu * famA K K' ν (β s) ^ (Dg + DM + 4) * exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) := by
    intro s hs x hx
    have hs' := hIoo s hs
    have Fs := hFS s hs'
    have hxa : |x| ≤ coldZeta Kc (famA K K' ν (β s)) := by rw [abs_of_pos hx.1]; exact hx.2.le
    obtain ⟨fd, hfd, hfb⟩ := Fs.hfdot x hxa
    rw [hfd.deriv]
    obtain ⟨hf0, hf2⟩ := Fs.cf.hf x hxa
    have hgs := hg s hs'
    have hb0 := abs_nonneg (b s)
    have hh0 := abs_nonneg (h s)
    have hc0 := abs_nonneg (c s)
    have hm1 : exp (-(famA K K' ν (β s) * x ^ 2 / (2 * ν))) ≤ 1 := by
      rw [exp_le_one_iff]
      have h1 := ha1 s hs'
      have : 0 ≤ famA K K' ν (β s) * x ^ 2 / (2 * ν) := by positivity
      linarith
    have hbs : |b s| ≤ Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by linarith
    have hcs : |c s| ≤ Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by linarith
    have hh := cold_forcing_u (ν := ν) (Dg := Dg) (DM := DM) (CH := CH) (e := e s) (b := b s)
      (c := c s) (fd := fd) (xf' := x * refF' K K' ν (β s) x) hν1 (ha1 s hs')
      (hβ1 s hs') hp2 hCg hCM.le hCH Fs.cf.hmu Fs.hmu_hi Fs.hPb_hi Fs.cf.hexpP Fs.cf.hPβ
      (by linarith [Fs.cf.hPb]) (he s hs').1 (he s hs').2 (le_trans hcM.le (hM₀' s hs').1)
      (hM₀' s hs').2 hbs hcs (exp_pos _).le hm1 hf0.le hf2 hfb
      (Fs.hDf x hxa) (hNN s hs' x hx.1.le hx.2.le)
    rw [exp_kappa_u, hCu]
    exact hh
  -- the forcing of the temperature equation
  have hGv : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (coldZeta Kc (famA K K' ν (β s))),
      exp (-(famA K K' ν (β s) * x ^ 2 / (2 * 1))) * |c s * (-(x * refW' K K' ν (β s) x) - 2) +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
              (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
            e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
            L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x))| ≤ Cv * famA K K' ν (β s) ^ (Dg + DM + 3) * exp (0 * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) := by
    intro s hs x hx
    have hs' := hIoo s hs
    have Fs := hFS s hs'
    have hxa : |x| ≤ coldZeta Kc (famA K K' ν (β s)) := by rw [abs_of_pos hx.1]; exact hx.2.le
    have hx1 : |x| ≤ 1 := hxa.trans Fs.cf.hζ1.le
    obtain ⟨wd, hwd, hwb⟩ := Fs.cf.hwd x hx1
    rw [hwd.deriv]
    have hgs := hg s hs'
    have hb0 := abs_nonneg (b s)
    have hh0 := abs_nonneg (h s)
    obtain ⟨hsh1, hsh2⟩ := Fs.cf.hshape x hx1
    have hd0 := Fs.cf.hd0 x
    have hdp := Fs.cf.hdepth0 |x| ⟨abs_nonneg x, hx1⟩
    have hwdiff : |refW K K' ν (β s) x - refWmax K K' ν (β s)| ≤ Pstar (famA K K' ν (β s)) + 10 := by
      rw [abs_le]
      constructor <;> linarith
    have hsm := (cold_reaction_small (p := pExp ρ) hν1 (by linarith [ha1 s hs']) (hβ1 s hs') hp2
      Fs.cf.hexpP Fs.cf.hPβ (by linarith [Fs.cf.hPb])).2
    have hmuP : famMu K K' ν (β s) * Pstar (famA K K' ν (β s)) ≤ 16 * exp 7 * famA K K' ν (β s) ^ 3 * β s ^ (1 - L) := by
      rw [hL]; exact Fs.cf.hmuP
    have hc0 := abs_nonneg (c s)
    have hcs : |c s| ≤ Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by linarith
    have hh := cold_forcing_v (L := L) (Dg := Dg) (DM := DM) (x := x) (e := e s) (b := b s)
      (c := c s) (h := h s) (bwd := β s * wd) (xw' := x * refW' K K' ν (β s) x)
      (m := exp (-(famA K K' ν (β s) * x ^ 2 / 2))) (ha1 s hs') (hβ1 s hs') hpL.le hL0 hL2 hCg hCM.le
      Fs.cf.hmu hmuP Fs.cf.hPβa (by linarith [Fs.cf.hPb]) hsm (he s hs').1 (he s hs').2
      (hM₀' s hs').2 hcs (hgb s hs').1 (hgb s hs').2.1 rfl hx1 (Fs.cf.hw' x hxa)
      hwdiff Fs.cf.hW hwb (hNN s hs' x hx.1.le hx.2.le)
    rw [mul_one, zero_mul, exp_zero, mul_one, hCv]
    exact hh
  -- the initial envelopes
  have hS0u : famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi * (famMu K K' ν (β s₀) * Pstar (famA K K' ν (β s₀))) * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))) ≤ C0u * famA K K' ν (β s₀) ^ (Dgi + DM + 4) * exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ) := by
    have Fs := hFS s₀ hs₀
    have ha := ha1 s₀ hs₀
    have hR := hR0 s₀ hs₀
    have hPb := hPb0 s₀ hs₀
    rw [exp_kappa_u, hC0u]
    have h1 := cold_muPb_le (ν := ν) ha hPb.le Fs.hmu_hi Fs.hPb_hi
    have h2 : M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ) ≤ CM * famA K K' ν (β s₀) ^ DM * β s₀ ^ (1 - pExp ρ) :=
      mul_le_mul_of_nonneg_right (hM₀' s₀ hs₀).2 hR.le
    have h3 : famMu K K' ν (β s₀) * Pstar (famA K K' ν (β s₀)) * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))
        ≤ 8 * famA K K' ν (β s₀) ^ 3 * (exp (famA K K' ν (β s₀) / 2) * exp (-(famA K K' ν (β s₀) / (2 * ν))))
          * (CM * famA K K' ν (β s₀) ^ DM * β s₀ ^ (1 - pExp ρ)) :=
      mul_le_mul h1 h2 (mul_nonneg (le_trans hcM.le (hM₀' s₀ hs₀).1) hR.le) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3
      (by positivity : 0 ≤ famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi))
    calc famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi * (famMu K K' ν (β s₀) * Pstar (famA K K' ν (β s₀))) * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)))
        = famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi)
          * (famMu K K' ν (β s₀) * Pstar (famA K K' ν (β s₀)) * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))) := by ring
      _ ≤ famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi)
          * (8 * famA K K' ν (β s₀) ^ 3 * (exp (famA K K' ν (β s₀) / 2) * exp (-(famA K K' ν (β s₀) / (2 * ν))))
            * (CM * famA K K' ν (β s₀) ^ DM * β s₀ ^ (1 - pExp ρ))) := h4
      _ = 8 * Cgi * CM * famA K K' ν (β s₀) ^ (Dgi + DM + 4)
          * (exp (famA K K' ν (β s₀) / 2) * exp (-(famA K K' ν (β s₀) / (2 * ν)))) * β s₀ ^ (1 - pExp ρ) := by ring
  have hS0v : famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))) ≤ C0v * famA K K' ν (β s₀) ^ (Dgi + DM + 1) * exp (0 * famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ) := by
    have ha := ha1 s₀ hs₀
    have hR := hR0 s₀ hs₀
    rw [zero_mul, exp_zero, mul_one, hC0v]
    have h2 : M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ) ≤ CM * famA K K' ν (β s₀) ^ DM * β s₀ ^ (1 - pExp ρ) :=
      mul_le_mul_of_nonneg_right (hM₀' s₀ hs₀).2 hR.le
    have h4 := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi))
    calc famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)))
        = famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi) * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)) := by ring
      _ ≤ famA K K' ν (β s₀) * (Cgi * famA K K' ν (β s₀) ^ Dgi) * (CM * famA K K' ν (β s₀) ^ DM * β s₀ ^ (1 - pExp ρ)) := h4
      _ = Cgi * CM * famA K K' ν (β s₀) ^ (Dgi + DM + 1) * β s₀ ^ (1 - pExp ρ) := by ring
  -- the fuel gradient
  have hU : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (coldZeta Kc (famA K K' ν (β s))),
      exp (-(famA K K' ν (β s) * x ^ 2 / (2 * ν))) * |deriv (u s) x|
        ≤ (8 * famA K K' ν (β s) / ν + 4) * (2 / ν * (Cu * famA K K' ν (β s) ^ (Dg + DM + 4) * exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
            + Ct * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) * exp (-(famA K K' ν (β s) * (coldZeta Kc (famA K K' ν (β s))) ^ 2 / (2 * ν))))
          + exp 4 / (2 * ν) * (C0u * famA K K' ν (β s) ^ (Dgi + DM + 4) * exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by
    exact Coupling.coldgrad_sup_absorbed (k := ν) (S₀ := (Cgi * famA K K' ν (β s₀) ^ Dgi * (famMu K K' ν (β s₀) * Pstar (famA K K' ν (β s₀))) * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)))) hν0 h01
      (a := (fun σ => famA K K' ν (β σ))) (a' := (fun s => deriv (fun σ => famA K K' ν (β σ)) s))
      (ζ := (fun σ => coldZeta Kc (famA K K' ν (β σ)))) (ζ' := (fun s => deriv (fun σ => coldZeta Kc (famA K K' ν (β σ))) s))
      (A := fun s => famA K K' ν (β s) + c s) (ε := fun s => (e s + (1 + 2 * b s) * famMu K K' ν (β s)))
      (F := (fun σ => Cu * famA K K' ν (β σ) ^ (Dg + DM + 4) * exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ))) (F' := (fun s => deriv (fun σ => Cu * famA K K' ν (β σ) ^ (Dg + DM + 4) * exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s))
      (H := (fun σ => Ct * famA K K' ν (β σ) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ))) (H' := (fun s => deriv (fun σ => Ct * famA K K' ν (β σ) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s))
      (E₀ := (fun σ => C0u * famA K K' ν (β σ) ^ (Dgi + DM + 4) * exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ))) (E₀' := (fun s => deriv (fun σ => C0u * famA K K' ν (β σ) ^ (Dgi + DM + 4) * exp ((1 / 2 - 1 / (2 * ν)) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s))
      (δ := (fun σ => Cδ * famA K K' ν (β σ) ^ (Dg + DM + 3) * β σ ^ (1 - pExp ρ)))
      (z := u) (zs := fun s x => deriv (fun σ => u σ x) s) (zx := fun s x => deriv (u s) x)
      (zxx := fun s x => deriv (deriv (u s)) x)
      (G := fun s x => e s * (refF K K' ν (β s) x - β s * deriv (fun β' => refF K K' ν β' x) (β s)) +
            2 * famMu K K' ν (β s) * b s * refF K K' ν (β s) x +
            c s * (-(x * refF' K K' ν (β s) x)) -
            exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x))
      haSc hζc hEu.1 hHc had hζd (fun s hs => (hEu.2 s hs).1) (fun s hs => (hHd s hs).1)
      (fun s hs => by linarith [(hFS s hs).cf.ha]) ha2 hζ1 hζ2
      (fun s hs => hEnvPos _ _ _ (by positivity) s hs) (fun s hs => hEnvPos' _ _ _ hCt0 s hs)
      (fun s hs => by
        have h1 := (hgb s (hIoo s hs)).2.2.2.1
        linarith)
      hslowA (fun s hs => (hEu.2 s hs).2) (fun s hs => (hHd s hs).2)
      (fun s hs => Coupling.small_of_decay hν0 (ha1 s (hIoo s hs)) (hgb s (hIoo s hs)).2.2.1
        ((hgb s (hIoo s hs)).2.2.2.2.trans (cold_small_const hν1)))
      huc
      (fun s hs x hx => ((hD2 s hs x hx.1 hx.2).1).hasDerivAt)
      (fun s hs x hx => ((hD1 s hs x hx.1 hx.2).1).hasDerivAt)
      (fun s hs x hx => ((hueq s hs x hx.1 hx.2).1).hasDerivAt)
      (fun s hs x hx => by
        show deriv (fun σ => u σ x) s = ν * deriv (deriv (u s)) x - (famA K K' ν (β s) + c s) * (x * deriv (u s) x) + (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * u s x + (e s * (refF K K' ν (β s) x - β s * deriv (fun β' => refF K K' ν β' x) (β s)) +
            2 * famMu K K' ν (β s) * b s * refF K K' ν (β s) x +
            c s * (-(x * refF' K K' ν (β s) x)) -
            exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x))
        rw [(hueq s hs x hx.1 hx.2).2]
        ring)
      (fun s _ => deriv_even_zero (hue s))
      (fun s hs => (hzζ s hs).1) hGu
      (fun x hx => by
        exact (hgi x hx.1 hx.2).1)
      hE0u.1 (fun s hs => (hE0u.2 s hs).1)
      (fun s hs => hEnvPos _ _ _ (by positivity) s hs) (fun s hs => (hE0u.2 s hs).2) hδa hS0u
  -- the temperature gradient
  have hV : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (coldZeta Kc (famA K K' ν (β s))),
      exp (-(famA K K' ν (β s) * x ^ 2 / (2 * 1))) * |deriv (v s) x|
        ≤ (8 * famA K K' ν (β s) / 1 + 4) * (2 / 1 * (Cv * famA K K' ν (β s) ^ (Dg + DM + 3) * exp (0 * famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
            + Ct * famA K K' ν (β s) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β s)) * β s ^ (1 - pExp ρ) * exp (-(famA K K' ν (β s) * (coldZeta Kc (famA K K' ν (β s))) ^ 2 / (2 * 1))))
          + exp 4 / (2 * 1) * (C0v * famA K K' ν (β s) ^ (Dgi + DM + 1) * exp (0 * famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by
    exact Coupling.coldgrad_sup_absorbed (k := 1) (S₀ := (Cgi * famA K K' ν (β s₀) ^ Dgi * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)))) one_pos h01
      (a := (fun σ => famA K K' ν (β σ))) (a' := (fun s => deriv (fun σ => famA K K' ν (β σ)) s))
      (ζ := (fun σ => coldZeta Kc (famA K K' ν (β σ)))) (ζ' := (fun s => deriv (fun σ => coldZeta Kc (famA K K' ν (β σ))) s))
      (A := fun s => famA K K' ν (β s) + c s) (ε := fun s => (e s + (1 + 2 * b s) * famMu K K' ν (β s)))
      (F := (fun σ => Cv * famA K K' ν (β σ) ^ (Dg + DM + 3) * exp (0 * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ))) (F' := (fun s => deriv (fun σ => Cv * famA K K' ν (β σ) ^ (Dg + DM + 3) * exp (0 * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s))
      (H := (fun σ => Ct * famA K K' ν (β σ) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ))) (H' := (fun s => deriv (fun σ => Ct * famA K K' ν (β σ) ^ (Dtr + DM + 1) * exp ((1 / 2) * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s))
      (E₀ := (fun σ => C0v * famA K K' ν (β σ) ^ (Dgi + DM + 1) * exp (0 * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ))) (E₀' := (fun s => deriv (fun σ => C0v * famA K K' ν (β σ) ^ (Dgi + DM + 1) * exp (0 * famA K K' ν (β σ)) * β σ ^ (1 - pExp ρ)) s))
      (δ := (fun σ => Cδ * famA K K' ν (β σ) ^ (Dg + DM + 3) * β σ ^ (1 - pExp ρ)))
      (z := v) (zs := fun s x => deriv (fun σ => v σ x) s) (zx := fun s x => deriv (v s) x)
      (zxx := fun s x => deriv (deriv (v s)) x)
      (G := fun s x => c s * (-(x * refW' K K' ν (β s) x) - 2) +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
              (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
            e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
            L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x)))
      haSc hζc hEv.1 hHc had hζd (fun s hs => (hEv.2 s hs).1) (fun s hs => (hHd s hs).1)
      (fun s hs => by linarith [(hFS s hs).cf.ha]) ha2 hζ1 hζ2
      (fun s hs => hEnvPos _ _ _ (by positivity) s hs) (fun s hs => hEnvPos' _ _ _ hCt0 s hs)
      (fun s hs => by
        have h1 := (hgb s (hIoo s hs)).2.2.2.1
        linarith)
      hslowA (fun s hs => (hEv.2 s hs).2) (fun s hs => (hHd s hs).2)
      (fun s hs => Coupling.small_of_decay one_pos (ha1 s (hIoo s hs)) (hgb s (hIoo s hs)).2.2.1
        ((hgb s (hIoo s hs)).2.2.2.2.trans (cold_small_const (by norm_num))))
      hvc
      (fun s hs x hx => ((hD2 s hs x hx.1 hx.2).2).hasDerivAt)
      (fun s hs x hx => ((hD1 s hs x hx.1 hx.2).2).hasDerivAt)
      (fun s hs x hx => ((hveq s hs x hx.1.le hx.2).2.2.1).hasDerivAt)
      (fun s hs x hx => by
        show deriv (fun σ => v σ x) s = 1 * deriv (deriv (v s)) x - (famA K K' ν (β s) + c s) * (x * deriv (v s) x) + (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * v s x + (c s * (-(x * refW' K K' ν (β s) x) - 2) +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
              (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
            e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
            L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x)))
        rw [(hveq s hs x hx.1.le hx.2).2.2.2]
        ring)
      (fun s _ => deriv_even_zero (hve s))
      (fun s hs => (hzζ s hs).2) hGv
      (fun x hx => by
        rw [mul_one]
        exact (hgi x hx.1 hx.2).2)
      hE0v.1 (fun s hs => (hE0v.2 s hs).1)
      (fun s hs => hEnvPos _ _ _ (by positivity) s hs) (fun s hs => (hE0v.2 s hs).2) hδa hS0v
  intro s hs x hx0 hx
  have Fs := hFS s hs
  have hmζu := cold_zeta_weight (k := ν) (ζ := coldZeta Kc (famA K K' ν (β s))) hν1 hKc0 (ha1 s hs) Fs.hbigK
    Fs.cf.hexpP Fs.cf.hlogP rfl
  have hmζv := cold_zeta_weight (k := 1) (ζ := coldZeta Kc (famA K K' ν (β s))) (by norm_num) hKc0 (ha1 s hs) Fs.hbigK
    Fs.cf.hexpP Fs.cf.hlogP rfl
  have hWu := hU s hs x ⟨hx0, hx⟩
  have hWv := hV s hs x ⟨hx0, hx⟩
  have hfinu := cold_final_u (nmax := nmax) hν1 (ha1 s hs) (hR0 s hs) hCu0.le hCt0.le hC0u0
    (by omega) (by omega) (by omega) hcM (hM₀' s hs).1 Fs.hmu_lo Fs.cf.hexpP (exp_pos _).le
    hmζu hWu
  have hfinv := cold_final_v (nmax := nmax) (ha1 s hs) (hR0 s hs) hCv0.le hCt0.le hC0v0
    (by omega) (by omega) (by omega) hcM (hM₀' s hs).1 (exp_pos _).le hmζv hWv
  have hM0pos : 0 < M₀ (famA K K' ν (β s)) := lt_of_lt_of_le hcM (hM₀' s hs).1
  have hA0 : 0 < famA K K' ν (β s) := by linarith [ha1 s hs]
  have hRp := hR0 s hs
  have hPbp := hPb0 s hs
  have hμp := Fs.cf.hmu
  constructor
  · have hnn : 0 ≤ famA K K' ν (β s) ^ (nmax + 1) * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s)))
        * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by positivity
    have e1 : ((80 * Cu + 60 * Ct + exp 4 * C0u) / cM + (24 * Cv + 36 * Ct + exp 4 * C0v) / cM)
          * famA K K' ν (β s) ^ (nmax + 1) * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
        = (80 * Cu + 60 * Ct + exp 4 * C0u) / cM * famA K K' ν (β s) ^ (nmax + 1)
            * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
          + (24 * Cv + 36 * Ct + exp 4 * C0v) / cM * (famA K K' ν (β s) ^ (nmax + 1)
            * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) := by ring
    rw [e1]
    have h2 := mul_nonneg hCfv0 hnn
    linarith
  · rw [mul_one] at hfinv
    have hnn : 0 ≤ famA K K' ν (β s) ^ (nmax + 1) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by positivity
    have e1 : ((80 * Cu + 60 * Ct + exp 4 * C0u) / cM + (24 * Cv + 36 * Ct + exp 4 * C0v) / cM)
          * famA K K' ν (β s) ^ (nmax + 1) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
        = (24 * Cv + 36 * Ct + exp 4 * C0v) / cM * famA K K' ν (β s) ^ (nmax + 1)
            * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
          + (80 * Cu + 60 * Ct + exp 4 * C0u) / cM * (famA K K' ν (β s) ^ (nmax + 1)
            * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) := by ring
    rw [e1]
    have h2 := mul_nonneg hCfu0 hnn
    linarith


/-! ### From the weighted pointwise bounds to the displayed conclusions -/

set_option maxHeartbeats 4000000 in
/-- **Corollary `coldgradv5:physical` for the constructed family** (the actual cold raw forcing
and gradients), with the trace envelope chosen after the cold cut and all displayed conclusions: on the entire moving cold interval, uniformly
in its time length, for `Du = x u_x`, `Dv = x v_x`:
`|Du| ≤ N(a)μP_bΔ/m_ν`, `|Dv| ≤ N(a)Δ(1 + x²/m₁)` (`(coldgradv5:physicalpoint)`),
`‖D(u, v)‖_{L²(m₁; (0, ζ))} ≤ N(a)√P_b Δ`, `∫₀^ζ m_ν|Du| ≤ N(a)μP_bΔ`
(`(coldgradv5:physicalmass)`) and `‖Du‖_{L²(m_ν; (0, ζ))} ≤ N(a)√μ P_bΔ`. -/
theorem coldgradv5_physical_family_full_tr (hF : ColdFamily K K') {ρ : ℕ} (hρ : 2 ≤ ρ) {ν L : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hνL : ν * L = 1) (hpL : pExp ρ < L)
    {Km Kp : ℝ} (hKm : 0 < Km) (hKmp : Km ≤ Kp) {Cg : ℝ} (hCg : 0 ≤ Cg) (Dg : ℕ)
    {M₀ : ℝ → ℝ} {aM cM CM : ℝ} (hcM : 0 < cM) (DM : ℕ)
    (hM₀ : ∀ a : ℝ, aM ≤ a → cM ≤ M₀ a ∧ M₀ a ≤ CM * a ^ DM)
    {Cf : ℝ} (hCf : 0 ≤ Cf) {Cbd : ℝ} (hCbd : 0 ≤ Cbd) (Dbd : ℕ) {Cin : ℝ} (hCin : 0 ≤ Cin)
    (Din : ℕ) {Cgi : ℝ} (hCgi : 0 ≤ Cgi) (Dgi : ℕ) :
    ∃ Kc₀ : ℝ, ∀ Kc ≥ Kc₀, ∀ Ctr : ℝ, 0 ≤ Ctr → ∀ Dtr : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∃ β₀ : ℝ,
      ∀ (s₀ s₁ : ℝ) (β Kf h b c e : ℝ → ℝ) (u v : ℝ → ℝ → ℝ), s₀ ≤ s₁ →
      ContinuousOn β (Icc s₀ s₁) → (∀ s ∈ Icc s₀ s₁, β₀ ≤ β s) →
      (∀ s ∈ Ioo s₀ s₁, HasDerivAt β (e s * β s) s) →
      (∀ s ∈ Icc s₀ s₁, Km ≤ Kf s ∧ Kf s ≤ Kp) →
      (∀ s ∈ Icc s₀ s₁, 0 ≤ e s ∧ e s ≤ Cg * famA K K' ν (β s) ^ Dg * β s ^ (-pExp ρ)) →
      (∀ s ∈ Icc s₀ s₁, |b s| + |h s| + |c s| ≤
        Cg * famA K K' ν (β s) ^ Dg * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ s x, v s (-x) = v s x) → (∀ s x, u s (-x) = u s x) →
      ContinuousOn (Function.uncurry u)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧ q.2 ≤ coldZeta Kc (famA K K' ν (β q.1))} →
      ContinuousOn (Function.uncurry v)
        {q : ℝ × ℝ | q.1 ∈ Icc s₀ s₁ ∧ 0 ≤ q.2 ∧ q.2 ≤ coldZeta Kc (famA K K' ν (β q.1))} →
      (∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (u s) x ∧ DifferentiableAt ℝ (v s) x) →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (fun σ => u σ x) s ∧ DifferentiableAt ℝ (fun σ => v σ x) s) →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, 0 < x → x < coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (deriv (u s)) x ∧
        deriv (fun σ => u σ x) s =
          ν * deriv (deriv (u s)) x - (famA K K' ν (β s) + c s) * x * deriv (u s) x +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * u s x +
            e s * (refF K K' ν (β s) x - β s * deriv (fun β' => refF K K' ν β' x) (β s)) +
            2 * famMu K K' ν (β s) * b s * refF K K' ν (β s) x +
            c s * (-(x * refF' K K' ν (β s) x)) -
            exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x)) →
      (∀ s ∈ Ioo s₀ s₁, ∀ x, 0 ≤ x → x < coldZeta Kc (famA K K' ν (β s)) →
        DifferentiableAt ℝ (fun σ => v σ x) s ∧ DifferentiableAt ℝ (v s) x ∧
        DifferentiableAt ℝ (deriv (v s)) x ∧
        deriv (fun σ => v σ x) s =
          deriv (deriv (v s)) x - (famA K K' ν (β s) + c s) * x * deriv (v s) x +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) * v s x +
            c s * (-(x * refW' K K' ν (β s) x) - 2) +
            (e s + (1 + 2 * b s) * famMu K K' ν (β s)) *
              (refW K K' ν (β s) x - calW (β s) - 2 * h s) -
            e s * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
            L * (exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (chartB ρ (β s) (Kf s)) (refW K K' ν (β s) x - calW (β s) - 2 * h s)
                (v s x) - refF K K' ν (β s) x))) →
      (∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
        0 ≤ refF K K' ν (β s) x + u s x ∧ refF K K' ν (β s) x + u s x ≤ Cf * β s) →
      (∀ s ∈ Icc s₀ s₁,
        |v s (coldZeta Kc (famA K K' ν (β s)))| ≤ Cbd * famA K K' ν (β s) ^ Dbd *
          (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s₀)) →
        |v s₀ x| ≤ Cin * famA K K' ν (β s₀) ^ Din *
          (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)) *
          (1 + (refWmax K K' ν (β s₀) - refW K K' ν (β s₀) x))) →
      (∀ s ∈ Ioo s₀ s₁, |deriv (u s) (coldZeta Kc (famA K K' ν (β s)))| + |deriv (v s) (coldZeta Kc (famA K K' ν (β s)))|
        ≤ Ctr * famA K K' ν (β s) ^ Dtr * Pstar (famA K K' ν (β s)) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) →
      (∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s₀)) →
        exp (-(famA K K' ν (β s₀) * x ^ 2 / (2 * ν))) * |deriv (u s₀) x| ≤ (Cgi * famA K K' ν (β s₀) ^ Dgi * (famMu K K' ν (β s₀) * Pstar (famA K K' ν (β s₀))) * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ))) ∧
        exp (-(famA K K' ν (β s₀) * x ^ 2 / 2)) * |deriv (v s₀) x| ≤ (Cgi * famA K K' ν (β s₀) ^ Dgi * (M₀ (famA K K' ν (β s₀)) * β s₀ ^ (1 - pExp ρ)))) →
      ∀ s ∈ Icc s₀ s₁,
        (∀ x, 0 ≤ x → x ≤ coldZeta Kc (famA K K' ν (β s)) →
          |x * deriv (u s) x|
            ≤ C * famA K K' ν (β s) ^ D * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) / exp (-(famA K K' ν (β s) * x ^ 2 / (2 * ν))) ∧
          |x * deriv (v s) x|
            ≤ C * famA K K' ν (β s) ^ D * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) * (1 + x ^ 2 / exp (-(famA K K' ν (β s) * x ^ 2 / 2)))) ∧
        √(∫ x in (0 : ℝ)..coldZeta Kc (famA K K' ν (β s)),
            ((x * deriv (u s) x) ^ 2 + (x * deriv (v s) x) ^ 2) * exp (-(famA K K' ν (β s) * x ^ 2 / 2)))
          ≤ C * famA K K' ν (β s) ^ D * √(Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) ∧
        (∫ x in (0 : ℝ)..coldZeta Kc (famA K K' ν (β s)), exp (-(famA K K' ν (β s) * x ^ 2 / (2 * ν))) * |x * deriv (u s) x|)
          ≤ C * famA K K' ν (β s) ^ D * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) ∧
        √(∫ x in (0 : ℝ)..coldZeta Kc (famA K K' ν (β s)), (x * deriv (u s) x) ^ 2 * exp (-(famA K K' ν (β s) * x ^ 2 / (2 * ν))))
          ≤ C * famA K K' ν (β s) ^ D * √(famMu K K' ν (β s)) * Pstar (famA K K' ν (β s)) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by
  obtain ⟨Kc₁, hmainK⟩ := coldgradv5_physical_family_tr hF hρ hν1 hν2 hνL hpL hKm hKmp hCg Dg hcM
    DM hM₀ hCf hCbd Dbd hCin Din hCgi Dgi
  obtain ⟨CH, hCH, hfacts⟩ := cold_grad_facts hF
  refine ⟨max Kc₁ 21, fun Kc hKc Ctr hCtr Dtr => ?_⟩
  obtain ⟨C₁, hC₁, D₁, β₁, hmain⟩ := hmainK Kc (le_trans (le_max_left _ _) hKc) Ctr hCtr Dtr
  obtain ⟨βF, hFs⟩ := hfacts Kc (le_trans (le_max_right _ _) hKc)
  refine ⟨5 * C₁, by positivity, D₁ + 3, max β₁ (max βF (exp aM)), ?_⟩
  intro s₀ s₁ β Kf h b c e u v h01 hβc hββ hβd hK he hg hve hue huc hvc hD1 hD2 hueq hveq hfu hbd
    hinit htr hgi
  have hw := hmain s₀ s₁ β Kf h b c e u v h01 hβc
    (fun s hs => le_trans (le_max_left _ _) (hββ s hs)) hβd hK he hg hve hue huc hvc hD1 hD2
    hueq hveq hfu hbd hinit htr hgi
  intro s hs
  have Fs := hFs (β s) (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hββ s hs)) ν
    ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have ha1 : 1 ≤ famA K K' ν (β s) := by linarith [Fs.cf.ha]
  have hA0 : 0 < famA K K' ν (β s) := by linarith
  have hβ0 : 0 < β s := by linarith [Fs.cf.hβ]
  have hR0 : 0 < β s ^ (1 - pExp ρ) := Real.rpow_pos_of_pos hβ0 _
  have hPb0 : 0 < Pstar (famA K K' ν (β s)) := by linarith [Fs.cf.hPb]
  have hμ0 := Fs.cf.hmu
  have haM : aM ≤ famA K K' ν (β s) := by
    have h1 : aM ≤ log (β s) := by
      have := Real.log_le_log (exp_pos _)
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hββ s hs))
      rwa [Real.log_exp] at this
    linarith [Fs.cf.hloga]
  have hM0 : 0 < M₀ (famA K K' ν (β s)) := lt_of_lt_of_le hcM (hM₀ _ haM).1
  have hΔ0 : 0 ≤ (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by positivity
  have hζ0 : 0 ≤ coldZeta Kc (famA K K' ν (β s)) := by linarith [Fs.cf.hζ0]
  have hpow : famA K K' ν (β s) ^ D₁ ≤ famA K K' ν (β s) ^ (D₁ + 3) := pow_le_pow_right₀ ha1 (by omega)
  have hBu0 : 0 ≤ C₁ * famA K K' ν (β s) ^ D₁ * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by positivity
  have hBv0 : 0 ≤ C₁ * famA K K' ν (β s) ^ D₁ * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by positivity
  obtain ⟨hpoint, hmass, hL2u, hL2⟩ := cold_physical_conclusions (ν := ν) (a := famA K K' ν (β s))
    (ζ := coldZeta Kc (famA K K' ν (β s))) (Bu := C₁ * famA K K' ν (β s) ^ D₁ * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) (Bv := C₁ * famA K K' ν (β s) ^ D₁ * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)))
    (ux := deriv (u s)) (vx := deriv (v s)) hν1 hν2.le ha1 hζ0 Fs.cf.hζ1.le hBu0 hBv0
    (fun x hx0 hx => (hw s hs x hx0 hx).1) (fun x hx0 hx => (hw s hs x hx0 hx).2)
  obtain ⟨hsc1, hsc2⟩ := cold_physical_scales (ν := ν) (D := D₁) (Δ := (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))) ha1 hC₁ hΔ0
    hμ0 Fs.hmu_hi Fs.hPb_hi Fs.cf.hexpP
  have hBu5 : C₁ * famA K K' ν (β s) ^ D₁ * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ))
      ≤ 5 * C₁ * famA K K' ν (β s) ^ (D₁ + 3) * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by
    have h0 : 0 ≤ C₁ * (famMu K K' ν (β s) * Pstar (famA K K' ν (β s))) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hpow h0
    nlinarith
  refine ⟨fun x hx0 hx => ?_, ?_, hmass.trans hBu5, ?_⟩
  · obtain ⟨hp1, hp2⟩ := hpoint x hx0 hx
    constructor
    · exact hp1.trans (div_le_div_of_nonneg_right hBu5 (exp_pos _).le)
    · have hq : 0 ≤ 1 + x ^ 2 / exp (-(famA K K' ν (β s) * x ^ 2 / 2)) := by positivity
      have h0 : 0 ≤ C₁ * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by positivity
      have h1 : famA K K' ν (β s) * famA K K' ν (β s) ^ D₁ ≤ famA K K' ν (β s) ^ (D₁ + 3) := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ ha1 (by omega)
      have h2 : 2 * famA K K' ν (β s) * (C₁ * famA K K' ν (β s) ^ D₁ * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)))
          ≤ 5 * C₁ * famA K K' ν (β s) ^ (D₁ + 3) * (M₀ (famA K K' ν (β s)) * β s ^ (1 - pExp ρ)) := by
        have h3 := mul_le_mul_of_nonneg_left h1 h0
        nlinarith
      exact hp2.trans (mul_le_mul_of_nonneg_right h2 hq)
  · exact (Real.sqrt_le_sqrt hL2).trans hsc2
  · exact (Real.sqrt_le_sqrt hL2u).trans hsc1


end ThermoBlowup
