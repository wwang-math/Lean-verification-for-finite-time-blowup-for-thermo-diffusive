import ThermoBlowup.TermChart
import ThermoBlowup.TermProfile
import ThermoBlowup.DynVIIC10

/-!
# Corollary `evo:terminal`: the hot bounds in physical variables

The regional hypothesis (N3) at the point `X = λx`, `2λ ≤ X ≤ 2R`, together with the logarithmic law
of the reference profile, in the form used for the terminal temperature:

* `qT = (ρ - 1)B + 2 log P + log(ν/2) - 2 log X + v + o(1)`;
* `F ≤ (qν)⁻¹C_*aδ²P^{-J}λ^{-2}e^{-T_r^ρ}` with the reference temperature `T_r = Θ + y_h/q`;
* `λ²Fe^{T^ρ} ≤ (qν)⁻¹C_*aδ²P^{-J}√(2λ/X)e^{2δ}`.
-/

open Real Set Filter Topology MeasureTheory
open ThermoBlowup.Dyn

namespace ThermoBlowup.Terminal

/-- `aⁿ - bⁿ ≤ n aⁿ⁻¹(a - b)` for `0 ≤ b ≤ a`. -/
lemma pow_sub_pow_le_mul {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (n : ℕ) :
    a ^ n - b ^ n ≤ n * a ^ (n - 1) * (a - b) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp
  rcases eq_or_lt_of_le (hb.trans hab) with ha | ha
  · have hb' : b = 0 := le_antisymm (by rw [ha]; exact hab) hb
    rw [← ha, hb']; simp
  have h1 := one_add_mul_le_pow (a := b / a - 1) (by
    have : 0 ≤ b / a := div_nonneg hb ha.le
    linarith) n
  rw [show 1 + (b / a - 1) = b / a by ring, div_pow, le_div_iff₀ (pow_pos ha n)] at h1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : (1 + ((m + 1 : ℕ) : ℝ) * (b / a - 1)) * a ^ (m + 1) =
      a ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * a ^ m * (b - a) := by
    rw [pow_succ]; field_simp
  rw [e] at h1
  rw [Nat.add_sub_cancel]
  linarith

/-- The exponential law: `z + Q_B(z) = (Θ + z/q)^ρ - B` when `Θ^ρ = B`, `qΘ = ρB`. -/
lemma law_identity {ρ : ℕ} {B Θ q z : ℝ} (hΘ : 0 < Θ) (hΘB : Θ ^ ρ = B) (hqΘ : q * Θ = ρ * B)
    (hq : 0 < q) : z + lawQB ρ B z = (Θ + z / q) ^ ρ - B := by
  unfold lawQB
  have h1 : 1 + z / ((ρ : ℝ) * B) = (Θ + z / q) / Θ := by
    rw [← hqΘ]; field_simp
  rw [h1, div_pow, hΘB]
  have hB : 0 < B := by rw [← hΘB]; positivity
  field_simp
  ring

/-- The chart trajectory of the statement layer. -/
lemma tchart_of {ν : ℝ} {ρ : ℕ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τinf : ℝ} {y : ChartTraj}
    (hTraj : y.IsChartTrajOn' PF ρ χ βmin (y.K 0) (τinf : EReal) F T 0 (Ici 0))
    (hChart : ChartTrajectory ρ 0 y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
      (fun s => (y.state s).mu ν) y.τ (y.K 0) 1) :
    TChart ρ y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
      (fun s => (y.state s).mu ν) y.τ (y.K 0) where
  ch := hChart
  contK := hTraj.1.2.2.2.1
  dK := fun s hs => (hTraj.1.2.2.2.2.2.2.2.2.1 s hs.le).hasDerivAt (Ici_mem_nhds hs)

/-- `λ² = Ae^L`. -/
lemma lam_sq (ρ : ℕ) (y : ChartTraj) (s : ℝ) :
    (y.state s).lam ρ ^ 2 = (y.state s).A * Real.exp (tL ρ y.β y.K s) := by
  unfold ChartState.lam ChartState.A tL tB
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  show ((2 : ℕ) : ℝ) * ((calW (y.β s) - chartB ρ (y.β s) (y.K s)) / 2 + y.h s) =
    2 * y.h s + (calW (y.β s) - chartB ρ (y.β s) (y.K s))
  push_cast; ring

/-- `2 log λ = 𝒲_h - B`. -/
lemma two_log_lam (ρ : ℕ) (y : ChartTraj) (s : ℝ) :
    2 * Real.log ((y.state s).lam ρ) = (y.state s).Wh - (y.state s).B ρ := by
  unfold ChartState.lam ChartState.Wh ChartState.B
  rw [Real.log_exp]; ring

lemma lam_pos' (ρ : ℕ) (y : ChartTraj) (s : ℝ) : 0 < (y.state s).lam ρ := Real.exp_pos _

/-- The coefficient `C_*aδ²P^{-J}` of the hot fuel bound (N3). -/
noncomputable def hotC (ν : ℝ) (ρ : ℕ) (M₀ Nδ : PosPoly) (Cstar Jf β : ℝ) : ℝ :=
  Cstar * Dyn.refA ν β * (Nδ.eval (Dyn.refA ν β) * deltaScale M₀ ρ (Dyn.refA ν β) β) ^ 2 * Dyn.refP ν β ^ (-Jf)

/-- `δ = N_δ(a)Δ`. -/
noncomputable def hotDelta (ν : ℝ) (ρ : ℕ) (M₀ Nδ : PosPoly) (β : ℝ) : ℝ :=
  Nδ.eval (Dyn.refA ν β) * deltaScale M₀ ρ (Dyn.refA ν β) β

/-- `2 log P + log(ν/2) - 2 log X`. -/
noncomputable def hotY (ν β X : ℝ) : ℝ :=
  2 * Real.log (Dyn.refP ν β) + Real.log (ν / 2) - 2 * Real.log X

set_option maxHeartbeats 1000000 in
/-- **The hot bounds (N3) in physical variables** (see the module docstring). -/
theorem hot_values {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ} {M₀ Nδ Nn : PosPoly}
    {Cstar S0 : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s K₀ ε X : ℝ}
    (h : TChart ρ y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
      (fun s => (y.state s).mu ν) y.τ K₀) (hs : 0 ≤ s) (hν0 : 0 < ν) (hCstar : 0 < Cstar)
    (hN : NonlinearInputsN1_N5 ν ρ C χ M₀ Nδ Nn Cstar S0 F T (y.state s))
    (hFn : ∀ X, 0 ≤ F (y.τ s) X)
    (hbh1 : 1 ≤ cutPoint C.Kh (Dyn.refP ν (y.β s))) (hbh2 : cutPoint C.Kh (Dyn.refP ν (y.β s)) ≤ 2)
    (hP0 : 0 < Dyn.refP ν (y.β s))
    (hX2 : 2 * (y.state s).lam ρ ≤ X) (hXR : X ≤ 2 * C.R)
    (hW : |Dyn.profW ν (y.β s) (X / (y.state s).lam ρ) -
      (2 * Real.log (Dyn.refP ν (y.β s)) + Real.log (ν / 2) -
        2 * Real.log (X / (y.state s).lam ρ))| ≤ ε) :
    0 ≤ T (y.τ s) X ∧
    tq y.β y.K s * T (y.τ s) X ≤ ((ρ : ℝ) - 1) * tB ρ y.β y.K s + hotY ν (y.β s) X + ε +
      2 * hotDelta ν ρ M₀ Nδ (y.β s) ∧
    ((ρ : ℝ) - 1) * tB ρ y.β y.K s + hotY ν (y.β s) X - ε -
      Nn.eval (Dyn.refA ν (y.β s)) * hotDelta ν ρ M₀ Nδ (y.β s) * √(X / (y.state s).lam ρ) ≤
        tq y.β y.K s * T (y.τ s) X ∧
    ∃ Tr : ℝ, ((ρ : ℝ) - 1) * tB ρ y.β y.K s + hotY ν (y.β s) X - ε ≤ tq y.β y.K s * Tr ∧
      tq y.β y.K s * Tr ≤ ((ρ : ℝ) - 1) * tB ρ y.β y.K s + hotY ν (y.β s) X + ε ∧
      F (y.τ s) X ≤ (tq y.β y.K s * ν)⁻¹ * hotC ν ρ M₀ Nδ Cstar C.Jf (y.β s) *
        ((y.state s).lam ρ ^ 2)⁻¹ * Real.exp (-(Tr ^ ρ)) ∧
      (0 ≤ Tr → hotY ν (y.β s) X + ε + 2 * hotDelta ν ρ M₀ Nδ (y.β s) ≤ tB ρ y.β y.K s →
        (y.state s).lam ρ ^ 2 * (F (y.τ s) X * expPow ρ (T (y.τ s) X)) ≤
          (tq y.β y.K s * ν)⁻¹ * hotC ν ρ M₀ Nδ Cstar C.Jf (y.β s) *
            √(2 * (y.state s).lam ρ / X) * Real.exp (2 * hotDelta ν ρ M₀ Nδ (y.β s))) := by
  obtain ⟨-, -, hN3, -, -⟩ := hN
  have hl0 := lam_pos' ρ y s
  have h2l := two_log_lam ρ y s
  obtain ⟨Θ, hΘ0, hΘe, hΘB, hqΘ, hΘq, -⟩ := h.amp_exists hs
  have hq0 := h.q0 hs
  have hB0 := h.B0 hs
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = (y.state s).lam ρ := ⟨_, rfl⟩
  rw [← hlam] at hl0 h2l hX2 hW ⊢
  have hX0 : 0 < X := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = X / lam := ⟨_, rfl⟩
  have hXe : lam * x = X := by rw [hx]; field_simp
  have hx2 : 2 ≤ x := by rw [hx, le_div_iff₀ hl0]; linarith
  have hx0 : 0 < x := by linarith
  have hmem : x ∈ Icc (cutPoint C.Kh ((y.state s).P ν)) (2 * (y.state s).Xi ρ C.R) := by
    refine ⟨hbh2.trans hx2, ?_⟩
    unfold ChartState.Xi
    rw [← hlam, hx]
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right hXR hl0.le
  have h3 := hN3 x hmem
  dsimp only at h3
  obtain ⟨-, hf2, -, hv1, hv2, hT0⟩ := h3
  rw [← hlam, hXe] at hT0
  replace hT0 : 0 ≤ T (y.τ s) X := hT0
  -- names
  obtain ⟨q, hq⟩ : ∃ q, q = tq y.β y.K s := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = tB ρ y.β y.K s := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = Dyn.refP ν (y.β s) := ⟨_, rfl⟩
  obtain ⟨aa, haa⟩ : ∃ aa, aa = Dyn.refA ν (y.β s) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = hotDelta ν ρ M₀ Nδ (y.β s) := ⟨_, rfl⟩
  obtain ⟨Wh, hWh⟩ : ∃ Wh, Wh = (y.state s).Wh := ⟨_, rfl⟩
  obtain ⟨yh, hyh⟩ : ∃ yh, yh = (y.state s).yh ν x := ⟨_, rfl⟩
  have e1 : (y.state s).q = q := by rw [hq]; rfl
  have e2 : (y.state s).B ρ = B := by rw [hB]; rfl
  have e3 : (y.state s).P ν = P := by rw [hP]; rfl
  have e4 : (y.state s).a ν = aa := by rw [haa]; rfl
  have e5 : Nδ.eval aa * deltaScale M₀ ρ aa (y.β s) = δ := by rw [hδ, haa]; rfl
  have e5' : Nδ.eval aa * deltaScale M₀ ρ aa (y.state s).β = δ := e5
  have e6 : (y.state s).Theta ρ = Θ := by rw [hΘe]; rfl
  have e7 : (y.state s).τ = y.τ s := rfl
  have e8 : yh = Dyn.profW ν (y.β s) x - Wh := by rw [hyh, hWh]; rfl
  have e9 : (y.state s).rawZv ν ρ T x = q * (T (y.τ s) X - Θ) - yh := by
    unfold ChartState.rawZv
    rw [e1, e6, e8, hWh, ← hlam, hXe]
    show q * (T (y.τ s) X - Θ) - Dyn.profW ν (y.β s) x + (y.state s).Wh = _
    ring
  have e10 : (y.state s).fullFuel ν ρ F x = q * ν * F (y.τ s) X := by
    unfold ChartState.fullFuel
    rw [e1, ← hlam, hXe]; rfl
  rw [← hq] at hq0 hqΘ hΘq ⊢
  rw [← hB] at hB0 hΘB hqΘ ⊢
  rw [← hδ, ← haa]
  rw [e2, ← hWh] at h2l
  rw [← hx, ← hP] at hW
  rw [← hP] at hbh1 hbh2 hP0
  rw [e4, e5'] at hv1 hv2 hf2
  rw [e3] at hv1 hf2
  rw [e9] at hv1 hv2
  rw [e10, e2, ← hyh] at hf2
  have hYx : hotY ν (y.β s) X = 2 * Real.log P + Real.log (ν / 2) - 2 * Real.log X := by
    rw [hP]; rfl
  rw [hYx]
  have hlogx : Real.log x = Real.log X - Real.log lam := by
    rw [hx, Real.log_div hX0.ne' hl0.ne']
  have hW' := abs_le.mp hW
  -- `y_h = -B + Y_X + O(ε)`
  have hy1 : yh ≤ -B + (2 * Real.log P + Real.log (ν / 2) - 2 * Real.log X) + ε := by
    rw [e8]; linarith [hW'.2]
  have hy2 : -B + (2 * Real.log P + Real.log (ν / 2) - 2 * Real.log X) - ε ≤ yh := by
    rw [e8]; linarith [hW'.1]
  have hδ0 : 0 ≤ δ := by
    -- `v ≤ 2δ` and `v ≥ -N√(x/b_h)δ`
    have ha0 : 0 ≤ aa := by rw [haa]; linarith [h.a1 hs, (rfl : (y.state s).a ν = Dyn.refA ν (y.β s))]
    rw [← e5]
    unfold deltaScale
    exact mul_nonneg (Nδ.eval_nonneg ha0)
      (mul_nonneg (M₀.eval_nonneg ha0) (Real.rpow_nonneg (h.beta0 hs).le _))
  have ha0 : 0 ≤ aa := by rw [haa]; linarith [h.a1 hs, (rfl : (y.state s).a ν = Dyn.refA ν (y.β s))]
  refine ⟨hT0, by linarith, ?_, Θ + yh / q, ?_, ?_, ?_, ?_⟩
  · have h4 : √(x / cutPoint C.Kh P) ≤ √x := by
      apply Real.sqrt_le_sqrt
      exact div_le_self hx0.le hbh1
    have h5 : Nn.eval aa * δ * √(x / cutPoint C.Kh P) ≤ Nn.eval aa * δ * √x :=
      mul_le_mul_of_nonneg_left h4 (mul_nonneg (Nn.eval_nonneg ha0) hδ0)
    rw [← hx]
    linarith
  · have : q * (Θ + yh / q) = ρ * B + yh := by rw [mul_add, hqΘ]; field_simp
    rw [this]; linarith
  · have : q * (Θ + yh / q) = ρ * B + yh := by rw [mul_add, hqΘ]; field_simp
    rw [this]; linarith
  all_goals
    -- `E₀ = λ²e^{T_r^ρ}`
    have hE0 : profEvalE ν (y.state s).β x * Real.exp (lawQB ρ B yh) =
        lam ^ 2 * Real.exp ((Θ + yh / q) ^ ρ) := by
      have h6 := law_identity (z := yh) hΘ0 hΘB hqΘ hq0
      have h7 : lam ^ 2 = Real.exp (Wh - B) := by
        rw [← h2l, ← Real.exp_log hl0, ← Real.exp_nat_mul, Real.log_exp]; push_cast; ring_nf
      unfold profEvalE
      rw [h7, ← Real.exp_add, ← Real.exp_add]
      congr 1
      have h8 : Dyn.profW ν (y.state s).β x = yh + Wh := by
        show Dyn.profW ν (y.β s) x = _
        rw [e8]; ring
      rw [h8]
      linarith
    rw [hE0] at hf2
    have hhc : Cstar * aa * δ ^ 2 * P ^ (-C.Jf) = hotC ν ρ M₀ Nδ Cstar C.Jf (y.β s) := by
      unfold hotC
      rw [← haa, e5, hP]
    rw [hhc] at hf2
    have hhc0 : 0 ≤ hotC ν ρ M₀ Nδ Cstar C.Jf (y.β s) := by
      rw [← hhc]
      exact mul_nonneg (mul_nonneg (mul_nonneg hCstar.le ha0) (sq_nonneg _))
        (Real.rpow_nonneg hP0.le _)
    have hl2 : 0 < lam ^ 2 := by positivity
    have hinv : (lam ^ 2 * Real.exp ((Θ + yh / q) ^ ρ))⁻¹ =
        (lam ^ 2)⁻¹ * Real.exp (-((Θ + yh / q) ^ ρ)) := by
      rw [mul_inv, Real.exp_neg]
    rw [hinv] at hf2
    have hqν : 0 < q * ν := by positivity
    have hF1 : F (y.τ s) X = (q * ν)⁻¹ * (q * ν * F (y.τ s) X) := by field_simp
  · have h9 : √(cutPoint C.Kh P / x) ≤ 1 := by
      have : cutPoint C.Kh P / x ≤ 1 := by rw [div_le_one hx0]; linarith
      exact (Real.sqrt_le_sqrt this).trans_eq Real.sqrt_one
    rw [hF1]
    have h10 := mul_le_mul_of_nonneg_left h9
      (mul_nonneg hhc0 (mul_nonneg (inv_pos.mpr hl2).le (Real.exp_pos (-((Θ + yh / q) ^ ρ))).le))
    rw [mul_one] at h10
    have h11 := mul_le_mul_of_nonneg_left (hf2.trans h10) (inv_pos.mpr hqν).le
    calc _ ≤ _ := h11
      _ = _ := by ring
  · intro hTr hneg
    have h9 : √(cutPoint C.Kh P / x) ≤ √(2 * lam / X) := by
      apply Real.sqrt_le_sqrt
      rw [hx, div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbh2 hl0.le) hX0.le
    -- `T^ρ ≤ T_r^ρ + 2δ`
    have hTle : T (y.τ s) X ≤ Θ + yh / q + 2 * δ / q := by
      have h12 : q * T (y.τ s) X ≤ q * (Θ + yh / q + 2 * δ / q) := by
        have : q * (Θ + yh / q + 2 * δ / q) = q * Θ + yh + 2 * δ := by field_simp
        rw [this]; linarith
      exact le_of_mul_le_mul_left h12 hq0
    have hTp : Θ + yh / q + 2 * δ / q ≤ Θ := by
      have : yh / q + 2 * δ / q = (yh + 2 * δ) / q := by ring
      have h13 : (yh + 2 * δ) / q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hq0.le
      linarith
    have h2δ : 0 ≤ 2 * δ / q := by positivity
    have hpow : T (y.τ s) X ^ ρ ≤ (Θ + yh / q) ^ ρ + 2 * δ := by
      have h14 := pow_le_pow_left₀ hT0 hTle ρ
      have h15 := pow_sub_pow_le_mul hTr (show Θ + yh / q ≤ Θ + yh / q + 2 * δ / q by linarith) ρ
      have h16 : (ρ : ℝ) * (Θ + yh / q + 2 * δ / q) ^ (ρ - 1) *
          (Θ + yh / q + 2 * δ / q - (Θ + yh / q)) ≤ 2 * δ := by
        have h17 : (ρ : ℝ) * (Θ + yh / q + 2 * δ / q) ^ (ρ - 1) ≤ q := by
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hTp _)
            (Nat.cast_nonneg ρ)).trans_eq hΘq
        have h18 := mul_le_mul_of_nonneg_right h17 h2δ
        have h19 : q * (2 * δ / q) = 2 * δ := by field_simp
        rw [h19] at h18
        have h20 : Θ + yh / q + 2 * δ / q - (Θ + yh / q) = 2 * δ / q := by ring
        rw [h20]; exact h18
      linarith
    have hexp : expPow ρ (T (y.τ s) X) ≤
        Real.exp ((Θ + yh / q) ^ ρ) * Real.exp (2 * δ) := by
      unfold expPow
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hpow
    have h21 : F (y.τ s) X ≤ (q * ν)⁻¹ * (hotC ν ρ M₀ Nδ Cstar C.Jf (y.β s) *
        ((lam ^ 2)⁻¹ * Real.exp (-((Θ + yh / q) ^ ρ))) * √(2 * lam / X)) := by
      rw [hF1]
      apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hqν).le
      refine hf2.trans (mul_le_mul_of_nonneg_left h9 ?_)
      exact mul_nonneg hhc0 (mul_nonneg (inv_pos.mpr hl2).le (Real.exp_pos _).le)
    have h22 := mul_le_mul h21 hexp (expPow_pos _ _).le ((hFn X).trans h21)
    have h23 := mul_le_mul_of_nonneg_left h22 hl2.le
    refine h23.trans (le_of_eq ?_)
    have h24 : Real.exp (-((Θ + yh / q) ^ ρ)) * Real.exp ((Θ + yh / q) ^ ρ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc lam ^ 2 * ((q * ν)⁻¹ * (hotC ν ρ M₀ Nδ Cstar C.Jf (y.β s) *
          ((lam ^ 2)⁻¹ * Real.exp (-((Θ + yh / q) ^ ρ))) * √(2 * lam / X)) *
          (Real.exp ((Θ + yh / q) ^ ρ) * Real.exp (2 * δ)))
        = (q * ν)⁻¹ * hotC ν ρ M₀ Nδ Cstar C.Jf (y.β s) * √(2 * lam / X) * Real.exp (2 * δ) *
          (lam ^ 2 * (lam ^ 2)⁻¹) *
          (Real.exp (-((Θ + yh / q) ^ ρ)) * Real.exp ((Θ + yh / q) ^ ρ)) := by ring
      _ = _ := by rw [h24, mul_inv_cancel₀ hl2.ne', mul_one, mul_one]

end ThermoBlowup.Terminal
