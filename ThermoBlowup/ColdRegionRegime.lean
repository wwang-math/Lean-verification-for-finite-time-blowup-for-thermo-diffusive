/-
# Theorem `coldregv3:theorem` in the paper's regime

This file instantiates the abstract cold-region theorem (`ColdData.cold_bvp`, with the kernel
inputs of `ColdRegionKernel.lean`) for the paper's parameters:

> Fix `c₀`, take `β` large and put `Z = 6 log β`, `P = P_*(a)`, `ℓ = 1 - (Z + c₀)/P`,
> `ζ = 1 + (z - c₀)/P`, `h = z + Z`, `b = ζ√(a/ν)`, `μ = aσ(b)`,
> `U_K(ξ) = K_{σ(b)}(ξ√(a/ν))`, `q = e^θ/(νP²) ≤ C₀β⁻⁶`, `|z - c₀| ≤ 1`, `|a - a_c(β)| ≤ 1`.

The result (`cold_region_bvp`, and `cold_region_bvp_matching` for `|a - a_c(β)| ≤ 1`) is the
existence-and-uniqueness assertion of Theorem `coldregv3:theorem` together with the bounds
`coldregv3:fuel`, `coldregv3:temperature` and `coldregv3:I`, with the explicit constant `800`.

The Kummer inputs come from the scalar theory: `U_K` solves the Kummer equation in physical
variables (`kummer_physical`), it is positive on `[0, ℓ]` because `ℓ < ζ` and `b` is the first
zero of `K_{σ(b)}`, and the concavity of `K_{σ(b)}` on `[0, b]` gives
`U_K(t)/U_K(ξ) ≤ 1 + (P/h)(ξ - t)` (this is the bound `ρ_K ≤ P/h ≤ CP/Z` of Step 1).
-/
import ThermoBlowup.ColdRegionKernel
import ThermoBlowup.ColdExistence

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-! ### The parameters -/

/-- The cut `Z = 6 log β`. -/
noncomputable def cutZ (β : ℝ) : ℝ := 6 * log β

/-- The cold-region endpoint `ℓ = 1 - (Z + c₀)/P`, `P = P_*(a)`. -/
noncomputable def ellC (c₀ β a : ℝ) : ℝ := 1 - (cutZ β + c₀) / Pstar a

/-- The Kummer profile in physical variables, `U_K(ξ) = K_{σ(b)}(ξ√(a/ν))`, `b = ζ√(a/ν)`. -/
noncomputable def UKc (K : ℝ → ℝ → ℝ) (ν c₀ a z ξ : ℝ) : ℝ :=
  K (ColdFamily.sigmaOf K (bM ν c₀ a z)) (ξ * √(a / ν))

/-- Its derivative `U_K'(ξ) = √(a/ν) K'_{σ(b)}(ξ√(a/ν))`. -/
noncomputable def UKc' (K K' : ℝ → ℝ → ℝ) (ν c₀ a z ξ : ℝ) : ℝ :=
  √(a / ν) * K' (ColdFamily.sigmaOf K (bM ν c₀ a z)) (ξ * √(a / ν))

/-! ### Concavity of `K_σ` up to its first zero -/

namespace ColdSol

variable {σ : ℝ} {K K' : ℝ → ℝ}

lemma deriv_nonpos (h : ColdSol σ K K') (hσ : 0 < σ) {b : ℝ} (hb : IsFirstZero K b) {s : ℝ}
    (hs : s ∈ Icc 0 b) : K' s ≤ 0 := by
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [← h0, h.init']
  rcases hs.2.eq_or_lt with h1 | h1
  · rw [h1]; exact (h.cold_signs hσ hb).2.le
  · exact ((h.cold_signs hσ hb).1 s ⟨h0, h1⟩).2.2.1.le

lemma second_nonpos (h : ColdSol σ K K') (hσ : 0 < σ) {b : ℝ} (hb : IsFirstZero K b) {s : ℝ}
    (hs : s ∈ Icc 0 b) : s * K' s - σ * K s ≤ 0 := by
  rcases hs.1.eq_or_lt with h0 | h0
  · rw [← h0, h.init]; linarith
  rcases hs.2.eq_or_lt with h1 | h1
  · rw [h1, hb.2.1]
    have h2 := (h.cold_signs hσ hb).2
    have h3 : b * K' b < 0 := mul_neg_of_pos_of_neg hb.1 h2
    linarith
  · exact ((h.cold_signs hσ hb).1 s ⟨h0, h1⟩).2.2.2.le

/-- `K_σ` is concave on `[0, b]`: its derivative is antitone there. -/
lemma antitoneOn_deriv (h : ColdSol σ K K') (hσ : 0 < σ) {b : ℝ} (hb : IsFirstZero K b) :
    AntitoneOn K' (Icc 0 b) := by
  intro x hx y hy hxy
  have := sub_le_sub_of_hasDerivAt_le (φ := K') (φ' := fun s => s * K' s - σ * K s)
    (ψ := fun _ => (0 : ℝ)) (ψ' := fun _ => 0) hxy (fun s hs => h.hK' s (hx.1.trans hs.1))
    (fun s _ => hasDerivAt_const s 0)
    (fun s hs => h.second_nonpos hσ hb ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩)
  simp only [sub_self] at this
  linarith

end ColdSol

/-! ### Size of the parameters -/

lemma pow4_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 4 / 24 ≤ exp x := by
  have h := Real.pow_div_factorial_le_exp x hx 4
  norm_num [Nat.factorial] at h
  exact h

/-- Size facts for `P_*(a)` when `a ≥ 400`: `270a² ≤ P`, `log P ≤ a`, `e^a ≤ P²`. -/
lemma Pstar_large {a : ℝ} (ha : 400 ≤ a) :
    270 * a ^ 2 ≤ Pstar a ∧ log (Pstar a) ≤ a ∧ exp a ≤ Pstar a ^ 2 := by
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨hlo, hhi⟩ := Pstar_bounds ha1
  have hs1 : 1 ≤ √a := by rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact sqrt_le_sqrt ha1
  have hsa : √a ≤ a := by
    calc √a = √a * 1 := (mul_one _).symm
      _ ≤ √a * √a := mul_le_mul_of_nonneg_left hs1 (sqrt_nonneg _)
      _ = a := mul_self_sqrt ha0.le
  have he := pow4_le_exp (x := a / 2) (by linarith)
  have h4 : a ^ 4 / 384 ≤ exp (a / 2) := by
    have : (a / 2) ^ 4 / 24 = a ^ 4 / 384 := by ring
    linarith
  have hE : exp (a / 2) ≤ √a * exp (a / 2) := le_mul_of_one_le_left (exp_pos _).le hs1
  have ha2 : 103680 ≤ a ^ 2 := by nlinarith
  have h270 : 270 * a ^ 2 ≤ a ^ 4 / 384 := by
    have := mul_le_mul_of_nonneg_left ha2 (sq_nonneg a)
    nlinarith
  have hP0 : 0 < Pstar a := Pstar_pos ha0
  refine ⟨by linarith, ?_, ?_⟩
  · have h4a : 4 * √a ≤ exp (a / 2) := by
      have : 4 * a ≤ 270 * a ^ 2 := by nlinarith
      linarith
    have hPe : Pstar a ≤ exp a := by
      calc Pstar a ≤ 4 * √a * exp (a / 2) := hhi
        _ ≤ exp (a / 2) * exp (a / 2) := mul_le_mul_of_nonneg_right h4a (exp_pos _).le
        _ = exp a := by rw [← exp_add, add_halves]
    calc log (Pstar a) ≤ log (exp a) := log_le_log hP0 hPe
      _ = a := log_exp a
  · calc exp a = exp (a / 2) ^ 2 := by rw [sq, ← exp_add, add_halves]
      _ ≤ (√a * exp (a / 2)) ^ 2 := pow_le_pow_left₀ (exp_pos _).le hE 2
      _ ≤ Pstar a ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2

/-- The numerical regime: `log β ≥ |c₀| + 400`, `a ≥ log β`, `|z - c₀| ≤ 1` give
`a ≥ 400`, `h = z + Z ≥ 64` and `0 ≤ Z + c₀ ≤ 7a`. -/
lemma regime_numeric {a c₀ β z : ℝ} (hβ : |c₀| + 400 ≤ log β) (ha : log β ≤ a)
    (hz : |z - c₀| ≤ 1) :
    400 ≤ a ∧ 64 ≤ z + cutZ β ∧ 0 ≤ cutZ β + c₀ ∧ cutZ β + c₀ ≤ 7 * a := by
  have hc := abs_nonneg c₀
  have hc1 := le_abs_self c₀
  have hc2 := neg_abs_le c₀
  have hz1 := abs_le.mp hz
  unfold cutZ
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### The inputs hold in the regime -/

namespace ColdFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- **The hypotheses of the abstract theorem hold in the paper's regime**, with `C_B = 16`:
for `log β ≥ |c₀| + 400`, `a ≥ log β`, `|z - c₀| ≤ 1`, `ν ∈ [1/2, 1]`, the Kummer profile
`U_K = K_{σ(b)}(ξ√(a/ν))` on `[0, ℓ]` satisfies `ColdData` with `P = P_*(a)`, `μ = aσ(b)`. -/
theorem coldData_regime (hF : ColdFamily K K') {c₀ β ν a z : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (hβ : |c₀| + 400 ≤ log β) (ha : log β ≤ a) (hz : |z - c₀| ≤ 1) :
    ColdData ν a (muK K ν c₀ a z) (ellC c₀ β a) (Pstar a) 16 (UKc K ν c₀ a z)
      (UKc' K K' ν c₀ a z) := by
  obtain ⟨ha4, hh, hZ0, hZ1⟩ := regime_numeric hβ ha hz
  obtain ⟨hP270, hlogP, heaP⟩ := Pstar_large ha4
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  have hW1 : Wd a 1 = Pstar a := Wd_one ha0
  set P := Pstar a with hPdef
  set Z := cutZ β with hZdef
  set ℓ := ellC c₀ β a with hℓdef
  set h := z + Z with hhdef
  have ha2 : 400 * a ≤ a ^ 2 := by nlinarith
  have hP64 : 64 * a ≤ P := by nlinarith
  have hP0 : 0 < P := by nlinarith
  have hP1 : 1 ≤ P := by nlinarith
  have hP0' : P ≠ 0 := hP0.ne'
  have hh0 : h ≠ 0 := by linarith
  -- `ℓ ∈ [1/2, 1]`
  have hℓe : ℓ = 1 - (Z + c₀) / P := rfl
  have hZP : (Z + c₀) / P ≤ 1 / 2 := by
    rw [div_le_iff₀ hP0]; nlinarith
  have hℓ1 : ℓ ≤ 1 := by rw [hℓe]; linarith [div_nonneg hZ0 hP0.le]
  have hℓ2 : 1 / 2 ≤ ℓ := by rw [hℓe]; linarith
  -- the zero `ζ` and `b`
  set ζ := xiM c₀ a z with hζdef
  have hζe : ζ = 1 + (z - c₀) / P := rfl
  have hζℓ : ζ - ℓ = h / P := by rw [hζe, hℓe, hhdef]; field_simp; ring
  have hhP : 0 < h / P := div_pos (by linarith) hP0
  have hζ2 : 1 / 2 ≤ ζ := by
    rw [hζe]
    have h1 : -1 ≤ z - c₀ := (abs_le.mp hz).1
    have h2 : -1 / P ≤ (z - c₀) / P := div_le_div_of_nonneg_right h1 hP0.le
    have h3 : 1 / P ≤ 1 / 2 := by rw [div_le_div_iff₀ hP0 (by norm_num)]; linarith
    have e : -1 / P = -(1 / P) := by ring
    linarith
  set r := √(a / ν) with hrdef
  have hr20 : 20 ≤ r := by
    rw [hrdef, show (20 : ℝ) = √400 by
      rw [show (400 : ℝ) = 20 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    apply sqrt_le_sqrt
    rw [le_div_iff₀ hν0]; nlinarith [hν.2]
  have hr0 : 0 < r := by linarith
  set b := bM ν c₀ a z with hbdef
  have hbe : b = ζ * r := rfl
  have hb1 : 1 ≤ b := by rw [hbe]; nlinarith
  obtain ⟨hσmem, hσb⟩ := hF.sigmaOf_spec hb1
  set σ := sigmaOf K b with hσdef
  have hσ0 : 0 < σ := hσmem.1
  have hsol := hF σ hσ0
  have hbz : IsFirstZero (K σ) b := by
    have := hF.isFirstZero hσ0
    rwa [hσb] at this
  refine ColdData.of_inputs (R := P / h) (L₀ := 128 * log P) hν ha0 (by linarith) hℓ1 hP1
    (div_nonneg hP0.le (by linarith)) ?_ heaP ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- `2R + 2a ≤ P/16`
    have h1 : P / h ≤ P / 64 := div_le_div_of_nonneg_left hP0.le (by norm_num) hh
    linarith
  · -- `P⁶ ≤ e^{L₀/8}`
    have e : exp (128 * log P / 8) = P ^ 16 := by
      rw [show 128 * log P / 8 = ((16 : ℕ) : ℝ) * log P by push_cast; ring, exp_nat_mul,
        exp_log hP0]
    rw [e]
    exact pow_le_pow_right₀ hP1 (by norm_num)
  · -- `W' ≥ P/4` near the edge
    intro s hs
    have hlogP0 : 0 ≤ log P := log_nonneg hP1
    have h1s : 1 - s ≤ (Z + c₀ + 128 * log P) / P := by
      have h1 : 1 - s ≤ 1 - (ℓ - 128 * log P / P) := by linarith [hs.1]
      rw [hℓe] at h1
      calc 1 - s ≤ 1 - (1 - (Z + c₀) / P - 128 * log P / P) := h1
        _ = (Z + c₀ + 128 * log P) / P := by ring
    have has : a * (1 - s) ≤ 1 / 2 := by
      have h2 : (Z + c₀ + 128 * log P) / P ≤ 135 * a / P :=
        div_le_div_of_nonneg_right (by linarith) hP0.le
      have h3 : a * (135 * a / P) ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hP0]
        have e : a * (135 * a) = 135 * a ^ 2 := by ring
        rw [e]; linarith
      calc a * (1 - s) ≤ a * (135 * a / P) := mul_le_mul_of_nonneg_left (h1s.trans h2) ha0.le
        _ ≤ 1 / 2 := h3
    have hs0 : 0 ≤ s := by
      by_contra hneg
      push Not at hneg
      have : a * 1 ≤ a * (1 - s) := mul_le_mul_of_nonneg_left (by linarith) ha0.le
      linarith
    have := Wd_ge_quarter ha0.le ⟨hs0, hs.2.trans hℓ1⟩ (by rw [hW1]; linarith) has
    rwa [hW1] at this
  · -- the Kummer equation, first order
    intro ξ hξ
    exact (kummer_physical ha0 hν0 hsol hξ.1).1
  · -- the Kummer equation, second order
    intro ξ hξ
    exact (kummer_physical ha0 hν0 hsol hξ.1).2
  · show K σ (0 * r) = 1
    rw [zero_mul]; exact hsol.init
  · show r * K' σ (0 * r) = 0
    rw [zero_mul, hsol.init', mul_zero]
  · intro ξ hξ
    have hξr : ξ * r ≤ b := by
      rw [hbe]; exact mul_le_mul_of_nonneg_right (by linarith [hξ.2]) hr0.le
    exact (hsol.K_mem hσ0 hbz ⟨mul_nonneg hξ.1 hr0.le, hξr⟩).2
  · -- the concavity ratio bound with `R = P/h`
    intro t ξ ht htξ hξℓ
    have hξζ : ξ < ζ := by linarith
    have hyB : ξ * r < b := by rw [hbe]; exact mul_lt_mul_of_pos_right hξζ hr0
    have hx0 : 0 ≤ t * r := mul_nonneg ht hr0.le
    have hxy : t * r ≤ ξ * r := mul_le_mul_of_nonneg_right htξ hr0.le
    have hpos : 0 < K σ (ξ * r) := hbz.2.2 _ ⟨hx0.trans hxy, hyB⟩
    obtain ⟨c1, c2⟩ := concave_ratio hx0 hxy hyB (fun s hs => hsol.hK s hs.1)
      (hsol.antitoneOn_deriv hσ0 hbz) hbz.2.1 (fun s hs => hsol.deriv_nonpos hσ0 hbz hs)
    refine ⟨hpos, c1, c2.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hpos.le
    have e : (ξ * r - t * r) / (b - ξ * r) = (ξ - t) / (ζ - ξ) := by
      rw [hbe, ← sub_mul, ← sub_mul, mul_div_mul_right _ _ hr0.ne']
    rw [e]
    have h1 : h / P ≤ ζ - ξ := by linarith
    have h2 : (ξ - t) / (ζ - ξ) ≤ (ξ - t) / (h / P) :=
      div_le_div_of_nonneg_left (by linarith) hhP h1
    have h3 : (ξ - t) / (h / P) = P / h * (ξ - t) := by field_simp
    linarith

end ColdFamily

/-! ### The theorem -/

/-- **The solution assertions of Theorem `coldregv3:theorem`** for given `U, U', w, w'`: the
boundary problem on `[0, ℓ]`, the class `w = w_θ + φ` with the bound on `φ`, the bounds
`coldregv3:fuel`, `coldregv3:temperature`, `coldregv3:I` (with `C = 800`), and uniqueness in
the class `0 ≤ φ ≤ 1`. Here `P = P_*(a)`, `ℓ = 1 - (Z + c₀)/P`, `μ = aσ(b)`,
`U_K = K_{σ(b)}(ξ√(a/ν))`, `q = e^θ/(νP²)`, `w_θ = θ - d`, `φ = w - w_θ`,
`χ = log(U/U_K)`, `ψ = ρ_K - ρ = U'/U - U_K'/U_K`, `I = β e^{aξ²/2}∫₀^ξ e^{-at²/2}e^wU`. -/
def ColdRegionSol (K K' : ℝ → ℝ → ℝ) (ν c₀ β a z θ : ℝ) (U U' w w' : ℝ → ℝ) : Prop :=
    (∀ ξ ∈ Icc 0 (ellC c₀ β a), HasDerivAt U (U' ξ) ξ ∧
      HasDerivAt U' ((a * ξ * U' ξ - (muK K ν c₀ a z - exp (w ξ)) * U ξ) / ν) ξ ∧
      HasDerivAt w (w' ξ) ξ ∧ HasDerivAt w' (a * ξ * w' ξ - β * exp (w ξ) * U ξ + 2 * a) ξ) ∧
    U 0 = 1 ∧ U' 0 = 0 ∧ w' 0 = 0 ∧ w (ellC c₀ β a) = θ ∧
    (∀ ξ ∈ Icc 0 (ellC c₀ β a), 0 ≤ w ξ - (θ - depth a (ellC c₀ β a) ξ) ∧
      w ξ - (θ - depth a (ellC c₀ β a) ξ) ≤ 800 * β * (exp θ / (ν * Pstar a ^ 2))) ∧
    (∀ ξ ∈ Icc 0 (ellC c₀ β a), 0 < U ξ ∧ UKc K ν c₀ a z ξ ≤ U ξ ∧
      0 ≤ log (U ξ / UKc K ν c₀ a z ξ) ∧
      log (U ξ / UKc K ν c₀ a z ξ) ≤ 800 * (exp θ / (ν * Pstar a ^ 2)) ∧
      0 ≤ U' ξ / U ξ - UKc' K K' ν c₀ a z ξ / UKc K ν c₀ a z ξ ∧
      U' ξ / U ξ - UKc' K K' ν c₀ a z ξ / UKc K ν c₀ a z ξ ≤
        800 * Pstar a ^ 2 * (exp θ / (ν * Pstar a ^ 2)) * kernelB (Pstar a) (ellC c₀ β a) ξ) ∧
    (∀ ξ ∈ Icc 0 (ellC c₀ β a),
      w' ξ = Wd a ξ - β * innerI a (fun t => exp (w t) * U t) ξ ∧
      0 ≤ β * innerI a (fun t => exp (w t) * U t) ξ ∧
      β * innerI a (fun t => exp (w t) * U t) ξ ≤
        800 * β * Pstar a ^ 2 * (exp θ / (ν * Pstar a ^ 2)) *
          kernelB (Pstar a) (ellC c₀ β a) ξ) ∧
    (∀ V V' v v' : ℝ → ℝ,
      (∀ ξ ∈ Icc 0 (ellC c₀ β a), HasDerivAt V (V' ξ) ξ ∧
        HasDerivAt V' ((a * ξ * V' ξ - (muK K ν c₀ a z - exp (v ξ)) * V ξ) / ν) ξ ∧
        HasDerivAt v (v' ξ) ξ ∧ HasDerivAt v' (a * ξ * v' ξ - β * exp (v ξ) * V ξ + 2 * a) ξ) →
      V 0 = 1 → V' 0 = 0 → v' 0 = 0 → v (ellC c₀ β a) = θ →
      (∀ ξ ∈ Icc 0 (ellC c₀ β a), 0 ≤ v ξ - (θ - depth a (ellC c₀ β a) ξ) ∧
        v ξ - (θ - depth a (ellC c₀ β a) ξ) ≤ 1) →
      ∀ ξ ∈ Icc 0 (ellC c₀ β a), V ξ = U ξ ∧ v ξ = w ξ)

/-- **The conclusion of Theorem `coldregv3:theorem`** (existence, uniqueness and the bounds)
for the parameters `ν, c₀, β, a, z, θ`. -/
def ColdRegionConclusion (K K' : ℝ → ℝ → ℝ) (ν c₀ β a z θ : ℝ) : Prop :=
  ∃ U U' w w' : ℝ → ℝ, ColdRegionSol K K' ν c₀ β a z θ U U' w w'

namespace ColdFamily

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 1000000 in
/-- **Theorem `coldregv3:theorem`: existence, uniqueness and the bounds** (in the paper's
regime). Fix `c₀` and `C₀`. For every sufficiently large `β`, every `ν ∈ [1/2, 1]`, every
`a ≥ log β` (this holds when `|a - a_c(β)| ≤ 1`, see `cold_region_bvp_matching`), every `z`
with `|z - c₀| ≤ 1` and every `θ` with `q = e^θ/(νP²) ≤ C₀β⁻⁶`, the cold boundary problem has
exactly one solution in the class `w = w_θ + φ`, `0 ≤ φ ≤ 1`, and it satisfies
`0 ≤ χ ≤ 800q`, `0 ≤ ψ ≤ 800P²qB`, `0 ≤ φ ≤ 800βq`, `w' = W' - I`, `0 ≤ I ≤ 800βP²qB`. -/
theorem cold_region_bvp_unif (hF : ColdFamily K K') (M C₀ : ℝ) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ c₀ : ℝ, |c₀| ≤ M → ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ a z θ : ℝ, log β ≤ a →
      |z - c₀| ≤ 1 → exp θ / (ν * Pstar a ^ 2) ≤ C₀ / β ^ 6 →
      ColdRegionConclusion K K' ν c₀ β a z θ := by
  refine ⟨max (exp (|M| + 400)) (3000 * |C₀| + 1),
    le_max_of_le_right (by linarith [abs_nonneg C₀]), ?_⟩
  intro c₀ hc₀ β hβ ν hν a z θ ha hz hq
  have hβ1 : exp (|M| + 400) ≤ β := le_of_max_le_left hβ
  have hβ2 : 3000 * |C₀| + 1 ≤ β := le_of_max_le_right hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (exp_pos _) hβ1
  have hβ1' : 1 ≤ β := by linarith [abs_nonneg C₀]
  have hlogβ : |c₀| + 400 ≤ log β := by
    have hcM : |c₀| + 400 ≤ |M| + 400 := by linarith [le_abs_self M]
    rw [← log_exp (|c₀| + 400)]
    exact log_le_log (exp_pos _) ((exp_le_exp.mpr hcM).trans hβ1)
  have hD := hF.coldData_regime hν hlogβ ha hz
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha0 : 0 < a := by linarith [abs_nonneg c₀]
  have hP0 : 0 < Pstar a := Pstar_pos ha0
  set P := Pstar a with hPdef
  set E := exp θ with hEdef
  have hE0 : 0 < E := exp_pos θ
  set q := E / (ν * P ^ 2) with hqdef
  have hq0 : 0 < q := by positivity
  have he1 : exp 1 < 2.72 := by linarith [exp_one_lt_d9]
  have he0 := exp_pos (1 : ℝ)
  have hexp : exp (θ + 1) = E * exp 1 := exp_add θ 1
  have hβ6 : β ≤ β ^ 6 := le_self_pow₀ hβ1' (by norm_num)
  have hβ5 : β ≤ β ^ 5 := le_self_pow₀ hβ1' (by norm_num)
  have hC0 : 0 < C₀ := by
    have h1 : 0 < C₀ / β ^ 6 := lt_of_lt_of_le hq0 hq
    exact (div_pos_iff_of_pos_right (by positivity)).mp h1
  have hCβ : C₀ / β ≤ 1 / 3000 := by
    rw [div_le_div_iff₀ hβ0 (by norm_num)]
    rw [abs_of_pos hC0] at hβ2
    linarith
  have hq1 : q ≤ 1 / 3000 := by
    calc q ≤ C₀ / β ^ 6 := hq
      _ ≤ C₀ / β := div_le_div_of_nonneg_left hC0.le hβ0 hβ6
      _ ≤ 1 / 3000 := hCβ
  have hq2 : β * q ≤ 1 / 3000 := by
    calc β * q ≤ β * (C₀ / β ^ 6) := mul_le_mul_of_nonneg_left hq hβ0.le
      _ = C₀ / β ^ 5 := by field_simp
      _ ≤ C₀ / β := div_le_div_of_nonneg_left hC0.le hβ0 hβ5
      _ ≤ 1 / 3000 := hCβ
  have hνβq : ν * (β * q) ≤ β * q := by
    have := mul_le_mul_of_nonneg_right hν.2 (mul_nonneg hβ0.le hq0.le)
    linarith
  -- the two smallness conditions
  have eS1 : 9 * exp (θ + 1) * 16 / (ν * P ^ 2) = 144 * exp 1 * q := by
    rw [hexp, hqdef]; ring
  have eS2 : 27 * β * exp (θ + 1) * 16 / P ^ 2 = 432 * exp 1 * (ν * (β * q)) := by
    rw [hexp, hqdef]; field_simp; norm_num
  have hS1 : 9 * exp (θ + 1) * 16 / (ν * P ^ 2) ≤ 1 / 2 := by
    rw [eS1]; nlinarith
  have hS2 : 27 * β * exp (θ + 1) * 16 / P ^ 2 ≤ 1 / 2 := by
    rw [eS2]
    have h1 : 432 * exp 1 * (ν * (β * q)) ≤ 432 * exp 1 * (β * q) :=
      mul_le_mul_of_nonneg_left hνβq (by positivity)
    nlinarith
  obtain ⟨U, U', w, w', hsol, h0, h0', hw0', hwℓ, hφ, hfuel, hI, huniq⟩ :=
    hD.cold_bvp hβ0 hS1 hS2
  refine ⟨U, U', w, w', hsol, h0, h0', hw0', hwℓ, ?_, ?_, ?_, huniq⟩
  · intro ξ hξ
    obtain ⟨h1, h2⟩ := hφ ξ hξ
    refine ⟨h1, h2.trans ?_⟩
    have e : 18 * β * exp (θ + 1) * 16 / P ^ 2 = 288 * exp 1 * (ν * (β * q)) := by
      rw [hexp, hqdef]; field_simp; norm_num
    rw [e]
    have h3 : 288 * exp 1 * (ν * (β * q)) ≤ 288 * exp 1 * (β * q) :=
      mul_le_mul_of_nonneg_left hνβq (by positivity)
    have h4 : 288 * exp 1 * (β * q) ≤ 800 * (β * q) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · intro ξ hξ
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hfuel ξ hξ
    refine ⟨h1, h2, h3, h4.trans ?_, h5, h6.trans ?_⟩
    · rw [eS1]
      exact mul_le_mul_of_nonneg_right (by linarith) hq0.le
    · have e : exp (θ + 1) * 16 / ν * kernelB P (ellC c₀ β a) ξ =
          16 * exp 1 * (P ^ 2 * q * kernelB P (ellC c₀ β a) ξ) := by
        rw [hexp, hqdef]; field_simp
      rw [e]
      have hB := kernelB_pos (ℓ := ellC c₀ β a) (ξ := ξ) hP0
      have h7 : 0 ≤ P ^ 2 * q * kernelB P (ellC c₀ β a) ξ := by positivity
      have h8 : 16 * exp 1 * (P ^ 2 * q * kernelB P (ellC c₀ β a) ξ) ≤
          800 * (P ^ 2 * q * kernelB P (ellC c₀ β a) ξ) :=
        mul_le_mul_of_nonneg_right (by linarith) h7
      linarith
  · intro ξ hξ
    obtain ⟨h1, h2, h3⟩ := hI ξ hξ
    refine ⟨h1, h2, h3.trans ?_⟩
    have hB := kernelB_pos (ℓ := ellC c₀ β a) (ξ := ξ) hP0
    have e : 2 * β * exp (θ + 1) * 16 * kernelB P (ellC c₀ β a) ξ =
        32 * exp 1 * ν * (β * P ^ 2 * q * kernelB P (ellC c₀ β a) ξ) := by
      rw [hexp, hqdef]; field_simp; norm_num
    rw [e]
    have h7 : 0 ≤ β * P ^ 2 * q * kernelB P (ellC c₀ β a) ξ := by positivity
    have h8 : 32 * exp 1 * ν ≤ 800 := by nlinarith [hν.2]
    have h9 := mul_le_mul_of_nonneg_right h8 h7
    linarith

/-- `cold_region_bvp_unif` at a single `c₀`. -/
theorem cold_region_bvp (hF : ColdFamily K K') (c₀ C₀ : ℝ) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ a z θ : ℝ, log β ≤ a →
      |z - c₀| ≤ 1 → exp θ / (ν * Pstar a ^ 2) ≤ C₀ / β ^ 6 →
      ColdRegionConclusion K K' ν c₀ β a z θ := by
  obtain ⟨β₀, h1, h⟩ := hF.cold_region_bvp_unif |c₀| C₀
  exact ⟨β₀, h1, h c₀ le_rfl⟩

/-- **Theorem `coldregv3:theorem` for `|a - a_c(β)| ≤ 1`.** With `a_c(β)` the matching root of
Corollary `coldv3:matching` (`acRoot`), for large `β` every `a` with `|a - a_c(β)| ≤ 1` satisfies
`a ≥ log β`, so `cold_region_bvp` applies. -/
theorem cold_region_bvp_matching (hF : ColdFamily K K') (c₀ C₀ : ℝ) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ a z θ : ℝ,
      |a - acRoot K K' ν c₀ (coldA K K') β| ≤ 1 → |z - c₀| ≤ 1 →
      exp θ / (ν * Pstar a ^ 2) ≤ C₀ / β ^ 6 →
      ColdRegionConclusion K K' ν c₀ β a z θ := by
  obtain ⟨β₁, -, -, hroot⟩ := hF.coldA_spec
  set A := coldA K K' with hAdef
  obtain ⟨β₂, -, hmain⟩ := hF.cold_region_bvp c₀ C₀
  refine ⟨max (max β₁ β₂) (exp 14) + 1, fun β hβ ν hν a z θ ha hz hq => ?_⟩
  have hβ₁ : β₁ < β := by
    have := le_max_left β₁ β₂
    have := le_max_left (max β₁ β₂) (exp 14)
    linarith
  have hβ₂ : β₂ ≤ β := by
    have := le_max_right β₁ β₂
    have := le_max_left (max β₁ β₂) (exp 14)
    linarith
  have hβe : exp 14 < β := by
    have := le_max_right (max β₁ β₂) (exp 14)
    linarith
  have hlogβ : 14 < log β := by
    rw [← log_exp 14]; exact log_lt_log (exp_pos _) hβe
  obtain ⟨-, -, -, hac, -⟩ := hroot ν hν c₀ β hβ₁
  have hll : log (log β) ≤ log β / 2 := log_le_half (by linarith)
  have hla : log β ≤ a := by
    have h1 := (abs_le.mp hac).1
    have h2 := (abs_le.mp ha).1
    linarith
  exact hmain β hβ₂ ν hν a z θ hla hz hq

end ColdFamily

end ThermoBlowup
