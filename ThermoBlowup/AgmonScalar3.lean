/-
# Task B, part 3: the Agmon weighted energy estimate (milestone M2)

For `u` in the domain with `(z - T)u = f`, `z` in the sector and a real weight `φ` with
`|φ'| ≤ L`, `65L ≤ √|z|` (i.e. `L ≤ κ√R` with `κ = 1/65`), `φ` bounded above, the function
`v = e^φû` satisfies (`agmon_weighted_energy`)
`ν‖v'‖² + (1 - ν)(a²/2)‖xv‖² + ‖E^{1/2}v‖² + |z|‖v‖² ≤ (1024/|z|)‖e^φf‖²`
(norms in `L²(m)`), i.e. `‖e^φu‖²_{V_R} ≤ C‖e^φf‖²/R`; in particular `‖e^φu‖ ≤ 32‖e^φf‖/|z|`.

Proof (Agmon): test the equation with `w = e^{2φ}û` through the weak form
(`inner_commonOp_weak`); in terms of `v` the tested form is the formal form of `v`,
`z‖v‖² + ν‖v'‖² + (1 - ν)a⟨xv, v'⟩ - ⟨v, Vv⟩`, plus the commutator
`ν(⟨φ'v, v'⟩ - ⟨v', φ'v⟩ - ‖φ'v‖²) - (1 - ν)a⟨v, φ'xv⟩`; no second derivative of `φ` appears.
The formal form is coercive by the moment identity (`Nice.moment_identity`) and the same rotation as
in M1 (`formal_coercive`); the commutator is absorbed (`agmon_absorb_sector`). The constants are
independent of `E`, `a`, `ν`, `μ` and of `sup φ`.
-/
import ThermoBlowup.AgmonScalar2

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.AgmonScalar

/-! ### The algebra -/

/-- **The rotated coercivity of the formal form** (real-number form): with
`Q = νD + (1 - ν)(a²/2)M`, `2Re X = aM - S`, `(Im X)² ≤ MD`, `Re z + |Im z| ≥ R/4`, `R ≥ 10a`:
`Q/4 + (μS - P) + (R/8)S ≤ Re B + |Im B|` for `B = zS + νD + (1 - ν)aX - P`. -/
theorem formal_coercive {zr zi S D M Xr Xi Pr R a ν μ : ℝ} (hrot : R / 4 ≤ zr + |zi|)
    (hR : 10 * a ≤ R) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμa : μ ≤ a) (hS : 0 ≤ S)
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hXr : 2 * Xr = a * M - S) (hXi : Xi ^ 2 ≤ M * D) :
    (ν * D + (1 - ν) * (a ^ 2 / 2) * M) / 4 + (μ * S - Pr) + R / 8 * S ≤
      (zr * S + ν * D + (1 - ν) * a * Xr - Pr) + |zi * S + (1 - ν) * a * Xi| := by
  set Q := ν * D + (1 - ν) * (a ^ 2 / 2) * M with hQ
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ 1 - ν := by linarith
    positivity
  -- `|(1 - ν)aXi| ≤ (3/4)Q`
  have hX : |(1 - ν) * a * Xi| ≤ 3 / 4 * Q := by
    have h1 : ((1 - ν) * a * Xi) ^ 2 ≤ (1 - ν) ^ 2 * a ^ 2 * (M * D) := by
      rw [show ((1 - ν) * a * Xi) ^ 2 = (1 - ν) ^ 2 * a ^ 2 * Xi ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left hXi (by positivity)
    have h2 : (1 - ν) ^ 2 * a ^ 2 * (M * D) ≤ (3 / 4 * Q) ^ 2 := by
      have hνD : 0 ≤ ν * D := by nlinarith
      have hY : 0 ≤ (1 - ν) * (a ^ 2 / 2) * M := by
        have : 0 ≤ 1 - ν := by linarith
        positivity
      -- `(1-ν)²a²MD ≤ 2(1-ν)/ν·(νD)·(1-ν)(a²/2)M ≤ 2·X·Y ≤ Q²/2`
      have h3 : (1 - ν) ^ 2 * a ^ 2 * (M * D) ≤ 2 * (ν * D) * ((1 - ν) * (a ^ 2 / 2) * M) := by
        have : (1 - ν) * (1 - ν) ≤ (1 - ν) * ν := mul_le_mul_of_nonneg_left (by linarith)
          (by linarith)
        have hMD : 0 ≤ a ^ 2 * (M * D) := by positivity
        nlinarith
      nlinarith [sq_nonneg (ν * D - (1 - ν) * (a ^ 2 / 2) * M)]
    exact abs_le_of_sq_le_sq' (h1.trans h2) (by positivity) |>.elim
      (fun h h' => abs_le.mpr ⟨h, h'⟩)
  have hI : |zi| * S - |(1 - ν) * a * Xi| ≤ |zi * S + (1 - ν) * a * Xi| := by
    have e : |zi| * S = |zi * S| := by rw [abs_mul, abs_of_nonneg hS]
    rw [e]
    have h := abs_sub_abs_le_abs_sub (zi * S) (-((1 - ν) * a * Xi))
    rw [abs_neg, sub_neg_eq_add] at h
    exact h
  have hrS : R / 4 * S ≤ (zr + |zi|) * S := mul_le_mul_of_nonneg_right hrot hS
  have hνS : (1 - ν) * a / 2 * S ≤ a / 4 * S := mul_le_mul_of_nonneg_right (by nlinarith) hS
  have hμS : μ * S ≤ a * S := mul_le_mul_of_nonneg_right hμa hS
  have hRS : 10 * a * S ≤ R * S := mul_le_mul_of_nonneg_right hR hS
  have hXr' : (1 - ν) * a * Xr = (1 - ν) * (a ^ 2 / 2) * M - (1 - ν) * a / 2 * S := by
    have : Xr = (a * M - S) / 2 := by linarith
    rw [this]; ring
  nlinarith

/-- **The absorption of the commutator** (`agmonv4:scalar`, the choice of `κ`): if
`|err| ≤ ν(2Lsd + L²s²) + (1 - ν)aLsm`, `Q ≥ νd² + (1 - ν)(a²/2)m²` and `4225L² ≤ R`, then
`2|err| ≤ Q/8 + Rs²/16`. -/
theorem agmon_absorb_sector {e L s d m Q R a ν : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (he : e ≤ ν * (2 * L * s * d + L ^ 2 * s ^ 2) + (1 - ν) * a * L * s * m)
    (hQ : ν * d ^ 2 + (1 - ν) * (a ^ 2 / 2) * m ^ 2 ≤ Q) (hLR : 4225 * L ^ 2 ≤ R) :
    2 * e ≤ Q / 8 + R / 16 * s ^ 2 := by
  have hν0 : 0 ≤ ν := by linarith
  have h1ν : 0 ≤ 1 - ν := by linarith
  set T := L ^ 2 * s ^ 2 with hT
  have hT0 : 0 ≤ T := by positivity
  -- `4νLsd ≤ νd²/16 + 64νT`
  have h1 : 4 * ν * L * s * d ≤ ν * d ^ 2 / 16 + 64 * ν * T := by
    have := mul_nonneg hν0 (sq_nonneg (d / 4 - 8 * L * s))
    nlinarith
  -- `2(1-ν)aLsm ≤ (1-ν)a²m²/64 + 64(1-ν)T`
  have h2 : 2 * (1 - ν) * a * L * s * m ≤ (1 - ν) * a ^ 2 * m ^ 2 / 64 + 64 * (1 - ν) * T := by
    have := mul_nonneg h1ν (sq_nonneg (a * m / 8 - 8 * L * s))
    nlinarith
  have h3 : (1 - ν) * a ^ 2 * m ^ 2 / 64 ≤ (1 - ν) * (a ^ 2 / 2) * m ^ 2 / 16 := by
    have : 0 ≤ (1 - ν) * a ^ 2 * m ^ 2 := by positivity
    nlinarith
  have hνd : ν * d ^ 2 / 16 + (1 - ν) * (a ^ 2 / 2) * m ^ 2 / 16 ≤ Q / 16 := by linarith
  have hTR : T ≤ R / 4225 * s ^ 2 := by
    have : L ^ 2 ≤ R / 4225 := by linarith
    simp only [hT]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg s)
  have hQ0 : 0 ≤ Q := le_trans (by positivity) hQ
  have hνT : 2 * ν * T + 64 * ν * T + 64 * (1 - ν) * T ≤ 66 * T := by nlinarith
  have hs2 : 0 ≤ R / 4225 * s ^ 2 := le_trans hT0 hTR
  have he2 : 2 * e ≤ 4 * ν * L * s * d + 2 * ν * T + 2 * (1 - ν) * a * L * s * m := by
    simp only [hT]; nlinarith
  nlinarith

/-! ### The weighted energy estimate -/

/-- The weighted function `e^{φ}f`. -/
noncomputable def wfun (φ : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := (Real.exp (φ x) : ℂ) * f x

/-- Its derivative `φ'e^{φ}f + e^{φ}f'`. -/
noncomputable def wfunD (φ φ' : ℝ → ℝ) (f f' : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((φ' x * Real.exp (φ x) : ℝ) : ℂ) * f x + (Real.exp (φ x) : ℂ) * f' x

/-- Hypotheses on the Agmon weight: `φ` is `C¹`, `|φ'| ≤ L`, `φ ≤ B`. -/
structure AgmonWeight (φ φ' : ℝ → ℝ) (L B : ℝ) : Prop where
  deriv : ∀ x, HasDerivAt φ (φ' x) x
  contD : Continuous φ'
  bound : ∀ x, |φ' x| ≤ L
  upper : ∀ x, φ x ≤ B

namespace AgmonWeight

variable {φ φ' : ℝ → ℝ} {L B : ℝ}

lemma L_nonneg (h : AgmonWeight φ φ' L B) : 0 ≤ L := (abs_nonneg _).trans (h.bound 0)

lemma cont (h : AgmonWeight φ φ' L B) : Continuous φ :=
  continuous_iff_continuousAt.mpr fun x => (h.deriv x).continuousAt

lemma exp_deriv (h : AgmonWeight φ φ' L B) (x : ℝ) :
    HasDerivAt (fun x => Real.exp (φ x)) (φ' x * Real.exp (φ x)) x :=
  ((h.deriv x).exp).congr_deriv (by ring)

lemma exp_bound (h : AgmonWeight φ φ' L B) (x : ℝ) : |Real.exp (φ x)| ≤ Real.exp B := by
  rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (h.upper x)

lemma expD_bound (h : AgmonWeight φ φ' L B) (x : ℝ) :
    |φ' x * Real.exp (φ x)| ≤ L * Real.exp B := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (h.bound x) (Real.exp_le_exp.mpr (h.upper x)) (Real.exp_pos _).le h.L_nonneg

lemma expD_cont (h : AgmonWeight φ φ' L B) : Continuous fun x => φ' x * Real.exp (φ x) :=
  h.contD.mul (Real.continuous_exp.comp h.cont)

lemma exp_meas (h : AgmonWeight φ φ' L B) : Measurable fun x => Real.exp (φ x) :=
  (Real.continuous_exp.comp h.cont).measurable

/-- `e^φf` is nice when `f` is. -/
lemma nice {a : ℝ} (h : AgmonWeight φ φ' L B) {f f' : ℝ → ℂ} (hf : Nice a f f') :
    Nice a (wfun φ f) (wfunD φ φ' f f') :=
  hf.mul_weight h.exp_deriv h.expD_cont h.exp_bound h.expD_bound

end AgmonWeight

section Agmon

variable {a : ℝ} {ha : 0 < a} {ν : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ}
  {hV : Measurable V} {K : ℝ} {hK0 : 0 ≤ K} {hK : ∀ x, |V x| ≤ K} {μ : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)
local notation "𝐓" => commonOp ha hν1 hν2 V hV hK0 hK

/-- `⟨w, Mv⟩ = ⟨Mw, v⟩` for a real multiplier. -/
lemma inner_mulOp_left (W : ℝ → ℝ) (hW : Measurable W) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, |W x| ≤ C) (u v : 𝓗) :
    inner ℂ (mulOp W hW hC0 hC u) v = inner ℂ u (mulOp W hW hC0 hC v) :=
  (inner_mulOp W hW hC0 hC u v).symm

/-- `‖M_W u‖ ≤ C‖u‖`. -/
lemma norm_mulOp_apply_le (W : ℝ → ℝ) (hW : Measurable W) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, |W x| ≤ C) (u : 𝓗) : ‖mulOp W hW hC0 hC u‖ ≤ C * ‖u‖ :=
  ((mulOp W hW hC0 hC).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (norm_mulOp_le W hW hC0 hC) (norm_nonneg _))

/-- `‖M_W u‖² = ∫W²|u|²`. -/
lemma norm_mulOp_sq (W : ℝ → ℝ) (hW : Measurable W) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, |W x| ≤ C) (u : 𝓗) :
    ‖mulOp W hW hC0 hC u‖ ^ 2 = ∫ x, W x ^ 2 * ‖u x‖ ^ 2 ∂(ouMeasure a) := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae W hW hC0 hC u] with x hx
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The commutator bound: `|ν(-⟨d, Φv⟩ + ⟨Φv, d⟩ - ‖Φv‖²) - (1 - ν)a⟨v, Φx⟩| ≤
ν(2L‖v‖‖d‖ + L²‖v‖²) + (1 - ν)aL‖v‖‖x‖` when `‖Φv‖ ≤ L‖v‖`, `‖Φx‖ ≤ L‖x‖`. -/
lemma err_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ν a L : ℝ}
    (hν0 : 0 ≤ ν) (h1ν : 0 ≤ 1 - ν) (ha : 0 ≤ a) {v d x Φv Φx : E}
    (hΦv : ‖Φv‖ ≤ L * ‖v‖) (hΦx : ‖Φx‖ ≤ L * ‖x‖) :
    ‖(ν : ℂ) * (-inner ℂ d Φv + inner ℂ Φv d - inner ℂ Φv Φv) -
      (((1 - ν) * a : ℝ) : ℂ) * inner ℂ v Φx‖ ≤
        ν * (2 * L * ‖v‖ * ‖d‖ + L ^ 2 * ‖v‖ ^ 2) + (1 - ν) * a * L * ‖v‖ * ‖x‖ := by
  have hv0 := norm_nonneg v
  have hd0 := norm_nonneg d
  have k1 : ‖inner ℂ d Φv‖ ≤ ‖d‖ * (L * ‖v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hΦv hd0)
  have k2 : ‖inner ℂ Φv d‖ ≤ L * ‖v‖ * ‖d‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hΦv hd0)
  have k3 : ‖inner ℂ Φv Φv‖ ≤ (L * ‖v‖) ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) hΦv 2
  have k4 : ‖inner ℂ v Φx‖ ≤ ‖v‖ * (L * ‖x‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hΦx hv0)
  have hνn : ‖(ν : ℂ)‖ = ν := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν0]
  have hνa : ‖(((1 - ν) * a : ℝ) : ℂ)‖ = (1 - ν) * a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1ν ha)]
  have k5 : ‖-inner ℂ d Φv + inner ℂ Φv d - inner ℂ Φv Φv‖ ≤
      ‖d‖ * (L * ‖v‖) + L * ‖v‖ * ‖d‖ + (L * ‖v‖) ^ 2 := by
    calc ‖-inner ℂ d Φv + inner ℂ Φv d - inner ℂ Φv Φv‖ ≤
        ‖-inner ℂ d Φv + inner ℂ Φv d‖ + ‖inner ℂ Φv Φv‖ := norm_sub_le _ _
      _ ≤ (‖inner ℂ d Φv‖ + ‖inner ℂ Φv d‖) + ‖inner ℂ Φv Φv‖ := by
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_neg])
      _ ≤ _ := by linarith
  calc _ ≤ ‖(ν : ℂ) * (-inner ℂ d Φv + inner ℂ Φv d - inner ℂ Φv Φv)‖ +
        ‖(((1 - ν) * a : ℝ) : ℂ) * inner ℂ v Φx‖ := norm_sub_le _ _
    _ ≤ ν * (‖d‖ * (L * ‖v‖) + L * ‖v‖ * ‖d‖ + (L * ‖v‖) ^ 2) +
        (1 - ν) * a * (‖v‖ * (L * ‖x‖)) := by
        rw [norm_mul, norm_mul, hνn, hνa]
        exact add_le_add (mul_le_mul_of_nonneg_left k5 hν0)
          (mul_le_mul_of_nonneg_left k4 (mul_nonneg h1ν ha))
    _ = _ := by ring

/-- **The Agmon core, tested form** (the common end of the direct and the adjoint weighted
estimates): let `V, V', XV` (standing for `v, v', xv`) satisfy the moment identity
`2Re⟨XV, V'⟩ = a‖XV‖² - ‖V‖²`, let `P` be real with `Re P ≤ μ‖V‖²`, and let the tested form `B`
differ from the formal form `z‖V‖² + ν‖V'‖² + (1 - ν)a⟨XV, V'⟩ - P` by at most the commutator
bound `ν(2L‖V‖‖V'‖ + L²‖V‖²) + (1 - ν)aL‖V‖‖XV‖`. Then
`Q/8 + (μ‖V‖² - Re P) + (|z|/16)‖V‖² ≤ 2|B|`, `Q = ν‖V'‖² + (1 - ν)(a²/2)‖XV‖²`. -/
theorem agmon_core_B {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a ν μ L : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμa : μ ≤ a) {z : ℂ}
    (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖) (hLz : 4225 * L ^ 2 ≤ ‖z‖)
    {V Vd XV : E} {P B : ℂ}
    (hmom : 2 * (inner ℂ XV Vd).re = a * ‖XV‖ ^ 2 - ‖V‖ ^ 2) (hPi : P.im = 0)
    (herr : ‖B - (z * ((‖V‖ ^ 2 : ℝ) : ℂ) + ν * ((‖Vd‖ ^ 2 : ℝ) : ℂ) +
      (((1 - ν) * a : ℝ) : ℂ) * inner ℂ XV Vd - P)‖ ≤
        ν * (2 * L * ‖V‖ * ‖Vd‖ + L ^ 2 * ‖V‖ ^ 2) + (1 - ν) * a * L * ‖V‖ * ‖XV‖) :
    (ν * ‖Vd‖ ^ 2 + (1 - ν) * (a ^ 2 / 2) * ‖XV‖ ^ 2) / 8 + (μ * ‖V‖ ^ 2 - P.re) +
      ‖z‖ / 16 * ‖V‖ ^ 2 ≤ 2 * ‖B‖ := by
  set s := ‖V‖ with hs
  set d := ‖Vd‖ with hd
  set m := ‖XV‖ with hm
  set X := inner ℂ XV Vd with hX
  set err := B - (z * ((s ^ 2 : ℝ) : ℂ) + ν * ((d ^ 2 : ℝ) : ℂ) + (((1 - ν) * a : ℝ) : ℂ) * X - P)
    with herrdef
  have hXi : X.im ^ 2 ≤ m ^ 2 * d ^ 2 := by
    have h1 := Complex.abs_im_le_norm X
    have h2 : ‖X‖ ≤ m * d := norm_inner_le_norm _ _
    have h3 : |X.im| ≤ m * d := h1.trans h2
    have h4 : |X.im| ^ 2 ≤ (m * d) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at h4
    nlinarith
  have hcoer := formal_coercive (zr := z.re) (zi := z.im) (S := s ^ 2) (D := d ^ 2) (M := m ^ 2)
    (Xr := X.re) (Xi := X.im) (Pr := P.re) (μ := μ) (sector_rotation hz) hzR ha hν1 hν2 hμa
    (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (by rw [hmom]) (by nlinarith [hXi])
  have hBe : B = z * ((s ^ 2 : ℝ) : ℂ) + ν * ((d ^ 2 : ℝ) : ℂ) + (((1 - ν) * a : ℝ) : ℂ) * X - P +
      err := by rw [herrdef]; ring
  have hBr : B.re = z.re * s ^ 2 + ν * d ^ 2 + (1 - ν) * a * X.re - P.re + err.re := by
    rw [hBe]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hBi : B.im = z.im * s ^ 2 + (1 - ν) * a * X.im + err.im := by
    rw [hBe]
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hPi]
    ring
  have hre := Complex.abs_re_le_norm err
  have him := Complex.abs_im_le_norm err
  have hB2 : |B.re| + |B.im| ≤ 2 * ‖B‖ := by
    linarith only [Complex.abs_re_le_norm B, Complex.abs_im_le_norm B]
  have hstep : |z.im * s ^ 2 + (1 - ν) * a * X.im| ≤ |B.im| + ‖err‖ := by
    have : z.im * s ^ 2 + (1 - ν) * a * X.im = B.im - err.im := by rw [hBi]; ring
    rw [this]
    exact (abs_sub _ _).trans (by linarith)
  have hstep2 : z.re * s ^ 2 + ν * d ^ 2 + (1 - ν) * a * X.re - P.re ≤ |B.re| + ‖err‖ := by
    have := le_abs_self B.re
    have := neg_abs_le err.re
    linarith
  have habs := agmon_absorb_sector ha hν1 hν2 herr le_rfl hLz
  nlinarith

/-- **The Agmon core**: under the hypotheses of `agmon_core_B`, if `|B| ≤ ‖V‖F`, then
`ν‖V'‖² + (1 - ν)(a²/2)‖XV‖² + (μ‖V‖² - Re P) + |z|‖V‖² ≤ 1024F²/|z|` and `‖V‖ ≤ 32F/|z|`. -/
theorem agmon_core {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a ν μ L F : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμa : μ ≤ a) {z : ℂ}
    (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖) (hLz : 4225 * L ^ 2 ≤ ‖z‖)
    {V Vd XV : E} {P B : ℂ}
    (hmom : 2 * (inner ℂ XV Vd).re = a * ‖XV‖ ^ 2 - ‖V‖ ^ 2) (hPi : P.im = 0)
    (hPμ : P.re ≤ μ * ‖V‖ ^ 2)
    (herr : ‖B - (z * ((‖V‖ ^ 2 : ℝ) : ℂ) + ν * ((‖Vd‖ ^ 2 : ℝ) : ℂ) +
      (((1 - ν) * a : ℝ) : ℂ) * inner ℂ XV Vd - P)‖ ≤
        ν * (2 * L * ‖V‖ * ‖Vd‖ + L ^ 2 * ‖V‖ ^ 2) + (1 - ν) * a * L * ‖V‖ * ‖XV‖)
    (hB : ‖B‖ ≤ ‖V‖ * F) (hF0 : 0 ≤ F) :
    ν * ‖Vd‖ ^ 2 + (1 - ν) * (a ^ 2 / 2) * ‖XV‖ ^ 2 + (μ * ‖V‖ ^ 2 - P.re) + ‖z‖ * ‖V‖ ^ 2 ≤
      1024 / ‖z‖ * F ^ 2 ∧ ‖V‖ ≤ 32 / ‖z‖ * F := by
  have hzpos : 0 < ‖z‖ := by nlinarith
  have hmain0 := agmon_core_B ha hν1 hν2 hμa hz hzR hLz hmom hPi herr
  set s := ‖V‖ with hs
  set Q := ν * ‖Vd‖ ^ 2 + (1 - ν) * (a ^ 2 / 2) * ‖XV‖ ^ 2 with hQ
  have hs0 : 0 ≤ s := norm_nonneg _
  have hPE : 0 ≤ μ * s ^ 2 - P.re := by linarith
  have hmain : Q / 8 + (μ * s ^ 2 - P.re) + ‖z‖ / 16 * s ^ 2 ≤ 2 * s * F := by
    have hZF : 2 * ‖B‖ ≤ 2 * (s * F) := by linarith
    linarith
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ 1 - ν := by linarith
    have : 0 ≤ ν := by linarith
    positivity
  have hsF : s ≤ 32 / ‖z‖ * F := by
    rcases hs0.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have h1 : ‖z‖ / 16 * s * s ≤ 2 * F * s := by nlinarith
      have h2 := le_of_mul_le_mul_right h1 hpos
      rw [div_mul_eq_mul_div, le_div_iff₀ hzpos]
      nlinarith
  refine ⟨?_, hsF⟩
  have h1 : Q + (μ * s ^ 2 - P.re) + ‖z‖ * s ^ 2 ≤ 16 * (2 * s * F) := by nlinarith
  have h2 : s * F ≤ 32 / ‖z‖ * F * F := mul_le_mul_of_nonneg_right hsF hF0
  have e : 1024 / ‖z‖ * F ^ 2 = 32 * (32 / ‖z‖ * F * F) := by ring
  rw [e]; nlinarith

/-- **M2, the Agmon weighted energy estimate** (Theorem `agmonv4:scalar`, the conjugated form):
for `V ≤ μ ≤ a`, `z` in the sector `Re z ≥ -(11/20)|z|` with `|z| ≥ 10a`, a weight `φ` with
`|φ'| ≤ L`, `4225L² ≤ |z|` and `φ` bounded above, and `u` in the domain, the function
`v = e^φû` satisfies
`ν‖v'‖² + (1 - ν)(a²/2)‖xv‖² + ‖E^{1/2}v‖² + |z|‖v‖² ≤ (1024/|z|)∫e^{2φ}|(z - T)u|²`.
No bound on `sup E`, `sup φ` or `a` enters the constant. -/
theorem agmon_weighted_energy (hVμ : ∀ x, V x ≤ μ) (hμa : μ ≤ a) {z : ℂ}
    (hz : -(11 / 20 * ‖z‖) ≤ z.re) (hzR : 10 * a ≤ ‖z‖) {φ φ' : ℝ → ℝ} {L B : ℝ}
    (hφ : AgmonWeight φ φ' L B) (hLz : 4225 * L ^ 2 ≤ ‖z‖) (u : ouDomain ha) :
    ν * ∫ x, ‖wfunD φ φ' (ouRep ha (u : 𝓗)) (ouRepD ha u) x‖ ^ 2 ∂(ouMeasure a) +
      (1 - ν) * (a ^ 2 / 2) * ∫ x, ‖(x : ℂ) * wfun φ (ouRep ha (u : 𝓗)) x‖ ^ 2 ∂(ouMeasure a) +
      ∫ x, (μ - V x) * ‖wfun φ (ouRep ha (u : 𝓗)) x‖ ^ 2 ∂(ouMeasure a) +
      ‖z‖ * ∫ x, ‖wfun φ (ouRep ha (u : 𝓗)) x‖ ^ 2 ∂(ouMeasure a) ≤
        1024 / ‖z‖ * ∫ x, Real.exp (2 * φ x) * ‖(z • (u : 𝓗) - 𝐓 u : 𝓗) x‖ ^ 2
          ∂(ouMeasure a) := by
  have hzpos : 0 < ‖z‖ := by nlinarith
  have hL0 := hφ.L_nonneg
  -- the functions
  have hy := nice_ouRep ha u
  set y := ouRep ha (u : 𝓗) with hydef
  set y' := ouRepD ha u with hy'def
  have hv := hφ.nice hy
  set v := wfun φ y with hvdef
  set v' := wfunD φ φ' y y' with hv'def
  have hw := hφ.nice hv
  -- the operators
  set Mρ : 𝓗 →L[ℂ] 𝓗 := mulOp (fun x => Real.exp (φ x)) hφ.exp_meas (Real.exp_pos B).le
    hφ.exp_bound with hMρ
  set MΦ : 𝓗 →L[ℂ] 𝓗 := mulOp φ' hφ.contD.measurable hL0 hφ.bound with hMΦ
  set MV : 𝓗 →L[ℂ] 𝓗 := mulOp V hV hK0 hK with hMV
  -- the `L²` classes
  set U : 𝓗 := (u : 𝓗) with hU
  set Vv : 𝓗 := hv.memL.toLp v with hVv
  set Vd : 𝓗 := hv.memD.toLp v' with hVd
  set XV : 𝓗 := hv.memX.toLp (fun x : ℝ => (x : ℂ) * v x) with hXV
  set Wv : 𝓗 := hw.memL.toLp (wfun φ v) with hWv
  set Wd : 𝓗 := hw.memD.toLp (wfunD φ φ' v v') with hWd
  set Dy : 𝓗 := dLp ha u with hDy
  set DX : 𝓗 := dilOp ha u with hDX
  have hUy : (U : ℝ → ℂ) =ᵐ[ouMeasure a] y :=
    (ouRep_spec ha (mem_formDomain_of_ouDomain ha u)).2.1
  have hxy' : MemLp (fun x : ℝ => (x : ℂ) * y' x) 2 (ouMeasure a) :=
    (Lp.memLp DX).ae_eq (dilOp_ae ha u)
  have hxv' : MemLp (fun x : ℝ => (x : ℂ) * v' x) 2 (ouMeasure a) := by
    refine ((memLp_real_mul hφ.expD_cont.measurable hφ.expD_bound hy.memX).add
      (memLp_real_mul hφ.exp_meas hφ.exp_bound hxy')).ae_eq (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, hv'def, wfunD]; ring
  set XVd : 𝓗 := hxv'.toLp (fun x : ℝ => (x : ℂ) * v' x) with hXVd
  -- the a.e. identities
  have i1 : Vv = Mρ U := by
    apply Lp.ext
    filter_upwards [hv.memL.coeFn_toLp, mulOp_ae (fun x => Real.exp (φ x)) hφ.exp_meas
      (Real.exp_pos B).le hφ.exp_bound U, hUy] with x h1 h2 h3
    rw [h1, h2, h3]; rfl
  have i2 : Wv = Mρ Vv := by
    apply Lp.ext
    filter_upwards [hw.memL.coeFn_toLp, mulOp_ae (fun x => Real.exp (φ x)) hφ.exp_meas
      (Real.exp_pos B).le hφ.exp_bound Vv, hv.memL.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3]; rfl
  have i3 : Wd = Mρ (Vd + MΦ Vv) := by
    apply Lp.ext
    filter_upwards [hw.memD.coeFn_toLp, mulOp_ae (fun x => Real.exp (φ x)) hφ.exp_meas
      (Real.exp_pos B).le hφ.exp_bound (Vd + MΦ Vv), Lp.coeFn_add Vd (MΦ Vv),
      hv.memD.coeFn_toLp, mulOp_ae φ' hφ.contD.measurable hL0 hφ.bound Vv, hv.memL.coeFn_toLp]
      with x h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, Pi.add_apply, h4, h5, h6]
    simp only [wfunD, wfun, hvdef, hv'def]
    push_cast; ring
  have i4 : Mρ Dy = Vd - MΦ Vv := by
    apply Lp.ext
    filter_upwards [mulOp_ae (fun x => Real.exp (φ x)) hφ.exp_meas (Real.exp_pos B).le
      hφ.exp_bound Dy, dLp_ae ha u, Lp.coeFn_sub Vd (MΦ Vv), hv.memD.coeFn_toLp,
      mulOp_ae φ' hφ.contD.measurable hL0 hφ.bound Vv, hv.memL.coeFn_toLp]
      with x h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, Pi.sub_apply, h4, h5, h6]
    simp only [wfunD, wfun, hvdef, hv'def, hy'def]
    push_cast; ring
  have i5 : Mρ DX = XVd - MΦ XV := by
    apply Lp.ext
    filter_upwards [mulOp_ae (fun x => Real.exp (φ x)) hφ.exp_meas (Real.exp_pos B).le
      hφ.exp_bound DX, dilOp_ae ha u, Lp.coeFn_sub XVd (MΦ XV), hxv'.coeFn_toLp,
      mulOp_ae φ' hφ.contD.measurable hL0 hφ.bound XV, hv.memX.coeFn_toLp]
      with x h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, Pi.sub_apply, h4, h5, h6]
    simp only [wfunD, wfun, hvdef, hv'def, hy'def]
    push_cast; ring
  have i6 : Mρ (MV U) = MV Vv := by
    apply Lp.ext
    filter_upwards [mulOp_ae (fun x => Real.exp (φ x)) hφ.exp_meas (Real.exp_pos B).le
      hφ.exp_bound (MV U), mulOp_ae V hV hK0 hK U, mulOp_ae V hV hK0 hK Vv,
      hv.memL.coeFn_toLp, hUy] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]
    simp only [wfun, hvdef]
    ring
  have i7 : inner ℂ Vv XVd = inner ℂ XV Vd := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv.memL.coeFn_toLp, hxv'.coeFn_toLp, hv.memX.coeFn_toLp, hv.memD.coeFn_toLp]
      with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  -- the norms as integrals
  have nV : ‖Vv‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂(ouMeasure a) := norm_toLp_sq hv.memL
  have nD : ‖Vd‖ ^ 2 = ∫ x, ‖v' x‖ ^ 2 ∂(ouMeasure a) := norm_toLp_sq hv.memD
  have nX : ‖XV‖ ^ 2 = ∫ x, ‖(x : ℂ) * v x‖ ^ 2 ∂(ouMeasure a) := norm_toLp_sq hv.memX
  -- the moment identity: `2Re⟨xv, v'⟩ = a‖xv‖² - ‖v‖²`
  have hmom : 2 * (inner ℂ XV Vd).re = a * ‖XV‖ ^ 2 - ‖Vv‖ ^ 2 := by
    have hm := hv.moment_identity ha
    have hre : (∫ x, inner ℂ ((XV : ℝ → ℂ) x) ((Vd : ℝ → ℂ) x) ∂(ouMeasure a)).re =
        ∫ x, (inner ℂ ((XV : ℝ → ℂ) x) ((Vd : ℝ → ℂ) x)).re ∂(ouMeasure a) := by
      have hi : Integrable (fun x => inner ℂ ((XV : ℝ → ℂ) x) ((Vd : ℝ → ℂ) x)) (ouMeasure a) :=
        L2.integrable_inner XV Vd
      have h' := Complex.reCLM.integral_comp_comm hi
      simpa only [Complex.reCLM_apply] using h'.symm
    rw [nX, nV, ← hm, L2.inner_def, hre, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hv.memX.coeFn_toLp, hv.memD.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, real_inner_eq, map_mul, Complex.conj_ofReal]
    rw [show v' x * ((x : ℂ) * conj (v x)) = (x : ℂ) * (conj (v x) * v' x) by ring,
      Complex.re_ofReal_mul]
    ring
  -- the tested form
  set f : 𝓗 := z • U - 𝐓 u with hf
  set Z := inner ℂ Wv f with hZ
  have hweak := inner_commonOp_weak ha hν1 hν2 V hV hK0 hK u hw
  have hZe : Z = z * ((‖Vv‖ ^ 2 : ℝ) : ℂ) + ν * inner ℂ (Vd + MΦ Vv) (Vd - MΦ Vv) +
      (((1 - ν) * a : ℝ) : ℂ) * (inner ℂ XV Vd - inner ℂ Vv (MΦ XV)) - inner ℂ Vv (MV Vv) := by
    have e1 : inner ℂ Wv U = ((‖Vv‖ ^ 2 : ℝ) : ℂ) := by
      rw [i2, inner_mulOp_left, ← i1, inner_self_ofReal]
    have e2 : inner ℂ Wd Dy = inner ℂ (Vd + MΦ Vv) (Vd - MΦ Vv) := by
      rw [i3, inner_mulOp_left, i4]
    have e3 : inner ℂ Wv DX = inner ℂ XV Vd - inner ℂ Vv (MΦ XV) := by
      rw [i2, inner_mulOp_left, i5, inner_sub_right, i7]
    have e4 : inner ℂ Wv (MV U) = inner ℂ Vv (MV Vv) := by
      rw [i2, inner_mulOp_left, i6]
    rw [hZ, hf, inner_sub_right, inner_smul_right, hweak, e1, e2, e3, e4]
    ring
  -- `|Z| ≤ ‖v‖‖e^φf‖`
  have hZb : ‖Z‖ ≤ ‖Vv‖ * ‖Mρ f‖ := by
    rw [hZ, i2, inner_mulOp_left]
    exact norm_inner_le_norm _ _
  -- the error bound
  have hMΦV : ‖MΦ Vv‖ ≤ L * ‖Vv‖ := norm_mulOp_apply_le φ' hφ.contD.measurable hL0 hφ.bound Vv
  have hMΦX : ‖MΦ XV‖ ≤ L * ‖XV‖ := norm_mulOp_apply_le φ' hφ.contD.measurable hL0 hφ.bound XV
  have hν0 : 0 ≤ ν := by linarith
  have h1ν : 0 ≤ 1 - ν := by linarith
  have herr : ‖Z - (z * ((‖Vv‖ ^ 2 : ℝ) : ℂ) + ν * ((‖Vd‖ ^ 2 : ℝ) : ℂ) +
      (((1 - ν) * a : ℝ) : ℂ) * inner ℂ XV Vd - inner ℂ Vv (MV Vv))‖ ≤
        ν * (2 * L * ‖Vv‖ * ‖Vd‖ + L ^ 2 * ‖Vv‖ ^ 2) + (1 - ν) * a * L * ‖Vv‖ * ‖XV‖ := by
    have e : Z - (z * ((‖Vv‖ ^ 2 : ℝ) : ℂ) + ν * ((‖Vd‖ ^ 2 : ℝ) : ℂ) +
        (((1 - ν) * a : ℝ) : ℂ) * inner ℂ XV Vd - inner ℂ Vv (MV Vv)) =
        (ν : ℂ) * (-inner ℂ Vd (MΦ Vv) + inner ℂ (MΦ Vv) Vd - inner ℂ (MΦ Vv) (MΦ Vv)) -
          (((1 - ν) * a : ℝ) : ℂ) * inner ℂ Vv (MΦ XV) := by
      rw [hZe, inner_add_left, inner_sub_right, inner_sub_right, inner_self_ofReal Vd]
      ring
    rw [e]
    exact err_bound hν0 h1ν ha.le hMΦV hMΦX
  have hPi : (inner ℂ Vv (MV Vv)).im = 0 :=
    mulOp_inner_self_im (V := V) (hV := hV) (hK0 := hK0) (hK := hK) Vv
  have hPμ : (inner ℂ Vv (MV Vv)).re ≤ μ * ‖Vv‖ ^ 2 := re_inner_mulOp_le V hV hK0 hK hVμ Vv
  obtain ⟨hcore, -⟩ := agmon_core ha hν1 hν2 hμa hz hzR hLz hmom hPi hPμ herr hZb (norm_nonneg _)
  -- translate back to integrals
  have hPr' : μ * ‖Vv‖ ^ 2 - (inner ℂ Vv (MV Vv)).re =
      ∫ x, (μ - V x) * ‖v x‖ ^ 2 ∂(ouMeasure a) := by
    have h := potE_eq_integral (V := V) (hV := hV) (hK0 := hK0) (hK := hK) (μ := μ) Vv
    rw [potE] at h
    rw [h]
    refine integral_congr_ae ?_
    filter_upwards [hv.memL.coeFn_toLp] with x hx
    rw [hx]
  have hF2 : ‖Mρ f‖ ^ 2 = ∫ x, Real.exp (2 * φ x) * ‖(f : 𝓗) x‖ ^ 2 ∂(ouMeasure a) := by
    rw [hMρ, norm_mulOp_sq]
    congr 1; funext x
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [← nV, ← nD, ← nX, ← hPr', ← hF2]
  linarith [hcore]

end Agmon

end ThermoBlowup.AgmonScalar
