/-
# Theorem `directv4:thm:B` and Corollary `directv4:cor:239`

> **Theorem `directv4:thm:B`.** Under (H) and (E), with `M ≥ M₀ = max{5, 2L+2, 1/c_f}` and
> `S_v = sup_{ξ≥ξ₋}(1+ξ)^{-1}|ψ_v|`:
> (a) `‖C_r^*ψ‖ ≤ N(a)[|λ|‖ψ‖ + P^{-3/2}S_v + P^{1-M/2}‖ψ‖]`;
> (b) `S_v ≤ N(a)(P^{1/2} + |λ|)‖ψ‖`, hence `‖C_r^*ψ‖ ≤ N(a)(|λ| + P^{-1})‖ψ‖`;
> (c) if `|λ - μ| ≤ N₀(a)μ`, then `S_v ≤ N(a)μP‖ψ‖` and `‖C_r^*ψ‖ ≤ N(a)μ‖ψ‖`.

The proof splits `‖C_r^*ψ‖² = ∫mEς²` into a cold, a strip and a hot piece, and then combines
the lemmas of the section (`directv4:lem:strip`, `lem:alpha`, `lem:hot`, `lem:psiv-hot`,
`lem:Xlow`, `lem:cold`) by absorption.

## What is formalized

* The integral pieces: `thmB_cold_piece` (`∫_0^{ξ₋}mEς² ≤ sup E·(1+L)²∫(ψ_u²+ψ_v²)m`, via
  `sigma_sq_le`), `thmB_strip_piece` (`∫_I wς² ≤ 2A²∫_I w + 2K²T²∫_I w(1+η²)²` from
  `|ς - Aϑ'| ≤ K(1+η²)T`), and `sq_le_three_mul` (the pointwise square of `(directv4:eq:hot2)`).
* The algebra of the proof, with every input of the paper as a hypothesis: `thmB_a` (part (a)),
  `thmB_b_Sv` and `thmB_b` (part (b), including the absorption of `S_v` with coefficient
  `≤ ½`), `thmB_c_Sv` and `thmB_c` (part (c)), and `cor239` (Corollary `directv4:cor:239`).
  The polynomial factors `N(a)` are one constant `N ≥ 1`; the conclusions carry explicit
  polynomials in `N`.
-/
import ThermoBlowup.ColdRow

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-! ### The integral pieces -/

/-- `ς² ≤ (1+L)²(ψ_u² + ψ_v²)` for `ς = -ψ_u + Lψ_v`, `L ≥ 0`. -/
lemma sigma_sq_le {L u v : ℝ} (hL : 0 ≤ L) :
    (-u + L * v) ^ 2 ≤ (1 + L) ^ 2 * (u ^ 2 + v ^ 2) := by
  nlinarith [mul_nonneg hL (sq_nonneg (u + v)), mul_nonneg hL (sq_nonneg u), sq_nonneg (L * u),
    sq_nonneg v, mul_nonneg hL (sq_nonneg v)]

/-- `(x + y + z)² ≤ 3(x² + y² + z²)`; with `(directv4:eq:hot2)` this bounds `ς²` on `[ξ₊, 2]`. -/
lemma sq_le_three_mul {s x y z : ℝ} (h : |s| ≤ x + y + z) :
    s ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  have h1 : s ^ 2 ≤ (x + y + z) ^ 2 := by
    rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) h 2
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

/-- **Theorem `directv4:thm:B`(a), the cold piece.** If `0 ≤ E ≤ E_c` on `[0, ξ₋]`, then
`∫_0^{ξ₋} mEς² ≤ E_c(1+L)²∫_0^{ξ₋}(ψ_u² + ψ_v²)m` (with (H4), `E_c = C_fP^{2-M}`). -/
theorem thmB_cold_piece {ξm L Ec : ℝ} (hL : 0 ≤ L) {m E ψu ψv : ℝ → ℝ}
    (hm : ContinuousOn m (Icc 0 ξm)) (hm0 : ∀ x ∈ Icc 0 ξm, 0 ≤ m x)
    (hE : ContinuousOn E (Icc 0 ξm)) (hE0 : ∀ x ∈ Icc 0 ξm, 0 ≤ E x)
    (hEc : ∀ x ∈ Icc 0 ξm, E x ≤ Ec)
    (hu : ContinuousOn ψu (Icc 0 ξm)) (hv : ContinuousOn ψv (Icc 0 ξm)) :
    ∫ x in Icc 0 ξm, m x * E x * (-ψu x + L * ψv x) ^ 2 ≤
      Ec * (1 + L) ^ 2 * ∫ x in Icc 0 ξm, (ψu x ^ 2 + ψv x ^ 2) * m x := by
  have hK : IsCompact (Icc (0 : ℝ) ξm) := isCompact_Icc
  have i1 : IntegrableOn (fun x => m x * E x * (-ψu x + L * ψv x) ^ 2) (Icc 0 ξm) :=
    ((hm.mul hE).mul ((hu.neg.add (continuousOn_const.mul hv)).pow 2)).integrableOn_compact hK
  have i2 : IntegrableOn (fun x => Ec * (1 + L) ^ 2 * ((ψu x ^ 2 + ψv x ^ 2) * m x))
      (Icc 0 ξm) :=
    (continuousOn_const.mul (((hu.pow 2).add (hv.pow 2)).mul hm)).integrableOn_compact hK
  rw [← integral_const_mul]
  refine setIntegral_mono_on i1 i2 measurableSet_Icc fun x hx => ?_
  have h1 := sigma_sq_le (u := ψu x) (v := ψv x) hL
  have h2 : E x * (-ψu x + L * ψv x) ^ 2 ≤ Ec * ((1 + L) ^ 2 * (ψu x ^ 2 + ψv x ^ 2)) :=
    mul_le_mul (hEc x hx) h1 (sq_nonneg _) ((hE0 x hx).trans (hEc x hx))
  have h3 := mul_le_mul_of_nonneg_left h2 (hm0 x hx)
  calc m x * E x * (-ψu x + L * ψv x) ^ 2 = m x * (E x * (-ψu x + L * ψv x) ^ 2) := by ring
    _ ≤ m x * (Ec * ((1 + L) ^ 2 * (ψu x ^ 2 + ψv x ^ 2))) := h3
    _ = Ec * (1 + L) ^ 2 * ((ψu x ^ 2 + ψv x ^ 2) * m x) := by ring

/-- **Theorem `directv4:thm:B`(a), the strip piece.** If `w ≥ 0` and
`|ς - Aϑ'| ≤ K(1+η²)T` on `I = [-Z, Z]` (`(directv4:eq:strip)` with `A = Lα`), then
`∫_I wς² ≤ 2A²∫_I w + 2K²T²∫_I w(1+η²)²` (here `w = νPm q_β`). -/
theorem thmB_strip_piece {Z A K T : ℝ} (hZ : 0 ≤ Z) {w ς : ℝ → ℝ} (hw : Continuous w)
    (hς : Continuous ς) (hw0 : ∀ η ∈ Icc (-Z) Z, 0 ≤ w η)
    (hstrip : ∀ η ∈ Icc (-Z) Z, |ς η - A * fundY1 η| ≤ K * (1 + η ^ 2) * T) :
    ∫ η in (-Z)..Z, w η * ς η ^ 2 ≤
      2 * A ^ 2 * (∫ η in (-Z)..Z, w η) +
        2 * (K * T) ^ 2 * ∫ η in (-Z)..Z, w η * (1 + η ^ 2) ^ 2 := by
  have hZZ : -Z ≤ Z := by linarith
  have c1 : Continuous fun η => w η * ς η ^ 2 := hw.mul (hς.pow 2)
  have c2 : Continuous fun η => w η * (1 + η ^ 2) ^ 2 := by fun_prop
  have hpt : ∀ η ∈ Icc (-Z) Z, w η * ς η ^ 2 ≤
      2 * A ^ 2 * w η + 2 * (K * T) ^ 2 * (w η * (1 + η ^ 2) ^ 2) := by
    intro η hη
    have hy1 : fundY1 η ^ 2 ≤ 1 := by
      rw [← sq_abs]
      have := abs_fundY1_le_one η
      nlinarith [abs_nonneg (fundY1 η)]
    have hd := hstrip η hη
    have hd2 : (ς η - A * fundY1 η) ^ 2 ≤ (K * (1 + η ^ 2) * T) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    have hsplit : ς η ^ 2 ≤ 2 * (A * fundY1 η) ^ 2 + 2 * (ς η - A * fundY1 η) ^ 2 := by
      nlinarith [sq_nonneg (A * fundY1 η - (ς η - A * fundY1 η))]
    have hA : (A * fundY1 η) ^ 2 ≤ A ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg A]
    have e : (K * (1 + η ^ 2) * T) ^ 2 = (K * T) ^ 2 * (1 + η ^ 2) ^ 2 := by ring
    have h4 : ς η ^ 2 ≤ 2 * A ^ 2 + 2 * ((K * T) ^ 2 * (1 + η ^ 2) ^ 2) := by
      rw [e] at hd2; linarith
    have := mul_le_mul_of_nonneg_left h4 (hw0 η hη)
    linarith
  have i1 : IntervalIntegrable (fun η => 2 * A ^ 2 * w η) volume (-Z) Z :=
    (continuous_const.mul hw).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun η => 2 * (K * T) ^ 2 * (w η * (1 + η ^ 2) ^ 2)) volume (-Z) Z :=
    (continuous_const.mul c2).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on
    (g := fun η => 2 * A ^ 2 * w η + 2 * (K * T) ^ 2 * (w η * (1 + η ^ 2) ^ 2)) hZZ
    (c1.intervalIntegrable _ _) (i1.add i2) hpt
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  exact hmono

/-! ### The algebra of part (a) -/

lemma rpow_le_rpow_one {P x y : ℝ} (hP : 1 ≤ P) (h : x ≤ y) : P ^ x ≤ P ^ y :=
  Real.rpow_le_rpow_of_exponent_le hP h

lemma rpow_nonneg_of_one_le {P x : ℝ} (hP : 1 ≤ P) : 0 ≤ P ^ x :=
  Real.rpow_nonneg (by linarith) x

/-- **Theorem `directv4:thm:B`(a)**, the combination. Inputs: the split
`‖C_r^*ψ‖² ≤ I_c + I_s + I_h` with the three pieces `I_c ≤ N(P^{1-M/2}‖ψ‖)²`,
`I_s ≤ N(α² + r_*²)`, `I_h ≤ N(A₊² + K_h²P)`; `A₊ ≤ Nr_*` (Lemma `directv4:lem:strip`);
`K_h√P ≤ N(P^{-3/2}S_v + A₊)` (`(directv4:eq:K)`); the definition of `r_*`; and
`|α| ≤ N[|λ|‖ψ‖ + P^{-2}S_v + P^{3-M}‖ψ‖]` (Lemma `directv4:lem:alpha`). Conclusion:
`‖C_r^*ψ‖ ≤ 6N⁴[|λ|‖ψ‖ + P^{-3/2}S_v + P^{1-M/2}‖ψ‖]`. -/
theorem thmB_a {N P M c₁ Cr Np lam Sv al rs Ap Kh Ic Is Ih : ℝ} (hN : 1 ≤ N) (hP : 1 ≤ P)
    (hM : 4 ≤ M) (hc₁M : 0 ≤ c₁ * M) (hCr : 0 ≤ Cr) (hNp : 0 ≤ Np) (hlam : 0 ≤ lam)
    (hSv : 0 ≤ Sv) (hal : 0 ≤ al) (hAp : 0 ≤ Ap) (hKh : 0 ≤ Kh)
    (hsplit : Cr ^ 2 ≤ Ic + Is + Ih)
    (hIc : Ic ≤ N * (P ^ (1 - M / 2) * Np) ^ 2)
    (hIs : Is ≤ N * (al ^ 2 + rs ^ 2))
    (hIh : Ih ≤ N * (Ap ^ 2 + (Kh * √P) ^ 2))
    (hApr : Ap ≤ N * rs)
    (hK : Kh * √P ≤ N * (P ^ (-(3 / 2) : ℝ) * Sv + Ap))
    (hrs : rs = P ^ (-2 : ℝ) * Sv + P ^ (-1 : ℝ) * (lam * Np + al) + P ^ (2 - M) * Np +
      P ^ (-(c₁ * M)) * al)
    (halpha : al ≤ N * (lam * Np + P ^ (-2 : ℝ) * Sv + P ^ (3 - M) * Np)) :
    Cr ≤ 6 * N ^ 4 * (lam * Np + P ^ (-(3 / 2) : ℝ) * Sv + P ^ (1 - M / 2) * Np) := by
  have hN0 : 0 ≤ N := by linarith
  have e1 : P ^ (-2 : ℝ) ≤ P ^ (-(3 / 2) : ℝ) := rpow_le_rpow_one hP (by norm_num)
  have e2 : P ^ (2 - M) ≤ P ^ (1 - M / 2) := rpow_le_rpow_one hP (by linarith)
  have e3 : P ^ (3 - M) ≤ P ^ (1 - M / 2) := rpow_le_rpow_one hP (by linarith)
  have e4 : P ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by norm_num)
  have e5 : P ^ (-(c₁ * M)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by linarith)
  have p1 : 0 ≤ P ^ (-(3 / 2) : ℝ) := rpow_nonneg_of_one_le hP
  have p2 : 0 ≤ P ^ (1 - M / 2) := rpow_nonneg_of_one_le hP
  have p3 : 0 ≤ P ^ (-2 : ℝ) := rpow_nonneg_of_one_le hP
  have p4 : 0 ≤ P ^ (-1 : ℝ) := rpow_nonneg_of_one_le hP
  have p5 : 0 ≤ P ^ (2 - M) := rpow_nonneg_of_one_le hP
  have p6 : 0 ≤ P ^ (-(c₁ * M)) := rpow_nonneg_of_one_le hP
  set Y := lam * Np + P ^ (-(3 / 2) : ℝ) * Sv + P ^ (1 - M / 2) * Np with hYdef
  have q1 : 0 ≤ lam * Np := mul_nonneg hlam hNp
  have q2 : 0 ≤ P ^ (-(3 / 2) : ℝ) * Sv := mul_nonneg p1 hSv
  have q3 : 0 ≤ P ^ (1 - M / 2) * Np := mul_nonneg p2 hNp
  have hY : 0 ≤ Y := by positivity
  -- `|α| ≤ NY`
  have hal' : al ≤ N * Y := by
    have i1 := mul_le_mul_of_nonneg_right e1 hSv
    have i2 := mul_le_mul_of_nonneg_right e3 hNp
    have i3 : lam * Np + P ^ (-2 : ℝ) * Sv + P ^ (3 - M) * Np ≤ Y := by linarith
    exact halpha.trans (mul_le_mul_of_nonneg_left i3 hN0)
  -- `r_* ≤ 3NY`
  have hrs0 : 0 ≤ rs := by
    rw [hrs]
    have := mul_nonneg p3 hSv
    have := mul_nonneg p4 (add_nonneg q1 hal)
    have := mul_nonneg p5 hNp
    have := mul_nonneg p6 hal
    linarith
  have hrs' : rs ≤ 3 * N * Y := by
    rw [hrs]
    have i1 := mul_le_mul_of_nonneg_right e1 hSv
    have i2 : P ^ (-1 : ℝ) * (lam * Np + al) ≤ lam * Np + al := by
      have := mul_le_mul_of_nonneg_right e4 (add_nonneg q1 hal); linarith
    have i3 := mul_le_mul_of_nonneg_right e2 hNp
    have i4 : P ^ (-(c₁ * M)) * al ≤ al := by
      have := mul_le_mul_of_nonneg_right e5 hal; linarith
    have i5 : Y ≤ N * Y := le_mul_of_one_le_left hY hN
    linarith
  have hX1 : P ^ (1 - M / 2) * Np ≤ Y := by linarith
  -- `A₊ ≤ 3N²Y`, `K_h√P ≤ 4N³Y`
  have hAp' : Ap ≤ 3 * N ^ 2 * Y := by
    have := mul_le_mul_of_nonneg_left hrs' hN0
    have e : N * (3 * N * Y) = 3 * N ^ 2 * Y := by ring
    linarith
  have hKP' : Kh * √P ≤ 4 * N ^ 3 * Y := by
    have i1 : P ^ (-(3 / 2) : ℝ) * Sv + Ap ≤ Y + 3 * N ^ 2 * Y := by linarith
    have i2 := mul_le_mul_of_nonneg_left i1 hN0
    have i3 : N * (Y + 3 * N ^ 2 * Y) ≤ 4 * N ^ 3 * Y := by
      have h1 : N ≤ N ^ 3 := by
        have := pow_le_pow_right₀ hN (show 1 ≤ 3 by norm_num); simpa using this
      have := mul_le_mul_of_nonneg_right h1 hY
      have e : N * (Y + 3 * N ^ 2 * Y) = N * Y + 3 * N ^ 3 * Y := by ring
      linarith
    linarith
  have hKP0 : 0 ≤ Kh * √P := mul_nonneg hKh (Real.sqrt_nonneg _)
  -- squares
  have s1 : (P ^ (1 - M / 2) * Np) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ q3 hX1 2
  have s2 : al ^ 2 ≤ (N * Y) ^ 2 := pow_le_pow_left₀ hal hal' 2
  have s3 : rs ^ 2 ≤ (3 * N * Y) ^ 2 := pow_le_pow_left₀ hrs0 hrs' 2
  have s4 : Ap ^ 2 ≤ (3 * N ^ 2 * Y) ^ 2 := pow_le_pow_left₀ hAp hAp' 2
  have s5 : (Kh * √P) ^ 2 ≤ (4 * N ^ 3 * Y) ^ 2 := pow_le_pow_left₀ hKP0 hKP' 2
  have t1 := mul_le_mul_of_nonneg_left s1 hN0
  have t2 := mul_le_mul_of_nonneg_left (add_le_add s2 s3) hN0
  have t3 := mul_le_mul_of_nonneg_left (add_le_add s4 s5) hN0
  have hY2 : 0 ≤ Y ^ 2 := sq_nonneg Y
  have n1 : N ≤ N ^ 8 := by
    have := pow_le_pow_right₀ hN (show 1 ≤ 8 by norm_num); simpa using this
  have n3 : N ^ 3 ≤ N ^ 8 := pow_le_pow_right₀ hN (by norm_num)
  have n5 : N ^ 5 ≤ N ^ 8 := pow_le_pow_right₀ hN (by norm_num)
  have n7 : N ^ 7 ≤ N ^ 8 := pow_le_pow_right₀ hN (by norm_num)
  have m1 := mul_le_mul_of_nonneg_right n1 hY2
  have m3 := mul_le_mul_of_nonneg_right n3 hY2
  have m5 := mul_le_mul_of_nonneg_right n5 hY2
  have m7 := mul_le_mul_of_nonneg_right n7 hY2
  have hsq : Cr ^ 2 ≤ (6 * N ^ 4 * Y) ^ 2 := by
    have e1' : N * Y ^ 2 + N * ((N * Y) ^ 2 + (3 * N * Y) ^ 2) +
        N * ((3 * N ^ 2 * Y) ^ 2 + (4 * N ^ 3 * Y) ^ 2) =
        N * Y ^ 2 + 10 * (N ^ 3 * Y ^ 2) + 9 * (N ^ 5 * Y ^ 2) + 16 * (N ^ 7 * Y ^ 2) := by ring
    have e2' : (6 * N ^ 4 * Y) ^ 2 = 36 * (N ^ 8 * Y ^ 2) := by ring
    linarith
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hCr, Real.sqrt_sq (by positivity)] at h

/-! ### The algebra of part (b) -/

/-- **Theorem `directv4:thm:B`(b), the bound on `S_v`.** Inputs (with `v₊ = |ψ_v(ξ₊)|`,
`v_I = sup_I|ψ_v|`, `v_H = sup_{ξ≥ξ₊}(1+ξ)^{-1}|ψ_v|`, `s_I = sup_I|ς|`):
Lemma `directv4:lem:Xlow`, `(directv4:eq:psiv-strip)`, `(directv4:eq:psiv-hot-int)`,
`S_v ≤ max(v_I, v_H)`, `A₊ ≤ s_I ≤ N[|λ|‖ψ‖ + P^{-2}S_v + P^{3-M}‖ψ‖]`, and the smallness
`θ = 3/16 + 3/(16a) + 2δ + (N+2δ)NP^{-2} ≤ ½` of the coefficient of `S_v`. Then
`S_v ≤ 2(2N + (N+2δ)N)(P^{1/2} + |λ|)‖ψ‖`. -/
theorem thmB_b_Sv {N P M a δ Np lam Sv vp vI vH sI Ap : ℝ} (hN : 1 ≤ N) (hP : 1 ≤ P)
    (hM : 4 ≤ M) (hδ : 0 ≤ δ) (hNp : 0 ≤ Np) (hlam : 0 ≤ lam) (hSv : 0 ≤ Sv)
    (hAp : 0 ≤ Ap)
    (hXlow : vp ≤ N * P ^ (1 / 2 : ℝ) * Np + (3 / (16 * a) + δ) * Sv + δ * Ap)
    (hvI : vI ≤ vp + N * (lam * Np + sI + P ^ (3 - M) * Np))
    (hvH : vH ≤ vp + 3 / 16 * Sv + δ * (Ap + Sv))
    (hSvle : Sv ≤ max vI vH)
    (hApsI : Ap ≤ sI) (hsI : sI ≤ N * (lam * Np + P ^ (-2 : ℝ) * Sv + P ^ (3 - M) * Np))
    (hθ : 3 / 16 + 3 / (16 * a) + 2 * δ + (N + 2 * δ) * N * P ^ (-2 : ℝ) ≤ 1 / 2) :
    Sv ≤ 2 * (2 * N + (N + 2 * δ) * N) * (P ^ (1 / 2 : ℝ) + lam) * Np := by
  have hN0 : 0 ≤ N := by linarith
  have hsI0 : 0 ≤ sI := hAp.trans hApsI
  have e3 : P ^ (3 - M) ≤ P ^ (1 / 2 : ℝ) := rpow_le_rpow_one hP (by linarith)
  have p3 : 0 ≤ P ^ (3 - M) := rpow_nonneg_of_one_le hP
  have p2 : 0 ≤ P ^ (-2 : ℝ) := rpow_nonneg_of_one_le hP
  have q1 : 0 ≤ lam * Np := mul_nonneg hlam hNp
  have q3 : 0 ≤ P ^ (3 - M) * Np := mul_nonneg p3 hNp
  -- `S_v ≤ v₊ + N|λ|‖ψ‖ + Ns_I + NP^{3-M}‖ψ‖ + (3/16 + δ)S_v + δA₊`
  have hmax : Sv ≤ vp + N * (lam * Np + sI + P ^ (3 - M) * Np) + (3 / 16 + δ) * Sv + δ * Ap := by
    have i1 : 0 ≤ N * (lam * Np + sI + P ^ (3 - M) * Np) := by positivity
    have i2 : 0 ≤ (3 / 16 + δ) * Sv := by positivity
    have i3 : 0 ≤ δ * Ap := mul_nonneg hδ hAp
    rcases le_max_iff.mp hSvle with h | h
    · linarith
    · have e : δ * (Ap + Sv) = δ * Ap + δ * Sv := by ring
      linarith
  have j1 : δ * Ap ≤ δ * sI := mul_le_mul_of_nonneg_left hApsI hδ
  have j2 := mul_le_mul_of_nonneg_left hsI (by positivity : (0 : ℝ) ≤ N + 2 * δ)
  have hθS := mul_le_mul_of_nonneg_right hθ hSv
  -- `S_v ≤ θS_v + R`
  have hR : Sv ≤ (3 / 16 + 3 / (16 * a) + 2 * δ + (N + 2 * δ) * N * P ^ (-2 : ℝ)) * Sv +
      (N * P ^ (1 / 2 : ℝ) * Np + N * (lam * Np) + N * (P ^ (3 - M) * Np) +
        (N + 2 * δ) * N * (lam * Np + P ^ (3 - M) * Np)) := by
    have e : (N + 2 * δ) * (N * (lam * Np + P ^ (-2 : ℝ) * Sv + P ^ (3 - M) * Np)) =
        (N + 2 * δ) * N * (lam * Np + P ^ (3 - M) * Np) + (N + 2 * δ) * N * P ^ (-2 : ℝ) * Sv := by
      ring
    have e' : N * (lam * Np + sI + P ^ (3 - M) * Np) = N * (lam * Np) + N * sI +
        N * (P ^ (3 - M) * Np) := by ring
    nlinarith [hXlow, hmax, j1, j2]
  -- the remainder is `≤ (2N + (N+2δ)N)(P^{1/2} + |λ|)‖ψ‖`
  have k1 := mul_le_mul_of_nonneg_right e3 hNp
  have k2 : N * (P ^ (3 - M) * Np) ≤ N * (P ^ (1 / 2 : ℝ) * Np) :=
    mul_le_mul_of_nonneg_left k1 hN0
  have k3 : (N + 2 * δ) * N * (lam * Np + P ^ (3 - M) * Np) ≤
      (N + 2 * δ) * N * (lam * Np + P ^ (1 / 2 : ℝ) * Np) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hRb : N * P ^ (1 / 2 : ℝ) * Np + N * (lam * Np) + N * (P ^ (3 - M) * Np) +
      (N + 2 * δ) * N * (lam * Np + P ^ (3 - M) * Np) ≤
      (2 * N + (N + 2 * δ) * N) * (P ^ (1 / 2 : ℝ) + lam) * Np := by
    have hp12 : 0 ≤ P ^ (1 / 2 : ℝ) * Np := mul_nonneg (rpow_nonneg_of_one_le hP) hNp
    have e : (2 * N + (N + 2 * δ) * N) * (P ^ (1 / 2 : ℝ) + lam) * Np =
        2 * N * (P ^ (1 / 2 : ℝ) * Np) + 2 * N * (lam * Np) +
          (N + 2 * δ) * N * (lam * Np + P ^ (1 / 2 : ℝ) * Np) := by ring
    have i1 : 0 ≤ N * (lam * Np) := mul_nonneg hN0 q1
    nlinarith [k2, k3, i1, hp12]
  linarith

/-- **Theorem `directv4:thm:B`(b).** From (a) and `S_v ≤ B(P^{1/2} + |λ|)‖ψ‖`:
`‖C_r^*ψ‖ ≤ K(1 + B)(|λ| + P^{-1})‖ψ‖` for `M ≥ 4`. -/
theorem thmB_b {K B P M Cr Np lam Sv : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hP : 1 ≤ P) (hM : 4 ≤ M)
    (hNp : 0 ≤ Np) (hlam : 0 ≤ lam)
    (ha : Cr ≤ K * (lam * Np + P ^ (-(3 / 2) : ℝ) * Sv + P ^ (1 - M / 2) * Np))
    (hSv : Sv ≤ B * (P ^ (1 / 2 : ℝ) + lam) * Np) :
    Cr ≤ K * (1 + B) * (lam + P ^ (-1 : ℝ)) * Np := by
  have hP0 : 0 < P := by linarith
  have p1 : 0 ≤ P ^ (-(3 / 2) : ℝ) := rpow_nonneg_of_one_le hP
  have e1 : P ^ (-(3 / 2) : ℝ) * P ^ (1 / 2 : ℝ) = P ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hP0]; norm_num
  have e2 : P ^ (-(3 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by norm_num)
  have e3 : P ^ (1 - M / 2) ≤ P ^ (-1 : ℝ) := rpow_le_rpow_one hP (by linarith)
  have p4 : 0 ≤ P ^ (-1 : ℝ) := rpow_nonneg_of_one_le hP
  have h1 : P ^ (-(3 / 2) : ℝ) * Sv ≤ B * (P ^ (-1 : ℝ) + lam) * Np := by
    have := mul_le_mul_of_nonneg_left hSv p1
    have i1 : P ^ (-(3 / 2) : ℝ) * lam ≤ lam := by
      have := mul_le_mul_of_nonneg_right e2 hlam; linarith
    have e : P ^ (-(3 / 2) : ℝ) * (B * (P ^ (1 / 2 : ℝ) + lam) * Np) =
        B * (P ^ (-(3 / 2) : ℝ) * P ^ (1 / 2 : ℝ) + P ^ (-(3 / 2) : ℝ) * lam) * Np := by ring
    rw [e, e1] at this
    have i2 : B * (P ^ (-1 : ℝ) + P ^ (-(3 / 2) : ℝ) * lam) * Np ≤
        B * (P ^ (-1 : ℝ) + lam) * Np :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hB) hNp
    linarith
  have h2 : P ^ (1 - M / 2) * Np ≤ P ^ (-1 : ℝ) * Np := mul_le_mul_of_nonneg_right e3 hNp
  have h3 : lam * Np + P ^ (-(3 / 2) : ℝ) * Sv + P ^ (1 - M / 2) * Np ≤
      (1 + B) * (lam + P ^ (-1 : ℝ)) * Np := by
    have e : (1 + B) * (lam + P ^ (-1 : ℝ)) * Np =
        lam * Np + P ^ (-1 : ℝ) * Np + B * (P ^ (-1 : ℝ) + lam) * Np := by ring
    linarith
  have := mul_le_mul_of_nonneg_left h3 hK
  have e : K * ((1 + B) * (lam + P ^ (-1 : ℝ)) * Np) = K * (1 + B) * (lam + P ^ (-1 : ℝ)) * Np := by
    ring
  linarith

/-! ### The algebra of part (c) -/

/-- **Theorem `directv4:thm:B`(c), the bound on `S_v`.** Inputs: across the strip
`sup_I|ψ_u| ≤ NP^{1-L}|Ψ(ξ₋)| + N(μ + P^{2-M})‖ψ‖ + Ns_I`; Lemma `directv4:lem:cold`
`|Ψ(ξ₋)| ≤ N(1 + P^{L+2-M})‖ψ‖`; `ψ_v = (ψ_u + ς)/L` (`v_I ≤ sup_I|ψ_u| + s_I`);
`s_I ≤ N[|λ|‖ψ‖ + P^{-2}S_v + P^{3-M}‖ψ‖]`; on the hot side
`v_H ≤ v_I + δS_v + δA₊`, `A₊ ≤ s_I`; `S_v ≤ max(v_I, v_H)`; and the smallness
`θ = δ + (2N + δ)NP^{-2} ≤ ½`. Then
`S_v ≤ 2(2N² + (2N+δ)N)(P^{1-L} + μ + |λ| + P^{3-M})‖ψ‖`. -/
theorem thmB_c_Sv {N P M L δ μ Np lam Sv Ψm uI vI vH sI Ap : ℝ} (hN : 1 ≤ N) (hP : 1 ≤ P)
    (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (hNp : 0 ≤ Np) (hlam : 0 ≤ lam)
    (hSv : 0 ≤ Sv) (hAp : 0 ≤ Ap)
    (huI : uI ≤ N * P ^ (1 - L) * Ψm + N * (μ + P ^ (2 - M)) * Np + N * sI)
    (hΨm : Ψm ≤ N * (1 + P ^ (L + 2 - M)) * Np)
    (hvI : vI ≤ uI + sI)
    (hsI : sI ≤ N * (lam * Np + P ^ (-2 : ℝ) * Sv + P ^ (3 - M) * Np))
    (hvH : vH ≤ vI + δ * Sv + δ * Ap) (hApsI : Ap ≤ sI) (hSvle : Sv ≤ max vI vH)
    (hθ : δ + (2 * N + δ) * N * P ^ (-2 : ℝ) ≤ 1 / 2) :
    Sv ≤ 2 * (2 * N ^ 2 + (2 * N + δ) * N) * (P ^ (1 - L) + μ + lam + P ^ (3 - M)) * Np := by
  have hN0 : 0 ≤ N := by linarith
  have hP0 : 0 < P := by linarith
  have hsI0 : 0 ≤ sI := hAp.trans hApsI
  have p1 : 0 ≤ P ^ (1 - L) := rpow_nonneg_of_one_le hP
  have p2 : 0 ≤ P ^ (2 - M) := rpow_nonneg_of_one_le hP
  have p3 : 0 ≤ P ^ (3 - M) := rpow_nonneg_of_one_le hP
  have p4 : 0 ≤ P ^ (-2 : ℝ) := rpow_nonneg_of_one_le hP
  have pL : 0 ≤ P ^ (L + 2 - M) := rpow_nonneg_of_one_le hP
  have e1 : P ^ (1 - L) * P ^ (L + 2 - M) = P ^ (3 - M) := by
    rw [← Real.rpow_add hP0]; congr 1; ring
  have e2 : P ^ (2 - M) ≤ P ^ (3 - M) := rpow_le_rpow_one hP (by linarith)
  -- `sup_I|ψ_u| ≤ N²(P^{1-L} + P^{3-M})‖ψ‖ + N(μ + P^{3-M})‖ψ‖ + Ns_I`
  have hu' : uI ≤ N ^ 2 * (P ^ (1 - L) + P ^ (3 - M)) * Np + N * (μ + P ^ (3 - M)) * Np +
      N * sI := by
    have i1 := mul_le_mul_of_nonneg_left hΨm (mul_nonneg hN0 p1)
    have e : N * P ^ (1 - L) * (N * (1 + P ^ (L + 2 - M)) * Np) =
        N ^ 2 * (P ^ (1 - L) + P ^ (1 - L) * P ^ (L + 2 - M)) * Np := by ring
    rw [e, e1] at i1
    have i2 : N * (μ + P ^ (2 - M)) * Np ≤ N * (μ + P ^ (3 - M)) * Np :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hN0) hNp
    linarith
  -- `S_v ≤ v_I + δS_v + δs_I`
  have hmax : Sv ≤ vI + δ * Sv + δ * sI := by
    have j1 : δ * Ap ≤ δ * sI := mul_le_mul_of_nonneg_left hApsI hδ
    have i1 : 0 ≤ δ * Sv := mul_nonneg hδ hSv
    have i2 : 0 ≤ δ * sI := mul_nonneg hδ hsI0
    rcases le_max_iff.mp hSvle with h | h
    · linarith
    · linarith
  -- combine: `S_v ≤ θS_v + R`
  have j2 := mul_le_mul_of_nonneg_left hsI (by positivity : (0 : ℝ) ≤ N + 1 + δ)
  have hθS := mul_le_mul_of_nonneg_right hθ hSv
  set R := N ^ 2 * (P ^ (1 - L) + P ^ (3 - M)) * Np + N * (μ + P ^ (3 - M)) * Np +
    (N + 1 + δ) * N * (lam * Np + P ^ (3 - M) * Np) with hRdef
  have hS : Sv ≤ (δ + (N + 1 + δ) * N * P ^ (-2 : ℝ)) * Sv + R := by
    have e : (N + 1 + δ) * (N * (lam * Np + P ^ (-2 : ℝ) * Sv + P ^ (3 - M) * Np)) =
        (N + 1 + δ) * N * (lam * Np + P ^ (3 - M) * Np) + (N + 1 + δ) * N * P ^ (-2 : ℝ) * Sv := by
      ring
    have e' : (N + 1 + δ) * sI = N * sI + sI + δ * sI := by ring
    nlinarith [hu', hvI, hmax, j2]
  have hθ' : (δ + (N + 1 + δ) * N * P ^ (-2 : ℝ)) * Sv ≤ 1 / 2 * Sv := by
    have i1 : (N + 1 + δ) * N * P ^ (-2 : ℝ) ≤ (2 * N + δ) * N * P ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hN0) p4
    have := mul_le_mul_of_nonneg_right (show δ + (N + 1 + δ) * N * P ^ (-2 : ℝ) ≤ 1 / 2 by
      linarith) hSv
    exact this
  have hRb : R ≤ (2 * N ^ 2 + (2 * N + δ) * N) * (P ^ (1 - L) + μ + lam + P ^ (3 - M)) * Np := by
    have q1 : 0 ≤ P ^ (1 - L) * Np := mul_nonneg p1 hNp
    have q2 : 0 ≤ μ * Np := mul_nonneg hμ hNp
    have q3 : 0 ≤ lam * Np := mul_nonneg hlam hNp
    have q4 : 0 ≤ P ^ (3 - M) * Np := mul_nonneg p3 hNp
    have hNN : N ≤ N ^ 2 := by nlinarith
    have k1 := mul_le_mul_of_nonneg_right hNN (add_nonneg q2 q4)
    have k2 : (N + 1 + δ) * N ≤ (2 * N + δ) * N :=
      mul_le_mul_of_nonneg_right (by linarith) hN0
    have k3 := mul_le_mul_of_nonneg_right k2 (add_nonneg q3 q4)
    have k4 : 0 ≤ (2 * N + δ) * N * (P ^ (1 - L) * Np + μ * Np) := by positivity
    have k5 : 0 ≤ N ^ 2 * (lam * Np) := by positivity
    have e : (2 * N ^ 2 + (2 * N + δ) * N) * (P ^ (1 - L) + μ + lam + P ^ (3 - M)) * Np =
        2 * N ^ 2 * (P ^ (1 - L) * Np) + 2 * N ^ 2 * (μ * Np) + 2 * N ^ 2 * (lam * Np) +
          2 * N ^ 2 * (P ^ (3 - M) * Np) + (2 * N + δ) * N * (lam * Np + P ^ (3 - M) * Np) +
          (2 * N + δ) * N * (P ^ (1 - L) * Np + μ * Np) := by ring
    have e2 : R = N ^ 2 * (P ^ (1 - L) * Np) + N ^ 2 * (P ^ (3 - M) * Np) +
        N * (μ * Np + P ^ (3 - M) * Np) + (N + 1 + δ) * N * (lam * Np + P ^ (3 - M) * Np) := by
      rw [hRdef]; ring
    have k6 : 0 ≤ N ^ 2 * (P ^ (1 - L) * Np) := by positivity
    have k7 : 0 ≤ N ^ 2 * (μ * Np) := by positivity
    have k8 : 0 ≤ N ^ 2 * (P ^ (3 - M) * Np) := by positivity
    linarith
  linarith

/-- **Theorem `directv4:thm:B`(c).** With `|λ| ≤ (1 + C₀)μ`, `P^{1-L} ≤ NμP`, `P^{3-M} ≤ NμP`
(from (H1) and `M ≥ L + 2`), `S_v ≤ B(P^{1-L} + μ + |λ| + P^{3-M})‖ψ‖` gives
`S_v ≤ B(2N + 2 + C₀)μP‖ψ‖`; and then (a) with `P^{1-M/2} ≤ P^{-L} ≤ Nμ` (`M ≥ 2L + 2`)
gives `‖C_r^*ψ‖ ≤ K(2 + C₀ + B(2N + 2 + C₀) + N)μ‖ψ‖`. -/
theorem thmB_c {K B N P M L C₀ μ Cr Np lam Sv : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hN : 1 ≤ N)
    (hP : 1 ≤ P) (hM : 2 * L + 2 ≤ M) (hC₀ : 0 ≤ C₀) (hμ : 0 ≤ μ) (hNp : 0 ≤ Np)
    (hlam : lam ≤ (1 + C₀) * μ)
    (hP1L : P ^ (1 - L) ≤ N * μ * P) (hP3M : P ^ (3 - M) ≤ N * μ * P)
    (hPL : P ^ (-L) ≤ N * μ)
    (hSvB : Sv ≤ B * (P ^ (1 - L) + μ + lam + P ^ (3 - M)) * Np)
    (ha : Cr ≤ K * (lam * Np + P ^ (-(3 / 2) : ℝ) * Sv + P ^ (1 - M / 2) * Np)) :
    Sv ≤ B * (2 * N + 2 + C₀) * μ * P * Np ∧
      Cr ≤ K * (2 + C₀ + B * (2 * N + 2 + C₀) + N) * μ * Np := by
  have hP0 : 0 < P := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hμP : μ ≤ μ * P := le_mul_of_one_le_right hμ hP
  have hS : Sv ≤ B * (2 * N + 2 + C₀) * μ * P * Np := by
    have i1 : P ^ (1 - L) + μ + lam + P ^ (3 - M) ≤ (2 * N + 2 + C₀) * μ * P := by
      have := mul_le_mul_of_nonneg_left hμP (by linarith : (0 : ℝ) ≤ 1 + C₀)
      nlinarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left i1 hB) hNp
    have e : B * ((2 * N + 2 + C₀) * μ * P) * Np = B * (2 * N + 2 + C₀) * μ * P * Np := by ring
    linarith
  refine ⟨hS, ?_⟩
  have e1 : P ^ (-(3 / 2) : ℝ) * P = P ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_add_one hP0.ne']; norm_num
  have e2 : P ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by norm_num)
  have e3 : P ^ (1 - M / 2) ≤ P ^ (-L) := rpow_le_rpow_one hP (by linarith)
  have p1 : 0 ≤ P ^ (-(3 / 2) : ℝ) := rpow_nonneg_of_one_le hP
  have h1 : P ^ (-(3 / 2) : ℝ) * Sv ≤ B * (2 * N + 2 + C₀) * μ * Np := by
    have := mul_le_mul_of_nonneg_left hS p1
    have e : P ^ (-(3 / 2) : ℝ) * (B * (2 * N + 2 + C₀) * μ * P * Np) =
        B * (2 * N + 2 + C₀) * μ * (P ^ (-(3 / 2) : ℝ) * P) * Np := by ring
    rw [e, e1] at this
    have i1 : B * (2 * N + 2 + C₀) * μ * P ^ (-(1 / 2) : ℝ) * Np ≤
        B * (2 * N + 2 + C₀) * μ * 1 * Np :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (by positivity)) hNp
    linarith
  have h2 : P ^ (1 - M / 2) * Np ≤ N * μ * Np :=
    mul_le_mul_of_nonneg_right (e3.trans hPL) hNp
  have h3 : lam * Np ≤ (1 + C₀) * μ * Np := mul_le_mul_of_nonneg_right hlam hNp
  have h4 : lam * Np + P ^ (-(3 / 2) : ℝ) * Sv + P ^ (1 - M / 2) * Np ≤
      (2 + C₀ + B * (2 * N + 2 + C₀) + N) * μ * Np := by
    have hμNp : 0 ≤ μ * Np := mul_nonneg hμ hNp
    have e : (2 + C₀ + B * (2 * N + 2 + C₀) + N) * μ * Np =
        (1 + C₀) * μ * Np + μ * Np + B * (2 * N + 2 + C₀) * μ * Np + N * μ * Np := by ring
    linarith
  have := mul_le_mul_of_nonneg_left h4 hK
  have e : K * ((2 + C₀ + B * (2 * N + 2 + C₀) + N) * μ * Np) =
      K * (2 + C₀ + B * (2 * N + 2 + C₀) + N) * μ * Np := by ring
  linarith

/-! ### Corollary `directv4:cor:239` -/

/-- **Corollary `directv4:cor:239`.** If (b) gives `‖C_r^*ψ_s‖ ≤ K(|λ_s| + P^{-1})‖ψ_s‖`
and (c) gives `‖C_r^*ψ_μ‖ ≤ K'μ‖ψ_μ‖`, then `|λ_s| ≤ N/P` and `‖ψ_s‖ + ‖ψ_μ‖ ≤ N` give
`‖C_r^*ψ_s‖ ≤ KN(N+1)/P` and `‖C_r^*ψ_μ‖ ≤ K'Nμ`. -/
theorem cor239 {K K' N P μ Cs Cμ lams ns nμ : ℝ} (hK : 0 ≤ K) (hK' : 0 ≤ K') (hP : 0 < P)
    (hμ : 0 ≤ μ) (hns : 0 ≤ ns) (hnμ : 0 ≤ nμ)
    (hb : Cs ≤ K * (lams + P⁻¹) * ns) (hc : Cμ ≤ K' * μ * nμ)
    (hlams : lams ≤ N / P) (hnorm : ns + nμ ≤ N) :
    Cs ≤ K * N * (N + 1) / P ∧ Cμ ≤ K' * N * μ := by
  have hns' : ns ≤ N := by linarith
  have hnμ' : nμ ≤ N := by linarith
  have hN : 0 ≤ N := by linarith
  constructor
  · have h1 : lams + P⁻¹ ≤ (N + 1) / P := by
      rw [add_div, div_eq_mul_inv 1 P, one_mul] at *
      linarith
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hK) hns' hns
      (mul_nonneg hK (div_nonneg (by linarith) hP.le))
    have e : K * ((N + 1) / P) * N = K * N * (N + 1) / P := by ring
    linarith
  · have := mul_le_mul_of_nonneg_left hnμ' (mul_nonneg hK' hμ)
    have e : K' * μ * N = K' * N * μ := by ring
    linarith

end ThermoBlowup
