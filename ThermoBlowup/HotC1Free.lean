/-
# The hot half-line along curves of parameters, I: the explicit data

Step 4 of the proof of Lemma `hotv3:construction` works in the fixed coordinate `y = x - R ≥ 0`
and needs

> `|R_a| ≤ CZ/P`, `R_μ = R_λ = R_s = 0`, `|∂_jw₊| ≤ C`, `|∂_j log A| ≤ CZ`, and, at fixed `ω`
> and fixed `y`, `|∂_jw| + x|∂_jw'| ≤ C` (`hotv3:freeparameter`).

Here the parameters move along an arbitrary curve `t ↦ (a, μ, λ, s)(t)` differentiable at `t₀`
(the paper's `∂_j` are the curves in which one parameter moves). This file proves
* the derivatives of `P = P_*(a)`, `R = 1 + (Z - c₀)/P`, `A = ϑ(λ(Z - s))`, `q₊ = ½λ²e^{-A}` and
  `w₊ = log(νP²q₊)` along the curve, with `|Ṙ| ≤ (Z + |c₀|)|a'|/P`, `|Ȧ| ≤ A(Z + 2)(|λ'| + |s'|)`
  and `|ẇ₊| ≤ 2|a'| + 4(|λ'| + |s'|)`;
* the uniform differentiability, at fixed `y` and uniformly in `y ≥ 0`, of the free temperature
  `W(R + y) = w₊ + G(a, R + y) - G(a, R)` (`ud_freeW`) and of the weighted free slope
  `(1 + y)v_a(R + y)` (`ud_freeV`), with explicit bounded derivatives. This is
  `hotv3:freeparameter`.
-/
import ThermoBlowup.HotPhi
import ThermoBlowup.UnifDeriv

open Real Set Filter Topology

namespace ThermoBlowup

/-! ### Two scalar compositions -/

lemma inv_sq_lip {y z : ℝ} (hy : 1 ≤ y) (hz : 1 ≤ z) :
    |-(1 / y ^ 2) - -(1 / z ^ 2)| ≤ 2 * |y - z| := by
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < z := by linarith
  have e : -(1 / y ^ 2) - -(1 / z ^ 2) = (y - z) * ((y + z) / (y ^ 2 * z ^ 2)) := by
    field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < (y + z) / (y ^ 2 * z ^ 2))]
  have h1 : (y + z) / (y ^ 2 * z ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : 1 ≤ y * z ^ 2 := by nlinarith
    have h3 : 1 ≤ y ^ 2 * z := by nlinarith
    nlinarith
  calc |y - z| * ((y + z) / (y ^ 2 * z ^ 2)) ≤ |y - z| * 2 :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = 2 * |y - z| := by ring

namespace UDeriv

variable {ι : Type*} {s : Set ι} {f : ι → ℝ → ℝ} {f' : ι → ℝ} {r₀ : ℝ}

/-- Composition with `z ↦ 1/z` for families `≥ 1`. -/
lemma invComp (hf : UDeriv s f f' r₀) {A : ℝ} (hA : 1 ≤ A)
    (hf1 : ∀ᶠ r in 𝓝 r₀, ∀ x ∈ s, 1 ≤ f x r) (hf'b : ∀ x ∈ s, |f' x| ≤ A) :
    UDeriv s (fun x r => 1 / f x r) (fun x => -(1 / f x r₀ ^ 2) * f' x) r₀ :=
  hf.comp (φ := fun z => 1 / z) (φ' := fun z => -(1 / z ^ 2)) (I := Ici 1) (convex_Ici 1)
    (K := 2) (by norm_num) (by linarith)
    (fun y hy => by
      have hy0 : y ≠ 0 := by have : (1 : ℝ) ≤ y := hy; linarith
      simp only [one_div]
      exact hasDerivAt_inv hy0)
    (fun y hy z hz => inv_sq_lip hy hz) hf1 hf'b
    (fun x hx => by
      have h1 : 1 ≤ f x r₀ := hf1.self_of_nhds x hx
      rw [abs_neg, abs_of_pos (by positivity)]
      have : 1 / f x r₀ ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      linarith)

/-- Composition with a function `φ` on `(0, 1]` whose derivative is Lipschitz there. -/
lemma compIoc {φ φ' : ℝ → ℝ} {K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hφ : ∀ y ∈ Ioc (0 : ℝ) 1, HasDerivAt φ (φ' y) y)
    (hφ' : ∀ y ∈ Ioc (0 : ℝ) 1, ∀ z ∈ Ioc (0 : ℝ) 1, |φ' y - φ' z| ≤ K * |y - z|)
    (hf : UDeriv s f f' r₀) (hfI : ∀ᶠ r in 𝓝 r₀, ∀ x ∈ s, f x r ∈ Ioc (0 : ℝ) 1)
    (hf'b : ∀ x ∈ s, |f' x| ≤ A) (hφb : ∀ x ∈ s, |φ' (f x r₀)| ≤ A) :
    UDeriv s (fun x r => φ (f x r)) (fun x => φ' (f x r₀) * f' x) r₀ :=
  hf.comp (convex_Ioc 0 1) hK hA hφ hφ' hfI hf'b hφb

end UDeriv

/-! ### The scalar data along a curve -/

section Scalars

variable {c₀ β ν : ℝ} {a lam s : ℝ → ℝ} {t₀ a' lam' s' : ℝ}

/-- `P_*' = P_*(1/2 + 1/(2a)) + 1`. -/
noncomputable def PstarD (a : ℝ) : ℝ := Pstar a * (1 / 2 + 1 / (2 * a)) + 1

lemma hasDerivAt_Pstar_curve (ha : HasDerivAt a a' t₀) (ha0 : 0 < a t₀) :
    HasDerivAt (fun t => Pstar (a t)) (PstarD (a t₀) * a') t₀ :=
  (hasDerivAt_Pstar ha0).comp t₀ ha

lemma PstarD_le {a : ℝ} (ha : 2 ≤ a) (hP : 4 ≤ Pstar a) : PstarD a ≤ Pstar a := by
  unfold PstarD
  have h1 : 1 / (2 * a) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2 : Pstar a * (1 / (2 * a)) ≤ Pstar a * (1 / 4) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith

lemma PstarD_pos {a : ℝ} (ha : 0 < a) : 0 < PstarD a := by
  unfold PstarD
  have := Pstar_pos ha
  positivity

/-- The derivative of `R = 1 + (Z - c₀)/P_*(a)` along a curve. -/
noncomputable def hotRD (c₀ β a a' : ℝ) : ℝ := -((cutZ β - c₀) * (PstarD a * a')) / Pstar a ^ 2

lemma hasDerivAt_hotR_curve (ha : HasDerivAt a a' t₀) (ha0 : 0 < a t₀) :
    HasDerivAt (fun t => hotR c₀ β (a t)) (hotRD c₀ β (a t₀) a') t₀ := by
  have hP := hasDerivAt_Pstar_curve ha ha0
  have hP0 := Pstar_pos ha0
  have h := ((hP.inv hP0.ne').const_mul (cutZ β - c₀)).const_add 1
  unfold hotR hotRD
  convert h using 1
  · funext t; simp [div_eq_mul_inv]
  · field_simp

lemma abs_hotRD_le {a a' : ℝ} (ha : 2 ≤ a) (hP : 4 ≤ Pstar a) :
    |hotRD c₀ β a a'| ≤ (|cutZ β| + |c₀|) * |a'| / Pstar a := by
  have hP0 : 0 < Pstar a := by linarith
  have hD0 := PstarD_pos (by linarith : (0 : ℝ) < a)
  have hD := PstarD_le ha hP
  unfold hotRD
  rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos hD0, abs_of_pos (by positivity : 0 < Pstar a ^ 2),
    div_le_div_iff₀ (by positivity) hP0]
  have h1 : |cutZ β - c₀| ≤ |cutZ β| + |c₀| := abs_sub _ _
  have h2 : |cutZ β - c₀| * (PstarD a * |a'|) * Pstar a ≤
      (|cutZ β| + |c₀|) * (Pstar a * |a'|) * Pstar a := by
    apply mul_le_mul_of_nonneg_right _ hP0.le
    apply mul_le_mul h1 (mul_le_mul_of_nonneg_right hD (abs_nonneg _)) (by positivity)
      (by positivity)
  nlinarith [abs_nonneg a']

/-- The derivative of `A = ϑ(λ(Z - s))` along a curve. -/
noncomputable def hotAD (β lam s lam' s' : ℝ) : ℝ :=
  -√(innerF (hotA β lam s)) * (lam' * (cutZ β - s) - lam * s')

lemma hasDerivAt_hotA_curve (hl : HasDerivAt lam lam' t₀) (hs : HasDerivAt s s' t₀) :
    HasDerivAt (fun t => hotA β (lam t) (s t)) (hotAD β (lam t₀) (s t₀) lam' s') t₀ := by
  have h1 : HasDerivAt (fun t => lam t * (cutZ β - s t)) (lam' * (cutZ β - s t₀) + lam t₀ * -s') t₀ :=
    hl.mul (hs.const_sub (cutZ β))
  have h2 := (hasDerivAt_innerTheta (lam t₀ * (cutZ β - s t₀))).comp t₀ h1
  have h3 : HasDerivAt (fun t => innerTheta (lam t * (cutZ β - s t)))
      (-√(innerF (innerTheta (lam t₀ * (cutZ β - s t₀)))) *
        (lam' * (cutZ β - s t₀) + lam t₀ * -s')) t₀ := h2
  unfold hotAD hotA
  refine h3.congr_deriv ?_
  ring

lemma abs_hotAD_le {lam s lam' s' : ℝ} (hlam : |lam - 1| ≤ 1 / 10) (hs : |s| ≤ 1)
    (hZ : 0 ≤ cutZ β) :
    |hotAD β lam s lam' s'| ≤ hotA β lam s * (cutZ β + 2) * (|lam'| + |s'|) := by
  have hA0 : 0 < hotA β lam s := innerTheta_pos _
  have hF : √(innerF (hotA β lam s)) ≤ hotA β lam s := by
    have h1 := sqrt_innerF_le hA0.le
    have h2 : hotA β lam s / √2 ≤ hotA β lam s :=
      div_le_self hA0.le (by rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact sqrt_le_sqrt (by norm_num))
    linarith
  have hl := abs_le.mp hlam
  have hs' := abs_le.mp hs
  have h3 : |lam' * (cutZ β - s) - lam * s'| ≤ (cutZ β + 2) * (|lam'| + |s'|) := by
    have h4 : |cutZ β - s| ≤ cutZ β + 1 := by
      rw [abs_le]; constructor <;> linarith
    have h5 : |lam| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    calc |lam' * (cutZ β - s) - lam * s'| ≤ |lam' * (cutZ β - s)| + |lam * s'| := abs_sub _ _
      _ = |lam'| * |cutZ β - s| + |lam| * |s'| := by rw [abs_mul, abs_mul]
      _ ≤ |lam'| * (cutZ β + 1) + 2 * |s'| :=
          add_le_add (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right h5 (abs_nonneg _))
      _ ≤ (cutZ β + 2) * (|lam'| + |s'|) := by nlinarith [abs_nonneg lam', abs_nonneg s']
  unfold hotAD
  rw [abs_mul, abs_neg, abs_of_nonneg (sqrt_nonneg _)]
  calc √(innerF (hotA β lam s)) * |lam' * (cutZ β - s) - lam * s'| ≤
        hotA β lam s * ((cutZ β + 2) * (|lam'| + |s'|)) :=
        mul_le_mul hF h3 (abs_nonneg _) hA0.le
    _ = hotA β lam s * (cutZ β + 2) * (|lam'| + |s'|) := by ring

/-- The derivative of `w₊ = log(νP²q₊)` along a curve. -/
noncomputable def hotwpD (β a lam s a' lam' s' : ℝ) : ℝ :=
  2 * (PstarD a * a') / Pstar a + 2 * lam' / lam - hotAD β lam s lam' s'

lemma hasDerivAt_hotwp_curve (hν : 0 < ν) (ha : HasDerivAt a a' t₀) (ha0 : 0 < a t₀)
    (hl : HasDerivAt lam lam' t₀) (hs : HasDerivAt s s' t₀) (hl0 : 0 < lam t₀) :
    HasDerivAt (fun t => hotwp ν (a t) β (lam t) (s t))
      (hotwpD β (a t₀) (lam t₀) (s t₀) a' lam' s') t₀ := by
  have hP := hasDerivAt_Pstar_curve ha ha0
  have hP0 := Pstar_pos ha0
  have hA := hasDerivAt_hotA_curve (β := β) hl hs
  -- `w₊ = log ν + 2 log P + 2 log λ - A - log 2`
  have heq : ∀ᶠ t in 𝓝 t₀, hotwp ν (a t) β (lam t) (s t) =
      log ν + 2 * log (Pstar (a t)) + 2 * log (lam t) - hotA β (lam t) (s t) - log 2 := by
    have hc1 : ContinuousAt (fun t => Pstar (a t)) t₀ := hP.continuousAt
    have hc2 : ContinuousAt lam t₀ := hl.continuousAt
    filter_upwards [hc1.eventually (lt_mem_nhds hP0), hc2.eventually (lt_mem_nhds hl0)] with t h1 h2
    unfold hotwp hotq
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_div (by positivity) (by norm_num), log_mul (by positivity) (exp_pos _).ne',
      log_pow, log_exp]
    push_cast; ring
  have h := ((((hasDerivAt_const t₀ (log ν)).add ((hP.log hP0.ne').const_mul 2)).add
    ((hl.log hl0.ne').const_mul 2)).sub hA).sub (hasDerivAt_const t₀ (log 2))
  refine (h.congr_of_eventuallyEq heq).congr_deriv ?_
  unfold hotwpD
  field_simp
  ring

lemma abs_hotwpD_le {a a' lam s lam' s' : ℝ} (ha : 2 ≤ a) (hP : 4 ≤ Pstar a)
    (hlam : |lam - 1| ≤ 1 / 10) (hs : |s| ≤ 1) (hZ : 0 ≤ cutZ β)
    (hAZ : hotA β lam s * (cutZ β + 2) ≤ 1) :
    |hotwpD β a lam s a' lam' s'| ≤ 2 * |a'| + 4 * (|lam'| + |s'|) := by
  have hP0 : 0 < Pstar a := by linarith
  have hD0 := PstarD_pos (by linarith : (0 : ℝ) < a)
  have hD := PstarD_le ha hP
  have hl := abs_le.mp hlam
  have hl0 : 0 < lam := by linarith
  have h1 : |2 * (PstarD a * a') / Pstar a| ≤ 2 * |a'| := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hD0, abs_of_pos hP0, div_le_iff₀ hP0]
    have := mul_le_mul_of_nonneg_right hD (abs_nonneg a')
    norm_num; nlinarith [abs_nonneg a']
  have h2 : |2 * lam' / lam| ≤ 3 * |lam'| := by
    rw [abs_div, abs_mul, abs_of_pos hl0, div_le_iff₀ hl0]
    norm_num; nlinarith [abs_nonneg lam']
  have h3 := abs_hotAD_le (β := β) (lam' := lam') (s' := s') hlam hs hZ
  have h4 : hotA β lam s * (cutZ β + 2) * (|lam'| + |s'|) ≤ |lam'| + |s'| := by
    have := mul_le_mul_of_nonneg_right hAZ (by positivity : (0 : ℝ) ≤ |lam'| + |s'|)
    linarith
  unfold hotwpD
  have h5 := abs_sub (2 * (PstarD a * a') / Pstar a + 2 * lam' / lam) (hotAD β lam s lam' s')
  have h6 := abs_add_le (2 * (PstarD a * a') / Pstar a) (2 * lam' / lam)
  nlinarith [abs_nonneg s', abs_nonneg lam']

end Scalars

/-! ### The free temperature at fixed `y` -/

section Free

variable {c₀ β ν : ℝ} {a lam s : ℝ → ℝ} {t₀ a' lam' s' : ℝ}

/-- The moving point `x = R(t) + y` is uniformly differentiable. -/
lemma ud_shift {R : ℝ → ℝ} {R' : ℝ} (hR : HasDerivAt R R' t₀) :
    UDeriv (Ici (0 : ℝ)) (fun y t => R t + y) (fun _ => R' + 0) t₀ :=
  (UDeriv.of_hasDerivAt hR).add (UDeriv.const fun y => y)

/-- `u = 1/(R + y)`. -/
lemma ud_invShift {R : ℝ → ℝ} {R' : ℝ} (hR : HasDerivAt R R' t₀)
    (hR1 : ∀ᶠ t in 𝓝 t₀, 1 ≤ R t) :
    UDeriv (Ici (0 : ℝ)) (fun y t => 1 / (R t + y))
      (fun y => -(1 / (R t₀ + y) ^ 2) * (R' + 0)) t₀ :=
  (ud_shift hR).invComp (A := |R'| + 1) (by linarith [abs_nonneg R'])
    (by filter_upwards [hR1] with t ht y hy; have : (0 : ℝ) ≤ y := hy; linarith)
    (fun y _ => by simp)

lemma abs_invShift_le {R y : ℝ} (hR : 1 ≤ R) (hy : 0 ≤ y) : |1 / (R + y)| ≤ 1 := by
  rw [abs_of_pos (by positivity), div_le_one (by linarith)]; linarith

lemma abs_invShift_sq_le {R y : ℝ} (hR : 1 ≤ R) (hy : 0 ≤ y) : 1 / (R + y) ^ 2 ≤ 1 := by
  rw [div_le_one (by positivity)]; nlinarith

/-- `ε = 1/(a(R + y)²) = a⁻¹u²`. -/
lemma ud_eps {R : ℝ → ℝ} {R' : ℝ} (hR : HasDerivAt R R' t₀) (hR1 : ∀ᶠ t in 𝓝 t₀, 1 ≤ R t)
    (ha : HasDerivAt a a' t₀) (ha1 : 1 ≤ a t₀) :
    UDeriv (Ici (0 : ℝ)) (fun y t => 1 / (a t * (R t + y) ^ 2))
      (fun y => (-(a t₀ ^ 2)⁻¹ * a') * (1 / (R t₀ + y) * (1 / (R t₀ + y))) +
        (a t₀)⁻¹ * (-(1 / (R t₀ + y) ^ 2) * (R' + 0) * (1 / (R t₀ + y)) +
          1 / (R t₀ + y) * (-(1 / (R t₀ + y) ^ 2) * (R' + 0)))) t₀ := by
  have ha0 : 0 < a t₀ := by linarith
  have hinv : HasDerivAt (fun t => (a t)⁻¹) (-(a t₀ ^ 2)⁻¹ * a') t₀ := by
    have := ha.inv ha0.ne'
    convert this using 1; ring
  have hu := ud_invShift hR hR1
  have hR10 : 1 ≤ R t₀ := hR1.self_of_nhds
  set B := 1 + |R'| + |(a t₀ ^ 2)⁻¹ * a'| + (a t₀)⁻¹ with hB
  have hai : 0 ≤ (a t₀)⁻¹ := inv_nonneg.mpr ha0.le
  have hB1 : 1 + |R'| ≤ B := by
    rw [hB]; linarith [abs_nonneg ((a t₀ ^ 2)⁻¹ * a')]
  have hB0 : 0 ≤ B := by linarith [abs_nonneg R']
  have hub : ∀ y ∈ Ici (0 : ℝ), |1 / (R t₀ + y)| ≤ B := fun y hy =>
    (abs_invShift_le hR10 hy).trans (by linarith [abs_nonneg R'])
  have hu'b : ∀ y ∈ Ici (0 : ℝ), |-(1 / (R t₀ + y) ^ 2) * (R' + 0)| ≤ B := by
    intro y hy
    have h1 := abs_invShift_sq_le hR10 hy
    rw [abs_mul, abs_neg, abs_of_pos (by have : (0 : ℝ) ≤ y := hy; positivity), add_zero]
    have h2 : 1 / (R t₀ + y) ^ 2 * |R'| ≤ 1 * |R'| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    linarith
  have hu2 := hu.mul hu hB0 hub hu'b hub hu'b
  have hainv := UDeriv.of_hasDerivAt (s := Ici (0 : ℝ)) hinv
  have hB1' : 1 ≤ B := by linarith [abs_nonneg R']
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have hBB : B ≤ B ^ 2 + B := by nlinarith
  have hu2b : ∀ y ∈ Ici (0 : ℝ), |1 / (R t₀ + y) * (1 / (R t₀ + y))| ≤ B ^ 2 + B := by
    intro y hy
    rw [abs_mul]
    have h1 := abs_invShift_le hR10 hy
    have h2 : |1 / (R t₀ + y)| * |1 / (R t₀ + y)| ≤ 1 * 1 :=
      mul_le_mul h1 h1 (abs_nonneg _) (by norm_num)
    linarith
  have hu2'b : ∀ y ∈ Ici (0 : ℝ), |-(1 / (R t₀ + y) ^ 2) * (R' + 0) * (1 / (R t₀ + y)) +
      1 / (R t₀ + y) * (-(1 / (R t₀ + y) ^ 2) * (R' + 0))| ≤ B ^ 2 + B := by
    intro y hy
    have h1 := hu'b y hy
    have h2 := abs_invShift_le hR10 hy
    have h3 := abs_add_le (-(1 / (R t₀ + y) ^ 2) * (R' + 0) * (1 / (R t₀ + y)))
      (1 / (R t₀ + y) * (-(1 / (R t₀ + y) ^ 2) * (R' + 0)))
    have e1 := abs_mul (-(1 / (R t₀ + y) ^ 2) * (R' + 0)) (1 / (R t₀ + y))
    have e2 := abs_mul (1 / (R t₀ + y)) (-(1 / (R t₀ + y) ^ 2) * (R' + 0))
    have h4 : |-(1 / (R t₀ + y) ^ 2) * (R' + 0)| * |1 / (R t₀ + y)| ≤ B * 1 :=
      mul_le_mul h1 h2 (abs_nonneg _) hB0
    have h5 : |1 / (R t₀ + y)| * |-(1 / (R t₀ + y) ^ 2) * (R' + 0)| ≤ 1 * B :=
      mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
    linarith
  have hab : |(a t₀)⁻¹| ≤ B ^ 2 + B := by
    rw [abs_of_nonneg hai]
    have : (a t₀)⁻¹ ≤ B := by rw [hB]; linarith [abs_nonneg R', abs_nonneg ((a t₀ ^ 2)⁻¹ * a')]
    linarith
  have hab' : |-(a t₀ ^ 2)⁻¹ * a'| ≤ B ^ 2 + B := by
    rw [neg_mul, abs_neg]
    have : |(a t₀ ^ 2)⁻¹ * a'| ≤ B := by rw [hB]; linarith [abs_nonneg R']
    linarith
  have h := hainv.mul hu2 (by positivity) (fun _ _ => hab) (fun _ _ => hab') hu2b hu2'b
  refine h.congr ?_
  filter_upwards [hR1, ha.continuousAt.eventually (lt_mem_nhds ha0)] with t h1 h2 y hy
  have hy0 : (0 : ℝ) ≤ y := hy
  have : 0 < R t + y := by linarith
  field_simp

lemma eps_mem {a R y : ℝ} (ha : 1 ≤ a) (hR : 1 ≤ R) (hy : 0 ≤ y) :
    1 / (a * (R + y) ^ 2) ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  have : 1 ≤ (R + y) ^ 2 := by nlinarith
  nlinarith

end Free

/-- The derivative of `ε = 1/(a(R + y)²)` (from `ud_eps`). -/
noncomputable def epsD (a₀ R₀ a' R' y : ℝ) : ℝ :=
  (-(a₀ ^ 2)⁻¹ * a') * (1 / (R₀ + y) * (1 / (R₀ + y))) +
    a₀⁻¹ * (-(1 / (R₀ + y) ^ 2) * (R' + 0) * (1 / (R₀ + y)) +
      1 / (R₀ + y) * (-(1 / (R₀ + y) ^ 2) * (R' + 0)))

lemma abs_epsD_le {a₀ R₀ a' R' y : ℝ} (ha : 1 ≤ a₀) (hR : 1 ≤ R₀) (hy : 0 ≤ y) :
    |epsD a₀ R₀ a' R' y| ≤ |a'| + 2 * |R'| := by
  have ha0 : 0 < a₀ := by linarith
  have hu := abs_invShift_le hR hy
  have hu0 : 0 < 1 / (R₀ + y) := by positivity
  have hu2 := abs_invShift_sq_le hR hy
  have hu' : 1 / (R₀ + y) ≤ 1 := by rw [abs_of_pos hu0] at hu; exact hu
  have hai : (a₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have hai2 : (a₀ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  unfold epsD
  have h1 : |(-(a₀ ^ 2)⁻¹ * a') * (1 / (R₀ + y) * (1 / (R₀ + y)))| ≤ |a'| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (a₀ ^ 2)⁻¹), abs_mul,
      abs_of_pos hu0]
    have : (a₀ ^ 2)⁻¹ * |a'| ≤ |a'| := by nlinarith [abs_nonneg a']
    have h2 : 1 / (R₀ + y) * (1 / (R₀ + y)) ≤ 1 := by nlinarith
    nlinarith [abs_nonneg a', mul_nonneg (inv_nonneg.mpr (sq_nonneg a₀)) (abs_nonneg a')]
  have h3 : |(a₀)⁻¹ * (-(1 / (R₀ + y) ^ 2) * (R' + 0) * (1 / (R₀ + y)) +
      1 / (R₀ + y) * (-(1 / (R₀ + y) ^ 2) * (R' + 0)))| ≤ 2 * |R'| := by
    have e : (a₀)⁻¹ * (-(1 / (R₀ + y) ^ 2) * (R' + 0) * (1 / (R₀ + y)) +
        1 / (R₀ + y) * (-(1 / (R₀ + y) ^ 2) * (R' + 0))) =
        -(2 * ((a₀)⁻¹ * (1 / (R₀ + y) ^ 2) * (1 / (R₀ + y)))) * R' := by ring
    rw [e, abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    have h4 : |(a₀)⁻¹ * (1 / (R₀ + y) ^ 2) * (1 / (R₀ + y))| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      have h5 : (a₀)⁻¹ * (1 / (R₀ + y) ^ 2) ≤ 1 := by
        have := mul_le_mul hai hu2 (by positivity) (by norm_num); linarith
      have := mul_le_mul h5 hu' hu0.le (by norm_num); linarith
    nlinarith [abs_nonneg R']
  have h6 := abs_add_le ((-(a₀ ^ 2)⁻¹ * a') * (1 / (R₀ + y) * (1 / (R₀ + y))))
    ((a₀)⁻¹ * (-(1 / (R₀ + y) ^ 2) * (R' + 0) * (1 / (R₀ + y)) +
      1 / (R₀ + y) * (-(1 / (R₀ + y) ^ 2) * (R' + 0))))
  linarith

/-- The derivative of `G(a, R + y)` at fixed `y`. -/
noncomputable def hotGD (a₀ R₀ a' R' y : ℝ) : ℝ :=
  -2 * ((R₀ + y)⁻¹ * (R' + 0)) + hotPsi (1 / (a₀ * (R₀ + y) ^ 2)) * epsD a₀ R₀ a' R' y

lemma abs_hotGD_le {a₀ R₀ a' R' y : ℝ} (ha : 1 ≤ a₀) (hR : 1 ≤ R₀) (hy : 0 ≤ y) :
    |hotGD a₀ R₀ a' R' y| ≤ |a'| + 4 * |R'| := by
  have h1 := abs_epsD_le (a' := a') (R' := R') ha hR hy
  have hε := eps_mem ha hR hy
  have h2 := abs_hotPsi_le hε.1
  have h3 : |(R₀ + y)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (by linarith)
  unfold hotGD
  simp only [add_zero]
  have h4 := abs_add_le (-2 * ((R₀ + y)⁻¹ * R'))
    (hotPsi (1 / (a₀ * (R₀ + y) ^ 2)) * epsD a₀ R₀ a' R' y)
  rw [abs_mul, abs_mul, abs_mul] at h4
  have h5 : |(-2 : ℝ)| = 2 := by norm_num
  rw [h5] at h4
  have h6 : |(R₀ + y)⁻¹| * |R'| ≤ 1 * |R'| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  have h7 : |hotPsi (1 / (a₀ * (R₀ + y) ^ 2))| * |epsD a₀ R₀ a' R' y| ≤ 1 * (|a'| + 2 * |R'|) :=
    mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
  linarith

section FreeW

variable {c₀ β ν : ℝ} {a lam s : ℝ → ℝ} {t₀ a' lam' s' : ℝ}

/-- `G(a, R + y)` at fixed `y`, uniformly in `y ≥ 0`. -/
lemma ud_hotG {R : ℝ → ℝ} {R' : ℝ} (hR : HasDerivAt R R' t₀) (hR1 : ∀ᶠ t in 𝓝 t₀, 1 ≤ R t)
    (ha : HasDerivAt a a' t₀) (ha1 : ∀ᶠ t in 𝓝 t₀, 1 ≤ a t) :
    UDeriv (Ici (0 : ℝ)) (fun y t => hotG (a t) (R t + y))
      (fun y => hotGD (a t₀) (R t₀) a' R' y) t₀ := by
  have ha10 : 1 ≤ a t₀ := ha1.self_of_nhds
  have hR10 : 1 ≤ R t₀ := hR1.self_of_nhds
  set A := 1 + |a'| + 2 * |R'| with hA
  have hA0 : 0 ≤ A := by positivity
  have hlog := (ud_shift hR).logComp (m := 1) (A := A) one_pos hA0
    (by filter_upwards [hR1] with t ht y hy; have : (0 : ℝ) ≤ y := hy; linarith)
    (fun y _ => by rw [add_zero, hA]; linarith [abs_nonneg a', abs_nonneg R'])
    (by rw [inv_one, hA]; linarith [abs_nonneg a', abs_nonneg R'])
  have hε := ud_eps hR hR1 ha ha10
  have hxi := hε.compIoc (φ := hotXi) (φ' := hotPsi) (K := 3) (A := A) (by norm_num) hA0
    (fun y hy => hasDerivAt_hotXi hy.1) (fun y hy z hz => hotPsi_lip hy.1 hz.1)
    (by filter_upwards [hR1, ha1] with t h1 h2 y hy using eps_mem h2 h1 hy)
    (fun y hy => (abs_epsD_le ha10 hR10 hy).trans (by rw [hA]; linarith))
    (fun y hy => (abs_hotPsi_le (eps_mem ha10 hR10 hy).1).trans (by
      rw [hA]; linarith [abs_nonneg a', abs_nonneg R']))
  have h := (hlog.const_mul (-2)).add hxi
  refine (h.congr ?_).congr_deriv ?_
  · exact Eventually.of_forall fun t y _ => rfl
  · intro y _
    unfold hotGD epsD
    ring

/-- **The free temperature at fixed `y`** (`hotv3:freeparameter`, first half): along the curve,
`W(R + y) = w₊ + G(a, R + y) - G(a, R)` is uniformly differentiable for `y ≥ 0`. -/
theorem ud_freeW (hν : 0 < ν) (ha : HasDerivAt a a' t₀) (ha1 : ∀ᶠ t in 𝓝 t₀, 1 ≤ a t)
    (hl : HasDerivAt lam lam' t₀) (hs : HasDerivAt s s' t₀) (hl0 : 0 < lam t₀)
    (hR1 : ∀ᶠ t in 𝓝 t₀, 1 ≤ hotR c₀ β (a t)) :
    UDeriv (Ici (0 : ℝ))
      (fun y t => Wfree (a t) (hotR c₀ β (a t)) (hotwp ν (a t) β (lam t) (s t))
        (hotR c₀ β (a t) + y))
      (fun y => hotwpD β (a t₀) (lam t₀) (s t₀) a' lam' s' +
        (hotGD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a') y -
          hotGD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a') 0)) t₀ := by
  have ha10 : 1 ≤ a t₀ := ha1.self_of_nhds
  have ha0 : 0 < a t₀ := by linarith
  have hR := hasDerivAt_hotR_curve (c₀ := c₀) (β := β) ha ha0
  have hG := ud_hotG hR hR1 ha ha1
  have hG0 := hG.comp_index (σ := fun _ : ℝ => (0 : ℝ)) (t := Ici (0 : ℝ))
    (fun _ _ => (le_refl (0 : ℝ)))
  have hw := UDeriv.of_hasDerivAt (s := Ici (0 : ℝ))
    (hasDerivAt_hotwp_curve (β := β) hν ha ha0 hl hs hl0)
  have h := hw.add (hG.sub hG0)
  refine h.congr ?_
  filter_upwards [hR1, ha1] with t h1 h2 y hy
  have hy0 : (0 : ℝ) ≤ y := hy
  rw [Wfree_eq_hotG (by linarith) (by linarith) (by linarith), add_zero]

lemma abs_freeWD_le {β c₀ a₀ a' lam₀ s₀ lam' s' y : ℝ} (ha : 1 ≤ a₀)
    (hR : 1 ≤ hotR c₀ β a₀) (hy : 0 ≤ y) :
    |hotwpD β a₀ lam₀ s₀ a' lam' s' +
        (hotGD a₀ (hotR c₀ β a₀) a' (hotRD c₀ β a₀ a') y -
          hotGD a₀ (hotR c₀ β a₀) a' (hotRD c₀ β a₀ a') 0)| ≤
      |hotwpD β a₀ lam₀ s₀ a' lam' s'| + 2 * |a'| + 8 * |hotRD c₀ β a₀ a'| := by
  have h1 := abs_hotGD_le (a' := a') (R' := hotRD c₀ β a₀ a') ha hR hy
  have h2 := abs_hotGD_le (a' := a') (R' := hotRD c₀ β a₀ a') ha hR le_rfl
  have h3 := abs_add_le (hotwpD β a₀ lam₀ s₀ a' lam' s')
    (hotGD a₀ (hotR c₀ β a₀) a' (hotRD c₀ β a₀ a') y - hotGD a₀ (hotR c₀ β a₀) a' (hotRD c₀ β a₀ a') 0)
  have h4 := abs_sub (hotGD a₀ (hotR c₀ β a₀) a' (hotRD c₀ β a₀ a') y)
    (hotGD a₀ (hotR c₀ β a₀) a' (hotRD c₀ β a₀ a') 0)
  linarith

/-- The derivative of the weighted free slope `(1 + y)v_a(R + y) = -2(1 + (1 - R)u)Φ(ε)`. -/
noncomputable def freeVD (a₀ R₀ a' R' y : ℝ) : ℝ :=
  -2 * ((0 + (-R' * (1 / (R₀ + y)) + (1 - R₀) * (-(1 / (R₀ + y) ^ 2) * (R' + 0)))) *
      hotPhi (1 / (a₀ * (R₀ + y) ^ 2)) +
    (1 + (1 - R₀) * (1 / (R₀ + y))) * (hotPhiD (1 / (a₀ * (R₀ + y) ^ 2)) * epsD a₀ R₀ a' R' y))

/-- **The free slope at fixed `y`** (`hotv3:freeparameter`, second half): `(1 + y)v_a(R + y)`
is uniformly differentiable for `y ≥ 0`. -/
theorem ud_freeV (ha : HasDerivAt a a' t₀) (ha1 : ∀ᶠ t in 𝓝 t₀, 1 ≤ a t)
    (hR1 : ∀ᶠ t in 𝓝 t₀, 1 ≤ hotR c₀ β (a t)) (hR2 : ∀ᶠ t in 𝓝 t₀, hotR c₀ β (a t) ≤ 2) :
    UDeriv (Ici (0 : ℝ)) (fun y t => (1 + y) * vA (a t) (hotR c₀ β (a t) + y))
      (fun y => freeVD (a t₀) (hotR c₀ β (a t₀)) a' (hotRD c₀ β (a t₀) a') y) t₀ := by
  have ha10 : 1 ≤ a t₀ := ha1.self_of_nhds
  have ha0 : 0 < a t₀ := by linarith
  have hR := hasDerivAt_hotR_curve (c₀ := c₀) (β := β) ha ha0
  set R₀ := hotR c₀ β (a t₀) with hR₀
  set R' := hotRD c₀ β (a t₀) a' with hR'
  have hR10 : 1 ≤ R₀ := hR1.self_of_nhds
  have hR20 : R₀ ≤ 2 := hR2.self_of_nhds
  set A := 4 + |a'| + 4 * |R'| with hA
  have hA0 : 0 ≤ A := by positivity
  have hu := ud_invShift hR hR1
  -- `U = 1 + (1 - R)u`
  have h1R : HasDerivAt (fun t => 1 - hotR c₀ β (a t)) (-R') t₀ := hR.const_sub 1
  have hU1 := (UDeriv.of_hasDerivAt (s := Ici (0 : ℝ)) h1R).mul hu hA0
    (fun _ _ => by rw [abs_le]; constructor <;> (rw [hA]; linarith [abs_nonneg a', abs_nonneg R']))
    (fun _ _ => by rw [abs_neg, hA]; linarith [abs_nonneg a', abs_nonneg R'])
    (fun y hy => (abs_invShift_le hR10 hy).trans (by rw [hA]; linarith [abs_nonneg a', abs_nonneg R']))
    (fun y hy => by
      have h1 := abs_invShift_sq_le hR10 hy
      rw [abs_mul, abs_neg, abs_of_pos (by have : (0 : ℝ) ≤ y := hy; positivity), add_zero]
      have h2 : 1 / (R₀ + y) ^ 2 * |R'| ≤ 1 * |R'| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      rw [hA]; linarith [abs_nonneg a'])
  have hU := (UDeriv.const (s := Ici (0 : ℝ)) (r₀ := t₀) (fun _ => (1 : ℝ))).add hU1
  -- `Φ(ε)`
  have hε := ud_eps hR hR1 ha ha10
  have hΦ := hε.compIoc (φ := hotPhi) (φ' := hotPhiD) (K := 6) (A := A) (by norm_num) hA0
    (fun y hy => hasDerivAt_hotPhi hy.1) (fun y hy z hz => hotPhiD_lip hy.1 hz.1)
    (by filter_upwards [hR1, ha1] with t h1 h2 y hy using eps_mem h2 h1 hy)
    (fun y hy => (abs_epsD_le ha10 hR10 hy).trans (by rw [hA]; linarith [abs_nonneg R']))
    (fun y hy => (abs_hotPhiD_le (eps_mem ha10 hR10 hy).1.le).trans (by
      rw [hA]; linarith [abs_nonneg a', abs_nonneg R']))
  -- bounds for the product
  have hUb : ∀ y ∈ Ici (0 : ℝ), |1 + (1 - R₀) * (1 / (R₀ + y))| ≤ A := by
    intro y hy
    have h1 := abs_invShift_le hR10 hy
    have h2 : |(1 - R₀) * (1 / (R₀ + y))| ≤ 1 := by
      rw [abs_mul]
      have : |1 - R₀| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg (1 - R₀), abs_nonneg (1 / (R₀ + y))]
    have := abs_add_le 1 ((1 - R₀) * (1 / (R₀ + y)))
    rw [abs_one] at this
    rw [hA]; linarith [abs_nonneg a', abs_nonneg R']
  have hU'b : ∀ y ∈ Ici (0 : ℝ), |0 + (-R' * (1 / (R₀ + y)) +
      (1 - R₀) * (-(1 / (R₀ + y) ^ 2) * (R' + 0)))| ≤ A := by
    intro y hy
    have h1 := abs_invShift_le hR10 hy
    have h2 := abs_invShift_sq_le hR10 hy
    have h3 : |1 - R₀| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h4 : |-R' * (1 / (R₀ + y))| ≤ |R'| := by
      rw [abs_mul, abs_neg]; nlinarith [abs_nonneg R', abs_nonneg (1 / (R₀ + y))]
    have h5 : |(1 - R₀) * (-(1 / (R₀ + y) ^ 2) * (R' + 0))| ≤ |R'| := by
      have hy0 : (0 : ℝ) ≤ y := hy
      have hx : 0 < R₀ + y := by linarith
      have hp : 0 < 1 / (R₀ + y) ^ 2 := div_pos one_pos (pow_pos hx 2)
      rw [abs_mul, abs_mul, abs_neg, add_zero, abs_of_pos hp]
      have h6 : 1 / (R₀ + y) ^ 2 * |R'| ≤ 1 * |R'| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      have h7 : |1 - R₀| * (1 / (R₀ + y) ^ 2 * |R'|) ≤ 1 * (1 * |R'|) :=
        mul_le_mul h3 h6 (by positivity) (by norm_num)
      linarith
    rw [zero_add]
    have := abs_add_le (-R' * (1 / (R₀ + y))) ((1 - R₀) * (-(1 / (R₀ + y) ^ 2) * (R' + 0)))
    rw [hA]; linarith [abs_nonneg a']
  have hΦb : ∀ y ∈ Ici (0 : ℝ), |hotPhi (1 / (a t₀ * (R₀ + y) ^ 2))| ≤ A := by
    intro y hy
    have hε0 := (eps_mem ha10 hR10 hy).1
    have h1 := hotPhi_le_one hε0.le
    have h2 := hotPhi_ge hε0.le
    have h3 := (eps_mem ha10 hR10 hy).2
    rw [abs_le]; constructor <;> (rw [hA]; linarith [abs_nonneg a', abs_nonneg R'])
  have hΦ'b : ∀ y ∈ Ici (0 : ℝ), |hotPhiD (1 / (a t₀ * (R₀ + y) ^ 2)) *
      epsD (a t₀) R₀ a' R' y| ≤ A := by
    intro y hy
    have h1 := abs_hotPhiD_le (eps_mem ha10 hR10 hy).1.le
    have h2 := abs_epsD_le (a' := a') (R' := R') ha10 hR10 hy
    rw [abs_mul]
    have := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    rw [hA]; linarith [abs_nonneg R']
  have h := (hU.mul hΦ hA0 hUb hU'b hΦb hΦ'b).const_mul (-2)
  refine (h.congr ?_).congr_deriv ?_
  · filter_upwards [hR1, ha1] with t h1 h2 y hy
    have hy0 : (0 : ℝ) ≤ y := hy
    have hx : 0 < hotR c₀ β (a t) + y := by linarith
    rw [vA_eq_phi (by linarith) hx]
    field_simp
    ring
  · intro y _
    rfl

end FreeW

end ThermoBlowup
