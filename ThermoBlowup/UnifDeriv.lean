/-
# Differentiability in a parameter, uniformly in a second variable

Tools for the parameter derivatives of the cold-region solution (Theorem `coldregv3:theorem`,
Step 4). A family `f x r` is *uniformly differentiable* at `r₀` on a set `s` of `x` if the
first-order remainder `f x r - f x r₀ - (r - r₀) f' x` is `o(|r - r₀|)` uniformly for `x ∈ s`
(`UDeriv`). This property is what the paper uses when it "differentiates the integral formulas":
it is stable under sums, products, composition with `exp` and `log`, and integration in `x`
(`UDeriv.integral₂`), and it holds for solutions of ordinary differential equations depending
smoothly on initial values (`ode_initial_fderiv`, through `UDeriv.of_fderiv_uniform`).

The file also contains
* `hasDerivAt_implicit`: a scalar implicit function `ω(t)` with `G(ω(t), t) = θ(t)` is
  differentiable at `t₀` if `G` is differentiable at `(ω(t₀), t₀)` with `∂_ωG ≠ 0` and `ω` is
  continuous at `t₀`;
* `ode_exists_near`: solutions of `y' = G(x, y)` with initial values near that of a given
  solution exist on the same compact interval and stay close to it (truncation of the field and
  Gronwall's inequality).
-/
import ThermoBlowup.ODEParam
import ThermoBlowup.GlobalODE

open Real Set Filter Topology Metric

namespace ThermoBlowup

/-- `f x r` is differentiable in `r` at `r₀` with derivative `f' x`, uniformly for `x ∈ s`. -/
def UDeriv {ι : Type*} (s : Set ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ) (r₀ : ℝ) : Prop :=
  ∀ c > 0, ∀ᶠ r in 𝓝 r₀, ∀ x ∈ s, |f x r - f x r₀ - (r - r₀) * f' x| ≤ c * |r - r₀|

namespace UDeriv

variable {ι ι' : Type*} {s : Set ι} {f g : ι → ℝ → ℝ} {f' g' : ι → ℝ} {r₀ : ℝ}

lemma hasDerivAt (h : UDeriv s f f' r₀) {x : ι} (hx : x ∈ s) : HasDerivAt (f x) (f' x) r₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [h c hc] with r hr
  simpa [Real.norm_eq_abs, smul_eq_mul] using hr x hx

lemma mono (h : UDeriv s f f' r₀) {t : Set ι} (hts : t ⊆ s) : UDeriv t f f' r₀ :=
  fun c hc => (h c hc).mono fun _ hr x hx => hr x (hts hx)

lemma comp_index (h : UDeriv s f f' r₀) {t : Set ι'} {σ : ι' → ι} (hσ : MapsTo σ t s) :
    UDeriv t (fun y r => f (σ y) r) (fun y => f' (σ y)) r₀ :=
  fun c hc => (h c hc).mono fun _ hr y hy => hr (σ y) (hσ hy)

lemma congr (h : UDeriv s f f' r₀) {g : ι → ℝ → ℝ} (hfg : ∀ᶠ r in 𝓝 r₀, ∀ x ∈ s, f x r = g x r) :
    UDeriv s g f' r₀ := by
  intro c hc
  filter_upwards [h c hc, hfg] with r hr he x hx
  rw [← he x hx, ← hfg.self_of_nhds x hx]
  exact hr x hx

lemma congr_deriv (h : UDeriv s f f' r₀) {g' : ι → ℝ} (he : ∀ x ∈ s, f' x = g' x) :
    UDeriv s f g' r₀ := by
  intro c hc
  filter_upwards [h c hc] with r hr x hx
  rw [← he x hx]
  exact hr x hx

/-- A family that does not depend on `x`. -/
lemma of_hasDerivAt {k : ℝ → ℝ} {k' : ℝ} (hk : HasDerivAt k k' r₀) :
    UDeriv s (fun _ r => k r) (fun _ => k') r₀ := by
  intro c hc
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hk
  filter_upwards [hk hc] with r hr x _
  simpa [Real.norm_eq_abs, smul_eq_mul] using hr

/-- A family that does not depend on `r`. -/
lemma const (k : ι → ℝ) : UDeriv s (fun x _ => k x) (fun _ => 0) r₀ := by
  intro c hc
  exact Eventually.of_forall fun r x _ => by simp only [sub_self, mul_zero, abs_zero]; positivity

lemma add (hf : UDeriv s f f' r₀) (hg : UDeriv s g g' r₀) :
    UDeriv s (fun x r => f x r + g x r) (fun x => f' x + g' x) r₀ := by
  intro c hc
  filter_upwards [hf (c / 2) (by positivity), hg (c / 2) (by positivity)] with r h1 h2 x hx
  have e : f x r + g x r - (f x r₀ + g x r₀) - (r - r₀) * (f' x + g' x) =
      (f x r - f x r₀ - (r - r₀) * f' x) + (g x r - g x r₀ - (r - r₀) * g' x) := by ring
  rw [e]
  have := abs_add_le (f x r - f x r₀ - (r - r₀) * f' x) (g x r - g x r₀ - (r - r₀) * g' x)
  linarith [h1 x hx, h2 x hx]

lemma neg (hf : UDeriv s f f' r₀) : UDeriv s (fun x r => -f x r) (fun x => -f' x) r₀ := by
  intro c hc
  filter_upwards [hf c hc] with r h1 x hx
  have e : -f x r - -f x r₀ - (r - r₀) * -f' x = -(f x r - f x r₀ - (r - r₀) * f' x) := by ring
  rw [e, abs_neg]
  exact h1 x hx

lemma sub (hf : UDeriv s f f' r₀) (hg : UDeriv s g g' r₀) :
    UDeriv s (fun x r => f x r - g x r) (fun x => f' x - g' x) r₀ := by
  have := hf.add hg.neg
  simpa [sub_eq_add_neg] using this

lemma const_mul (hf : UDeriv s f f' r₀) (k : ℝ) :
    UDeriv s (fun x r => k * f x r) (fun x => k * f' x) r₀ := by
  intro c hc
  filter_upwards [hf (c / (|k| + 1)) (by positivity)] with r h1 x hx
  have e : k * f x r - k * f x r₀ - (r - r₀) * (k * f' x) = k * (f x r - f x r₀ - (r - r₀) * f' x) :=
    by ring
  rw [e, abs_mul]
  have h2 := h1 x hx
  have hk : |k| ≤ |k| + 1 := by linarith
  calc |k| * |f x r - f x r₀ - (r - r₀) * f' x| ≤ (|k| + 1) * (c / (|k| + 1) * |r - r₀|) :=
        mul_le_mul hk h2 (abs_nonneg _) (by positivity)
    _ = c * |r - r₀| := by field_simp

/-- The Lipschitz bound implied by a bounded uniform derivative. -/
lemma lip (h : UDeriv s f f' r₀) {A : ℝ} (hA : ∀ x ∈ s, |f' x| ≤ A) :
    ∀ᶠ r in 𝓝 r₀, ∀ x ∈ s, |f x r - f x r₀| ≤ (A + 1) * |r - r₀| := by
  filter_upwards [h 1 one_pos] with r hr x hx
  have h1 := hr x hx
  have h2 : |(r - r₀) * f' x| ≤ A * |r - r₀| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hA x hx) (abs_nonneg _)
  have h3 := abs_add_le (f x r - f x r₀ - (r - r₀) * f' x) ((r - r₀) * f' x)
  have e : f x r - f x r₀ - (r - r₀) * f' x + (r - r₀) * f' x = f x r - f x r₀ := by ring
  rw [e] at h3
  linarith

lemma mul (hf : UDeriv s f f' r₀) (hg : UDeriv s g g' r₀) {A : ℝ} (hA : 0 ≤ A)
    (hfb : ∀ x ∈ s, |f x r₀| ≤ A) (hf'b : ∀ x ∈ s, |f' x| ≤ A)
    (hgb : ∀ x ∈ s, |g x r₀| ≤ A) (hg'b : ∀ x ∈ s, |g' x| ≤ A) :
    UDeriv s (fun x r => f x r * g x r) (fun x => f' x * g x r₀ + f x r₀ * g' x) r₀ := by
  intro c hc
  have hε : 0 < c / (2 * (2 * A + 1)) := by positivity
  have hδ : 0 < min (1 / (A + 1)) (c / (2 * (A * (A + 1) + 1))) := by positivity
  filter_upwards [hf _ hε, hg _ hε, hg.lip hg'b, eventually_abs_sub_lt r₀ hδ] with
    r h1 h2 h3 h4 x hx
  have e : f x r * g x r - f x r₀ * g x r₀ - (r - r₀) * (f' x * g x r₀ + f x r₀ * g' x) =
      (f x r - f x r₀ - (r - r₀) * f' x) * g x r +
        f x r₀ * (g x r - g x r₀ - (r - r₀) * g' x) + (r - r₀) * f' x * (g x r - g x r₀) := by
    ring
  rw [e]
  have hΔ1 : |r - r₀| ≤ 1 / (A + 1) := h4.le.trans (min_le_left _ _)
  have hΔ2 : |r - r₀| ≤ c / (2 * (A * (A + 1) + 1)) := h4.le.trans (min_le_right _ _)
  have hg3 := h3 x hx
  have hgr : |g x r| ≤ A + 1 := by
    have h5 : (A + 1) * |r - r₀| ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hΔ1; linarith
    have := abs_sub_abs_le_abs_sub (g x r) (g x r₀)
    linarith [hgb x hx]
  have t1 : |(f x r - f x r₀ - (r - r₀) * f' x) * g x r| ≤
      c / (2 * (2 * A + 1)) * |r - r₀| * (A + 1) := by
    rw [abs_mul]; exact mul_le_mul (h1 x hx) hgr (abs_nonneg _) (by positivity)
  have t2 : |f x r₀ * (g x r - g x r₀ - (r - r₀) * g' x)| ≤
      A * (c / (2 * (2 * A + 1)) * |r - r₀|) := by
    rw [abs_mul]; exact mul_le_mul (hfb x hx) (h2 x hx) (abs_nonneg _) hA
  have t3 : |(r - r₀) * f' x * (g x r - g x r₀)| ≤ |r - r₀| * A * ((A + 1) * |r - r₀|) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hf'b x hx) (abs_nonneg _)) hg3 (abs_nonneg _)
      (by positivity)
  have t4 : |r - r₀| * A * ((A + 1) * |r - r₀|) ≤ c / 2 * |r - r₀| := by
    have h5 : A * (A + 1) * |r - r₀| ≤ c / 2 := by
      have h6 := mul_le_mul_of_nonneg_left hΔ2 (by positivity : 0 ≤ A * (A + 1))
      have h7 : A * (A + 1) * (c / (2 * (A * (A + 1) + 1))) ≤ c / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have e2 : |r - r₀| * A * ((A + 1) * |r - r₀|) = (A * (A + 1) * |r - r₀|) * |r - r₀| := by
      ring
    rw [e2]; exact mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
  have t5 : c / (2 * (2 * A + 1)) * |r - r₀| * (A + 1) + A * (c / (2 * (2 * A + 1)) * |r - r₀|) =
      c / 2 * |r - r₀| := by
    field_simp; ring
  have h8 := abs_add_le ((f x r - f x r₀ - (r - r₀) * f' x) * g x r +
    f x r₀ * (g x r - g x r₀ - (r - r₀) * g' x)) ((r - r₀) * f' x * (g x r - g x r₀))
  have h9 := abs_add_le ((f x r - f x r₀ - (r - r₀) * f' x) * g x r)
    (f x r₀ * (g x r - g x r₀ - (r - r₀) * g' x))
  linarith

/-- Second-order Taylor bound from a Lipschitz derivative on a convex set. -/
lemma taylor_le {φ φ' : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) {K : ℝ} (hK : 0 ≤ K)
    (hφ : ∀ y ∈ I, HasDerivAt φ (φ' y) y)
    (hφ' : ∀ y ∈ I, ∀ z ∈ I, |φ' y - φ' z| ≤ K * |y - z|) {y z : ℝ} (hy : y ∈ I) (hz : z ∈ I) :
    |φ y - φ z - φ' z * (y - z)| ≤ K * (y - z) ^ 2 := by
  have hseg : uIcc z y ⊆ I := by rw [← segment_eq_uIcc]; exact hI.segment_subset hz hy
  have hd : ∀ u ∈ uIcc z y, HasDerivWithinAt (fun u => φ u - φ' z * u) (φ' u - φ' z)
      (uIcc z y) u := by
    intro u hu
    exact ((hφ u (hseg hu)).sub ((hasDerivAt_id' u).const_mul (φ' z))).hasDerivWithinAt.congr_deriv
      (by ring)
  have hb : ∀ u ∈ uIcc z y, ‖φ' u - φ' z‖ ≤ K * |y - z| := by
    intro u hu
    rw [Real.norm_eq_abs]
    refine (hφ' u (hseg hu) z hz).trans (mul_le_mul_of_nonneg_left ?_ hK)
    exact abs_sub_left_of_mem_uIcc hu
  have := (convex_uIcc z y).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb left_mem_uIcc
    right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  have e : φ y - φ' z * y - (φ z - φ' z * z) = φ y - φ z - φ' z * (y - z) := by ring
  rw [e] at this
  calc _ ≤ K * |y - z| * |y - z| := this
    _ = K * (y - z) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Composition with a scalar function whose derivative is Lipschitz on a convex set. -/
lemma comp {φ φ' : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) {K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hφ : ∀ y ∈ I, HasDerivAt φ (φ' y) y)
    (hφ' : ∀ y ∈ I, ∀ z ∈ I, |φ' y - φ' z| ≤ K * |y - z|)
    (hf : UDeriv s f f' r₀) (hfI : ∀ᶠ r in 𝓝 r₀, ∀ x ∈ s, f x r ∈ I)
    (hf'b : ∀ x ∈ s, |f' x| ≤ A) (hφb : ∀ x ∈ s, |φ' (f x r₀)| ≤ A) :
    UDeriv s (fun x r => φ (f x r)) (fun x => φ' (f x r₀) * f' x) r₀ := by
  intro c hc
  have hI0 : ∀ x ∈ s, f x r₀ ∈ I := hfI.self_of_nhds
  have hε : 0 < c / (2 * (A + 1)) := by positivity
  have hδ : 0 < c / (2 * (K * (A + 1) ^ 2 + 1)) := by positivity
  filter_upwards [hf _ hε, hf.lip hf'b, hfI, eventually_abs_sub_lt r₀ hδ] with r h1 h2 h3 h4 x hx
  have e : φ (f x r) - φ (f x r₀) - (r - r₀) * (φ' (f x r₀) * f' x) =
      (φ (f x r) - φ (f x r₀) - φ' (f x r₀) * (f x r - f x r₀)) +
        φ' (f x r₀) * (f x r - f x r₀ - (r - r₀) * f' x) := by ring
  rw [e]
  have t1 := taylor_le hI hK hφ hφ' (h3 x hx) (hI0 x hx)
  have t2 : |φ' (f x r₀) * (f x r - f x r₀ - (r - r₀) * f' x)| ≤
      A * (c / (2 * (A + 1)) * |r - r₀|) := by
    rw [abs_mul]; exact mul_le_mul (hφb x hx) (h1 x hx) (abs_nonneg _) hA
  have t3 : K * (f x r - f x r₀) ^ 2 ≤ K * ((A + 1) * |r - r₀|) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ hK
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h2 x hx) 2
  have t4 : K * ((A + 1) * |r - r₀|) ^ 2 ≤ c / 2 * |r - r₀| := by
    have h5 : K * (A + 1) ^ 2 * |r - r₀| ≤ c / 2 := by
      have h6 := mul_le_mul_of_nonneg_left h4.le (by positivity : 0 ≤ K * (A + 1) ^ 2)
      have h7 : K * (A + 1) ^ 2 * (c / (2 * (K * (A + 1) ^ 2 + 1))) ≤ c / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have e2 : K * ((A + 1) * |r - r₀|) ^ 2 = (K * (A + 1) ^ 2 * |r - r₀|) * |r - r₀| := by
      ring
    rw [e2]; exact mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
  have t5 : A * (c / (2 * (A + 1)) * |r - r₀|) ≤ c / 2 * |r - r₀| := by
    have h5 : A * (c / (2 * (A + 1))) ≤ c / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have e2 : A * (c / (2 * (A + 1)) * |r - r₀|) = A * (c / (2 * (A + 1))) * |r - r₀| := by ring
    rw [e2]; exact mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
  have h8 := abs_add_le (φ (f x r) - φ (f x r₀) - φ' (f x r₀) * (f x r - f x r₀))
    (φ' (f x r₀) * (f x r - f x r₀ - (r - r₀) * f' x))
  linarith

lemma exp_lip {y z M : ℝ} (hy : y ≤ M) (hz : z ≤ M) : |exp y - exp z| ≤ exp M * |y - z| := by
  wlog h : z ≤ y generalizing y z
  · rw [abs_sub_comm, abs_sub_comm y z]; exact this hz hy (le_of_not_ge h)
  have h1 : exp y - exp z = exp y * (1 - exp (-(y - z))) := by
    rw [mul_sub, mul_one, ← exp_add]; ring_nf
  have h2 : 1 - exp (-(y - z)) ≤ y - z := by linarith [add_one_le_exp (-(y - z))]
  have h3 : 0 ≤ 1 - exp (-(y - z)) := by
    have : exp (-(y - z)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)), abs_of_nonneg (by linarith), h1]
  exact mul_le_mul (exp_le_exp.mpr hy) h2 h3 (exp_pos _).le

lemma inv_lip {y z m : ℝ} (hm : 0 < m) (hy : m ≤ y) (hz : m ≤ z) :
    |y⁻¹ - z⁻¹| ≤ (m ^ 2)⁻¹ * |y - z| := by
  have hy0 : 0 < y := hm.trans_le hy
  have hz0 : 0 < z := hm.trans_le hz
  rw [inv_sub_inv hy0.ne' hz0.ne', abs_div, abs_of_pos (mul_pos hy0 hz0), abs_sub_comm z y,
    div_le_iff₀ (mul_pos hy0 hz0)]
  have h1 : m ^ 2 ≤ y * z := by nlinarith
  have h2 : (m ^ 2)⁻¹ * m ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  calc |y - z| = (m ^ 2)⁻¹ * m ^ 2 * |y - z| := by rw [h2, one_mul]
    _ ≤ (m ^ 2)⁻¹ * (y * z) * |y - z| := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
          (abs_nonneg _)
    _ = (m ^ 2)⁻¹ * |y - z| * (y * z) := by ring

/-- Composition with `exp`, for families bounded above. -/
lemma expComp (hf : UDeriv s f f' r₀) {M A : ℝ} (hA : 0 ≤ A)
    (hfM : ∀ᶠ r in 𝓝 r₀, ∀ x ∈ s, f x r ≤ M) (hf'b : ∀ x ∈ s, |f' x| ≤ A) (hM : exp M ≤ A) :
    UDeriv s (fun x r => exp (f x r)) (fun x => exp (f x r₀) * f' x) r₀ :=
  hf.comp (convex_Iic M) (exp_pos M).le hA (fun y _ => hasDerivAt_exp y)
    (fun _ hy _ hz => exp_lip hy hz) hfM hf'b
    (fun x hx => by
      rw [abs_of_pos (exp_pos _)]; exact (exp_le_exp.mpr (hfM.self_of_nhds x hx)).trans hM)

/-- Composition with `log`, for families bounded below by `m > 0`. -/
lemma logComp (hf : UDeriv s f f' r₀) {m A : ℝ} (hm : 0 < m) (hA : 0 ≤ A)
    (hfm : ∀ᶠ r in 𝓝 r₀, ∀ x ∈ s, m ≤ f x r) (hf'b : ∀ x ∈ s, |f' x| ≤ A) (hmA : m⁻¹ ≤ A) :
    UDeriv s (fun x r => log (f x r)) (fun x => (f x r₀)⁻¹ * f' x) r₀ :=
  hf.comp (I := Ici m) (convex_Ici m) (by positivity) hA
    (fun y hy => hasDerivAt_log (hm.trans_le hy).ne') (fun _ hy _ hz => inv_lip hm hy hz) hfm
    hf'b (fun x hx => by
      have h1 : m ≤ f x r₀ := hfm.self_of_nhds x hx
      rw [abs_of_pos (inv_pos.mpr (hm.trans_le h1))]
      exact (inv_anti₀ hm h1).trans hmA)

/-- Integration in a second variable over a variable interval. -/
lemma integral₂ {F : ℝ × ℝ → ℝ → ℝ} {F' : ℝ × ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (h : UDeriv (Icc α β ×ˢ Icc α β) F F' r₀)
    (hc : ∀ᶠ r in 𝓝 r₀, ∀ x ∈ Icc α β, ContinuousOn (fun t => F (t, x) r) (Icc α β))
    (hc' : ∀ x ∈ Icc α β, ContinuousOn (fun t => F' (t, x)) (Icc α β)) :
    UDeriv (Icc α β) (fun x r => ∫ t in α..x, F (t, x) r) (fun x => ∫ t in α..x, F' (t, x))
      r₀ := by
  intro c hc0
  have hL : 0 < β - α + 1 := by linarith
  filter_upwards [h (c / (β - α + 1)) (by positivity), hc] with r h1 h2 x hx
  have hc00 := hc.self_of_nhds x hx
  have hsub : uIcc α x ⊆ Icc α β := by
    rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
  have i1 : IntervalIntegrable (fun t => F (t, x) r) MeasureTheory.volume α x :=
    ((h2 x hx).mono hsub).intervalIntegrable
  have i2 : IntervalIntegrable (fun t => F (t, x) r₀) MeasureTheory.volume α x :=
    (hc00.mono hsub).intervalIntegrable
  have i3 : IntervalIntegrable (fun t => F' (t, x)) MeasureTheory.volume α x :=
    ((hc' x hx).mono hsub).intervalIntegrable
  have e : (∫ t in α..x, F (t, x) r) - (∫ t in α..x, F (t, x) r₀) -
      (r - r₀) * ∫ t in α..x, F' (t, x) =
      ∫ t in α..x, (F (t, x) r - F (t, x) r₀ - (r - r₀) * F' (t, x)) := by
    rw [intervalIntegral.integral_sub (i1.sub i2) (i3.const_mul _),
      intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul]
  rw [e]
  have hb : ∀ t ∈ Set.uIoc α x, ‖F (t, x) r - F (t, x) r₀ - (r - r₀) * F' (t, x)‖ ≤
      c / (β - α + 1) * |r - r₀| := by
    intro t ht
    exact h1 (t, x) ⟨hsub (uIoc_subset_uIcc ht), hx⟩
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs] at h3
  have h4 : |x - α| ≤ β - α + 1 := by
    rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
  calc _ ≤ c / (β - α + 1) * |r - r₀| * |x - α| := h3
    _ ≤ c / (β - α + 1) * |r - r₀| * (β - α + 1) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = c * |r - r₀| := by field_simp

/-- Integration over a variable interval. -/
lemma integral {f : ℝ → ℝ → ℝ} {f' : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (h : UDeriv (Icc α β) f f' r₀) (hc : ∀ᶠ r in 𝓝 r₀, ContinuousOn (fun t => f t r) (Icc α β))
    (hc' : ContinuousOn f' (Icc α β)) :
    UDeriv (Icc α β) (fun x r => ∫ t in α..x, f t r) (fun x => ∫ t in α..x, f' t) r₀ :=
  integral₂ (F := fun p r => f p.1 r) (F' := fun p => f' p.1) hαβ
    (h.comp_index fun _ hp => hp.1) (hc.mono fun _ hr _ _ => hr) fun _ _ => hc'

/-- Along a differentiable curve of parameters, a family with a uniform Fréchet remainder is
uniformly differentiable (after applying a continuous linear functional). -/
lemma of_fderiv_uniform {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {y : ι → V → E} {J : ι → (V →L[ℝ] E)} {v₀ : V}
    {M : ℝ} (hM : 0 ≤ M)
    (hy : ∀ c > 0, ∀ᶠ v in 𝓝 v₀, ∀ x ∈ s, ‖y x v - y x v₀ - J x (v - v₀)‖ ≤ c * ‖v - v₀‖)
    (hJ : ∀ x ∈ s, ‖J x‖ ≤ M) {γ : ℝ → V} {γ' : V} (hγ : HasDerivAt γ γ' r₀)
    (hγ0 : γ r₀ = v₀) (pr : E →L[ℝ] ℝ) :
    UDeriv s (fun x r => pr (y x (γ r))) (fun x => pr (J x γ')) r₀ := by
  intro c hc
  set P := ‖pr‖ + 1 with hP
  have hP0 : 0 < P := by positivity
  have hε₁ : 0 < c / (2 * P * (‖γ'‖ + 1)) := by positivity
  have hε₂ : 0 < min 1 (c / (2 * P * (M + 1))) := by positivity
  have hγt : Tendsto γ (𝓝 r₀) (𝓝 v₀) := by rw [← hγ0]; exact hγ.continuousAt.tendsto
  have hγo := hγ
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hγo
  filter_upwards [hγt.eventually (hy _ hε₁), hγo hε₂] with r h1 h2 x hx
  rw [hγ0]
  simp only [Real.norm_eq_abs] at h2
  have hd : ‖γ r - v₀ - (r - r₀) • γ'‖ ≤ min 1 (c / (2 * P * (M + 1))) * |r - r₀| := by
    rw [← hγ0]; exact h2
  have hγr : ‖γ r - v₀‖ ≤ (‖γ'‖ + 1) * |r - r₀| := by
    have h3 : ‖γ r - v₀‖ ≤ ‖γ r - v₀ - (r - r₀) • γ'‖ + ‖(r - r₀) • γ'‖ := by
      have := norm_add_le (γ r - v₀ - (r - r₀) • γ') ((r - r₀) • γ')
      simpa using this
    rw [norm_smul, Real.norm_eq_abs] at h3
    have h4 : min 1 (c / (2 * P * (M + 1))) * |r - r₀| ≤ |r - r₀| := by
      have := min_le_left 1 (c / (2 * P * (M + 1)))
      nlinarith [abs_nonneg (r - r₀)]
    nlinarith [abs_nonneg (r - r₀), norm_nonneg γ']
  have e : pr (y x (γ r)) - pr (y x v₀) - (r - r₀) * pr (J x γ') =
      pr (y x (γ r) - y x v₀ - J x (γ r - v₀)) + pr (J x (γ r - v₀ - (r - r₀) • γ')) := by
    simp only [map_sub, map_smul, smul_eq_mul]; ring
  rw [e]
  have t1 : |pr (y x (γ r) - y x v₀ - J x (γ r - v₀))| ≤
      P * (c / (2 * P * (‖γ'‖ + 1)) * ((‖γ'‖ + 1) * |r - r₀|)) := by
    rw [← Real.norm_eq_abs]
    refine (pr.le_opNorm _).trans (mul_le_mul (by linarith) ((h1 x hx).trans ?_) (norm_nonneg _)
      hP0.le)
    exact mul_le_mul_of_nonneg_left hγr hε₁.le
  have t2 : |pr (J x (γ r - v₀ - (r - r₀) • γ'))| ≤
      P * (M * (c / (2 * P * (M + 1)) * |r - r₀|)) := by
    rw [← Real.norm_eq_abs]
    refine (pr.le_opNorm _).trans (mul_le_mul (by linarith) ?_ (norm_nonneg _) hP0.le)
    refine ((J x).le_opNorm _).trans (mul_le_mul (hJ x hx) (hd.trans ?_) (norm_nonneg _) hM)
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
  have t3 : P * (c / (2 * P * (‖γ'‖ + 1)) * ((‖γ'‖ + 1) * |r - r₀|)) = c / 2 * |r - r₀| := by
    field_simp
  have t4 : P * (M * (c / (2 * P * (M + 1)) * |r - r₀|)) ≤ c / 2 * |r - r₀| := by
    have h5 : P * (M * (c / (2 * P * (M + 1)))) ≤ c / 2 := by
      rw [show P * (M * (c / (2 * P * (M + 1)))) = M / (M + 1) * (c / 2) by field_simp]
      have : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
    have e2 : P * (M * (c / (2 * P * (M + 1)) * |r - r₀|)) =
        P * (M * (c / (2 * P * (M + 1)))) * |r - r₀| := by ring
    rw [e2]; exact mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
  have h6 := abs_add_le (pr (y x (γ r) - y x v₀ - J x (γ r - v₀)))
    (pr (J x (γ r - v₀ - (r - r₀) • γ')))
  linarith

end UDeriv

namespace UDeriv

variable {ι : Type*} {s : Set ι} {f : ι → ℝ → ℝ} {f' : ι → ℝ} {r₀ : ℝ}

/-- The derivative of a uniformly differentiable family of continuous functions is continuous: it
is a uniform limit of continuous difference quotients. -/
lemma continuousOn [TopologicalSpace ι] (h : UDeriv s f f' r₀)
    (hc : ∀ᶠ r in 𝓝 r₀, ContinuousOn (fun x => f x r) s) : ContinuousOn f' s := by
  have hF : TendstoUniformlyOn (fun r x => (f x r - f x r₀) / (r - r₀)) f' (𝓝[≠] r₀) s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [nhdsWithin_le_nhds (h (ε / 2) (by positivity)), self_mem_nhdsWithin] with
      r hr hne x hx
    have hne' : r - r₀ ≠ 0 := sub_ne_zero.mpr hne
    have h2 : 0 < |r - r₀| := abs_pos.mpr hne'
    rw [Real.dist_eq]
    have e : f' x - (f x r - f x r₀) / (r - r₀) =
        -(f x r - f x r₀ - (r - r₀) * f' x) / (r - r₀) := by field_simp; ring
    rw [e, abs_div, abs_neg, div_lt_iff₀ h2]
    have := hr x hx
    nlinarith
  apply hF.continuousOn
  have hc0 := hc.self_of_nhds
  have hc' : ∀ᶠ r in 𝓝[≠] r₀, ContinuousOn (fun x => (f x r - f x r₀) / (r - r₀)) s := by
    filter_upwards [nhdsWithin_le_nhds hc] with r hr
    exact (hr.sub hc0).div_const _
  exact hc'.frequently

/-- A product `k(r) g(x)` with `k` differentiable and `g` bounded. -/
lemma mul_left {k : ℝ → ℝ} {k' : ℝ} (hk : HasDerivAt k k' r₀) {g : ι → ℝ} {A : ℝ}
    (hg : ∀ x ∈ s, |g x| ≤ A) : UDeriv s (fun x r => k r * g x) (fun x => k' * g x) r₀ := by
  intro c hc
  have hk' := hk
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hk'
  filter_upwards [hk' (c := c / (|A| + 1)) (by positivity)] with r hr x hx
  simp only [Real.norm_eq_abs, smul_eq_mul] at hr
  have e : k r * g x - k r₀ * g x - (r - r₀) * (k' * g x) = (k r - k r₀ - (r - r₀) * k') * g x := by
    ring
  rw [e, abs_mul]
  have h1 : |g x| ≤ |A| + 1 := (hg x hx).trans (by linarith [le_abs_self A])
  calc |k r - k r₀ - (r - r₀) * k'| * |g x| ≤ c / (|A| + 1) * |r - r₀| * (|A| + 1) :=
        mul_le_mul hr h1 (abs_nonneg _) (by positivity)
    _ = c * |r - r₀| := by field_simp

/-- **Differentiating `∫₀^x exp(B(s, x)) ds`** for a uniformly differentiable family `B` on the
unit square that is continuous for parameters near `r₀`. -/
lemma integral_exp₂ {B : ℝ × ℝ → ℝ → ℝ} {DB : ℝ × ℝ → ℝ}
    (h : UDeriv (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) B DB r₀)
    (hc : ∀ᶠ r in 𝓝 r₀, ContinuousOn (fun p => B p r) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    UDeriv (Icc (0 : ℝ) 1) (fun x r => ∫ t in (0 : ℝ)..x, exp (B (t, x) r))
      (fun x => ∫ t in (0 : ℝ)..x, exp (B (t, x) r₀) * DB (t, x)) r₀ := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hDBc : ContinuousOn DB (Icc 0 1 ×ˢ Icc 0 1) := h.continuousOn hc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.self_of_nhds
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hDBc
  have hA' : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |DB p| ≤ |A| :=
    fun p hp => (hA p hp).trans (le_abs_self A)
  set M' := |M| + (|A| + 1) with hM'
  set A' := max |A| (exp M') with hA'def
  have hBup : ∀ᶠ r in 𝓝 r₀, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, B p r ≤ M' := by
    filter_upwards [h.lip hA', eventually_abs_sub_lt r₀ one_pos] with r h1 h2 p hp
    have h3 := h1 p hp
    have h4 : |B p r₀| ≤ |M| := (hM p hp).trans (le_abs_self M)
    have h5 : (|A| + 1) * |r - r₀| ≤ |A| + 1 := by
      have := mul_le_mul_of_nonneg_left h2.le (by positivity : (0 : ℝ) ≤ |A| + 1)
      linarith
    have := abs_sub_abs_le_abs_sub (B p r) (B p r₀)
    linarith [le_abs_self (B p r)]
  have hE := h.expComp (A := A') (le_max_left _ _ |>.trans' (abs_nonneg _)) hBup
    (fun p hp => (hA' p hp).trans (le_max_left _ _)) (le_max_right _ _)
  apply integral₂ zero_le_one hE
  · filter_upwards [hc] with r hr x hx
    exact (hr.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, hx⟩).rexp
  · intro x hx
    exact ((hc.self_of_nhds.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht => ⟨ht, hx⟩).rexp).mul (hDBc.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht => ⟨ht, hx⟩)

end UDeriv

namespace UDeriv

variable {r₀ : ℝ}

/-- Integration over `[x, 1]`. -/
lemma integral_outer {G : ℝ → ℝ → ℝ} {DG : ℝ → ℝ} (h : UDeriv (Icc (0 : ℝ) 1) G DG r₀)
    (hc : ∀ᶠ r in 𝓝 r₀, ContinuousOn (fun σ => G σ r) (Icc 0 1)) :
    UDeriv (Icc (0 : ℝ) 1) (fun x r => ∫ σ in x..1, G σ r) (fun x => ∫ σ in x..1, DG σ) r₀ := by
  have hDG : ContinuousOn DG (Icc 0 1) := h.continuousOn hc
  have h1 := UDeriv.integral zero_le_one h hc hDG
  have h2 := h1.comp_index (σ := fun _ : ℝ => (1 : ℝ)) (t := Icc (0 : ℝ) 1)
    (fun _ _ => ⟨zero_le_one, le_rfl⟩)
  have h3 := h2.sub h1
  refine (h3.congr ?_).congr_deriv ?_
  · filter_upwards [hc] with r hr x hx
    rw [intervalIntegral.integral_interval_sub_left]
    · exact (hr.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    · exact (hr.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable
  · intro x hx
    rw [intervalIntegral.integral_interval_sub_left]
    · exact (hDG.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    · exact (hDG.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable

end UDeriv

/-! ### Scalar implicit functions -/

/-- **Differentiability of a continuous implicit function.** If `G(ω(t), t) = θ(t)` near `t₀`,
`G` is differentiable at `(ω(t₀), t₀)` with `∂_ωG ≠ 0`, `θ` is differentiable at `t₀` and `ω` is
continuous at `t₀`, then `ω'(t₀) = (θ'(t₀) - ∂_tG)/∂_ωG`. -/
theorem hasDerivAt_implicit {G : ℝ × ℝ → ℝ} {G' : ℝ × ℝ →L[ℝ] ℝ} {ω₀ t₀ : ℝ} {ω θ : ℝ → ℝ}
    {θ' : ℝ} (hG : HasFDerivAt G G' (ω₀, t₀)) (hGω : G' (1, 0) ≠ 0)
    (hω : ContinuousAt ω t₀) (hω0 : ω t₀ = ω₀) (hθ : HasDerivAt θ θ' t₀)
    (heq : ∀ᶠ t in 𝓝 t₀, G (ω t, t) = θ t) :
    HasDerivAt ω ((θ' - G' (0, 1)) / G' (1, 0)) t₀ := by
  set A := G' (1, 0) with hA
  set B := G' (0, 1) with hB
  have hA0 : 0 < |A| := abs_pos.mpr hGω
  have hlin : ∀ u v : ℝ, G' (u, v) = u * A + v * B := by
    intro u v
    have : ((u, v) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hG0 : G (ω₀, t₀) = θ t₀ := by rw [← hω0]; exact heq.self_of_nhds
  have hT : Tendsto (fun t => (ω t, t)) (𝓝 t₀) (𝓝 (ω₀, t₀)) := by
    have := (hω.prodMk continuousAt_id).tendsto
    rwa [hω0] at this
  have hGo := hG
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hGo
  have hGo' : ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, |G (ω t, t) - G (ω₀, t₀) - G' (ω t - ω₀, t - t₀)| ≤
      ε * (|ω t - ω₀| + |t - t₀|) := by
    intro ε hε
    have h1 := hG.isLittleO.def hε
    filter_upwards [hT.eventually h1] with t ht
    have e : ((ω t, t) : ℝ × ℝ) - (ω₀, t₀) = (ω t - ω₀, t - t₀) := rfl
    rw [e, Real.norm_eq_abs] at ht
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)
  have hθo : ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, |θ t - θ t₀ - (t - t₀) * θ'| ≤ ε * |t - t₀| := by
    intro ε hε
    have h1 := hθ.isLittleO.def hε
    filter_upwards [h1] with t ht
    simpa [Real.norm_eq_abs, smul_eq_mul] using ht
  -- the a priori Lipschitz bound
  set C₁ := 2 * (|θ' - B| + |A|) / |A| with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hlipω : ∀ᶠ t in 𝓝 t₀, |ω t - ω₀| ≤ C₁ * |t - t₀| := by
    filter_upwards [hGo' (|A| / 4) (by positivity), hθo (|A| / 4) (by positivity), heq] with
      t h1 h2 h3
    rw [hlin, h3, hG0] at h1
    have e : θ t - θ t₀ - ((ω t - ω₀) * A + (t - t₀) * B) =
        (θ t - θ t₀ - (t - t₀) * θ') - ((ω t - ω₀) * A - (t - t₀) * (θ' - B)) := by ring
    rw [e] at h1
    set X := θ t - θ t₀ - (t - t₀) * θ' with hX
    set Y := (ω t - ω₀) * A - (t - t₀) * (θ' - B) with hY
    have h4 : |Y| ≤ |X| + |X - Y| := by
      have := abs_sub_abs_le_abs_sub Y X
      rw [abs_sub_comm Y X] at this; linarith
    have h5 : |ω t - ω₀| * |A| - |t - t₀| * |θ' - B| ≤ |Y| := by
      have := abs_sub_abs_le_abs_sub ((ω t - ω₀) * A) ((t - t₀) * (θ' - B))
      rw [abs_mul, abs_mul] at this; exact this
    have h7 : |ω t - ω₀| * (3 * |A| / 4) ≤ (|θ' - B| + |A|) * |t - t₀| := by
      nlinarith [abs_nonneg (t - t₀), abs_nonneg (ω t - ω₀)]
    rw [hC₁, div_mul_eq_mul_div, le_div_iff₀ hA0]
    nlinarith [abs_nonneg (t - t₀), abs_nonneg (ω t - ω₀), abs_nonneg (θ' - B)]
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hε : 0 < c * |A| / (2 * (C₁ + 2)) := by positivity
  filter_upwards [hGo' _ hε, hθo _ hε, heq, hlipω] with t h1 h2 h3 h4
  rw [hlin, h3, hG0] at h1
  simp only [Real.norm_eq_abs, smul_eq_mul]
  have e : ω t - ω t₀ - (t - t₀) * ((θ' - B) / A) =
      ((θ t - θ t₀ - (t - t₀) * θ') - (θ t - θ t₀ - ((ω t - ω₀) * A + (t - t₀) * B))) / A := by
    rw [hω0]; field_simp; ring
  rw [e, abs_div]
  rw [div_le_iff₀ hA0]
  have h5 := abs_sub (θ t - θ t₀ - (t - t₀) * θ') (θ t - θ t₀ - ((ω t - ω₀) * A + (t - t₀) * B))
  have h6 : c * |A| / (2 * (C₁ + 2)) * |t - t₀| + c * |A| / (2 * (C₁ + 2)) *
      (|ω t - ω₀| + |t - t₀|) ≤ c * |A| / (2 * (C₁ + 2)) * ((C₁ + 2) * |t - t₀|) := by
    have := mul_le_mul_of_nonneg_left h4 hε.le
    nlinarith
  have h7 : c * |A| / (2 * (C₁ + 2)) * ((C₁ + 2) * |t - t₀|) = c * |A| / 2 * |t - t₀| := by
    field_simp
  have h8 : 0 ≤ c * |t - t₀| * |A| := by positivity
  linarith

/-! ### Solutions near a given solution -/

section Near

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial retraction onto the closed ball of radius `R`. -/
noncomputable def radRetr (R : ℝ) (z : E) : E := if ‖z‖ ≤ R then z else (R / ‖z‖) • z

lemma radRetr_of_le {R : ℝ} {z : E} (h : ‖z‖ ≤ R) : radRetr R z = z := if_pos h

lemma norm_radRetr_le {R : ℝ} (hR : 0 ≤ R) (z : E) : ‖radRetr R z‖ ≤ R := by
  unfold radRetr
  split_ifs with h
  · exact h
  · push_neg at h
    have hz : 0 < ‖z‖ := hR.trans_lt h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hz.ne']

lemma norm_radRetr_sub_le {R : ℝ} (hR : 0 ≤ R) (z w : E) :
    ‖radRetr R z - radRetr R w‖ ≤ 2 * ‖z - w‖ := by
  -- one point outside the ball, one inside
  have key : ∀ z w : E, R < ‖z‖ → ‖w‖ ≤ R → ‖(R / ‖z‖) • z - w‖ ≤ 2 * ‖z - w‖ := by
    intro z w hz hw
    have hz0 : 0 < ‖z‖ := hR.trans_lt hz
    have h1 : ‖(R / ‖z‖) • z - z‖ = ‖z‖ - R := by
      have e : (R / ‖z‖) • z - z = (R / ‖z‖ - 1) • z := by rw [sub_smul, one_smul]
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonpos]
      · field_simp; ring
      · rw [sub_nonpos, div_le_one hz0]; exact hz.le
    have h2 := norm_add_le ((R / ‖z‖) • z - z) (z - w)
    rw [show (R / ‖z‖) • z - z + (z - w) = (R / ‖z‖) • z - w by abel, h1] at h2
    have h3 := norm_sub_norm_le z w
    linarith
  unfold radRetr
  split_ifs with hz hw hw
  · linarith [norm_nonneg (z - w)]
  · push_neg at hw
    rw [norm_sub_rev, norm_sub_rev z w]; exact key w z hw hz
  · push_neg at hz; exact key z w hz hw
  · push_neg at hz hw
    have hz0 : 0 < ‖z‖ := hR.trans_lt hz
    have hw0 : 0 < ‖w‖ := hR.trans_lt hw
    have e : (R / ‖z‖) • z - (R / ‖w‖) • w =
        (R / ‖z‖) • (z - w) + (R * (1 / ‖z‖ - 1 / ‖w‖)) • w := by
      rw [smul_sub, mul_sub, sub_smul]
      simp only [div_eq_mul_inv, one_mul, mul_smul]
      abel
    rw [e]
    have h1 := norm_add_le ((R / ‖z‖) • (z - w)) ((R * (1 / ‖z‖ - 1 / ‖w‖)) • w)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      at h1
    have h2 : |R * (1 / ‖z‖ - 1 / ‖w‖)| * ‖w‖ = R / ‖z‖ * |‖w‖ - ‖z‖| := by
      have e2 : 1 / ‖z‖ - 1 / ‖w‖ = (‖w‖ - ‖z‖) / (‖z‖ * ‖w‖) := by field_simp
      rw [abs_mul, abs_of_nonneg hR, e2, abs_div, abs_of_pos (mul_pos hz0 hw0)]
      field_simp
    have h3 : |‖w‖ - ‖z‖| ≤ ‖z - w‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le z w
    have h4 : R / ‖z‖ ≤ 1 := (div_le_one hz0).mpr hz.le
    have h5 : R / ‖z‖ * ‖z - w‖ ≤ ‖z - w‖ := by
      have := mul_le_mul_of_nonneg_right h4 (norm_nonneg (z - w)); linarith
    have h6 : R / ‖z‖ * |‖w‖ - ‖z‖| ≤ ‖z - w‖ := by
      have := mul_le_mul h4 h3 (abs_nonneg _) zero_le_one; linarith
    linarith

lemma continuous_radRetr {R : ℝ} (hR : 0 ≤ R) : Continuous (radRetr (E := E) R) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / 2, by positivity, fun {w} hw => ?_⟩
  rw [dist_eq_norm] at hw ⊢
  have := norm_radRetr_sub_le hR w z
  linarith

variable [FiniteDimensional ℝ E]

/-- **Solutions near a solution.** For a `C¹` field, initial values close to that of a solution on
`[a, b]` have solutions on `[a, b]`, within `K‖z - y₀(a)‖` of it. -/
theorem ode_exists_near {G : ℝ → E → E} {DG : ℝ → E → (E →L[ℝ] E)} {a b : ℝ} (hab : a ≤ b)
    (hGc : Continuous fun p : ℝ × E => G p.1 p.2)
    (hDG : ∀ x z, HasFDerivAt (G x) (DG x z) z) (hDGc : Continuous fun p : ℝ × E => DG p.1 p.2)
    {y₀ : ℝ → E} (hy₀c : ContinuousOn y₀ (Icc a b))
    (hy₀ : ∀ x ∈ Ico a b, HasDerivWithinAt y₀ (G x (y₀ x)) (Ici x) x) :
    ∃ δ > 0, ∃ K ≥ 0, ∀ z ∈ ball (y₀ a) δ, ∃ y : ℝ → E, y a = z ∧
      ContinuousOn y (Icc a b) ∧ (∀ x ∈ Ico a b, HasDerivWithinAt y (G x (y x)) (Ici x) x) ∧
      ∀ x ∈ Icc a b, ‖y x - y₀ x‖ ≤ K * ‖z - y₀ a‖ := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hy₀c
  set R := |M₀| + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  have hy₀R : ∀ x ∈ Icc a b, ‖y₀ x‖ + 1 ≤ R := fun x hx => by
    have := hM₀ x hx; have := le_abs_self M₀; linarith
  have hcpt : IsCompact (Icc a b ×ˢ closedBall (0 : E) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨L₀, hL₀⟩ := hcpt.exists_bound_of_continuousOn hDGc.continuousOn
  obtain ⟨B₀, hB₀⟩ := hcpt.exists_bound_of_continuousOn hGc.continuousOn
  set L := |L₀| with hL
  set B := |B₀| with hB
  have hL0 : 0 ≤ L := abs_nonneg _
  have hB0 : 0 ≤ B := abs_nonneg _
  have hDGb : ∀ x ∈ Icc a b, ∀ z ∈ closedBall (0 : E) R, ‖DG x z‖ ≤ L :=
    fun x hx z hz => (hL₀ (x, z) ⟨hx, hz⟩).trans (le_abs_self _)
  have hGb : ∀ x ∈ Icc a b, ∀ z ∈ closedBall (0 : E) R, ‖G x z‖ ≤ B :=
    fun x hx z hz => (hB₀ (x, z) ⟨hx, hz⟩).trans (le_abs_self _)
  have hGlip : ∀ x ∈ Icc a b, ∀ z ∈ closedBall (0 : E) R, ∀ w ∈ closedBall (0 : E) R,
      ‖G x z - G x w‖ ≤ L * ‖z - w‖ := fun x hx z hz w hw =>
    (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun u _ => (hDG x u).hasFDerivWithinAt) (fun u hu => hDGb x hx u hu) hw hz
  -- the truncated field
  set τ : ℝ → ℝ := fun x => max a (min x b) with hτ
  have hτm : ∀ x, τ x ∈ Icc a b := fun x => ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hτx : ∀ x ∈ Icc a b, τ x = x := fun x hx => by
    simp only [hτ, min_eq_left hx.2, max_eq_right hx.1]
  have hτc : Continuous τ := continuous_const.max (continuous_id.min continuous_const)
  set F : ℝ → E → E := fun x z => G (τ x) (radRetr R z) with hF
  have hRb : ∀ z : E, radRetr R z ∈ closedBall (0 : E) R := fun z => by
    rw [mem_closedBall, dist_zero_right]; exact norm_radRetr_le hR0 z
  have hFlip : ∀ x z w, dist (F x z) (F x w) ≤ (2 * L) * dist z w := by
    intro x z w
    rw [dist_eq_norm, dist_eq_norm]
    refine (hGlip _ (hτm x) _ (hRb z) _ (hRb w)).trans ?_
    have := norm_radRetr_sub_le hR0 z w
    nlinarith
  have hLF : LipField F (2 * L) B := by
    refine ⟨fun z => ?_, by positivity, hB0, hFlip, fun x z => ?_⟩
    · exact hGc.comp (hτc.prodMk continuous_const)
    · have := hGb _ (hτm x) _ (hRb z)
      have : 0 ≤ 2 * L * ‖z‖ := by positivity
      linarith
  set K := exp (2 * L * (b - a)) with hK
  have hK1 : 1 ≤ K := one_le_exp (by have := sub_nonneg.mpr hab; positivity)
  refine ⟨1 / K, by positivity, K, by linarith, fun z hz => ?_⟩
  obtain ⟨α, hα0, hα⟩ := hLF.exists_global a z
  -- the base solution solves the truncated field
  have hy₀F : ∀ x ∈ Ico a b, HasDerivWithinAt y₀ (F x (y₀ x)) (Ici x) x := by
    intro x hx
    have hx' : x ∈ Icc a b := Ico_subset_Icc_self hx
    have e : F x (y₀ x) = G x (y₀ x) := by
      simp only [hF, hτx x hx']
      rw [radRetr_of_le (by linarith [hy₀R x hx', norm_nonneg (y₀ x)])]
    rw [e]; exact hy₀ x hx
  have hlipF : ∀ x, LipschitzWith (Real.toNNReal (2 * L)) (F x) := fun x =>
    LipschitzWith.of_dist_le_mul fun z w => by
      rw [Real.coe_toNNReal _ (by positivity)]; exact hFlip x z w
  have hgron := dist_le_of_trajectories_ODE hlipF
    (fun x _ => (hα x).continuousAt.continuousWithinAt)
    (fun x _ => (hα x).hasDerivWithinAt) hy₀c hy₀F (le_refl (dist (α a) (y₀ a)))
  have hclose : ∀ x ∈ Icc a b, ‖α x - y₀ x‖ ≤ K * ‖z - y₀ a‖ := by
    intro x hx
    have h1 := hgron x hx
    rw [dist_eq_norm, dist_eq_norm, hα0, Real.coe_toNNReal _ (by positivity)] at h1
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by linarith [hx.2]) (by positivity))) (norm_nonneg _)
  have hzK : K * ‖z - y₀ a‖ < 1 := by
    rw [mem_ball, dist_eq_norm] at hz
    calc K * ‖z - y₀ a‖ < K * (1 / K) := mul_lt_mul_of_pos_left hz (by positivity)
      _ = 1 := by field_simp
  refine ⟨α, hα0, fun x _ => (hα x).continuousAt.continuousWithinAt, fun x hx => ?_, hclose⟩
  have hx' : x ∈ Icc a b := Ico_subset_Icc_self hx
  have hαR : ‖α x‖ ≤ R := by
    have h1 := hclose x hx'
    have h2 := norm_sub_norm_le (α x) (y₀ x)
    linarith [hy₀R x hx']
  have e : F x (α x) = G x (α x) := by simp only [hF, hτx x hx', radRetr_of_le hαR]
  rw [← e]
  exact (hα x).hasDerivWithinAt

/-- A family of solutions near a given one, indexed by a parameter `r` entering through the initial
value; at `r₀` it is the given solution. -/
theorem ode_family_near {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : ℝ → E → E} {DG : ℝ → E → (E →L[ℝ] E)} {a b : ℝ} (hab : a ≤ b)
    (hGc : Continuous fun p : ℝ × E => G p.1 p.2)
    (hDG : ∀ x z, HasFDerivAt (G x) (DG x z) z) (hDGc : Continuous fun p : ℝ × E => DG p.1 p.2)
    {y₀ : ℝ → E} (hy₀c : ContinuousOn y₀ (Icc a b))
    (hy₀ : ∀ x ∈ Ico a b, HasDerivWithinAt y₀ (G x (y₀ x)) (Ici x) x)
    {y0 : V → E} {r₀ : V} (hy0c : ContinuousAt y0 r₀) (hy0r : y0 r₀ = y₀ a) :
    ∃ ρ > 0, ∃ K ≥ 0, ∃ y : ℝ → V → E, ∀ r ∈ ball r₀ ρ, y a r = y0 r ∧
      ContinuousOn (fun x => y x r) (Icc a b) ∧
      (∀ x ∈ Ico a b, HasDerivWithinAt (fun x => y x r) (G x (y x r)) (Ici x) x) ∧
      ∀ x ∈ Icc a b, ‖y x r - y₀ x‖ ≤ K * ‖y0 r - y₀ a‖ := by
  obtain ⟨δ, hδ, K, hK, hnear⟩ := ode_exists_near hab hGc hDG hDGc hy₀c hy₀
  obtain ⟨ρ, hρ, hρδ⟩ := Metric.continuousAt_iff.mp hy0c δ hδ
  have hmem : ∀ r ∈ ball r₀ ρ, y0 r ∈ ball (y₀ a) δ := fun r hr => by
    rw [mem_ball, ← hy0r]; exact hρδ hr
  classical
  let y : ℝ → V → E := fun x r =>
    if h : r ∈ ball r₀ ρ then Classical.choose (hnear (y0 r) (hmem r h)) x else 0
  refine ⟨ρ, hρ, K, hK, y, fun r hr => ?_⟩
  have hspec := Classical.choose_spec (hnear (y0 r) (hmem r hr))
  have e : ∀ x, y x r = Classical.choose (hnear (y0 r) (hmem r hr)) x := fun x => by
    simp only [y]; rw [dif_pos hr]
  simp only [e]
  exact hspec

end Near

/-! ### Two-sided derivatives, extension to the right, reflection -/

section Tools

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A continuous function with a continuous right derivative on `[a, b)` has a two-sided
derivative at interior points. -/
theorem hasDerivAt_of_hasDerivWithinAt_Ici {f f' : ℝ → E} {a b x : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ y ∈ Ico a b, HasDerivWithinAt f (f' y) (Ici y) y)
    (hc : ContinuousOn f' (Icc a b)) (hx : x ∈ Ioo a b) : HasDerivAt f (f' x) x := by
  have hrep : ∀ y ∈ Icc a b, f y = f a + ∫ s in a..y, f' s := by
    intro y hy
    have hsub : Icc a y ⊆ Icc a b := Icc_subset_Icc le_rfl hy.2
    have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hy.1 (hf.mono hsub)
      (fun s hs => (hf' s ⟨hs.1.le, hs.2.trans_le hy.2⟩).mono Ioi_subset_Ici_self)
      ((hc.mono (by rw [uIcc_of_le hy.1]; exact hsub)).intervalIntegrable)
    rw [this]; abel
  have hev : f =ᶠ[𝓝 x] fun y => f a + ∫ s in a..y, f' s := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hrep y (Ioo_subset_Icc_self hy)
  have hd : HasDerivAt (fun y => ∫ s in a..y, f' s) (f' x) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((hc.mono (by rw [uIcc_of_le hx.1.le]; exact Icc_subset_Icc le_rfl hx.2.le)).intervalIntegrable)
      ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hc.continuousAt (Icc_mem_nhds hx.1 hx.2))
  exact (hd.const_add (f a)).congr_of_eventuallyEq hev

/-- **Reflection.** If `G(-x, Rz) = -R G(x, z)` for a linear `R` and `y` solves `y' = G(x, y)`
on `[0, X]` with `R y(0) = y(0)`, the reflected solution solves the equation on `(-X, X)`. -/
theorem hasDerivAt_reflect {G : ℝ → E → E} {R : E →L[ℝ] E}
    (hR : ∀ x z, G (-x) (R z) = -R (G x z)) {y : ℝ → E} {X : ℝ}
    (hyc : ContinuousOn y (Icc 0 X)) (hy : ∀ x ∈ Ico 0 X, HasDerivWithinAt y (G x (y x)) (Ici x) x)
    (hGc : ContinuousOn (fun x => G x (y x)) (Icc 0 X)) (hy0 : R (y 0) = y 0) {x : ℝ}
    (hx : x ∈ Ioo (-X) X) :
    HasDerivAt (fun x => if 0 ≤ x then y x else R (y (-x)))
      (G x (if 0 ≤ x then y x else R (y (-x)))) x := by
  have hX : 0 < X := by linarith [hx.1, hx.2]
  have hint : ∀ z ∈ Ioo 0 X, HasDerivAt y (G z (y z)) z := fun z hz =>
    hasDerivAt_of_hasDerivWithinAt_Ici hyc hy hGc hz
  rcases lt_trichotomy x 0 with hlt | heq | hgt
  · -- the reflected branch
    have h0 : HasDerivAt y (G (-x) (y (-x))) (-x) := hint (-x) ⟨by linarith, by linarith [hx.1]⟩
    have h1 : HasDerivAt (fun x => y (-x)) ((-1 : ℝ) • G (-x) (y (-x))) x :=
      h0.scomp x (hasDerivAt_neg x)
    have h2 : HasDerivAt (fun x => R (y (-x))) (R ((-1 : ℝ) • G (-x) (y (-x)))) x :=
      R.hasFDerivAt.comp_hasDerivAt x h1
    have hRx := hR (-x) (y (-x))
    rw [neg_neg] at hRx
    have h3 : HasDerivAt (fun x => R (y (-x))) (G x (R (y (-x)))) x := by
      refine h2.congr_deriv ?_
      rw [hRx, map_smul, neg_one_smul]
    have hev : (fun x => if 0 ≤ x then y x else R (y (-x))) =ᶠ[𝓝 x] fun x => R (y (-x)) := by
      filter_upwards [Iio_mem_nhds hlt] with z hz
      exact if_neg (not_le.mpr hz)
    rw [if_neg (not_le.mpr hlt)]
    exact h3.congr_of_eventuallyEq hev
  · subst heq
    rw [if_pos le_rfl]
    have hr : HasDerivWithinAt (fun x => if 0 ≤ x then y x else R (y (-x))) (G 0 (y 0))
        (Ici 0) 0 := by
      refine (hy 0 ⟨le_rfl, hX⟩).congr (fun z hz => if_pos hz) (if_pos le_rfl)
    have hl : HasDerivWithinAt (fun x => if 0 ≤ x then y x else R (y (-x))) (G 0 (y 0))
        (Iic 0) 0 := by
      have hy0' : HasDerivWithinAt y (G 0 (y 0)) (Ici 0) (-0) := by
        rw [neg_zero]; exact hy 0 ⟨le_rfl, hX⟩
      have h1 : HasDerivWithinAt (fun x => y (-x)) ((-1 : ℝ) • G 0 (y 0)) (Iic 0) 0 :=
        hy0'.scomp (0 : ℝ) (hasDerivAt_neg 0).hasDerivWithinAt
          (fun z hz => by simp only [mem_Ici, mem_Iic] at hz ⊢; linarith)
      have h2 : HasDerivWithinAt (fun x => R (y (-x))) (R ((-1 : ℝ) • G 0 (y 0))) (Iic 0) 0 :=
        R.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) h1
      have hR0 := hR 0 (y 0)
      rw [neg_zero, hy0] at hR0
      have h3 : HasDerivWithinAt (fun x => R (y (-x))) (G 0 (y 0)) (Iic 0) 0 := by
        refine h2.congr_deriv ?_
        rw [map_smul, neg_one_smul]
        exact hR0.symm
      refine h3.congr (fun z hz => ?_) ?_
      · by_cases hz0 : 0 ≤ z
        · have hz' : z = 0 := le_antisymm (mem_Iic.mp hz) hz0
          rw [if_pos hz0, hz', neg_zero, hy0]
        · exact if_neg hz0
      · rw [if_pos le_rfl, neg_zero, hy0]
    have := hl.union hr
    rw [Iic_union_Ici] at this
    exact hasDerivWithinAt_univ.mp this
  · have hev : (fun x => if 0 ≤ x then y x else R (y (-x))) =ᶠ[𝓝 x] y := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      exact if_pos (le_of_lt (mem_Ioi.mp hz))
    rw [if_pos hgt.le]
    exact (hint x ⟨hgt, hx.2⟩).congr_of_eventuallyEq hev

end Tools

section Extend

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Extension to the right.** A solution of a `C¹` field on `[a, b]` extends to `[a, b + δ]`. -/
theorem ode_extend_right {G : ℝ → E → E} {DG : ℝ → E → (E →L[ℝ] E)} {a b : ℝ} (hab : a ≤ b)
    (hGc : Continuous fun p : ℝ × E => G p.1 p.2)
    (hDG : ∀ x z, HasFDerivAt (G x) (DG x z) z) (hDGc : Continuous fun p : ℝ × E => DG p.1 p.2)
    {y₀ : ℝ → E} (hy₀c : ContinuousOn y₀ (Icc a b))
    (hy₀ : ∀ x ∈ Ico a b, HasDerivWithinAt y₀ (G x (y₀ x)) (Ici x) x) :
    ∃ δ > 0, ∃ y : ℝ → E, (∀ x ∈ Icc a b, y x = y₀ x) ∧ ContinuousOn y (Icc a (b + δ)) ∧
      ∀ x ∈ Ico a (b + δ), HasDerivWithinAt y (G x (y x)) (Ici x) x := by
  set R := ‖y₀ b‖ + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  have hcpt : IsCompact (Icc b (b + 1) ×ˢ closedBall (0 : E) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨L₀, hL₀⟩ := hcpt.exists_bound_of_continuousOn hDGc.continuousOn
  obtain ⟨B₀, hB₀⟩ := hcpt.exists_bound_of_continuousOn hGc.continuousOn
  set L := |L₀|
  set B := |B₀|
  have hL0 : 0 ≤ L := abs_nonneg _
  have hB0 : 0 ≤ B := abs_nonneg _
  have hGlip : ∀ x ∈ Icc b (b + 1), ∀ z ∈ closedBall (0 : E) R, ∀ w ∈ closedBall (0 : E) R,
      ‖G x z - G x w‖ ≤ L * ‖z - w‖ := fun x hx z hz w hw =>
    (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun u _ => (hDG x u).hasFDerivWithinAt)
      (fun u hu => (hL₀ (x, u) ⟨hx, hu⟩).trans (le_abs_self _)) hw hz
  set τ : ℝ → ℝ := fun x => max b (min x (b + 1)) with hτ
  have hτm : ∀ x, τ x ∈ Icc b (b + 1) := fun x =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hτc : Continuous τ := continuous_const.max (continuous_id.min continuous_const)
  set F : ℝ → E → E := fun x z => G (τ x) (radRetr R z) with hF
  have hRb : ∀ z : E, radRetr R z ∈ closedBall (0 : E) R := fun z => by
    rw [mem_closedBall, dist_zero_right]; exact norm_radRetr_le hR0 z
  have hFlip : ∀ x z w, dist (F x z) (F x w) ≤ (2 * L) * dist z w := by
    intro x z w
    rw [dist_eq_norm, dist_eq_norm]
    refine (hGlip _ (hτm x) _ (hRb z) _ (hRb w)).trans ?_
    have := norm_radRetr_sub_le hR0 z w
    nlinarith
  have hLF : LipField F (2 * L) B := by
    refine ⟨fun z => ?_, by positivity, hB0, hFlip, fun x z => ?_⟩
    · exact hGc.comp (hτc.prodMk continuous_const)
    · have := (hB₀ (τ x, radRetr R z) ⟨hτm x, hRb z⟩).trans (le_abs_self _)
      have : 0 ≤ 2 * L * ‖z‖ := by positivity
      linarith
  obtain ⟨α, hα0, hα⟩ := hLF.exists_global b (y₀ b)
  -- `α` stays in the ball for a while
  obtain ⟨δ₁, hδ₁, hδ₁α⟩ := Metric.continuousAt_iff.mp (hα b).continuousAt 1 one_pos
  set δ := min (δ₁ / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hαR : ∀ x ∈ Icc b (b + δ), ‖α x‖ ≤ R ∧ τ x = x := by
    intro x hx
    have h1 : dist x b < δ₁ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
      have := min_le_left (δ₁ / 2) (1 / 2); linarith [hx.2]
    have h2 := hδ₁α h1
    rw [dist_eq_norm, hα0] at h2
    have h3 := norm_sub_norm_le (α x) (y₀ b)
    refine ⟨by linarith, ?_⟩
    have : x ≤ b + 1 := by have := min_le_right (δ₁ / 2) (1 / 2); linarith [hx.2]
    simp only [hτ, min_eq_left this, max_eq_right hx.1]
  set y : ℝ → E := fun x => if x ≤ b then y₀ x else α x with hy
  refine ⟨δ, hδ0, y, fun x hx => by simp only [hy, if_pos hx.2], ?_, ?_⟩
  · have h1 : ContinuousOn y (Icc a b) :=
      hy₀c.congr fun x hx => by simp only [hy, if_pos hx.2]
    have hαc : ContinuousOn α (Icc b (b + δ)) := fun x _ => (hα x).continuousAt.continuousWithinAt
    have h2 : ContinuousOn y (Icc b (b + δ)) := by
      refine hαc.congr fun x hx => ?_
      by_cases hxb : x ≤ b
      · have : x = b := le_antisymm hxb hx.1
        rw [this]; simp only [hy, le_refl, if_true, hα0]
      · simp only [hy, if_neg hxb]
    have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc hab (by linarith)] at this
  · intro x hx
    rcases lt_or_ge x b with hxb | hxb
    · have h1 := hy₀ x ⟨hx.1, hxb⟩
      have e : y x = y₀ x := by simp only [hy, if_pos hxb.le]
      rw [e]
      refine h1.congr_of_eventuallyEq ?_ e
      filter_upwards [inter_mem_nhdsWithin (Ici x) (Iio_mem_nhds hxb)] with z hz
      have hz2 : z < b := hz.2
      simp only [hy, if_pos hz2.le]
    · have hxδ : x ∈ Icc b (b + δ) := ⟨hxb, hx.2.le⟩
      obtain ⟨hαx, hτx⟩ := hαR x hxδ
      have e : y x = α x := by
        by_cases h : x ≤ b
        · have : x = b := le_antisymm h hxb
          subst this; simp only [hy, le_refl, if_true, hα0]
        · simp only [hy, if_neg h]
      have hFx : F x (α x) = G x (α x) := by simp only [hF, hτx, radRetr_of_le hαx]
      rw [e, ← hFx]
      refine (hα x).hasDerivWithinAt.congr_of_eventuallyEq ?_ e
      filter_upwards [self_mem_nhdsWithin] with z hz
      by_cases h : z ≤ b
      · have : z = b := le_antisymm h (hxb.trans hz)
        subst this; simp only [hy, le_refl, if_true, hα0]
      · simp only [hy, if_neg h]

end Extend

end ThermoBlowup
