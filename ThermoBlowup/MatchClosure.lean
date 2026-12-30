/-
# Closure of the five matching equations (Lemma `matchv3:closure`)

The paper's matching step is a finite-dimensional problem, conditional on regional solution maps
with explicit estimates. In the scaled variables `y = (λ, s, η_z, a, θ/Z)` the cold data are
`f^po = e^Λ h e^{ℓ₁}`, `u^po = (1 + ℓ₂)/h`, `p^po = 1 + ℓ₃` (`h = η_z + Z`), the middle data are
`f^zo = f₀ + e₁`, `-f^zo_η = λ(1 + e₂)`, `d(-Z) = 2 log λ + d_e` (`f₀ = c₀ + λ(Z + s)`), and the
centroid is `G₅ = λ(s - c₀) + c₀ + R₅`. The exact matching functions are
`G₁ = log(f^zo u^zo/(f^po u^po))`, `G₂ = log(u^zo/u^po)`, `G₃ = θ - w^zo`, `G₄ = p^zo - p^po`,
`G₅`, and the scaled output is `G̃ = (G₄, G₅, ZG₂, G₁, G₃/Z)`.

`matching_closure` proves, under explicit versions of the paper's hypotheses
(`MatchHyp`), that `G̃` has exactly one zero in the box, the estimates `matchv3:parameters`
(`|λ - 1| + |a - a_c| ≤ 40Cε`, `|s| + |η_z - c₀| + |θ - θ_c| ≤ 30CεZ`), and the global
injectivity `matchv3:global-injective` (`|y - ŷ| ≤ 10|G̃(y) - G̃(ŷ)|`, sup norms). At interior
points, any derivative `L` of `G̃` satisfies `‖v‖ ≤ 10‖Lv‖`, so the Jacobian has a uniformly
bounded inverse.

The proof follows the paper: the exact differences `G̃ - G̃₀` from the explicit leading map
`G̃₀`, a contraction `y ↦ y - B⁻¹G̃(y)` with the fixed lower-triangular matrix `B` near
`y_c = (1, 0, c₀, a_c, θ_c/Z)`, and forward substitution for injectivity. The regional
`C¹` hypothesis enters through the Lipschitz bounds it implies on the (convex) box
(`lipschitz_of_fderiv_le`).
-/
import ThermoBlowup.ZoneTransfer

open Real Set Filter Topology Metric

namespace ThermoBlowup

/-- Points `y = (λ, s, η_z, a, ϑ)` of the scaled parameter space (`ϑ = θ/Z`). -/
abbrev V5 := ℝ × ℝ × ℝ × ℝ × ℝ

lemma dist5_le {v w : V5} {M : ℝ} (h1 : |v.1 - w.1| ≤ M) (h2 : |v.2.1 - w.2.1| ≤ M)
    (h3 : |v.2.2.1 - w.2.2.1| ≤ M) (h4 : |v.2.2.2.1 - w.2.2.2.1| ≤ M)
    (h5 : |v.2.2.2.2 - w.2.2.2.2| ≤ M) : dist v w ≤ M := by
  simp only [Prod.dist_eq, Real.dist_eq]
  exact max_le h1 (max_le h2 (max_le h3 (max_le h4 h5)))

lemma le_dist5 (v w : V5) :
    |v.1 - w.1| ≤ dist v w ∧ |v.2.1 - w.2.1| ≤ dist v w ∧ |v.2.2.1 - w.2.2.1| ≤ dist v w ∧
      |v.2.2.2.1 - w.2.2.2.1| ≤ dist v w ∧ |v.2.2.2.2 - w.2.2.2.2| ≤ dist v w := by
  simp only [Prod.dist_eq, Real.dist_eq]
  refine ⟨le_max_left _ _, ?_, ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  · exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)

/-! ### Logarithms -/

/-- `(y - x)/y ≤ log y - log x ≤ (y - x)/x`. -/
lemma log_sub_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y - x) / y ≤ log y - log x ∧ log y - log x ≤ (y - x) / x := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at h1
  rw [Real.log_div hy.ne' hx.ne'] at h2
  constructor
  · have : (y - x) / y = 1 - x / y := by field_simp
    linarith
  · have : (y - x) / x = y / x - 1 := by field_simp
    linarith

/-- `|Z(log y - log x) - (y - x)| ≤ κ|y - x|` when `|Z/x - 1|, |Z/y - 1| ≤ κ`. -/
lemma abs_mul_log_sub_sub_le {Z x y κ : ℝ} (hZ : 0 ≤ Z) (hx : 0 < x) (hy : 0 < y)
    (hκx : |Z / x - 1| ≤ κ) (hκy : |Z / y - 1| ≤ κ) :
    |Z * (log y - log x) - (y - x)| ≤ κ * |y - x| := by
  obtain ⟨h1, h2⟩ := log_sub_bounds hx hy
  have hx' := abs_le.mp hκx
  have hy' := abs_le.mp hκy
  have a1 : Z * ((y - x) / y) ≤ Z * (log y - log x) := mul_le_mul_of_nonneg_left h1 hZ
  have a2 : Z * (log y - log x) ≤ Z * ((y - x) / x) := mul_le_mul_of_nonneg_left h2 hZ
  have e1 : Z * ((y - x) / y) = (y - x) * (Z / y - 1) + (y - x) := by field_simp; ring
  have e2 : Z * ((y - x) / x) = (y - x) * (Z / x - 1) + (y - x) := by field_simp; ring
  rcases le_total x y with hxy | hxy
  · have hd : 0 ≤ y - x := by linarith
    have b1 : (y - x) * (-κ) ≤ (y - x) * (Z / y - 1) := mul_le_mul_of_nonneg_left hy'.1 hd
    have b2 : (y - x) * (Z / x - 1) ≤ (y - x) * κ := mul_le_mul_of_nonneg_left hx'.2 hd
    rw [abs_of_nonneg hd, abs_le]
    constructor <;> nlinarith
  · have hd : y - x ≤ 0 := by linarith
    have b1 : (y - x) * κ ≤ (y - x) * (Z / y - 1) := mul_le_mul_of_nonpos_left hy'.2 hd
    have b2 : (y - x) * (Z / x - 1) ≤ (y - x) * (-κ) := mul_le_mul_of_nonpos_left hx'.1 hd
    rw [abs_of_nonpos hd, abs_le]
    constructor <;> nlinarith

/-- `|log y - log x| ≤ |y - x|/m` for `x, y ≥ m > 0`. -/
lemma abs_log_sub_le {x y m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |log y - log x| ≤ |y - x| / m := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  obtain ⟨h1, h2⟩ := log_sub_bounds hx0 hy0
  have u1 : (y - x) / x ≤ |y - x| / m :=
    (div_le_div_of_nonneg_right (le_abs_self _) hx0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hm hx)
  have u2 : -(|y - x| / m) ≤ (y - x) / y := by
    have h3 : -|y - x| / y ≤ (y - x) / y := div_le_div_of_nonneg_right (neg_abs_le _) hy0.le
    have h4 : |y - x| / y ≤ |y - x| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hy
    rw [neg_div] at h3
    linarith
  rw [abs_le]; constructor <;> linarith

/-- `|log(1 + x) - log(1 + x')| ≤ 2|x - x'|` for `x, x' ≥ -1/2`. -/
lemma abs_log_one_add_sub_le {x x' : ℝ} (hx : -(1 / 2) ≤ x) (hx' : -(1 / 2) ≤ x') :
    |log (1 + x) - log (1 + x')| ≤ 2 * |x - x'| := by
  have h := abs_log_sub_le (m := 1 / 2) (by norm_num) (x := 1 + x') (y := 1 + x)
    (by linarith) (by linarith)
  rw [show 1 + x - (1 + x') = x - x' by ring] at h
  calc |log (1 + x) - log (1 + x')| ≤ |x - x'| / (1 / 2) := h
    _ = 2 * |x - x'| := by ring

/-- `|log(1 + x)| ≤ 2|x|` for `x ≥ -1/2`. -/
lemma abs_log_one_add_le {x : ℝ} (hx : -(1 / 2) ≤ x) : |log (1 + x)| ≤ 2 * |x| := by
  have := abs_log_one_add_sub_le hx (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  simpa using this

/-- Lipschitz bound from a derivative bound on an interval. -/
lemma abs_sub_le_of_deriv_Icc {φ φ' : ℝ → ℝ} {lo hi K x y : ℝ}
    (hφ : ∀ t ∈ Icc lo hi, HasDerivAt φ (φ' t) t) (hb : ∀ t ∈ Icc lo hi, |φ' t| ≤ K)
    (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo hi) : |φ y - φ x| ≤ K * |y - x| := by
  rcases le_total x y with hxy | hxy
  · have hsub : Icc x y ⊆ Icc lo hi := Icc_subset_Icc hx.1 hy.2
    have h := abs_sub_le_of_hasDerivAt hxy (fun t ht => hφ t (hsub ht)) (fun t ht => hb t (hsub ht))
    rwa [abs_of_nonneg (by linarith : 0 ≤ y - x)]
  · have hsub : Icc y x ⊆ Icc lo hi := Icc_subset_Icc hy.1 hx.2
    have h := abs_sub_le_of_hasDerivAt hxy (fun t ht => hφ t (hsub ht)) (fun t ht => hb t (hsub ht))
    rw [abs_sub_comm, abs_of_nonpos (by linarith : y - x ≤ 0)]
    rw [show -(y - x) = x - y by ring]
    exact h

/-! ### The data -/

/-- The inputs of Lemma `matchv3:closure`: the cut `Z`, the constants, the cold flux `Λ(a, η_z)`
with its partial derivatives, `w_*(a)`, and the eight regional data
`ℓ₁, ℓ₂, ℓ₃, e₁, e₂, d_e, d_η(-Z), R₅` as functions of the scaled parameters. -/
structure MatchInputs where
  Z : ℝ
  c₀ : ℝ
  ac : ℝ
  ε : ℝ
  C : ℝ
  Cw : ℝ
  δa : ℝ
  δη : ℝ
  Λ : ℝ → ℝ → ℝ
  Λa : ℝ → ℝ → ℝ
  Λη : ℝ → ℝ → ℝ
  ws : ℝ → ℝ
  ws' : ℝ → ℝ
  l1 : V5 → ℝ
  l2 : V5 → ℝ
  l3 : V5 → ℝ
  e1 : V5 → ℝ
  e2 : V5 → ℝ
  de : V5 → ℝ
  dEta : V5 → ℝ
  R5 : V5 → ℝ

namespace MatchInputs

variable (M : MatchInputs)

/-- `θ_c = w_*(a_c) - c₀ - Z`. -/
noncomputable def thc : ℝ := M.ws M.ac - M.c₀ - M.Z

/-- The matching box `|λ - 1| ≤ 1/10`, `|s| ≤ 1`, `|η_z - c₀| ≤ 1`, `|a - a_c| ≤ 1`,
`|θ - θ_c| ≤ 1`, in the scaled variables (`θ = Zϑ`). -/
def box : Set V5 :=
  {y | |y.1 - 1| ≤ 1 / 10 ∧ |y.2.1| ≤ 1 ∧ |y.2.2.1 - M.c₀| ≤ 1 ∧ |y.2.2.2.1 - M.ac| ≤ 1 ∧
    |y.2.2.2.2 - M.thc / M.Z| ≤ 1 / M.Z}

/-- The base point `y_c = (1, 0, c₀, a_c, θ_c/Z)`. -/
noncomputable def yc : V5 := (1, 0, M.c₀, M.ac, M.thc / M.Z)

/-- `h = η_z + Z`. -/
def hh (y : V5) : ℝ := y.2.2.1 + M.Z

/-- `f₀ = c₀ + λ(Z + s)`. -/
def f0 (y : V5) : ℝ := M.c₀ + y.1 * (M.Z + y.2.1)

/-- `m = c₀/λ + Z + s`, so that `f₀ = λm`. -/
noncomputable def mm (y : V5) : ℝ := M.c₀ / y.1 + M.Z + y.2.1

/-- Cold data: `f^po = e^Λ h e^{ℓ₁}`, `u^po = (1 + ℓ₂)/h`, `p^po = 1 + ℓ₃`. -/
noncomputable def fpo (y : V5) : ℝ := exp (M.Λ y.2.2.2.1 y.2.2.1) * M.hh y * exp (M.l1 y)
noncomputable def upo (y : V5) : ℝ := (1 + M.l2 y) / M.hh y
def ppo (y : V5) : ℝ := 1 + M.l3 y

/-- Middle data: `f^zo = f₀ + e₁`, `f^zo_η = -λ(1 + e₂)`, `u^zo = -f^zo_η/f^zo`,
`d(-Z) = 2 log λ + d_e`, `p^zo = -f^zo_η + d_η(-Z)`, `w^zo = w_* - f^zo + d(-Z)`. -/
def fzo (y : V5) : ℝ := M.f0 y + M.e1 y
def fzoEta (y : V5) : ℝ := -(y.1 * (1 + M.e2 y))
noncomputable def uzo (y : V5) : ℝ := -M.fzoEta y / M.fzo y
noncomputable def dEdge (y : V5) : ℝ := 2 * log y.1 + M.de y
def pzo (y : V5) : ℝ := -M.fzoEta y + M.dEta y
noncomputable def wzo (y : V5) : ℝ := M.ws y.2.2.2.1 - M.fzo y + M.dEdge y

/-- The exact matching functions. -/
noncomputable def G1 (y : V5) : ℝ := log (M.fzo y * M.uzo y / (M.fpo y * M.upo y))
noncomputable def G2 (y : V5) : ℝ := log (M.uzo y / M.upo y)
noncomputable def G3 (y : V5) : ℝ := M.Z * y.2.2.2.2 - M.wzo y
def G4 (y : V5) : ℝ := M.pzo y - M.ppo y
def G5 (y : V5) : ℝ := y.1 * (y.2.1 - M.c₀) + M.c₀ + M.R5 y

/-- The scaled output `G̃ = (G₄, G₅, ZG₂, G₁, G₃/Z)`. -/
noncomputable def Gt (y : V5) : V5 := (M.G4 y, M.G5 y, M.Z * M.G2 y, M.G1 y, M.G3 y / M.Z)

/-- The error terms `G̃ - G̃₀`. -/
def E1 (y : V5) : ℝ := y.1 * M.e2 y + M.dEta y - M.l3 y
def E2 (y : V5) : ℝ := M.R5 y
noncomputable def E3 (y : V5) : ℝ :=
  M.Z * (-log (1 + M.e1 y / M.f0 y) + log (1 + M.e2 y) - log (1 + M.l2 y))
noncomputable def E4 (y : V5) : ℝ := log (1 + M.e2 y) - log (1 + M.l2 y) - M.l1 y
noncomputable def E5 (y : V5) : ℝ := (M.e1 y - M.de y) / M.Z

end MatchInputs

/-- The hypotheses of Lemma `matchv3:closure`, with explicit thresholds. The paper's
`∂_aΛ = -1/2 + o(1)` and `|∂_ηΛ| ≤ C/P_c` are `|Λ_a + 1/2| ≤ δa ≤ 1/100` and
`|Λ_η| ≤ δη`, `δη ≤ 1/100`, `δη Z ≤ 1`; `|w_*'| ≤ C_w` with `100 C_w ≤ Z`; the regional bounds
`matchv3:regional-C0a`, `matchv3:regional-C0b`; and `matchv3:regional-C1` in the Lipschitz form
it implies on the convex box (`lipschitz_of_fderiv_le`). "Sufficiently large `β`" becomes
`Z ≥ 100` and `CεZ⁵ ≤ 1/1000`. -/
structure MatchHyp (M : MatchInputs) : Prop where
  hZ : 100 ≤ M.Z
  hc₀ : |M.c₀| ≤ 5 / 4
  hC : 0 ≤ M.C
  hε : 0 ≤ M.ε
  hsmall : M.C * M.ε * M.Z ^ 5 ≤ 1 / 1000
  hΛ0 : M.Λ M.ac M.c₀ = 0
  hΛa : ∀ a ∈ Icc (M.ac - 1) (M.ac + 1), ∀ η ∈ Icc (M.c₀ - 1) (M.c₀ + 1),
    HasDerivAt (fun a => M.Λ a η) (M.Λa a η) a
  hΛη : ∀ a ∈ Icc (M.ac - 1) (M.ac + 1), ∀ η ∈ Icc (M.c₀ - 1) (M.c₀ + 1),
    HasDerivAt (fun η => M.Λ a η) (M.Λη a η) η
  hΛa_b : ∀ a ∈ Icc (M.ac - 1) (M.ac + 1), ∀ η ∈ Icc (M.c₀ - 1) (M.c₀ + 1),
    |M.Λa a η + 1 / 2| ≤ M.δa
  hΛη_b : ∀ a ∈ Icc (M.ac - 1) (M.ac + 1), ∀ η ∈ Icc (M.c₀ - 1) (M.c₀ + 1), |M.Λη a η| ≤ M.δη
  hδa : M.δa ≤ 1 / 100
  hδη : M.δη ≤ 1 / 100
  hδηZ : M.δη * M.Z ≤ 1
  hw : ∀ a ∈ Icc (M.ac - 1) (M.ac + 1), HasDerivAt M.ws (M.ws' a) a
  hw_b : ∀ a ∈ Icc (M.ac - 1) (M.ac + 1), |M.ws' a| ≤ M.Cw
  hCw : 100 * M.Cw ≤ M.Z
  hC0a : ∀ y ∈ M.box, |M.l1 y| + |M.l2 y| + |M.l3 y| + |M.e2 y| + |M.dEta y| ≤ M.C * M.ε
  hC0b : ∀ y ∈ M.box, |M.e1 y| + |M.de y| + |M.R5 y| ≤ M.C * M.ε * M.Z
  hLip : ∀ g ∈ [M.l1, M.l2, M.l3, M.e1, M.e2, M.de, M.dEta, M.R5], ∀ y ∈ M.box, ∀ y' ∈ M.box,
    |g y - g y'| ≤ M.C * M.ε * M.Z ^ 4 * dist y y'

namespace MatchHyp

variable {M : MatchInputs}

/-! ### Basic consequences -/

lemma Z_pos (H : MatchHyp M) : 0 < M.Z := by linarith [H.hZ]

lemma Z_one (H : MatchHyp M) : 1 ≤ M.Z := by linarith [H.hZ]

lemma κ_nonneg (H : MatchHyp M) : 0 ≤ M.C * M.ε := mul_nonneg H.hC H.hε

/-- `Cε Z² ≤ 10⁻⁹`. -/
lemma κZ2 (H : MatchHyp M) : M.C * M.ε * M.Z ^ 2 ≤ 1 / 10 ^ 9 := by
  have hZ := H.hZ
  have h3 : (10 : ℝ) ^ 6 ≤ M.Z ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ M.Z ^ 3 := pow_le_pow_left₀ (by norm_num) hZ 3
  have h0 : 0 ≤ M.C * M.ε * M.Z ^ 2 := by have := H.κ_nonneg; positivity
  have e : M.C * M.ε * M.Z ^ 5 = M.C * M.ε * M.Z ^ 2 * M.Z ^ 3 := by ring
  have h5 := H.hsmall
  have : M.C * M.ε * M.Z ^ 2 * 10 ^ 6 ≤ M.C * M.ε * M.Z ^ 2 * M.Z ^ 3 :=
    mul_le_mul_of_nonneg_left h3 h0
  nlinarith

lemma κ_le_κZ (H : MatchHyp M) : M.C * M.ε ≤ M.C * M.ε * M.Z :=
  le_mul_of_one_le_right H.κ_nonneg H.Z_one

lemma κZ_le_κZ2 (H : MatchHyp M) : M.C * M.ε * M.Z ≤ M.C * M.ε * M.Z ^ 2 := by
  have h := H.κ_nonneg
  have h1 := H.Z_one
  have : M.C * M.ε * M.Z * 1 ≤ M.C * M.ε * M.Z * M.Z :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

lemma κZ_le_ℒ (H : MatchHyp M) : M.C * M.ε * M.Z ≤ M.C * M.ε * M.Z ^ 4 := by
  have h := H.κ_nonneg
  have h1 := H.Z_one
  have h3 : 1 ≤ M.Z ^ 3 := one_le_pow₀ h1
  have : M.C * M.ε * M.Z * 1 ≤ M.C * M.ε * M.Z * M.Z ^ 3 :=
    mul_le_mul_of_nonneg_left h3 (by have := H.Z_pos; positivity)
  nlinarith

lemma ℒ_le (H : MatchHyp M) : M.C * M.ε * M.Z ^ 4 * M.Z ≤ 1 / 1000 := by
  have := H.hsmall; nlinarith

/-! ### The box -/

lemma lam_bounds (_H : MatchHyp M) {y : V5} (hy : y ∈ M.box) : 9 / 10 ≤ y.1 ∧ y.1 ≤ 11 / 10 := by
  have := abs_le.mp hy.1; constructor <;> linarith [this.1, this.2]

lemma s_bounds (_H : MatchHyp M) {y : V5} (hy : y ∈ M.box) : -1 ≤ y.2.1 ∧ y.2.1 ≤ 1 :=
  abs_le.mp hy.2.1

lemma eta_mem (_H : MatchHyp M) {y : V5} (hy : y ∈ M.box) :
    y.2.2.1 ∈ Icc (M.c₀ - 1) (M.c₀ + 1) := by
  have := abs_le.mp hy.2.2.1; constructor <;> linarith [this.1, this.2]

lemma a_mem (_H : MatchHyp M) {y : V5} (hy : y ∈ M.box) :
    y.2.2.2.1 ∈ Icc (M.ac - 1) (M.ac + 1) := by
  have := abs_le.mp hy.2.2.2.1; constructor <;> linarith [this.1, this.2]

lemma hh_bounds (H : MatchHyp M) {y : V5} (hy : y ∈ M.box) :
    9 / 10 * M.Z ≤ M.hh y ∧ M.hh y ≤ 11 / 10 * M.Z := by
  have h1 := H.eta_mem hy
  have hc := abs_le.mp H.hc₀
  have hZ := H.hZ
  unfold MatchInputs.hh
  constructor <;> linarith [h1.1, h1.2]

lemma f0_eq (H : MatchHyp M) {y : V5} (hy : y ∈ M.box) : M.f0 y = y.1 * M.mm y := by
  have := (H.lam_bounds hy).1
  unfold MatchInputs.f0 MatchInputs.mm
  field_simp
  ring

lemma mm_bounds (H : MatchHyp M) {y : V5} (hy : y ∈ M.box) :
    9 / 10 * M.Z ≤ M.mm y ∧ M.mm y ≤ 11 / 10 * M.Z := by
  obtain ⟨hl1, hl2⟩ := H.lam_bounds hy
  obtain ⟨hs1, hs2⟩ := H.s_bounds hy
  have hc := H.hc₀
  have hZ := H.hZ
  have hq : |M.c₀ / y.1| ≤ 25 / 18 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < y.1), div_le_iff₀ (by linarith)]
    nlinarith
  have hq' := abs_le.mp hq
  unfold MatchInputs.mm
  constructor <;> linarith [hq'.1, hq'.2]

lemma f0_bounds (H : MatchHyp M) {y : V5} (hy : y ∈ M.box) :
    4 / 5 * M.Z ≤ M.f0 y ∧ M.f0 y ≤ 6 / 5 * M.Z := by
  obtain ⟨hl1, hl2⟩ := H.lam_bounds hy
  obtain ⟨hs1, hs2⟩ := H.s_bounds hy
  have hc := abs_le.mp H.hc₀
  have hZ := H.hZ
  unfold MatchInputs.f0
  constructor <;> nlinarith

/-- The regional data on the box. -/
lemma data_C0 (H : MatchHyp M) {y : V5} (hy : y ∈ M.box) :
    |M.l1 y| ≤ M.C * M.ε ∧ |M.l2 y| ≤ M.C * M.ε ∧ |M.l3 y| ≤ M.C * M.ε ∧
      |M.e2 y| ≤ M.C * M.ε ∧ |M.dEta y| ≤ M.C * M.ε ∧ |M.e1 y| ≤ M.C * M.ε * M.Z ∧
      |M.de y| ≤ M.C * M.ε * M.Z ∧ |M.R5 y| ≤ M.C * M.ε * M.Z := by
  have ha := H.hC0a y hy
  have hb := H.hC0b y hy
  have := abs_nonneg (M.l1 y); have := abs_nonneg (M.l2 y); have := abs_nonneg (M.l3 y)
  have := abs_nonneg (M.e2 y); have := abs_nonneg (M.dEta y); have := abs_nonneg (M.e1 y)
  have := abs_nonneg (M.de y); have := abs_nonneg (M.R5 y)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

lemma lip (H : MatchHyp M) {g : V5 → ℝ}
    (hg : g ∈ [M.l1, M.l2, M.l3, M.e1, M.e2, M.de, M.dEta, M.R5]) {y y' : V5}
    (hy : y ∈ M.box) (hy' : y' ∈ M.box) :
    |g y - g y'| ≤ M.C * M.ε * M.Z ^ 4 * dist y y' := H.hLip g hg y hy y' hy'

/-- The quotient `e₁/f₀` is small. -/
lemma e1f0_bound (H : MatchHyp M) {y : V5} (hy : y ∈ M.box) :
    |M.e1 y / M.f0 y| ≤ 5 / 4 * (M.C * M.ε) := by
  obtain ⟨hf1, _⟩ := H.f0_bounds hy
  have hZ := H.Z_pos
  have hf0 : 0 < M.f0 y := by linarith
  have h1 := (H.data_C0 hy).2.2.2.2.2.1
  rw [abs_div, abs_of_pos hf0, div_le_iff₀ hf0]
  have h2 : M.C * M.ε * M.Z ≤ 5 / 4 * (M.C * M.ε) * M.f0 y := by
    have := H.κ_nonneg
    have : 5 / 4 * (M.C * M.ε) * (4 / 5 * M.Z) ≤ 5 / 4 * (M.C * M.ε) * M.f0 y :=
      mul_le_mul_of_nonneg_left hf1 (by positivity)
    nlinarith
  linarith

lemma small_args (H : MatchHyp M) {y : V5} (hy : y ∈ M.box) :
    -(1 / 2) ≤ M.e2 y ∧ -(1 / 2) ≤ M.l2 y ∧ -(1 / 2) ≤ M.e1 y / M.f0 y := by
  have hd := H.data_C0 hy
  have h1 := H.e1f0_bound hy
  have hκ : M.C * M.ε ≤ 1 / 10 ^ 9 := by
    have := H.κZ2; have := H.κ_le_κZ; have := H.κZ_le_κZ2; linarith
  refine ⟨?_, ?_, ?_⟩
  · have := neg_abs_le (M.e2 y); linarith [hd.2.2.2.1]
  · have := neg_abs_le (M.l2 y); linarith [hd.2.1]
  · have := neg_abs_le (M.e1 y / M.f0 y); linarith

/-! ### The exact differences `G̃ - G̃₀` -/

/-- **The exact differences between the matching functions and their leading parts**, as in
the paper: `G̃ = G̃₀ + (E₁, …, E₅)` on the box. -/
lemma Gt_eq (H : MatchHyp M) {y : V5} (hy : y ∈ M.box) :
    (M.Gt y).1 = (y.1 - 1) + M.E1 y ∧
    (M.Gt y).2.1 = (y.1 * (y.2.1 - M.c₀) + M.c₀) + M.E2 y ∧
    (M.Gt y).2.2.1 = M.Z * (log (M.hh y) - log (M.mm y)) + M.E3 y ∧
    (M.Gt y).2.2.2.1 = (log y.1 - M.Λ y.2.2.2.1 y.2.2.1) + M.E4 y ∧
    (M.Gt y).2.2.2.2 = (y.2.2.2.2 - M.thc / M.Z - (M.ws y.2.2.2.1 - M.ws M.ac) / M.Z +
      (y.1 - 1) + y.1 * y.2.1 / M.Z - 2 * log y.1 / M.Z) + M.E5 y := by
  obtain ⟨hl1, _⟩ := H.lam_bounds hy
  have hl0 : 0 < y.1 := by linarith
  have hZ0 := H.Z_pos
  obtain ⟨hh1, _⟩ := H.hh_bounds hy
  have hh0 : 0 < M.hh y := by nlinarith
  obtain ⟨hm1, _⟩ := H.mm_bounds hy
  have hm0 : 0 < M.mm y := by nlinarith
  obtain ⟨hf1, _⟩ := H.f0_bounds hy
  have hf0 : 0 < M.f0 y := by nlinarith
  have hfe := H.f0_eq hy
  obtain ⟨he2, hl2, hx⟩ := H.small_args hy
  have he2' : 0 < 1 + M.e2 y := by linarith
  have hl2' : 0 < 1 + M.l2 y := by linarith
  have hx' : 0 < 1 + M.e1 y / M.f0 y := by linarith
  have hfzo : 0 < M.fzo y := by
    have : M.fzo y = M.f0 y * (1 + M.e1 y / M.f0 y) := by
      unfold MatchInputs.fzo; field_simp
    rw [this]; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [MatchInputs.Gt, MatchInputs.G4, MatchInputs.pzo, MatchInputs.ppo,
      MatchInputs.fzoEta, MatchInputs.E1]
    ring
  · simp only [MatchInputs.Gt, MatchInputs.G5, MatchInputs.E2]
  · simp only [MatchInputs.Gt, MatchInputs.G2, MatchInputs.E3]
    have key : M.uzo y / M.upo y =
        M.hh y / M.mm y * ((1 + M.e2 y) / ((1 + M.e1 y / M.f0 y) * (1 + M.l2 y))) := by
      have hfz : M.fzo y = M.f0 y + M.e1 y := rfl
      have hne : M.f0 y + M.e1 y ≠ 0 := by rw [← hfz]; exact hfzo.ne'
      unfold MatchInputs.uzo MatchInputs.upo MatchInputs.fzoEta
      rw [hfz]
      field_simp
      rw [hfe]
    rw [key, Real.log_mul (div_pos hh0 hm0).ne' (by positivity), Real.log_div hh0.ne' hm0.ne',
      Real.log_div he2'.ne' (by positivity), Real.log_mul hx'.ne' hl2'.ne']
    ring
  · simp only [MatchInputs.Gt, MatchInputs.G1, MatchInputs.E4]
    have key : M.fzo y * M.uzo y / (M.fpo y * M.upo y) =
        y.1 * (1 + M.e2 y) / (exp (M.Λ y.2.2.2.1 y.2.2.1 + M.l1 y) * (1 + M.l2 y)) := by
      unfold MatchInputs.uzo MatchInputs.fpo MatchInputs.upo MatchInputs.fzoEta
      rw [exp_add]
      field_simp
    rw [key, Real.log_div (by positivity) (by positivity), Real.log_mul hl0.ne' he2'.ne',
      Real.log_mul (exp_pos _).ne' hl2'.ne', Real.log_exp]
    ring
  · simp only [MatchInputs.Gt, MatchInputs.G3, MatchInputs.E5, MatchInputs.wzo,
      MatchInputs.fzo, MatchInputs.f0, MatchInputs.dEdge, MatchInputs.thc]
    field_simp
    ring

/-! ### Size of the errors -/

lemma E_C0 (H : MatchHyp M) {y : V5} (hy : y ∈ M.box) :
    |M.E1 y| ≤ 2 * (M.C * M.ε) ∧ |M.E2 y| ≤ M.C * M.ε * M.Z ∧
      |M.E3 y| ≤ 5 * (M.C * M.ε * M.Z) ∧ |M.E4 y| ≤ 2 * (M.C * M.ε) ∧
      |M.E5 y| ≤ M.C * M.ε := by
  have hsum := H.hC0a y hy
  have hsumb := H.hC0b y hy
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := H.data_C0 hy
  obtain ⟨hl1, hl2⟩ := H.lam_bounds hy
  obtain ⟨he2, hl2', hx⟩ := H.small_args hy
  have hxb := H.e1f0_bound hy
  have hZ0 := H.Z_pos
  have hκ := H.κ_nonneg
  have := abs_nonneg (M.l1 y); have := abs_nonneg (M.l2 y); have := abs_nonneg (M.l3 y)
  have := abs_nonneg (M.e2 y); have := abs_nonneg (M.dEta y); have := abs_nonneg (M.e1 y)
  have := abs_nonneg (M.de y); have := abs_nonneg (M.R5 y)
  have g1 := abs_log_one_add_le he2
  have g2 := abs_log_one_add_le hl2'
  have g3 := abs_log_one_add_le hx
  refine ⟨?_, d8, ?_, ?_, ?_⟩
  · unfold MatchInputs.E1
    have h1 : |y.1 * M.e2 y| ≤ 11 / 10 * |M.e2 y| := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < y.1)]
      exact mul_le_mul_of_nonneg_right hl2 (abs_nonneg _)
    have h2 := abs_add_le (y.1 * M.e2 y) (M.dEta y)
    have h3 := abs_sub (y.1 * M.e2 y + M.dEta y) (M.l3 y)
    linarith
  · unfold MatchInputs.E3
    rw [abs_mul, abs_of_pos hZ0]
    have h4 : |-log (1 + M.e1 y / M.f0 y) + log (1 + M.e2 y) - log (1 + M.l2 y)| ≤
        |log (1 + M.e1 y / M.f0 y)| + |log (1 + M.e2 y)| + |log (1 + M.l2 y)| := by
      have := abs_sub (-log (1 + M.e1 y / M.f0 y) + log (1 + M.e2 y)) (log (1 + M.l2 y))
      have := abs_add_le (-log (1 + M.e1 y / M.f0 y)) (log (1 + M.e2 y))
      rw [abs_neg] at this
      linarith
    have h5 : |log (1 + M.e1 y / M.f0 y)| + |log (1 + M.e2 y)| + |log (1 + M.l2 y)| ≤
        5 * (M.C * M.ε) := by linarith
    calc M.Z * |-log (1 + M.e1 y / M.f0 y) + log (1 + M.e2 y) - log (1 + M.l2 y)|
        ≤ M.Z * (5 * (M.C * M.ε)) := mul_le_mul_of_nonneg_left (h4.trans h5) hZ0.le
      _ = 5 * (M.C * M.ε * M.Z) := by ring
  · unfold MatchInputs.E4
    have := abs_sub (log (1 + M.e2 y) - log (1 + M.l2 y)) (M.l1 y)
    have := abs_sub (log (1 + M.e2 y)) (log (1 + M.l2 y))
    linarith
  · unfold MatchInputs.E5
    rw [abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0]
    have := abs_sub (M.e1 y) (M.de y)
    linarith

set_option maxHeartbeats 1000000 in
/-- The errors are Lipschitz with constant `5CεZ⁵`. -/
lemma E_lip (H : MatchHyp M) {y y' : V5} (hy : y ∈ M.box) (hy' : y' ∈ M.box) :
    |M.E1 y - M.E1 y'| ≤ 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * dist y y' ∧
    |M.E2 y - M.E2 y'| ≤ 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * dist y y' ∧
    |M.E3 y - M.E3 y'| ≤ 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * dist y y' ∧
    |M.E4 y - M.E4 y'| ≤ 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * dist y y' ∧
    |M.E5 y - M.E5 y'| ≤ 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * dist y y' := by
  set D := dist y y' with hD
  set ℒ := M.C * M.ε * M.Z ^ 4 with hℒ
  have hD0 : 0 ≤ D := dist_nonneg
  have hZ0 := H.Z_pos
  have hZ := H.hZ
  have hκ := H.κ_nonneg
  have hκℒ : M.C * M.ε ≤ ℒ := H.κ_le_κZ.trans H.κZ_le_ℒ
  have hκZℒ : M.C * M.ε * M.Z ≤ ℒ := H.κZ_le_ℒ
  have hℒ0 : 0 ≤ ℒ := hκ.trans hκℒ
  have hℒZ : ℒ ≤ ℒ * M.Z := le_mul_of_one_le_right hℒ0 H.Z_one
  have hℒD : 0 ≤ ℒ * D := mul_nonneg hℒ0 hD0
  have hℒZD : ℒ * D ≤ ℒ * M.Z * D := mul_le_mul_of_nonneg_right hℒZ hD0
  obtain ⟨c1, c2, c3, c4, c5⟩ := le_dist5 y y'
  have L := fun g (hg : g ∈ [M.l1, M.l2, M.l3, M.e1, M.e2, M.de, M.dEta, M.R5]) =>
    H.lip hg hy hy'
  have Ll1 := L M.l1 (by simp)
  have Ll2 := L M.l2 (by simp)
  have Ll3 := L M.l3 (by simp)
  have Le1 := L M.e1 (by simp)
  have Le2 := L M.e2 (by simp)
  have Lde := L M.de (by simp)
  have LdE := L M.dEta (by simp)
  have LR5 := L M.R5 (by simp)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := H.data_C0 hy
  obtain ⟨d1', d2', d3', d4', d5', d6', d7', d8'⟩ := H.data_C0 hy'
  obtain ⟨hl1, hl2⟩ := H.lam_bounds hy
  obtain ⟨hl1', hl2'⟩ := H.lam_bounds hy'
  obtain ⟨he2, hl2a, hx⟩ := H.small_args hy
  obtain ⟨he2', hl2a', hx'⟩ := H.small_args hy'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `E₁ = λe₂ + d_η - ℓ₃`
    unfold MatchInputs.E1
    have e : y.1 * M.e2 y + M.dEta y - M.l3 y - (y'.1 * M.e2 y' + M.dEta y' - M.l3 y') =
        (y.1 - y'.1) * M.e2 y + y'.1 * (M.e2 y - M.e2 y') + (M.dEta y - M.dEta y') -
          (M.l3 y - M.l3 y') := by ring
    rw [e]
    have p1 : |(y.1 - y'.1) * M.e2 y| ≤ D * (M.C * M.ε) := by
      rw [abs_mul]; exact mul_le_mul c1 d4 (abs_nonneg _) hD0
    have p2 : |y'.1 * (M.e2 y - M.e2 y')| ≤ 11 / 10 * (ℒ * D) := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < y'.1)]
      exact mul_le_mul hl2' Le2 (abs_nonneg _) (by norm_num)
    have p3 : D * (M.C * M.ε) ≤ ℒ * D := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hκℒ hD0
    rw [abs_le] at p1 p2 LdE Ll3 ⊢
    constructor <;> linarith [p1.1, p1.2, p2.1, p2.2, LdE.1, LdE.2, Ll3.1, Ll3.2]
  · unfold MatchInputs.E2
    linarith
  · -- `E₃ = Z(-log(1 + e₁/f₀) + log(1 + e₂) - log(1 + ℓ₂))`
    unfold MatchInputs.E3
    obtain ⟨hf1, hf2⟩ := H.f0_bounds hy
    obtain ⟨hf1', hf2'⟩ := H.f0_bounds hy'
    have hf0 : 0 < M.f0 y := by nlinarith
    have hf0' : 0 < M.f0 y' := by nlinarith
    obtain ⟨hs1, hs2⟩ := H.s_bounds hy
    -- the variation of `f₀`
    have hΔf : |M.f0 y - M.f0 y'| ≤ 11 / 10 * M.Z * D := by
      unfold MatchInputs.f0
      have e : M.c₀ + y.1 * (M.Z + y.2.1) - (M.c₀ + y'.1 * (M.Z + y'.2.1)) =
          (y.1 - y'.1) * (M.Z + y.2.1) + y'.1 * (y.2.1 - y'.2.1) := by ring
      rw [e]
      have q1 : |(y.1 - y'.1) * (M.Z + y.2.1)| ≤ D * (M.Z + 1) := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < M.Z + y.2.1)]
        exact mul_le_mul c1 (by linarith) (by linarith) hD0
      have q2 : |y'.1 * (y.2.1 - y'.2.1)| ≤ 11 / 10 * D := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < y'.1)]
        exact mul_le_mul hl2' c2 (abs_nonneg _) (by norm_num)
      have q3 : D * (M.Z + 1) + 11 / 10 * D ≤ 11 / 10 * M.Z * D := by
        have : 0 ≤ (M.Z - 21) * D := mul_nonneg (by linarith) hD0
        linarith
      exact (abs_add_le _ _).trans (by linarith)
    -- the variation of `e₁/f₀`
    have hΔx : |M.e1 y / M.f0 y - M.e1 y' / M.f0 y'| ≤ 5 / 4 * (ℒ * D) / M.Z + 2 * (M.C * M.ε) * D := by
      have e : M.e1 y / M.f0 y - M.e1 y' / M.f0 y' =
          (M.e1 y - M.e1 y') / M.f0 y + M.e1 y' * (M.f0 y' - M.f0 y) / (M.f0 y * M.f0 y') := by
        field_simp; ring
      rw [e]
      have q1 : |(M.e1 y - M.e1 y') / M.f0 y| ≤ 5 / 4 * (ℒ * D) / M.Z := by
        rw [abs_div, abs_of_pos hf0, div_le_div_iff₀ hf0 hZ0]
        have t1 : ℒ * D * M.Z ≤ ℒ * D * (5 / 4 * M.f0 y) :=
          mul_le_mul_of_nonneg_left (by linarith) hℒD
        have t2 : |M.e1 y - M.e1 y'| * M.Z ≤ ℒ * D * M.Z :=
          mul_le_mul_of_nonneg_right Le1 hZ0.le
        linarith
      have q2 : |M.e1 y' * (M.f0 y' - M.f0 y) / (M.f0 y * M.f0 y')| ≤ 2 * (M.C * M.ε) * D := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < M.f0 y * M.f0 y'),
          div_le_iff₀ (by positivity), abs_sub_comm]
        have r1 : |M.e1 y'| * |M.f0 y - M.f0 y'| ≤ (M.C * M.ε * M.Z) * (11 / 10 * M.Z * D) :=
          mul_le_mul d6' hΔf (abs_nonneg _) (by positivity)
        have r2 : 16 / 25 * M.Z ^ 2 ≤ M.f0 y * M.f0 y' := by
          calc 16 / 25 * M.Z ^ 2 = (4 / 5 * M.Z) * (4 / 5 * M.Z) := by ring
            _ ≤ M.f0 y * M.f0 y' := mul_le_mul hf1 hf1' (by positivity) hf0.le
        have r3 : (M.C * M.ε * M.Z) * (11 / 10 * M.Z * D) ≤
            2 * (M.C * M.ε) * D * (16 / 25 * M.Z ^ 2) := by
          have : 0 ≤ M.C * M.ε * D * M.Z ^ 2 := by positivity
          linarith
        have r4 : 2 * (M.C * M.ε) * D * (16 / 25 * M.Z ^ 2) ≤
            2 * (M.C * M.ε) * D * (M.f0 y * M.f0 y') :=
          mul_le_mul_of_nonneg_left r2 (by positivity)
        linarith
      exact (abs_add_le _ _).trans (by linarith)
    have g1 := abs_log_one_add_sub_le hx hx'
    have g2 := abs_log_one_add_sub_le he2 he2'
    have g3 := abs_log_one_add_sub_le hl2a hl2a'
    have e : M.Z * (-log (1 + M.e1 y / M.f0 y) + log (1 + M.e2 y) - log (1 + M.l2 y)) -
        M.Z * (-log (1 + M.e1 y' / M.f0 y') + log (1 + M.e2 y') - log (1 + M.l2 y')) =
        M.Z * (-(log (1 + M.e1 y / M.f0 y) - log (1 + M.e1 y' / M.f0 y')) +
          (log (1 + M.e2 y) - log (1 + M.e2 y')) - (log (1 + M.l2 y) - log (1 + M.l2 y'))) := by
      ring
    rw [e, abs_mul, abs_of_pos hZ0]
    have hin : |-(log (1 + M.e1 y / M.f0 y) - log (1 + M.e1 y' / M.f0 y')) +
        (log (1 + M.e2 y) - log (1 + M.e2 y')) - (log (1 + M.l2 y) - log (1 + M.l2 y'))| ≤
        2 * (5 / 4 * (ℒ * D) / M.Z + 2 * (M.C * M.ε) * D) + 2 * (ℒ * D) + 2 * (ℒ * D) := by
      have t1 := abs_sub (-(log (1 + M.e1 y / M.f0 y) - log (1 + M.e1 y' / M.f0 y')) +
        (log (1 + M.e2 y) - log (1 + M.e2 y'))) (log (1 + M.l2 y) - log (1 + M.l2 y'))
      have t2 := abs_add_le (-(log (1 + M.e1 y / M.f0 y) - log (1 + M.e1 y' / M.f0 y')))
        (log (1 + M.e2 y) - log (1 + M.e2 y'))
      rw [abs_neg] at t2
      have u1 : 2 * |M.e1 y / M.f0 y - M.e1 y' / M.f0 y'| ≤
          2 * (5 / 4 * (ℒ * D) / M.Z + 2 * (M.C * M.ε) * D) := by linarith
      have u2 : 2 * |M.e2 y - M.e2 y'| ≤ 2 * (ℒ * D) := by linarith
      have u3 : 2 * |M.l2 y - M.l2 y'| ≤ 2 * (ℒ * D) := by linarith
      linarith
    have hZin : M.Z * (2 * (5 / 4 * (ℒ * D) / M.Z + 2 * (M.C * M.ε) * D) + 2 * (ℒ * D) +
        2 * (ℒ * D)) ≤ 5 * (ℒ * M.Z) * D := by
      have e2 : M.Z * (2 * (5 / 4 * (ℒ * D) / M.Z + 2 * (M.C * M.ε) * D) + 2 * (ℒ * D) +
          2 * (ℒ * D)) = 5 / 2 * (ℒ * D) + 4 * (M.C * M.ε * M.Z) * D + 4 * (ℒ * M.Z * D) := by
        field_simp; ring
      rw [e2]
      have v1 : 4 * (M.C * M.ε * M.Z) * D ≤ 4 * (ℒ * D) := by
        have := mul_le_mul_of_nonneg_right hκZℒ hD0
        linarith
      have v2 : 13 / 2 * (ℒ * D) ≤ ℒ * M.Z * D := by
        have : ℒ * D * (13 / 2) ≤ ℒ * D * M.Z := mul_le_mul_of_nonneg_left (by linarith) hℒD
        linarith
      linarith
    calc M.Z * |_| ≤ M.Z * (2 * (5 / 4 * (ℒ * D) / M.Z + 2 * (M.C * M.ε) * D) + 2 * (ℒ * D) +
          2 * (ℒ * D)) := mul_le_mul_of_nonneg_left hin hZ0.le
      _ ≤ 5 * (ℒ * M.Z) * D := hZin
  · -- `E₄ = log(1 + e₂) - log(1 + ℓ₂) - ℓ₁`
    unfold MatchInputs.E4
    have g2 := abs_log_one_add_sub_le he2 he2'
    have g3 := abs_log_one_add_sub_le hl2a hl2a'
    have e : log (1 + M.e2 y) - log (1 + M.l2 y) - M.l1 y -
        (log (1 + M.e2 y') - log (1 + M.l2 y') - M.l1 y') =
        (log (1 + M.e2 y) - log (1 + M.e2 y')) - (log (1 + M.l2 y) - log (1 + M.l2 y')) -
          (M.l1 y - M.l1 y') := by ring
    rw [e]
    have t1 := abs_sub ((log (1 + M.e2 y) - log (1 + M.e2 y')) -
      (log (1 + M.l2 y) - log (1 + M.l2 y'))) (M.l1 y - M.l1 y')
    have t2 := abs_sub (log (1 + M.e2 y) - log (1 + M.e2 y')) (log (1 + M.l2 y) - log (1 + M.l2 y'))
    linarith
  · unfold MatchInputs.E5
    have e : (M.e1 y - M.de y) / M.Z - (M.e1 y' - M.de y') / M.Z =
        ((M.e1 y - M.e1 y') - (M.de y - M.de y')) / M.Z := by ring
    rw [e, abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0]
    have t := abs_sub (M.e1 y - M.e1 y') (M.de y - M.de y')
    have : 2 * (ℒ * D) ≤ 5 * (ℒ * M.Z) * D * M.Z := by
      have h1 : ℒ * D ≤ ℒ * M.Z * D := hℒZD
      have h2 : ℒ * M.Z * D ≤ ℒ * M.Z * D * M.Z :=
        le_mul_of_one_le_right (by positivity) H.Z_one
      linarith
    linarith

/-! ### The scalar inputs -/

/-- `|Λ(a, η) - Λ(a', η') + (a - a')/2| ≤ δa|a - a'| + δη|η - η'|`. -/
lemma Λ_diff (H : MatchHyp M) {a a' η η' : ℝ} (ha : a ∈ Icc (M.ac - 1) (M.ac + 1))
    (ha' : a' ∈ Icc (M.ac - 1) (M.ac + 1)) (hη : η ∈ Icc (M.c₀ - 1) (M.c₀ + 1))
    (hη' : η' ∈ Icc (M.c₀ - 1) (M.c₀ + 1)) :
    |M.Λ a η - M.Λ a' η' + (a - a') / 2| ≤ M.δa * |a - a'| + M.δη * |η - η'| := by
  have h1 := abs_sub_le_of_deriv_Icc (φ := fun t => M.Λ t η + t / 2)
    (φ' := fun t => M.Λa t η + 1 / 2) (K := M.δa)
    (fun t ht => by
      have := (H.hΛa t ht η hη).fun_add ((hasDerivAt_id t).div_const 2)
      simpa using this)
    (fun t ht => H.hΛa_b t ht η hη) ha' ha
  have h2 := abs_sub_le_of_deriv_Icc (φ := fun t => M.Λ a' t) (φ' := fun t => M.Λη a' t)
    (K := M.δη) (fun t ht => H.hΛη a' ha' t ht) (fun t ht => H.hΛη_b a' ha' t ht) hη' hη
  have e : M.Λ a η - M.Λ a' η' + (a - a') / 2 =
      (M.Λ a η + a / 2 - (M.Λ a' η + a' / 2)) + (M.Λ a' η - M.Λ a' η') := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma ws_lip (H : MatchHyp M) {a a' : ℝ} (ha : a ∈ Icc (M.ac - 1) (M.ac + 1))
    (ha' : a' ∈ Icc (M.ac - 1) (M.ac + 1)) : |M.ws a - M.ws a'| ≤ M.Cw * |a - a'| :=
  abs_sub_le_of_deriv_Icc (fun t ht => H.hw t ht) (fun t ht => H.hw_b t ht) ha' ha

/-! ### Global injectivity -/

lemma abs_Z_div_sub_one_le {Z x : ℝ} (hZ : 0 < Z) (h1 : 9 / 10 * Z ≤ x) (h2 : x ≤ 11 / 10 * Z) :
    |Z / x - 1| ≤ 1 / 9 := by
  have hx : 0 < x := by linarith
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hx]; nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hx]; nlinarith

set_option maxHeartbeats 1000000 in
/-- **`matchv3:global-injective`**: `|y - y'| ≤ 10|G̃(y) - G̃(y')|` on the box (sup norms). -/
theorem injective_bound (H : MatchHyp M) {y y' : V5} (hy : y ∈ M.box) (hy' : y' ∈ M.box) :
    dist y y' ≤ 10 * dist (M.Gt y) (M.Gt y') := by
  obtain ⟨D, hD⟩ : ∃ D, D = dist y y' := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = dist (M.Gt y) (M.Gt y') := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ dist_nonneg
  have hg0 : 0 ≤ g := hg ▸ dist_nonneg
  have hL0 : 0 ≤ L := by rw [hL]; have := H.κ_nonneg; have := H.Z_pos; positivity
  have hLs : L ≤ 1 / 200 := by rw [hL]; have := H.ℒ_le; linarith
  obtain ⟨E1l, E2l, E3l, E4l, E5l⟩ := H.E_lip hy hy'
  rw [← hD, ← hL] at E1l E2l E3l E4l E5l
  obtain ⟨g1, g2, g3, g4, g5⟩ := le_dist5 (M.Gt y) (M.Gt y')
  rw [← hg] at g1 g2 g3 g4 g5
  obtain ⟨q1, q2, q3, q4, q5⟩ := H.Gt_eq hy
  obtain ⟨q1', q2', q3', q4', q5'⟩ := H.Gt_eq hy'
  rw [q1, q1'] at g1
  rw [q2, q2'] at g2
  rw [q3, q3'] at g3
  rw [q4, q4'] at g4
  rw [q5, q5'] at g5
  obtain ⟨hl1, hl2⟩ := H.lam_bounds hy
  obtain ⟨hl1', hl2'⟩ := H.lam_bounds hy'
  obtain ⟨hs1, hs2⟩ := H.s_bounds hy
  obtain ⟨hs1', hs2'⟩ := H.s_bounds hy'
  have hc := abs_le.mp H.hc₀
  have hZ := H.hZ
  have hZ0 := H.Z_pos
  have hLD : 0 ≤ L * D := mul_nonneg hL0 hD0
  obtain ⟨X, hX⟩ : ∃ X, X = g + L * D := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  -- (1) `λ`
  have hla : |y.1 - y'.1| ≤ X := by
    have e : y.1 - y'.1 = ((y.1 - 1) + M.E1 y - ((y'.1 - 1) + M.E1 y')) - (M.E1 y - M.E1 y') := by
      ring
    rw [e]; exact (abs_sub _ _).trans (by linarith)
  -- (2) `s`
  have hs : |y.2.1 - y'.2.1| ≤ 37 / 10 * X := by
    have e : y'.1 * (y.2.1 - y'.2.1) =
        (y.1 * (y.2.1 - M.c₀) + M.c₀ + M.E2 y - (y'.1 * (y'.2.1 - M.c₀) + M.c₀ + M.E2 y')) -
          (M.E2 y - M.E2 y') - (y.1 - y'.1) * (y.2.1 - M.c₀) := by ring
    have h1 : |(y.1 - y'.1) * (y.2.1 - M.c₀)| ≤ X * (9 / 4) := by
      rw [abs_mul]
      exact mul_le_mul hla (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) hX0
    have h2 : |y'.1 * (y.2.1 - y'.2.1)| ≤ g + L * D + X * (9 / 4) := by
      rw [e]
      have := abs_sub ((y.1 * (y.2.1 - M.c₀) + M.c₀ + M.E2 y -
        (y'.1 * (y'.2.1 - M.c₀) + M.c₀ + M.E2 y')) - (M.E2 y - M.E2 y'))
        ((y.1 - y'.1) * (y.2.1 - M.c₀))
      have := abs_sub (y.1 * (y.2.1 - M.c₀) + M.c₀ + M.E2 y -
        (y'.1 * (y'.2.1 - M.c₀) + M.c₀ + M.E2 y')) (M.E2 y - M.E2 y')
      linarith
    rw [abs_mul, abs_of_pos (by linarith : 0 < y'.1)] at h2
    have h3 : 9 / 10 * |y.2.1 - y'.2.1| ≤ y'.1 * |y.2.1 - y'.2.1| :=
      mul_le_mul_of_nonneg_right hl1' (abs_nonneg _)
    linarith
  -- (3) `η`
  obtain ⟨hh1, hh2⟩ := H.hh_bounds hy
  obtain ⟨hh1', hh2'⟩ := H.hh_bounds hy'
  obtain ⟨hm1, hm2⟩ := H.mm_bounds hy
  obtain ⟨hm1', hm2'⟩ := H.mm_bounds hy'
  have hκ : ∀ x, 9 / 10 * M.Z ≤ x → x ≤ 11 / 10 * M.Z → |M.Z / x - 1| ≤ 1 / 9 :=
    fun x h1 h2 => abs_Z_div_sub_one_le hZ0 h1 h2
  have hlh := abs_mul_log_sub_sub_le hZ0.le (by linarith : 0 < M.hh y') (by linarith : 0 < M.hh y)
    (hκ _ hh1' hh2') (hκ _ hh1 hh2)
  have hlm := abs_mul_log_sub_sub_le hZ0.le (by linarith : 0 < M.mm y') (by linarith : 0 < M.mm y)
    (hκ _ hm1' hm2') (hκ _ hm1 hm2)
  have hΔh : M.hh y - M.hh y' = y.2.2.1 - y'.2.2.1 := by unfold MatchInputs.hh; ring
  have hΔm : |M.mm y - M.mm y'| ≤ 31 / 20 * X + |y.2.1 - y'.2.1| := by
    have e : M.mm y - M.mm y' = M.c₀ * (y'.1 - y.1) / (y.1 * y'.1) + (y.2.1 - y'.2.1) := by
      unfold MatchInputs.mm; field_simp; ring
    rw [e]
    have h1 : |M.c₀ * (y'.1 - y.1) / (y.1 * y'.1)| ≤ 31 / 20 * X := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < y.1 * y'.1),
        div_le_iff₀ (by positivity), abs_sub_comm]
      have r1 : |M.c₀| * |y.1 - y'.1| ≤ 5 / 4 * X := mul_le_mul H.hc₀ hla (abs_nonneg _) (by norm_num)
      have r2 : 81 / 100 ≤ y.1 * y'.1 := by
        calc (81 / 100 : ℝ) = 9 / 10 * (9 / 10) := by norm_num
          _ ≤ y.1 * y'.1 := mul_le_mul hl1 hl1' (by norm_num) (by linarith)
      have r3 : X * (81 / 100) ≤ X * (y.1 * y'.1) := mul_le_mul_of_nonneg_left r2 hX0
      linarith
    exact (abs_add_le _ _).trans (by linarith)
  have hη : |y.2.2.1 - y'.2.2.1| ≤ 39 / 5 * X := by
    rw [← hΔh]
    have e : M.Z * (log (M.hh y) - log (M.hh y')) =
        (M.Z * (log (M.hh y) - log (M.mm y)) + M.E3 y - (M.Z * (log (M.hh y') - log (M.mm y')) +
          M.E3 y')) - (M.E3 y - M.E3 y') + M.Z * (log (M.mm y) - log (M.mm y')) := by ring
    have h1 : |M.Z * (log (M.hh y) - log (M.hh y'))| ≤ g + L * D + 10 / 9 * |M.mm y - M.mm y'| := by
      rw [e]
      have t1 := abs_add_le ((M.Z * (log (M.hh y) - log (M.mm y)) + M.E3 y -
        (M.Z * (log (M.hh y') - log (M.mm y')) + M.E3 y')) - (M.E3 y - M.E3 y'))
        (M.Z * (log (M.mm y) - log (M.mm y')))
      have t2 := abs_sub (M.Z * (log (M.hh y) - log (M.mm y)) + M.E3 y -
        (M.Z * (log (M.hh y') - log (M.mm y')) + M.E3 y')) (M.E3 y - M.E3 y')
      have t3 : |M.Z * (log (M.mm y) - log (M.mm y'))| ≤ 10 / 9 * |M.mm y - M.mm y'| := by
        have := abs_sub_abs_le_abs_sub (M.Z * (log (M.mm y) - log (M.mm y')))
          (M.mm y - M.mm y')
        linarith
      linarith
    have h2 : 8 / 9 * |M.hh y - M.hh y'| ≤ |M.Z * (log (M.hh y) - log (M.hh y'))| := by
      have := abs_sub_abs_le_abs_sub (M.hh y - M.hh y') (M.Z * (log (M.hh y) - log (M.hh y')))
      have h' : |M.hh y - M.hh y' - M.Z * (log (M.hh y) - log (M.hh y'))| =
          |M.Z * (log (M.hh y) - log (M.hh y')) - (M.hh y - M.hh y')| := abs_sub_comm _ _
      linarith
    linarith
  -- (4) `a`
  have ha := H.a_mem hy
  have ha' := H.a_mem hy'
  have hηm := H.eta_mem hy
  have hηm' := H.eta_mem hy'
  have hΛd := H.Λ_diff ha ha' hηm hηm'
  have hlog : |log y.1 - log y'.1| ≤ |y.1 - y'.1| / (9 / 10) :=
    abs_log_sub_le (by norm_num) hl1' hl1
  have hδa := H.hδa
  have hδη := H.hδη
  have hδa0 : 0 ≤ M.δa := (abs_nonneg _).trans (H.hΛa_b _ ha _ hηm)
  have hδη0 : 0 ≤ M.δη := (abs_nonneg _).trans (H.hΛη_b _ ha _ hηm)
  have hA : |y.2.2.2.1 - y'.2.2.2.1| ≤ 9 / 2 * X := by
    have hΛ : |M.Λ y.2.2.2.1 y.2.2.1 - M.Λ y'.2.2.2.1 y'.2.2.1| ≤ g + L * D + |y.1 - y'.1| / (9 / 10) := by
      have e : M.Λ y.2.2.2.1 y.2.2.1 - M.Λ y'.2.2.2.1 y'.2.2.1 =
          (log y.1 - log y'.1) - ((log y.1 - M.Λ y.2.2.2.1 y.2.2.1 + M.E4 y) -
            (log y'.1 - M.Λ y'.2.2.2.1 y'.2.2.1 + M.E4 y')) + (M.E4 y - M.E4 y') := by ring
      rw [e]
      have t1 := abs_add_le ((log y.1 - log y'.1) - ((log y.1 - M.Λ y.2.2.2.1 y.2.2.1 + M.E4 y) -
            (log y'.1 - M.Λ y'.2.2.2.1 y'.2.2.1 + M.E4 y'))) (M.E4 y - M.E4 y')
      have t2 := abs_sub (log y.1 - log y'.1) ((log y.1 - M.Λ y.2.2.2.1 y.2.2.1 + M.E4 y) -
            (log y'.1 - M.Λ y'.2.2.2.1 y'.2.2.1 + M.E4 y'))
      linarith
    have h1 : |y.2.2.2.1 - y'.2.2.2.1| / 2 ≤ |M.Λ y.2.2.2.1 y.2.2.1 - M.Λ y'.2.2.2.1 y'.2.2.1| +
        (M.δa * |y.2.2.2.1 - y'.2.2.2.1| + M.δη * |y.2.2.1 - y'.2.2.1|) := by
      have := abs_sub_abs_le_abs_sub ((y.2.2.2.1 - y'.2.2.2.1) / 2)
        (-(M.Λ y.2.2.2.1 y.2.2.1 - M.Λ y'.2.2.2.1 y'.2.2.1))
      rw [abs_neg, abs_div, abs_two, show (y.2.2.2.1 - y'.2.2.2.1) / 2 -
        -(M.Λ y.2.2.2.1 y.2.2.1 - M.Λ y'.2.2.2.1 y'.2.2.1) =
        M.Λ y.2.2.2.1 y.2.2.1 - M.Λ y'.2.2.2.1 y'.2.2.1 + (y.2.2.2.1 - y'.2.2.2.1) / 2 by ring]
        at this
      linarith
    have h2 : M.δa * |y.2.2.2.1 - y'.2.2.2.1| ≤ 1 / 100 * |y.2.2.2.1 - y'.2.2.2.1| :=
      mul_le_mul_of_nonneg_right hδa (abs_nonneg _)
    have h3 : M.δη * |y.2.2.1 - y'.2.2.1| ≤ 1 / 100 * (39 / 5 * X) :=
      mul_le_mul hδη hη (abs_nonneg _) (by norm_num)
    have h4 : |y.1 - y'.1| / (9 / 10) ≤ 10 / 9 * X := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  -- (5) `ϑ`
  have hθ : |y.2.2.2.2 - y'.2.2.2.2| ≤ 3 * X := by
    have hw := H.ws_lip ha ha'
    have hCw := H.hCw
    have hCw0 : 0 ≤ M.Cw := (abs_nonneg _).trans (H.hw_b _ ha)
    have e : y.2.2.2.2 - y'.2.2.2.2 =
        ((y.2.2.2.2 - M.thc / M.Z - (M.ws y.2.2.2.1 - M.ws M.ac) / M.Z + (y.1 - 1) +
          y.1 * y.2.1 / M.Z - 2 * log y.1 / M.Z) + M.E5 y -
         ((y'.2.2.2.2 - M.thc / M.Z - (M.ws y'.2.2.2.1 - M.ws M.ac) / M.Z + (y'.1 - 1) +
          y'.1 * y'.2.1 / M.Z - 2 * log y'.1 / M.Z) + M.E5 y')) - (M.E5 y - M.E5 y') +
        ((M.ws y.2.2.2.1 - M.ws y'.2.2.2.1) - (y.1 * y.2.1 - y'.1 * y'.2.1) +
          2 * (log y.1 - log y'.1)) / M.Z - (y.1 - y'.1) := by
      field_simp; ring
    have r1 : |(M.ws y.2.2.2.1 - M.ws y'.2.2.2.1) - (y.1 * y.2.1 - y'.1 * y'.2.1) +
        2 * (log y.1 - log y'.1)| ≤ M.Z / 100 * (9 / 2 * X) + 6 * X + 3 * X := by
      have u1 : |M.ws y.2.2.2.1 - M.ws y'.2.2.2.1| ≤ M.Z / 100 * (9 / 2 * X) :=
        hw.trans (mul_le_mul (by linarith) hA (abs_nonneg _) (by positivity))
      have u2 : |y.1 * y.2.1 - y'.1 * y'.2.1| ≤ 6 * X := by
        have e2 : y.1 * y.2.1 - y'.1 * y'.2.1 = (y.1 - y'.1) * y.2.1 + y'.1 * (y.2.1 - y'.2.1) := by
          ring
        rw [e2]
        have v1 : |(y.1 - y'.1) * y.2.1| ≤ X * 1 := by
          rw [abs_mul]; exact mul_le_mul hla (abs_le.mpr ⟨hs1, hs2⟩) (abs_nonneg _) hX0
        have v2 : |y'.1 * (y.2.1 - y'.2.1)| ≤ 11 / 10 * (37 / 10 * X) := by
          rw [abs_mul, abs_of_pos (by linarith : 0 < y'.1)]
          exact mul_le_mul hl2' hs (abs_nonneg _) (by norm_num)
        exact (abs_add_le _ _).trans (by linarith)
      have u3 : |2 * (log y.1 - log y'.1)| ≤ 3 * X := by
        rw [abs_mul, abs_two]
        have : |y.1 - y'.1| / (9 / 10) ≤ 10 / 9 * X := by rw [div_le_iff₀ (by norm_num)]; linarith
        linarith
      have := abs_add_le ((M.ws y.2.2.2.1 - M.ws y'.2.2.2.1) - (y.1 * y.2.1 - y'.1 * y'.2.1))
        (2 * (log y.1 - log y'.1))
      have := abs_sub (M.ws y.2.2.2.1 - M.ws y'.2.2.2.1) (y.1 * y.2.1 - y'.1 * y'.2.1)
      linarith
    have r2 : |((M.ws y.2.2.2.1 - M.ws y'.2.2.2.1) - (y.1 * y.2.1 - y'.1 * y'.2.1) +
        2 * (log y.1 - log y'.1)) / M.Z| ≤ X / 5 := by
      rw [abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0]
      have : 0 ≤ (M.Z - 100) * X := mul_nonneg (by linarith) hX0
      linarith
    rw [e]
    have t1 := abs_sub (((y.2.2.2.2 - M.thc / M.Z - (M.ws y.2.2.2.1 - M.ws M.ac) / M.Z + (y.1 - 1) +
          y.1 * y.2.1 / M.Z - 2 * log y.1 / M.Z) + M.E5 y -
         ((y'.2.2.2.2 - M.thc / M.Z - (M.ws y'.2.2.2.1 - M.ws M.ac) / M.Z + (y'.1 - 1) +
          y'.1 * y'.2.1 / M.Z - 2 * log y'.1 / M.Z) + M.E5 y')) - (M.E5 y - M.E5 y') +
        ((M.ws y.2.2.2.1 - M.ws y'.2.2.2.1) - (y.1 * y.2.1 - y'.1 * y'.2.1) +
          2 * (log y.1 - log y'.1)) / M.Z) (y.1 - y'.1)
    have t2 := abs_add_le ((y.2.2.2.2 - M.thc / M.Z - (M.ws y.2.2.2.1 - M.ws M.ac) / M.Z + (y.1 - 1) +
          y.1 * y.2.1 / M.Z - 2 * log y.1 / M.Z) + M.E5 y -
         ((y'.2.2.2.2 - M.thc / M.Z - (M.ws y'.2.2.2.1 - M.ws M.ac) / M.Z + (y'.1 - 1) +
          y'.1 * y'.2.1 / M.Z - 2 * log y'.1 / M.Z) + M.E5 y') - (M.E5 y - M.E5 y'))
        (((M.ws y.2.2.2.1 - M.ws y'.2.2.2.1) - (y.1 * y.2.1 - y'.1 * y'.2.1) +
          2 * (log y.1 - log y'.1)) / M.Z)
    have t3 := abs_sub ((y.2.2.2.2 - M.thc / M.Z - (M.ws y.2.2.2.1 - M.ws M.ac) / M.Z + (y.1 - 1) +
          y.1 * y.2.1 / M.Z - 2 * log y.1 / M.Z) + M.E5 y -
         ((y'.2.2.2.2 - M.thc / M.Z - (M.ws y'.2.2.2.1 - M.ws M.ac) / M.Z + (y'.1 - 1) +
          y'.1 * y'.2.1 / M.Z - 2 * log y'.1 / M.Z) + M.E5 y')) (M.E5 y - M.E5 y')
    linarith
  -- conclusion
  have hDle : D ≤ 39 / 5 * X := by
    rw [hD]
    apply dist5_le <;> linarith
  rw [← hD, ← hg]
  rw [hX] at hDle
  have : L * D ≤ 1 / 200 * D := mul_le_mul_of_nonneg_right hLs hD0
  linarith

/-! ### Existence: the contraction with the fixed matrix `B` -/

/-- The leading map vanishes at `y_c`: `G̃(y_c) = (E₁, …, E₅)(y_c)`. -/
lemma yc_mem (H : MatchHyp M) : M.yc ∈ M.box := by
  have hZ0 := H.Z_pos
  refine ⟨by simp [MatchInputs.yc], by simp [MatchInputs.yc], by simp [MatchInputs.yc],
    by simp [MatchInputs.yc], ?_⟩
  simp only [MatchInputs.yc, sub_self, abs_zero]
  positivity

lemma Gt_yc (H : MatchHyp M) :
    (M.Gt M.yc).1 = M.E1 M.yc ∧ (M.Gt M.yc).2.1 = M.E2 M.yc ∧ (M.Gt M.yc).2.2.1 = M.E3 M.yc ∧
      (M.Gt M.yc).2.2.2.1 = M.E4 M.yc ∧ (M.Gt M.yc).2.2.2.2 = M.E5 M.yc := by
  obtain ⟨q1, q2, q3, q4, q5⟩ := H.Gt_eq H.yc_mem
  have hhm : M.hh M.yc = M.mm M.yc := by
    simp only [MatchInputs.hh, MatchInputs.mm, MatchInputs.yc]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [q1]; simp [MatchInputs.yc]
  · rw [q2]; simp [MatchInputs.yc]
  · rw [q3, hhm]; simp
  · rw [q4]; simp [MatchInputs.yc, H.hΛ0]
  · rw [q5]; simp [MatchInputs.yc]

/-- Points of the ball of radius `1/Z` around `y_c`. -/
lemma ball_facts (H : MatchHyp M) {y : V5} (hy : y ∈ closedBall M.yc (1 / M.Z)) :
    y ∈ M.box ∧ |y.1 - 1| ≤ 1 / 100 ∧ |y.2.1| ≤ 1 / 100 ∧ |y.2.2.1 - M.c₀| ≤ 1 / 100 ∧
      |y.2.2.2.1 - M.ac| ≤ 1 / 100 := by
  have hZ := H.hZ
  have hZ0 := H.Z_pos
  have hr : 1 / M.Z ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hZ0 (by norm_num)]; linarith
  rw [mem_closedBall] at hy
  obtain ⟨c1, c2, c3, c4, c5⟩ := le_dist5 y M.yc
  simp only [MatchInputs.yc, sub_zero] at c1 c2 c3 c4 c5 hy
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩, by linarith,
    by linarith, by linarith, by linarith⟩

lemma abs_Z_div_sub_one_le' {Z x : ℝ} (hZ : 100 ≤ Z) (hx : |x - Z| ≤ 13 / 10) :
    |Z / x - 1| ≤ 1 / 50 := by
  have hx' := abs_le.mp hx
  have hxp : 0 < x := by linarith
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hxp]; nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hxp]; nlinarith

lemma abs_one_div_sub_one_le {x : ℝ} (hx : |x - 1| ≤ 1 / 100) : |1 / x - 1| ≤ 1 / 50 := by
  have hx' := abs_le.mp hx
  have hxp : 0 < x := by linarith
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hxp]; nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hxp]; nlinarith

lemma prod_near_one {u v : ℝ} (hu : |u - 1| ≤ 1 / 100) (hv : |v - 1| ≤ 1 / 100) :
    49 / 50 ≤ u * v ∧ |1 - 1 / (u * v)| ≤ 1 / 40 := by
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  have h1 : 9801 / 10000 ≤ u * v := by nlinarith
  have h2 : u * v ≤ 10201 / 10000 := by nlinarith
  have hp : 0 < u * v := by linarith
  refine ⟨by linarith, ?_⟩
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hp]; nlinarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hp]; nlinarith

/-- `B⁻¹ g` by forward substitution. -/
def Binv (c₀ : ℝ) (g : V5) : V5 :=
  (g.1, g.2.1 + c₀ * g.1, g.2.2.1 + g.2.1, 2 * (g.2.2.2.1 - g.1), g.2.2.2.2 - g.1)

lemma eq_zero_of_Binv {c₀ : ℝ} {g : V5} (h : Binv c₀ g = 0) : g = 0 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun v : V5 => v.2.1) h
  have h3 := congrArg (fun v : V5 => v.2.2.1) h
  have h4 := congrArg (fun v : V5 => v.2.2.2.1) h
  have h5 := congrArg (fun v : V5 => v.2.2.2.2) h
  simp only [Binv, Prod.fst_zero, Prod.snd_zero] at h1 h2 h3 h4 h5
  have g1 : g.1 = 0 := h1
  have g2 : g.2.1 = 0 := by rw [g1] at h2; linarith
  have g3 : g.2.2.1 = 0 := by rw [g2] at h3; linarith
  have g4 : g.2.2.2.1 = 0 := by rw [g1] at h4; linarith
  have g5 : g.2.2.2.2 = 0 := by rw [g1] at h5; linarith
  ext <;> simp [g1, g2, g3, g4, g5]

set_option maxHeartbeats 1000000 in
/-- The Newton map `T(y) = y - B⁻¹G̃(y)` is a `1/2`-contraction on the ball of radius `1/Z`. -/
lemma Tm_contract (H : MatchHyp M) {y y' : V5} (hy : y ∈ closedBall M.yc (1 / M.Z))
    (hy' : y' ∈ closedBall M.yc (1 / M.Z)) :
    dist (y - Binv M.c₀ (M.Gt y)) (y' - Binv M.c₀ (M.Gt y')) ≤ 1 / 2 * dist y y' := by
  obtain ⟨hyb, b1, b2, b3, b4⟩ := H.ball_facts hy
  obtain ⟨hyb', b1', b2', b3', b4'⟩ := H.ball_facts hy'
  obtain ⟨D, hD⟩ : ∃ D, D = dist y y' := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ dist_nonneg
  have hL0 : 0 ≤ L := by rw [hL]; have := H.κ_nonneg; have := H.Z_pos; positivity
  have hLs : L ≤ 1 / 200 := by rw [hL]; have := H.ℒ_le; linarith
  have hLD : L * D ≤ 1 / 200 * D := mul_le_mul_of_nonneg_right hLs hD0
  obtain ⟨E1l, E2l, E3l, E4l, E5l⟩ := H.E_lip hyb hyb'
  rw [← hD, ← hL] at E1l E2l E3l E4l E5l
  obtain ⟨c1, c2, c3, c4, c5⟩ := le_dist5 y y'
  rw [← hD] at c1 c2 c3 c4 c5
  obtain ⟨q1, q2, q3, q4, q5⟩ := H.Gt_eq hyb
  obtain ⟨q1', q2', q3', q4', q5'⟩ := H.Gt_eq hyb'
  have hc := abs_le.mp H.hc₀
  have hZ := H.hZ
  have hZ0 := H.Z_pos
  have b1a := abs_le.mp b1
  have b1a' := abs_le.mp b1'
  have b2a := abs_le.mp b2
  have b2a' := abs_le.mp b2'
  have hl0 : 0 < y.1 := by linarith
  have hl0' : 0 < y'.1 := by linarith
  apply dist5_le
  · -- `-ΔE₁`
    simp only [Binv, Prod.fst_sub]
    rw [q1, q1']
    have e : y.1 - (y.1 - 1 + M.E1 y) - (y'.1 - (y'.1 - 1 + M.E1 y')) = -(M.E1 y - M.E1 y') := by
      ring
    rw [e, abs_neg]
    linarith
  · -- `(1 - λ')Δs - sΔλ - ΔE₂ - c₀ΔE₁`
    simp only [Binv, Prod.snd_sub, Prod.fst_sub]
    rw [q1, q1', q2, q2']
    have e : y.2.1 - (y.1 * (y.2.1 - M.c₀) + M.c₀ + M.E2 y + M.c₀ * (y.1 - 1 + M.E1 y)) -
        (y'.2.1 - (y'.1 * (y'.2.1 - M.c₀) + M.c₀ + M.E2 y' + M.c₀ * (y'.1 - 1 + M.E1 y'))) =
        (1 - y'.1) * (y.2.1 - y'.2.1) - y.2.1 * (y.1 - y'.1) - (M.E2 y - M.E2 y') -
          M.c₀ * (M.E1 y - M.E1 y') := by ring
    rw [e]
    have p1 : |(1 - y'.1) * (y.2.1 - y'.2.1)| ≤ 1 / 100 * D := by
      rw [abs_mul, abs_sub_comm]; exact mul_le_mul b1' c2 (abs_nonneg _) (by norm_num)
    have p2 : |y.2.1 * (y.1 - y'.1)| ≤ 1 / 100 * D := by
      rw [abs_mul]; exact mul_le_mul b2 c1 (abs_nonneg _) (by norm_num)
    have p3 : |M.c₀ * (M.E1 y - M.E1 y')| ≤ 5 / 4 * (L * D) := by
      rw [abs_mul]; exact mul_le_mul H.hc₀ E1l (abs_nonneg _) (by norm_num)
    rw [abs_le] at p1 p2 p3 E2l ⊢
    constructor <;> linarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, E2l.1, E2l.2]
  · -- the `η` row
    simp only [Binv, Prod.snd_sub, Prod.fst_sub]
    rw [q2, q2', q3, q3']
    obtain ⟨hh1, hh2⟩ := H.hh_bounds hyb
    obtain ⟨hh1', hh2'⟩ := H.hh_bounds hyb'
    obtain ⟨hm1, hm2⟩ := H.mm_bounds hyb
    obtain ⟨hm1', hm2'⟩ := H.mm_bounds hyb'
    have hκ : ∀ x, |x - M.Z| ≤ 13 / 10 → |M.Z / x - 1| ≤ 1 / 50 :=
      fun x hx => abs_Z_div_sub_one_le' hZ hx
    have hhZ : ∀ v ∈ closedBall M.yc (1 / M.Z), |M.hh v - M.Z| ≤ 13 / 10 := by
      intro v hv
      obtain ⟨_, _, _, b3v, _⟩ := H.ball_facts hv
      have := abs_le.mp b3v
      unfold MatchInputs.hh
      rw [abs_le]; constructor <;> linarith
    have hmZ : ∀ v ∈ closedBall M.yc (1 / M.Z), |M.mm v - M.Z| ≤ 13 / 10 := by
      intro v hv
      obtain ⟨_, b1v, b2v, _, _⟩ := H.ball_facts hv
      have h1 := abs_le.mp b1v
      have h2 := abs_le.mp b2v
      have hq : |M.c₀ / v.1| ≤ 5 / 4 / (99 / 100) := by
        rw [abs_div, abs_of_pos (by linarith : 0 < v.1)]
        exact div_le_div₀ (by norm_num) H.hc₀ (by norm_num) (by linarith)
      have hq' := abs_le.mp hq
      unfold MatchInputs.mm
      rw [abs_le]; constructor <;> linarith
    have hlh := abs_mul_log_sub_sub_le hZ0.le (by linarith : 0 < M.hh y') (by linarith : 0 < M.hh y)
      (hκ _ (hhZ _ hy')) (hκ _ (hhZ _ hy))
    have hlm := abs_mul_log_sub_sub_le hZ0.le (by linarith : 0 < M.mm y') (by linarith : 0 < M.mm y)
      (hκ _ (hmZ _ hy')) (hκ _ (hmZ _ hy))
    have hΔh : M.hh y - M.hh y' = y.2.2.1 - y'.2.2.1 := by unfold MatchInputs.hh; ring
    have hΔm : M.mm y - M.mm y' = M.c₀ * (y'.1 - y.1) / (y.1 * y'.1) + (y.2.1 - y'.2.1) := by
      unfold MatchInputs.mm; field_simp; ring
    have hprod := prod_near_one b1 b1'
    have hΔmb : |M.mm y - M.mm y'| ≤ 23 / 10 * D := by
      rw [hΔm]
      have r1 : |M.c₀ * (y'.1 - y.1) / (y.1 * y'.1)| ≤ 13 / 10 * D := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < y.1 * y'.1),
          div_le_iff₀ (by positivity), abs_sub_comm]
        have r2 := mul_le_mul H.hc₀ c1 (abs_nonneg _) (by norm_num)
        have r3 := mul_le_mul_of_nonneg_left hprod.1 (by positivity : 0 ≤ 13 / 10 * D)
        linarith
      exact (abs_add_le _ _).trans (by linarith)
    have e : y.2.2.1 - (M.Z * (log (M.hh y) - log (M.mm y)) + M.E3 y +
          (y.1 * (y.2.1 - M.c₀) + M.c₀ + M.E2 y)) -
        (y'.2.2.1 - (M.Z * (log (M.hh y') - log (M.mm y')) + M.E3 y' +
          (y'.1 * (y'.2.1 - M.c₀) + M.c₀ + M.E2 y'))) =
        -(M.Z * (log (M.hh y) - log (M.hh y')) - (M.hh y - M.hh y')) +
          (M.Z * (log (M.mm y) - log (M.mm y')) - (M.mm y - M.mm y')) +
          (M.c₀ * (y.1 - y'.1) * (1 - 1 / (y.1 * y'.1)) + (1 - y'.1) * (y.2.1 - y'.2.1) -
            y.2.1 * (y.1 - y'.1)) - (M.E3 y - M.E3 y') - (M.E2 y - M.E2 y') := by
      rw [hΔh, hΔm]; field_simp; ring
    rw [e]
    have p1 : |M.Z * (log (M.hh y) - log (M.hh y')) - (M.hh y - M.hh y')| ≤ 1 / 50 * D := by
      rw [hΔh] at hlh ⊢; exact hlh.trans (mul_le_mul_of_nonneg_left c3 (by norm_num))
    have p2 : |M.Z * (log (M.mm y) - log (M.mm y')) - (M.mm y - M.mm y')| ≤ 1 / 50 * (23 / 10 * D) :=
      hlm.trans (mul_le_mul_of_nonneg_left hΔmb (by norm_num))
    have p3 : |M.c₀ * (y.1 - y'.1) * (1 - 1 / (y.1 * y'.1))| ≤ 1 / 30 * D := by
      have r1 : |1 - 1 / (y.1 * y'.1)| ≤ 1 / 40 := hprod.2
      rw [abs_mul, abs_mul]
      have := mul_le_mul (mul_le_mul H.hc₀ c1 (abs_nonneg _) (by norm_num)) r1 (abs_nonneg _)
        (by positivity)
      linarith
    have p4 : |(1 - y'.1) * (y.2.1 - y'.2.1)| ≤ 1 / 100 * D := by
      rw [abs_mul, abs_sub_comm 1]; exact mul_le_mul b1' c2 (abs_nonneg _) (by norm_num)
    have p5 : |y.2.1 * (y.1 - y'.1)| ≤ 1 / 100 * D := by
      rw [abs_mul]; exact mul_le_mul b2 c1 (abs_nonneg _) (by norm_num)
    rw [abs_le] at p1 p2 p3 p4 p5 E2l E3l ⊢
    constructor <;> linarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, E2l.1,
      E2l.2, E3l.1, E3l.2]
  · -- the `a` row
    simp only [Binv, Prod.snd_sub, Prod.fst_sub]
    rw [q1, q1', q4, q4']
    have ha := H.a_mem hyb
    have ha' := H.a_mem hyb'
    have hηm := H.eta_mem hyb
    have hηm' := H.eta_mem hyb'
    have hΛd := H.Λ_diff ha ha' hηm hηm'
    have hδa0 : 0 ≤ M.δa := (abs_nonneg _).trans (H.hΛa_b _ ha _ hηm)
    have hδη0 : 0 ≤ M.δη := (abs_nonneg _).trans (H.hΛη_b _ ha _ hηm)
    have hlog := abs_mul_log_sub_sub_le (Z := 1) zero_le_one hl0' hl0
      (κ := 1 / 50) (abs_one_div_sub_one_le b1') (abs_one_div_sub_one_le b1)
    rw [one_mul] at hlog
    have e : y.2.2.2.1 - 2 * (log y.1 - M.Λ y.2.2.2.1 y.2.2.1 + M.E4 y - (y.1 - 1 + M.E1 y)) -
        (y'.2.2.2.1 - 2 * (log y'.1 - M.Λ y'.2.2.2.1 y'.2.2.1 + M.E4 y' - (y'.1 - 1 + M.E1 y'))) =
        2 * (M.Λ y.2.2.2.1 y.2.2.1 - M.Λ y'.2.2.2.1 y'.2.2.1 + (y.2.2.2.1 - y'.2.2.2.1) / 2) -
          2 * ((log y.1 - log y'.1) - (y.1 - y'.1)) - 2 * (M.E4 y - M.E4 y') +
            2 * (M.E1 y - M.E1 y') := by ring
    rw [e]
    have p1 : M.δa * |y.2.2.2.1 - y'.2.2.2.1| + M.δη * |y.2.2.1 - y'.2.2.1| ≤ 1 / 50 * D := by
      have := mul_le_mul H.hδa c4 (abs_nonneg _) (by norm_num)
      have := mul_le_mul H.hδη c3 (abs_nonneg _) (by norm_num)
      linarith
    have p2 : |(log y.1 - log y'.1) - (y.1 - y'.1)| ≤ 1 / 50 * D :=
      hlog.trans (mul_le_mul_of_nonneg_left c1 (by norm_num))
    rw [abs_le] at hΛd p2 E4l E1l ⊢
    constructor <;> linarith [hΛd.1, hΛd.2, p2.1, p2.2, E4l.1, E4l.2, E1l.1, E1l.2]
  · -- the `ϑ` row
    simp only [Binv, Prod.snd_sub]
    rw [q1, q1', q5, q5']
    have ha := H.a_mem hyb
    have ha' := H.a_mem hyb'
    have hw := H.ws_lip ha ha'
    have hCw := H.hCw
    have hCw0 : 0 ≤ M.Cw := (abs_nonneg _).trans (H.hw_b _ ha)
    have hlogb : |log y.1 - log y'.1| ≤ |y.1 - y'.1| / (99 / 100) :=
      abs_log_sub_le (by norm_num) (by linarith) (by linarith)
    have e : y.2.2.2.2 - ((y.2.2.2.2 - M.thc / M.Z - (M.ws y.2.2.2.1 - M.ws M.ac) / M.Z +
          (y.1 - 1) + y.1 * y.2.1 / M.Z - 2 * log y.1 / M.Z) + M.E5 y - (y.1 - 1 + M.E1 y)) -
        (y'.2.2.2.2 - ((y'.2.2.2.2 - M.thc / M.Z - (M.ws y'.2.2.2.1 - M.ws M.ac) / M.Z +
          (y'.1 - 1) + y'.1 * y'.2.1 / M.Z - 2 * log y'.1 / M.Z) + M.E5 y' - (y'.1 - 1 + M.E1 y'))) =
        ((M.ws y.2.2.2.1 - M.ws y'.2.2.2.1) - ((y.1 - y'.1) * y.2.1 + y'.1 * (y.2.1 - y'.2.1)) +
          2 * (log y.1 - log y'.1)) / M.Z - (M.E5 y - M.E5 y') + (M.E1 y - M.E1 y') := by
      field_simp; ring
    rw [e]
    have r1 : |(M.ws y.2.2.2.1 - M.ws y'.2.2.2.1) - ((y.1 - y'.1) * y.2.1 + y'.1 * (y.2.1 - y'.2.1)) +
        2 * (log y.1 - log y'.1)| ≤ M.Z / 100 * D + 31 / 10 * D := by
      have u1 : |M.ws y.2.2.2.1 - M.ws y'.2.2.2.1| ≤ M.Z / 100 * D :=
        hw.trans (mul_le_mul (by linarith) c4 (abs_nonneg _) (by positivity))
      have u2 : |(y.1 - y'.1) * y.2.1| ≤ 1 / 100 * D := by
        rw [abs_mul, mul_comm (1 / 100 : ℝ)]
        exact mul_le_mul c1 b2 (abs_nonneg _) hD0
      have u3 : |y'.1 * (y.2.1 - y'.2.1)| ≤ 101 / 100 * D := by
        rw [abs_mul, abs_of_pos hl0']
        exact mul_le_mul (by linarith) c2 (abs_nonneg _) (by norm_num)
      have u4 : |2 * (log y.1 - log y'.1)| ≤ 2 * (100 / 99 * D) := by
        rw [abs_mul, abs_two]
        have : |y.1 - y'.1| / (99 / 100) ≤ 100 / 99 * D := by
          rw [div_le_iff₀ (by norm_num)]; linarith
        linarith
      have := abs_add_le ((M.ws y.2.2.2.1 - M.ws y'.2.2.2.1) -
        ((y.1 - y'.1) * y.2.1 + y'.1 * (y.2.1 - y'.2.1))) (2 * (log y.1 - log y'.1))
      have := abs_sub (M.ws y.2.2.2.1 - M.ws y'.2.2.2.1)
        ((y.1 - y'.1) * y.2.1 + y'.1 * (y.2.1 - y'.2.1))
      have := abs_add_le ((y.1 - y'.1) * y.2.1) (y'.1 * (y.2.1 - y'.2.1))
      linarith
    have r2 : |((M.ws y.2.2.2.1 - M.ws y'.2.2.2.1) - ((y.1 - y'.1) * y.2.1 + y'.1 * (y.2.1 - y'.2.1)) +
        2 * (log y.1 - log y'.1)) / M.Z| ≤ 1 / 20 * D := by
      rw [abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0]
      have : 0 ≤ (M.Z - 100) * D := mul_nonneg (by linarith) hD0
      linarith
    rw [abs_le] at r2 E5l E1l ⊢
    constructor <;> linarith [r2.1, r2.2, E5l.1, E5l.2, E1l.1, E1l.2]

/-- **Existence** of a zero of `G̃` within `20CεZ` of `y_c`. -/
theorem exists_zero (H : MatchHyp M) :
    ∃ y ∈ closedBall M.yc (20 * (M.C * M.ε * M.Z)), M.Gt y = 0 := by
  have hκ := H.κ_nonneg
  have hZ0 := H.Z_pos
  have hZ := H.hZ
  obtain ⟨r, hr⟩ : ∃ r, r = 20 * (M.C * M.ε * M.Z) := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hrZ : r ≤ 1 / M.Z := by
    have := H.κZ2
    rw [le_div_iff₀ hZ0, hr]
    nlinarith
  have hsub : closedBall M.yc r ⊆ closedBall M.yc (1 / M.Z) := closedBall_subset_closedBall hrZ
  obtain ⟨T, hT⟩ : ∃ T : V5 → V5, T = fun y => y - Binv M.c₀ (M.Gt y) := ⟨_, rfl⟩
  -- the defect at `y_c`
  have hT0 : dist (T M.yc) M.yc ≤ r / 2 := by
    obtain ⟨g1, g2, g3, g4, g5⟩ := H.Gt_yc
    obtain ⟨e1, e2, e3, e4, e5⟩ := H.E_C0 H.yc_mem
    have hc := H.hc₀
    have hκZ := H.κ_le_κZ
    have hc1 : |M.c₀ * M.E1 M.yc| ≤ 5 / 4 * (2 * (M.C * M.ε)) := by
      rw [abs_mul]; exact mul_le_mul hc e1 (abs_nonneg _) (by norm_num)
    rw [hT]
    apply dist5_le <;>
      simp only [Binv, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel_left, abs_neg, g1, g2, g3, g4, g5]
    · linarith
    · exact (abs_add_le _ _).trans (by linarith)
    · exact (abs_add_le _ _).trans (by linarith)
    · rw [abs_mul, abs_two]
      have := abs_sub (M.E4 M.yc) (M.E1 M.yc)
      linarith
    · have := abs_sub (M.E5 M.yc) (M.E1 M.yc)
      linarith
  have hTS : ∀ y ∈ closedBall M.yc r, T y ∈ closedBall M.yc r := by
    intro y hy
    rw [mem_closedBall]
    have h1 : dist (T y) (T M.yc) ≤ 1 / 2 * dist y M.yc := by
      rw [hT]; exact H.Tm_contract (hsub hy) (hsub (mem_closedBall_self hr0))
    have h2 : dist y M.yc ≤ r := hy
    calc dist (T y) M.yc ≤ dist (T y) (T M.yc) + dist (T M.yc) M.yc := dist_triangle _ _ _
      _ ≤ 1 / 2 * r + r / 2 := add_le_add (h1.trans (by linarith)) hT0
      _ = r := by ring
  set S := closedBall M.yc r with hS
  have hSc : IsClosed S := isClosed_closedBall
  have : CompleteSpace S := hSc.completeSpace_coe
  have : Nonempty S := ⟨⟨M.yc, mem_closedBall_self hr0⟩⟩
  set Ts : S → S := fun y => ⟨T y, hTS y y.2⟩ with hTsdef
  have hcontr : ContractingWith 2⁻¹ Ts := by
    refine ⟨two_inv_lt_one, LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq]
    have := H.Tm_contract (hsub y₁.2) (hsub y₂.2)
    simp only [hTsdef, hT]
    simpa using this
  set ys := ContractingWith.fixedPoint Ts hcontr with hys
  have hfix : Ts ys = ys := ContractingWith.fixedPoint_isFixedPt hcontr
  have hval : T ys = ys := congrArg Subtype.val hfix
  rw [hT] at hval
  have hB : Binv M.c₀ (M.Gt ys) = 0 := sub_eq_self.mp hval
  exact ⟨ys, ys.2, eq_zero_of_Binv hB⟩

set_option maxHeartbeats 1000000 in
/-- **`matchv3:parameters`**: the triangular improvement at a zero. -/
theorem zero_estimates (H : MatchHyp M) {y : V5} (hy : y ∈ M.box) (h0 : M.Gt y = 0) :
    |y.1 - 1| + |y.2.2.2.1 - M.ac| ≤ 40 * (M.C * M.ε) ∧
      |y.2.1| + |y.2.2.1 - M.c₀| + |M.Z * y.2.2.2.2 - M.thc| ≤ 30 * (M.C * M.ε * M.Z) := by
  obtain ⟨q1, q2, q3, q4, q5⟩ := H.Gt_eq hy
  have z1 : (M.Gt y).1 = 0 := by rw [h0]; rfl
  have z2 : (M.Gt y).2.1 = 0 := by rw [h0]; rfl
  have z3 : (M.Gt y).2.2.1 = 0 := by rw [h0]; rfl
  have z4 : (M.Gt y).2.2.2.1 = 0 := by rw [h0]; rfl
  have z5 : (M.Gt y).2.2.2.2 = 0 := by rw [h0]; rfl
  rw [q1] at z1
  rw [q2] at z2
  rw [q3] at z3
  rw [q4] at z4
  rw [q5] at z5
  obtain ⟨E1b, E2b, E3b, E4b, E5b⟩ := H.E_C0 hy
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = M.C * M.ε := ⟨_, rfl⟩
  rw [← hκdef] at E1b E2b E3b E4b E5b ⊢
  have hκ : 0 ≤ κ := hκdef ▸ H.κ_nonneg
  have hZ0 := H.Z_pos
  have hZ := H.hZ
  have hκZ : κ ≤ κ * M.Z := le_mul_of_one_le_right hκ H.Z_one
  obtain ⟨hl1, hl2⟩ := H.lam_bounds hy
  have hl0 : 0 < y.1 := by linarith
  have hc := H.hc₀
  -- (i) `λ`
  have hla1 : |y.1 - 1| ≤ 2 * κ := by
    have : y.1 - 1 = -M.E1 y := by linarith
    rw [this, abs_neg]; exact E1b
  -- (ii) `s`
  have hs : |y.2.1| ≤ 4 * (κ * M.Z) := by
    have e : y.1 * y.2.1 = M.c₀ * (y.1 - 1) - M.E2 y := by linarith
    have h1 : |y.1 * y.2.1| ≤ 5 / 4 * (2 * κ) + κ * M.Z := by
      rw [e]
      have := abs_sub (M.c₀ * (y.1 - 1)) (M.E2 y)
      have h2 : |M.c₀ * (y.1 - 1)| ≤ 5 / 4 * (2 * κ) := by
        rw [abs_mul]; exact mul_le_mul hc hla1 (abs_nonneg _) (by norm_num)
      linarith
    rw [abs_mul, abs_of_pos hl0] at h1
    have h3 : 9 / 10 * |y.2.1| ≤ y.1 * |y.2.1| := mul_le_mul_of_nonneg_right hl1 (abs_nonneg _)
    linarith
  -- (iii) `η_z`
  obtain ⟨hh1, hh2⟩ := H.hh_bounds hy
  obtain ⟨hm1, hm2⟩ := H.mm_bounds hy
  have hh0 : 0 < M.hh y := by nlinarith
  have hm0 : 0 < M.mm y := by nlinarith
  have hlogb : |log (M.hh y) - log (M.mm y)| ≤ 5 * κ := by
    have e : M.Z * (log (M.hh y) - log (M.mm y)) = -M.E3 y := by linarith
    have h1 : M.Z * |log (M.hh y) - log (M.mm y)| ≤ M.Z * (5 * κ) := by
      rw [← abs_of_pos hZ0, ← abs_mul, e, abs_neg, abs_of_pos hZ0]; linarith
    exact le_of_mul_le_mul_left h1 hZ0
  have hhm : |M.hh y - M.mm y| ≤ 11 / 10 * M.Z * (5 * κ) := by
    obtain ⟨b1, b2⟩ := log_sub_bounds hm0 hh0
    set ℓ := log (M.hh y) - log (M.mm y) with hℓ
    have hl := abs_le.mp hlogb
    have u1 : M.hh y - M.mm y ≤ M.hh y * ℓ := by
      rw [div_le_iff₀ hh0] at b1; linarith
    have u2 : M.mm y * ℓ ≤ M.hh y - M.mm y := by
      rw [le_div_iff₀ hm0] at b2; linarith
    have u3 : M.hh y * ℓ ≤ 11 / 10 * M.Z * (5 * κ) := by
      have : M.hh y * ℓ ≤ M.hh y * (5 * κ) := mul_le_mul_of_nonneg_left hl.2 hh0.le
      have : M.hh y * (5 * κ) ≤ 11 / 10 * M.Z * (5 * κ) := mul_le_mul_of_nonneg_right hh2 (by positivity)
      linarith
    have u4 : -(11 / 10 * M.Z * (5 * κ)) ≤ M.mm y * ℓ := by
      have : M.mm y * (-(5 * κ)) ≤ M.mm y * ℓ := mul_le_mul_of_nonneg_left hl.1 hm0.le
      have : 11 / 10 * M.Z * (5 * κ) ≥ M.mm y * (5 * κ) := mul_le_mul_of_nonneg_right hm2 (by positivity)
      linarith
    rw [abs_le]; constructor <;> linarith
  have hη : |y.2.2.1 - M.c₀| ≤ 13 * (κ * M.Z) := by
    have e : y.2.2.1 - M.c₀ = (M.hh y - M.mm y) + M.c₀ * (1 - y.1) / y.1 + y.2.1 := by
      unfold MatchInputs.hh MatchInputs.mm; field_simp; ring
    rw [e]
    have h1 : |M.c₀ * (1 - y.1) / y.1| ≤ 3 * κ := by
      rw [abs_div, abs_mul, abs_of_pos hl0, div_le_iff₀ hl0, abs_sub_comm]
      have := mul_le_mul hc hla1 (abs_nonneg _) (by norm_num)
      have : 3 * κ * (9 / 10) ≤ 3 * κ * y.1 := mul_le_mul_of_nonneg_left hl1 (by positivity)
      linarith
    have := abs_add_le (M.hh y - M.mm y + M.c₀ * (1 - y.1) / y.1) (y.2.1)
    have := abs_add_le (M.hh y - M.mm y) (M.c₀ * (1 - y.1) / y.1)
    linarith
  -- (iv) `a`
  have ha := H.a_mem hy
  have hηm := H.eta_mem hy
  have hac : M.ac ∈ Icc (M.ac - 1) (M.ac + 1) := ⟨by linarith, by linarith⟩
  have hc0 : M.c₀ ∈ Icc (M.c₀ - 1) (M.c₀ + 1) := ⟨by linarith, by linarith⟩
  have hΛd := H.Λ_diff ha hac hηm hc0
  rw [H.hΛ0, sub_zero] at hΛd
  have hlog1 : |log y.1| ≤ 10 / 9 * (2 * κ) := by
    have := abs_log_sub_le (m := 9 / 10) (by norm_num) (x := 1) (y := y.1) (by norm_num) hl1
    rw [log_one, sub_zero] at this
    have h2 : |y.1 - 1| / (9 / 10) ≤ 10 / 9 * (2 * κ) := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have hΛ : |M.Λ y.2.2.2.1 y.2.2.1| ≤ 10 / 9 * (2 * κ) + 2 * κ := by
    have e : M.Λ y.2.2.2.1 y.2.2.1 = log y.1 + M.E4 y := by linarith
    rw [e]; exact (abs_add_le _ _).trans (by linarith)
  have hδa := H.hδa
  have hδa0 : 0 ≤ M.δa := (abs_nonneg _).trans (H.hΛa_b _ ha _ hηm)
  have hδη0 : 0 ≤ M.δη := (abs_nonneg _).trans (H.hΛη_b _ ha _ hηm)
  have hA : |y.2.2.2.1 - M.ac| ≤ 36 * κ := by
    have h1 : |y.2.2.2.1 - M.ac| / 2 ≤ |M.Λ y.2.2.2.1 y.2.2.1| +
        (M.δa * |y.2.2.2.1 - M.ac| + M.δη * |y.2.2.1 - M.c₀|) := by
      have := abs_sub_abs_le_abs_sub ((y.2.2.2.1 - M.ac) / 2) (-M.Λ y.2.2.2.1 y.2.2.1)
      rw [abs_neg, abs_div, abs_two, show (y.2.2.2.1 - M.ac) / 2 - -M.Λ y.2.2.2.1 y.2.2.1 =
        M.Λ y.2.2.2.1 y.2.2.1 + (y.2.2.2.1 - M.ac) / 2 by ring] at this
      linarith
    have h2 : M.δa * |y.2.2.2.1 - M.ac| ≤ 1 / 100 * |y.2.2.2.1 - M.ac| :=
      mul_le_mul_of_nonneg_right hδa (abs_nonneg _)
    have h3 : M.δη * |y.2.2.1 - M.c₀| ≤ 13 * κ := by
      have := mul_le_mul_of_nonneg_left hη hδη0
      have h4 : M.δη * (13 * (κ * M.Z)) = 13 * κ * (M.δη * M.Z) := by ring
      have h5 : 13 * κ * (M.δη * M.Z) ≤ 13 * κ * 1 :=
        mul_le_mul_of_nonneg_left H.hδηZ (by positivity)
      linarith
    linarith
  -- (v) `θ`
  have hθ : |M.Z * y.2.2.2.2 - M.thc| ≤ 8 * (κ * M.Z) := by
    have hw := H.ws_lip ha hac
    have hCw := H.hCw
    have hCw0 : 0 ≤ M.Cw := (abs_nonneg _).trans (H.hw_b _ ha)
    have e : M.Z * y.2.2.2.2 - M.thc = (M.ws y.2.2.2.1 - M.ws M.ac) - M.Z * (y.1 - 1) -
        y.1 * y.2.1 + 2 * log y.1 - M.Z * M.E5 y := by
      have e5 : y.2.2.2.2 - M.thc / M.Z - (M.ws y.2.2.2.1 - M.ws M.ac) / M.Z + (y.1 - 1) +
          y.1 * y.2.1 / M.Z - 2 * log y.1 / M.Z = -M.E5 y := by linarith
      have : M.Z * (y.2.2.2.2 - M.thc / M.Z - (M.ws y.2.2.2.1 - M.ws M.ac) / M.Z + (y.1 - 1) +
          y.1 * y.2.1 / M.Z - 2 * log y.1 / M.Z) = M.Z * (-M.E5 y) := by rw [e5]
      field_simp at this
      linarith
    rw [e]
    have u1 : |M.ws y.2.2.2.1 - M.ws M.ac| ≤ M.Z / 100 * (36 * κ) :=
      hw.trans (mul_le_mul (by linarith) hA (abs_nonneg _) (by positivity))
    have u2 : |M.Z * (y.1 - 1)| ≤ M.Z * (2 * κ) := by
      rw [abs_mul, abs_of_pos hZ0]; exact mul_le_mul_of_nonneg_left hla1 hZ0.le
    have u3 : |y.1 * y.2.1| ≤ 11 / 10 * (4 * (κ * M.Z)) := by
      rw [abs_mul, abs_of_pos hl0]; exact mul_le_mul hl2 hs (abs_nonneg _) (by norm_num)
    have u4 : |2 * log y.1| ≤ 2 * (10 / 9 * (2 * κ)) := by
      rw [abs_mul, abs_two]; linarith
    have u5 : |M.Z * M.E5 y| ≤ M.Z * κ := by
      rw [abs_mul, abs_of_pos hZ0]; exact mul_le_mul_of_nonneg_left E5b hZ0.le
    have t1 := abs_sub ((M.ws y.2.2.2.1 - M.ws M.ac) - M.Z * (y.1 - 1) - y.1 * y.2.1 +
      2 * log y.1) (M.Z * M.E5 y)
    have t2 := abs_add_le ((M.ws y.2.2.2.1 - M.ws M.ac) - M.Z * (y.1 - 1) - y.1 * y.2.1)
      (2 * log y.1)
    have t3 := abs_sub ((M.ws y.2.2.2.1 - M.ws M.ac) - M.Z * (y.1 - 1)) (y.1 * y.2.1)
    have t4 := abs_sub (M.ws y.2.2.2.1 - M.ws M.ac) (M.Z * (y.1 - 1))
    have hκ100 : 100 * κ ≤ κ * M.Z := by nlinarith
    linarith
  constructor <;> linarith

/-- **Lemma `matchv3:closure` (existence and uniqueness of the matching parameters).** Under
`MatchHyp`, the five matching equations `G̃ = 0` have exactly one zero in the box; at this zero
`|λ - 1| + |a - a_c| ≤ 40Cε` and `|s| + |η_z - c₀| + |θ - θ_c| ≤ 30CεZ` (`θ = Zϑ`); and
`|y - ŷ| ≤ 10|G̃(y) - G̃(ŷ)|` for any two points of the box. -/
theorem matching_closure (H : MatchHyp M) :
    (∃! y, y ∈ M.box ∧ M.Gt y = 0) ∧
    (∀ y ∈ M.box, M.Gt y = 0 →
      |y.1 - 1| + |y.2.2.2.1 - M.ac| ≤ 40 * (M.C * M.ε) ∧
      |y.2.1| + |y.2.2.1 - M.c₀| + |M.Z * y.2.2.2.2 - M.thc| ≤ 30 * (M.C * M.ε * M.Z)) ∧
    (∀ y ∈ M.box, ∀ y' ∈ M.box, dist y y' ≤ 10 * dist (M.Gt y) (M.Gt y')) := by
  refine ⟨?_, fun y hy h0 => H.zero_estimates hy h0, fun y hy y' hy' => H.injective_bound hy hy'⟩
  obtain ⟨y, hy, h0⟩ := H.exists_zero
  have hrZ : 20 * (M.C * M.ε * M.Z) ≤ 1 / M.Z := by
    have := H.κZ2
    have hZ0 := H.Z_pos
    rw [le_div_iff₀ hZ0]
    nlinarith
  have hyb := (H.ball_facts (closedBall_subset_closedBall hrZ hy)).1
  refine ⟨y, ⟨hyb, h0⟩, fun y' ⟨hy', h0'⟩ => ?_⟩
  have := H.injective_bound hy' hyb
  rw [h0, h0', dist_self, mul_zero] at this
  exact dist_le_zero.mp this

/-- **The Jacobian has a uniformly bounded inverse**: at an interior point of the box, any
derivative `L` of `G̃` satisfies `‖v‖ ≤ 10‖Lv‖`. -/
theorem jacobian_bound (H : MatchHyp M) {y : V5} (hy : y ∈ interior M.box) {L : V5 →L[ℝ] V5}
    (hL : HasFDerivAt M.Gt L y) (v : V5) : ‖v‖ ≤ 10 * ‖L v‖ := by
  have h1 : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have h2 : HasFDerivAt M.Gt L (y + (0 : ℝ) • v) := by simpa using hL
  have hφ : HasDerivAt (fun t : ℝ => M.Gt (y + t • v)) (L v) 0 := by
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    exact h3
  have hlim := (hφ.tendsto_slope_zero_right.norm).const_mul 10
  have hc : Continuous (fun t : ℝ => y + t • v) := by fun_prop
  have hmem : M.box ∈ 𝓝 (y + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact mem_interior_iff_mem_nhds.mp hy
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), y + t • v ∈ M.box :=
    nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds hmem)
  refine ge_of_tendsto hlim ?_
  filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
  have htp : 0 < t := htpos
  have hb := H.injective_bound ht (interior_subset hy)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htp.le,
    dist_eq_norm] at hb
  simp only [zero_add, zero_smul, add_zero]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg htp.le]
  have hb' : ‖v‖ ≤ 10 * ‖M.Gt (y + t • v) - M.Gt y‖ / t := (le_div_iff₀' htp).mpr hb
  calc ‖v‖ ≤ 10 * ‖M.Gt (y + t • v) - M.Gt y‖ / t := hb'
    _ = 10 * (t⁻¹ * ‖M.Gt (y + t • v) - M.Gt y‖) := by rw [div_eq_mul_inv]; ring

end MatchHyp

/-! ### From the paper's `C¹` hypothesis to the Lipschitz form -/

lemma MatchInputs.box_convex (M : MatchInputs) : Convex ℝ M.box := by
  intro x hx y hy a b ha hb hab
  have key : ∀ {u v c R : ℝ}, |u - c| ≤ R → |v - c| ≤ R → |a * u + b * v - c| ≤ R := by
    intro u v c R hu hv
    have e : a * u + b * v - c = a * (u - c) + b * (v - c) := by linear_combination c * hab
    rw [e]
    calc |a * (u - c) + b * (v - c)| ≤ a * |u - c| + b * |v - c| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left hu ha)
          (mul_le_mul_of_nonneg_left hv hb)
      _ = R := by rw [← add_mul, hab, one_mul]
  obtain ⟨x1, x2, x3, x4, x5⟩ := hx
  obtain ⟨y1, y2, y3, y4, y5⟩ := hy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  · exact key x1 y1
  · have := key (c := 0) (by simpa using x2) (by simpa using y2)
    simpa using this
  · exact key x3 y3
  · exact key x4 y4
  · exact key x5 y5

/-- The paper's hypothesis `matchv3:regional-C1` (a derivative bound on a neighborhood of the
box) implies the Lipschitz form used in `MatchHyp`. -/
theorem lipschitz_of_fderiv_le {M : MatchInputs} {g : V5 → ℝ} {g' : V5 → V5 →L[ℝ] ℝ} {K : ℝ}
    (hg : ∀ y ∈ M.box, HasFDerivAt g (g' y) y) (hb : ∀ y ∈ M.box, ‖g' y‖ ≤ K) :
    ∀ y ∈ M.box, ∀ y' ∈ M.box, |g y - g y'| ≤ K * dist y y' := by
  intro y hy y' hy'
  have := M.box_convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => (hg x hx).hasFDerivWithinAt) hb hy' hy
  rwa [Real.norm_eq_abs, ← dist_eq_norm] at this

end ThermoBlowup
