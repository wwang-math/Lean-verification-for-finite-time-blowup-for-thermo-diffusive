import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Lemma `fimiv7:Farow`: the inverse transforms of the multipliers `(fimiv7:Famultipliers)`

The three output multipliers of the first term of the resolvent of the source `(F_a, 0)`, `z/((z + P)(z − 2a))`,
`P/((z + P)(z − 2a))` and `zP/((z + P)(z − 2a))`, are the transforms on the imaginary axis of finite combinations of
`−1_{t<0}e^{2at}` and `1_{t>0}e^{−Pt}`, with no atom (supplement to `FinA1.lean`).
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.Final

/-- The kernel `c₁ 1_{t > 0} e^{−Pt} − c₂ 1_{t < 0} e^{2at}`. -/
noncomputable def twoSidedExp (a P : ℝ) (c₁ c₂ : ℂ) (t : ℝ) : ℂ :=
  if 0 < t then c₁ * Complex.exp (-((P : ℂ) * t)) else -(c₂ * Complex.exp (2 * (a : ℂ) * t))

/-- The transform of `c₁ 1_{t > 0} e^{−Pt} − c₂ 1_{t < 0} e^{2at}` at `z = iξ` is `c₁/(z + P) + c₂/(z − 2a)`. -/
theorem twoSidedExp_transform {a P : ℝ} (ha : 0 < a) (hP : 0 < P) (c₁ c₂ : ℂ) (ξ : ℝ) :
    let z : ℂ := Complex.I * (ξ : ℂ)
    Integrable (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) * twoSidedExp a P c₁ c₂ t) ∧
    (∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) * twoSidedExp a P c₁ c₂ t) =
      c₁ / (z + (P : ℂ)) + c₂ / (z - (2 * a : ℂ)) := by
  intro z
  have hz : z.re = 0 := by simp [z]
  have h1 : ∀ t ∈ Ioi (0 : ℝ), Complex.exp (-(z * (t : ℂ))) * twoSidedExp a P c₁ c₂ t =
      c₁ * Complex.exp (-(z + P) * (t : ℂ)) := by
    intro t ht
    unfold twoSidedExp
    rw [if_pos (mem_Ioi.mp ht), mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  have h2 : ∀ t ∈ Iic (0 : ℝ), Complex.exp (-(z * (t : ℂ))) * twoSidedExp a P c₁ c₂ t =
      -c₂ * Complex.exp ((2 * a - z) * (t : ℂ)) := by
    intro t ht
    unfold twoSidedExp
    rw [if_neg (not_lt.mpr (mem_Iic.mp ht)), mul_neg, mul_left_comm, ← Complex.exp_add, neg_mul]
    congr 3; ring
  have hre1 : (-(z + P)).re < 0 := by simp [hz, hP]
  have hre2 : 0 < (2 * (a : ℂ) - z).re := by simp [hz, ha]
  have i1 : IntegrableOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) * twoSidedExp a P c₁ c₂ t) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_complex_Ioi hre1 0).const_mul c₁)
      (fun t ht => (h1 t ht).symm) measurableSet_Ioi
  have i2 : IntegrableOn (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) * twoSidedExp a P c₁ c₂ t) (Iic 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_complex_Iic hre2 0).const_mul (-c₂))
      (fun t ht => (h2 t ht).symm) measurableSet_Iic
  have hint : Integrable (fun t : ℝ => Complex.exp (-(z * (t : ℂ))) * twoSidedExp a P c₁ c₂ t) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact i2.union i1
  refine ⟨hint, ?_⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi i2 i1, setIntegral_congr_fun measurableSet_Iic h2,
    setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul, integral_const_mul,
    integral_exp_mul_complex_Iic hre2, integral_exp_mul_complex_Ioi hre1]
  have hne1 : z + (P : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hz] at this; exact hP.ne' this
  have hne2 : z - 2 * (a : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hz] at this; exact ha.ne' this
  have hne2' : 2 * (a : ℂ) - z ≠ 0 := by
    intro h; exact hne2 (by rw [← neg_eq_zero, neg_sub]; exact h)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring

/-- **The inverse transforms of the three multipliers `(fimiv7:Famultipliers)`**: they are the finite combinations
`κ_W = P/(P + 2a) 1_{t>0} e^{−Pt} − 2a/(P + 2a) 1_{t<0} e^{2at}`,
`κ_k = −P/(P + 2a) 1_{t>0} e^{−Pt} − P/(P + 2a) 1_{t<0} e^{2at}` and `κ_{k'} = P κ_W` of `1_{t>0} e^{−Pt}` and
`−1_{t<0} e^{2at}`, which are integrable functions, so there is no atom. -/
theorem Famultipliers_inverse_transforms {a P : ℝ} (ha : 0 < a) (hP : 0 < P) (ξ : ℝ) :
    let z : ℂ := Complex.I * (ξ : ℂ)
    let κW := twoSidedExp a P (P / (P + 2 * a)) (2 * a / (P + 2 * a))
    let κk := twoSidedExp a P (-(P / (P + 2 * a))) (P / (P + 2 * a))
    let κk' := twoSidedExp a P (P * (P / (P + 2 * a))) (P * (2 * a / (P + 2 * a)))
    (∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) * κW t) = z / ((z + P) * (z - 2 * a)) ∧
    (∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) * κk t) = P / ((z + P) * (z - 2 * a)) ∧
    (∫ t : ℝ, Complex.exp (-(z * (t : ℂ))) * κk' t) = z * P / ((z + P) * (z - 2 * a)) := by
  intro z κW κk κk'
  have hz : z.re = 0 := by simp [z]
  have hne1 : z + (P : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hz] at this; exact hP.ne' this
  have hne2 : z - 2 * (a : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hz] at this; exact ha.ne' this
  have hne3 : (P : ℂ) + 2 * a ≠ 0 := by
    have h : (0 : ℝ) < P + 2 * a := by positivity
    exact_mod_cast h.ne'
  refine ⟨?_, ?_, ?_⟩
  · refine ((twoSidedExp_transform ha hP _ _ ξ).2).trans ?_
    change _ / (z + (P : ℂ)) + _ / (z - (2 * a : ℂ)) = _
    field_simp
    ring
  · refine ((twoSidedExp_transform ha hP _ _ ξ).2).trans ?_
    change _ / (z + (P : ℂ)) + _ / (z - (2 * a : ℂ)) = _
    field_simp
    ring
  · refine ((twoSidedExp_transform ha hP _ _ ξ).2).trans ?_
    change _ / (z + (P : ℂ)) + _ / (z - (2 * a : ℂ)) = _
    field_simp
    ring

end ThermoBlowup.Dyn.Final
