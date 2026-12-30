/-
# The block inverse of `z - 𝓛` (Lemma `centralv4:pole-count`, equation `centralv4:blockinverse`)

With `Φ_z = (z - T)⁻¹`, `Γ_z = (z - A)⁻¹`, `K_z = Γ_z(I - EΦ_z)r` and `J = (I - K_z)⁻¹`,
```
(z - 𝓛)⁻¹ = [[Φ_z + Φ_zBJΓ_zCΦ_z, Φ_zBJΓ_z], [JΓ_zCΦ_z, JΓ_z]],
```
i.e. `v = J(Γ_zg_v + Γ_zCΦ_zg_u)`, `u = Φ_z(g_u + Bv)`. `I - K_z = I - A₁A₂` is invertible exactly
when `I - S_z = I - A₂A₁` is (`A₁ = Γ_z(I - EΦ_z)√r`, `A₂ = √r`; the `AB/BA` identity).
-/
import ThermoBlowup.ThermalSplit

open Real MeasureTheory Set Filter Topology

namespace ThermoBlowup

section Block

variable {a : ℝ} {ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `K_z = Γ_z(I - EΦ_z)r` (with `r = √r√r`). -/
noncomputable def kOp (sr ME : Mult) (Γ Φ : 𝓗 →L[ℂ] 𝓗) : 𝓗 →L[ℂ] 𝓗 :=
  Γ.comp ((ContinuousLinearMap.id ℂ 𝓗 - (ME.op : 𝓗 →L[ℂ] 𝓗).comp Φ).comp
    ((sr.op : 𝓗 →L[ℂ] 𝓗).comp sr.op))

/-- `A₁ = Γ_z(I - EΦ_z)√r`. -/
noncomputable def aOne (sr ME : Mult) (Γ Φ : 𝓗 →L[ℂ] 𝓗) : 𝓗 →L[ℂ] 𝓗 :=
  Γ.comp ((ContinuousLinearMap.id ℂ 𝓗 - (ME.op : 𝓗 →L[ℂ] 𝓗).comp Φ).comp sr.op)

lemma kOp_eq (sr ME : Mult) (Γ Φ : 𝓗 →L[ℂ] 𝓗) :
    kOp sr ME Γ Φ = aOne sr ME Γ Φ * (sr.op : 𝓗 →L[ℂ] 𝓗) := rfl

lemma schurOp_eq (sr ME : Mult) (Γ Φ : 𝓗 →L[ℂ] 𝓗) :
    schurOp sr ME Γ Φ = (sr.op : 𝓗 →L[ℂ] 𝓗) * aOne sr ME Γ Φ := rfl

/-- **`I - K_z` is invertible when `I - S_z` is** (the `AB/BA` identity, `jacobson_inverse`). -/
theorem kOp_inverse_of_schur (sr ME : Mult) (Γ Φ : 𝓗 →L[ℂ] 𝓗) {J : 𝓗 →L[ℂ] 𝓗}
    (h1 : (1 - schurOp sr ME Γ Φ) * J = 1) (h2 : J * (1 - schurOp sr ME Γ Φ) = 1) :
    (1 - kOp sr ME Γ Φ) * (1 + aOne sr ME Γ Φ * J * sr.op) = 1 ∧
      (1 + aOne sr ME Γ Φ * J * sr.op) * (1 - kOp sr ME Γ Φ) = 1 := by
  rw [schurOp_eq] at h1 h2
  rw [kOp_eq]
  exact jacobson_inverse h1 h2

variable (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Vm β γ ρ sr ME : Mult)
  (hβ : ∀ u : Lp ℂ 2 (ouMeasure a), β.op u = (-(ν : ℂ)) • sr.op (sr.op u))
  (hγ : ∀ u : Lp ℂ 2 (ouMeasure a), γ.op u = (ν : ℂ)⁻¹ • ME.op u)
  (hρ : ∀ u : Lp ℂ 2 (ouMeasure a), ρ.op u = sr.op (sr.op u))
  (z : ℂ) (Γ Φ : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))
  (hΓm : ∀ g, Γ g ∈ ouDomain ha)
  (hΓi : ∀ g, z • Γ g - ouGen ha ⟨Γ g, hΓm g⟩ = g)
  (hΦm : ∀ g, Φ g ∈ ouDomain ha)
  (hΦi : ∀ g, z • Φ g - commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound ⟨Φ g, hΦm g⟩ = g)

include hβ hγ hρ hΓi hΦi in
/-- **The block inverse** (equation `centralv4:blockinverse`): if `J` inverts `I - K_z` on the right,
then `v = J(Γ_zg_v + Γ_zCΦ_zg_u)`, `u = Φ_z(g_u + Bv)` lie in the domain and solve
`(z - 𝓛)(u, v) = (g_u, g_v)`. -/
theorem coupled_block_inverse {J : 𝓗 →L[ℂ] 𝓗} (hJ : (1 - kOp sr ME Γ Φ) * J = 1) (gu gv : 𝓗) :
    ∃ hm : (Φ (gu + β.op (J (Γ gv + Γ (γ.op (Φ gu))))), J (Γ gv + Γ (γ.op (Φ gu)))) ∈
        (ouDomain ha).prod (ouDomain ha),
      z • ((Φ (gu + β.op (J (Γ gv + Γ (γ.op (Φ gu))))), J (Γ gv + Γ (γ.op (Φ gu)))) : 𝓗 × 𝓗) -
        coupledOp ha hν1 hν2 Vm β γ ρ ⟨_, hm⟩ = (gu, gv) := by
  set w₀ := Γ gv + Γ (γ.op (Φ gu)) with hw₀
  set v := J w₀ with hv
  set u := Φ (gu + β.op v) with hu
  -- `v = K v + w₀`
  have hKv : v - kOp sr ME Γ Φ v = w₀ := by
    have := congrArg (fun A : 𝓗 →L[ℂ] 𝓗 => A w₀) hJ
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.one_apply] at this
    exact this
  set q := sr.op (sr.op v) - ME.op (Φ (sr.op (sr.op v))) with hq
  have hKv' : kOp sr ME Γ Φ v = Γ q := rfl
  have hvΓ : v = Γ (q + gv + γ.op (Φ gu)) := by
    rw [map_add, map_add, ← hKv']
    rw [hw₀] at hKv
    linear_combination (norm := module) hKv
  have hvm : v ∈ ouDomain ha := by rw [hvΓ]; exact hΓm _
  have hum : u ∈ ouDomain ha := hΦm _
  refine ⟨Submodule.mem_prod.mpr ⟨hum, hvm⟩, ?_⟩
  have hν0 : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  refine Prod.ext ?_ ?_
  · show z • u - (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound ⟨u, hum⟩ + β.op v) = gu
    have h1 := hΦi (gu + β.op v)
    have e : (⟨u, hum⟩ : ouDomain ha) = ⟨Φ (gu + β.op v), hΦm _⟩ := rfl
    rw [e]
    linear_combination (norm := module) h1
  · show z • v - (ouGen ha ⟨v, hvm⟩ + (γ.op u + ρ.op v)) = gv
    have h2 := hΓi (q + gv + γ.op (Φ gu))
    have e : (⟨v, hvm⟩ : ouDomain ha) = ⟨Γ (q + gv + γ.op (Φ gu)), hΓm _⟩ := Subtype.ext hvΓ
    rw [e]
    -- `γu = γΦgu + γΦBv = γΦgu - EΦ√r√rv`
    have hγu : γ.op u = γ.op (Φ gu) - ME.op (Φ (sr.op (sr.op v))) := by
      rw [hu, map_add, map_add, hβ, map_smul, map_smul, hγ (Φ (sr.op (sr.op v))), smul_smul,
        neg_mul, mul_inv_cancel₀ hν0, neg_one_smul, ← sub_eq_add_neg]
    rw [hγu, hρ]
    rw [show z • v = z • Γ (q + gv + γ.op (Φ gu)) by rw [← hvΓ]]
    linear_combination (norm := module) h2 + hq

end Block

end ThermoBlowup
