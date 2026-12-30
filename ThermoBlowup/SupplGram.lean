import ThermoBlowup.Canon6

/-!
# Corollary `pinmodesv4:gram`: the pairing matrix

`G = I − bcᵀ` and `δ = 1 − cᵀb` "are exactly the pairing matrix and its determinant for the pinned columns
`φ_j − c_jF_a` against the original central rows".

* **`pinmodesv4_gram_pairing_final`**: `ψ_i(φ_j − c_jF_a) = G_ij`, `det G = δ`, for the named rows, columns, pin and
  scaling column of the constructed family (the estimates are `Canon.pinmodesv4_gram_canon`).
-/

open Real Complex MeasureTheory Set Filter Topology Metric
open ThermoBlowup.CentralSp ThermoBlowup.Wave2

namespace ThermoBlowup.Canon

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 1600000 in
/-- **Corollary `pinmodesv4:gram`, the pairing matrix** (paper lines 16694–16701): the rows `ψ_s, ψ_amp` are
biorthogonal to the columns `φ_s, φ_amp`; with `c_j = ℓφ_j` (the compact geometric pin) and `b_i = ψ_i(F_a)` the matrix
`G = I − bcᵀ` is the pairing matrix `ψ_i(φ_j − c_jF_a)`, and `det G = δ = 1 − cᵀb`. -/
theorem pinmodesv4_gram_pairing_final (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    {ω ω' : ℝ → ℝ} (hω : Continuous ω) (hω' : Continuous ω') (hωd : ∀ η, HasDerivAt ω (ω' η) η)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ β_min : ℝ, ∀ β₀ ≥ β_min, ∃ (ha₀ : 0 < Canon.a K K' ν β₀),
      let ψ : Fin 2 → (H2 (Canon.a K K' ν β₀) →L[ℂ] ℂ) :=
        ![Canon.psiS K K' ν β₀ hν1 hν2.le ha₀, Canon.psiA K K' ν β₀ hν1 hν2.le ha₀]
      let φ : Fin 2 → H2 (Canon.a K K' ν β₀) :=
        ![(Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)),
          (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀))]
      let F_a : H2 (Canon.a K K' ν β₀) := Canon.FaDom K K' ν β₀ β₀
      let ℓ : H2 (Canon.a K K' ν β₀) →L[ℂ] ℂ := Canon.pinDom K K' ω ν β₀ β₀
      let b : Fin 2 → ℝ := Canon.bDomRe K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀
      let c : Fin 2 → ℝ := Canon.cDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀
      let G : Matrix (Fin 2) (Fin 2) ℝ := Canon.gramMatDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀
      (∀ i j, ψ i (φ j) = if i = j then 1 else 0) ∧
      (∀ i, ψ i F_a = (b i : ℂ)) ∧ (∀ i, ℓ (φ i) = (c i : ℂ)) ∧
      G = 1 - Matrix.vecMulVec b c ∧
      (∀ i j, ψ i (φ j - ℓ (φ j) • F_a) = (G i j : ℂ)) ∧
      G.det = Canon.gramDeltaDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀ ∧
      G.det = 1 - c ⬝ᵥ b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, β1, h1⟩ := canon_centralenv_bundle hF hν1 hν2 hN₀ (K_strip := 0) (H := 6) le_rfl le_rfl
  obtain ⟨_, _, -, β2, h2⟩ := weakgaugev4_theorem_canon hF hν1 hν2 hN₀
  obtain ⟨_, _, _, _, -, -, β3, h3⟩ := ampdiagv4_cold_canon hF hν1 hν2 hN₀
  obtain ⟨_, _, -, β4, h4⟩ := ampparamv4_functional_canon hF hν1 hν2 hN₀ (ε := 1) one_pos
  obtain ⟨_, _, -, β5, h5⟩ := pinmodesv4_b_canon hF hν1 hν2 hN₀
  obtain ⟨_, _, _, _, -, -, β6, h6⟩ := pinmodesv4_theorem_canon hF hν1 hν2 hN₀ (K_strip := 0) le_rfl hω hω' hωd hωs hd₀
  refine ⟨max (max (max β1 β2) (max β3 β4)) (max β5 β6), fun β₀ hβ₀ => ?_⟩
  have g1 : β1 ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hβ₀)
  have g2 : β2 ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hβ₀)
  have g3 : β3 ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hβ₀)
  have g4 : β4 ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hβ₀)
  have g5 : β5 ≤ β₀ := (le_max_left _ _).trans ((le_max_right _ _).trans hβ₀)
  have g6 : β6 ≤ β₀ := (le_max_right _ _).trans ((le_max_right _ _).trans hβ₀)
  obtain ⟨ha₀, _, E⟩ := h1 β₀ g1
  obtain ⟨_, _, -, -, -, e1, e2, -⟩ := h2 β₀ g2
  obtain ⟨_, _, -, -, e3, -⟩ := h3 β₀ g3
  obtain ⟨_, _, -, -, e4, -⟩ := h4 β₀ g4
  obtain ⟨_, _, -, -, -, -, -, i1, i2, -⟩ := h5 β₀ g5
  obtain ⟨_, _, -, -, -, -, -, -, -, -, -, -, -, -, -, i3, -, -, i4, -⟩ := h6 β₀ g6
  have b0 : Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ (Canon.FaDom K K' ν β₀ β₀) =
      (Canon.bDomRe K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀ 0 : ℂ) := by
    rw [← e2]
    exact (Complex.ext rfl (by rw [Complex.ofReal_im]; exact i1))
  have b1 : Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (Canon.FaDom K K' ν β₀ β₀) =
      (Canon.bDomRe K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀ 1 : ℂ) := by
    rw [← e4]
    exact (Complex.ext rfl (by rw [Complex.ofReal_im]; exact i2))
  have p1 : (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)) =
      dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ β₀) := by rw [e1, dom0Incl_dom0OfDom]
  have p2 : (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)) =
      dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀) := by rw [e3, dom0Incl_dom0OfDom]
  have c0 : Canon.pinDom K K' ω ν β₀ β₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)) =
      (Canon.cDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀ 0 : ℂ) := by
    rw [p1]
    exact (Complex.ext rfl (by rw [Complex.ofReal_im]; exact i3))
  have c1 : Canon.pinDom K K' ω ν β₀ β₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)) =
      (Canon.cDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀ 1 : ℂ) := by
    rw [p2]
    exact (Complex.ext rfl (by rw [Complex.ofReal_im]; exact i4))
  refine ⟨ha₀, ?_⟩
  intro ψ φ F_a ℓ b c G
  have hbio : ∀ i j, ψ i (φ j) = if i = j then 1 else 0 := fun i j => by
    fin_cases i <;> fin_cases j
    · exact E.hψS_S
    · exact E.hψS_A
    · exact E.hψA_S
    · exact E.hψA_A
  have hb : ∀ i, ψ i F_a = (b i : ℂ) := fun i => by
    fin_cases i
    · exact b0
    · exact b1
  have hc : ∀ i, ℓ (φ i) = (c i : ℂ) := fun i => by
    fin_cases i
    · exact c0
    · exact c1
  have hG : ∀ i j, G i j = (if i = j then 1 else 0) - b i * c j := fun i j => rfl
  refine ⟨hbio, hb, hc, ?_, fun i j => ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, hG]
  · rw [map_sub, map_smul, hbio, hb, hc, hG, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  · have hδ : Canon.gramDeltaDomRe K K' ω ν N₀ β₀ hν1 hν2.le ha₀ β₀ = 1 - ∑ i : Fin 2, c i * b i := rfl
    rw [Matrix.det_fin_two, hδ, Fin.sum_univ_two, hG, hG, hG, hG]
    simp; ring
  · rw [Matrix.det_fin_two, dotProduct, Fin.sum_univ_two, hG, hG, hG, hG]
    simp; ring

end ThermoBlowup.Canon
