module

public import DiskCovering.N19.Lower.Classification.HexagonPolar

@[expose] public section

/-! The three angles of the actual alternating central triangle.  Two
successive positive original increments stay below pi, so their continuous
polar lift is exactly the unoriented angle of those actual endpoints. -/

namespace DiskCovering.N19.Lower.Residual.Hexagon.CentralTurns
open DiskCovering.Geometry.Basic (length)

open Classification.Model Classification.HexagonFaces Classification.HexagonPolar
noncomputable section

theorem vertex_polar_le_six (base : ScalarBase) {ρ : ℝ} (raw : RawCircle ρ)
    (hk : raw.k = 6) (start : Fin 6) (reverse : Bool) (n : ℕ) (hn : n ≤ 6) :
    vertex raw hk start reverse (indexAt n) = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint
      (length (vertex raw hk start reverse (indexAt n)))
      (phase raw hk start reverse n) := by
  by_cases hn' : n < 6
  · have hi : indexAt n = (⟨n,hn'⟩ : Fin 6) := Fin.ext (Nat.mod_eq_of_lt hn')
    simpa only [hi,vertex_length] using vertex_polar raw hk start reverse (⟨n,hn'⟩ : Fin 6)
  · have he : n = 6 := by omega
    subst n
    rw [show indexAt 6 = (0 : Fin 6) by decide,
      phase_six base raw hk start reverse, vertex_length, vertex_zero]
    simp [DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint]

theorem two_step_angle (base : ScalarBase) {ρ : ℝ} (raw : RawCircle ρ)
    (hhex : HexagonFamily raw) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (n : ℕ) (hn : n ≤ 4) :
    DiskCovering.Geometry.Basic.VectorAngle.angle (vertex raw hk start reverse (indexAt n))
      (vertex raw hk start reverse (indexAt (n+2))) ∈
        Set.Ioo (0 : ℝ) (6*Real.pi/7) ∧
    DiskCovering.Geometry.Basic.VectorAngle.angle (vertex raw hk start reverse (indexAt n))
      (vertex raw hk start reverse (indexAt (n+2))) =
        phase raw hk start reverse (n+2)-phase raw hk start reverse n := by
  have he : phase raw hk start reverse (n+2)-phase raw hk start reverse n =
      2*Real.pi*(turn raw hk start reverse (indexAt n)+
        turn raw hk start reverse (indexAt (n+1))) := by
    rw [show n+2=(n+1)+1 by omega,phase_succ,phase_succ]
    ring
  have h₁ := Classification.HexagonTurns.signedEdge_mem base raw hhex
    (edgeIndex raw hk start reverse (indexAt n))
  have h₂ := Classification.HexagonTurns.signedEdge_mem base raw hhex
    (edgeIndex raw hk start reverse (indexAt (n+1)))
  have hdelta : phase raw hk start reverse (n+2)-phase raw hk start reverse n ∈
      Set.Ioo (0 : ℝ) (6*Real.pi/7) := by
    rw [he]
    refine ⟨mul_pos (by positivity) (add_pos h₁.1 h₂.1), ?_⟩
    have h := mul_lt_mul_of_pos_left (add_lt_add h₁.2 h₂.2)
      (show (0 : ℝ) < 2*Real.pi by positivity)
    dsimp only [turn]
    nlinarith
  have hp : 0 < length (vertex raw hk start reverse (indexAt n)) := by
    rw [vertex_length]
    exact radial_pos raw hk start reverse _
  have hq : 0 < length (vertex raw hk start reverse (indexAt (n+2))) := by
    rw [vertex_length]
    exact radial_pos raw hk start reverse _
  have hv := DiskCovering.Geometry.Basic.SignedAngle.value_of_polar_lifts hp hq
    (vertex_polar_le_six base raw hk start reverse n (by omega))
    (vertex_polar_le_six base raw hk start reverse (n+2) (by omega))
    ⟨by linarith [hdelta.1,Real.pi_pos], by linarith [hdelta.2,Real.pi_pos]⟩
  have ha : DiskCovering.Geometry.Basic.VectorAngle.angle (vertex raw hk start reverse (indexAt n))
      (vertex raw hk start reverse (indexAt (n+2))) =
        phase raw hk start reverse (n+2)-phase raw hk start reverse n := by
    rw [← DiskCovering.Geometry.Basic.SignedAngle.abs_value,hv,abs_of_pos hdelta.1]
  exact ⟨ha.symm ▸ hdelta,ha⟩

theorem triangle_angle_facts (base : ScalarBase) {ρ : ℝ} (raw : RawCircle ρ)
    (hhex : HexagonFamily raw) (hk : raw.k = 6) (start : Fin 6) (reverse : Bool) :
    let v := vertex raw hk start reverse
    DiskCovering.Geometry.Basic.VectorAngle.angle (v 0) (v 2) < 6*Real.pi/7 ∧
    DiskCovering.Geometry.Basic.VectorAngle.angle (v 2) (v 4) < 6*Real.pi/7 ∧
    DiskCovering.Geometry.Basic.VectorAngle.angle (v 4) (v 0) < 6*Real.pi/7 ∧
    DiskCovering.Geometry.Basic.VectorAngle.angle (v 0) (v 2)+DiskCovering.Geometry.Basic.VectorAngle.angle (v 2) (v 4)+
      DiskCovering.Geometry.Basic.VectorAngle.angle (v 4) (v 0) = 2*Real.pi := by
  dsimp only
  have h₀ := two_step_angle base raw hhex hk start reverse 0 (by norm_num)
  have h₂ := two_step_angle base raw hhex hk start reverse 2 (by norm_num)
  have h₄ := two_step_angle base raw hhex hk start reverse 4 (by norm_num)
  norm_num [indexAt] at h₀ h₂ h₄ ⊢
  refine ⟨h₀.1.2,h₂.1.2,h₄.1.2,?_⟩
  rw [h₀.2,h₂.2,h₄.2,phase_six base raw hk start reverse,phase_zero]
  ring

end
end DiskCovering.N19.Lower.Residual.Hexagon.CentralTurns
