module

public import DiskCovering.N19.Lower.Energy.Scalar.RawTriangleCapacity
public import DiskCovering.N19.Lower.Energy.Scalar.B14Finite

@[expose] public section

/-!
The six actual principal increments are positive and their sum is one
turn.  Erasing a nonpositive edge leaves five distinct original owners;
the actual strict responsibility sum and the common F tangent contradict
positive winding.  An ear is separated from the origin by the positive
dot product with its actual middle vertex.
-/

namespace DiskCovering.N19.Lower.Classification.HexagonTurns
open DiskCovering.Geometry.Basic (dot dot_comm dot_self length_sq)

open DiskCovering.N19.Lower.Classification.Model DiskCovering.N19.Lower.Energy.Scalar.RawTriangleCapacity
open scoped BigOperators
noncomputable section

theorem signedEdge_le_F {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    signedEdge raw j ≤ F (raw.arc (raw.supportOwner j)) := by
  have h := DiskCovering.Energy.SupportCapacity.AngleIncrement.signedIncrement_le_angle
    (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.cycleNode_pos raw j) (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.cycleNode_pos raw (raw.next j))
  have hdiv := div_le_div_of_nonneg_right h (show 0 ≤ 2 * Real.pi by positivity)
  exact hdiv.trans (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.edge_F raw j)

theorem edge_F_zero (base : ScalarBase) {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    F (raw.arc (raw.supportOwner j)) ≤ F 0 :=
  base.F_antitone ⟨le_rfl, base.A_pos.le⟩
    (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw _) (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw _).1

theorem signedEdge_lt (base : ScalarBase) {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    signedEdge raw j < 3 / 14 :=
  ((signedEdge_le_F raw j).trans (edge_F_zero base raw j)).trans_lt base.F_zero

theorem winding_one (base : ScalarBase) {ρ : ℝ} (raw : RawCircle ρ)
    (hk : raw.k = 6) : raw.winding = 1 := by
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => (signedEdge_le_F raw j).trans (edge_F_zero base raw j))
  simp only [sum_signedEdge, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hk] at hsum
  norm_num at hsum
  have hlt : (raw.winding : ℝ) < 2 := by linarith [base.F_zero]
  have hnat : raw.winding < 2 := by exact_mod_cast hlt
  have := raw.winding_pos
  omega

theorem signedEdge_pos (base : ScalarBase) {ρ : ℝ} (raw : RawCircle ρ)
    (hB : raw.B = 13) (hk : raw.k = 6) (hK : raw.supportCount = 6)
    (j : Fin raw.k) : 0 < signedEdge raw j := by
  classical
  by_contra hbad
  have hnonpos : signedEdge raw j ≤ 0 := le_of_not_gt hbad
  let s : Finset (Fin raw.k) := Finset.univ.erase j
  have hcard : s.card = 5 := by
    simp only [s, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin, hk]
  have hinj := DiskCovering.N19.Lower.Energy.Scalar.B14Finite.owner_injective raw (hK.trans hk.symm)
  have howners : (s.image raw.supportOwner).card = 5 :=
    (Finset.card_image_of_injective s hinj).trans hcard
  have harc := DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.selected_arc_strict raw (s.image raw.supportOwner)
    (by rw [howners, hB]; norm_num)
  rw [Finset.sum_image hinj.injOn, howners, hB] at harc
  have hpay (i : Fin raw.k) : signedEdge raw i ≤
      5 / 12 - 3 * A / 2 - (3 / 2) * raw.arc (raw.supportOwner i) := by
    have h := (signedEdge_le_F raw i).trans
      (base.F_tangent _ (DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.arc_mem raw _))
    nlinarith
  have hsum := Finset.sum_le_sum (s := s) (fun i _ => hpay i)
  have hformula : (∑ i ∈ s,
      (5 / 12 - 3 * A / 2 - (3 / 2) * raw.arc (raw.supportOwner i))) =
      5 * (5 / 12 - 3 * A / 2) - (3 / 2) * ∑ i ∈ s, raw.arc (raw.supportOwner i) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      hcard, nsmul_eq_mul]
    ring
  rw [hformula] at hsum
  have hsplit := Finset.sum_erase_add Finset.univ (signedEdge raw) (Finset.mem_univ j)
  change (∑ i ∈ s, signedEdge raw i) + signedEdge raw j = _ at hsplit
  have hwind := one_le_sum_signedEdge raw
  have hA := base.A_lt
  norm_num at harc
  linarith

theorem signedEdge_mem (base : ScalarBase) {ρ : ℝ} (raw : RawCircle ρ)
    (hhex : HexagonFamily raw) (j : Fin raw.k) :
    signedEdge raw j ∈ Set.Ioo (0 : ℝ) (3 / 14) :=
  ⟨signedEdge_pos base raw hhex.1 hhex.2.2.1 hhex.2.2.2 j,
    signedEdge_lt base raw j⟩

theorem consecutive_dot_pos (base : ScalarBase) {ρ : ℝ} (raw : RawCircle ρ)
    (j : Fin raw.k) : 0 < dot (raw.cycleNode j) (raw.cycleNode (raw.next j)) := by
  have hcap := (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.edge_F raw j).trans (edge_F_zero base raw j)
  have hview : DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.viewShare
      (raw.cycleNode j) (raw.cycleNode (raw.next j)) < 3 / 14 := hcap.trans_lt base.F_zero
  have hangle : DiskCovering.Geometry.Basic.VectorAngle.angle (raw.cycleNode j) (raw.cycleNode (raw.next j)) < Real.pi / 2 := by
    have hh := (div_lt_iff₀ (show 0 < 2 * Real.pi by positivity)).mp hview
    nlinarith [Real.pi_pos]
  have hcos := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc (raw.cycleNode j)
        (raw.cycleNode (raw.next j))).1, Real.pi_pos], hangle⟩
  rw [DiskCovering.Geometry.Basic.VectorAngle.gram]
  exact mul_pos (mul_pos (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.cycleNode_pos raw j)
    (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.cycleNode_pos raw (raw.next j))) hcos

/-- An open half-plane test for the original ordered face.  The weights
are the original positive origin-face weights, in their original order. -/
theorem no_positive_origin_weights {m : ℕ} (sites : Fin m → Point) (f : Face m)
    (n : Point) (hpos : ∀ i ∈ faceVertices f, 0 < dot n (sites i)) :
    ¬ ∃ l₁ l₂ l₃ : ℝ, 0 < l₁ ∧ 0 < l₂ ∧ 0 < l₃ ∧
      l₁ + l₂ + l₃ = 1 ∧
      l₁ * (sites f.1).1 + l₂ * (sites f.2.1).1 + l₃ * (sites f.2.2).1 = 0 ∧
      l₁ * (sites f.1).2 + l₂ * (sites f.2.1).2 + l₃ * (sites f.2.2).2 = 0 := by
  rintro ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃, _hs, hx, hy⟩
  have h₁ := mul_pos hl₁ (hpos f.1 (by simp [faceVertices]))
  have h₂ := mul_pos hl₂ (hpos f.2.1 (by simp [faceVertices]))
  have h₃ := mul_pos hl₃ (hpos f.2.2 (by simp [faceVertices]))
  have hzero : l₁ * dot n (sites f.1) + l₂ * dot n (sites f.2.1) +
      l₃ * dot n (sites f.2.2) = 0 := by
    unfold dot
    nlinarith [congrArg (fun x : ℝ => n.1 * x) hx,
      congrArg (fun x : ℝ => n.2 * x) hy]
  linarith

theorem ear_no_origin (base : ScalarBase) {ρ : ℝ} (raw : RawCircle ρ)
    (j : Fin raw.k) (f : Face (raw.B + raw.I))
    (hf : faceVertices f = {raw.cycleSiteIndex j,
      raw.cycleSiteIndex (raw.next j), raw.cycleSiteIndex (raw.next (raw.next j))}) :
    ¬ ∃ l₁ l₂ l₃ : ℝ, 0 < l₁ ∧ 0 < l₂ ∧ 0 < l₃ ∧
      l₁ + l₂ + l₃ = 1 ∧
      l₁ * (raw.sites f.1).1 + l₂ * (raw.sites f.2.1).1 + l₃ * (raw.sites f.2.2).1 = 0 ∧
      l₁ * (raw.sites f.1).2 + l₂ * (raw.sites f.2.1).2 + l₃ * (raw.sites f.2.2).2 = 0 := by
  apply no_positive_origin_weights raw.sites f (raw.cycleNode (raw.next j))
  intro i hi
  rw [hf] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · change 0 < dot (raw.cycleNode (raw.next j)) (raw.cycleNode j)
    rw [dot_comm]
    exact consecutive_dot_pos base raw j
  · change 0 < dot (raw.cycleNode (raw.next j)) (raw.cycleNode (raw.next j))
    rw [dot_self, ← length_sq]
    exact sq_pos_of_pos (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.cycleNode_pos raw (raw.next j))
  · exact consecutive_dot_pos base raw (raw.next j)

end
end DiskCovering.N19.Lower.Classification.HexagonTurns
