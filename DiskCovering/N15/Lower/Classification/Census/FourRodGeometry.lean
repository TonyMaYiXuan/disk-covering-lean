module

public import DiskCovering.N15.Lower.Classification.Census.Difference
public import DiskCovering.N15.Lower.Classification.Constants

@[expose] public section

/-! Four-rod constraints from the actual auxiliary realization.

The intermediate point in each face is that face's own witness.  A single
shared family of 43 points supplies the entire four-edge path.
-/
namespace DiskCovering.N15.Lower.Classification.Census

open Geometry.UnitDiskVoronoi

private theorem sqDist_comm (p q : Point) : sqDist p q = sqDist q p := by
  unfold sqDist
  ring

private theorem four_squares (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

theorem four_segment_sqDist (p0 p1 p2 p3 p4 : Point) (r : ℝ)
    (h01 : sqDist p0 p1 ≤ r^2) (h12 : sqDist p1 p2 ≤ r^2)
    (h23 : sqDist p2 p3 ≤ r^2) (h34 : sqDist p3 p4 ≤ r^2) :
    sqDist p0 p4 ≤ 16*r^2 := by
  have hx := four_squares (p0.1-p1.1) (p1.1-p2.1) (p2.1-p3.1) (p3.1-p4.1)
  have hy := four_squares (p0.2-p1.2) (p1.2-p2.2) (p2.2-p3.2) (p3.2-p4.2)
  dsimp [sqDist] at *
  nlinarith

theorem boundary_rod_left (m : Model) (i : Nat) (hi : i < m.B) :
    (i, m.B+i) ∈ m.rods := by
  have h : (i,m.B+i) ∈ (List.range m.B).map (fun j => (j,m.B+j)) :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  simp only [DiskCovering.N15.Lower.Classification.Model.rods,List.mem_append]
  tauto

theorem boundary_rod_right (m : Model) (i : Nat) (hi : i < m.B) :
    (i, m.B+(i+1)%m.B) ∈ m.rods := by
  have h : (i,m.B+(i+1)%m.B) ∈
      (List.range m.B).map (fun j => (j,m.B+(j+1)%m.B)) :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  simp only [DiskCovering.N15.Lower.Classification.Model.rods,List.mem_append]
  tauto

theorem witness_rod (m : Model) (f : Face) (j v : Nat)
    (hf : (f,j) ∈ m.faces.zipIdx) (hv : v ∈ f.vertices) :
    (m.B+15+j,m.B+v) ∈ m.rods := by
  have h : (m.B+15+j,m.B+v) ∈ m.faces.zipIdx.flatMap
      (fun (g,k) => g.vertices.map (fun w => (m.B+15+k,m.B+w))) := by
    exact List.mem_flatMap.mpr ⟨(f,j),hf,List.mem_map.mpr ⟨v,hv,rfl⟩⟩
  simp only [DiskCovering.N15.Lower.Classification.Model.rods,List.mem_append]
  tauto

theorem boundary_rod (m : Model) (i v : Nat) (hi : i < m.B)
    (hv : v ∈ [i,(i+1)%m.B]) : (i,m.B+v) ∈ m.rods := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with h | h
  · subst v
    exact boundary_rod_left m i hi
  · subst v
    exact boundary_rod_right m i hi

theorem anchorsLinked_witness (m : Model) (i j : Nat)
    (h : anchorsLinked m i j = true) :
    ∃ a ∈ [i,(i+1)%m.B], ∃ b ∈ [j,(j+1)%m.B], outerAdjacent m a b = true := by
  simp only [anchorsLinked,Bool.or_eq_true,or_assoc] at h
  rcases h with h | h | h | h
  · exact ⟨i,by simp,j,by simp,h⟩
  · exact ⟨i,by simp,(j+1)%m.B,by simp,h⟩
  · exact ⟨(i+1)%m.B,by simp,j,by simp,h⟩
  · exact ⟨(i+1)%m.B,by simp,(j+1)%m.B,by simp,h⟩

/-- The exact necessary chord bound read by `signature`, without assuming
that a combinatorial graph key represents the actual covering. -/
theorem linked_anchors_sqDist {m : Model} {p : Nat → Point} {r : ℝ}
    (hrods : RodBounds m p r) (i j : Nat) (hi : i < m.B) (hj : j < m.B)
    (hlink : anchorsLinked m i j = true) : sqDist (p i) (p j) ≤ 16*r^2 := by
  obtain ⟨a,ha,b,hb,hab⟩ := anchorsLinked_witness m i j hlink
  have hia := hrods _ (boundary_rod m i a hi ha)
  have hjb := hrods _ (boundary_rod m j b hj hb)
  have hbj : sqDist (p (m.B+b)) (p j) ≤ r^2 := by
    rw [sqDist_comm]
    exact hjb
  have hsame : outerAdjacent m a b = true := hab
  simp only [outerAdjacent,Bool.or_eq_true,decide_eq_true_eq] at hsame
  rcases hsame with hab | hface
  · subst b
    apply four_segment_sqDist (p i) (p (m.B+a)) (p (m.B+a)) (p (m.B+a)) (p j) r
      hia ?_ ?_ hbj <;> simp [sqDist, sq_nonneg r]
  · obtain ⟨⟨f,k⟩,hfk,hvertices⟩ := List.any_eq_true.mp hface
    have hvertices' : a ∈ f.vertices ∧ b ∈ f.vertices := of_decide_eq_true hvertices
    have hwa := hrods _ (witness_rod m f k a hfk hvertices'.1)
    have hwb := hrods _ (witness_rod m f k b hfk hvertices'.2)
    apply four_segment_sqDist (p i) (p (m.B+a)) (p (m.B+15+k)) (p (m.B+b)) (p j) r
      hia ?_ hwb hbj
    rw [sqDist_comm]
    exact hwa

/-- A four-rod chord allows only the short arc or its complement.  The
constant is the same exact 0.21954 used in the integer signatures. -/
theorem four_rod_turn_alternative {u v r : ℝ}
    (hr0 : 0 ≤ r) (hrU : r ≤ DiskCovering.N15.Lower.Classification.radiusMajorant)
    (hspan0 : 0 ≤ v-u) (hspan1 : v-u ≤ 1)
    (hchord : sqDist (boundaryPoint u) (boundaryPoint v) ≤ 16*r^2) :
    v-u ≤ DiskCovering.N15.Lower.Classification.fourRodCap ∨ 1-DiskCovering.N15.Lower.Classification.fourRodCap ≤ v-u := by
  let a := v-u
  have ha0 : 0 ≤ a := hspan0
  have ha1 : a ≤ 1 := hspan1
  have hc0 : 0 < DiskCovering.N15.Lower.Classification.fourRodCap := by
    norm_num [DiskCovering.N15.Lower.Classification.fourRodCap, DiskCovering.N15.Lower.Classification.fourRodCapRat]
  have hcHalf : DiskCovering.N15.Lower.Classification.fourRodCap < 1/2 := by
    norm_num [DiskCovering.N15.Lower.Classification.fourRodCap, DiskCovering.N15.Lower.Classification.fourRodCapRat]
  have hs0 : 0 ≤ Real.sin (Real.pi*a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le ha0) (by nlinarith [Real.pi_pos])
  have hsq : 4*(Real.sin (Real.pi*a))^2 ≤ 16*r^2 := by
    rw [boundaryPoint_chord_sq] at hchord
    have hid : Real.pi*(u-v) = -(Real.pi*a) := by dsimp [a]; ring
    simpa only [hid,Real.sin_neg,neg_sq] using hchord
  have hs : Real.sin (Real.pi*a) ≤ 2*r := by nlinarith
  by_contra! hnot
  have hlow : DiskCovering.N15.Lower.Classification.fourRodCap ≤ a := hnot.1.le
  have hhigh : a ≤ 1-DiskCovering.N15.Lower.Classification.fourRodCap := hnot.2.le
  have hcompare : Real.sin (Real.pi*DiskCovering.N15.Lower.Classification.fourRodCap) ≤ Real.sin (Real.pi*a) := by
    by_cases hhalf : a ≤ 1/2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        (mul_le_mul_of_nonneg_left hlow Real.pi_pos.le)
    · have hsmall : 0 ≤ 1-a ∧ 1-a ≤ 1/2 := by constructor <;> linarith
      have h := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [Real.pi_pos] : -(Real.pi/2) ≤ Real.pi*DiskCovering.N15.Lower.Classification.fourRodCap)
        (by nlinarith [Real.pi_pos] : Real.pi*(1-a) ≤ Real.pi/2)
        (by nlinarith [Real.pi_pos] : Real.pi*DiskCovering.N15.Lower.Classification.fourRodCap ≤ Real.pi*(1-a))
      have hid : Real.sin (Real.pi*(1-a)) = Real.sin (Real.pi*a) := by
        rw [show Real.pi*(1-a) = Real.pi-Real.pi*a by ring,Real.sin_pi_sub]
      rwa [hid] at h
  have hstrict := DiskCovering.N15.Lower.Classification.two_radiusMajorant_lt_sin_fourRodCap
  have hbound := hs.trans (mul_le_mul_of_nonneg_left hrU (by norm_num : (0 : ℝ) ≤ 2))
  exact (not_lt_of_ge (hcompare.trans hbound)) hstrict

end DiskCovering.N15.Lower.Classification.Census
