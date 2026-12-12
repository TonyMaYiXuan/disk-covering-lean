module

public import DiskCovering.N29.Lower.B16.ThreeOwnerPrice
public import DiskCovering.N29.Lower.B16.SmallEarGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (dot length length_sq sqNorm vsmul)
open Geometry.Radial (sqDist_swap)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.OriginalArea
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot radii turn step rim_turns)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16)
private theorem angle_triangle (p q z : Point) : Geometry.Basic.VectorAngle.angle p z≤Geometry.Basic.VectorAngle.angle p q+Geometry.Basic.VectorAngle.angle q z := by
  simp only [DiskCovering.Energy.SupportCapacity.CircumcircleChordBudget.angle_eq_inner]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

/-- All four original owners lie in the open half-plane at the second owner.
Their ordered advance is the minor angle at the two physical chord endpoints. -/
theorem three_cap (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (i : Slot) (edge : ownerAt D hb (i+3)∈neighbors D.labels.1 (ownerAt D hb i)) :
    let z:=fun j=>scaled d (ownerAt D hb j)
    turn D hb i+turn D hb (i+1)+turn D hb (i+2)≤Real.arcsin (1/length (z i))+Real.arcsin (1/length (z (i+3))) := by
  let o:=ownerAt D hb;let z:=fun j:Slot=>scaled d (o j)
  let t:=turn D hb
  have big (j) : 1<length (z j) := by
    have h:=(radii D hb M coarse cap j).1;norm_num [ownerRange,B18.Classification.Eighteen.Chord.q] at h;linarith only [h]
  have bound (j) : t j≤45/100 := by
    obtain ⟨s,a⟩:=B17.Classification.SeventeenThreeEars.cover (radii D hb M coarse cap j)
    obtain ⟨u,b⟩:=B17.Classification.SeventeenThreeEars.cover (radii D hb M coarse cap (j+1))
    exact Price.small a b (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1 (step D hb M cap big j).2.2
  have dot_of (j k : Slot) (small : Geometry.Basic.VectorAngle.angle (z j) (z k)≤9/10) : 0<dot (z j) (z k) := by
    rw [Geometry.Basic.VectorAngle.gram]
    exact mul_pos (mul_pos (by linarith only [big j]) (by linarith only [big k]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith only [(Geometry.Basic.VectorAngle.angle_mem_Icc (z j) (z k)).1,Real.pi_pos],
        by linarith only [small,Real.pi_gt_d2]⟩)
  have e1 : i+1+1=i+2 := by abel
  have e2 : i+2+1=i+3 := by abel
  have a:=bound i;have b:=bound (i+1);have c:=bound (i+2)
  change Geometry.Basic.VectorAngle.angle (z i) (z (i+1))≤45/100 at a
  change Geometry.Basic.VectorAngle.angle (z (i+1)) (z (i+1+1))≤45/100 at b
  change Geometry.Basic.VectorAngle.angle (z (i+2)) (z (i+2+1))≤45/100 at c
  rw [e1] at b;rw [e2] at c
  have p:=dot_of (i+1) i (by rw [Geometry.Basic.VectorAngle.angle_symm];linarith only [a])
  have mid : 0<dot (z (i+1)) (z (i+1)) := by
    rw [show dot (z (i+1)) (z (i+1))=sqNorm (z (i+1)) by dsimp [dot,sqNorm];ring,←length_sq]
    exact sq_pos_of_pos (by linarith only [big (i+1)])
  have u:=dot_of (i+1) (i+2) (by linarith only [b])
  have v:=dot_of (i+1) (i+3) (by linarith only [b,c,angle_triangle (z (i+1)) (z (i+2)) (z (i+3))])
  have one (j:Slot) : Geometry.Basic.SignedAngle.value (z j) (z (j+1))=t j := (step D hb M cap big j).2.1
  have s:=one (i+1);rw [e1] at s
  have t':=one (i+2);rw [e2] at t'
  have joined : Geometry.Basic.SignedAngle.value (z i) (z (i+3))=t i+t (i+1)+t (i+2) := by
    linarith only [one i,s,t',Geometry.Basic.SignedAngle.value_add_of_halfPlane p mid u,Geometry.Basic.SignedAngle.value_add_of_halfPlane p u v]
  obtain ⟨f,face,pair⟩:=Finset.mem_biUnion.mp (mem_neighbors.mp edge)
  have inc:=(Finset.mem_powersetCard.mp pair).1
  obtain ⟨w,_,legs⟩:=D.face_rods M.covering face
  let W:=vsmul (B18.Classification.Eighteen.Chord.q:ℝ) w
  have leg (j : Slot) (h : o j∈f) : sqDist W (z j)≤(1:ℝ)^2 := by
    rw [sqDist_swap,one_pow]
    change sqDist (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) (d (o j))) (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) w)≤1
    exact B17.K11.Classification.SeventeenEleven.Domain.small M cap (legs _ h).1
  have left:=DiskCovering.Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by norm_num : 0≤(1:ℝ)) (big i) (leg i (inc (by simp [o])))
  have right:=DiskCovering.Energy.Analytic.RadialEndpointCapacity.rod_angle_cap (by norm_num : 0≤(1:ℝ)) (big (i+3)) (leg (i+3) (inc (by simp [o])))
  have un:=le_abs_self (Geometry.Basic.SignedAngle.value (z i) (z (i+3)));rw [Geometry.Basic.SignedAngle.abs_value] at un
  have tri:=angle_triangle (z i) W (z (i+3));rw [Geometry.Basic.VectorAngle.angle_symm W _] at tri
  change t i+t (i+1)+t (i+2)≤_
  linarith only [joined,un,tri,left,right]

end
end DiskCovering.N29.Lower.B16.Classification.SixteenThreeOwner
