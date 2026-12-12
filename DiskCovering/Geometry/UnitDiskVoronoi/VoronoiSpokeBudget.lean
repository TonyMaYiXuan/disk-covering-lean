module

public import DiskCovering.Geometry.Basic.TriangleChordAngles
public import DiskCovering.Geometry.Rod.PositiveCycle



@[expose] public section

/-!
The complementary spoke budget of one actual interior Voronoi star.  Each
original neighbour is counted in exactly two original incident faces.  Each
face contributes its two noncentral angle bounds, with obtuse angles kept
on their correct branch.

The final angle lower bound is explicit until it is supplied by the actual
positive neighbour cycle. It is not inferred from the opposite inequality
`VoronoiStarBudget.angle_budget`.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiSpokeBudget
open DiskCovering.Geometry.Basic (cross)

open Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped BigOperators Classical
noncomputable section

/-- Weighted, rather than merely cardinal, double counting of the real
face-neighbour incidences. This preserves the same physical spoke length. -/
theorem incident_neighbor_sum {n : ℕ} {c : Fin n→Point} {r : ℝ}
    (h : NormalizedCover c r) {z : Fin n} (hz : z∉unitBoundaryCells c)
    (weight : Fin n→ℝ) :
    (∑ f : IncidentFace c z,(weight (other f 0)+weight (other f 1)))=
      2*∑ j : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor c z,weight j.val := by
  let N:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor c z
  have row (f : IncidentFace c z) :
      (∑ j : N,if j.val∈f.val.val then weight j.val else 0)=
        weight (other f 0)+weight (other f 1) := by
    let a : N:=⟨other f 0,(other_ne f 0).symm,f.val.witness,
      f.val.witness_mem h.no_three_collinear z f.property,
      f.val.witness_mem h.no_three_collinear _ (other_mem f 0)⟩
    let b : N:=⟨other f 1,(other_ne f 1).symm,f.val.witness,
      f.val.witness_mem h.no_three_collinear z f.property,
      f.val.witness_mem h.no_three_collinear _ (other_mem f 1)⟩
    have hab : a≠b := by
      intro he
      have hval : a.val=b.val := congrArg (fun x : N => x.val) he
      exact other_distinct f hval
    have he : Finset.univ.filter (fun j : N => j.val∈f.val.val)={a,b} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.mem_insert,Finset.mem_singleton,face_eq]
      constructor
      · intro hj
        rcases hj with hj | hj | hj
        · exact False.elim (j.property.1 hj.symm)
        · exact Or.inl (Subtype.ext hj)
        · exact Or.inr (Subtype.ext hj)
      · rintro (rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    rw [←Finset.sum_filter,he]
    simp [hab,a,b]
  have col (j : N) :
      (Finset.univ.filter (fun f : IncidentFace c z => j.val∈f.val.val)).card=2 := by
    let T:=Finset.univ.filter (fun f : IncidentFace c z => j.val∈f.val.val)
    let S:=Finset.univ.filter (fun f : VoronoiFace c => z∈f.val ∧ j.val∈f.val)
    have himage : T.image Subtype.val=S := by
      ext f
      simp only [T,S,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact ⟨g.property,hg⟩
      · rintro ⟨hfz,hfj⟩
        exact ⟨⟨f,hfz⟩,hfj,rfl⟩
    have hcard : T.card=S.card := by
      rw [←himage,Finset.card_image_of_injective _ Subtype.val_injective]
    exact hcard.trans (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card h hz j.property)
  calc
    _ = ∑ f : IncidentFace c z,∑ j : N,
        if j.val∈f.val.val then weight j.val else 0 := by simp_rw [row]
    _ = ∑ j : N,∑ f : IncidentFace c z,
        if j.val∈f.val.val then weight j.val else 0 := Finset.sum_comm
    _ = ∑ j : N,2*weight j.val := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [←Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul,col]
      norm_num
    _ = _ := by rw [Finset.mul_sum]

theorem spoke_budget_of_angle_lower {n : ℕ} {c : Fin n→Point} {r U : ℝ}
    (h : NormalizedCover c r) (hU : 0<U) (hrU : r≤U)
    {z : Fin n} (hz : z∉unitBoundaryCells c)
    (hlower : 2*Real.pi≤∑ f : IncidentFace c z,faceAngle f) :
    (∑ j : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor c z,
      Basic.TriangleChordAngles.phase U (c z) (c j.val))≤
      ((Fintype.card (IncidentFace c z):ℝ)-2)/2 := by
  have hsum:=Finset.sum_le_sum (fun f (_ : f∈(Finset.univ : Finset (IncidentFace c z))) =>
    Basic.TriangleChordAngles.actual_spoke_pair_le h hU hrU f)
  rw [incident_neighbor_sum h hz (fun j => Basic.TriangleChordAngles.phase U (c z) (c j))] at hsum
  have hrhs : (∑ f : IncidentFace c z,(1-faceAngle f/Real.pi))=
      (Fintype.card (IncidentFace c z):ℝ)-(∑ f : IncidentFace c z,faceAngle f)/Real.pi := by
    simp [Finset.sum_sub_distrib,←Finset.sum_div]
  rw [hrhs] at hsum
  have hdiv : (2:ℝ)≤(∑ f : IncidentFace c z,faceAngle f)/Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by nlinarith)
  linarith

/-- Direct consumer of an actual positively oriented cycle and its exact
face-angle transport. Both geometric objects are explicit in the interface. -/
theorem spoke_budget_of_positive_cycle {n k : ℕ} {c : Fin n→Point} {r U : ℝ}
    (h : NormalizedCover c r) (hU : 0<U) (hrU : r≤U)
    {z : Fin n} (hz : z∉unitBoundaryCells c) (hk : 0<k)
    (u : ℕ→Point) (hclose : u k=u 0)
    (hcross : ∀ i,i<k→0<cross (u i) (u (i+1)))
    (hfaces : Rod.PositiveCycle.total u k=∑ f : IncidentFace c z,faceAngle f) :
    (∑ j : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor c z,
      Basic.TriangleChordAngles.phase U (c z) (c j.val))≤
      ((Fintype.card (IncidentFace c z):ℝ)-2)/2 := by
  apply spoke_budget_of_angle_lower h hU hrU hz
  rw [←hfaces]
  exact Rod.PositiveCycle.angle_sum_ge_two_pi hk u hclose hcross


end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiSpokeBudget
