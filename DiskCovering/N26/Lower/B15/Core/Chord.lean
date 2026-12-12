module

public import DiskCovering.N26.Lower.B15.Core.Screen

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Core.Residual.B15Core
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Minimality Minimality.PhysicalFans DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Macro.Residual.B15Macro
open DiskCovering.N26.Lower.Residual.FanTopology (Faces)
open scoped Classical

def nextShell (k : Nat) (i j : Label) : Bool := decide ((i.val+1)%k=j.val ∨ (j.val+1)%k=i.val)

def noSharedChord (k : Nat) (front : Faces) (n : Nat) : Bool := (List.finRange 165).all fun f =>
  !n.testBit f.val || (triple f).checkAll fun i => (triple f).checkAll fun j =>
    decide (i=j) || nextShell k i j || (List.finRange 15).all fun a => !(touches k front a i && touches k front a j)

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary) (hb : D.B=15)
  (full : originalBlock A.root=interiorSites D.center) (cap : R≤workingUpper)

include full in
private theorem around (a : Pin) {i j : Fin A.rim.size} (ne : i≠j)
    (oi : VoronoiAdjacent D.center (Minimality.OwnerCuts.owner D hb a) (A.rim.vertex i))
    (oj : VoronoiAdjacent D.center (Minimality.OwnerCuts.owner D hb a) (A.rim.vertex j))
    (ij : VoronoiAdjacent D.center (A.rim.vertex i) (A.rim.vertex j)) :
    finRotate A.rim.size i=j ∨ finRotate A.rim.size j=i := by
  let o := Minimality.OwnerCuts.owner D hb a
  let x := A.rim.vertex i
  let y := A.rim.vertex j
  let f : D.Face := ⟨{o,x,y},DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces
    D.normalizedCover D.prepared.private_points oi ij oj.symm⟩
  have owner : o∈unitBoundaryCells D.center := D.boundary.owner_boundary _
  have imm (v : Fin A.rim.size) := originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem v)).1
  have iF : x∈f.val := by simp [f]
  have jF : y∈f.val := by simp [f]
  have ext : ¬ f.val⊆originalBlock A.root := fun sub =>
    (mem_interiorSites.mp (originalBlock_subset A.root (sub (by simp [f] : o∈f.val)))) owner
  have ix := Finset.mem_inter.mpr ⟨iF,imm i⟩
  have jx := Finset.mem_inter.mpr ⟨jF,imm j⟩
  rcases A.exterior_cases full f ext with only|⟨t,id⟩|⟨t,l,id⟩
  · exact ((mem_interiorSites.mp (imm i)) (only iF)).elim
  · rw [←id,A.outer_two_shell] at ix jx
    change A.rim.vertex i∈{A.rim.vertex t,A.rim.vertex (finRotate A.rim.size t)} at ix
    change A.rim.vertex j∈{A.rim.vertex t,A.rim.vertex (finRotate A.rim.size t)} at jx
    simp only [Finset.mem_insert,Finset.mem_singleton,A.rim.vertex.injective.eq_iff] at ix jx
    rcases ix with rfl|rfl <;> rcases jx with rfl|rfl <;> simp_all
  · rw [←id,A.middle_one_shell full,Finset.mem_singleton] at ix jx
    exact (ne (A.rim.vertex.injective (ix.trans jx.symm))).elim

set_option maxRecDepth 4096 in
include cap in
theorem actual_chords (hm : D.m=26) : noSharedChord A.rim.size (rows D A hb full) (faceCode (original D A hb))=true := by
  apply List.all_eq_true.mpr
  intro f _
  by_cases bit : (faceCode (original D A hb)).testBit f.val=true
  · simp only [bit,Bool.not_true,Bool.false_or]
    apply (Finset.checkAll_eq_true _ _).mpr
    intro i ir
    apply (Finset.checkAll_eq_true _ _).mpr
    intro j jr
    by_cases eq : i=j
    · simp [eq]
    by_cases near : nextShell A.rim.size i j=true
    · simp [near]
    simp only [eq,decide_false,Bool.false_or,Bool.eq_false_of_not_eq_true near]
    apply List.all_eq_true.mpr
    intro a _
    have no : (touches A.rim.size (rows D A hb full) a i &&
        touches A.rim.size (rows D A hb full) a j)≠true := by
      intro both
      obtain ⟨ia,ja⟩ := Bool.and_eq_true_iff.mp both
      have hi := of_decide_eq_true (Bool.and_eq_true_iff.mp ia).1
      have hj := of_decide_eq_true (Bool.and_eq_true_iff.mp ja).1
      let u : Fin A.rim.size := ⟨i.val,hi⟩
      let v : Fin A.rim.size := ⟨j.val,hj⟩
      have qi : label D A hb i=A.rim.vertex u := by
        rw [label,Minimality.CoreCode.site_shallow D A hb (by omega)]; exact Minimality.PhysicalFans.place_shell D A hb u
      have qj : label D A hb j=A.rim.vertex v := by
        rw [label,Minimality.CoreCode.site_shallow D A hb (by omega)]; exact Minimality.PhysicalFans.place_shell D A hb v
      have oi := touch_actual D A hb full cap ia
      have oj := touch_actual D A hb full cap ja
      have raw := (Finset.mem_filter.mp ((code_contains _ _).mp bit)).2
      let tri : D.Face := ⟨(triple f).image (label D A hb),(Finset.mem_filter.mp raw).1⟩
      have ij := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover tri
        ((injective_labels D A hb (original_card D A hb hm full)).ne eq)
        (Finset.mem_image_of_mem _ ir) (Finset.mem_image_of_mem _ jr)
      rw [qi] at oi ij
      rw [qj] at oj ij
      have different : u≠v := fun ex => eq (Fin.ext (congrArg (fun s : Fin A.rim.size => s.val) ex))
      have adj := around D A hb full a different oi oj ij
      apply near
      apply decide_eq_true
      rcases adj with e|e
      · left
        have step := congrArg (fun s : Fin A.rim.size => s.val) e
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at step
        exact step
      · right
        have step := congrArg (fun s : Fin A.rim.size => s.val) e
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at step
        exact step
    simp only [Bool.eq_false_of_not_eq_true no,Bool.not_false]
  · simp [Bool.eq_false_of_not_eq_true bit]

end
end DiskCovering.N26.Lower.B15.Core.Residual.B15Core
