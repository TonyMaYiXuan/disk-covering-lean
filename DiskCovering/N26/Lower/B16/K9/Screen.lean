module

public import DiskCovering.N26.Lower.B16.K9.Support

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Residual.B16Nine
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Uniform.Residual.B16Uniform.Census DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Candidate Candidate.Response
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators

def shellEdge (c : Nat) (i j : Shell) : Bool :=
  (List.finRange 120).any (fun f => c.testBit f.val && decide (shellLabel i∈triple f ∧ shellLabel j∈triple f))

def edgeFaces (i j : Shell) : Finset Face :=
  Finset.univ.filter fun f => shellLabel i∈triple f ∧ shellLabel j∈triple f

def edgeMasks : DiskCovering.Exact.Certificate.FiniteTable.FiniteMatrix Nat 9 9 :=
  DiskCovering.Exact.Certificate.FiniteTable.materialize fun i j => code (edgeFaces i j)

def shellEdgeByMask (c : Nat) (i j : Shell) : Bool :=
  decide ((c &&& edgeMasks.get i j)≠0)

/-- The 81 original shell pairs retain their precise incident triangle numbers. -/
@[csimp] theorem shellEdge_eq_byMask : shellEdge=shellEdgeByMask := by
  funext c i j
  apply Bool.eq_iff_iff.mpr
  simp only [shellEdgeByMask,edgeMasks,DiskCovering.Exact.Certificate.FiniteTable.materialize_get,decide_eq_true_eq]
  constructor
  · intro found zero
    obtain ⟨f,_,yes⟩ := List.any_eq_true.mp found
    obtain ⟨cf,incident⟩ := Bool.and_eq_true_iff.mp yes
    have inSet : f∈edgeFaces i j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true incident⟩
    have bit := (bit_faces (edgeFaces i j) f).mpr inSet
    have positive : (c &&& code (edgeFaces i j)).testBit f.val=true := by
      simp only [Nat.testBit_and,cf,bit,Bool.true_and]
    simp only [zero,Nat.zero_testBit,Bool.false_eq_true] at positive
  · intro nz
    obtain ⟨k,both⟩ := Nat.exists_testBit_of_ne_zero nz
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp (show
        (c.testBit k && (code (edgeFaces i j)).testBit k)=true by
      simpa only [Nat.testBit_and] using both)
    obtain ⟨f,inside,bit⟩ := (DiskCovering.Exact.Certificate.FiniteBitset.testBit_fold_lor (edgeFaces i j) (fun f => 2^f.val) k).mp right
    have fk : f.val=k := of_decide_eq_true (by simpa only [Nat.testBit_two_pow] using bit)
    exact List.any_eq_true.mpr ⟨f,List.mem_finRange _,Bool.and_eq_true_iff.mpr
      ⟨fk.symm ▸ left,decide_eq_true (Finset.mem_filter.mp inside).2⟩⟩

def acceptable (p : Shell → Anchor) (c : Nat) : Prop :=
  (∀ i,∀a∈pins p i,∀ b∈pins p i,¬long a b) ∧
  ∀ i j,i≠j → shellEdge c i j=true →
    (∀a∈pins p i,∀ b∈pins p j,(relative a b).val≠8) ∧
    (∀a∈guards p i,a∈guards p j → finRotate 9 i=j ∨ finRotate 9 j=i)

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (A : Frame D.center D.rho D.boundary) (s9 : A.rim.size=9)

private theorem ii_mem (i : Shell) : physicalSite A s9 i∈interiorSites D.center :=
  originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem _)).1

private theorem embedding : Function.Injective (physicalSite A s9) :=
  A.rim.vertex.injective.comp (finCongr s9.symm).injective

theorem adjacent_of_code {i j : Shell} (ne : i≠j) (h : shellEdge (code (actualFaces A s9)) i j=true) :
    VoronoiAdjacent D.center (physicalSite A s9 i) (physicalSite A s9 j) := by
  obtain ⟨f,_,ht⟩ := List.any_eq_true.mp h
  obtain ⟨bit,hv⟩ := Bool.and_eq_true_iff.mp ht
  obtain ⟨left,right⟩ := of_decide_eq_true hv
  have hh := (Finset.mem_filter.mp ((bit_faces _ _).mp bit)).2
  let t : D.Face := ⟨(triple f).image (label A s9),(Finset.mem_filter.mp hh).1⟩
  apply DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover t ((embedding A s9).ne ne)
  · change physicalSite A s9 i∈(triple f).image (label A s9)
    rw [← show label A s9 (shellLabel i)=physicalSite A s9 i from at_shell A s9 i]
    exact Finset.mem_image_of_mem _ left
  · change physicalSite A s9 j∈(triple f).image (label A s9)
    rw [← show label A s9 (shellLabel j)=physicalSite A s9 j from at_shell A s9 j]
    exact Finset.mem_image_of_mem _ right

private theorem shared_chord (hb : D.B=16) (full : originalBlock A.root=interiorSites D.center)
    {i j : Shell} (ne : i≠j) (a : Anchor) (hi : a∈guards (position A s9 hb) i)
    (hj : a∈guards (position A s9 hb) j)
    (near : VoronoiAdjacent D.center (physicalSite A s9 i) (physicalSite A s9 j)) :
    finRotate 9 i=j ∨ finRotate 9 j=i := by
  let z := outerSite A s9 hb a
  have owner : z∈unitBoundaryCells D.center := D.boundary.owner_boundary _
  have guard (v : Shell) (hv : a∈guards (position A s9 hb) v) :
      VoronoiAdjacent D.center z (physicalSite A s9 v) := by
    obtain ⟨f,fu,fs⟩ := endpoint A s9 hb v hv
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover f (fun eq =>
      mem_interiorSites.mp (ii_mem A s9 v) (eq ▸ owner)) fu fs
  obtain ⟨fj,pt,sj,so⟩ := guard j hj
  let face := ({z,physicalSite A s9 i,physicalSite A s9 j}:Finset (Fin D.m))
  let f : D.Face := ⟨face,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces
    D.normalizedCover D.prepared.private_points (guard i hi) near ⟨fj.symm,pt,so,sj⟩⟩
  have hz : z∈f.val := by simp [f,face]
  have fi : physicalSite A s9 i∈f.val := by simp [f,face]
  have gj : physicalSite A s9 j∈f.val := by simp [f,face]
  have ext : ¬ f.val⊆originalBlock A.root := fun h => mem_interiorSites.mp
    (originalBlock_subset A.root (h hz)) owner
  have ix : physicalSite A s9 i∈f.val∩interiorSites D.center := Finset.mem_inter.mpr ⟨fi,ii_mem A s9 i⟩
  have jx : physicalSite A s9 j∈f.val∩interiorSites D.center := Finset.mem_inter.mpr ⟨gj,ii_mem A s9 j⟩
  rcases A.exterior_cases full f ext with only|⟨t,id⟩|⟨t,k,id⟩
  · exact (mem_interiorSites.mp (ii_mem A s9 i) (only fi)).elim
  · rw [←id,A.outer_two_shell] at ix jx
    let u := Fin.cast s9 t
    have first : A.rim.vertex t=physicalSite A s9 u := by simp [physicalSite,u]
    have second : A.rim.vertex (finRotate A.rim.size t)=physicalSite A s9 (finRotate 9 u) := by
      have step : Fin.cast s9.symm (finRotate 9 u) = finRotate A.rim.size (Fin.cast s9.symm u) :=
        DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate s9.symm u
      have back : Fin.cast s9.symm u=t := Fin.ext rfl
      rw [physicalSite,step,back]
    rw [first,second] at ix jx
    simp only [Finset.mem_insert,Finset.mem_singleton,(embedding A s9).eq_iff] at ix jx
    rcases ix with rfl|rfl <;> rcases jx with rfl|rfl <;> simp_all
  · rw [←id,A.middle_one_shell full,Finset.mem_singleton] at ix jx
    exact (ne ((embedding A s9) (ix.trans jx.symm))).elim

/-- The nine original SSO supports and all original central triangles are
read in a single physical numbering. The tests depend only on their incidences
and are valid in every cap configuration of the same diagram. -/
theorem actual_screen (hm : D.m=26) (hb : D.B=16) (ten : (originalBlock A.root).card=10) (cap : R≤workingUpper) :
    acceptable (position A s9 hb) (code (actualFaces A s9)) := by
  have full : originalBlock A.root=interiorSites D.center := by
    have budget := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
    change D.B+(interiorSites D.center).card=D.m at budget
    exact Finset.eq_of_subset_of_card_le (originalBlock_subset A.root) (by omega)
  refine ⟨fun i a ha b hb' => same_shell_cut A s9 hb cap i a b ha hb',?_⟩
  intro i j ne edge
  have ij := adjacent_of_code A s9 ne edge
  exact ⟨fun a ha b hb' => two_shell_cut A s9 hb cap i j a b ha hb' ij,
    fun a ha hb' => shared_chord A s9 hb full ne a ha hb' ij⟩

end
end DiskCovering.N26.Lower.B16.K9.Residual.B16Nine
