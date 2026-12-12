module

public import DiskCovering.N26.Lower.B16.K9.Census
meta import DiskCovering.N26.Lower.B16.K9.Census

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Residual.B16Nine
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Uniform.Residual.B16Uniform.Census DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchEuler DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
variable (A : Frame D.center D.rho D.boundary) (s9 : A.rim.size=9)

/-- Shell indices are the positive original rim vertices. The remaining
source label is the actual original deep site witnessing the origin. -/
def label (i : Label) : Fin D.m :=
  if h : i.val<9 then A.rim.vertex (Fin.cast s9.symm ⟨i.val,h⟩) else A.root.val

theorem at_shell (i : Shell) : label A s9 (shellLabel i)=A.rim.vertex (Fin.cast s9.symm i) := by
  simp [label,shellLabel,i.isLt]

theorem at_root : label A s9 9=A.root.val := by simp [label]

theorem labels_inj : Function.Injective (label A s9) := by
  intro x y e
  by_cases hx : x.val<9 <;> by_cases hy : y.val<9
  · have h : A.rim.vertex (Fin.cast s9.symm ⟨x.val,hx⟩)=
        A.rim.vertex (Fin.cast s9.symm ⟨y.val,hy⟩) := by
      simpa only [label,dite_eq_left hx,dite_eq_left hy] using e
    exact Fin.ext (congrArg (fun x : Fin A.rim.size => x.val) (A.rim.vertex.injective h))
  · have h : A.rim.vertex (Fin.cast s9.symm ⟨x.val,hx⟩)=A.root.val := by simpa [label,hx,hy] using e
    exact (A.rootDeep (h ▸ (Finset.mem_inter.mp (A.rim.vertex_mem _)).2)).elim
  · have h : A.rim.vertex (Fin.cast s9.symm ⟨y.val,hy⟩)=A.root.val := by simpa [label,hx,hy] using e.symm
    exact (A.rootDeep (h ▸ (Finset.mem_inter.mp (A.rim.vertex_mem _)).2)).elim
  · apply Fin.ext; have := x.isLt; have := y.isLt; omega

theorem label_range (ten : (originalBlock A.root).card=10) :
    Finset.univ.image (label A s9)=originalBlock A.root := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    unfold label
    split
    · exact (Finset.mem_inter.mp (A.rim.vertex_mem _)).1
    · exact origin_mem A.root
  · rw [Finset.card_image_of_injective _ (labels_inj A s9),Finset.card_univ,Fintype.card_fin,ten]

private theorem boundary (e : Edge) : rimEdge e=true ↔
    (pair e).image (label A s9)∈boundaryPairs D.center (originalBlock A.root) := by
  have step (i : Fin 9) : Fin.cast s9.symm (finRotate 9 i)=finRotate A.rim.size (Fin.cast s9.symm i) :=
    DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate s9.symm i
  have labPair (i : Fin 9) :
      ({shellLabel i,shellLabel (finRotate 9 i)}:Finset Label).image (label A s9) =
      {A.rim.vertex (Fin.cast s9.symm i),A.rim.vertex (finRotate A.rim.size (Fin.cast s9.symm i))} := by
    simp only [Finset.image_insert,Finset.image_singleton,at_shell,step]
  rw [boundaryPairs,A.rim.rim_complete,Finset.image_image]
  simp only [rimEdge,decide_eq_true_eq,rimList,List.mem_ofFn,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨Fin.cast s9.symm i,?_⟩
    change ({_,_}:Finset (Fin D.m)) = (pair e).image (label A s9)
    rw [←hi]
    exact (labPair i).symm
  · rintro ⟨j,hj⟩
    let i := Fin.cast s9 j
    refine ⟨i,(Finset.image_injective (labels_inj A s9)) ?_⟩
    have back : Fin.cast s9.symm i=j := Fin.ext rfl
    rw [labPair,back]
    exact hj

abbrev actualFaces := realFaces (A:=A) (label A s9)

theorem shape_of_actual (hm : D.m=26) (hb : D.B=16) (ten : (originalBlock A.root).card=10) :
    Shape (actualFaces A s9) := by
  have full : originalBlock A.root=interiorSites D.center := by
    have budget := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
    change D.B+(interiorSites D.center).card=D.m at budget
    exact Finset.eq_of_subset_of_card_le (originalBlock_subset A.root) (by omega)
  let il := labels_inj A s9
  let hl := label_range A s9 ten
  have deep : label A s9 9∈deepSites D.center := by
    rw [at_root]
    exact Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩
  refine ⟨?_,fun e => incidence_for _ il hl rimEdge e (boundary A s9 e),
    complete_triangle _ il hl,degree_of_deep _ il hl full 9 deep⟩
  have card := congrArg Finset.card (allFaces _ il hl)
  have injective : Function.Injective (fun f : Face => (triple f).image (label A s9)) :=
    (Finset.image_injective il).comp finiteShape.2.2.2.1
  rw [Finset.card_image_of_injective _ injective] at card
  have equation := A.faces
  have n : (faceSets D.center (originalBlock A.root)).card=9 := by omega
  exact card.trans n

private theorem bits : ∀ f : Shell → Bool, ∀i : Shell,
    (((List.finRange 9).filter f).foldl (fun (a : Nat) (i : Shell) => a ||| 2^i.val) 0 % 512).testBit i.val=f i := by native_decide

theorem physical_spoke (ten : (originalBlock A.root).card=10) (i : Shell) :
    (neighborMask (actualFaces A s9)).val.testBit i.val=true ↔
      VoronoiAdjacent D.center A.root.val (A.rim.vertex (Fin.cast s9.symm i)) := by
  rw [neighborMask,bits]
  let ll := label A s9
  have il := labels_inj A s9
  have hl := label_range A s9 ten
  have ne : shellLabel i≠9 := by intro h; have := congrArg Fin.val h; change i.val=9 at this; omega
  rw [onSpoke,List.any_eq_true]
  constructor
  · rintro ⟨e,_,h⟩
    obtain ⟨p,used⟩ := of_decide_eq_true h
    have edge := (Uniform.Residual.B16Uniform.Census.adjacent ll il hl ne e p).mp used
    dsimp only [ll] at edge
    rw [at_root,at_shell] at edge
    obtain ⟨dn,v,hv,hu⟩ := edge
    exact ⟨dn.symm,v,hu,hv⟩
  · rintro ⟨dn,v,hu,hv⟩
    obtain ⟨e,he⟩ := finiteShape.2.2.2.2.1 ({shellLabel i,9}:Finset Label) (Finset.card_pair ne)
    refine ⟨e,List.mem_finRange _,decide_eq_true ⟨he,(Uniform.Residual.B16Uniform.Census.adjacent ll il hl ne e he).mpr ?_⟩⟩
    simpa only [ll,at_root,at_shell] using (show VoronoiAdjacent D.center
      (A.rim.vertex (Fin.cast s9.symm i)) A.root.val from ⟨dn.symm,v,hv,hu⟩)

/-- The source is the actual face-by-face positive labelling in P1's
nine-shell one-deep recurrence, including the source mask of every true
spoke. All encoded triangle bits are bidirectional. -/
theorem classified (hm : D.m=26) (hb : D.B=16) (ten : (originalBlock A.root).card=10) :
    let S := actualFaces A s9
    code S∈cores (neighborMask S) ∧
      (∀f : Face,(code S).testBit f.val=true ↔ (triple f).image (label A s9)∈faceSets D.center (originalBlock A.root)) ∧
      (∀i : Shell,(neighborMask S).val.testBit i.val=true ↔
        VoronoiAdjacent D.center A.root.val (A.rim.vertex (Fin.cast s9.symm i))) :=
  ⟨accepted (shape_of_actual A s9 hm hb ten),fun f => by simp [bit_faces,actualFaces,realFaces],
    physical_spoke A s9 ten⟩

end
end DiskCovering.N26.Lower.B16.K9.Residual.B16Nine
