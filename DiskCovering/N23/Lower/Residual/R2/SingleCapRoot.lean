module

public import DiskCovering.N23.Lower.Residual.R2.SingleCapFrame
public import DiskCovering.N23.Lower.Residual.R2.SingleCapModel
meta import DiskCovering.N23.Lower.Residual.R2.SingleCapFrame
meta import DiskCovering.N23.Lower.Residual.R2.SingleCapModel

@[expose] public section

/-! The sole missing root neighbor of a six-root single cap is one of
the three shallow vertices touching its unit base. This follows from the
original selected ear port, before the four finite central face types
are used by any area source. -/
namespace DiskCovering.N23.Lower.Residual.R2.SingleCapFrame
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.B15ShortEars
open Classification.StrictVoronoiCover.OriginEarStar DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} {P : D.B15Ear} (F : SingleCapFrame P)

def rootMask (i : Fin 7) : Bool :=
  decide (VoronoiAdjacent D.center D.centralRoot.val (D.centralBoundary.vertex (F.rimIndex i)))

theorem rootMask_true (i : Fin 7) : F.rootMask i=true ↔
    VoronoiAdjacent D.center D.centralRoot.val (D.centralBoundary.vertex (F.rimIndex i)) := by
  simp only [rootMask,decide_eq_true_eq]

theorem rootMask_false (i : Fin 7) : F.rootMask i=false ↔
    ¬VoronoiAdjacent D.center D.centralRoot.val (D.centralBoundary.vertex (F.rimIndex i)) := by
  simp only [rootMask,decide_eq_false_iff_not]

theorem rootMask_true_card :
    ((Finset.univ : Finset (Fin 7)).filter (fun i=>F.rootMask i=true)).card=D.rootDegree := by
  let R := (Finset.univ : Finset (Fin 7)).filter (fun i=>F.rootMask i=true)
  have hinj : Function.Injective (fun i : Fin 7=>D.centralBoundary.vertex (F.rimIndex i)) :=
    D.centralBoundary.vertex.injective.comp F.rimEquiv.injective
  have himage : R.image (fun i=>D.centralBoundary.vertex (F.rimIndex i))=D.rootNeighbors := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
      exact mem_neighbors.mpr ((F.rootMask_true i).mp (Finset.mem_filter.mp hi).2)
    · intro hv
      have hs:=D.rootNeighbors_centralShell F.deep hv
      have he : Finset.univ.image D.centralBoundary.vertex = D.centralShell :=
        D.centralBoundary.vertex_image
      rw [←he] at hs
      obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hs
      obtain ⟨j,rfl⟩:=F.rimEquiv.surjective i
      refine Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hi⟩
      apply (F.rootMask_true j).mpr
      rw [hi]
      exact mem_neighbors.mp hv
  have hcard:=congrArg Finset.card himage
  rw [Finset.card_image_of_injective _ hinj] at hcard
  exact hcard

theorem rootMask_false_card_add :
    ((Finset.univ : Finset (Fin 7)).filter (fun i=>F.rootMask i=false)).card+D.rootDegree=7 := by
  have h : ∀ mask : Fin 7 → Bool,
      ((Finset.univ : Finset (Fin 7)).filter (fun i=>mask i=false)).card+
      ((Finset.univ : Finset (Fin 7)).filter (fun i=>mask i=true)).card=7 := by decide +kernel
  have hh:=h F.rootMask
  rw [F.rootMask_true_card] at hh
  exact hh

theorem degree_six_near_cap (hd : D.rootDegree=6) :
    ∃ i : Fin 7,(i=6 ∨ i=0 ∨ i=1) ∧ F.rootMask i=false := by
  let S:=D.chosenOriginStar
  let hz:=single_deep_shell_neighbors D S F.deep
  obtain ⟨p,hp⟩:=degree_six_cap_meets_patch D S P.boundary hd hz F.cap_start
  have hport : chargeOwner D S hz (.inr p)∈window (P.index 0) := (Finset.mem_filter.mp hp).2
  have hc : (.inr p : Charge D S)∈shadowCapCharges D S hz (window (P.index 0)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hport⟩
  have hown : chargeOwner D S hz (.inr p)∈({P.index 0,advance (P.index 0) 2} : Finset (Fin D.B)) := by
    rw [←selected_cap_image D S P.boundary hz F.cap_start]
    exact Finset.mem_image.mpr ⟨.inr p,hc,rfl⟩
  have hn : advance (P.index 0) 2=P.index 2 := by
    have h₁:=P.index_next 0
    have h₂:=P.index_next 1
    change P.index 1=finRotate D.B (P.index 0) at h₁
    change P.index 2=finRotate D.B (P.index 1) at h₂
    rw [h₂,h₁]
    rfl
  rw [hn,F.cap_endpoint_pair] at hown
  change D.supportOwner (portEdge D S hz p.1.val p.2)∈
    ({D.supportOwner (previous D.centralBoundary F.base),D.supportOwner F.base} : Finset (Fin D.B)) at hown
  have he : portEdge D S hz p.1.val p.2=previous D.centralBoundary F.base ∨
      portEdge D S hz p.1.val p.2=F.base := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hown
    exact hown.imp (fun h => D.b15_support_injective P.boundary h)
      (fun h => D.b15_support_injective P.boundary h)
  have hshort:=b15_all_patches_short D S P.boundary hz p.1
  have hend:=partner_rim_contains_ear D S p.1 _ (hshort p.2)
  have hprev : F.rimIndex 6=previous D.centralBoundary F.base := by
    have h := (F.rimIndex_previous 0).symm
    rw [F.rimIndex_zero] at h
    exact h
  have hnext : F.rimIndex 1=finRotate D.centralBoundary.size F.base := by
    have h := (F.rimIndex_next 0).symm
    rw [F.rimIndex_zero] at h
    exact h
  obtain ⟨i,hi,hvertex⟩ : ∃ i : Fin 7,(i=6 ∨ i=0 ∨ i=1) ∧
      earVertex D S p.1=D.centralBoundary.vertex (F.rimIndex i) := by
    rcases he with he | he <;> rw [he] at hend
    · rcases hend with h | h
      · exact ⟨6,Or.inl rfl,by simpa only [hprev] using h⟩
      · exact ⟨0,Or.inr (Or.inl rfl),by simpa only [next_previous,F.rimIndex_zero] using h⟩
    · rcases hend with h | h
      · exact ⟨0,Or.inr (Or.inl rfl),by simpa only [F.rimIndex_zero] using h⟩
      · exact ⟨1,Or.inr (Or.inr rfl),by simpa only [hnext] using h⟩
  refine ⟨i,hi,(F.rootMask_false i).mpr ?_⟩
  have hnot:=earVertex_not_neighbor D S p.1
  rw [r1_origin_eq_centralRoot D S F.deep,hvertex] at hnot
  exact hnot

theorem central_cases : ∃ e : Fin 4,F.rootMask=DiskCovering.N23.Lower.Residual.R2.SingleCapModel.centralMask e := by
  have hf:=F.rootMask_false_card_add
  rcases root_degree_six_or_seven D P.boundary with hd | hd
  · have hc : ((Finset.univ : Finset (Fin 7)).filter (fun i=>F.rootMask i=false)).card=1 := by omega
    obtain ⟨i,hi,hfalse⟩:=F.degree_six_near_cap hd
    have hcheck : ∀ mask : Fin 7 → Bool,
        ((Finset.univ : Finset (Fin 7)).filter (fun i=>mask i=false)).card=1 →
        ∀ i : Fin 7,(i=6 ∨ i=0 ∨ i=1) → mask i=false →
        ∃ e : Fin 4,mask=DiskCovering.N23.Lower.Residual.R2.SingleCapModel.centralMask e := by native_decide
    exact hcheck F.rootMask hc i hi hfalse
  · have hc : ((Finset.univ : Finset (Fin 7)).filter (fun i=>F.rootMask i=false)).card=0 := by omega
    have hcheck : ∀ mask : Fin 7 → Bool,
        ((Finset.univ : Finset (Fin 7)).filter (fun i=>mask i=false)).card=0 →
        mask=DiskCovering.N23.Lower.Residual.R2.SingleCapModel.centralMask 0 := by native_decide
    exact ⟨0,hcheck F.rootMask hc⟩

end
end DiskCovering.N23.Lower.Residual.R2.SingleCapFrame
