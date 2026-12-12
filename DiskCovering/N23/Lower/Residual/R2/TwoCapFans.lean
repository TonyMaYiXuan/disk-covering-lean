module

public import DiskCovering.N23.Lower.Residual.R2.TwoCapCollar
meta import DiskCovering.N23.Lower.Residual.R2.TwoCapCollar

@[expose] public section

/-! Actual exterior fan paths on the two-cap thirteen-cycle. No new
planar realization is postulated: every step is forced by the exhaustive
original-face census in `TwoCapCollar`. -/
namespace DiskCovering.N23.Lower.Residual.R2.TwoCapBoundary
open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.B15ShortEars
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} (P : TwoCapBoundary D)

theorem original_range {a : Fin D.m} (ha : a∈D.boundaryOwners) :
    ∃ i : Fin 15,P.original i=a := by
  obtain ⟨j,hj⟩:=(D.owner_iff a).mp ha
  obtain ⟨i,hi⟩:=Classification.PeeledFifteen.advance_surjective P.start (Fin.cast P.boundary j)
  refine ⟨i,?_⟩
  have hidx : P.index i=j := Fin.ext (congrArg (fun o : Fin 15 => o.val) hi)
  change D.boundary.owner (P.index i)=a
  rw [hidx]
  exact hj

theorem owner_range (a : Fin D.m) :
    (a∈D.boundaryOwners ∧ ∀ j : Fin 2,a≠P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 1)) ↔
      ∃ i : Fin 13,P.owner i=a := by
  constructor
  · rintro ⟨ha,ht⟩
    obtain ⟨k,hk⟩:=P.original_range ha
    have h₀ : k≠DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex 0 1 := by intro he;subst k;exact ht 0 hk.symm
    have h₁ : k≠DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex 1 1 := by intro he;subst k;exact ht 1 hk.symm
    obtain ⟨i,hi⟩:=(DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma_range k).mp ⟨h₀,h₁⟩
    exact ⟨i,(congrArg P.original hi).trans hk⟩
  · rintro ⟨i,rfl⟩
    refine ⟨P.owner_boundary i,?_⟩
    intro j he
    have hh:=P.original_injective he
    have h := (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma_range (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma i)).mpr ⟨i,rfl⟩
    fin_cases j
    · exact h.1 hh
    · exact h.2 hh

theorem fan_owner_not_tip (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i+1)) (j : Fin 2) :
    D.boundary.owner (D.fanOwner hq i k)≠P.original (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 1) := by
  intro he
  have hh : D.fanOwner hq i k=P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 1) := D.owner_injective he
  have hn : P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 1)=advance (P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 0)) 1 := by
    have h := congrArg P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex_next j 0)
    rw [P.index_next] at h
    exact h
  apply D.short_ear_tip_not_fanOwnerUnion hq (P.starts j)
  change advance (P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 0)) 1 ∈ D.fanOwnerUnion hq
  rw [←hn,←hh]
  exact (D.mem_fanOwnerUnion hq _).mpr ⟨i,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩⟩

def fanOwner (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i+1)) : Fin 13 :=
  Classical.choose ((P.owner_range _).mp
    ⟨D.boundary.owner_boundary _,P.fan_owner_not_tip hq i k⟩)

theorem fanOwner_label (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i+1)) :
    P.owner (P.fanOwner hq i k)=D.boundary.owner (D.fanOwner hq i k) :=
  Classical.choose_spec ((P.owner_range _).mp
    ⟨D.boundary.owner_boundary _,P.fan_owner_not_tip hq i k⟩)

theorem fanOwner_injective (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) : Function.Injective (P.fanOwner hq i) := by
  intro k l he
  have hh:=congrArg P.owner he
  rw [P.fanOwner_label,P.fanOwner_label] at hh
  exact D.fanOwner_injective hq i (D.owner_injective hh)

theorem fanFace_vertices (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i)) :
    (D.fanFace i k).val={D.centralBoundary.vertex i,
      P.owner (P.fanOwner hq i k.castSucc),P.owner (P.fanOwner hq i k.succ)} := by
  rw [P.fanOwner_label,P.fanOwner_label]
  exact D.fanFace_vertices hq i k

theorem fanFace_ne_cap (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i)) (j : Fin 2) :
    D.fanFace i k≠P.cap j := by
  intro he
  have hm : D.centralBoundary.vertex i∈(P.cap j).val := by
    rw [←he,P.fanFace_vertices hq];simp
  exact D.centralVertex_inner i ((D.mem_outerFaces (P.cap j)).mp (P.cap_outer j) hm)

theorem fanOwner_next (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i)) :
    P.fanOwner hq i k.succ=finRotate 13 (P.fanOwner hq i k.castSucc) := by
  have he:=D.fanFace_outer_direction hq i k
  rw [←P.fanOwner_label hq i k.castSucc,←P.fanOwner_label hq i k.succ] at he
  exact (P.outer_edge_forward hq (D.fanFace i k)
    ((D.mem_exteriorFaces _).mpr ((D.externalStar i).face_allowed _))
    (P.fanFace_ne_cap hq i k) he).1

theorem fanFace_eq (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i)) :
    D.fanFace i k=P.face (P.fanOwner hq i k.castSucc) := by
  have he:=D.fanFace_outer_direction hq i k
  rw [←P.fanOwner_label hq i k.castSucc,←P.fanOwner_label hq i k.succ] at he
  exact (P.outer_edge_forward hq (D.fanFace i k)
    ((D.mem_exteriorFaces _).mpr ((D.externalStar i).face_allowed _))
    (P.fanFace_ne_cap hq i k) he).2

def fanPosition (hq : D.outsideCentral.card=0) :
    (Σ i : Fin D.centralBoundary.size,Fin (D.fanLength i)) → Fin 13 :=
  fun p=>P.fanOwner hq p.1 p.2.castSucc

theorem fanPosition_injective (hq : D.outsideCentral.card=0) :
    Function.Injective (P.fanPosition hq) := by
  intro p q he
  apply D.b15_fanPosition_injective P.boundary hq
  apply D.owner_injective
  exact (P.fanOwner_label hq p.1 p.2.castSucc).symm.trans
    ((congrArg P.owner he).trans (P.fanOwner_label hq q.1 q.2.castSucc))

include P in
theorem fanLength_sum (hq : D.outsideCentral.card=0) :
    (∑ i : Fin D.centralBoundary.size,D.fanLength i)=13 :=
  D.b15_two_caps_fan_sum P.boundary P.cap_count hq

theorem fanPosition_surjective (hq : D.outsideCentral.card=0) :
    Function.Surjective (P.fanPosition hq) := by
  have hcard : Fintype.card (Σ i : Fin D.centralBoundary.size,Fin (D.fanLength i))=
      Fintype.card (Fin 13) := by
    rw [Fintype.card_sigma,Fintype.card_fin]
    simp only [Fintype.card_fin]
    exact P.fanLength_sum hq
  have hi : Finset.univ.image (P.fanPosition hq)=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ (P.fanPosition_injective hq),
      Finset.card_univ,Finset.card_univ]
    exact hcard.ge
  intro b
  have hb : b∈Finset.univ.image (P.fanPosition hq) := by rw [hi];exact Finset.mem_univ _
  obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hb
  exact ⟨a,ha⟩

theorem fanOwner_iterate (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i+1)) :
    P.fanOwner hq i k=(finRotate 13)^[k.val] (P.fanOwner hq i 0) := by
  refine Fin.induction ?_ ?_ k
  · rfl
  · intro j ih
    rw [P.fanOwner_next,ih,Fin.val_castSucc,Fin.val_succ,Function.iterate_succ_apply']

theorem fanOwner_first_previous_last (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) : P.fanOwner hq i 0=
      P.fanOwner hq (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i)
        (Fin.last (D.fanLength (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i))) := by
  apply P.owner_injective
  rw [P.fanOwner_label,P.fanOwner_label,D.fanOwner_first,D.fanOwner_last]

theorem original_fanOwner (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i+1)) :
    D.fanOwner hq i k=P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma (P.fanOwner hq i k)) := by
  apply D.owner_injective
  exact (P.fanOwner_label hq i k).symm

private theorem edge_pair_injective : ∀ a b : Fin 13,
    ({a,finRotate 13 a} : Finset (Fin 13))={b,finRotate 13 b} → a=b := by native_decide

theorem cap_unit_fan (hq : D.outsideCentral.card=0) (j : Fin 2) :
    ∃ i : Fin D.centralBoundary.size,D.fanLength i=1 ∧
      P.fanOwner hq i 0=DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.base j := by
  obtain ⟨i,k,hi,hpair⟩:=short_cap_unit_fan D P.boundary (P.starts j)
  have hk : k.val=0 := by have h:=k.isLt;omega
  have hk0 : k.castSucc=0 := Fin.ext hk
  have hn : P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 2)=advance (P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 0)) 2 := by
    have h₁ := congrArg P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex_next j 0)
    have h₂ := congrArg P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex_next j 1)
    rw [P.index_next] at h₁ h₂
    change P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 1) = finRotate D.B (P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 0)) at h₁
    change P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 2) = finRotate D.B (P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 1)) at h₂
    rw [h₂,h₁]
    rfl
  have he : ({DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.base j,finRotate 13 (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.base j)} : Finset (Fin 13))=
      {P.fanOwner hq i k.castSucc,finRotate 13 (P.fanOwner hq i k.castSucc)} := by
    apply Finset.image_injective P.owner_injective
    have hh:=congrArg (Finset.image D.boundary.owner) hpair
    simp only [Finset.image_insert,Finset.image_singleton] at hh ⊢
    rw [←P.fanOwner_next hq i k,P.fanOwner_label,P.fanOwner_label]
    rw [owner,owner,DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma_base,DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.gamma_base_next]
    change {D.boundary.owner (P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 0)),
      D.boundary.owner (P.index (DiskCovering.N23.Lower.Residual.R2.TwoCapCycle.vertex j 2))} = _
    rw [hn]
    exact hh
  exact ⟨i,hi,by rw [←hk0];exact (edge_pair_injective _ _ he).symm⟩

theorem starts_injective (hq : D.outsideCentral.card=0) :
    Function.Injective (fun i : Fin D.centralBoundary.size=>P.fanOwner hq i 0) := by
  intro i j he
  let ki : Fin (D.fanLength i):=⟨0,D.b15_all_fans_positive P.boundary i⟩
  let kj : Fin (D.fanLength j):=⟨0,D.b15_all_fans_positive P.boundary j⟩
  have hh : P.fanPosition hq ⟨i,ki⟩=P.fanPosition hq ⟨j,kj⟩ := he
  exact congrArg Sigma.fst (P.fanPosition_injective hq hh)

theorem adjacent_cap_unit_fans (hq : D.outsideCentral.card=0) :
    ∃ i : Fin D.centralBoundary.size,D.fanLength i=1 ∧
      P.fanOwner hq i 0=0 ∧ D.fanLength (finRotate D.centralBoundary.size i)=1 := by
  obtain ⟨i,hi,hs⟩:=P.cap_unit_fan hq 0
  obtain ⟨j,hj,ht⟩:=P.cap_unit_fan hq 1
  have hn : P.fanOwner hq (finRotate D.centralBoundary.size i) 0=
      (finRotate 13)^[D.fanLength i] (P.fanOwner hq i 0) := by
    rw [P.fanOwner_first_previous_last hq,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,
      Equiv.symm_apply_apply,P.fanOwner_iterate]
    rfl
  have he : finRotate D.centralBoundary.size i=j := by
    apply P.starts_injective hq
    change P.fanOwner hq (finRotate D.centralBoundary.size i) 0 = P.fanOwner hq j 0
    rw [hn]
    have hiter := congrArg (fun n => (finRotate 13)^[n] (P.fanOwner hq i 0)) hi
    rw [hiter,hs,ht]
    rfl
  exact ⟨i,hi,hs,he.symm ▸ hj⟩

end
end DiskCovering.N23.Lower.Residual.R2.TwoCapBoundary
