module

public import DiskCovering.N23.Lower.Classification.B14PeeledCollar
public import DiskCovering.N23.Lower.Geometry.SharedEdgeBridge
meta import DiskCovering.N23.Lower.Classification.B14PeeledBoundary
meta import DiskCovering.N23.Lower.Classification.B14PeeledCollar
meta import DiskCovering.N23.Lower.Geometry.SharedEdgeBridge

@[expose] public section

/-! The actual exterior star paths advance on the peeled thirteen-cycle,
while retaining the fourteen original circle owners.  The skipped tip is
excluded from each path by its proved original one-face star. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.B14Ear
open DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover (shared_edge_bridge)
open DiskCovering.Geometry.Basic (length vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} (P : D.B14Ear)

theorem original_range {a : Fin D.m} (ha : a∈D.boundaryOwners) :
    ∃ i : Fin 14,P.original i=a := by
  obtain ⟨j,hj⟩:=(D.owner_iff a).mp ha
  obtain ⟨i,hi⟩:=DiskCovering.N23.Lower.Classification.PeeledFourteen.advance_surjective P.start (Fin.cast P.boundary j)
  refine ⟨i,?_⟩
  have hidx : P.index i=j := by
    apply Fin.ext
    exact congrArg (fun x : Fin 14 => x.val) hi
  change D.boundary.owner (P.index i)=a
  rw [hidx]
  exact hj

theorem owner_range (a : Fin D.m) :
    (a∈D.boundaryOwners ∧ a≠P.original 1) ↔ ∃ i : Fin 13,P.owner i=a := by
  constructor
  · rintro ⟨ha,ht⟩
    obtain ⟨j,hj⟩:=P.original_range ha
    have hj1 : j≠1 := by intro he;subst j;exact ht hj.symm
    obtain ⟨i,hi⟩:=(DiskCovering.N23.Lower.Classification.PeeledFourteen.gamma_range j).mp hj1
    exact ⟨i,(congrArg P.original hi).trans hj⟩
  · rintro ⟨i,rfl⟩
    refine ⟨P.owner_boundary i,?_⟩
    intro he
    exact DiskCovering.N23.Lower.Classification.PeeledFourteen.gamma_ne_tip i (P.original_injective he)

theorem fan_owner_not_tip (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i+1)) :
    D.boundary.owner (D.fanOwner hq i k)≠P.original 1 := by
  intro he
  have hv:=D.externalStar_vertex_adjacent i
    ⟨k.val+1,by have hh:=D.externalStar_length i;have hk:=k.isLt;omega⟩
  obtain ⟨hne,f,_,hs,ho⟩:=hv
  have ho' : D.boundary.owner (D.fanOwner hq i k)∈f.val := by
    rw [D.fanOwner_label]
    exact ho
  have hne' : D.centralBoundary.vertex i≠D.boundary.owner (D.fanOwner hq i k) := by
    rw [D.fanOwner_label]
    exact hne
  have hadj : VoronoiAdjacent D.center (D.centralBoundary.vertex i)
      (D.boundary.owner (D.fanOwner hq i k)) :=
    ⟨hne',D.witness f,D.witness_nearest f hs,D.witness_nearest f ho'⟩
  rw [he] at hadj
  exact P.tip_no_inner_neighbor (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr (D.centralVertex_inner i))
    (voronoiDualGraph_symmetric D.center hadj)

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
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i)) : D.fanFace i k≠P.cap := by
  intro he
  have hmem : D.centralBoundary.vertex i∈P.cap.val := by
    rw [← he,P.fanFace_vertices hq]
    simp
  exact D.centralVertex_inner i ((D.mem_outerFaces P.cap).mp P.cap_outer hmem)

theorem fanOwner_next (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i)) :
    P.fanOwner hq i k.succ=finRotate 13 (P.fanOwner hq i k.castSucc) := by
  have he:=D.fanFace_outer_direction hq i k
  rw [← P.fanOwner_label hq i k.castSucc,← P.fanOwner_label hq i k.succ] at he
  exact (P.outer_edge_forward hq (D.fanFace i k)
    ((D.mem_exteriorFaces _).mpr ((D.externalStar i).face_allowed _))
    (P.fanFace_ne_cap hq i k) he).1

theorem fanFace_eq (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i)) :
    D.fanFace i k=P.face (P.fanOwner hq i k.castSucc) := by
  have he:=D.fanFace_outer_direction hq i k
  rw [← P.fanOwner_label hq i k.castSucc,← P.fanOwner_label hq i k.succ] at he
  exact (P.outer_edge_forward hq (D.fanFace i k)
    ((D.mem_exteriorFaces _).mpr ((D.externalStar i).face_allowed _))
    (P.fanFace_ne_cap hq i k) he).2

theorem third_centralShell (hq : D.outsideCentral.card=0) (b : Fin 13) :
    P.third b∈D.centralShell := by
  have hi:=P.third_inner b
  have hQ:=D.interior_in_central_of_no_outside hq hi
  have hs : P.third b∈DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites D.center := by
    apply Finset.mem_filter.mpr
    refine ⟨hi,P.owner b,P.owner_boundary b,?_⟩
    exact ⟨(P.third_spec b).2.1,D.witness (P.face b),
      D.witness_nearest (P.face b) (P.third_spec b).1,
      D.witness_nearest (P.face b) (P.face_contains b).1⟩
  exact Finset.mem_inter.mpr ⟨hQ,hs⟩

theorem externalStar_middle_complete (_hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (b : Fin 13)
    (hv : D.centralBoundary.vertex i∈(P.face b).val) :
    ∃ k : Fin (D.fanLength i),D.fanFace i k=P.face b := by
  let S:=D.externalStar i
  obtain ⟨j,hj⟩:=S.face_complete (P.face b)
    ((D.mem_exteriorFaces _).mp (P.face_exterior b)) hv
  have hj0 : 0<j.val := by
    by_contra hn
    have he : j=⟨0,by have h:=S.length_ge_two;omega⟩ := Fin.ext (by change j.val = 0; omega)
    have hh:=D.externalStar_first_face i
    rw [← he,hj] at hh
    exact P.face_ne_rim b _ hh
  have hjlast : j.val<S.length-2 := by
    by_contra hn
    have he : j=⟨S.length-2,by have h:=S.length_ge_two;omega⟩ := by
      apply Fin.ext
      have h:=j.isLt
      change j.val = S.length - 2
      omega
    have hh:=D.externalStar_last_face i
    rw [← he,hj] at hh
    exact P.face_ne_rim b _ hh
  have hklt : j.val - 1 < D.fanLength i := by
    have h := D.externalStar_length i
    dsimp only [S] at hjlast
    omega
  let k : Fin (D.fanLength i) := ⟨j.val - 1, hklt⟩
  refine ⟨k,?_⟩
  change S.face ⟨k.val+1,_⟩=P.face b
  have he : (⟨k.val+1,by have h:=D.externalStar_length i;have hk:=k.isLt;dsimp only [S];omega⟩ :
      Fin (S.length-1))=j := by
    apply Fin.ext
    change k.val + 1 = j.val
    dsimp only [k]
    omega
  rw [he]
  exact hj

def fanPosition (hq : D.outsideCentral.card=0) :
    (Σ i : Fin D.centralBoundary.size,Fin (D.fanLength i)) → Fin 13 :=
  fun p=>P.fanOwner hq p.1 p.2.castSucc

theorem fanPosition_injective (hq : D.outsideCentral.card=0) :
    Function.Injective (P.fanPosition hq) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ he
  have hf : D.fanFace i k=D.fanFace j l := by
    rw [P.fanFace_eq hq,P.fanFace_eq hq]
    exact congrArg P.face he
  have hv : D.centralBoundary.vertex i∈(D.fanFace j l).val := by
    rw [← hf,P.fanFace_vertices hq]
    simp
  rw [P.fanFace_vertices hq] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  have hij : i=j := by
    rcases hv with hv | hv | hv
    · exact D.centralBoundary.vertex.injective hv
    · exact (D.centralVertex_inner i (hv.symm ▸ P.owner_boundary _)).elim
    · exact (D.centralVertex_inner i (hv.symm ▸ P.owner_boundary _)).elim
  subst j
  have hk:=P.fanOwner_injective hq i he
  have hkl : k=l := Fin.ext (congrArg (fun x : Fin (D.fanLength i + 1) => x.val) hk)
  subst l
  rfl

theorem fanPosition_surjective (hq : D.outsideCentral.card=0) :
    Function.Surjective (P.fanPosition hq) := by
  intro b
  have hv:=P.third_centralShell hq b
  change P.third b ∈ D.centralBlock ∩ DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites D.center at hv
  rw [← D.centralBoundary.vertex_image] at hv
  obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hv
  have hm : D.centralBoundary.vertex i∈(P.face b).val := by
    rw [hi]
    exact (P.third_spec b).1
  obtain ⟨k,hk⟩:=P.externalStar_middle_complete hq i b hm
  refine ⟨⟨i,k⟩,?_⟩
  apply P.face_injective
  change P.face (P.fanOwner hq i k.castSucc)=P.face b
  rw [← P.fanFace_eq hq]
  exact hk

include P in
theorem fanLength_sum (hq : D.outsideCentral.card=0) :
    (∑ i : Fin D.centralBoundary.size,D.fanLength i)=13 := by
  have h:=Fintype.card_congr (Equiv.ofBijective (P.fanPosition hq)
    ⟨P.fanPosition_injective hq,P.fanPosition_surjective hq⟩)
  simpa only [Fintype.card_sigma,Fintype.card_fin] using h

theorem fanOwner_iterate (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i+1)) :
    P.fanOwner hq i k=(finRotate 13)^[k.val] (P.fanOwner hq i 0) := by
  refine Fin.induction ?_ ?_ k
  · rfl
  · intro j ih
    rw [P.fanOwner_next,ih]
    exact (Function.iterate_succ_apply' (finRotate 13) j.val (P.fanOwner hq i 0)).symm

theorem fanOwner_first_previous_last (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) : P.fanOwner hq i 0=
      P.fanOwner hq (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i)
        (Fin.last (D.fanLength (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i))) := by
  apply P.owner_injective
  rw [P.fanOwner_label,P.fanOwner_label,D.fanOwner_first,D.fanOwner_last]

theorem original_fanOwner (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i+1)) :
    D.fanOwner hq i k=P.index (DiskCovering.N23.Lower.Classification.PeeledFourteen.gamma (P.fanOwner hq i k)) := by
  apply D.owner_injective
  exact (P.fanOwner_label hq i k).symm

private theorem base_three_step_span : ∀ s : Fin 14,∀ j : Fin 13,∀ k : Fin 3,
    (finRotate 13)^[k.val] j=0 →
    DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan
      (DiskCovering.N23.Lower.Classification.PeeledFourteen.advance s (DiskCovering.N23.Lower.Classification.PeeledFourteen.gamma j))
      (DiskCovering.N23.Lower.Classification.PeeledFourteen.advance s (DiskCovering.N23.Lower.Classification.PeeledFourteen.gamma ((finRotate 13)^[3] j)))=4 := by
  native_decide

/-- A three-edge fan through the peeled base would span four original
owner steps, contradicting the actual two-edge owner window. This is the
physical reason the distinguished f_0 in an e=1 certificate is at most two. -/
theorem base_fanLength_le_two (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i))
    (hbase : P.fanOwner hq i k.castSucc=0) : D.fanLength i≤2 := by
  have hbound:=D.fanLength_bound hq i
  rw [P.boundary] at hbound
  by_contra hn
  have hf : D.fanLength i=3 := by omega
  have hstart : (finRotate 13)^[k.val] (P.fanOwner hq i 0)=0 := by
    change (finRotate 13)^[k.castSucc.val] (P.fanOwner hq i 0)=0
    rw [← P.fanOwner_iterate hq i k.castSucc]
    exact hbase
  have hfinite:=base_three_step_span P.start (P.fanOwner hq i 0)
    (Fin.cast hf k) hstart
  have hspan:=D.owner_two_edge_span
    (Finset.mem_filter.mp (D.fanOwner_neighbor hq i 0)).2
    (Finset.mem_filter.mp (D.fanOwner_neighbor hq i (Fin.last (D.fanLength i)))).2
  have hlast:=P.fanOwner_iterate hq i (Fin.last (D.fanLength i))
  rw [P.original_fanOwner hq i 0,
    P.original_fanOwner hq i (Fin.last (D.fanLength i)),hlast,Fin.val_last] at hspan
  have he : DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan
      (P.index (DiskCovering.N23.Lower.Classification.PeeledFourteen.gamma (P.fanOwner hq i 0)))
      (P.index (DiskCovering.N23.Lower.Classification.PeeledFourteen.gamma
        ((finRotate 13)^[D.fanLength i] (P.fanOwner hq i 0))))=4 := by
    simpa only [index,DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan,Fin.val_cast,P.boundary,hf] using hfinite
  rw [he,P.boundary] at hspan
  omega

/-- The distinguished base slot is obtained from the actual fan-edge
bijection, before any cyclic or reflection quotient is taken. -/
theorem distinguished_fan_exists (hq : D.outsideCentral.card=0) :
    ∃ i : Fin D.centralBoundary.size,∃ k : Fin (D.fanLength i),
      P.fanOwner hq i k.castSucc=0 ∧ 1≤D.fanLength i ∧ D.fanLength i≤2 := by
  obtain ⟨⟨i,k⟩,hk⟩:=P.fanPosition_surjective hq 0
  exact ⟨i,k,hk,by have h:=k.isLt;omega,P.base_fanLength_le_two hq i k hk⟩

/-- The peeled base retains the original cap witness and the original
OOI witness. The ear-tip disk remains a physical disk of the cover. -/
theorem base_shared_edge_bridge :
    length (vsub (D.center (P.original 1)) (D.center (P.third 0)))≤2*D.rho+
      2*Real.sqrt (D.rho^2-
        (length (vsub (D.center (P.original 0)) (D.center (P.original 2)))/2)^2) := by
  apply (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.shared_edge_bridge D) P.cap (P.face 0)
  · rw [P.cap_vertices];simp
  · rw [P.cap_vertices];simp
  · rw [P.cap_vertices];simp
  · exact (P.face_contains 0).1
  · exact (P.face_contains 0).2
  · exact (P.third_spec 0).1

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.B14Ear
