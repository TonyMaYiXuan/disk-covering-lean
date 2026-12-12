module

public import DiskCovering.N27.Lower.B15.OneDeep.Bundle00
meta import DiskCovering.N27.Lower.B15.OneDeep.Bundle00
public import DiskCovering.N27.Lower.Classification.OneDeepNeighborActual
meta import DiskCovering.N27.Lower.Classification.OneDeepNeighborActual

@[expose] public section


/-! The common actual geometry for the two remaining fifteen-owner
single-deep parents.  All source, central, cut and outer labels use this
one injective map of 27 physical sites.  The central chord and degree
restrictions are proved here from the actual competitor. -/
namespace DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepGeometry
open DiskCovering.N27.Lower.Classification (ActualBoundaryDiagram ActualCompetitor)
open DiskCovering.N27.Lower.Residual DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.N27.Lower.Exact.BoundaryDihedral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.SupportAccounting DiskCovering.N27.Lower.Classification.ShortPaths
open DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepFinite DiskCovering.N27.Lower.Classification.BoundarySourceRealization
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} {k : ℕ} {C : ActualCompetitor R} {w : DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.Word k}
variable (D : ActualBoundaryDiagram C (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.support w))

def vertex (X : Fin C.siteCount) (i : Fin 27) : Fin C.siteCount :=
  if ho : i.val<15 then D.owner ⟨i.val,ho⟩
  else if hs : i.val<15+k then D.shell ⟨i.val-15,by omega⟩
  else if i.val=26 then C.originLabel else X

@[simp] theorem vertex_owner (X : Fin C.siteCount) (i : Fin 15) :
    vertex D X (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.ownerLabel i)=D.owner i := by
  change (if ho : i.val < 15 then D.owner ⟨i.val,ho⟩ else _) = D.owner i
  rw [dite_eq_left i.isLt]

@[simp] theorem vertex_shell (hk : k≤11) (X : Fin C.siteCount) (j : Fin k) :
    vertex D X (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.shellLabel hk j)=D.shell j := by
  have hn : ¬15+j.val<15 := by omega
  have hl : 15+j.val<15+k := by have := j.isLt;omega
  change (if ho : 15+j.val < 15 then D.owner ⟨15+j.val,ho⟩
    else if hs : 15+j.val < 15+k then D.shell ⟨15+j.val-15,by omega⟩
    else if 15+j.val=26 then C.originLabel else X) = D.shell j
  rw [dite_eq_right hn,dite_eq_left hl]
  exact congrArg D.shell (Fin.ext (by change 15+j.val-15=j.val; omega))

@[simp] theorem vertex_deep (hk : k≤11) (X : Fin C.siteCount) :
    vertex D X 26=C.originLabel := by
  have hn : ¬26<15+k := by omega
  simp [vertex,hn]

@[simp] theorem vertex_outside (h10 : k=10) (X : Fin C.siteCount) :
    vertex D X 25=X := by simp [vertex,h10]

private theorem central_shell_label (hk : k≤11) (j : Fin k) :
    centralLabel hk (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.shellLabel j) = DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.shellLabel hk j := by
  change (if h : j.val < k then (⟨15+j.val,by omega⟩ : Fin 27) else 26) = _
  rw [dite_eq_left j.isLt]
  exact Fin.ext rfl

theorem vertex_central (hk : k≤11) (X : Fin C.siteCount) (j : Fin (k+1)) :
    vertex D X (centralLabel hk j)=DiskCovering.N27.Lower.Classification.OneDeepDiagram.center D j := by
  refine Fin.addCases ?_ ?_ j
  · intro a
    change vertex D X (centralLabel hk (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.shellLabel a)) =
      DiskCovering.N27.Lower.Classification.OneDeepDiagram.center D (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.shellLabel a)
    rw [central_shell_label,vertex_shell,DiskCovering.N27.Lower.Classification.OneDeepDiagram.center_shell]
  · intro a
    have ha : a=(0 : Fin 1) := Subsingleton.elim _ _
    subst a
    change vertex D X (centralLabel hk (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.deepLabel k)) =
      DiskCovering.N27.Lower.Classification.OneDeepDiagram.center D (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.deepLabel k)
    have he : centralLabel hk (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.deepLabel k)=26 := by
      simp [centralLabel,DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.deepLabel]
    rw [he,vertex_deep D hk,DiskCovering.N27.Lower.Classification.OneDeepDiagram.center_deep]

theorem label_cases (hk : k≤11) (ht : k=10 ∨ k=11) (i : Fin 27) :
    (∃ a : Fin 15,i=DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.ownerLabel a) ∨
    (∃ j : Fin (k+1),i=centralLabel hk j) ∨ (k=10 ∧ i=25) := by
  by_cases ho : i.val<15
  · exact Or.inl ⟨⟨i.val,ho⟩,Fin.ext rfl⟩
  by_cases hd : i.val=26
  · right;left
    refine ⟨DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.deepLabel k,?_⟩
    apply Fin.ext
    simpa [centralLabel,DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.deepLabel] using hd
  by_cases hs : i.val<15+k
  · right;left
    let j : Fin k := ⟨i.val-15,by omega⟩
    refine ⟨DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.shellLabel j,?_⟩
    rw [central_shell_label]
    exact Fin.ext (by dsimp [j,DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.shellLabel]; omega)
  · right;right
    have hi := i.isLt
    refine ⟨by omega,Fin.ext ?_⟩
    omega

theorem owner_ne_central (a : Fin 15) (j : Fin (k+1)) :
    D.owner a≠DiskCovering.N27.Lower.Classification.OneDeepDiagram.center D j := by
  intro he
  exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp
    (C.block_subset_nonowners (DiskCovering.N27.Lower.Classification.OneDeepDiagram.center_mem_block D j)) (he ▸ D.owner_mem a)

theorem owner_ne_outside (X : Fin C.siteCount) (hX : X∈C.outsideBlock) (a : Fin 15) :
    D.owner a≠X := by
  intro he
  exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (Finset.mem_sdiff.mp hX).1 (he ▸ D.owner_mem a)

theorem central_ne_outside (X : Fin C.siteCount) (hX : X∈C.outsideBlock)
    (j : Fin (k+1)) : DiskCovering.N27.Lower.Classification.OneDeepDiagram.center D j≠X := by
  intro he
  exact (Finset.mem_sdiff.mp hX).2 (he ▸ DiskCovering.N27.Lower.Classification.OneDeepDiagram.center_mem_block D j)

theorem vertex_injective (hk : k≤11) (ht : k=10 ∨ k=11) (X : Fin C.siteCount)
    (hX : k=10 → X∈C.outsideBlock) : Function.Injective (vertex D X) := by
  intro a b hab
  rcases label_cases hk ht a with ⟨a,rfl⟩|⟨a,rfl⟩|⟨h10,rfl⟩
  · rcases label_cases hk ht b with ⟨b,rfl⟩|⟨b,rfl⟩|⟨h10,rfl⟩
    · rw [vertex_owner,vertex_owner] at hab
      exact congrArg DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.ownerLabel (D.owner_injective hab)
    · rw [vertex_owner,vertex_central D hk] at hab
      exact False.elim (owner_ne_central D a b hab)
    · rw [vertex_owner,vertex_outside D h10] at hab
      exact False.elim (owner_ne_outside D X (hX h10) a hab)
  · rcases label_cases hk ht b with ⟨b,rfl⟩|⟨b,rfl⟩|⟨h10,rfl⟩
    · rw [vertex_central D hk,vertex_owner] at hab
      exact False.elim (owner_ne_central D b a hab.symm)
    · rw [vertex_central D hk,vertex_central D hk] at hab
      exact congrArg (centralLabel hk) (DiskCovering.N27.Lower.Classification.OneDeepDiagram.center_injective D hab)
    · rw [vertex_central D hk,vertex_outside D h10] at hab
      exact False.elim (central_ne_outside D X (hX h10) a hab)
  · rcases label_cases hk ht b with ⟨b,rfl⟩|⟨b,rfl⟩|⟨h10',rfl⟩
    · rw [vertex_outside D h10,vertex_owner] at hab
      exact False.elim (owner_ne_outside D X (hX h10) b hab.symm)
    · rw [vertex_outside D h10,vertex_central D hk] at hab
      exact False.elim (central_ne_outside D X (hX h10) b hab.symm)
    · rfl

theorem owner_step (i : Fin 15) :
    VoronoiAdjacent C.centers (D.owner i) (D.owner (finRotate 15 i)) := by
  have ha := DiskCovering.N27.Lower.Classification.BoundaryGraph.actual_owner_edge C D.owner_count D.shell_count (D.relabel.frame.anchor i)
  change VoronoiAdjacent C.centers
    (DiskCovering.N27.Lower.Classification.BoundaryLabels.center C D.owner_count D.shell_count (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerLabel (D.relabel.owner i)))
    (DiskCovering.N27.Lower.Classification.BoundaryLabels.center C D.owner_count D.shell_count
      (DiskCovering.N27.Lower.Classification.BoundaryLabels.ownerLabel (D.relabel.owner (finRotate 15 i))))
  rcases D.relabel.owner_edge i with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · rw [h₀,h₁];exact ha
  · rw [h₀,h₁];exact voronoiDualGraph_symmetric C.centers ha

theorem owner_edges_realized (X : Fin C.siteCount) :
    FacesRealized C (vertex D X) ownerEdges := by
  intro F hF
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hF
  apply face_of_pair C _ (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.ownerLabel a)
    (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.ownerLabel (finRotate 15 a))
  rw [vertex_owner,vertex_owner]
  exact Or.inr (owner_step D a)

theorem add_owner_edges (X : Fin C.siteCount) {F : Finset (Finset ℕ)}
    (hF : FacesRealized C (vertex D X) F) :
    FacesRealized C (vertex D X) (F∪ownerEdges) := by
  intro f hf
  rcases Finset.mem_union.mp hf with hf|hf
  · exact hF f hf
  · exact owner_edges_realized D X f hf

theorem near_owner_adj (hk : k≤11) (X : Fin C.siteCount) {F : Finset (Finset ℕ)}
    (hF : FacesRealized C (vertex D X) F) (j : Fin k) (o : Fin 15)
    (ho : o∈DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.near F j) : VoronoiAdjacent C.centers (D.owner o) (D.shell j) := by
  obtain ⟨f,hf,hom,hjm⟩ := (Finset.mem_filter.mp ho).2
  have h := hF f hf (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.ownerLabel o) (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.shellLabel hk j) hom hjm
  rw [vertex_owner,vertex_shell D hk] at h
  rcases h with he|ha
  · exact False.elim (D.owner_ne_shell o j he)
  · exact ha

theorem graph_sound (hk : k≤11) (X : Fin C.siteCount) (hinj : Function.Injective (vertex D X))
    (hdeep : C.blockDeep.card=1) {F : Finset (Finset ℕ)}
    (hF : FacesRealized C (vertex D X) F) (a b : Fin 27)
    (hab : graph hk F (DiskCovering.N27.Lower.Classification.OneDeepGraph.actual D hdeep) a b=true) :
    VoronoiAdjacent C.centers (vertex D X a) (vertex D X b) := by
  obtain ⟨hne,hedge⟩ := Bool.and_eq_true_iff.mp hab
  have hne' : a≠b := of_decide_eq_true hne
  rcases Bool.or_eq_true_iff.mp hedge with ho|hi
  · obtain ⟨f,hf,hpair⟩ := (Finset.checkAny_eq_true _ _).mp ho
    exact (hF f hf a b (of_decide_eq_true hpair).1 (of_decide_eq_true hpair).2).resolve_left
      (fun he => hne' (hinj he))
  · obtain ⟨p,hp,hpair⟩ := (Finset.checkAny_eq_true _ _).mp hi
    have h := DiskCovering.N27.Lower.Classification.OneDeepGraph.actual_edge D hdeep p.1 p.2 hp
    rcases of_decide_eq_true hpair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa only [vertex_central D hk] using h
    · rw [vertex_central D hk,vertex_central D hk]
      exact voronoiDualGraph_symmetric C.centers h

variable (r : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data 15 k)
variable (hr : D.relabel.owner=ownerEquiv (Nat.le_succ_of_le (Nat.le_succ 15)) r)

theorem span_invariant (a b : Fin 15) :
    cyclicSpan (owner r a) (owner r b)=cyclicSpan a b := by
  have h : ∀ reverse : Bool,∀ base a b : Fin 15,
      cyclicSpan (DiskCovering.N27.Lower.Exact.BoundaryDihedral.map reverse base a) (DiskCovering.N27.Lower.Exact.BoundaryDihedral.map reverse base b)=
        cyclicSpan a b := by native_decide
  exact h r.ownerReverse r.ownerBase a b

theorem raw_support_injective (hi : Function.Injective (DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus.support w)) :
    Function.Injective (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C D.owner_count D.shell_count) := by
  intro a b hab
  obtain ⟨a,rfl⟩ := D.relabel.edge.surjective a
  obtain ⟨b,rfl⟩ := D.relabel.edge.surjective b
  rw [D.support_binding,D.support_binding] at hab
  exact congrArg D.relabel.edge (hi (D.relabel.owner.injective hab))

include hr in
theorem admissible_actual (hk : k≤11) (X : Fin C.siteCount)
    (hdeep : C.blockDeep.card=1) (haux : C.outsideBlock.card≤1)
    (F : Finset (Finset ℕ)) (hF : FacesRealized C (vertex D X) F) :
    admissible w F (DiskCovering.N27.Lower.Classification.OneDeepGraph.actual D hdeep)=true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    intro h10 hi
    rw [DiskCovering.N27.Lower.Classification.OneDeepGraph.actual_neighbors_card]
    exact C.fifteen_ten_neighbor_degree_nine D.owner_count (D.shell_count.trans h10)
      hdeep haux (C.cycleSupportOwner_injective_of_labels D.owner_count D.shell_count
        (raw_support_injective D hi))
  · refine (Finset.checkAll_eq_true _ _).mpr (fun p hp => decide_eq_true (fun ha hb => ?_))
    let a : Fin k := ⟨p.1.val,ha⟩
    let b : Fin k := ⟨p.2.val,hb⟩
    have hpa : p.1=DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.shellLabel a := Fin.ext rfl
    have hpb : p.2=DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.shellLabel b := Fin.ext rfl
    have hadj := DiskCovering.N27.Lower.Classification.OneDeepGraph.actual_edge D hdeep p.1 p.2 hp
    rw [hpa,hpb,DiskCovering.N27.Lower.Classification.OneDeepDiagram.center_shell,DiskCovering.N27.Lower.Classification.OneDeepDiagram.center_shell] at hadj
    by_cases hnear : finRotate k a=b ∨ finRotate k b=a
    · exact Or.inl hnear
    right
    constructor
    · apply Finset.disjoint_left.mpr
      intro o hoa hob
      exact D.chord_no_common_owner hnear hadj o
        (near_owner_adj D hk X hF a o hoa) (near_owner_adj D hk X hF b o hob)
    · intro o ho q hq
      let path : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Walk (D.owner o) (D.owner q) :=
        .cons (near_owner_adj D hk X hF a o ho) (.cons hadj
          (.cons (voronoiDualGraph_symmetric C.centers (near_owner_adj D hk X hF b q hq)) .nil))
      have h := D.owner_path_span_three (by decide : 15≤16) path (Nat.le_refl 3)
      rw [hr] at h
      change cyclicSpan (owner r o) (owner r q)≤5 at h
      rwa [span_invariant r] at h

include hr in
theorem clause_excluded (hk : k≤11) (ht : k=10 ∨ k=11)
    (X : Fin C.siteCount) (hX : k=10 → X∈C.outsideBlock)
    (hdeep : C.blockDeep.card=1) (F : Finset (Finset ℕ))
    (hF : FacesRealized C (vertex D X) F)
    (c : Clause) (hc : c.check=true)
    (hs : c.supported (graph hk F (DiskCovering.N27.Lower.Classification.OneDeepGraph.actual D hdeep))=true) : False := by
  have hinj := vertex_injective D hk ht X hX
  apply B15OneDeepFinite.Clause.excluded C D.count c hc r.ownerReverse r.ownerBase
    (vertex D X) hinj
  · intro j
    rw [vertex_owner,D.owner_binding,hr]
    rfl
  · intro p hp
    exact graph_sound D hk X hinj hdeep hF p.1 p.2 (List.all_eq_true.mp hs p hp)



end
end DiskCovering.N27.Lower.B15.OneDeep.Classification.B15OneDeepGeometry
