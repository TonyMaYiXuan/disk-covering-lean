module

public import DiskCovering.N23.Lower.Classification.R1SupportResidual
public import DiskCovering.N23.Lower.Classification.R1SelectedCollisionMate

@[expose] public section

/-! Every ORIGINAL zero fan in the full B14, eight-shallow, single-deep
parent lies at a neighbor of the original root. An existing zero gives
one original repeat, hence one selected repeat in every original origin
star. The selected collision produces a true zero fan; the proved unique
zero-fan theorem identifies its physical index with the GIVEN index.
No upper bound of seven charges or assumed selected location is used. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped Classical BigOperators
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

/-- The original zero at the specified index has a selected collision
on precisely its two adjacent rim edges. The index identification uses
actual uniqueness of zero fans, not equality of a relaxation count.
-/
theorem r1_zero_fan_charge_pair (hz : ShellNeighbors D S)
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=0) :
    ∃ c d : Charge D S,c≠d ∧
      chargeEdge D S hz c=previous D.centralBoundary i ∧
      chargeEdge D S hz d=i ∧ chargeOwner D S hz c=chargeOwner D S hz d := by
  have hrepeatMem:=D.zero_support_repeated hq i hi
  have hrepeatPos : 0<D.centralAngularCycle.repeatedOwners.card:=
    Finset.card_pos.mpr ⟨D.centralSupportSlot i,hrepeatMem⟩
  have hrepeatLe:=D.b14_repeated_support_count_le_one hB hs hq
  have hrepeat : D.centralAngularCycle.repeatedOwners.card=1:=by omega
  have hselected : (selectedRepeatedOwners D S hz).card=1:=
    r1_selected_repeat_one_of_original_repeat_one D S hB hs hd hq hrepeat
  obtain ⟨o,ho⟩:=Finset.card_pos.mp (show 0<(selectedRepeatedOwners D S hz).card by omega)
  have htwo:=(mem_selectedRepeatedOwners D S hz o).mp ho
  change 2≤(selectedFiber D S hz o).card at htwo
  obtain ⟨c,hc,d,hd',hcd⟩:=Finset.one_lt_card.mp
    (show 1<(selectedFiber D S hz o).card by omega)
  have howner : chargeOwner D S hz c=chargeOwner D S hz d:=
    ((mem_selectedFiber D S hz o c).mp hc).trans
      ((mem_selectedFiber D S hz o d).mp hd').symm
  have identify (a b : Charge D S)
      (hzero : D.fanLength (finRotate D.centralBoundary.size (chargeEdge D S hz a))=0)
      (hnext : chargeEdge D S hz b=
        finRotate D.centralBoundary.size (chargeEdge D S hz a)) :
      chargeEdge D S hz a=previous D.centralBoundary i ∧ chargeEdge D S hz b=i := by
    have hidx : finRotate D.centralBoundary.size (chargeEdge D S hz a)=i:=
      D.b14_true_zero_fans_equal hB hs hq _ i hzero hi
    refine ⟨?_,hnext.trans hidx⟩
    apply (finRotate D.centralBoundary.size).injective
    rw [next_previous]
    exact hidx
  rcases selected_collision_zero_b14 D S hz hB hq hcd howner with h|h
  · obtain ⟨hcprev,hdi⟩:=identify c d h.1 h.2
    exact ⟨c,d,hcd,hcprev,hdi,howner⟩
  · obtain ⟨hdprev,hci⟩:=identify d c h.1 h.2
    exact ⟨d,c,hcd.symm,hdprev,hci,howner.symm⟩

theorem r1_zero_fan_selected_edges (hz : ShellNeighbors D S)
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=0) :
    previous D.centralBoundary i∈selectedRimEdges D S hz ∧
      i∈selectedRimEdges D S hz := by
  obtain ⟨c,d,_,hc,hd',_⟩:=r1_zero_fan_charge_pair D S hz hB hs hd hq i hi
  exact ⟨Finset.mem_image.mpr ⟨c,Finset.mem_univ _,hc⟩,
    Finset.mem_image.mpr ⟨d,Finset.mem_univ _,hd'⟩⟩

/-- Full-parent statement, including all eight-charge stars and both
cap counts: every given original zero fan is at an original root spoke.
-/
theorem r1_zero_fan_is_root_neighbor
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=0) :
    VoronoiAdjacent D.center S.site (D.centralBoundary.vertex i) := by
  let hz:=single_deep_shell_neighbors D S hd
  obtain ⟨hp,hn⟩:=r1_zero_fan_selected_edges D S hz hB hs hd hq i hi
  exact selected_zero_is_root_neighbor D S hz hd hq i hp hn hi

/-- Every actual nonneighbor has a positive original outer fan.
This retains the vertex label and can be used in later root-position
or patch-region budgets without choosing a different zero.
-/
theorem r1_nonroot_fan_positive
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size)
    (hi : ¬VoronoiAdjacent D.center S.site (D.centralBoundary.vertex i)) :
    0<D.fanLength i :=
  Nat.pos_of_ne_zero (fun hzero=>hi (r1_zero_fan_is_root_neighbor D S hB hs hd hq i hzero))

/-- In particular both endpoints of every unselected original rim edge
have positive fans. No collision can be hidden at an omitted rim edge.
-/
theorem r1_unselected_edge_fans_positive (hz : ShellNeighbors D S)
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (hi : i∉selectedRimEdges D S hz) :
    0<D.fanLength i ∧ 0<D.fanLength (finRotate D.centralBoundary.size i) := by
  have hnot : ¬(VoronoiAdjacent D.center S.site (D.centralBoundary.vertex i) ∨
      VoronoiAdjacent D.center S.site
        (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))) :=
    fun h=>hi ((mem_selectedRimEdges_iff D S hz i).mpr h)
  exact ⟨r1_nonroot_fan_positive D S hB hs hd hq i (not_or.mp hnot).1,
    r1_nonroot_fan_positive D S hB hs hd hq _ (not_or.mp hnot).2⟩

/-- Actual mate ports at the SPECIFIED zero fan, retaining their
physical common endpoint and the two original adjacent rim edges. -/
theorem r1_zero_fan_root_ports (hz : ShellNeighbors D S)
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (hi : D.fanLength i=0) :
    ∃ p q : Port D S,
      other p.1 p.2=D.centralBoundary.vertex i ∧
      other q.1 q.2=D.centralBoundary.vertex i ∧
      p.1≠q.1 ∧ mate D S p=q ∧
      portEdge D S hz p.1 p.2=previous D.centralBoundary i ∧
      portEdge D S hz q.1 q.2=i :=
  root_neighbor_rim_ports D S hz i (r1_zero_fan_is_root_neighbor D S hB hs hd hq i hi)

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
