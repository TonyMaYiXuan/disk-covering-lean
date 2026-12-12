module

public import DiskCovering.N27.Lower.B14.RingArea.ActualWord
meta import DiskCovering.N27.Lower.B14.RingArea.ActualWord
public import DiskCovering.N27.Lower.Classification.ActualOuterArc
meta import DiskCovering.N27.Lower.Classification.ActualOuterArc

@[expose] public section

namespace DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
open DiskCovering.N27.Lower.Classification (ActualCompetitor)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.N27.Lower.Classification.ActualShellOuterLink DiskCovering.N27.Lower.Classification.SupportRunOrder DiskCovering.N27.Lower.Classification.ActualOuterArc
open DiskCovering.N27.Lower.Classification.ShortPaths

private theorem midpoint_check : ∀ a c : Fin 14,
    a ≠ DiskCovering.N27.Lower.Classification.ShellArcData.point a 2 ∧
    (a ≠ c → cyclicSpan a c ≤ 1 → cyclicSpan c (DiskCovering.N27.Lower.Classification.ShellArcData.point a 2) ≤ 2 →
      c = DiskCovering.N27.Lower.Classification.ShellArcData.point a 1) := by native_decide

private theorem midpoint {m : ℕ} (hm : m = 14) (a c : Fin m) :
    a ≠ DiskCovering.N27.Lower.Classification.ShellArcData.point a 2 ∧
    (a ≠ c → cyclicSpan a c ≤ 1 → cyclicSpan c (DiskCovering.N27.Lower.Classification.ShellArcData.point a 2) ≤ 2 →
      c = DiskCovering.N27.Lower.Classification.ShellArcData.point a 1) := by
  subst m
  exact midpoint_check a c

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)
local instance : NeZero D.size := ⟨by have := D.size_ge_three; omega⟩

/-- Two owner neighbors separated by exactly two owner steps force their
intermediate owner to be an actual neighbor of this same shell site.
The link contributes one edge; B14 one-edge and two-edge owner spans
determine its second endpoint. -/
theorem middle_adjacent (hB : C.owners.card = 14) (ha : C.outsideBlock.card = 0)
    (j : Fin D.size) (a : Fin C.ownerCycle.count)
    (hleft : VoronoiAdjacent C.centers (D.vertex j) (C.ownerCycle.owner a))
    (hright : VoronoiAdjacent C.centers (D.vertex j)
      (C.ownerCycle.owner (DiskCovering.N27.Lower.Classification.ShellArcData.point a 2))) :
    VoronoiAdjacent C.centers (D.vertex j) (C.ownerCycle.owner (DiskCovering.N27.Lower.Classification.ShellArcData.point a 1)) := by
  classical
  let b := DiskCovering.N27.Lower.Classification.ShellArcData.point a 2
  let x : OwnerNeighbor C D j := ⟨⟨C.ownerCycle.owner a,hleft⟩,
    (C.ownerCycle_exact _).mpr ⟨a,rfl⟩⟩
  let y : OwnerNeighbor C D j := ⟨⟨C.ownerCycle.owner b,hright⟩,
    (C.ownerCycle_exact _).mpr ⟨b,rfl⟩⟩
  let G := ownerLink C D j
  have hcount := C.ownerCycle_count.trans hB
  have hxy : x ≠ y := by
    intro he
    exact (midpoint hcount a a).1 (C.ownerCycle.owner_injective
      (congrArg (fun o : OwnerNeighbor C D j => o.val.val) he))
  have hdegree := DiskCovering.Geometry.FiniteComplex.FiniteLinkMaxDegree.degree_pos_of_connected G
    (owner_link_connected C D ha C.all_deep_in_block j) x y hxy
  rw [← G.card_neighborFinset_eq_degree] at hdegree
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hdegree
  have hadj := (G.mem_neighborFinset x z).mp hz
  have hz' : (activeLink C.centers (D.vertex j)).Adj x.val z.val := hadj
  obtain ⟨hxz,f,_,hxf,hzf⟩ := (activeLink_adj_iff x.val z.val).mp hz'
  obtain ⟨c,hc⟩ := (C.ownerCycle_exact _).mp z.property
  have hne : a ≠ c := by
    intro equ
    apply hxz
    exact Subtype.ext ((congrArg C.ownerCycle.owner equ).trans hc)
  have hphysical : (siteGraph C.centers).Adj (C.ownerCycle.owner a) (C.ownerCycle.owner c) := by
    rw [hc]
    exact C.face_adjacency f hxf hzf (fun he => hxz (Subtype.ext he))
  have hspan : cyclicSpan a c ≤ 1 := by
    have h := C.owner_one_edge_span (SimpleGraph.Walk.cons hphysical SimpleGraph.Walk.nil)
      (by simp)
    simpa [hB] using h
  have hspan' : cyclicSpan c b ≤ 2 := by
    have hnear : VoronoiAdjacent C.centers (D.vertex j) (C.ownerCycle.owner c) := hc.symm ▸ z.val.property
    simpa [hB] using C.owner_common_neighbor_span hnear.symm hright
  have he := (midpoint hcount a c).2 hne hspan hspan'
  rw [← he,hc]
  exact z.val.property

/-- The two end supporters of each short physical sector are original
shell neighbors, in the order selected by the one global reflection. -/
theorem sector_endpoints (L : ActualSupportLift C D) (j : Fin D.size) :
    VoronoiAdjacent C.centers (D.vertex j) (C.ownerCycle.owner (sectorStart C D L j)) ∧
    VoronoiAdjacent C.centers (D.vertex j) (C.ownerCycle.owner (sectorEnd C D L j)) := by
  have hlo := (leftSupport C D j).val.property
  have hhi := (rightSupport C D j).val.property
  cases hr : L.reverse <;>
    simp only [sectorStart,sectorEnd,hr,Bool.false_eq_true,ite_false,ite_true,
      C.supportCycleIndex_label]
  · exact ⟨hlo,hhi⟩
  · exact ⟨hhi,hlo⟩

/-- Every owner vertex on a physical B14 sector of positive width one or
two is an original neighbor. Width zero includes just its repeated endpoint. -/
theorem sector_neighbor (hB : C.owners.card = 14) (ha : C.outsideBlock.card = 0)
    (L : ActualSupportLift C D) (j : Fin D.size) (d : ℕ)
    (hd : d ≤ L.increment (previous D j)) :
    VoronoiAdjacent C.centers (D.vertex j)
      (C.ownerCycle.owner (DiskCovering.N27.Lower.Classification.ShellArcData.point (sectorStart C D L j) d)) := by
  let a := sectorStart C D L j
  let b := sectorEnd C D L j
  let w := L.increment (previous D j)
  have hlen : DiskCovering.N27.Lower.Classification.ShellArcData.position a b = w := sector_length C D L j
  have hfinish : DiskCovering.N27.Lower.Classification.ShellArcData.point a w = b := by
    rw [← hlen]
    exact DiskCovering.N27.Lower.Classification.AnnularCutFilling.owner_point_position C a b
  have hb := sector_endpoints C D L j
  have hle : w ≤ 2 := increment_le_two C D (C.ownerCycle_count.trans hB) L _
  change d ≤ w at hd
  change VoronoiAdjacent C.centers (D.vertex j) (C.ownerCycle.owner (DiskCovering.N27.Lower.Classification.ShellArcData.point a d))
  by_cases hz : d = 0
  · simpa only [hz,DiskCovering.N27.Lower.Classification.ShellArcData.point_zero] using hb.1
  by_cases hw : d = w
  · simpa only [hw,hfinish] using hb.2
  have he : w = 2 := by omega
  have hi : d = 1 := by omega
  rw [he] at hfinish
  rw [hi]
  exact middle_adjacent C D hB ha j a hb.1 (hfinish.symm ▸ hb.2)

/-- Each step in the original sector has its own actual SOO face and
the same three original rods. -/
theorem sector_face (hB : C.owners.card = 14) (ha : C.outsideBlock.card = 0)
    (L : ActualSupportLift C D) (j : Fin D.size) (d : ℕ)
    (hd : d < L.increment (previous D j)) :
    ∃ f : C.Face, f.val = {D.vertex j,
      C.ownerCycle.owner (DiskCovering.N27.Lower.Classification.ShellArcData.point (sectorStart C D L j) d),
      C.ownerCycle.owner (DiskCovering.N27.Lower.Classification.ShellArcData.point (sectorStart C D L j) (d+1))} := by
  let a := sectorStart C D L j
  have hleft := sector_neighbor C D hB ha L j d hd.le
  have hright := sector_neighbor C D hB ha L j (d+1) hd
  have hedge := DiskCovering.N27.Lower.Classification.OwnerBoundaryCoefficients.owner_step_adjacent C (DiskCovering.N27.Lower.Classification.ShellArcData.point a d)
  rw [DiskCovering.N27.Lower.Classification.AnnularCutFilling.owner_next_point] at hedge
  exact C.clique_has_actual_face hleft hedge hright.symm

end
end DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
