module

public import DiskCovering.N25.Lower.B15.DoubleFan.BalancedRing

@[expose] public section

/-! Original center adjacency suffices to recover all 23 annular faces.
For each two-step fan the sole additional edge is its middle owner-shell edge. -/

namespace DiskCovering.N25.Lower.B15.DoubleFan.Balanced
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
noncomputable section
open scoped Classical

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15) (hd : (deepSites C.center).card=2)

def Adjacent (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (b : Shell) (a c : Site) : Prop :=
  VoronoiAdjacent C.center (siteRaw C hB hd m b true a) (siteRaw C hB hd m b true c)

structure FanNeighbors (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (b : Shell) : Prop where
  support : ∀ i : Shell, let o := outer (ownerStart i+fanSize i)
    Adjacent C hB hd m b o (shell i) ∧ Adjacent C hB hd m b o (shell (i+1))
  middle : ∀ i : Shell, fanSize i=2 →
    Adjacent C hB hd m b (outer (ownerStart i+1)) (shell i)

theorem previous_end : ∀ i : Shell,
    outer (ownerStart (i-1)+fanSize (i-1)) = outer (ownerStart i) := by decide +kernel

private theorem side_neighbor (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (b : Shell)
    (P : FanNeighbors C hB hd m b) (i : Shell) (t : Nat) (ht : t ≤ fanSize i) :
    Adjacent C hB hd m b (outer (ownerStart i+t)) (shell i) := by
  by_cases h : t=0
  · subst t
    have hh := (P.support (i-1)).2
    simpa only [previous_end,sub_add_cancel,Nat.add_zero] using hh
  by_cases he : t=fanSize i
  · simpa only [he] using (P.support i).1
  have hc : fanSize i≤2 := by dsimp only [fanSize]; split <;> omega
  have ht1 : t=1 := by omega
  rw [ht1]
  exact P.middle i (by omega)

private theorem next_owner (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (b : Shell) (n : Nat) :
    Adjacent C hB hd m b (outer n) (outer (n+1)) := by
  let a : Anchor := Fin.ofNat 15 n
  have ha : outer a.val = outer n := Fin.ext (by simp [a, outer])
  have hb : outer (a.val+1) = outer (n+1) := Fin.ext (by simp [a, outer, Nat.add_mod])
  have hm0 : outer n ∈ pair a := by rw [←ha]; exact Finset.mem_insert_self _ _
  have hm1 : outer (n+1) ∈ pair a := by rw [←hb]; simp [pair]
  let j := index C hB m a
  have cell (z : Site) (hz : z∈pair a) :
      VoronoiCell C.center (siteRaw C hB hd m b true z) (C.boundary.switch j) := by
    rcases sites_owner C hB hd m b true a z hz with ho | ho
    · change siteRaw C hB hd m b true z=C.boundary.owner j at ho
      rw [ho]
      exact (C.boundary.switch_cells j).1
    · change siteRaw C hB hd m b true z=C.boundary.owner (C.boundary.next j) at ho
      rw [ho]
      exact (C.boundary.switch_cells j).2
  refine ⟨?_,C.boundary.switch j,cell _ hm0,cell _ hm1⟩
  intro he
  have hh := congrArg Fin.val ((sites C hB hd m b true).injective he)
  change n%15=(n+1)%15 at hh
  omega

theorem ring_of_neighbors (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (b : Shell)
    (P : FanNeighbors C hB hd m b) : RingSource C hB hd m b := by
  let site := siteRaw C hB hd m b true
  have face (a c d : Site) (hac : Adjacent C hB hd m b a c) (hcd : Adjacent C hB hd m b c d)
      (hda : Adjacent C hB hd m b d a) :
      ∃ f : VoronoiFace C.center, ∀ z ∈ ({a,c,d} : Face), site z ∈ f.val := by
    obtain ⟨f,hf⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face
      C.normalizedCover C.private_points hac hcd hda
    refine ⟨f,?_⟩
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> rw [hf] <;> simp [site]
  have rim (i : Shell) : Adjacent C hB hd m b (shell i) (shell (i+1)) := by
    have he : ∀ (u j : Shell), Classification.GeneralCentralCore.rimEdge 8
        (DiskCovering.N25.Lower.B15.DoubleFan.Central.shell (u+j)) (DiskCovering.N25.Lower.B15.DoubleFan.Central.shell (u+(j+1))) := by decide +kernel
    change VoronoiAdjacent C.center (siteRaw _ _ _ _ _ _ _) (siteRaw _ _ _ _ _ _ _)
    rw [site_shell,site_shell]
    exact Classification.GeneralCentralCoreActual.graph_rim C C.centralBoundary (DiskCovering.N25.Lower.B15.DoubleFan.Central.parameters C hB hd) _ _ (he b i)
  intro t ht
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
  rcases List.mem_append.mp hi with ho | ho
  · obtain rfl := List.mem_singleton.mp ho
    exact face _ _ _ (P.support i).1 (rim i) (P.support i).2.symm
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ho
    have hj' := List.mem_range.mp hj
    exact face _ _ _ (next_owner C hB hd m b (ownerStart i+j))
      (side_neighbor C hB hd m b P i (j+1) (by omega))
      (side_neighbor C hB hd m b P i j (by omega)).symm

theorem neighbors_impossible (hn : ¬ DiskCovering.N25.Lower.B15.DoubleFan.Central.Chord C hB hd) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15)
    (b : Shell) (P : FanNeighbors C hB hd m b) : False :=
  ring_impossible C hB hd hn m b (ring_of_neighbors C hB hd m b P)

end
end DiskCovering.N25.Lower.B15.DoubleFan.Balanced
