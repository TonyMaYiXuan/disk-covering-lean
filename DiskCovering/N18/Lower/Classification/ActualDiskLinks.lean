module

public import DiskCovering.N18.Lower.Classification.ActualDiskFinite
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkLists

@[expose] public section

/-! Complete actual vertex links.  The local face reachability is obtained
from the previously proved connected actual neighbor link, not from a
normal-form or disk-topology assumption. -/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Rod (orient)
open Geometry.Basic (cross length vsub)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open scoped Classical
open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteLinkEuler
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

theorem faces_reachable_of_shared_pair (v a : Vertex P) (hva : v ≠ a)
    (f g : Face P) (hvf : v ∈ f.val) (haf : a ∈ f.val)
    (hvg : v ∈ g.val) (hag : a ∈ g.val) :
    (localFaceGraph P v).Reachable f g := by
  by_cases hfg : f = g
  · subst g
    exact SimpleGraph.Reachable.rfl
  · apply SimpleGraph.Adj.reachable
    refine ⟨hfg, s(v,a), by simp, ?_, ?_⟩
    · exact (pair_incident_iff P f v a).2 ⟨hva, hvf, haf⟩
    · exact (pair_incident_iff P g v a).2 ⟨hva, hvg, hag⟩

/-- All faces at an actual site are linked through edges at that same
site.  This is the line-graph consequence of the connected neighbor link. -/
theorem localFaceReach (v : Vertex P) (f g : Face P)
    (hvf : v ∈ f.val) (hvg : v ∈ g.val) :
    (localFaceGraph P v).Reachable f g := by
  obtain ⟨a, a', _, hva, _, hfa⟩ := (triangle P f).exists_other_two
    (graph P) (triangle_valid P f) v (by simpa only [vertices_eq] using hvf)
  obtain ⟨b, b', _, hvb, _, hgb⟩ := (triangle P g).exists_other_two
    (graph P) (triangle_valid P g) v (by simpa only [vertices_eq] using hvg)
  have haf : a ∈ f.val := by
    rw [← vertices_eq, hfa]
    simp
  have hbg : b ∈ g.val := by
    rw [← vertices_eq, hgb]
    simp
  have hreach := neighbor_link_connected P v a b hva hvb
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  have htransport (p : Vertex P)
      (hp : Relation.ReflTransGen (triangleLinkGraph (triangle P) v).Adj a p) :
      ∀ h : Face P, v ∈ h.val → p ∈ h.val →
        (localFaceGraph P v).Reachable f h := by
    induction hp with
    | refl =>
        intro h hvh hah
        exact faces_reachable_of_shared_pair P v a hva.ne f h hvf haf hvh hah
    | @tail u w _ huw ih =>
        intro h hvh hwh
        obtain ⟨_, _huv, hwv, t, hvt, hut, hwt⟩ := huw
        have hvt' : v ∈ t.val := by simpa only [vertices_eq] using hvt
        have hut' : u ∈ t.val := by simpa only [vertices_eq] using hut
        have hwt' : w ∈ t.val := by simpa only [vertices_eq] using hwt
        exact (ih t hvt' hut').trans
          (faces_reachable_of_shared_pair P v w hwv.symm t h hvt' hwt' hvh hwh)
  exact htransport b hreach g hvg hbg

theorem local_faces_reachable (v : Vertex P) (f g : Face P)
    (hf : v ∈ f.val) (hg : v ∈ g.val) :
    (localFaceGraph P v).Reachable f g := localFaceReach P v f g hf hg

theorem outer_face_reachable (i : Fin P.boundary.count) (f : Face P)
    (hf : P.boundary.owner i ∈ f.val) :
    (localFaceGraph P (P.boundary.owner i)).Reachable (boundaryFace P i) f := by
  apply localFaceReach P _ _ _ _ hf
  exact ((pair_incident_iff P _ _ _).1 (boundaryFace_incident P i)).2.1

theorem inner_pair_not_boundary {v a : Vertex P}
    (hv : v ∉ P.diagram.toPreparedCover.boundaryOwners) (hva : v ≠ a) :
    ¬ boundaryEdge P s(v,a) := by
  intro hb
  obtain ⟨q, hq, hvq, _⟩ := (boundary_pair_iff P v a hva).1 hb
  apply hv
  change v ∈ unitBoundaryCells P.diagram.center
  simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨q, hq, hvq⟩

abbrev Neighbor (v : Vertex P) := {a : Vertex P // (graph P).Adj v a}

def link (v : Vertex P) : SimpleGraph (Neighbor P v) :=
  activeLinkGraph (triangle P) (graph P) v

theorem link_connected (v : Vertex P) : (link P v).Connected := by
  obtain ⟨f, hvf⟩ := vertex_has_face P v
  obtain ⟨a, b, _, hva, _, _⟩ := (triangle P f).exists_other_two
    (graph P) (triangle_valid P f) v hvf
  exact activeLinkGraph_connected (triangle P) (graph P) (triangle_valid P)
    v ⟨a, hva⟩ (neighbor_link_connected P v)

theorem inner_link_degree (v : Vertex P)
    (hv : v ∉ P.diagram.toPreparedCover.boundaryOwners) (a : Neighbor P v) :
    (link P v).degree a = 2 := by
  rw [show (link P v).degree a = (triangleLinkGraph (triangle P) v).degree a.val from
    activeLinkGraph_degree (triangle P) (graph P) (triangle_valid P) v a]
  rw [link_degree P v a.val a.property, ite_eq_right (inner_pair_not_boundary P hv a.property.ne)]

theorem inner_link_cycle (v : Vertex P)
    (hv : v ∉ P.diagram.toPreparedCover.boundaryOwners) :
    ∃ xs : List (Neighbor P v), xs.Nodup ∧ 3 ≤ xs.length ∧
      (∀ x, x ∈ xs) ∧ ∀ x y, (link P v).Adj x y ↔
        s(x,y) ∈ (Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map (fun ab => s(ab.1,ab.2)) :=
  Geometry.FiniteComplex.FiniteLinkOrder.exists_ordered_cycle_of_degree_two (link P v)
    (link_connected P v) (inner_link_degree P v hv)

theorem inner_degree_ge_three (v : Vertex P)
    (hv : v ∉ P.diagram.toPreparedCover.boundaryOwners) : 3 ≤ (graph P).degree v := by
  obtain ⟨xs, hn, hthree, hall, _⟩ := inner_link_cycle P v hv
  have hfull : xs.toFinset = Finset.univ := by ext x; simp [hall x]
  have hlen : xs.length = Fintype.card (Neighbor P v) := by
    rw [← List.toFinset_card_of_nodup hn, hfull, Finset.card_univ]
  have hcard : Fintype.card (Neighbor P v) = (graph P).degree v := by
    exact (graph P).card_neighborSet_eq_degree v
  omega

/-- In degree three, every two distinct neighbors bound one of the three
actual incident faces.  This statement is enough for the private-witness
minimum-degree argument; arbitrary nonfacial triangles need not be classified. -/
theorem degree_three_link_complete (v : Vertex P)
    (hv : v ∉ P.diagram.toPreparedCover.boundaryOwners) (hd : (graph P).degree v = 3)
    (a b : Neighbor P v) (hab : a ≠ b) : (link P v).Adj a b := by
  have hcard : Fintype.card (Neighbor P v) = 3 := by
    exact ((graph P).card_neighborSet_eq_degree v).trans hd
  have hdeg := inner_link_degree P v hv a
  by_contra hn
  have hsubset : (link P v).neighborFinset a ⊆ (Finset.univ.erase a).erase b := by
    intro c hc
    have hac := (link P v).mem_neighborFinset a c |>.1 hc
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_erase.mpr ⟨hac.ne.symm, Finset.mem_univ _⟩⟩
    intro hcb
    subst c
    exact hn hac
  have hle := Finset.card_le_card hsubset
  rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg] at hle
  have hsize : ((Finset.univ.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem (by simp [hab.symm]), Finset.card_erase_of_mem (Finset.mem_univ a)]
    simp [hcard]
  omega

theorem degree_three_pair_face (v : Vertex P)
    (hv : v ∉ P.diagram.toPreparedCover.boundaryOwners) (hd : (graph P).degree v = 3)
    {a b : Vertex P} (hva : (graph P).Adj v a) (hvb : (graph P).Adj v b) (hab : a ≠ b) :
    ∃ f : Face P, f.val = {v, a, b} := by
  have hlink := degree_three_link_complete P v hv hd
    ⟨a, hva⟩ ⟨b, hvb⟩ (fun h => hab (congrArg Subtype.val h))
  obtain ⟨_, _, _, f, hvf, haf, hbf⟩ := hlink
  refine ⟨f, ?_⟩
  rw [← vertices_eq]
  exact (triangle P f).vertices_eq_three (graph P) (triangle_valid P f)
    hva.ne hvb.ne hab hvf haf hbf

/-- A pair of degree-three neighbors has its *same actual* face witness,
which is at most rho away from both and at least as far from every other
actual site. -/
theorem degree_three_pair_witness (v : Vertex P)
    (hv : v ∉ P.diagram.toPreparedCover.boundaryOwners) (hd : (graph P).degree v = 3)
    {a b : Vertex P} (hva : (graph P).Adj v a) (hvb : (graph P).Adj v b) (hab : a ≠ b) :
    ∃ f : Face P, f.val = {v, a, b} ∧
      sqDist (P.facePoint f) (P.diagram.center a) ≤ P.rho^2 ∧
      sqDist (P.facePoint f) (P.diagram.center b) ≤ P.rho^2 ∧
      ∀ j, sqDist (P.facePoint f) (P.diagram.center a) ≤
        sqDist (P.facePoint f) (P.diagram.center j) := by
  obtain ⟨f, hf⟩ := degree_three_pair_face P v hv hd hva hvb hab
  have ha : a ∈ f.val := by rw [hf]; simp
  have hb : b ∈ f.val := by rw [hf]; simp
  exact ⟨f, hf, P.face_rods f ha, P.face_rods f hb,
    (f.witness_mem P.diagram.general_position.no_three a ha).2⟩

/-- Once one of the three radial determinants is positive, the two others
are forced positive by the actual common-edge side separation. -/
theorem degree_three_cyclic_orientation (v : Vertex P)
    (hv : v ∉ P.diagram.toPreparedCover.boundaryOwners) (hd : (graph P).degree v = 3)
    {a b c : Vertex P} (hva : (graph P).Adj v a) (hvb : (graph P).Adj v b)
    (hvc : (graph P).Adj v c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpos : 0 < orient (P.diagram.center v) (P.diagram.center a) (P.diagram.center b)) :
    0 < orient (P.diagram.center v) (P.diagram.center b) (P.diagram.center c) ∧
      0 < orient (P.diagram.center v) (P.diagram.center c) (P.diagram.center a) := by
  obtain ⟨f, hf⟩ := degree_three_pair_face P v hv hd hva hvb hab
  obtain ⟨g, hg⟩ := degree_three_pair_face P v hv hd hvb hvc hbc
  obtain ⟨h, hh⟩ := degree_three_pair_face P v hv hd hvc hva hac.symm
  have hfg := shared_edge_opposite_sides P f g (i := v) (j := b) (k := a) (l := c) hvb.ne
    (by rw [hf]; simp) (by rw [hf]; simp) (by rw [hf]; simp)
    (by rw [hg]; simp [hva.ne.symm, hab, hac])
    (by rw [hg]; simp) (by rw [hg]; simp) (by rw [hg]; simp)
    (by rw [hf]; simp [hvc.ne.symm, hac.symm, hbc.symm])
  have hswap : orient (P.diagram.center v) (P.diagram.center b) (P.diagram.center a) =
      -orient (P.diagram.center v) (P.diagram.center a) (P.diagram.center b) := by
    dsimp [orient, cross, vsub]
    ring
  rw [hswap] at hfg
  have hbcpos : 0 < orient (P.diagram.center v) (P.diagram.center b) (P.diagram.center c) := by
    nlinarith
  have hgh := shared_edge_opposite_sides P g h (i := v) (j := c) (k := b) (l := a) hvc.ne
    (by rw [hg]; simp) (by rw [hg]; simp) (by rw [hg]; simp)
    (by rw [hh]; simp [hvb.ne.symm, hbc, hab.symm])
    (by rw [hh]; simp) (by rw [hh]; simp) (by rw [hh]; simp)
    (by rw [hg]; simp [hva.ne.symm, hab, hac])
  have hswap' : orient (P.diagram.center v) (P.diagram.center c) (P.diagram.center b) =
      -orient (P.diagram.center v) (P.diagram.center b) (P.diagram.center c) := by
    dsimp [orient, cross, vsub]
    ring
  rw [hswap'] at hgh
  exact ⟨hbcpos, by nlinarith⟩

end
end DiskCovering.N18.Lower.Classification.ActualDisk
