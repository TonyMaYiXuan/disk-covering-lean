module

public import DiskCovering.Geometry.Circle.EmptyTriangleCommonPoint
public import DiskCovering.N18.Lower.Classification.ActualDiskLinks
public import DiskCovering.N18.Lower.Classification.CensusIrredundant

@[expose] public section

/-!
Every actual inner site of a prepared irredundant cover has degree at least
four.  Only its own link is used: degree three gives three actual incident
faces, their empty circles give a common point of the three neighbour disks,
and the singleton Voronoi region contradicts its private covering witness.
This removes the need to classify arbitrary nonfacial triangles.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
noncomputable section
open scoped Classical
open Geometry.UnitDiskVoronoi Geometry.Circle.EmptyTriangleCommonPoint

variable {R : ℝ} (P : StrictInput R)

theorem degree_three_empty_edge (v : Vertex P)
    (hv : v ∉ P.diagram.toPreparedCover.boundaryOwners) (hd : (graph P).degree v = 3)
    {a b : Vertex P} (hva : (graph P).Adj v a) (hvb : (graph P).Adj v b) (hab : a ≠ b) :
    EmptyEdge (P.diagram.center a) (P.diagram.center b) (P.diagram.center v) P.rho := by
  obtain ⟨f, hf⟩ := degree_three_pair_face P v hv hd hva hvb hab
  have hfa : a ∈ f.val := by rw [hf]; simp
  have hfb : b ∈ f.val := by rw [hf]; simp
  have hfv : v ∈ f.val := by rw [hf]; simp
  refine ⟨P.facePoint f, P.face_equidistant f hfa hfb, P.face_rods f hfa, ?_⟩
  exact (P.face_equidistant f hfa hfv).le

private theorem degree_three_common_of_positive (v : Vertex P)
    (hv : v ∉ P.diagram.toPreparedCover.boundaryOwners) (hd : (graph P).degree v = 3)
    (a b c : Vertex P) (hva : (graph P).Adj v a) (hvb : (graph P).Adj v b)
    (hvc : (graph P).Adj v c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpos : 0 < orient (P.diagram.center v) (P.diagram.center a) (P.diagram.center b))
    (hset : (graph P).neighborFinset v = {a, b, c}) :
    ∃ q : Point, ∀ j ∈ (graph P).neighborFinset v,
      sqDist q (P.diagram.center j) ≤ P.rho^2 := by
  have hcyclic := degree_three_cyclic_orientation P v hv hd hva hvb hvc hab hac hbc hpos
  obtain ⟨q, hqa, hqb, hqc⟩ := common_point P.rho_nonneg hpos hcyclic.1 hcyclic.2
    (degree_three_empty_edge P v hv hd hva hvb hab)
    (degree_three_empty_edge P v hv hd hvb hvc hbc)
    (degree_three_empty_edge P v hv hd hvc hva hac.symm)
  refine ⟨q, ?_⟩
  intro j hj
  rw [hset] at hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl
  · exact hqa
  · exact hqb
  · exact hqc

/-- Degree three would make all actual neighbour disks meet. -/
theorem degree_three_common_witness (v : Vertex P)
    (hv : v ∉ P.diagram.toPreparedCover.boundaryOwners) (hd : (graph P).degree v = 3) :
    ∃ q : Point, ∀ j ∈ (graph P).neighborFinset v,
      sqDist q (P.diagram.center j) ≤ P.rho^2 := by
  classical
  have hcard : ((graph P).neighborFinset v).card = 3 := by
    simpa only [SimpleGraph.card_neighborFinset_eq_degree] using hd
  obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.mp hcard
  have hva : (graph P).Adj v a := (graph P).mem_neighborFinset v a |>.mp (by rw [hset]; simp)
  have hvb : (graph P).Adj v b := (graph P).mem_neighborFinset v b |>.mp (by rw [hset]; simp)
  have hvc : (graph P).Adj v c := (graph P).mem_neighborFinset v c |>.mp (by rw [hset]; simp)
  have hne : orient (P.diagram.center v) (P.diagram.center a) (P.diagram.center b) ≠ 0 :=
    P.diagram.general_position.no_three v a b hva.ne hab hvb.ne
  by_cases hpos : 0 < orient (P.diagram.center v) (P.diagram.center a) (P.diagram.center b)
  · exact degree_three_common_of_positive P v hv hd a b c hva hvb hvc hab hac hbc hpos hset
  · have hneg : orient (P.diagram.center v) (P.diagram.center a) (P.diagram.center b) < 0 :=
      lt_of_le_of_ne (le_of_not_gt hpos) hne
    have hswap : orient (P.diagram.center v) (P.diagram.center b) (P.diagram.center a) =
        -orient (P.diagram.center v) (P.diagram.center a) (P.diagram.center b) := by
      unfold orient cross vsub
      ring
    apply degree_three_common_of_positive P v hv hd b a c hvb hva hvc hab.symm hbc hac
    · rw [hswap]
      exact neg_pos.mpr hneg
    · rw [hset]
      ext j
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto

theorem inner_degree_ne_three (v : Vertex P)
    (hv : v ∉ P.diagram.toPreparedCover.boundaryOwners) : (graph P).degree v ≠ 3 := by
  classical
  let : NeZero P.diagram.m := ⟨Nat.ne_of_gt P.diagram.positive⟩
  intro hd
  obtain ⟨q, hq⟩ := degree_three_common_witness P v hv hd
  have hnonempty : ((graph P).neighborFinset v).Nonempty := by
    apply Finset.card_pos.mp
    rw [SimpleGraph.card_neighborFinset_eq_degree, hd]
    norm_num
  apply DiskCovering.N18.Lower.Classification.CensusIrredundant.no_common_witness_separator P.diagram.cover P.diagram.private_points
    {v} ((graph P).neighborFinset v) (Finset.singleton_nonempty v) hnonempty
    _ _ _ q hq
  · apply Finset.disjoint_left.mpr
    intro i hi hn
    have hi' : i = v := Finset.mem_singleton.mp hi
    subst i
    exact ((graph P).mem_neighborFinset v v |>.mp hn).ne rfl
  · intro i hi
    have hi' : i = v := Finset.mem_singleton.mp hi
    subst i
    exact hv
  · intro i hi j _hji hij
    have hi' : i = v := Finset.mem_singleton.mp hi
    subst i
    exact (graph P).mem_neighborFinset v j |>.mpr hij

/-- The minimum degree used by every ordinary and single-deep kernel. -/
theorem inner_degree_ge_four (v : Vertex P)
    (hv : v ∉ P.diagram.toPreparedCover.boundaryOwners) : 4 ≤ (graph P).degree v := by
  have hthree := inner_degree_ge_three P v hv
  have hne := inner_degree_ne_three P v hv
  omega


end
end DiskCovering.N18.Lower.Classification.ActualDisk
