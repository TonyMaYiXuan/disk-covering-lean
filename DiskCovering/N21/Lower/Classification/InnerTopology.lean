module

public import DiskCovering.N21.Lower.Classification.CanonicalInnerGraph
public import DiskCovering.N21.Lower.Classification.SmallInnerGraphActual
public import DiskCovering.N21.Lower.Classification.CompleteWheel

@[expose] public section

/-!
Actual small inner topology.  The finite graph trees are applied only after
every incidence, link and orientation condition has been proved for the
same original labels.  Their triangle counts count the true III faces.
The wheel/ear conclusion is transported back to the actual common faces,
including the already selected inside face on every supported rim edge.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralPatchIncidence
open scoped BigOperators
noncomputable section

private theorem small_graph_goal {n k : ℕ} (extra : Bool)
    (G : SmallInnerGraph.Graph n) (hG : SmallInnerGraph.Valid k extra G)
    (hN : n=k+if extra then 1 else 0)
    (hk : k=6 ∨ k=7 ∨ k=8) (hn : 7≤n) : SmallInnerGraph.Goal k extra G := by
  cases extra with
  | false =>
    simp only [Bool.false_eq_true,ite_false,add_zero] at hN
    subst n
    rcases hk with rfl | rfl | rfl
    · omega
    · exact SmallInnerGraph.classify_k7_plain G hG
    · exact SmallInnerGraph.classify_k8_plain G hG
  | true =>
    simp only [ite_true] at hN
    subst n
    rcases hk with rfl | rfl | rfl
    · exact SmallInnerGraph.classify_k6_extra G hG
    · exact SmallInnerGraph.classify_k7_extra G hG
    · exact SmallInnerGraph.classify_k8_extra G hG

namespace StrictVoronoiCover.ActualAngularCycle

variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)

include C in
theorem seven_le_inner (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) : 7≤D.I := by
  rcases hB with hB | hB | hB
  · have hh := (b12_exact_resources (C := C) (hR := hR) hB).2.2.1
    omega
  · have hh := (b13_exact_counts (C := C) (hR := hR) hB).1
    omega
  · have hh := (b14_exact_counts (C := C) (hR := hR) hB).1
    omega

namespace InnerSkeleton

variable {C} (S : C.InnerSkeleton)

theorem actual_graph_goal (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)
    (hsize : C.cycle.length=6 ∨ C.cycle.length=7 ∨ C.cycle.length=8) :
    DiskCovering.N21.Lower.Classification.SmallInnerGraph.Goal C.cycle.length S.hasExtra S.labeling.graph := by
  apply small_graph_goal S.hasExtra S.labeling.graph
    (S.actual_graph_valid hR hB hsize) rfl hsize
  rw [S.size_eq_interior]
  exact C.seven_le_inner hR hB

end InnerSkeleton

theorem actual_inner_face_count (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) :
    (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D).card+C.cycle.length+2=2*D.I := by
  obtain ⟨hsize,⟨S⟩⟩ := C.inner_skeleton_exists hR hB
  have hf := (S.actual_graph_goal hR hB hsize).1
  rw [← S.labeling.faceFamily_eq_triangles,S.labeling.faceFamily_card] at hf
  have hn := S.size_eq_interior
  have hk := C.three_le_length
  cases he : S.hasExtra <;> simp only [he, Bool.false_eq_true, ite_true, ite_false, add_zero] at hf
  · have hh : C.cycle.length=D.I := by simpa [InnerSkeleton.size,he] using hn
    omega
  · have hh : C.cycle.length+1=D.I := by simpa [InnerSkeleton.size,he] using hn
    omega

structure ActualInnerEar where
  start : Fin C.cycle.length
  face : D.Face
  face_eq : face.val={C.cycle.vertex start,
    C.cycle.vertex (finRotate C.cycle.length start),
    C.cycle.vertex (finRotate C.cycle.length (finRotate C.cycle.length start))}

namespace ActualInnerEar

variable {C} (E : C.ActualInnerEar)

theorem first_mem : C.cycle.vertex E.start∈E.face.val := by rw [E.face_eq]; simp

theorem second_mem : C.cycle.vertex (finRotate C.cycle.length E.start)∈E.face.val := by
  rw [E.face_eq]
  simp

theorem third_mem : C.cycle.vertex
    (finRotate C.cycle.length (finRotate C.cycle.length E.start))∈E.face.val := by
  rw [E.face_eq]
  simp

theorem faceIII : E.face∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) := by
  apply ((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) E.face).mpr
  intro i hi
  rw [E.face_eq] at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> exact C.vertex_is_interior _

end ActualInnerEar

namespace InnerLabeling

variable {C} {n : ℕ} (L : C.InnerLabeling n)

theorem ear_transport (h : DiskCovering.N21.Lower.Classification.SmallInnerGraph.HasEar C.cycle.length L.graph) :
    Nonempty C.ActualInnerEar := by
  obtain ⟨i,j,l,hij,hjl,hijG,hjlG,hilG⟩ := h
  let q : Fin C.cycle.length := ⟨i.val,hij.1⟩
  have hqi : L.ring q=i := Fin.ext (L.ring_val q)
  have hqj : L.ring (finRotate C.cycle.length q)=j := by
    apply Fin.ext
    rw [L.ring_val,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    exact hij.2.symm
  have hql : L.ring (finRotate C.cycle.length (finRotate C.cycle.length q))=l := by
    apply Fin.ext
    rw [L.ring_val,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    have hqjv := congrArg Fin.val hqj
    rw [L.ring_val] at hqjv
    rw [hqjv]
    exact hjl.2.symm
  obtain ⟨f,hf⟩ := Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face
    D.normalizedCover D.prepared.private_points
    ((L.graph_iff i j).mp hijG) ((L.graph_iff j l).mp hjlG)
    (SimpleGraph.Adj.symm (G:=siteGraph D.center) ((L.graph_iff i l).mp hilG))
  refine ⟨⟨q,f,?_⟩⟩
  rw [← L.ring_eq,← L.ring_eq,← L.ring_eq,hqi,hqj,hql]
  exact hf

theorem wheel_transport (h : DiskCovering.N21.Lower.Classification.SmallInnerGraph.FullWheel C.cycle.length L.graph) :
    Nonempty C.CompleteWheel := by
  obtain ⟨v,hv,hspokes⟩ := h
  have hoff (i : Fin C.cycle.length) : L.label v≠C.cycle.vertex i := by
    intro he
    have hi : v=L.ring i := L.label.injective (by rwa [L.ring_eq])
    have hi' := congrArg Fin.val hi
    rw [L.ring_val,hv] at hi'
    exact (Nat.ne_of_lt i.isLt) hi'.symm
  refine ⟨{
    deep:=L.label v
    deep_inner:=L.label_inner v
    deep_off:=hoff
    inside_eq:=?_ }⟩
  intro i
  have hspoke (q : Fin C.cycle.length) :
      VoronoiAdjacent D.center (L.label v) (C.cycle.vertex q) := by
    have hh := (L.graph_iff v (L.ring q)).mp
      (hspokes (L.ring q) (by rw [L.ring_val]; exact q.isLt))
    rwa [L.ring_eq] at hh
  have hcycle : VoronoiAdjacent D.center (C.cycle.vertex i)
      (C.cycle.vertex (finRotate C.cycle.length i)) :=
    (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_actual_edge D) _ (C.cycle.edge_mem i)
  obtain ⟨f,hf⟩ := Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face
    D.normalizedCover D.prepared.private_points hcycle
    (SimpleGraph.Adj.symm (G:=siteGraph D.center) (hspoke (finRotate C.cycle.length i)))
    (hspoke i)
  have hfI : f.val⊆D.interiorSites := by
    rw [hf]
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,C.vertex_is_interior i⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,C.vertex_is_interior _⟩,L.label_inner v⟩
  have hrim : (C.cycle.vertex i,C.cycle.vertex (finRotate C.cycle.length i))∈
      rim D.center D.interiorSites := by
    rw [← D.III_boundary_eq_rim]
    exact C.cycle.edge_mem i
  have hcard := pair_card_one_of_rim D.normalizedCover hrim
  have hfPair : f∈pairFaces D.center D.interiorSites
      (C.cycle.vertex i) (C.cycle.vertex (finRotate C.cycle.length i)) := by
    apply mem_pairFaces.mpr
    exact ⟨hfI,by rw [hf]; simp,by rw [hf]; simp⟩
  have hinside : (C.support i).inside∈pairFaces D.center D.interiorSites
      (C.cycle.vertex i) (C.cycle.vertex (finRotate C.cycle.length i)) := by
    apply mem_pairFaces.mpr
    refine ⟨(D.mem_IIIfaces_iff_subset _).mp (C.support i).insideIII,?_,?_⟩
    · rw [(C.support i).inside_eq]
      simp
    · rw [(C.support i).inside_eq]
      simp
  have hfeq : (C.support i).inside=f :=
    Finset.card_le_one.mp hcard.le _ hinside _ hfPair
  simpa only [hfeq] using hf

end InnerLabeling

/-- Exhaustive wheel/true-ear alternative for the actual k+1 inner sites.
The returned face is a single genuine Voronoi face, not three separate rods. -/
theorem complete_wheel_or_inner_ear (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) (hcount : D.I=C.cycle.length+1) :
    Nonempty C.CompleteWheel ∨ Nonempty C.ActualInnerEar := by
  obtain ⟨hsize,⟨S⟩⟩ := C.inner_skeleton_exists hR hB
  have he : S.hasExtra=true := by
    cases hE : S.hasExtra
    · have hh := S.size_eq_interior
      simp [InnerSkeleton.size,hE] at hh
      omega
    · rfl
  rcases (S.actual_graph_goal hR hB hsize).2 he with hwheel | hear
  · exact Or.inl (S.labeling.wheel_transport hwheel)
  · exact Or.inr (S.labeling.ear_transport hear)

theorem b12_complete_wheel_or_inner_ear (hR : R≤(upperRadius : ℝ)) (hB : D.B=12) :
    Nonempty C.CompleteWheel ∨ Nonempty C.ActualInnerEar := by
  obtain ⟨hk,_,hI,_⟩ := C.b12_exact_resources hR hB
  exact C.complete_wheel_or_inner_ear hR (Or.inl hB) (by omega)

theorem b13_seven_complete_wheel_or_inner_ear (hR : R≤(upperRadius : ℝ))
    (hB : D.B=13) (hk : C.cycle.length=7) :
    Nonempty C.CompleteWheel ∨ Nonempty C.ActualInnerEar := by
  have hI := (C.b13_exact_counts hR hB).1
  exact C.complete_wheel_or_inner_ear hR (Or.inr (Or.inl hB)) (by omega)

theorem b14_six_complete_wheel_or_inner_ear (hR : R≤(upperRadius : ℝ))
    (hB : D.B=14) (hk : C.cycle.length=6) :
    Nonempty C.CompleteWheel ∨ Nonempty C.ActualInnerEar := by
  have hI := (C.b14_exact_counts hR hB).1
  exact C.complete_wheel_or_inner_ear hR (Or.inr (Or.inr hB)) (by omega)

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N21.Lower.Classification
