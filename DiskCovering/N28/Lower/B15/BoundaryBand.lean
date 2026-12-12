module

public import DiskCovering.N28.Lower.Classification.SupportEnds
public import DiskCovering.N28.Lower.B16.StarArea

@[expose] public section

namespace DiskCovering.N28.Lower.B15.BoundaryBand
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem exists_tip (i : Fin C.count) : ∃ t : Fin 28,t∈(ordinary A i).val ∧ t≠C.owner i ∧ t≠C.owner (C.next i) :=
  face_exists_third_label (ordinary A i) (C.owner i) (C.owner (C.next i))

def tip (i : Fin C.count) := (exists_tip A i).choose

theorem vertices (i : Fin C.count) :
    (ordinary A i).val={C.owner i,C.owner (C.next i),tip A i} := by
  obtain ⟨ht,ha,hb⟩ := (exists_tip A i).choose_spec
  have h := ordinary_pair A i
  have hn := C.neighbor_labels_ne (by have := C.seven_le_count A.diagram.normalized A.diagram.radius_lt_half; omega) i
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · apply Finset.insert_subset_iff.mpr
    exact ⟨h (by simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge]),Finset.insert_subset_iff.mpr
      ⟨h (by simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge]),Finset.singleton_subset_iff.mpr ht⟩⟩
  · have left : C.owner i ∉ ({C.owner (C.next i),tip A i} : Finset (Fin 28)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hn,ha.symm⟩
    have right : C.owner (C.next i) ∉ ({tip A i} : Finset (Fin 28)) := by
      intro hm
      exact hb (Finset.mem_singleton.mp hm).symm
    rw [Geometry.UnitDiskVoronoi.VoronoiFace.card, Finset.card_insert_of_notMem left, Finset.card_insert_of_notMem right,
      Finset.card_singleton]

def shoelace (a b c : Point) := (cross a b+cross b c+cross c a)/2

theorem area_face (i : Fin C.count) :
    shoelace (d (C.owner i)) (d (C.owner (C.next i))) (d (tip A i))=Geometry.UnitDiskVoronoi.VoronoiStarArea.area (ordinary A i) := by
  let f := ordinary A i
  let t := positiveTriangle f
  have h := ordinary_pair A i
  have e := boundary_face_directed C A.diagram.normalized A.diagram.radius_lt_half i f
    (h (by simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge])) (h (by simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge]))
  have vt := positiveTriangle_valid A.diagram.normalized f
  obtain ⟨hm,hu,hv⟩ : tip A i ∈ f.val ∧ tip A i ≠ C.owner i ∧ tip A i ≠ C.owner (C.next i) :=
    (exists_tip A i).choose_spec
  have v : tip A i∈t.vertices := (positiveTriangle_vertices f).symm ▸ hm
  have ab : (t.a,t.b)≠(t.b,t.c) := fun h => vt.1.1 (congrArg Prod.fst h)
  have ac : (t.a,t.b)≠(t.c,t.a) := fun h => vt.2.2.1 (congrArg Prod.fst h).symm
  have bc : (t.b,t.c)≠(t.c,t.a) := fun h => vt.2.1.1 (congrArg Prod.fst h)
  change _=(∑ e∈directedEdges t,cross (d e.1) (d e.2))/2
  simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,ab,ac,bc,
    or_self,not_false_eq_true,Finset.sum_singleton]
  change (C.owner i,C.owner (C.next i))∈directedEdges t at e
  simp only [directedEdges,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at e
  simp only [Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,Finset.mem_singleton] at v
  rcases e with ⟨e₁,e₂⟩|⟨e₁,e₂⟩|⟨e₁,e₂⟩
  all_goals
    rw [e₁] at hu
    rw [e₂] at hv
    rw [e₁,e₂]
  all_goals rcases v with v|v|v
  all_goals first | exact False.elim (hu v) | exact False.elim (hv v) | (rw [v]; unfold shoelace; ring)

theorem edge_unique {f : VoronoiFace d} {a : Fin C.count} (h : (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) a⊆f.val) :
    f=ordinary A a := by
  let ed := (C.owner a,C.owner (C.next a))
  have dir (g : VoronoiFace d) (hh : (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge C) a⊆g.val) :
      ed∈directedEdges (positiveTriangle g) :=
    boundary_face_directed C A.diagram.normalized A.diagram.radius_lt_half a g
      (hh (by simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge])) (hh (by simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge]))
  exact directed_edge_unique A.diagram.normalized f (ordinary A a) ed (dir f h) (dir _ (ordinary_pair A a))

theorem exact_tip {x : Fin 28} (_hx : x∉unitBoundaryCells d) {i : Fin C.count}
    {f : VoronoiFace d} (hf : f.val={C.owner i,C.owner (C.next i),x}) : tip A i=x := by
  have eq := edge_unique A (f:=f) (a:=i) (by rw [hf]; simp [Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge])
  obtain ⟨h,ha,hb⟩ := (exists_tip A i).choose_spec
  change tip A i∈(ordinary A i).val at h
  rw [←eq,hf] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  exact (h.resolve_left ha).resolve_left hb

end
end DiskCovering.N28.Lower.B15.BoundaryBand
