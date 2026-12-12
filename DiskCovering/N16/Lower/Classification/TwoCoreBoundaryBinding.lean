module

public import DiskCovering.N16.Lower.Classification.OwnerRotation
public import DiskCovering.N16.Lower.Classification.TwoCoreInnerWinding
public import DiskCovering.N16.Lower.Classification.ActualLinkDegrees

@[expose] public section

/-! Bind the boundary and face tables of an arbitrary `TwoCoreInput` to
the same actual Voronoi configuration.  No owner-order identification is
assumed. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open Root DiskCovering.N16.Lower.Classification.Model
open scoped Classical

noncomputable section

theorem twoCore_faces_perm_canonical (ρ : ℝ) (s : TwoCoreInput ρ) :
    s.faces.Perm (canonicalFaces s.centers) := by
  classical
  apply (List.perm_ext_iff_of_nodup s.faces_nodup (canonicalFaces_nodup s.centers)).mpr
  intro f
  rw [s.faces_complete,canonicalFaces_complete]

theorem twoCore_edgeCount_eq_pair_faces (ρ : ℝ) (s : TwoCoreInput ρ)
    (a b : Fin 16) (hne : a ≠ b) :
    edgeCount s.faces a.val b.val = (voronoiPairFaces s.centers a b).card := by
  classical
  have hp := twoCore_faces_perm_canonical ρ s
  have hlen := (hp.filter (fun f => decide
    (a.val ≠ b.val ∧ a.val ∈ faceVertices f ∧ b.val ∈ faceVertices f))).length_eq
  change edgeCount s.faces a.val b.val = edgeCount (canonicalFaces s.centers) a.val b.val at hlen
  exact hlen.trans (canonicalFaces_edgeCount s.general_position.no_three a b hne)

/-- A listed s-boundary edge is a real Voronoi skeleton edge. -/
theorem twoCore_boundary_edge_actual_adj (ρ : ℝ) (s : TwoCoreInput ρ)
    (a b : Fin 16) (hne : a ≠ b) (hb : IsBoundaryEdge s.B a.val b.val) :
    (actualLinkSkeleton s.centers).Adj a b := by
  classical
  have hcount := s.boundary_edge_once a b hb
  rw [twoCore_edgeCount_eq_pair_faces ρ s a b hne] at hcount
  have hnefaces : (voronoiPairFaces s.centers a b).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨sites,hsites⟩ := hnefaces
  have hs : sites ∈ voronoiFaces s.centers ∧ a ∈ sites ∧ b ∈ sites := by
    simpa [voronoiPairFaces,Geometry.UnitDiskVoronoi.voronoiPairFaces] using hsites
  let f : VoronoiFace s.centers := ⟨sites,hs.1⟩
  apply f.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton s.centers)
    (f.linkTriangle_valid s.general_position.no_three) hne
  · simpa only [f.linkTriangle_vertices] using hs.2.1
  · simpa only [f.linkTriangle_vertices] using hs.2.2

/-- The boundary edge set defined by s's actual anchor order equals the
boundary edge set of any reconstructed owner walk on the same centers. -/
theorem twoCore_boundary_edge_iff_model (ρ : ℝ) (s : TwoCoreInput ρ)
    (model : CyclicBoundaryOwnerWalk 16 ρ s.centers)
    (a b : Fin 16) (hne : a ≠ b) :
    IsBoundaryEdge s.B a.val b.val ↔ ({a,b} : Finset (Fin 16)) ∈ model.boundaryEdges := by
  classical
  constructor
  · intro hs
    have hadj := twoCore_boundary_edge_actual_adj ρ s a b hne hs
    have hactual := model.actualLink_pair_incidence s.general_position.no_three
      s.general_position.no_four s.general_position.no_boundary_triple a b hadj
    rw [actualLink_pair_faces_card s.centers a b hne] at hactual
    have hsCount := s.boundary_edge_once a b hs
    rw [twoCore_edgeCount_eq_pair_faces ρ s a b hne] at hsCount
    by_contra hm
    simp only [hm,ite_false] at hactual
    omega
  · intro hm
    have hedge := model.boundaryEdges_subset_voronoiEdges hm
    have hadj : (actualLinkSkeleton s.centers).Adj a b :=
      (pair_mem_voronoiEdges_iff s.centers a b).mp hedge
    have hactual := model.actualLink_pair_incidence s.general_position.no_three
      s.general_position.no_four s.general_position.no_boundary_triple a b hadj
    rw [actualLink_pair_faces_card s.centers a b hne] at hactual
    simp only [hm,ite_true] at hactual
    by_contra hs
    have hcount := s.other_edge_zero_or_two a b hs
    rw [twoCore_edgeCount_eq_pair_faces ρ s a b hne] at hcount
    rcases hcount with hzero | htwo <;> omega

def twoCoreBoundaryOwner (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) : Fin 16 :=
  ⟨i.val,lt_of_lt_of_le i.isLt s.boundary_le⟩

theorem twoCoreBoundaryOwner_injective (ρ : ℝ) (s : TwoCoreInput ρ) :
    Function.Injective (twoCoreBoundaryOwner ρ s) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg (fun x : Fin 16 => x.val) h
  simpa [twoCoreBoundaryOwner] using hv

theorem twoCoreBoundary_next_ne (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) :
    finRotate s.B i ≠ i := by
  have hB : 3 ≤ s.B := by rcases s.counts with h | h <;> omega
  intro heq
  have hv := congrArg Fin.val heq
  rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
  by_cases hlast : i.val+1 < s.B
  · rw [Nat.mod_eq_of_lt hlast] at hv
    omega
  · have hlast' : i.val+1 = s.B := by have := i.isLt; omega
    rw [hlast',Nat.mod_self] at hv
    omega

/-- The exact successor edges used by s's anchor order are real skeleton
edges, independently of the order of any reconstructed owner walk. -/
theorem twoCoreBoundary_step (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B) :
    (actualLinkSkeleton s.centers).Adj (twoCoreBoundaryOwner ρ s i)
      (twoCoreBoundaryOwner ρ s (finRotate s.B i)) := by
  have hnext : next i = finRotate s.B i := by
    apply Fin.ext
    simpa [next] using (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm
  have hne : twoCoreBoundaryOwner ρ s i ≠ twoCoreBoundaryOwner ρ s (finRotate s.B i) := by
    intro h
    exact twoCoreBoundary_next_ne ρ s i ((twoCoreBoundaryOwner_injective ρ s h).symm)
  apply twoCore_boundary_edge_actual_adj ρ s _ _ hne
  refine ⟨i,Or.inl ⟨rfl,?_⟩⟩
  change (finRotate s.B i).val = (next i).val
  rw [hnext]

/-- Two or three forward owner steps are a genuine non-boundary chord,
since s has at least eleven boundary owners. -/
theorem twoCore_short_chord_not_boundary (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (d : ℕ) (hd : d = 2 ∨ d = 3) :
    ¬ IsBoundaryEdge s.B i.val (((finRotate s.B)^[d] i).val) := by
  have hB : 11 ≤ s.B := by rcases s.counts with h | h <;> omega
  let j := (finRotate s.B)^[d] i
  have hnext (x : Fin s.B) : next x = finRotate s.B x := by
    apply Fin.ext
    simpa [next] using (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val x).symm
  rintro ⟨t,h⟩
  rcases h with ⟨hi,hj⟩ | ⟨hj,hi⟩
  · have ht : i = t := Fin.ext hi
    have he : j = next t := Fin.ext hj
    rw [←ht,hnext] at he
    have hrot : (finRotate s.B)^[d] i = (finRotate s.B)^[1] i := by simpa [j] using he
    have hd1 := owner_rotation_injective i (a := d) (b := 1) (by omega) (by omega) hrot
    rcases hd with hd | hd <;> omega
  · have ht : j = t := Fin.ext hj
    have he : i = next t := Fin.ext hi
    rw [←ht,hnext] at he
    have hrot : (finRotate s.B)^[d+1] i = (finRotate s.B)^[0] i := by
      simpa [Function.iterate_succ_apply',j] using he.symm
    have hd0 := owner_rotation_injective i (a := d+1) (b := 0) (by omega) (by omega) hrot
    omega

theorem twoCoreBoundary_step_mem (ρ : ℝ) (s : TwoCoreInput ρ)
    (model : CyclicBoundaryOwnerWalk 16 ρ s.centers) (i : Fin s.B) :
    ({twoCoreBoundaryOwner ρ s i, twoCoreBoundaryOwner ρ s (finRotate s.B i)} :
      Finset (Fin 16)) ∈ model.boundaryEdges := by
  have hnext : next i = finRotate s.B i := by
    apply Fin.ext
    simpa [next] using (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm
  have hne := (twoCoreBoundary_step ρ s i).ne
  apply (twoCore_boundary_edge_iff_model ρ s model _ _ hne).mp
  refine ⟨i,Or.inl ⟨rfl,?_⟩⟩
  change (finRotate s.B i).val = (next i).val
  rw [hnext]

end
end DiskCovering.N16.Lower.Classification
