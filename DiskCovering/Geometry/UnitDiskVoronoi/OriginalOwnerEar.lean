module

public import DiskCovering.Geometry.Radial.BoundaryFaceOrientation
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath

@[expose] public section

/-! Two-step chords on the actual owner boundary and the two original
triangles on their sides. -/
namespace DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar

open Radial.UnitDiskVoronoi.RadialBoundaryCycle Radial.RadialNormalization
open Radial.BoundaryFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation FiniteComplex.FiniteBoundaryIntegral
open scoped Classical

noncomputable section

private theorem third_next_ne {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (hc : 4 ≤ C.count) (i : Fin C.count) : C.next (C.next (C.next i))≠i := by
  intro eq
  have nval (a : Fin C.count) : (C.next a).val=(a.val+1)%C.count := rfl
  have modulus : (i.val+3)%C.count = i.val := by
    have he := congrArg Fin.val eq
    simp only [nval,Nat.mod_add_mod] at he
    convert he using 2
  have hi := i.isLt
  by_cases hsmall : i.val+3<C.count
  · rw [Nat.mod_eq_of_lt hsmall] at modulus
    omega
  · have hlarge : C.count ≤ i.val + 3 := by omega
    have hrest : i.val + 3 - C.count < C.count := by omega
    rw [Nat.mod_eq_sub_mod hlarge,Nat.mod_eq_of_lt hrest] at modulus
    omega

/-- Across a two-step chord there is an actual opposite face. The three
original owners form a single original ear, by the private-point theorem
for an actual three-cycle. -/
theorem exists_faces {n : ℕ} {c : Fin n → Point} {r R : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c R) (hR : R<1/2)
    (hs : NormalizedCover c r) (hp : PrivateWitnesses c r) (hc : 4≤C.count)
    (i : Fin C.count)
    (chord : VoronoiAdjacent c (C.owner (C.next (C.next i))) (C.owner i)) :
    ∃ ear back : VoronoiFace c, ear≠back ∧
      ear.val = {C.owner i,C.owner (C.next i),C.owner (C.next (C.next i))} ∧
      (C.owner i,C.owner (C.next (C.next i)))∈directedEdges (positiveTriangle back) := by
  let a := C.owner i
  let b := C.owner (C.next i)
  let e := C.owner (C.next (C.next i))
  have step (j : Fin C.count) : VoronoiAdjacent c (C.owner j) (C.owner (C.next j)) :=
    ⟨C.neighbor_labels_ne (by omega) j,C.switch j,(C.switch_cells j).1,(C.switch_cells j).2⟩
  obtain ⟨f,hf⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face hs hp
    (step i) (step (C.next i)) chord
  have hf' : f.val={a,b,e} := hf
  have ha : a∈f.val := by rw [hf']; simp
  have hb : b∈f.val := by rw [hf']; simp
  have he : e∈(positiveTriangle f).vertices := by rw [positiveTriangle_vertices,hf']; simp
  have hdir : (a,b)∈directedEdges (positiveTriangle f) := boundary_face_directed C h hR i f ha hb
  have hrev : (e,a)∈directedEdges (positiveTriangle f) :=
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid h f) hdir he
      chord.1 (step (C.next i)).1.symm).2
  have houter : (e,a)∉outerEdges C := by
    intro hm
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
    have j₁ : j=C.next (C.next i) := C.owner_injective (congrArg Prod.fst hj)
    have j₂ : C.next j=i := C.owner_injective (congrArg Prod.snd hj)
    rw [j₁] at j₂
    exact third_next_ne C hc i j₂
  have back_exists : ∃ g : VoronoiFace c,(a,e)∈directedEdges (positiveTriangle g) := by
    by_contra! hno
    apply houter
    rw [←full_boundary_eq_outer C h hR]
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,hrev⟩,fun hm => by
      obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp hm
      exact hno g hg⟩
  obtain ⟨g,hg⟩ := back_exists
  refine ⟨f,g,?_,hf,hg⟩
  intro eq
  rw [←eq] at hg
  have ht := positiveTriangle_valid h f
  let t := positiveTriangle f
  change (e,a)∈directedEdges t at hrev
  change (a,e)∈directedEdges t at hg
  have no_reverse {u v : Fin n} (hu : (u,v)∈directedEdges t) : (v,u)∉directedEdges t := by
    have hab : t.a≠t.b := ht.1.1
    have hbc : t.b≠t.c := ht.2.1.1
    have hca : t.c≠t.a := ht.2.2.1
    simp only [directedEdges,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hu ⊢
    rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [hab,hbc,hca,Ne.symm hab,Ne.symm hbc,Ne.symm hca]
  exact no_reverse hrev hg

end
end DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar
