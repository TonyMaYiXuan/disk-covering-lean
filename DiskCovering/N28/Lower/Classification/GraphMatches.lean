module

public import DiskCovering.N28.Lower.Classification.FaceRecognition
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
public import DiskCovering.N28.Lower.Classification.OriginalFaces
meta import DiskCovering.N28.Lower.Classification.FaceRecognition
meta import DiskCovering.N28.Lower.Classification.OriginalFaces

@[expose] public section

namespace DiskCovering.N28.Lower.Classification
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi Geometry.Basic.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.BoundaryPhase Geometry.Radial.BoundaryPhase
open DiskCovering.N28.Lower.Classification.FaceRecognition
noncomputable section

namespace CandidateGraph

def table (i : Fin 38) : Finset (Fin 28) :=
  let p := Upper.coreFace i
  {p.1,p.2.1,p.2.2}

theorem triangles : AllTriangles table := by native_decide

private theorem active : ∀ i : Fin 27, ∃ k : Fin 38,
    ∀ j ∈ Upper.members (Root.contact (Fin.natAdd 16 i)), j ∈ table k := by decide +kernel

structure BoundaryLabels {d : Fin 28 → Point} (C : BoundaryCycle d) where
  sixteen : C.count=16
  labels : Equiv.Perm (Fin 28)
  cycle : CyclicMap 16
  boundary_edge : ∀ (i : Fin 16) k, k ∈ Upper.members (Root.contact (i.castLE (by decide))) →
    let j : Fin C.count := ⟨cycle.index i.val,sixteen.symm ▸ cycle.index_lt i.val⟩
    labels k = C.owner j ∨ labels k = C.owner (C.next j)

structure Match {d : Fin 28 → Point} (C : BoundaryCycle d) extends BoundaryLabels C where
  interior_edges : EdgesMatch (d:=d) table labels

def activeTriple (i : Fin 27) : Fin 28 × Fin 28 × Fin 28 :=
  match Root.contact (Fin.natAdd 16 i) with
  | .interior a b c => (a,b,c)
  | .boundary _ _ => (0,0,0)

private theorem active_members : ∀ (i : Fin 27) (j : Fin 28),
    j ∈ Upper.members (Root.contact (Fin.natAdd 16 i)) →
    let p := activeTriple i
    j=p.1 ∨ j=p.2.1 ∨ j=p.2.2 := by decide +kernel

/-- Only the required pairwise cell adjacencies have to be found.
The cells have the private points at the smaller competition radius. -/
structure ContactEdges {d : Fin 28 → Point} (C : BoundaryCycle d) extends BoundaryLabels C where
  adjacent : ∀ i : Fin 27, let p := activeTriple i
    VoronoiAdjacent d (labels p.1) (labels p.2.1) ∧
    VoronoiAdjacent d (labels p.2.1) (labels p.2.2) ∧
    VoronoiAdjacent d (labels p.2.2) (labels p.1)

theorem originals_of_contacts {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ}
    (h : ContactEdges C) (hn : NormalizedCover d σ) (hp : PrivateWitnesses d σ) :
    Nonempty (DiskCovering.N28.Lower.Classification.CaseCover.OriginalFaces C) := by
  have H (i : Fin 27) : ∃ f : VoronoiFace d, f.val =
      {h.labels (activeTriple i).1,h.labels (activeTriple i).2.1,h.labels (activeTriple i).2.2} :=
    Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face hn hp
      (h.adjacent i).1 (h.adjacent i).2.1 (h.adjacent i).2.2
  choose face hface using H
  refine ⟨⟨h.sixteen,h.labels,h.cycle,face,?_,h.boundary_edge⟩⟩
  intro i j hj
  rw [hface]
  rcases active_members i j hj with he|he|he <;> simp [he]

theorem originals {d : Fin 28 → Point} {C : BoundaryCycle d} (h : Match C)
    (hn : NormalizedCover d upperRadius) : Nonempty (DiskCovering.N28.Lower.Classification.CaseCover.OriginalFaces C) := by
  have he := Geometry.Radial.BoundaryFaceOrientation.face_count C hn (by norm_num [upperRadius,upperRadiusQ])
  have h16 := h.sixteen
  obtain ⟨e,ht⟩ := recognize table triangles h.labels h.interior_edges (by omega)
  choose id hid using active
  refine ⟨⟨h.sixteen,h.labels,h.cycle,fun j => e (id j),?_,h.boundary_edge⟩⟩
  intro i j hj
  rw [ht]
  exact Finset.mem_map_of_mem h.labels.toEmbedding (hid i j hj)

end CandidateGraph

end
end DiskCovering.N28.Lower.Classification
