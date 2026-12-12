module

public import DiskCovering.N26.Lower.Minimality.FaceAngles
public import DiskCovering.N26.Lower.Minimality.OwnerTurns

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open scoped BigOperators Classical
noncomputable section

/-- The genuine triangle immediately inside the original directed owner edge. -/
def outerFace {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r < 1/2)
    (i : Fin C.count) : VoronoiFace c :=
  (Geometry.Radial.BoundaryFaceOrientation.outer_edge_face C h hr i).choose

theorem edge_in_outerFace {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r < 1/2)
    (i : Fin C.count) :
    (C.owner i,C.owner (C.next i)) ∈ directedEdges (positiveTriangle (outerFace C h hr i)) :=
  (Geometry.Radial.BoundaryFaceOrientation.outer_edge_face C h hr i).choose_spec

/-- If every triangle has an interior site, different boundary edges are assigned
different actual faces. This condition holds in particular in the chord-free case. -/
theorem outerFace_injective {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r < 1/2)
    (hinner : ∀ f : VoronoiFace c, ∃ z ∈ f.val, z ∉ unitBoundaryCells c) :
    Function.Injective (outerFace C h hr) := by
  intro i j he
  let f := outerFace C h hr i
  have hi : (C.owner i,C.owner (C.next i)) ∈ directedEdges (positiveTriangle f) :=
    edge_in_outerFace C h hr i
  have hj : (C.owner j,C.owner (C.next j)) ∈ directedEdges (positiveTriangle f) := by
    change _ ∈ directedEdges (positiveTriangle (outerFace C h hr i))
    rw [he]
    exact edge_in_outerFace C h hr j
  obtain ⟨_,_,hai,hbi,habi,_,_,_⟩ := directed_edge_owners h f hi
  obtain ⟨_,_,haj,hbj,habj,_,_,_⟩ := directed_edge_owners h f hj
  obtain ⟨z,hzf,hz⟩ := hinner f
  have hne (k : Fin C.count) : C.owner k ≠ z := by
    intro heq
    exact hz ((C.owner_range z).2 ⟨k,heq⟩)
  have hshape := face_vertices_of_three h f habi (hne i) (hne (C.next i)) hai hbi hzf
  have hchoices (k : Fin C.count) (hk : C.owner k ∈ f.val) :
      C.owner k = C.owner i ∨ C.owner k = C.owner (C.next i) := by
    rw [hshape] at hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    exact hk.elim Or.inl (fun hh => Or.inr (hh.resolve_right (hne k)))
  rcases hchoices j haj with hji | hji
  · exact C.owner_injective hji.symm
  rcases hchoices (C.next j) hbj with hjnext | hjnext
  · have hp := owner_cross_positive C h hr i
    have hn := owner_cross_positive C h hr j
    rw [hji,hjnext] at hn
    dsimp [cross] at hp hn
    linarith
  · exact False.elim (habj (hji.trans hjnext.symm))

def originalRimFaces {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r < 1/2) :
    Finset (VoronoiFace c) := Finset.univ.image (outerFace C h hr)

theorem originalRimFaces_card {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r < 1/2)
    (hinner : ∀ f : VoronoiFace c, ∃ z ∈ f.val, z ∉ unitBoundaryCells c) :
    (originalRimFaces C h hr).card = C.count := by
  rw [originalRimFaces, Finset.card_image_of_injective _ (outerFace_injective C h hr hinner)]
  simp

/-- Real fifteen-owner angle ledger with the original OOI faces constructed from the
boundary switches. The interior sum in each remaining triangle is its true angle sum. -/
theorem fifteen_original_rim_angle_gap {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (C : BoundaryCycle c) (h : NormalizedCover c r) (hr : r < 1/2)
    (hB : C.count = 15)
    (hinner : ∀ f : VoronoiFace c, ∃ z ∈ f.val, z ∉ unitBoundaryCells c) :
    (∑ f ∈ originalRimFaces C h hr,
      ∑ z ∈ Geometry.Rod.TwoLayerBoundaryCount.interiorSites c, corner z f) -
      (∑ f ∈ (Finset.univ \ originalRimFaces C h hr), (Real.pi -
        ∑ z ∈ Geometry.Rod.TwoLayerBoundaryCount.interiorSites c, corner z f)) = 2 * Real.pi :=
  fifteen_rim_angle_gap C h hr hB _ ((originalRimFaces_card C h hr hinner).trans hB)

end
end DiskCovering.N26.Lower.Minimality
