module

public import DiskCovering.N16.Lower.Classification.InnerFanFiniteBridge
public import DiskCovering.N16.Lower.Classification.TwoCoreInnerWinding
public import DiskCovering.N16.Lower.Classification.CoreFanWindingFinite
public import DiskCovering.Geometry.FiniteComplex.FiniteTriangleFanEdges

@[expose] public section

/-! Match the small core-fan orientation gate to the actual III faces. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteTriangleFan

noncomputable section

theorem actualInnerState_present_from_template {m n t : ℕ} {centers : Fin m → Point}
    (site : Fin n → Fin m) (hsite : Function.Injective site)
    (slots : Fin t → Triangle n) (template : Finset (Finset (Fin n)))
    (hfaces : (innerVoronoiFaces centers).image Subtype.val =
      template.image (fun vs => vs.image site)) (j : Fin t) :
    actualInnerFaceState centers site slots j ≠ 0 ↔ vertices (slots j) ∈ template := by
  rw [actualInnerFaceState_present]
  constructor
  · rintro ⟨f,hf,hval⟩
    have himage : (vertices (slots j)).image site ∈
        (innerVoronoiFaces centers).image Subtype.val :=
      Finset.mem_image.mpr ⟨f,hf,hval⟩
    rw [hfaces] at himage
    obtain ⟨vs,hvs,heq⟩ := Finset.mem_image.mp himage
    have hvs' : vs = vertices (slots j) := Finset.image_injective hsite heq
    simpa [hvs'] using hvs
  · intro hj
    have himage : (vertices (slots j)).image site ∈
        (innerVoronoiFaces centers).image Subtype.val := by
      rw [hfaces]
      exact Finset.mem_image.mpr ⟨vertices (slots j),hj,rfl⟩
    obtain ⟨f,hf,hval⟩ := Finset.mem_image.mp himage
    exact ⟨f,hf,hval⟩

theorem twoCore_actualState4_present (ρ : ℝ) (s : TwoCoreInput ρ) (hI : 4 = s.I)
    (j : Fin 4) :
    actualInnerFaceState s.centers (twoCoreInnerSite ρ s 4 hI) triangles4 j ≠ 0 ↔
      j = 0 ∨ j = 2 := by
  let site := twoCoreInnerSite ρ s 4 hI
  have hsite : Function.Injective site := twoCoreInnerSite_injective ρ s 4 hI
  have hfaces : (innerVoronoiFaces s.centers).image Subtype.val =
      coreFanTemplate4.image (fun vs => vs.image site) := by
    have h := twoCore_inner_sites_fan ρ s 4 hI (by decide)
    simpa [site,coreFanTemplate4,triangles4,vertices,Finset.image_insert,
      Finset.image_singleton] using h
  exact (actualInnerState_present_from_template site hsite triangles4 coreFanTemplate4
    hfaces j).trans (coreFanTemplate4_mem j)

theorem twoCore_actualState5_present (ρ : ℝ) (s : TwoCoreInput ρ) (hI : 5 = s.I)
    (j : Fin 10) :
    actualInnerFaceState s.centers (twoCoreInnerSite ρ s 5 hI) triangles5 j ≠ 0 ↔
      j = 0 ∨ j = 3 ∨ j = 5 := by
  let site := twoCoreInnerSite ρ s 5 hI
  have hsite : Function.Injective site := twoCoreInnerSite_injective ρ s 5 hI
  have hfaces : (innerVoronoiFaces s.centers).image Subtype.val =
      coreFanTemplate5.image (fun vs => vs.image site) := by
    have h := twoCore_inner_sites_fan ρ s 5 hI (by decide)
    simpa [site,coreFanTemplate5,triangles5,vertices,Finset.image_insert,
      Finset.image_singleton] using h
  exact (actualInnerState_present_from_template site hsite triangles5 coreFanTemplate5
    hfaces j).trans (coreFanTemplate5_mem j)

/-- Actual four-site face orientations have exactly the coefficients of
the input's own core ring, in one of its two directions. -/
theorem twoCore_actualState4_ring (ρ : ℝ) (s : TwoCoreInput ρ) (hI : 4 = s.I) :
    coreFanRingCoefficients triangles4
      (actualInnerFaceState s.centers (twoCoreInnerSite ρ s 4 hI) triangles4) := by
  let site := twoCoreInnerSite ρ s 4 hI
  let state := actualInnerFaceState s.centers site triangles4
  have hsite := twoCoreInnerSite_injective ρ s 4 hI
  have hcover := twoCoreInnerSite_covers ρ s 4 hI
  have hp (j : Fin 4) : state j ≠ 0 ↔ j = 0 ∨ j = 2 :=
    twoCore_actualState4_present ρ s hI j
  have h0 : state 0 ≠ 0 := (hp 0).mpr (by simp)
  have h2 : state 2 ≠ 0 := (hp 2).mpr (by simp)
  have h1 : state 1 = 0 := not_ne_iff.mp (fun h => by simpa using (hp 1).mp h)
  have h3 : state 3 = 0 := not_ne_iff.mp (fun h => by simpa using (hp 3).mp h)
  have heq := coreFanState4_eq state h1 h3
  have hbounds : coreFanCoefficientBounds triangles4 state := by
    intro u v
    rw [actualInner_boundaryCoefficient site hsite hcover triangles4 triangles4_slots
      triangles4_frame_edge_match u v]
    exact actual_faces_signed_bounds s.general_position.distinct s.general_position.no_three
      s.general_position.no_four s.general_position.no_boundary_triple
      (innerVoronoiFaces s.centers) (site u) (site v)
  change coreFanRingCoefficients triangles4 state
  rw [heq] at hbounds ⊢
  exact coreFan_winding_gate.1 (state 0) (state 2) h0 h2 hbounds

/-- Five-site counterpart, with the same actual centers and face witnesses. -/
theorem twoCore_actualState5_ring (ρ : ℝ) (s : TwoCoreInput ρ) (hI : 5 = s.I) :
    coreFanRingCoefficients triangles5
      (actualInnerFaceState s.centers (twoCoreInnerSite ρ s 5 hI) triangles5) := by
  let site := twoCoreInnerSite ρ s 5 hI
  let state := actualInnerFaceState s.centers site triangles5
  have hsite := twoCoreInnerSite_injective ρ s 5 hI
  have hcover := twoCoreInnerSite_covers ρ s 5 hI
  have hp (j : Fin 10) : state j ≠ 0 ↔ j = 0 ∨ j = 3 ∨ j = 5 :=
    twoCore_actualState5_present ρ s hI j
  have h0 : state 0 ≠ 0 := (hp 0).mpr (by simp)
  have h3 : state 3 ≠ 0 := (hp 3).mpr (by simp)
  have h5 : state 5 ≠ 0 := (hp 5).mpr (by simp)
  have h1 : state 1 = 0 := not_ne_iff.mp (fun h => by simpa using (hp 1).mp h)
  have h2 : state 2 = 0 := not_ne_iff.mp (fun h => by simpa using (hp 2).mp h)
  have h4 : state 4 = 0 := not_ne_iff.mp (fun h => by simpa using (hp 4).mp h)
  have h6 : state 6 = 0 := not_ne_iff.mp (fun h => by simpa using (hp 6).mp h)
  have h7 : state 7 = 0 := not_ne_iff.mp (fun h => by simpa using (hp 7).mp h)
  have h8 : state 8 = 0 := not_ne_iff.mp (fun h => by simpa using (hp 8).mp h)
  have h9 : state 9 = 0 := not_ne_iff.mp (fun h => by simpa using (hp 9).mp h)
  have heq := coreFanState5_eq state h1 h2 h4 h6 h7 h8 h9
  have hbounds : coreFanCoefficientBounds triangles5 state := by
    intro u v
    rw [actualInner_boundaryCoefficient site hsite hcover triangles5 triangles5_slots
      triangles5_frame_edge_match u v]
    exact actual_faces_signed_bounds s.general_position.distinct s.general_position.no_three
      s.general_position.no_four s.general_position.no_boundary_triple
      (innerVoronoiFaces s.centers) (site u) (site v)
  change coreFanRingCoefficients triangles5 state
  rw [heq] at hbounds ⊢
  exact coreFan_winding_gate.2 (state 0) (state 3) (state 5) h0 h3 h5 hbounds

end
end DiskCovering.N16.Lower.Classification
