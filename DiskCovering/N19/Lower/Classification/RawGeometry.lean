module

public import DiskCovering.N19.Lower.Classification.FaceTable
public import DiskCovering.N19.Lower.Classification.GeometryCensus
public import DiskCovering.N19.Lower.Classification.CycleWalks

@[expose] public section

/-! Recover the public actual Voronoi objects from a `RawCircle`.  The
normalized covering and complete face table are equal to those carried by
the interface.  In particular its coefficient-one source edges really
belong to the computed III rim. -/

namespace DiskCovering.N19.Lower.Classification.RawGeometry
open Geometry.Basic (PerturbationCurve SiteGeneralPosition cross length sqNorm unitDisk_iff vsub)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.N19.Lower.Classification.Model Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical BigOperators
noncomputable section

theorem generalPosition {ρ : ℝ} (raw : RawCircle ρ) : SiteGeneralPosition raw.sites where
  injective := raw.sites_injective
  no_three := by
    intro i j k hij hjk hik
    simpa only [Geometry.Basic.PerturbationCurve.orientation, DiskCovering.N19.Lower.Classification.Model.orientation, cross, vsub]
      using raw.no_three_collinear i j k hij hjk hik
  no_four := raw.no_four_cocircular
  no_boundary_three := by
    intro i j k hij hjk hik
    rintro ⟨w, hw, hwij, hwik⟩
    apply raw.circumcenters_off_boundary i j k hij hjk hik w hwij hwik
    simpa only [sqDist, sqNorm, sub_zero] using hw

theorem normalized {ρ : ℝ} (raw : RawCircle ρ) : NormalizedCover raw.sites ρ where
  covering := raw.covering
  radial_wall := by
    intro i
    simpa only [sqDist, sqNorm, sub_zero] using raw.radial_wall i
  distinct := raw.sites_injective
  no_three_collinear := (generalPosition raw).no_three
  no_four_cocircular := (generalPosition raw).no_four
  no_boundary_circumcenter := (generalPosition raw).no_boundary_three

theorem boundary_iff {ρ : ℝ} (raw : RawCircle ρ) (i : Fin (raw.B + raw.I)) :
    i ∈ unitBoundaryCells raw.sites ↔ i.val < raw.B := by
  rw [← raw.boundary_nearest_iff i]
  simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, hq, hcell⟩
    exact ⟨q, by simpa only [sqDist, sqNorm, sub_zero] using hq, hcell.2⟩
  · rintro ⟨q, hq, hn⟩
    have hq' : sqNorm q = 1 := by simpa only [sqDist, sqNorm, sub_zero] using hq
    exact ⟨q, hq', (unitDisk_iff q).mpr hq'.le, hn⟩

theorem interior_iff {ρ : ℝ} (raw : RawCircle ρ) (i : Fin (raw.B + raw.I)) :
    i ∈ interiorSites raw.sites ↔ raw.B ≤ i.val := by
  rw [mem_interiorSites, boundary_iff raw]
  exact not_lt

theorem faces_eq {ρ : ℝ} (raw : RawCircle ρ) :
    raw.faces = DiskCovering.N19.Lower.Classification.FaceTable.actualFaces raw.sites := by
  apply Finset.Subset.antisymm
  · intro f hf
    exact (DiskCovering.N19.Lower.Classification.FaceTable.actualFaces_complete raw.covering (generalPosition raw) f
      (raw.faces_ordered f hf)).mpr
      ((raw.faces_complete f (raw.faces_ordered f hf)).mp hf)
  · intro f hf
    have ho := DiskCovering.N19.Lower.Classification.FaceTable.actualFaces_ordered hf
    exact (raw.faces_complete f ho).mpr
      ((DiskCovering.N19.Lower.Classification.FaceTable.actualFaces_complete raw.covering (generalPosition raw) f ho).mp hf)

theorem next_eq_rotate {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    raw.next j = finRotate raw.k j := by
  apply Fin.ext
  exact (finRotate_val j).symm

theorem cycleSiteIndex_injective {ρ : ℝ} (raw : RawCircle ρ) :
    Function.Injective raw.cycleSiteIndex := by
  intro i j hij
  apply raw.cycle_injective
  apply Fin.ext
  have he := congrArg Fin.val hij
  change raw.B + (raw.cycleIndex i).val = raw.B + (raw.cycleIndex j).val at he
  omega

theorem cycleSiteIndex_mem {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    raw.cycleSiteIndex j ∈ interiorSites raw.sites := by
  rw [interior_iff raw]
  change raw.B ≤ raw.B + (raw.cycleIndex j).val
  omega

theorem cycleSiteIndex_surjective {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I)
    (i : Fin (raw.B + raw.I)) (hi : i ∈ interiorSites raw.sites) :
    ∃ j : Fin raw.k, raw.cycleSiteIndex j = i := by
  have hsurj : Function.Surjective raw.cycleIndex :=
    ((Fintype.bijective_iff_injective_and_card raw.cycleIndex).mpr
      ⟨raw.cycle_injective, by simpa using hall⟩).2
  have hB := (interior_iff raw i).mp hi
  let x : Fin raw.I := ⟨i.val - raw.B, by have := i.isLt; omega⟩
  obtain ⟨j, hj⟩ := hsurj x
  refine ⟨j, ?_⟩
  apply Fin.ext
  change raw.B + (raw.cycleIndex j).val = i.val
  rw [hj]
  dsimp [x]
  omega

theorem inner_coefficient {ρ : ℝ} (raw : RawCircle ρ)
    (u v : Fin (raw.B + raw.I)) :
    (∑ f ∈ innerFaces raw.faces, ccwFaceCoefficient raw.sites f u v) =
      (if (u, v) ∈ Geometry.CentralPatch.CentralPatchBoundary.rim raw.sites (interiorSites raw.sites)
        then (1 : ℤ) else 0) -
      (if (v, u) ∈ Geometry.CentralPatch.CentralPatchBoundary.rim raw.sites (interiorSites raw.sites)
        then (1 : ℤ) else 0) := by
  rw [faces_eq raw, DiskCovering.N19.Lower.Classification.FaceTable.sum_innerFaces (interior_iff raw)]
  simp_rw [DiskCovering.N19.Lower.Classification.FaceTable.ccw_triple]
  let fs := Geometry.CentralPatch.CentralPatchBoundary.faces raw.sites (interiorSites raw.sites)
  let es := allEdges fs (fun f => directedEdges (positiveTriangle f))
  have hcount (a b : Fin (raw.B + raw.I)) :
      (∑ f ∈ fs, if (a, b) ∈ directedEdges (positiveTriangle f)
        then (1 : ℤ) else 0) = if (a, b) ∈ es then 1 else 0 := by
    by_cases he : (a, b) ∈ es
    · obtain ⟨f, hf, hfe⟩ := Finset.mem_biUnion.mp he
      have hfilter : fs.filter (fun g => (a, b) ∈ directedEdges (positiveTriangle g)) = {f} := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro hg
          exact directed_edge_unique (normalized raw) g f (a, b) hg.2 hfe
        · rintro rfl
          exact ⟨hf, hfe⟩
      rw [ite_eq_left he]
      have hc : (fs.filter (fun g => (a, b) ∈ directedEdges (positiveTriangle g))).card = 1 := by
        rw [hfilter, Finset.card_singleton]
      simpa only [Finset.sum_boole, Nat.cast_one] using congrArg (fun n : ℕ => (n : ℤ)) hc
    · rw [ite_eq_right he]
      apply Finset.sum_eq_zero
      intro f hf
      have hnot : (a, b) ∉ directedEdges (positiveTriangle f) := by
        intro hh
        exact he (Finset.mem_biUnion.mpr ⟨f, hf, hh⟩)
      simp only [ite_eq_right hnot]
  change (∑ f ∈ fs, ((if (u, v) ∈ directedEdges (positiveTriangle f) then (1 : ℤ) else 0) -
    (if (v, u) ∈ directedEdges (positiveTriangle f) then (1 : ℤ) else 0))) = _
  rw [Finset.sum_sub_distrib, hcount, hcount]
  change (if (u, v) ∈ es then (1 : ℤ) else 0) - (if (v, u) ∈ es then 1 else 0) =
    (if (u, v) ∈ es.filter (fun e => e.swap ∉ es) then 1 else 0) -
    (if (v, u) ∈ es.filter (fun e => e.swap ∉ es) then 1 else 0)
  by_cases huv : (u, v) ∈ es <;> by_cases hvu : (v, u) ∈ es
  all_goals simp [huv, hvu]

theorem cycle_edge_rim {ρ : ℝ} (raw : RawCircle ρ) (j : Fin raw.k) :
    (raw.cycleSiteIndex j, raw.cycleSiteIndex (raw.next j)) ∈
      Geometry.CentralPatch.CentralPatchBoundary.rim raw.sites (interiorSites raw.sites) := by
  have hc := raw.cycle_source j
  change (∑ f ∈ innerFaces raw.faces, ccwFaceCoefficient raw.sites f
    (raw.cycleSiteIndex j) (raw.cycleSiteIndex (raw.next j))) = 1 at hc
  rw [inner_coefficient raw] at hc
  by_contra hn
  rw [ite_eq_right hn] at hc
  split_ifs at hc <;> norm_num at hc

def cycle {ρ : ℝ} (raw : RawCircle ρ) :
    SimpleCycle (Geometry.CentralPatch.CentralPatchBoundary.rim raw.sites (interiorSites raw.sites)) where
  length := raw.k
  length_pos := by have := raw.cycle_min; omega
  vertex := raw.cycleSiteIndex
  vertex_injective := cycleSiteIndex_injective raw
  edge_mem := by
    intro j
    rw [← next_eq_rotate raw]
    exact cycle_edge_rim raw j

theorem interior_walk {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I)
    {a b : Fin (raw.B + raw.I)}
    (ha : a ∈ interiorSites raw.sites) (hb : b ∈ interiorSites raw.sites) :
    ∃ p : (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph raw.sites).Walk a b,
      ∀ z ∈ p.support, z ∈ interiorSites raw.sites := by
  obtain ⟨ia, rfl⟩ := cycleSiteIndex_surjective raw hall a ha
  obtain ⟨ib, rfl⟩ := cycleSiteIndex_surjective raw hall b hb
  obtain ⟨p, hp⟩ := DiskCovering.N19.Lower.Classification.CycleWalks.path (by have := raw.cycle_min; omega)
    (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph raw.sites) raw.cycleSiteIndex
    (fun j => (Geometry.CentralPatch.CentralPatchBoundary.rim_endpoints (normalized raw) ((cycle raw).edge_mem j)).2.2)
    ia ib
  refine ⟨p, ?_⟩
  intro z hz
  obtain ⟨j, rfl⟩ := hp z hz
  exact cycleSiteIndex_mem raw j

theorem avoiding_walk {ρ : ℝ} (raw : RawCircle ρ) (hall : raw.k = raw.I)
    {v a b : Fin (raw.B + raw.I)}
    (hv : v ∈ interiorSites raw.sites)
    (ha : a ∈ interiorSites raw.sites) (hb : b ∈ interiorSites raw.sites)
    (hav : a ≠ v) (hbv : b ≠ v) :
    ∃ p : (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph raw.sites).Walk a b,
      (∀ z ∈ p.support, z ∈ interiorSites raw.sites) ∧ v ∉ p.support := by
  obtain ⟨iv, rfl⟩ := cycleSiteIndex_surjective raw hall v hv
  obtain ⟨ia, rfl⟩ := cycleSiteIndex_surjective raw hall a ha
  obtain ⟨ib, rfl⟩ := cycleSiteIndex_surjective raw hall b hb
  obtain ⟨p, hp, hvp⟩ := DiskCovering.N19.Lower.Classification.CycleWalks.avoiding_path
    (by have := raw.cycle_min; omega)
    (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph raw.sites) raw.cycleSiteIndex
    (cycleSiteIndex_injective raw)
    (fun j => (Geometry.CentralPatch.CentralPatchBoundary.rim_endpoints (normalized raw) ((cycle raw).edge_mem j)).2.2)
    iv ia ib (fun he => hav (congrArg raw.cycleSiteIndex he))
    (fun he => hbv (congrArg raw.cycleSiteIndex he))
  refine ⟨p, ?_, hvp⟩
  intro z hz
  obtain ⟨i, rfl⟩ := hp z hz
  exact cycleSiteIndex_mem raw i

end
end DiskCovering.N19.Lower.Classification.RawGeometry
