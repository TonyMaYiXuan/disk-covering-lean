module

public import DiskCovering.N21.Lower.Classification.B12Resources
public import DiskCovering.N21.Lower.Classification.MarkedResources

@[expose] public section

/-!
The missing inner label is located in an actual face, before a disk or
wheel topology is asserted.  A face containing the origin has a vertex
whose physical disk contains the origin: otherwise its three vertices
belong to one strict affine half-plane which excludes the origin.

With exactly one label outside the supported cycle, that face supplies two
different actual cycle neighbors of the extra label.  These are the real
edges used in the subsequent finite deletion-path proof.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (dot length length_nonneg length_sq sqNorm sqNorm_nonneg vsub)

open Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

/-- This uses the common physical witness of the face.  Separate choices
of a witness for its three rods would not prove the statement. -/
theorem face_carrier_origin_vertex (f : D.Face)
    (hzero : (0,0) ∈ (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.faceCarrier D) f) :
    ∃ a ∈ f.val, length (D.center a) ≤ D.rho := by
  classical
  by_contra! hfar
  let w := D.witness f
  let H : Set Point := {x | sqNorm w < 2*dot x w}
  have hH : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change sqNorm w < 2*dot (a • x+b • y) w
    have hlinear : 2*dot (a • x+b • y) w = a*(2*dot x w)+b*(2*dot y w) := by
      simp [dot]
      ring
    rw [hlinear]
    change sqNorm w < 2*dot x w at hx
    change sqNorm w < 2*dot y w at hy
    have hax := mul_nonneg ha (sub_nonneg.mpr hx.le)
    have hby := mul_nonneg hb (sub_nonneg.mpr hy.le)
    have hnorm : a * sqNorm w + b * sqNorm w = sqNorm w := by
      calc
        _ = (a+b) * sqNorm w := by ring
        _ = _ := by rw [hab, one_mul]
    rcases lt_or_eq_of_le ha with ha | ha
    · have hax' := mul_pos ha (sub_pos.mpr hx)
      nlinarith
    · have hb' : b=1 := by linarith
      simpa [← ha,hb'] using hy
  have hvertices : D.center '' (↑f.val : Set (Fin D.m)) ⊆ H := by
    rintro _ ⟨a,ha,rfl⟩
    have hlen := hfar a ha
    have hrod := D.witness_rods f ha
    have hsq := length_sq (D.center a)
    have hnonneg := D.radius_nonneg
    change sqNorm w < 2*dot (D.center a) w
    have hd : sqDist w (D.center a) =
        sqNorm w+sqNorm (D.center a)-2*dot (D.center a) w := by
      dsimp [sqDist,sqNorm,vsub,dot]
      ring
    change sqDist w (D.center a)≤D.rho^2 at hrod
    rw [hd] at hrod
    nlinarith [length_nonneg (D.center a)]
  have hzH : (0,0) ∈ H := (convexHull_min hvertices hH) hzero
  have hn := sqNorm_nonneg w
  have hzneg : sqNorm w<0 := by simpa [H,dot] using hzH
  exact not_lt_of_ge hn hzneg

theorem actual_origin_face (hR : R ≤ (upperRadius : ℝ)) :
    ∃ f : D.Face, f ∈ (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) ∧ (0,0) ∈ (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.faceCarrier D) f ∧
      ∃ a ∈ f.val, length (D.center a)≤D.rho := by
  have hz : length (0,0)≤(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.coreRadius D) := by
    simpa [length,sqNorm] using (D.coreRadius_pos hR).le
  obtain ⟨f,hf,hz⟩ := D.core_carrier hR (0,0) hz
  exact ⟨f,hf,hz,D.face_carrier_origin_vertex f hz⟩

namespace ActualAngularCycle

variable {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)

def vertices : Finset (Fin D.m) := Finset.univ.image C.cycle.vertex

theorem mem_vertices (a : Fin D.m) :
    a ∈ C.vertices ↔ ∃ i, C.cycle.vertex i=a := by
  simp [vertices]

theorem vertices_card : C.vertices.card=C.cycle.length := by
  rw [vertices,Finset.card_image_of_injective _ C.cycle.vertex_injective]
  simp

theorem vertices_subset : C.vertices⊆D.interiorSites := by
  intro a ha
  obtain ⟨i,rfl⟩ := (C.mem_vertices a).mp ha
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,C.vertex_is_interior i⟩

theorem vertices_eq_interior (hcount : D.I=C.cycle.length) :
    C.vertices=D.interiorSites := by
  apply Finset.eq_of_subset_of_card_le C.vertices_subset
  change D.I≤C.vertices.card
  rw [C.vertices_card,hcount]

/-- The proof is a finite cardinality argument on actual labels. -/
theorem interior_eq_insert_extra (hcount : D.I=C.cycle.length+1)
    {a : Fin D.m} (ha : a∈D.interiorSites) (hoff : a∉C.vertices) :
    D.interiorSites=insert a C.vertices := by
  apply (Finset.eq_of_subset_of_card_le (Finset.insert_subset ha C.vertices_subset) ?_).symm
  rw [Finset.card_insert_of_notMem hoff,C.vertices_card]
  change D.I≤C.cycle.length+1
  omega

/-- Minimal actual geometric information needed to attach the one extra
label to the cycle.  No wheel faces or polygon filling are fields. -/
structure ExtraOriginSite where
  site : Fin D.m
  inner : site∈D.interiorSites
  off : site∉C.vertices
  origin_cover : length (D.center site)≤D.rho
  face : D.Face
  faceIII : face∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)
  origin_carrier : (0,0)∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.faceCarrier D) face
  left : Fin C.cycle.length
  right : Fin C.cycle.length
  distinct : left≠right
  face_eq : face.val={site,C.cycle.vertex left,C.cycle.vertex right}

namespace ExtraOriginSite

variable (A : C.ExtraOriginSite)

theorem site_ne (i : Fin C.cycle.length) : A.site≠C.cycle.vertex i := by
  intro he
  apply A.off
  exact (C.mem_vertices A.site).mpr ⟨i,he.symm⟩

theorem adjacent_left : VoronoiAdjacent D.center A.site (C.cycle.vertex A.left) := by
  refine ⟨site_ne C A A.left,D.witness A.face,?_,?_⟩
  · apply D.witness_nearest A.face
    rw [A.face_eq]
    simp
  · apply D.witness_nearest A.face
    rw [A.face_eq]
    simp

theorem adjacent_right : VoronoiAdjacent D.center A.site (C.cycle.vertex A.right) := by
  refine ⟨site_ne C A A.right,D.witness A.face,?_,?_⟩
  · apply D.witness_nearest A.face
    rw [A.face_eq]
    simp
  · apply D.witness_nearest A.face
    rw [A.face_eq]
    simp

end ExtraOriginSite

theorem extra_origin_site_exists (hR : R≤(upperRadius : ℝ))
    (hcount : D.I=C.cycle.length+1)
    (hfar : ∀ i, D.rho<length (D.center (C.cycle.vertex i))) :
    Nonempty C.ExtraOriginSite := by
  classical
  obtain ⟨f,hf,hzero,a,haf,haCover⟩ := D.actual_origin_face hR
  have haInner : a∈D.interiorSites := Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _,((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) f).mp hf a haf⟩
  have haOff : a∉C.vertices := by
    intro ha
    obtain ⟨i,rfl⟩ := (C.mem_vertices a).mp ha
    exact not_lt_of_ge haCover (hfar i)
  have hall := C.interior_eq_insert_extra hcount haInner haOff
  obtain ⟨b,hbf,hba,_⟩ := face_exists_third_label f a a
  obtain ⟨c,hcf,hca,hcb⟩ := face_exists_third_label f a b
  have inner_vertex (v : Fin D.m) (hv : v∈f.val) : v∈D.interiorSites :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) f).mp hf v hv⟩
  have hbCycle : b∈C.vertices := by
    have hh := inner_vertex b hbf
    rw [hall] at hh
    exact (Finset.mem_insert.mp hh).resolve_left hba
  have hcCycle : c∈C.vertices := by
    have hh := inner_vertex c hcf
    rw [hall] at hh
    exact (Finset.mem_insert.mp hh).resolve_left hca
  obtain ⟨i,hi⟩ := (C.mem_vertices b).mp hbCycle
  obtain ⟨j,hj⟩ := (C.mem_vertices c).mp hcCycle
  refine ⟨{
    site:=a, inner:=haInner, off:=haOff, origin_cover:=haCover
    face:=f, faceIII:=hf, origin_carrier:=hzero
    left:=i, right:=j
    distinct:=?_
    face_eq:=?_ }⟩
  · intro hij
    exact hcb (hj.symm.trans ((congrArg C.cycle.vertex hij).symm.trans hi))
  · rw [hi,hj]
    exact DiskCovering.N21.Lower.Classification.ActualFace.eq_three_members f hba.symm hca.symm hcb.symm haf hbf hcf

theorem b12_extra_origin_site (hR : R≤(upperRadius : ℝ)) (hB : D.B=12) :
    Nonempty C.ExtraOriginSite := by
  obtain ⟨hk,_,hI,_⟩ := C.b12_exact_resources hR hB
  exact C.extra_origin_site_exists hR (by omega)
    (C.b12_vertex_does_not_cover_origin hR hB)

theorem b13_seven_extra_origin_site (hR : R≤(upperRadius : ℝ))
    (hB : D.B=13) (hk : C.cycle.length=7) : Nonempty C.ExtraOriginSite := by
  have hI := (C.b13_exact_counts hR hB).1
  exact C.extra_origin_site_exists hR (by omega) (C.b13_seven_no_origin hR hB hk)

theorem b14_six_extra_origin_site (hR : R≤(upperRadius : ℝ))
    (hB : D.B=14) (hk : C.cycle.length=6) : Nonempty C.ExtraOriginSite := by
  have hI := (C.b14_exact_counts hR hB).1
  exact C.extra_origin_site_exists hR (by omega) (C.b14_six_no_origin hR hB hk)

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
