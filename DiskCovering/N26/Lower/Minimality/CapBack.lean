module

public import DiskCovering.Geometry.CentralPatch.ShortPocketModTwo
public import DiskCovering.N26.Lower.Minimality.AnnulusTwelve

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.CapBack
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Basic.VectorAngle DiskCovering.N26.Lower.Minimality.EndpointPrices DiskCovering.N26.Lower.Minimality.EarRows
open DiskCovering.N26.Lower.Minimality.AnnulusFaces DiskCovering.N26.Lower.Minimality.BoundaryCaps26 DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (hb : D.B=15) (hR : R≤workingUpper)

include hb in
theorem companion (ear : D.Face) (a : Fin D.B)
    (shape : ear.val={D.boundary.owner a,D.boundary.owner (D.boundary.next a),
      D.boundary.owner (D.boundary.next (D.boundary.next a))}) :
    ∃ back : D.Face, ear≠back ∧
      (D.boundary.owner a,D.boundary.owner (D.boundary.next (D.boundary.next a)))∈directedEdges (positiveTriangle back) := by
  let B := D.boundary
  let c := B.next (B.next a)
  have different : B.owner c≠B.owner a := B.owner_injective.ne (B.next_next_ne_self (by change 3≤D.B; omega) a)
  have edge : VoronoiAdjacent D.center (B.owner c) (B.owner a) := ⟨different,ear.witness,
    ear.witness_mem D.normalizedCover.no_three_collinear _ (by rw [shape]; simp [c,B]),
    ear.witness_mem D.normalizedCover.no_three_collinear _ (by rw [shape]; simp [B])⟩
  obtain ⟨e,g,ne,id,dart,_⟩ := DiskCovering.Geometry.CentralPatch.ShortPocketModTwo.original_ear_fill B D.normalizedCover D.rho_half
    D.normalizedCover D.prepared.private_points (by change 4≤D.B; omega) a edge
  have he : e=ear := Subtype.ext (id.trans shape.symm)
  exact ⟨g,he ▸ ne,dart⟩

include hR in
theorem paid_at (sizes : D.B=15 ∨ D.B=16) (ear back : D.Face) (a : Fin D.B)
    (shape : ear.val={D.boundary.owner a,D.boundary.owner (D.boundary.next a),
      D.boundary.owner (D.boundary.next (D.boundary.next a))})
    (dart : (D.boundary.owner a,D.boundary.owner (D.boundary.next (D.boundary.next a)))∈directedEdges (positiveTriangle back)) :
    12*(θ D.boundary a+θ D.boundary (D.boundary.next a))-548/100 ≤
      W D.boundary a+W D.boundary (D.boundary.next a)-scale D ear-scale D back := by
  let B := D.boundary
  let b := B.next a
  let c := B.next b
  let δ := θ B a+θ B b
  have rho := (D.rho_lt.trans_le hR).le
  have slots : 2≤B.count := by change 2≤D.B; omega
  have ids : shift a 2=c := by rw [show 2=1+1 by decide,shift_succ B,show 1=0+1 by decide,shift_succ B]; rfl
  have spans : (∑ t∈segment a 2,θ B t)=δ := by
    rw [segment_sum (θ B) a 2 slots,show 2=1+1 by decide,Finset.sum_range_succ,Finset.sum_range_one]
    rw [show shift a 1=b by rw [show 1=0+1 by decide,shift_succ B]; rfl]
    rfl
  have eq := normalized_chord_from_positive B (fun i => lt_of_lt_of_le (by norm_num [workingUpper])
    (owner_bounds_at_cap B D.normalizedCover rho i).1) a slots
  dsimp only at eq
  rw [ids,spans] at eq
  have d0 : 0≤δ := add_nonneg (DiskCovering.N26.Lower.Minimality.RawRows.nonnegative_angle B D.normalizedCover rho a) (DiskCovering.N26.Lower.Minimality.RawRows.nonnegative_angle B D.normalizedCover rho b)
  have dπ : δ≤Real.pi := by
    obtain ⟨x,x'⟩ := owner_range_at_cap B D.normalizedCover rho a
    obtain ⟨y,y'⟩ := owner_range_at_cap B D.normalizedCover rho b
    dsimp only [δ,θ]
    linarith only [x.2,x',y.2,y']
  obtain ⟨z,zf,af,cf,ac,cz,az,_⟩ := directed_edge_owners D.normalizedCover back dart
  let f : IncidentFace D.center z := ⟨back,zf⟩
  let φ := faceAngle f
  have opposite := opposite_sq_of_labels f az cz ac (face_vertices_of_three D.normalizedCover back az.symm cz.symm ac zf af cf)
  have normalized := normalized_chord_mem D.normalizedCover workingUpper_pos rho f
  have ch := mul_self_le_mul_self normalized.1 (chord_ratio_le_sine D.normalizedCover workingUpper_pos rho f)
  have rescale : (oppositeLength f/(2*workingUpper))*(oppositeLength f/(2*workingUpper)) =
      sqDist (D.center (B.owner a)) (D.center (B.owner c))/workingUpper^2/4 := by
    rw [←opposite]
    field_simp [workingUpper_pos.ne']; ring
  rw [rescale] at ch
  have dist : (r B a)^2+(r B c)^2-2*r B a*r B c*Real.cos δ≤4 := by
    rw [←eq]
    have upper := mul_self_le_mul_self normalized.1 normalized.2
    rw [rescale] at upper
    linarith only [upper]
  have ds := chord_short_span_sharp (DiskCovering.N26.Lower.Minimality.RawRows.radii B D.normalizedCover rho a).1
    (DiskCovering.N26.Lower.Minimality.RawRows.radii B D.normalizedCover rho c).1 ⟨d0,dπ⟩ dist
  have m0 : (0:ℝ)≤(q:ℝ)-1 := by norm_num [q]
  have prod := mul_le_mul (DiskCovering.N26.Lower.Minimality.RawRows.radii B D.normalizedCover rho a).1
    (DiskCovering.N26.Lower.Minimality.RawRows.radii B D.normalizedCover rho c).1 m0 (m0.trans (DiskCovering.N26.Lower.Minimality.RawRows.radii B D.normalizedCover rho a).1)
  have pc := mul_le_mul_of_nonneg_right prod (sub_nonneg.mpr (Real.cos_le_one δ))
  have geometric : ((q:ℝ)-1)^2*(1-Real.cos δ)/2≤(Real.sin φ)^2 := by
    calc
      _ ≤ r B a*r B c*(1-Real.cos δ)/2 := by
        rw [pow_two]
        exact div_le_div_of_nonneg_right pc (by norm_num)
      _ ≤ (r B a^2+r B c^2-2*r B a*r B c*Real.cos δ)/4 := by
        nlinarith only [sq_nonneg (r B a-r B c)]
      _ ≤ _ := by rw [←eq,pow_two (Real.sin φ)]; exact ch
  have radius := radius_bound D.normalizedCover f
  have radius2 := mul_self_le_mul_self radius.1 (radius.2.trans rho)
  have cs : 0≤1+Real.cos φ := by linarith only [Real.neg_one_le_cos φ]
  have bound : scale D back≤1+Real.cos φ := by
    apply (div_le_iff₀ (sq_pos_of_pos workingUpper_pos)).2
    have h1 := triangle_own_radius D.normalizedCover f
    change area back≤(faceRadius f)^2*(Real.sin φ*(1+Real.cos φ)) at h1
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sin_le_one φ) cs) (sq_nonneg (faceRadius f))
    have h3 := mul_le_mul_of_nonneg_right radius2 cs
    nlinarith only [h1,h2,h3]
  have earArea := ear_area_at B D.normalizedCover D.rho_half (Or.inr sizes) a ear shape
  have positive : 0<length (D.center (B.owner b)) := lt_of_lt_of_le (by norm_num [workingUpper])
    (owner_bounds_at_cap B D.normalizedCover rho b).1
  have wedge : W B a+W B b-scale D ear = r B a*r B c*Real.sin δ/2 := by
    have ident := skip_cross (a:=D.center (B.owner a)) (b:=D.center (B.owner b))
      (c:=D.center (B.owner c)) positive
    have reverse : cross (D.center (B.owner c)) (D.center (B.owner a)) =
        -cross (D.center (B.owner a)) (D.center (B.owner c)) := by dsimp [cross]; ring
    change area ear=(_+_+cross (D.center (B.owner c)) (D.center (B.owner a)))/2 at earArea
    unfold scale
    rw [earArea,reverse,ident]
    dsimp only [W,b,c,r,δ,θ]
    field_simp [workingUpper_pos.ne']; ring
  have charge := DiskCovering.N26.Lower.Minimality.AnnulusTwelve.ear_back ⟨d0,ds⟩
    ((DiskCovering.N26.Lower.Minimality.RawRows.face_cost D.normalizedCover rho back).trans area_bounds.2) bound geometric
  have wedgeLower : ((q:ℝ)-1)^2*Real.sin δ/2≤r B a*r B c*Real.sin δ/2 := by
    rw [pow_two]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right prod (Real.sin_nonneg_of_nonneg_of_le_pi d0 dπ)) (by norm_num)
  change 12*δ+scale D back≤548/100+((q:ℝ)-1)^2*Real.sin δ/2 at charge
  change 12*δ-548/100≤W B a+W B b-scale D ear-scale D back
  rw [wedge]
  linarith only [charge,wedgeLower]

include hb hR in
theorem paid (ear back : D.Face) (a : Fin D.B)
    (shape : ear.val={D.boundary.owner a,D.boundary.owner (D.boundary.next a),
      D.boundary.owner (D.boundary.next (D.boundary.next a))})
    (dart : (D.boundary.owner a,D.boundary.owner (D.boundary.next (D.boundary.next a)))∈directedEdges (positiveTriangle back)) :
    12*(θ D.boundary a+θ D.boundary (D.boundary.next a))-548/100 ≤
      W D.boundary a+W D.boundary (D.boundary.next a)-scale D ear-scale D back :=
  paid_at D hR (Or.inl hb) ear back a shape dart

end
end DiskCovering.N26.Lower.Minimality.CapBack
