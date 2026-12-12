module

public import DiskCovering.N26.Lower.Minimality.RawRows
public import DiskCovering.N26.Lower.Residual.StarPool
meta import DiskCovering.N26.Lower.Minimality.RawRows
meta import DiskCovering.N26.Lower.Residual.StarPool

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.N26.Lower.Minimality Minimality.EndpointPrices Minimality.EarRows
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section

abbrev circlePrice : ℚ := 6249799/1000000
abbrev taxA : ℚ := 761354/1000000
abbrev taxB : ℚ := 226435/1000000
abbrev taxT : ℚ := 1167/1000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem b17_endpoint_cells :
    tree (phiCell circlePrice (519/1000) 0 (-1304/10000)) 17 0 (3/2) = true ∧
    tree (sumCell (519/1000) 0 (45287/100000) (1435/10000)) 17 0 3 = true := by
  native_decide

/-- A global linear majorant for the area of a face at its *own* base chord.
The rational Young factors are obtained by bounding a product on the unit circle. -/
theorem base_chord_support {x y : ℝ} (circle : x^2+y^2=1) :
    x*(1+y) ≤ (taxA:ℝ)+4*(taxB:ℝ)*x^2 := by
  norm_num [taxA,taxB]
  nlinarith only [circle,sq_nonneg (1153*x-1000*y),sq_nonneg (21990343*x-14412500)]

theorem original_chord_support {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (h : NormalizedCover c ρ)
    (hρ : ρ≤workingUpper) {z : Fin n} (f : IncidentFace c z) :
    area f.val/workingUpper^2 ≤ (taxA:ℝ)+(taxB:ℝ)*(oppositeLength f)^2/workingUpper^2 := by
  let x := oppositeLength f/(2*workingUpper)
  let v := Real.arcsin x
  have hx := normalized_chord_mem h workingUpper_pos hρ f
  have x0 : 0 ≤ x := hx.1
  have hs : Real.sin v = x := Real.sin_arcsin (by linarith only [x0]) hx.2
  have hc := Real.sin_sq_add_cos_sq v
  rw [hs] at hc
  have own := area_from_original_chord h hρ f
  have b : area f.val/workingUpper^2 ≤ x*(1+Real.cos v) := by
    apply (div_le_iff₀ (sq_pos_of_pos workingUpper_pos)).2
    change _ ≤ workingUpper^2*(Real.sin v*(1+Real.cos v)) at own
    rw [hs] at own
    simpa only [mul_comm] using own
  apply b.trans
  calc
    _ ≤ (taxA:ℝ)+4*(taxB:ℝ)*x^2 := base_chord_support hc
    _ = _ := by dsimp [x]; field_simp [workingUpper_pos.ne']; ring

theorem boundary_edge_support {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (C : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hρ : ρ≤workingUpper) (i : Fin C.count) :
    (taxA:ℝ)-(taxT:ℝ)+(circlePrice:ℝ)*θ C i ≤
      W C i-(taxB:ℝ)*sqDist (c (C.owner i)) (c (C.owner (C.next i)))/workingUpper^2 := by
  let L : ℚ := taxA-taxT
  have result := Minimality.RawRows.edge_price C h hρ i (price:=circlePrice) (L:=L) (b:=(taxB:ℝ))
    (by norm_num [taxB]) (by norm_num [L,taxA,taxT,taxB])
    (by
      intro y z hy hz
      have e := combined_on_domain (by norm_num : 2*(3/2:ℚ)≤3) b17_endpoint_cells.1 b17_endpoint_cells.2
        (y:=y) (z:=z) (by simpa only [Rat.cast_div,Rat.cast_ofNat] using hy)
        (by simpa only [Rat.cast_div,Rat.cast_ofNat] using hz)
      norm_num [L,taxA,taxT,taxB] at e ⊢
      linarith only [e])
  norm_num [L,taxA,taxT,taxB] at result ⊢
  exact result

theorem boundary_face_support {n : ℕ} {c : Fin n → Point} {ρ : ℝ} (C : BoundaryCycle c)
    (h : NormalizedCover c ρ) (hρ : ρ≤workingUpper) (hhalf : ρ<1/2) (i : Fin C.count) :
    (circlePrice:ℝ)*θ C i-(taxT:ℝ) ≤ W C i-area (outerFace C h hhalf i)/workingUpper^2 := by
  let f := outerFace C h hhalf i
  have he := edge_in_outerFace C h hhalf i
  obtain ⟨z,hz,ha,hb,hab,hbz,haz,_⟩ := directed_edge_owners h f he
  let g : IncidentFace c z := ⟨f,hz⟩
  have same := opposite_sq_of_labels g haz hbz hab
    (face_vertices_of_three h f haz.symm hbz.symm hab hz ha hb)
  have own := original_chord_support h hρ g
  rw [same] at own
  have H := boundary_edge_support C h hρ i
  linarith only [own,H]

end
end DiskCovering.N26.Lower.Residual.Star
