module

public import DiskCovering.N26.Lower.Minimality.Apex
public import DiskCovering.N26.Lower.Minimality.OrdinaryEdge

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality
open DiskCovering.N26.Lower.Exact (workingUpper_lt_half workingUpper)
open Geometry.Basic (cross length_sq sqNorm vsub)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices
noncomputable section

theorem opposite_sq_of_labels {n : ℕ} {c : Fin n → Point}
    {z a b : Fin n} (f : IncidentFace c z) (_ha : a ≠ z) (_hb : b ≠ z)
    (_hd : a ≠ b) (he : f.val.val = {z,a,b}) :
    (oppositeLength f)^2 = sqDist (c a) (c b) := by
  have hl (i : Fin 2) : other f i = a ∨ other f i = b := by
    have hh := other_mem f i
    rw [he] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    exact hh.resolve_left (other_ne f i)
  rcases hl 0 with h₀|h₀ <;> rcases hl 1 with h₁|h₁
  · exact False.elim (other_distinct f (h₀.trans h₁.symm))
  · simp only [oppositeLength,h₀,h₁,length_sq,sqNorm,vsub,sqDist]
  · simp only [oppositeLength,h₀,h₁,length_sq,sqNorm,vsub,sqDist]
    ring
  · exact False.elim (other_distinct f (h₀.trans h₁.symm))

/-- The third site, triangle area, opposite squared chord and signed polar angle all
belong to the same original boundary edge and its actual incident triangle. -/
theorem original_edge_debit {n : ℕ} {c : Fin n → Point} (C : BoundaryCycle c)
    (h : NormalizedCover c workingUpper) (i : Fin C.count)
    (hinner : ∀ f : VoronoiFace c, ∃ z ∈ f.val, z ∉ unitBoundaryCells c) :
    let p := c (C.owner i)
    let w := c (C.owner (C.next i))
    let f := outerFace C h workingUpper_lt_half i
    ∃ z, z ∉ unitBoundaryCells c ∧ z ∈ f.val ∧
      (-2176:ℝ)/1000+(7792/1000)*Geometry.Basic.SignedAngle.value p w ≤
        cross p w/(2*workingUpper^2)-area f/workingUpper^2-corner z f/2 := by
  let f := outerFace C h workingUpper_lt_half i
  have ht := edge_in_outerFace C h workingUpper_lt_half i
  obtain ⟨_,_,ha,hb,hab,_,_,_⟩ := directed_edge_owners h f ht
  obtain ⟨z,hzf,hz⟩ := hinner f
  have hne (k : Fin C.count) : z ≠ C.owner k := by
    intro he
    exact hz ((C.owner_range _).2 ⟨k,he.symm⟩)
  have hshape := face_vertices_of_three h f (hne i) (hne (C.next i)) hab hzf ha hb
  let incident : IncidentFace c z := ⟨f,hzf⟩
  have hopp := opposite_sq_of_labels incident (hne i).symm (hne (C.next i)).symm hab hshape
  have hcorner : corner z f = faceAngle incident := dite_eq_left hzf
  have hp := original_triangle_price h incident
  rw [hopp] at hp
  have hh := actual_outer_edge_prices C h i
  dsimp only at hh
  let W := cross (c (C.owner i)) (c (C.owner (C.next i)))/(2*workingUpper^2)
  let Z := sqDist (c (C.owner i)) (c (C.owner (C.next i)))/workingUpper^2
  let δ := Geometry.Basic.SignedAngle.value (c (C.owner i)) (c (C.owner (C.next i)))
  have hmax : max (constantPrice+basePrice*Z) (Real.pi/2) ≤ W-(7792/1000)*δ+2176/1000 := by
    apply max_le <;> dsimp [constantPrice,basePrice,W,Z,δ] <;> linarith [hh.1,hh.2]
  change ∃ j, j ∉ unitBoundaryCells c ∧ j ∈ f.val ∧ _ ≤ W-_ - _
  refine ⟨z,hz,hzf,?_⟩
  rw [hcorner]
  have harea : area f/workingUpper^2+faceAngle incident/2 ≤ max (constantPrice+basePrice*Z) (Real.pi/2) := by
    simpa only [Z,mul_div_assoc,incident] using hp
  linarith only [harea.trans hmax]

end
end DiskCovering.N26.Lower.Minimality
