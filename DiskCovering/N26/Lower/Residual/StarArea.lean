module

public import DiskCovering.N26.Lower.Minimality.PairedFaces
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFullStar

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.Basic (cross vsub)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiStarBudget
open Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.UnitDiskVoronoi.VoronoiPositiveStar Geometry.Basic.VectorAngle
open scoped BigOperators Classical
noncomputable section

/-- A base of length 2 U x carries a square tax x² and the area of an original
adjacent face. Applying two elementary square bounds to the two unit components
gives a rational cap, including x=0 and x=1. -/
theorem square_tax {x y : ℝ} (hcircle : x^2+y^2=1) :
    x*(1+y)+x^2 ≤ 4301/2000 := by
  have prod := sq_nonneg (50*x-167*y)
  have peak := sq_nonneg (8689*x-8350)
  nlinarith only [prod,peak,hcircle]

theorem original_face_square_tax {n : ℕ} {c : Fin n → Point} {ρ : ℝ}
    (h : NormalizedCover c ρ) (hρ : ρ ≤ workingUpper) {a : Fin n} (f : IncidentFace c a) :
    area f.val / workingUpper^2 + (oppositeLength f)^2 / (4*workingUpper^2) ≤ 4301/2000 := by
  let x := oppositeLength f/(2*workingUpper)
  let v := Real.arcsin x
  have hx := normalized_chord_mem h workingUpper_pos hρ f
  have hs : Real.sin v=x := Real.sin_arcsin (by linarith only [show 0 ≤ x from hx.1]) hx.2
  have hc := Real.sin_sq_add_cos_sq v
  rw [hs] at hc
  have own := DiskCovering.N26.Lower.Minimality.area_from_original_chord h hρ f
  have hb : area f.val / workingUpper^2 ≤ x*(1+Real.cos v) := by
    apply (div_le_iff₀ (sq_pos_of_pos workingUpper_pos)).2
    change _ ≤ workingUpper^2 * (Real.sin v*(1+Real.cos v)) at own
    rw [hs] at own
    simpa only [mul_comm] using own
  have he : (oppositeLength f)^2/(4*workingUpper^2) = x^2 := by
    dsimp [x]; field_simp [workingUpper_pos.ne']; ring
  rw [he]
  linarith only [hb, square_tax hc]

/-- The signed shoelace area of any four points, including a nonconvex
quadrilateral, is at most one quarter of their squared edge sum. -/
theorem shoelace_four (p : Fin 4 → Point) :
    2*(∑ i, cross (p i) (p (finRotate 4 i))) ≤ ∑ i, sqDist (p i) (p (finRotate 4 i)) := by
  have h₁ := sq_nonneg ((p 2).1-(p 0).1-((p 3).2-(p 1).2))
  have h₂ := sq_nonneg ((p 2).2-(p 0).2+((p 3).1-(p 1).1))
  have h₃ := sq_nonneg ((p 0).1+(p 2).1-(p 1).1-(p 3).1)
  have h₄ := sq_nonneg ((p 0).2+(p 2).2-(p 1).2-(p 3).2)
  norm_num [Fin.sum_univ_succ,finRotate_apply,Fin.add_def,cross,sqDist]
  nlinarith only [h₁,h₂,h₃,h₄]

theorem four_star_original {n : ℕ} {c : Fin n → Point} {ρ : ℝ}
    (h : NormalizedCover c ρ) {z : Fin n} (hz : z∉unitBoundaryCells c)
    (hdeg : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c z).card=4) :
    4*(∑ f : IncidentFace c z, area f.val) ≤ ∑ f : IncidentFace c z, (oppositeLength f)^2 := by
  obtain ⟨v,F,cycle⟩ := Geometry.UnitDiskVoronoi.VoronoiFullStar.exists_cycle h hz hdeg
  have H := Geometry.UnitDiskVoronoi.VoronoiFullStar.link_area_of_cycle h hz v F cycle
  have sides (i : Fin 4) : (oppositeLength (F i))^2 =
      sqDist (c (v i).val) (c (v (finRotate 4 i)).val) := by
    let j := finRotate 4 i
    have hpos := (step h hz (v i)).positive
    rw [(cycle i).1] at hpos
    change 0 < cross (vsub (c (v i).val) (c z)) (vsub (c (v j).val) (c z)) at hpos
    have hn : (v i).val ≠ (v j).val := by
      intro he
      rw [he] at hpos
      simp [cross,mul_comm] at hpos
    apply DiskCovering.N26.Lower.Minimality.opposite_sq_of_labels (F i) (v i).property.1.symm (v j).property.1.symm hn
    rw [(cycle i).2,(step h hz (v i)).complete_faces,(cycle i).1]
  have hsum : (∑ f : IncidentFace c z, (oppositeLength f)^2) =
      ∑ i : Fin 4, sqDist (c (v i).val) (c (v (finRotate 4 i)).val) := by
    rw [←F.sum_comp (fun f => (oppositeLength f)^2)]
    exact Finset.sum_congr rfl (fun i _ => sides i)
  rw [H.2,hsum]
  linarith only [shoelace_four (fun i => c (v i).val)]

/-- A point inside one sector and the face on the other side of its link edge
are charged against a *single* true inner angle. The outer angle is represented
by the acute inverse sine of that same edge, even for an obtuse outer face. -/
theorem pair_support {n : ℕ} {c : Fin n → Point} {ρ : ℝ}
    (h : NormalizedCover c ρ) (hρ : ρ ≤ workingUpper) {z p : Fin n}
    (f : IncidentFace c z) (g : IncidentFace c p) (shared : oppositeLength g=oppositeLength f)
    {a : ℝ} (ha : a∈Set.Icc (0:ℝ) (Real.pi/3)) (positive_price : 0≤slope a) :
    (area f.val + area g.val)/workingUpper^2 ≤
      2*height a + 2*slope a*(faceAngle f-a) := by
  let x := Real.arcsin (oppositeLength f/(2*workingUpper))
  have hU : 0 < workingUpper^2 := sq_pos_of_pos workingUpper_pos
  have H := (area_at_site h f).trans (one_triangle h f)
  have ht : faceAngle f ∈ Set.Icc (0:ℝ) Real.pi := angle_mem_Icc _ _
  have htpos : 0≤height (faceAngle f) :=
    mul_nonneg (Real.sin_nonneg_of_mem_Icc ht) (by linarith [Real.neg_one_le_cos (faceAngle f)])
  have hs : ρ^2 ≤ workingUpper^2 := by
    nlinarith only [mul_self_le_mul_self h.covering.1 hρ]
  have Hf : area f.val ≤ workingUpper^2*height (faceAngle f) :=
    H.trans (mul_le_mul_of_nonneg_right hs htpos)
  have Hg := DiskCovering.N26.Lower.Minimality.area_from_original_chord h hρ g
  rw [shared] at Hg
  have hx0 : 0≤x := Real.arcsin_nonneg.mpr (normalized_chord_mem h workingUpper_pos hρ f).1
  have hx : x ≤ faceAngle f := edge_arcsin_le h workingUpper_pos hρ f
  have S := supporting ha ht
  have T := supporting ha (show x∈Set.Icc (0:ℝ) Real.pi from ⟨hx0,hx.trans ht.2⟩)
  have fbound : area f.val/workingUpper^2 ≤ height (faceAngle f) :=
    (div_le_iff₀ hU).2 (by simpa only [mul_comm] using Hf)
  have gbound : area g.val/workingUpper^2 ≤ height x :=
    (div_le_iff₀ hU).2 (by simpa only [mul_comm] using Hg)
  rw [add_div]
  linarith only [S,T,fbound,gbound,mul_le_mul_of_nonneg_left hx positive_price]

end
end DiskCovering.N26.Lower.Residual.Star
