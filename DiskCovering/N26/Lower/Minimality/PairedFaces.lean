module

public import DiskCovering.N26.Lower.Minimality.OriginalEdgePrice
public import DiskCovering.N26.Lower.Minimality.InnerPrices
public import DiskCovering.N26.Lower.Minimality.Polygon
public import DiskCovering.N26.Lower.Classification.ShellCounts

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.Basic (cross length length_nonneg vsub)
open Geometry.Radial (RadialStrictVoronoiCover)

open Geometry.Basic.VectorAngle Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiStarArea
open scoped BigOperators Classical
noncomputable section

/-- Sharp cap for a true face when its original opposite chord is fixed. -/
theorem area_from_original_chord {n : ℕ} {c : Fin n → Point} {ρ : ℝ}
    (h : NormalizedCover c ρ) (hρ : ρ ≤ workingUpper) {o : Fin n} (f : IncidentFace c o) :
    area f.val ≤ workingUpper^2 * height (Real.arcsin (oppositeLength f/(2*workingUpper))) := by
  let t := faceAngle f
  let r := faceRadius f
  let a := oppositeLength f/(2*workingUpper)
  let v := Real.arcsin a
  have hr := radius_bound h f
  have hU := workingUpper_pos
  have ha : a ∈ Set.Icc (0:ℝ) 1 := normalized_chord_mem h hU hρ f
  have hst : a ≤ Real.sin t := chord_ratio_le_sine h hU hρ f
  have hsin : Real.sin v = a := Real.sin_arcsin (by linarith [ha.1]) ha.2
  have hc : 0 ≤ Real.cos v := Real.cos_nonneg_of_mem_Icc
    ⟨Real.neg_pi_div_two_le_arcsin _,Real.arcsin_le_pi_div_two _⟩
  have hct : Real.cos t ≤ Real.cos v := by
    by_contra! hgt
    have hs := mul_self_le_mul_self ha.1 hst
    have hh := mul_self_lt_mul_self hc hgt
    have sqv := Real.sin_sq_add_cos_sq v
    rw [hsin] at sqv
    nlinarith only [hs,hh,Real.sin_sq_add_cos_sq t,sqv]
  have ht : 0 ≤ 1+Real.cos t := by linarith [Real.neg_one_le_cos t]
  have hprod : r*(1+Real.cos t) ≤ workingUpper*(1+Real.cos v) :=
    mul_le_mul (hr.2.trans hρ) (by linarith only [hct]) ht hU.le
  have hs : r*Real.sin t = workingUpper*a := by
    dsimp [a,r,t]
    rw [opposite_sine h f]
    field_simp [hU.ne']
  have hpos : 0 ≤ workingUpper*a := mul_nonneg hU.le ha.1
  have hbound := mul_le_mul_of_nonneg_right hprod hpos
  have own := triangle_own_radius h f
  change area f.val ≤ r^2*(Real.sin t*(1+Real.cos t)) at own
  change area f.val ≤ workingUpper^2*(Real.sin v*(1+Real.cos v))
  rw [hsin]
  calc
    _ ≤ r^2*(Real.sin t*(1+Real.cos t)) := own
    _ = (r*(1+Real.cos t))*(workingUpper*a) := by rw [←hs]; ring
    _ ≤ _ := hbound
    _ = _ := by ring

private theorem height_nondecreasing {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ Real.pi/3) : height x ≤ height y := by
  have hpm : Real.pi/3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hc := Real.antitoneOn_cos ⟨hx.trans hxy,hy.trans hpm⟩
    ⟨(by linarith [Real.pi_pos] : (0:ℝ) ≤ Real.pi/3),hpm⟩ hy
  rw [Real.cos_pi_div_three] at hc
  have hs : 0 ≤ Geometry.UnitDiskVoronoi.VoronoiStarArea.slope y := by
    unfold Geometry.UnitDiskVoronoi.VoronoiStarArea.slope
    nlinarith only [hc, mul_nonneg (sub_nonneg.mpr hc)
      (show 0 ≤ Real.cos y+1/2 by linarith only [hc])]
  have hh := supporting ⟨hx.trans hxy,hy⟩ ⟨hx,(hxy.trans hy).trans hpm⟩
  linarith only [hh,mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hxy)]

/-- Two original faces pay one full and one half equilateral deficit plus the
angle at the first face's apex. Their common side has identical physical length. -/
theorem common_chord_price {n : ℕ} {c : Fin n → Point} {ρ : ℝ}
    (h : NormalizedCover c ρ) (hρ : ρ ≤ workingUpper) {o p : Fin n}
    (outside : IncidentFace c o) (inside : IncidentFace c p)
    (he : oppositeLength inside = oppositeLength outside) :
    (4920:ℝ)/10000 ≤ (A-area outside.val/workingUpper^2) + faceAngle outside/2 +
      (A-area inside.val/workingUpper^2)/2 := by
  let x := faceAngle outside
  have hx : x ∈ Set.Icc (0:ℝ) Real.pi := angle_mem_Icc (ray₀ outside) (ray₁ outside)
  have hU := workingUpper_pos
  have hU2 : 0 < workingUpper^2 := sq_pos_of_pos hU
  have hsqr : ρ^2 ≤ workingUpper^2 := by nlinarith only [mul_self_le_mul_self h.covering.1 hρ]
  have hxpos : 0 ≤ height x := mul_nonneg (Real.sin_nonneg_of_mem_Icc hx) (by linarith [Real.neg_one_le_cos x])
  have houter : area outside.val/workingUpper^2 ≤ height x := (div_le_iff₀ hU2).2 <| by
    calc
      _ ≤ ρ^2 * height x := (area_at_site h outside).trans (one_triangle h outside)
      _ ≤ workingUpper^2 * height x := mul_le_mul_of_nonneg_right hsqr hxpos
      _ = _ := mul_comm _ _
  have hmax (f : VoronoiFace c) : area f/workingUpper^2 ≤ A := (div_le_iff₀ hU2).2 <| by
    calc
      _ ≤ ρ^2 * A := face_le_equilateral h f
      _ ≤ workingUpper^2 * A := mul_le_mul_of_nonneg_right hsqr area_bounds.1
      _ = _ := mul_comm _ _
  by_cases hshort : x ≤ Real.pi/3
  · let v := Real.arcsin (oppositeLength outside/(2*workingUpper))
    have hv0 : 0 ≤ v := Real.arcsin_nonneg.mpr (normalized_chord_mem h hU hρ outside).1
    have hv := edge_arcsin_le h hU hρ outside
    have hback := area_from_original_chord h hρ inside
    rw [he] at hback
    have hb : area inside.val/workingUpper^2 ≤ height v :=
      (div_le_iff₀ hU2).2 (by simpa only [mul_comm] using hback)
    have hfin := hb.trans (height_nondecreasing hv0 hv hshort)
    linarith only [paired_inner_price hx,houter,hfin]
  · have hfin := obtuse_sector_price (le_of_not_ge hshort)
      (sub_nonneg.mpr (hmax outside.val))
    linarith only [hfin,hmax inside.val]

/-- Original III/OII support supplies the same chord on each side with its
physical apex. No replacement or guessed triangulation is required. -/
theorem original_support_pair_price {n : ℕ} (D : RadialStrictVoronoiCover n workingUpper)
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D)) (i : Fin C.cycle.length) :
    let s := C.support i
    (4920:ℝ)/10000 ≤ (A-area s.outside/workingUpper^2) +
      corner (D.boundary.owner s.owner) s.outside/2 + (A-area s.inside/workingUpper^2)/2 := by
  let s := C.support i
  let a := C.cycle.vertex i
  let b := C.cycle.vertex (finRotate C.cycle.length i)
  let o := D.boundary.owner s.owner
  let p := s.innerThird
  have hO : o ∈ s.outside.val := by rw [s.outside_eq]; simp [o]
  have hP : p ∈ s.inside.val := by rw [s.inside_eq]; simp [p]
  let ext : IncidentFace D.center o := ⟨s.outside,hO⟩
  let intF : IncidentFace D.center p := ⟨s.inside,hP⟩
  have hab : a ≠ b := s.edge_ne
  have hi (k : Fin C.cycle.length) : C.cycle.vertex k ∉ D.boundaryOwners := C.vertex_is_interior k
  have ho : o ∈ D.boundaryOwners := (D.boundary.owner_range o).2 ⟨s.owner,rfl⟩
  have ha : a ≠ o := by
    intro he
    apply hi i
    change a ∈ D.boundaryOwners
    exact he.symm ▸ ho
  have hb : b ≠ o := by
    intro he
    apply hi (finRotate C.cycle.length i)
    change b ∈ D.boundaryOwners
    exact he.symm ▸ ho
  have hpa : a ≠ p := by
    intro e
    have hx := s.inner_side_positive
    change 0 < cross (vsub (D.center b) (D.center a)) (vsub (D.center p) (D.center a)) at hx
    rw [←e] at hx
    simp [vsub,cross] at hx
  have hpb : b ≠ p := by
    intro e
    have hx := s.inner_side_positive
    change 0 < cross (vsub (D.center b) (D.center a)) (vsub (D.center p) (D.center a)) at hx
    rw [←e] at hx
    unfold cross at hx
    nlinarith only [hx]
  have ex := opposite_sq_of_labels ext ha hb hab (by
    change s.outside.val = {o,a,b}
    rw [s.outside_eq]
    ext z
    simp [a,b,o,or_comm,or_assoc])
  have inn := opposite_sq_of_labels intF hpa hpb hab (by
    change s.inside.val = {p,a,b}
    rw [s.inside_eq]
    ext z
    simp [a,b,p,or_comm,or_left_comm])
  have he : oppositeLength intF = oppositeLength ext := by
    have hi₀ : 0 ≤ oppositeLength intF := length_nonneg _
    have he₀ : 0 ≤ oppositeLength ext := length_nonneg _
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (inn.trans ex.symm) with hh|hh
    · exact hh
    · linarith
  change (4920:ℝ)/10000 ≤ (A-area s.outside/workingUpper^2) +
    corner o s.outside/2 + (A-area s.inside/workingUpper^2)/2
  unfold corner
  rw [dite_eq_left hO]
  exact common_chord_price D.normalizedCover D.rho_lt.le ext intF he

end
end DiskCovering.N26.Lower.Minimality
