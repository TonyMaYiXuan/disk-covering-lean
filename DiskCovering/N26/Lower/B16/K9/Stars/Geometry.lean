module

public import DiskCovering.N26.Lower.B16.Caps.Incidence
public import DiskCovering.N26.Lower.Residual.StarNeighborCircle
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Stars.Residual.B16NineStars
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq sqDist_eq vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Classification Classification.ActualCentral Classification.Uniform DiskCovering.N26.Lower.Candidate DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Ring.Residual.B16Ring Uniform.Residual.B16Uniform Uniform.Residual.B16Uniform.Census
open DiskCovering.N26.Lower.Residual.Star DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNeighborCircle DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance Caps.Residual.B16Caps.Fans
open scoped Classical BigOperators
noncomputable section

/-- Circumference of the original translated circle covered by all neighbors.
The half angle of a neighbor is computed from its own center, measured from z. -/
theorem full_turn {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper)
    {z : Fin D.m} (hz : z∉unitBoundaryCells D.center) :
    Real.pi≤∑ i∈neighbors D.center z,
      Real.arccos (length (vsub (scaledSite D.center i) (scaledSite D.center z))/2) := by
  let S := scaledSite D.center
  let X := S z
  let v := fun i => vsub (S i) X
  let p := fun i => DiskCovering.Geometry.CentralPatch.DiskRayCone.phase (v i)
  let a := fun i => Real.arccos (length (v i)/2)
  have hp (i : Fin D.m) : p i∈Set.Icc (0:ℝ) (2*Real.pi) :=
    ⟨(DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_mem _).1,(DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_mem _).2.le⟩
  have hs (i : Fin D.m) (hi : i∈neighbors D.center z) : 0<length (v i) ∧ length (v i)≤2 :=
    neighbor_distance D cap hi
  have rep (i : Fin D.m) (hi : i∈neighbors D.center z) :
      v i=polarPoint (length (v i)) (p i) := DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_rep _ (hs i hi).1
  have cov := DiskCovering.Geometry.Circle.WeightedCircularCaps.total_le_sum_caps (neighbors D.center z) p a
    (fun t : ℝ => t) (period:=2*Real.pi) (total:=2*Real.pi)
    (by positivity) (fun _ _ h => h) (fun _ => rfl)
    (fun i _ => hp i) (fun i _ => ⟨Real.arccos_nonneg _,by
      have := Real.arccos_le_pi (length (v i)/2)
      dsimp [a]; linarith⟩) (by
      intro θ ht0 ht1
      obtain ⟨i,hi,hd⟩ := neighbor_direction D cap hz θ
      obtain ⟨k,hk⟩ := periodic_arccos ⟨ht0.le,ht1.le⟩ (hp i)
      refine ⟨i,hi,k,hk.trans_le (Real.antitone_arccos ?_)⟩
      change sqDist (unitPoint θ) (v i)≤1 at hd
      rw [sqDist_eq,unitPoint_sqNorm,←length_sq,rep i hi] at hd
      rw [show unitPoint θ=polarPoint 1 θ from rfl,dot_polarPoint] at hd
      have vL := length_nonneg (v i)
      have hl : length (polarPoint (length (v i)) (p i))=length (v i) := by
        simp [length,sqNorm_polarPoint]
      rw [hl,show p i-θ= -(θ-p i) by ring,Real.cos_neg] at hd
      apply le_of_not_gt
      intro bad
      have fail := mul_lt_mul_of_pos_left bad (hs i hi).1
      nlinarith only [hd,fail])
  have cancel : (∑ j∈neighbors D.center z, (p j+a j-(p j-a j))) =
      2*∑ j∈neighbors D.center z, a j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change 2*Real.pi≤∑ j∈neighbors D.center z,(p j+a j-(p j-a j)) at cov
  rw [cancel] at cov
  change Real.pi≤∑ j∈neighbors D.center z, a j
  linarith only [cov]

def scaledGap {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : Ring.Residual.B16Ring.Metric.Faces}
    (T : RealizationOf D fs) (i j : Center) : ℝ :=
  length (vsub (scaledSite D.center (T.label j)) (scaledSite D.center (T.label i)))

/-- The footprint is zero precisely by convention on omitted edges.
Retained edges use the angle of the corresponding pair of actual centers. -/
def angle {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : Ring.Residual.B16Ring.Metric.Faces}
    (T : RealizationOf D fs) (i j : Center) : ℝ :=
  if j∈adjacentLabels fs i then Real.arccos (scaledGap T i j/2)/Real.pi else 0

theorem angle_box {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : Ring.Residual.B16Ring.Metric.Faces}
    (T : RealizationOf D fs) (i j : Center) : angle T i j∈Set.Icc (0:ℝ) (1/2) := by
  by_cases h : j∈adjacentLabels fs i
  · rw [angle,ite_eq_left h]
    exact ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
      (div_le_iff₀ Real.pi_pos).mpr (by
        have e : 0≤scaledGap T i j := length_nonneg _
        linarith only [Real.arccos_le_pi_div_two.mpr (by linarith only [e] :
          0≤scaledGap T i j/2)])⟩
  · simp [angle,h]

/-- All ten interior sums are taken in one original 26-site realization.
The degree calculation alone would lose these individual distances. -/
theorem all_stars {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Frame D.center D.rho D.boundary) (hm : D.m=26) (hb : D.B=16)
    (full : originalBlock A.root=interiorSites D.center) (cap : R≤workingUpper)
    {fs : Ring.Residual.B16Ring.Metric.Faces} (T : RealizationOf D fs)
    (inj : Function.Injective (T.label ∘ centerLabel))
    (onto : Finset.univ.image (T.label ∘ centerLabel)=originalBlock A.root)
    (count : fs.toFinset.card=34) (shapes : ∀t∈fs,t.card=3) (v : Label) :
    1≤∑ j : Center, angle T (centerLabel v) j := by
  let i := centerLabel v
  have links := full_links D A hm hb full T inj onto count shapes
  have deep : T.label i ∈ interiorSites D.center := by
    rw [←full,←onto]
    exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩
  have turn := full_turn D cap (mem_interiorSites.mp deep)
  rw [←links.2.2 v,Finset.sum_image (fun _ _ _ _ h => links.1 h)] at turn
  change 1≤∑ j : Center, if j∈adjacentLabels fs i then
      Real.arccos (scaledGap T i j/2)/Real.pi else 0
  rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,←Finset.sum_div]
  apply (le_div_iff₀ Real.pi_pos).mpr
  simpa only [one_mul,scaledGap,i] using turn

theorem tangent_cos {x q : ℝ} (hx : x∈Set.Icc (0:ℝ) (Real.pi/2))
    (hq : q∈Set.Icc (0:ℝ) (Real.pi/2)) :
    Real.cos x+Real.sin q*(x-q)≤Real.cos q := by
  let S := Set.Icc (-(Real.pi/2)) (Real.pi/2)
  have xm : x∈S := ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩
  have qm : q∈S := ⟨by linarith [hq.1,Real.pi_pos],hq.2⟩
  have conc := strictConcaveOn_cos_Icc.concaveOn
  rcases lt_trichotomy x q with le|eq|gt
  · have sec := conc.le_slope_of_hasDerivAt xm qm le (Real.hasDerivAt_cos q)
    rw [slope_def_field] at sec
    have mul := (le_div_iff₀ (sub_pos.mpr le)).mp sec
    linarith only [mul]
  · simp [eq]
  · have sec := conc.slope_le_of_hasDerivAt qm xm gt (Real.hasDerivAt_cos q)
    rw [slope_def_field] at sec
    have mul := (div_le_iff₀ (sub_pos.mpr gt)).mp sec
    linarith only [mul]

theorem active_edge {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper)
    {fs : Ring.Residual.B16Ring.Metric.Faces} (T : RealizationOf D fs) (inj : Function.Injective T.label)
    {i j : Center} (active : j∈adjacentLabels fs i) {q : ℝ} (hq : q∈Set.Icc (0:ℝ) (1/2)) :
    length (vsub (D.center (T.label j)) (D.center (T.label i))) +
       (2*workingUpper*Real.pi*Real.sin (Real.pi*q))*angle T i j ≤
       2*workingUpper*Real.cos (Real.pi*q)+(2*workingUpper*Real.pi*Real.sin (Real.pi*q))*q := by
  obtain ⟨hn,ht⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp active).2
  obtain ⟨face,mem,both⟩ := List.any_eq_true.mp ht
  have h := of_decide_eq_true both
  obtain ⟨f,inc⟩ := T.faces face mem
  have adj : T.label j∈neighbors D.center (T.label i) :=
    mem_neighbors.mpr ⟨fun e => of_decide_eq_true hn (inj e),f.witness,
      f.witness_mem D.normalizedCover.no_three_collinear _ (inc _ h.1),
      f.witness_mem D.normalizedCover.no_three_collinear _ (inc _ h.2)⟩
  have bound : 0<scaledGap T i j ∧ scaledGap T i j≤2 := neighbor_distance D cap adj
  let g := scaledGap T i j
  let a := Real.arccos (g/2)
  let z := length (vsub (D.center (T.label j)) (D.center (T.label i)))
  have orig : z^2=sqDist (D.center (T.label j)) (D.center (T.label i)) := length_sq _
  have scaled : g^2=sqDist (D.center (T.label j)) (D.center (T.label i))/workingUpper^2 := by
    dsimp [g,scaledGap]
    rw [length_sq]
    exact scaled_diff _ _
  have eq : z=g*workingUpper := by
    have e := (eq_div_iff (sq_pos_of_pos workingUpper_pos).ne').mp scaled
    have pp : 0≤g*workingUpper := mul_nonneg bound.1.le workingUpper_pos.le
    have sq : z^2=(g*workingUpper)^2 := by rw [mul_pow,e,orig]
    exact (sq_eq_sq₀ (length_nonneg _) pp).mp sq
  have ap : 0≤a := Real.arccos_nonneg _
  have ah : a≤Real.pi/2 := Real.arccos_le_pi_div_two.mpr (by linarith only [bound.1])
  have aq : Real.pi*q∈Set.Icc (0:ℝ) (Real.pi/2) :=
    ⟨mul_nonneg Real.pi_pos.le hq.1,by
       have h := mul_le_mul_of_nonneg_left hq.2 Real.pi_pos.le
       linarith only [h]⟩
  have lin := tangent_cos ⟨ap,ah⟩ aq
  have cs : Real.cos a=g/2 := Real.cos_arccos (by linarith only [bound.1]) (by linarith only [bound.2])
  rw [cs] at lin
  have scaledLin := mul_le_mul_of_nonneg_left lin (mul_nonneg (by norm_num : (0:ℝ)≤2) workingUpper_pos.le)
  change z + _*angle T i j ≤ _
  rw [eq,angle,ite_eq_left active]
  change g*workingUpper+(2*workingUpper*Real.pi*Real.sin (Real.pi*q))*(a/Real.pi)≤_
  rw [show (2*workingUpper*Real.pi*Real.sin (Real.pi*q))*(a/Real.pi)=
       2*workingUpper*Real.sin (Real.pi*q)*a by field_simp [Real.pi_ne_zero]]
  calc
    _ = 2*workingUpper*(g/2+Real.sin (Real.pi*q)*(a-Real.pi*q))+
        2*workingUpper*Real.pi*Real.sin (Real.pi*q)*q := by ring
    _ ≤ _ := add_le_add scaledLin le_rfl

end
end DiskCovering.N26.Lower.B16.K9.Stars.Residual.B16NineStars
