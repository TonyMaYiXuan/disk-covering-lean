module

public import DiskCovering.N26.Lower.B15.Core.Catalog
public import DiskCovering.N26.Lower.Minimality.MacroDomain
public import DiskCovering.N26.Lower.B15.Macro.Angles
meta import DiskCovering.N26.Lower.B15.Core.Catalog
meta import DiskCovering.N26.Lower.Minimality.MacroDomain

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Core.Residual.B15Core.OwnerWindow
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross dot length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open Macro.Residual.B15Macro Macro.Residual.B15Macro.Angles DiskCovering.N26.Lower.Candidate DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.BoundaryPathSpan DiskCovering.N26.Lower.Minimality DiskCovering.N26.Lower.Classification
open Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.Radial.RadialNormalization
open scoped Classical BigOperators
noncomputable section

def stepFive (a : Pin) : Pin := ⟨(a.val+5)%15,by omega⟩
def short (s : Finset Pin) := ∃ a : Pin,∀ j∈s,(relative a j).val<6

private theorem combinatorial : ∀ s : Finset Pin,
    (∀ a∈s,∀ b∈s,cyclicSpan a b≤5) →
    (∀ a∈s,stepFive a∈s → stepFive (stepFive a)∉s) → short s := by
  unfold short
  native_decide

private theorem three_steps : ∀ a : Pin, (relative a (stepFive a)).val=5 ∧
    stepFive (stepFive (stepFive a))=a := by native_decide

private theorem cross_five {θ : Pin → ℝ} (h : PhysicalGaps θ) (i : Pin) :
    0<cross (unitAt (θ i)) (unitAt (θ (stepFive i))) := by
  let j := stepFive i
  have H := physical_cut h i j
  have rel : relative i j=⟨5,by decide⟩ := Fin.ext (three_steps i).1
  have lo : (0:ℝ)<((arc (relative i j)).lo:ℝ) := by rw [rel]; norm_num [arc,Candidate.Response.cap]
  have hi : ((arc (relative i j)).hi:ℝ)<1/2 := by rw [rel]; norm_num [arc,Candidate.Response.cap]
  have low := lo.trans_le H.1.1
  have high := H.1.2.trans_lt hi
  have argLo : 0<2*Real.pi*turnBetween θ i j := by positivity
  have argHi : 2*Real.pi*turnBetween θ i j<Real.pi := by
    nlinarith only [mul_pos Real.pi_pos (sub_pos.mpr high)]
  have pos := Real.sin_pos_of_pos_of_lt_pi argLo argHi
  rw [←H.2.2] at pos
  simpa [unitAt,cross,Real.sin_sub,mul_comm,mul_left_comm] using pos

private theorem dot_near {x p : Point} (unit : sqNorm p=1) (near : length (vsub x p)<1) : 0<dot x p := by
  have n := length_nonneg (vsub x p)
  have square := length_sq (vsub x p)
  have dist : sqNorm (vsub x p)=sqNorm x+sqNorm p-2*dot x p := by
    dsimp [sqNorm,vsub,dot]; ring
  rw [dist,unit] at square
  have xx : 0≤sqNorm x := by unfold sqNorm; positivity
  nlinarith only [square,xx,mul_pos (sub_pos.mpr near) (by linarith only [n] : 0<1+length (vsub x p))]

private theorem no_three {x a b c : Point} (ha : 0<dot x a) (hb : 0<dot x b) (hc : 0<dot x c)
    (ab : 0<cross a b) (bc : 0<cross b c) (ca : 0<cross c a) : False := by
  have cancel : cross b c*dot x a+cross c a*dot x b+cross a b*dot x c=0 := by
    dsimp [cross,dot]; ring
  linarith only [cancel,mul_pos bc ha,mul_pos ca hb,mul_pos ab hc]

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (hb : D.B=15)
def arcMap := finCongr hb.symm
def seen (f : D.Face) := Finset.univ.filter fun a : Pin =>
  ∃ v∈f.val, VoronoiAdjacent D.center (D.boundary.owner (arcMap D hb a)) v

private theorem cap_point (f : D.Face) {a : Pin} (hit : a∈seen D hb f) (cap : R≤workingUpper) :
    0<dot (D.witness f) (D.boundary.switch (arcMap D hb a)) := by
  let i := arcMap D hb a
  obtain ⟨v,hv,adj⟩ := (Finset.mem_filter.mp hit).2
  obtain ⟨p,po,pv⟩ := adj.2
  let q := D.boundary.switch i
  let o := D.center (D.boundary.owner i)
  let z := D.center v
  have wz := D.witness_rod_length f hv
  have zo : length (vsub z o)≤2*D.rho :=
    edgeLength_le_of_common_disk D.radius_nonneg (cell_distance_le D.covering pv) (cell_distance_le D.covering po)
  have oq : length (vsub o q)≤D.rho := by
    have hit := cell_distance_le D.covering (D.boundary.switch_cells i).1
    apply length_le_of_sq_le D.radius_nonneg
    change sqDist o q≤_
    rw [show sqDist o q=sqDist q o by unfold sqDist; ring]
    exact hit
  have t₁ := length_vsub_triangle (D.witness f) z o
  have t₂ := length_vsub_triangle (D.witness f) o q
  have room : 4*workingUpper<1 := by norm_num [workingUpper]
  apply dot_near (D.boundary.switch_unit i)
  linarith only [t₁,t₂,wz,zo,oq,D.rho_lt.trans_le cap,room]

private theorem same_span (i j : Pin) : cyclicSpan (arcMap D hb i) (arcMap D hb j)=cyclicSpan i j := by
  simp only [cyclicSpan,arcMap,finCongr_apply,Fin.val_cast,hb]

/-- The union of boundary neighbours of all three vertices of a real face
is contained in one interval of six consecutive physical owners. -/
theorem physical (f : D.Face) (cap : R≤workingUpper) : short (seen D hb f) := by
  apply combinatorial
  · intro a ha b hb'
    obtain ⟨x,hx,ax⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨y,hy,by'⟩ := (Finset.mem_filter.mp hb').2
    rw [←same_span D hb]
    by_cases eq : x=y
    · subst y
      exact (Minimality.LocalStars.span_two_fifteen D cap hb ax by'.symm).trans (by decide)
    · have adj := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge D.normalizedCover f eq hx hy
      exact Minimality.MacroDomain.three D hb cap ax adj by'.symm
  · intro a aS bS cS
    let b := stepFive a
    let c := stepFive b
    obtain ⟨θ,gap,points⟩ := ordered_switches (arcMap D hb)
      (fun i => (DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate hb.symm i).trans ((DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary) _).symm) cap
    let p := fun i => D.boundary.switch (arcMap D hb i)
    have turn (i : Pin) : 0<cross (p i) (p (stepFive i)) := by
      simpa only [p,points] using cross_five gap i
    have close : stepFive c=a := (three_steps a).2
    have last : 0<cross (p c) (p a) := by simpa only [close] using turn c
    exact no_three (cap_point D hb f aS cap) (cap_point D hb f bS cap) (cap_point D hb f cS cap)
      (turn a) (turn b) last

end
end DiskCovering.N26.Lower.B15.Core.Residual.B15Core.OwnerWindow
