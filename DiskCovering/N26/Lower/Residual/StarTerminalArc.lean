module

public import DiskCovering.N26.Lower.Residual.StarSevenRepeat

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.Terminal
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.Basic (dot length length_sq sqDist_eq sqNorm)
open Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)

open DiskCovering.N26.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Geometry.Basic.VectorAngle DiskCovering.N26.Lower.Residual.ShellTurns DiskCovering.N26.Lower.Residual.Star.Envelope Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement Energy.Analytic.RadialEndpointCapacity DiskCovering.N26.Lower.Residual.Star.RepeatArc
open scoped Classical BigOperators
noncomputable section

def aperture (o t : ℝ) := Real.arccos ((o^2+t^2-4)/(2*o*t))

theorem aperture_sound {O P : Point} (op : 0<length O) (pp : 0<length P)
    (rod : sqDist P O≤(2*workingUpper)^2) :
    angle O P≤aperture (length O/workingUpper) (length P/workingUpper) := by
  have ur := workingUpper_pos
  have numerator : length O^2+length P^2-(2*workingUpper)^2≤2*dot O P := by
    rw [sqDist_swap,sqDist_eq] at rod
    rw [←length_sq,←length_sq] at rod
    linarith only [rod]
  unfold angle aperture
  apply Real.antitone_arccos
  have eq : ((length O/workingUpper)^2+(length P/workingUpper)^2-4)/
      (2*(length O/workingUpper)*(length P/workingUpper))=
      (length O^2+length P^2-(2*workingUpper)^2)/(2*(length O*length P)) := by
    field_simp [op.ne',pp.ne',ur.ne']; ring
  rw [eq]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_le_mul_of_nonneg_right numerator (mul_nonneg op.le pp.le)]

variable {D : RadialStrictVoronoiCover 26 workingUpper} (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

def term (o : Fin D.B) (j : Fin C.cycle.length) :=
  aperture (ownerRadius (D:=D) o) (shellRadius C j)

private theorem endcap (o : Fin D.B) (i : Fin C.cycle.length) (h : ownerLabel C i=o)
    (d : Bool) : |signedIncrement (D.center (D.boundary.owner o)) (site C (shellSlot C i d))|≤
      term C o (shellSlot C i d) := by
  let O := D.center (D.boundary.owner o)
  have orad := (original_owner_range (D:=D) o).1
  change 326/100≤length (scaledSite D.center (D.boundary.owner o)) at orad
  rw [scaled_length] at orad
  have pos : 0<length O := by
    have h0 := (le_div_iff₀ workingUpper_pos).mp orad
    linarith only [h0,workingUpper_pos]
  rw [abs_signedIncrement pos (shell_positive C _)]
  have physical := aperture_sound pos (shell_positive C _) (marked_rods C i h d)
  simpa only [term,ownerRadius,shellRadius,scaled_length,DiskCovering.N26.Lower.Residual.ShellTurns.site] using physical

/-- Two physically consecutive edges charged to their common owner telescope
through the middle shell point. Each exposed end pays its own radial angular
footprint; the middle angle cancels exactly in the signed winding. -/
theorem terminal_winding (o : Fin D.B) (i : Fin C.cycle.length)
    (different : (finRotate _).symm i≠i)
    (left : ownerLabel C ((finRotate _).symm i)=o) (right : ownerLabel C i=o) :
    2*Real.pi≤term C o ((finRotate _).symm i)+term C o (finRotate _ i)+
      ∑ j,if j=(finRotate _).symm i ∨ j=i then 0 else endpointTotal C j := by
  let r := finRotate C.cycle.length
  let v := site C
  let p := r.symm i
  let next := r i
  let O := D.center (D.boundary.owner o)
  let delta := fun j => signedIncrement (v j) (v (r j))
  have back : r p=i := r.apply_symm_apply i
  have low := (original_owner_range (D:=D) o).1
  change 326/100≤length (scaledSite D.center (D.boundary.owner o)) at low
  rw [scaled_length] at low
  have lb := (le_div_iff₀ workingUpper_pos).mp low
  have far : 2*workingUpper<length O := by
    change 2*workingUpper<length (D.center (D.boundary.owner o))
    exact (mul_lt_mul_of_pos_right (by norm_num : (2:ℝ)<326/100) workingUpper_pos).trans_le lb
  have rad : (2*workingUpper)^2<sqNorm O := by
    rw [←length_sq]; nlinarith only [mul_self_lt_mul_self (by positivity : 0≤2*workingUpper) far]
  have l := signedIncrement_common_disk rad (marked_rods C p left false) (marked_rods C p left true)
  have h := signedIncrement_common_disk rad (marked_rods C i right false) (marked_rods C i right true)
  change delta p=signedIncrement O (v (r p))-signedIncrement O (v p) at l
  change delta i=signedIncrement O (v next)-signedIncrement O (v i) at h
  rw [back] at l
  have al := endcap C o p left false
  have ar := endcap C o i right true
  change |signedIncrement O (v p)|≤term C o p at al
  change |signedIncrement O (v next)|≤term C o next at ar
  have pair : delta p+delta i≤term C o p+term C o next := by
    linarith only [l,h,neg_abs_le (signedIncrement O (v p)),le_abs_self (signedIncrement O (v next)),al,ar]
  have wind := mul_le_mul_of_nonneg_right (DiskCovering.N26.Lower.Residual.ShellTurns.winding C) (by positivity : 0≤2*Real.pi)
  rw [one_mul,Finset.sum_mul] at wind
  simp_rw [←physical_delta C] at wind
  change 2*Real.pi≤∑ j,delta j at wind
  let U := (Finset.univ : Finset (Fin C.cycle.length)) \ {p,i}
  have sub : ({p,i}:Finset _)⊆Finset.univ := Finset.subset_univ _
  have decomp : (∑ j∈U,delta j)+(delta p+delta i)=∑ j,delta j := by
    have ne : p≠i := different
    have missing : p∉({i}:Finset _) := fun h => ne (Finset.mem_singleton.mp h)
    simpa only [U,Finset.sum_insert missing,Finset.sum_singleton] using
      (Finset.sum_sdiff (f:=delta) sub)
  have rest := Finset.sum_le_sum (s:=U) (fun j _ => (le_abs_self (delta j)).trans (endpoint_bound C j))
  have q : (∑ j,if j=p ∨ j=i then 0 else endpointTotal C j)=∑ j∈U,endpointTotal C j := by
    rw [show U=Finset.univ.filter (fun j => ¬(j=p ∨ j=i)) by ext; simp [U],Finset.sum_filter]
    simp only [ite_not]
  change _≤term C o p+term C o next+_
  rw [q]
  linarith only [wind,pair,rest,decomp]

end
end DiskCovering.N26.Lower.Residual.Star.Terminal
