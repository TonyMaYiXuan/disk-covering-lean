module

public import DiskCovering.N26.Lower.Residual.StarGroupData

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.GroupCircle
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsmul vsub)
open Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Minimality Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.Basic.VectorAngle Geometry.Circle.HarmonicCircleMass DiskCovering.N26.Lower.Residual.Star.Envelope DiskCovering.N26.Lower.Residual.Star.Six DiskCovering.N26.Lower.Residual.ShellTurns DiskCovering.N26.Lower.Residual.Star.RepeatArc
open scoped Classical BigOperators
noncomputable section

variable {D : RadialStrictVoronoiCover 26 workingUpper} (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

def flag (o : Fin D.B) (i : Fin C.cycle.length) : Bool := decide (ownerLabel C i=o)
def guardSites (o : Fin D.B) : Finset (Fin D.m) :=
  (Finset.univ.filter (fun j => guarded (flag C o) j=true)).image C.cycle.vertex

theorem guard_mem (o : Fin D.B) (i : Fin C.cycle.length) :
    C.cycle.vertex i∈guardSites C o ↔ guarded (flag C o) i=true := by
  constructor
  · intro mem
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp mem
    rw [C.cycle.vertex_injective eq] at hj
    exact (Finset.mem_filter.mp hj).2
  · intro h
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

private theorem guard_distance (o : Fin D.B) {i : Fin D.m} (hi : i∈guardSites C o) :
    length (vsub (scaledSite D.center i) (scaledSite D.center (D.boundary.owner o)))≤2 := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  have mark := (Finset.mem_filter.mp hj).2
  have rod : sqDist (site C j) (D.center (D.boundary.owner o))≤(2*workingUpper)^2 := by
    rcases Bool.or_eq_true_iff.mp mark with first|last
    · exact marked_rods C j (of_decide_eq_true first) false
    · simpa only [shellSlot,ite_true,Equiv.apply_symm_apply] using
        marked_rods C ((finRotate _).symm j) (of_decide_eq_true last) true
  apply length_le_of_sq_le (by norm_num)
  change sqNorm (vsub (vsmul (1/workingUpper) (site C j))
      (vsmul (1/workingUpper) (D.center (D.boundary.owner o))))≤(2:ℝ)^2
  rw [scaled_diff]
  apply (div_le_iff₀ (sq_pos_of_pos workingUpper_pos)).2
  nlinarith only [rod]

def delta (z : Fin D.m) (o : Fin D.B) :=
  length (vsub (scaledSite D.center (D.boundary.owner o)) (scaledSite D.center z))

theorem owner_position {z : Fin D.m} (hz : deepSites D.center={z}) (o : Fin D.B) :
    |ownerRadius (D:=D) o-delta (D:=D) z o|≤length (scaledSite D.center z) ∧ 2<delta (D:=D) z o := by
  let O := scaledSite D.center (D.boundary.owner o)
  let X := scaledSite D.center z
  have h₁ := length_vsub_triangle O X (0,0)
  have h₂ := length_vsub_triangle O (0,0) X
  rw [length_vsub_zero,length_vsub_zero] at h₁
  rw [length_vsub_zero,length_zero_vsub] at h₂
  have cone : |length O-length (vsub O X)|≤length X := abs_le.mpr ⟨by linarith,by linarith⟩
  have orad : 326/100≤length O := (original_owner_range (D:=D) o).1
  have xrad : length X≤74/100 := (deep_radius D le_rfl hz).trans (by norm_num [workingUpper])
  exact ⟨cone,by change 2<length (vsub O X); linarith only [h₁,orad,xrad]⟩

def original {z : Fin D.m} (hz : deepSites D.center={z}) (o : Fin D.B) (i : Fin C.cycle.length)
    (d : Bool) : Source :=
  { toAssociation := originalAssociation C hz i d
    repeated := flag C o i
    guarded := guarded (flag C o) (shellSlot C i d)
    delta := delta (D:=D) z (ownerLabel C i)
    projectedOwner := (owner_position hz (ownerLabel C i)).1
    separation := (owner_position hz (ownerLabel C i)).2 }

def Price.wide (r : Price) (z : Fin D.m) (o : Fin D.B) :=
  wideMass (r.base.β:ℝ) (r.base.γ:ℝ) (ownerRadius (D:=D) o) (delta (D:=D) z o) (sqNorm (scaledSite D.center z))

def Price.outside (r : Price) (z : Fin D.m) (o : Fin D.B) (i : Fin C.cycle.length) : ℝ :=
  if guarded (flag C o) i then 0 else r.base.mass (D:=D) z (C.cycle.vertex i)

theorem true_group (r : Price) (good : r.good) {z : Fin D.m} (hz : deepSites D.center={z})
    (near : neighbors D.center z⊆Finset.univ.image C.cycle.vertex)
    (hx : length (scaledSite D.center z)∈Set.Icc (r.base.lo:ℝ) (r.base.hi:ℝ)) (o : Fin D.B) :
    Real.pi≤r.wide (D:=D) z o+∑ i,r.outside C z o i := by
  let S := Finset.univ.image C.cycle.vertex
  let G := guardSites C o
  let T := neighbors D.center z \ G
  let originalMass := fun i => capMass (r.base.β:ℝ) (r.base.γ:ℝ) (length (scaledSite D.center i))
    (length (vsub (scaledSite D.center i) (scaledSite D.center z))) (sqNorm (scaledSite D.center z))
  let f := fun i => if i∈T then originalMass i else 0
  have collapse : (∑ i∈S,f i)=∑ i∈T,originalMass i := by
    calc
      _=∑ i∈T,f i := (Finset.sum_subset (show T⊆S from (Finset.sdiff_subset).trans near)
        (fun i _ h => ite_eq_right h)).symm
      _=_ := Finset.sum_congr rfl (fun i hi => ite_eq_left hi)
  rw [Finset.sum_image C.cycle.vertex_injective.injOn] at collapse
  have same (i : Fin C.cycle.length) : f (C.cycle.vertex i)=r.outside C z o i := by
    by_cases mark : guarded (flag C o) i=true
    · have bound := (guard_mem C o i).2 mark
      simp [f,T,G,Price.outside,mark,bound]
    · have out := (guard_mem C o i).not.mpr mark
      by_cases inside : C.cycle.vertex i∈neighbors D.center z <;>
        simp [f,T,G,Price.outside,mark,out,Six.Row.mass,inside,originalMass]
  simp_rw [same] at collapse
  rw [collapse]
  have zin : z∈deepSites D.center := by rw [hz]; simp
  have gp : (0:ℝ)<r.base.γ := by exact_mod_cast good.1.2.2.2.1
  have sq : sqNorm (scaledSite D.center z)≤(r.base.hi:ℝ)^2 := by
    rw [←length_sq]; nlinarith only [mul_self_le_mul_self (length_nonneg _) hx.2]
  have pad : (0:ℝ)≤1-(r.base.γ:ℝ)*(r.base.hi:ℝ)^2-(r.base.β:ℝ)^2/(8*(r.base.γ:ℝ)) := by
    exact_mod_cast good.1.2.2.2.2.2.2.2
  let x := minimumPoint (r.base.β:ℝ) (r.base.γ:ℝ) (r.base.hi:ℝ)
  have ds : 0≤densityMinimum (r.base.β:ℝ) (r.base.γ:ℝ) (r.base.hi:ℝ) := by
    have alg : 2*(r.base.γ:ℝ)*(x+(r.base.β:ℝ)/(4*(r.base.γ:ℝ)))^2=
        2*(r.base.γ:ℝ)*x^2+(r.base.β:ℝ)*x+(r.base.β:ℝ)^2/(8*(r.base.γ:ℝ)) := by
      field_simp [gp.ne']; ring
    have non := mul_nonneg (mul_nonneg (by norm_num : 0≤(2:ℝ)) gp.le) (sq_nonneg (x+(r.base.β:ℝ)/(4*(r.base.γ:ℝ))))
    change 0≤1-_*_+(r.base.β:ℝ)*x+2*(r.base.γ:ℝ)*x^2
    linarith only [non,pad,alg]
  exact group_budget D le_rfl (mem_interiorSites.mp (Finset.mem_sdiff.mp zin).1)
    G (scaledSite D.center (D.boundary.owner o)) (owner_position hz o).2 (fun _ hi => guard_distance C o hi)
    gp ((length_nonneg _).trans hx.2) sq ds

end
end DiskCovering.N26.Lower.Residual.Star.GroupCircle
