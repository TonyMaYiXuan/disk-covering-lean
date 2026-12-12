module

public import DiskCovering.N30.Lower.B18.K10.Separator.Sides
public import DiskCovering.N30.Lower.Classification.ThreeEdge.Price
public import DiskCovering.N30.Lower.Classification.B17Profile.Switch.Physical
public import DiskCovering.N30.Lower.B16.Individual.AreaCap

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorPhase
open Root (upperRadius)
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile
open Classification.ShortCaps
open Classification.ShortSeparator (path point)
open DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking
open scoped BigOperators Classical
noncomputable section

variable {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)
local notation "U" => upperRadius

theorem gap (hU : D.rho<U) (i : Fin D.B) (j : Nat) :
    0≤DiskCovering.Geometry.Basic.SignedAngle.value (point D i j) (point D i (j+1)) ∧
      DiskCovering.Geometry.Basic.SignedAngle.value (point D i j) (point D i (j+1))≤11/25:=by
  obtain ⟨H⟩:=Classification.B17Profile.Switch.SeventeenProfile.physical D (path D i j) hU
  simp only [point,path_step]
  exact ⟨H.g_range.1,(le_abs_self _).trans (switch_angle_budget_sharp D hU _).1⟩

theorem extremes (hU : D.rho<U) (i : Fin D.B) (m : Nat) (one : 0<m) :
    let d:=arcTurn D i 0 m
    let h:=Real.sqrt (length (point D i 0)*length (point D i m))
    h^2+1-U^2≤2*h*Real.cos (max 0 (d/2-(m-1:Nat)*(11/50))) :=by
  let g:=fun j:Nat=>DiskCovering.Geometry.Basic.SignedAngle.value (point D i j) (point D i (j+1))
  let d:=∑j∈Finset.range m,g j
  have eq:arcTurn D i 0 m=d:=by simp only [arcTurn,zero_add,d,g]
  have pos:0≤d:=Finset.sum_nonneg (fun j _=>(gap D hU i j).1)
  change _≤_*Real.cos (max 0 (arcTurn D i 0 m/2-_))
  rw [eq]
  by_cases single:m=1
  · subst m
    simp only [Nat.sub_self,Nat.cast_zero,zero_mul,sub_zero,max_eq_right (div_nonneg pos zero_le_two)]
    simpa only [d,g,Finset.sum_range_one,point,path_step,Function.iterate_zero_apply] using
      (switch_angle_budget_sharp D hU (path D i 0)).2.2.2.1
  obtain ⟨t,rfl⟩:∃t,m=t+2:=⟨m-2,by omega⟩
  obtain ⟨α,β,first,ha,_,a0,b0,a1,_⟩:=Classification.ShortCaps.chart D i 0 hU
  obtain ⟨γ,δ,last,_,hb,c0,d0,_,d1⟩:=Classification.ShortCaps.chart D i (t+1) hU
  have mean:=mean_radius_budget ha hb (a0.trans (by norm_num)) (d0.trans (by norm_num)) a1 d1
  have inner:=Finset.sum_le_sum (s:=Finset.range t) (fun j _=>(gap D hU i (j+1)).2)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at inner
  change g 0=β-α at first
  change g (t+1)=δ-γ at last
  change (∑j∈Finset.range t,g (j+1))≤_ at inner
  have total:d=g (t+1)+(∑j∈Finset.range t,g (j+1))+g 0:=by
    dsimp only [d];rw [Finset.sum_range_succ g (t+1),Finset.sum_range_succ' g t];ring
  have rest:d≤δ-α+((t:ℝ)+1)*(11/25):=by
    linarith only [total,first,last,inner,(abs_le.mp b0).2,(abs_le.mp c0).1]
  have le:max 0 (d/2-((t:ℝ)+1)*(11/50))≤|(δ-α)/2|:=max_le (abs_nonneg _)
    (by linarith only [rest,le_abs_self ((δ-α)/2)])
  have hi:|(δ-α)/2|≤Real.pi:=by
    apply abs_le.mpr;constructor <;> linarith only [(abs_le.mp a0).1,(abs_le.mp a0).2,(abs_le.mp d0).1,(abs_le.mp d0).2,Real.pi_gt_three]
  have cs:=Real.cos_le_cos_of_nonneg_of_le_pi (le_max_left 0 _) hi le
  rw [Real.cos_abs] at cs
  have final:=mean.trans (mul_le_mul_of_nonneg_left cs (by positivity))
  simpa only [Nat.add_succ_sub_one,Nat.cast_add,Nat.cast_one] using final

/-- The trigonometric endpoint products and chord all use the same lifted
owner walk. This remains valid at a semicircle, without a branch convention. -/
theorem endpoints (hU : D.rho<U) (i : Fin D.B) (m : Nat) :
    let a:=point D i 0
    let b:=point D i m
    let d:=arcTurn D i 0 m
    cross a b=length a*length b*Real.sin d ∧
      4*(length a*length b)*Real.sin (d/2)^2≤sqDist a b:=by
  let p:=point D i
  let L:=DiskCovering.Geometry.Basic.PrincipalAngleLift.actual p (n:=m) (fun j _=>(Classification.ShortCaps.chart D i j hU).choose_spec.choose_spec.2.1)
  let A:=length (p 0)
  let B:=length (p m)
  let d:=arcTurn D i 0 m
  have dif:2*Real.pi*L.angle m-2*Real.pi*L.angle 0=d:=by
    have total:=L.total
    unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» DiskCovering.Geometry.Basic.SignedAngle.turn at total
    rw [←Finset.sum_div] at total
    have eq:=(eq_div_iff (by positivity : 2*Real.pi≠0)).mp total
    dsimp only [d,arcTurn,p] at *
    simp only [Nat.zero_add] at *
    linarith only [eq]
  have raw:cross (p 0) (p m)=A*B*Real.sin (2*Real.pi*L.angle m-2*Real.pi*L.angle 0):=
    (congrArg₂ cross (L.polar 0 (by omega)) (L.polar m le_rfl)).trans (cross_polar _ _ _ _)
  have chord:=sqDist_polar_halfangle (L.polar 0 (by omega)) (L.polar m le_rfl)
    (eta:=d) (by rw [dif])
  rw [dif] at raw
  have x:=mul_nonneg (sq_nonneg (A-B)) (sq_nonneg (Real.sin (d/2)))
  have y:=mul_nonneg (sq_nonneg (A-B)) (sq_nonneg (Real.cos (d/2)))
  change cross (p 0) (p m)=A*B*Real.sin d ∧ 4*(A*B)*Real.sin (d/2)^2≤sqDist (p 0) (p m)
  change sqDist (p 0) (p m)=(A+B)^2*Real.sin (d/2)^2+(A-B)^2*Real.cos (d/2)^2 at chord
  exact ⟨raw,by nlinarith only [chord,x,y]⟩

theorem affine (hU : D.rho<U) (i : Fin D.B) (start k : Nat) (s b : ℚ)
    (pos:1≤s) (loss:0≤b) {depth : Nat} (ok:Classification.AngleSupport.check s b depth 0 (1/2)=true) :
    (s:ℝ)*arcTurn D i start k-(k:ℝ)*(b:ℝ)≤arcCross D i start k:=by
  have pt (j:Nat) : (s:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value (point D i j) (point D i (j+1))≤
      cross (point D i j) (point D i (j+1))+(b:ℝ):=by
    obtain ⟨hg,hh,hu,geo,c⟩:=switch_angle_budget_sharp D hU (path D i j)
    have bound:=Classification.AngleSupport.affine_support ok pos loss (hg.trans (by norm_num)) hh hu geo
    simp only [point,path_step]
    rw [c];exact bound
  have all:=Finset.sum_le_sum (s:=Finset.range k) (fun j _=>pt (start+j))
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at all
  unfold arcTurn arcCross
  linarith only [all]

end
end DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorPhase
