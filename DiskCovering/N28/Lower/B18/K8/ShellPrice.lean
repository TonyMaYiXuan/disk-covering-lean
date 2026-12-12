module

public import DiskCovering.N28.Lower.B18.K8.Prices

@[expose] public section

namespace DiskCovering.N28.Lower.B18.K8.EightShell.Price
open DiskCovering.N28.Lower.B18.EightShell (angle angle_range original_support shellPoint)
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length length_le_of_sq_le)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount
open Minimality.ThreeFan
open scoped Classical BigOperators
noncomputable section

theorem at_box {x : ℝ} (low : 1/3≤x) (high : x≤17/20) :
    ∃ t : Box,(left t:ℝ)≤x ∧ x≤(right t:ℝ) := by
  let v:=(x-1/3)*(60*2048/31)
  obtain ⟨t,l,u⟩:=Geometry.Wheel.RegularWheel.exists_grid_cell 2048 (by decide) v
    (by dsimp [v]; linarith only [low]) (by dsimp [v]; linarith only [high])
  refine ⟨t,?_⟩
  dsimp [v] at l u
  unfold left right
  push_cast
  constructor <;> linarith only [l,u]

theorem box_cos (t : Box) {θ : ℝ} (hlo : (left t:ℝ)≤θ) (hu : θ≤17/20) :
    (sn t:ℝ)≤Real.sin θ ∧ Real.cos θ≤(cs t:ℝ) := by
  obtain ⟨_,_,_,_,ls,h0,cos_checked⟩:=angles t
  have l : (0:ℝ)≤(left t:ℝ) := by unfold left; positivity
  have half:=sine_at (a:=left t/2) (v:=θ/2) (by push_cast; linarith only [l])
    (by push_cast; linarith only [hlo]) (by linarith only [hu])
  have lo : (0:ℝ)≤(L (left t/2):ℝ) :=by exact_mod_cast h0
  have c : 1-2*(L (left t/2):ℝ)^2≤(cs t:ℝ) :=by exact_mod_cast cos_checked
  have dbl:=Real.cos_two_mul (θ/2)
  rw [show 2*(θ/2)=θ by ring] at dbl
  exact ⟨(by exact_mod_cast ls : (sn t:ℝ)≤(L (left t):ℝ)).trans
    (sine_at l hlo (by linarith only [hu])),by
      nlinarith only [pow_le_pow_left₀ lo half 2,c,dbl,Real.sin_sq_add_cos_sq (θ/2)]⟩

/-- If a smaller mass were possible, the quadratic witness condition
would already fail at the least allowed witness radius and greatest
allowed mass. Both monotonicity statements are polynomial. -/
private theorem inner_scalar (i : Cell) (t : Box) {W m θ : ℝ}
    (mw : (w i:ℝ)^2≤W) (m0 : 0<m) (lo : (left t:ℝ)≤θ) (hiT : θ≤(right t:ℝ))
    (maxT : θ≤17/20) (raw : (W-1+m)^2≤2*W*m*(1+Real.cos θ)) :
    (H i:ℝ)≤(5/8)*(m*Real.sin θ/2-9*θ) := by
  obtain ⟨s0,c0,c1,top,_,_,_⟩:=angles t
  obtain ⟨si,co⟩:=box_cos t lo maxT
  have sp : (0:ℝ)<(sn t:ℝ) := by exact_mod_cast s0
  have cP : (0:ℝ)≤(cs t:ℝ) := by exact_mod_cast c0
  have cU : (cs t:ℝ)≤1 := by exact_mod_cast c1
  have th : θ≤(hi t:ℝ) :=hiT.trans (by exact_mod_cast top)
  let a:ℝ:=(w i:ℝ)^2
  let c:ℝ:=cs t
  have wp : 0≤W := (sq_nonneg _).trans mw
  have leanRaw : (W-1+m)^2≤2*W*m*(1+c) :=raw.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right co 1) (mul_nonneg (by linarith) m0.le))
  have paid:=mul_le_mul_of_nonneg_left si m0.le
  rcases shell i t with empty|free|⟨rad,mon,strict⟩
  · have e : 2 < a * (1 - c) := by
      change (2 : ℝ) < (w i : ℝ)^2 * (1 - (cs t : ℝ))
      exact_mod_cast empty
    have r:=mul_le_mul_of_nonneg_right mw (sub_nonneg.mpr cU)
    have g : W*(1-c)≤2 :=by
      apply (mul_le_mul_iff_right₀ m0).mp
      nlinarith only [leanRaw,sq_nonneg (m-(W-1))]
    exact False.elim (by linarith only [e,r,g])
  · have e : (8 : ℝ)/5*(H i : ℝ) + 9*(hi t : ℝ) ≤ 0 := by
      have castBound : ((8/5 * H i + 9 * hi t : ℚ) : ℝ) ≤ 0 := by exact_mod_cast free
      push_cast at castBound
      exact castBound
    linarith only [e,th,mul_nonneg m0.le (sp.le.trans si)]
  · let k:ℝ:=K i t
    have a1 : 1 + k*c ≤ a := by
      change (1 : ℝ) + (K i t : ℝ) * (cs t : ℝ) ≤ (w i : ℝ)^2
      exact_mod_cast rad
    have a2 : k ≤ 1 + a*c := by
      change (K i t : ℝ) ≤ 1 + (w i : ℝ)^2 * (cs t : ℝ)
      exact_mod_cast mon
    have eq : 2*a*k*(1+c) < (a-1+k)^2 := by
      change 2 * (w i : ℝ)^2 * (K i t : ℝ) * (1 + (cs t : ℝ)) <
        ((w i : ℝ)^2 - 1 + (K i t : ℝ))^2
      exact_mod_cast strict
    have km : k≤m := by
      by_contra! small
      have mc:=mul_le_mul_of_nonneg_right small.le cP
      have R:=mul_nonneg (sub_nonneg.mpr mw) (by linarith only [mw,a1,mc] : 0≤W+a-2-2*m*c)
      have M:=mul_nonneg (sub_nonneg.mpr small.le) (by linarith only [small.le,a2] : 0≤2+2*a*c-m-k)
      nlinarith only [leanRaw,R,M,eq]
    have product : (sn t:ℝ)*k=2*((8/5)*(H i:ℝ)+9*(hi t:ℝ)) :=by
      dsimp [k,K]; push_cast; field_simp [sp.ne']
    have kpay:=mul_le_mul_of_nonneg_left km sp.le
    linarith only [product,kpay,paid,th,mul_comm (sn t:ℝ) m]

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem cells (hn : NormalizedCover d upperRadius) (j : Fin C.count) :
    ∃ i : Cell,(r i:ℝ)*upperRadius≤length (d (C.owner j)) ∧
      length (d (C.owner j))≤(R i:ℝ)*upperRadius ∧
      DiskCovering.Energy.SupportCapacity.UnitCircleFootprint.halfAngle upperRadius (d (C.owner j))≤(S i:ℝ) :=by
  have hh : upperRadius<1/2 :=by norm_num [upperRadius,upperRadiusQ]
  have hp:=Classification.OwnerJensen.owner_bounds C hn (by norm_num [upperRadius,upperRadiusQ]) hh j
  have lo:=boundary_center_far hn.covering (C.owner_boundary j)
  have hi : length (d (C.owner j))≤1 :=length_le_of_sq_le (by norm_num)
    (by nlinarith [hn.radial_wall (C.owner j),sq_nonneg upperRadius])
  obtain ⟨i,l,h⟩:=Classification.SupportPrice.in_cell lo hi
  obtain ⟨lr,hr,_⟩:=radial i
  exact ⟨i,(by unfold upperRadius; exact_mod_cast lr : (r i:ℝ)*upperRadius≤(Classification.SupportPrice.left i:ℝ)).trans l,
    h.trans (by unfold upperRadius; exact_mod_cast hr),B16.OwnerCaps.Radial.Grid.physical_fine _ i l h hp.1⟩

/-- The exact owner which supports the actual SSO receives this price.
Coordinates, the circumcenter, and the shell turn all belong to that same face. -/
theorem actual_tax (h8 : A.rim.size=8) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (j : Fin A.rim.size) (i : Cell) (rho : (r i:ℝ)*upperRadius≤length (d (C.owner (A.supportOwner j)))) :
    (H i:ℝ)≤(5/8)*(cross (shellPoint A j) (shellPoint A (finRotate _ j))/(2*upperRadius^2)-9*angle A j) := by
  let p:=shellPoint A j
  let q:=shellPoint A (finRotate _ j)
  let W:=length (A.rim.outsideFace j).witness
  let θ:=angle A j
  have U : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have d0 : (0:ℝ)≤(w i:ℝ) := by
    have t : (3:ℝ)<(r i:ℝ) := by exact_mod_cast (radial i).2.2.1
    unfold w; push_cast; linarith
  obtain ⟨lower,main⟩:=original_support A hn j
  change (W^2-upperRadius^2+length p*length q)^2≤2*W^2*(length p*length q)*(1+Real.cos θ) at main
  obtain ⟨x0,x1⟩:=angle_range A h8 hu hn j
  obtain ⟨t,one,two⟩:=at_box x0.le x1.le
  have far : (w i:ℝ)≤W/upperRadius :=by
    apply (le_div_iff₀ U).mpr
    unfold w; push_cast
    linarith only [rho,lower]
  have bound:=(inner_scalar i t (W:=(W/upperRadius)^2) (m:=length p*length q/upperRadius^2) (θ:=θ)
    (pow_le_pow_left₀ d0 far 2)
    (div_pos (mul_pos (shell_pos A hn _) (shell_pos A hn _)) (sq_pos_of_pos U))
    one two x1.le (by
      field_simp [U.ne']; nlinarith only [main]))
  have eq:=Geometry.Basic.SignedAngle.cross_value p q
  change (H i:ℝ)≤5/8*(cross p q/(2*upperRadius^2)-9*θ)
  rw [eq, show Geometry.Basic.SignedAngle.value p q = θ from rfl]
  calc
    _ ≤ 5/8*(length p*length q/upperRadius^2*Real.sin θ/2 - 9*θ) := bound
    _ = _ := by ring

end
end DiskCovering.N28.Lower.B18.K8.EightShell.Price
