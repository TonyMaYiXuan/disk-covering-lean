module

public import DiskCovering.N28.Lower.Minimality.FanArea16
public import DiskCovering.N28.Lower.Minimality.ThreeFanSecant16
public import DiskCovering.N28.Lower.Minimality.OwnerChords15
public import DiskCovering.N28.Lower.Minimality.FiveStarPrices

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.TwoSideCapacity
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length sqDist_eq sqNorm sqNorm_nonneg vsmul vsub)
open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax DiskCovering.N28.Lower.Minimality.FiveStar Classification.OwnerJensen
open Classification.OwnerCycleRotation (shifted next_shift)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Wheel.PolarChordDistance
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 27 → Point} {C : BoundaryCycle d} {h16 : C.count=16}

theorem increment_upper (hn : NormalizedCover d upperRadius) (j : Fin C.count) :
    delta C j≤Real.pi/3 := by
  have hu : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have h := (edge_domain C hn hu hh j).2
  change edgeTurn C j≤Real.arcsin upperRadius/Real.pi at h
  have ht := Real.arcsin_le_arcsin hh.le
  rw [←Real.sin_pi_div_six,Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at ht
  have hi := (le_div_iff₀ Real.pi_pos).mp h
  dsimp [delta]
  linarith only [ht,hi]

def steps (three : Bool) : Nat := if three then 3 else 4
def cutSize (three : Bool) : Nat := if three then 5 else 4
def tilt (three : Bool) : ℝ := if three then 25/2 else 143735/10000
def intercept (three : Bool) : ℝ := if three then 26115/12500 else 2858/1000
def arc (three : Bool) := Finset.univ.filter (fun j : Fin 16 => j.val<steps three)
def farEnd (three : Bool) : Fin 16 := ⟨steps three,by cases three <;> decide⟩

private theorem cut_bound {p q y : Point} (hl : sqDist p y≤4) (hr : sqDist q y≤4) :
    faceArea p q y+(3/8)*sqDist p q≤20/3 := by
  let u := vsub p y
  let v := vsub q y
  have a : sqNorm u≤4 := by simpa [u,sqNorm,sqDist,vsub] using hl
  have b : sqNorm v≤4 := by simpa [v,sqNorm,sqDist,vsub] using hr
  have H : 24*11*(5/6*(sqNorm u+sqNorm v)-faceArea p q y-(3/8)*sqDist p q)=
      (11*u.1+9*v.1-6*v.2)^2+(11*u.2+9*v.2+6*v.1)^2+4*sqNorm v := by
    dsimp [u,v,sqNorm,faceArea,cross,vsub,sqDist]; ring
  nlinarith only [H,a,b,sq_nonneg (11*u.1+9*v.1-6*v.2),sq_nonneg (11*u.2+9*v.2+6*v.1),sqNorm_nonneg v]

private theorem scalar (three : Bool) {x : ℝ} (_h0 : 0≤x) (h1 : x≤5/4) :
    (36-(cutSize three:ℝ))*A <
      tilt three*(2*Real.pi-x)-(16-(steps three:ℝ))*intercept three+
      (343/100)^2*((x-x^3/6)/2+(3/2)*((467/1000)*x)^2)-20/3 := by
  have hA : A≤13/10 := by
    have rt : Real.sqrt 3≤26/15 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    dsimp [A]; linarith only [rt]
  cases three <;> norm_num only [tilt,cutSize,steps,intercept,Bool.false_eq_true,ite_false,ite_true,Nat.cast_ofNat] <;>
    nlinarith only [sq_nonneg (5/4-x),pow_nonneg (sub_nonneg.mpr h1) 3,h1,hA,Real.pi_gt_d6]

/-- A real lift and scaled radial length of every original owner after a chosen
cyclic start. The prefix sum always uses that same orientation. -/
def anglePrefix (a : Fin 16) (m : Nat) := ∑ j : Fin 16, if j.val<m then delta C (shifted h16 a j) else 0

theorem phase_data (hn : NormalizedCover d upperRadius) (a : Fin 16) :
    ∃ t : ℝ, ∃ R : Fin 16 → ℝ, (∀ j,R j=upperRadius⁻¹*length (d (owner h16 a j))) ∧
      (∀ j,343/100≤R j) ∧ ∀ j,
      pa h16 a j=polarPoint (R j) (t+anglePrefix (C:=C) (h16:=h16) a j.val) := by
  let e := shifted h16 a
  let p (j : Fin 16) := d (owner h16 a j)
  let R (j : Fin 16) := upperRadius⁻¹*length (p j)
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have hu : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have len (j : Fin 16) : 0<length (p j) := (owner_bounds C hn hu hh (e j)).1
  have val (j : Fin 16) : Geometry.Basic.SignedAngle.value (p j) (p (j+1))=delta C (e j) := by
    change Geometry.Basic.SignedAngle.value _ (d (C.owner (shifted h16 a (j+1))))=_
    rw [←next_shift]
    dsimp [delta,edgeTurn,Geometry.Basic.SignedAngle.turn,p,e,owner]
    field_simp [Real.pi_ne_zero]
  obtain ⟨t,_,ht⟩ := Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (len 0)
  refine ⟨t,R,fun _ => rfl,?_,?_⟩
  · intro j
    have he := mul_le_mul_of_nonneg_left
      (Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far hn.covering (C.owner_boundary (e j))) (inv_pos.mpr hu).le
    exact (by norm_num [upperRadius,upperRadiusQ] : (343/100:ℝ)≤upperRadius⁻¹*(1-upperRadius)).trans he
  · have raw (j : Fin 16) : p j=polarPoint (length (p j)) (t+anglePrefix (C:=C) (h16:=h16) a j.val) := by
      induction j using Fin.induction with
      | zero => simpa [anglePrefix] using ht
      | succ j ih =>
        have hnext : j.castSucc+1=j.succ := by
          apply Fin.ext
          change (j.val+1)%16=j.val+1
          exact Nat.mod_eq_of_lt (by omega)
        have H := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=p j.succ) (len j.castSucc) ih
        rw [←hnext,val,hnext] at H
        convert H using 2
        change t+DiskCovering.N28.Lower.Minimality.OwnerChords15.pref (fun i => delta C (e i)) (j.castSucc.val+1)=_
        rw [DiskCovering.N28.Lower.Minimality.OwnerChords15.step]
        simp only [anglePrefix, DiskCovering.N28.Lower.Minimality.OwnerChords15.pref]
        ring
    intro j
    change vsmul upperRadius⁻¹ (p j)=polarPoint _ _
    conv_lhs => rw [raw j]
    dsimp [vsmul,polarPoint,R]
    apply Prod.ext <;> ring

/-- The sign of the cutting triangle is retained. Its two sides to the
actual cutting site each have length at most two nominal radii. -/
structure Cut (three : Bool) (h16 : C.count=16) (a : Fin 16) where
  site : Point
  left : sqDist (pa h16 a 0) site≤4
  right : sqDist (pa h16 a (farEnd three)) site≤4
  faces : Fin (cutSize three) ↪ VoronoiFace d
  area : (∑ j,value (faces j)) =
    (∑ j∈arc three,ownerCost C (shifted h16 a j))-
      cross (pa h16 a 0) (pa h16 a (farEnd three))/2+
      faceArea (pa h16 a 0) (pa h16 a (farEnd three)) site

private theorem Cut.excluded_of_price {three : Bool} {a : Fin 16} (D : Cut three h16 a) (hn : NormalizedCover d upperRadius)
    (edgeBound : ∀ j, tilt three * delta C j ≤ intercept three + ownerCost C j) : False := by
  let e := shifted h16 a
  let δ (j : Fin 16) := delta C (e j)
  let x := ∑ j∈arc three,δ j
  let m := farEnd three
  let p (j : Fin 16) := pa h16 a j
  let cost (j : Fin 16) := ownerCost C (e j)
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have ac : (arc three).card=steps three := by cases three <;> decide
  have ac' : (arc three)ᶜ.card=16-steps three := by rw [Finset.card_compl,Fintype.card_fin,ac]
  have pos (j : Fin 16) : 0≤δ j := mul_nonneg (by positivity) (Classification.OwnerPositive.turn_pos C hn hh _).le
  have x0 : 0≤x := Finset.sum_nonneg (fun j _ => pos j)
  have full : (∑ j,δ j)=2*Real.pi := by
    have hw : (∑ i,edgeTurn C i)=1 := Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C hn hh
    rw [show (∑ j,δ j)=∑ j,delta C j from e.sum_comp (delta C)]
    simp only [delta,←Finset.mul_sum,hw,mul_one]
  have farU : x≤2*Real.pi-5/4 := by
    have h := Finset.sum_le_sum (s:=arc three) (fun j _ => increment_upper hn (e j))
    rw [Finset.sum_const,ac,nsmul_eq_mul] at h
    change x≤_ at h
    cases three <;> norm_num [steps] at h <;> linarith only [h,Real.pi_gt_three]
  obtain ⟨t,R,_,hR,repr⟩ := phase_data (h16:=h16) hn a
  have zero : p 0=polarPoint (R 0) t := by simpa [p,anglePrefix] using repr 0
  have P : p m=polarPoint (R m) (t+x) := by
    simpa only [p,m,x,δ,e,farEnd,anglePrefix,arc,Finset.sum_filter] using repr m
  have span := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (r:=2) (p:=p 0) (q:=p m) (c:=D.site)
    (by simpa only [show (2:ℝ)^2=4 by norm_num] using D.left)
    (by simpa only [show (2:ℝ)^2=4 by norm_num] using D.right)
  change sqDist (p 0) (p m)≤4*(2:ℝ)^2 at span
  have xle : x≤5/4 := by
    by_contra! hn
    have bad := sqDist_gt_of_radial_sum zero P (eta:=x) (congrArg Real.cos (by ring)) (r:=2) (by norm_num)
      (H:=343/100) (by norm_num) (by linarith only [hR 0,hR m]) (angleMin:=5/4)
      (by norm_num) (by linarith [Real.pi_gt_three]) ⟨hn.le,farU⟩
      (by have h := Real.sin_ge_sub_cube (show (0:ℝ)≤5/8 by norm_num)
          norm_num at h ⊢; linarith only [h])
    exact (not_lt_of_ge span) bad
  have a₀ : cross (p 0) (p m)=R 0*R m*Real.sin x := by rw [zero,P,Geometry.FiniteComplex.FiniteSectorPacking.cross_polar,add_sub_cancel_left]
  have z₀ : sqDist (p 0) (p m)=(R 0-R m)^2+4*R 0*R m*Real.sin (x/2)^2 := by
    rw [zero,P,sqDist_eq,sqNorm_polarPoint,sqNorm_polarPoint,dot_polarPoint,add_sub_cancel_left]
    have circ := Real.cos_two_mul (x/2)
    rw [show 2*(x/2)=x by ring] at circ
    rw [show Real.cos x=1-2*Real.sin (x/2)^2 by nlinarith only [circ,Real.sin_sq_add_cos_sq (x/2)]]
    ring
  have hsin := Real.sin_ge_sub_cube x0
  have x2 := pow_le_pow_left₀ x0 xle 2
  have x3 := mul_le_mul_of_nonneg_right x2 x0
  have hs : (467/1000)*x≤Real.sin (x/2) := by
    nlinarith only [Real.sin_ge_sub_cube (show 0≤x/2 by linarith),x3,x0]
  have nonneg : 0≤Real.sin x/2+(3/2)*Real.sin (x/2)^2 := by
    nlinarith only [Real.sin_nonneg_of_nonneg_of_le_pi x0 (by linarith [Real.pi_gt_three]),sq_nonneg (Real.sin (x/2))]
  have w := mul_le_mul_of_nonneg_right (mul_le_mul (hR 0) (hR m) (by norm_num) (by linarith only [hR 0] : 0≤R 0)) nonneg
  have sq := pow_le_pow_left₀ (show 0≤(467/1000)*x by positivity) hs 2
  have tri := cut_bound D.left D.right
  have extra : (343/100)^2*((x-x^3/6)/2+(3/2)*((467/1000)*x)^2)-20/3 ≤
      cross (p 0) (p m)/2-faceArea (p 0) (p m) D.site := by
    change faceArea (p 0) (p m) D.site+(3/8)*sqDist (p 0) (p m)≤20/3 at tri
    rw [z₀] at tri
    rw [a₀]
    nlinarith only [w,hsin,sq,tri,sq_nonneg (R 0-R m)]
  have side (j : Fin 16) : tilt three * δ j ≤ intercept three + cost j := edgeBound (e j)
  have spent := Finset.sum_le_sum (s:=(arc three)ᶜ) (fun j _ => side j)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,ac',nsmul_eq_mul] at spent
  have cnt : ((16-steps three:Nat):ℝ)=16-(steps three:ℝ) := by cases three <;> norm_num [steps]
  rw [cnt] at spent
  have angles := (Finset.sum_add_sum_compl (arc three) δ).trans full
  have costs := (Finset.sum_add_sum_compl (arc three) cost).trans ((e.sum_comp (ownerCost C)).trans (total C hn))
  have budget := excess hn D.faces
  have f36 : (voronoiFaces d).card=36 := by have := Geometry.Radial.BoundaryFaceOrientation.face_count C hn hh; omega
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_coe,f36,nsmul_eq_mul] at budget
  have mass := D.area
  change (∑ j,value (D.faces j))=(∑ j∈arc three,cost j)-cross (p 0) (p m)/2+faceArea (p 0) (p m) D.site at mass
  have prod := congrArg (fun v : ℝ => tilt three*v) angles
  change tilt three*(x+_) = _ at prod
  rw [mul_add] at prod
  have outer : tilt three*(2*Real.pi-x)-(16-(steps three:ℝ))*intercept three ≤
      ∑ j∈(arc three)ᶜ,cost j := by
    rw [mul_sub]
    linarith only [prod,spent]
  let totalArea := ∑ f : VoronoiFace d, value f
  let cutArea := ∑ j, value (D.faces j)
  let inside := ∑ j∈arc three,cost j
  let outside := ∑ j∈(arc three)ᶜ,cost j
  change inside + outside = totalArea at costs
  change cutArea = inside - cross (p 0) (p m)/2 + faceArea (p 0) (p m) D.site at mass
  change totalArea - ((36 : ℕ) : ℝ) * A ≤ cutArea - (cutSize three : ℝ) * A at budget
  rw [show ((36 : ℕ) : ℝ) = (36 : ℝ) by norm_num] at budget
  have paid : outside + cross (p 0) (p m)/2 - faceArea (p 0) (p m) D.site ≤
      (36-(cutSize three:ℝ))*A := by
    linarith only [costs,budget,mass]
  change _ ≤ outside at outer
  have tooMuch := scalar three x0 xle
  rw [mul_sub] at tooMuch outer
  linarith only [tooMuch,paid,outer,extra]

theorem Cut.excluded {three : Bool} {a : Fin 16} (D : Cut three h16 a)
    (hn : NormalizedCover d upperRadius) : False := by
  apply D.excluded_of_price hn
  intro j
  cases three
  · simpa [tilt,intercept,FiveStar.Secant.row,ownerCost,point] using DiskCovering.N28.Lower.Minimality.FiveStar.price_row 2 C hn j
  · simpa [tilt,intercept,ownerCost,point,DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.priceData] using DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.price 0 C hn j

end
end DiskCovering.N28.Lower.Minimality.TwoSideCapacity
