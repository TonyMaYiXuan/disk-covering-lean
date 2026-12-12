module

public import DiskCovering.N28.Lower.Classification.SupportBudget
public import DiskCovering.N28.Lower.B16.OwnerCaps.RadialSupport
public import DiskCovering.Geometry.Wheel.WheelTriangleGeometry

@[expose] public section

namespace DiskCovering.N28.Lower.B18.EightShell
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross dot length length_sq sqNorm)
open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

/-- Two points in the same disk give a lower bound on the product of
their radial distances. The two rays may lie on the same side of the
ray through the witness. -/
theorem shared_support {p q w : Point} {r : ℝ} (hr : 0≤r) (far : r≤length w)
    (hp : 0<length p) (hq : 0<length q) (P : sqDist p w≤r^2) (Q : sqDist q w≤r^2) :
    (length w^2-r^2+length p*length q)^2 ≤
      2*length w^2*(length p*length q+dot p q) := by
  let a:=length p
  let b:=length q
  let v:Point:=(b*p.1+a*q.1,b*p.2+a*q.2)
  let L:=length w^2-r^2+a*b
  have ds (x : Point) : sqDist x w=length x^2+length w^2-2*dot w x := by
    rw [length_sq,length_sq]; dsimp [sqDist,sqNorm,dot]; ring
  have lin : (a+b)*L≤2*dot w v := by
    rw [ds] at P Q
    have ep:=mul_le_mul_of_nonneg_left P hq.le
    have eq:=mul_le_mul_of_nonneg_left Q hp.le
    have side : dot w v=b*dot w p+a*dot w q := by dsimp [v,dot]; ring
    rw [side]; dsimp [L,a,b]; nlinarith only [ep,eq]
  have vnorm : sqNorm v=2*a*b*(a*b+dot p q) := by
    calc
      sqNorm v=b^2*sqNorm p+a^2*sqNorm q+2*a*b*dot p q := by dsimp [v,sqNorm,dot]; ring
      _=_ := by rw [←length_sq p,←length_sq q]; dsimp [a,b]; ring
  have cauchy := Geometry.Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq w v
  rw [vnorm,←length_sq w] at cauchy
  have ab : 0<a*b:=mul_pos hp hq
  have l0 : 0≤L := by dsimp [L]; linarith only [pow_le_pow_left₀ hr far 2,ab.le]
  have sq:=pow_le_pow_left₀ (mul_nonneg (add_pos hp hq).le l0) lin 2
  change L^2≤2*length w^2*(a*b+dot p q)
  apply (mul_le_mul_iff_right₀ (by nlinarith only [ab] : 0<4*a*b)).mp
  nlinarith only [sq,cauchy,sq_nonneg (cross w v),mul_nonneg (sq_nonneg (a-b)) (sq_nonneg L)]

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

def shellPoint (i : Fin A.rim.size) := d (A.rim.vertex i)
def angle (i : Fin A.rim.size) := Geometry.Basic.SignedAngle.value (shellPoint A i) (shellPoint A (finRotate _ i))

/-- Joint radial and angular constraints from each actual SSO witness. -/
theorem original_support (hn : NormalizedCover d upperRadius) (i : Fin A.rim.size) :
    let p:=shellPoint A i
    let q:=shellPoint A (finRotate _ i)
    let w:=(A.rim.outsideFace i).witness
    length (d (C.owner (A.supportOwner i)))-upperRadius≤length w ∧
      (length w^2-upperRadius^2+length p*length q)^2≤
        2*length w^2*(length p*length q)*(1+Real.cos (angle A i)) := by
  let p:=shellPoint A i
  let q:=shellPoint A (finRotate _ i)
  let w:=(A.rim.outsideFace i).witness
  have far:=witness_far A hn i
  have hr:=boundary_center_far hn.covering (C.owner_boundary (A.supportOwner i))
  have mi : upperRadius≤length w := by
    have tiny : upperRadius<1/3 := by norm_num [upperRadius,upperRadiusQ]
    linarith only [far,hr,tiny]
  have pq:=shared_support hn.covering.1 mi (shell_pos A hn i) (shell_pos A hn (finRotate _ i))
    (leg A hn i _ (by rw [A.rim.outside_vertices]; simp))
    (leg A hn i _ (by rw [A.rim.outside_vertices]; simp))
  change (length w^2-upperRadius^2+length p*length q)^2≤2*length w^2*(length p*length q+dot p q) at pq
  rw [Geometry.Basic.SignedAngle.gram_value] at pq
  exact ⟨far,by unfold angle; linarith only [pq]⟩

private theorem aperture : (1-2*upperRadius)^2*
    (1-Real.cos (849/1000))>2*upperRadius^2 := by
  let x : ℝ:=849/2000
  have lo:=Real.sin_ge_sub_cube (by norm_num [x] : 0≤x)
  have sq:=pow_le_pow_left₀ (by norm_num [x] : 0≤x-x^3/6) lo 2
  have dbl:=Real.cos_two_mul x
  rw [show 2*x=849/1000 by norm_num [x]] at dbl
  have id:=Real.sin_sq_add_cos_sq x
  norm_num [x,upperRadius,upperRadiusQ] at sq ⊢
  nlinarith only [sq,dbl,id]

private theorem small_turn (hn : NormalizedCover d upperRadius) (i : Fin A.rim.size) :
    angle A i < 849/1000 := by
  let p:=shellPoint A i
  let q:=shellPoint A (finRotate _ i)
  let W:=length (A.rim.outsideFace i).witness
  let m:=length p*length q
  have mp : 0<m := mul_pos (shell_pos A hn _) (shell_pos A hn _)
  obtain ⟨low,raw⟩:=original_support A hn i
  have rad:=boundary_center_far hn.covering (C.owner_boundary (A.supportOwner i))
  have wb : 1-2*upperRadius≤W := by linarith only [rad,low]
  have normW:=pow_le_pow_left₀ (by norm_num [upperRadius,upperRadiusQ] : 0≤1-2*upperRadius) wb 2
  change (W^2-upperRadius^2+m)^2 ≤ 2*W^2*m*(1+Real.cos (angle A i)) at raw
  have cone : W^2*(1-Real.cos (angle A i))≤2*upperRadius^2 := by
    apply (mul_le_mul_iff_right₀ mp).mp
    nlinarith only [raw,sq_nonneg (m-(W^2-upperRadius^2))]
  by_contra! long
  have pi : angle A i≤Real.pi := by
    have h:= (Geometry.Basic.VectorAngle.angle_mem_Icc p q).2
    rw [←Geometry.Basic.SignedAngle.abs_value] at h
    exact (le_abs_self _).trans h
  have co:=Real.antitoneOn_cos (show (849/1000:ℝ)∈Set.Icc 0 Real.pi by constructor <;> linarith [Real.pi_gt_three])
    (show angle A i∈Set.Icc 0 Real.pi from ⟨by linarith only [long],pi⟩) long
  have bound:=mul_le_mul normW (sub_le_sub_left co 1)
    (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)
  linarith only [aperture,bound,cone]

/-- Each of eight genuine radial turns is positive. The seven other
turns have the same uniform upper bound and the original rim winds once. -/
theorem angle_range (h8 : A.rim.size=8) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (i : Fin A.rim.size) : 1/3<angle A i ∧ angle A i<17/20 := by
  have turn:=A.shell_turn_one hu
  have eq : (∑ j,angle A j)=2*Real.pi := by
    change (∑ j,angle A j/(2*Real.pi))=1 at turn
    rw [←Finset.sum_div] at turn
    exact (div_eq_iff (ne_of_gt (by positivity))).mp turn |>.trans (one_mul _)
  let T:=Finset.univ.erase i
  have n : T.card=7 := by simp [T,Finset.card_erase_of_mem,h8]
  have upper:=Finset.sum_le_sum (s:=T) (fun j _ => (small_turn A hn j).le)
  rw [Finset.sum_const,n,nsmul_eq_mul] at upper
  have total:=Finset.sum_erase_add Finset.univ (angle A) (Finset.mem_univ i)
  rw [eq] at total
  change (∑ j∈T,angle A j)+angle A i=_ at total
  constructor <;> linarith only [small_turn A hn i,upper,total,Real.pi_gt_d6]

end
end DiskCovering.N28.Lower.B18.EightShell
