module

public import DiskCovering.N23.Lower.Geometry.B13UniqueFive

@[expose] public section

/-! Cyclic reindexing and reflected cyclic reindexing of the actual
thirteen-owner ring.  Every radius, special chord and fan budget is
transported from the same physical points.  Only the finite permutation
and its successor identity are supplied. -/
namespace DiskCovering.N23.Lower.Geometry.B13RingPrice
open Root (U)
open DiskCovering.Geometry.Basic (cross dot length sqNorm vsub)

open DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Wheel.WheelTriangleGeometry DiskCovering.N23.Lower.Geometry.SeamTransport
open scoped BigOperators Classical
noncomputable section

def mirror (p : Point) : Point := (p.1,-p.2)

@[simp] theorem mirror_zero : mirror (0,0)=(0,0) := by simp [mirror]
@[simp] theorem mirror_sqNorm (p : Point) : sqNorm (mirror p)=sqNorm p := by
  unfold mirror sqNorm
  ring
@[simp] theorem mirror_length (p : Point) : length (mirror p)=length p := by
  simp only [length,mirror_sqNorm]
@[simp] theorem mirror_sqDist (p q : Point) : sqDist (mirror p) (mirror q)=sqDist p q := by
  unfold mirror sqDist
  ring
theorem mirror_vsub (p q : Point) : vsub (mirror p) (mirror q)=mirror (vsub p q) := by
  ext <;> simp [mirror,vsub]; ring
theorem mirror_dot (p q : Point) : dot (mirror p) (mirror q)=dot p q := by
  unfold mirror dot
  ring
theorem mirror_cross (p q : Point) : cross (mirror p) (mirror q)= -cross p q := by
  unfold mirror cross
  ring
@[simp] theorem mirror_angle (p q : Point) : angle (mirror p) (mirror q)=angle p q := by
  simp only [angle,mirror_dot,mirror_length]
@[simp] theorem mirror_beta (p q : Point) : actualBeta (mirror p) (mirror q)=actualBeta p q := by
  simp only [actualBeta,mirror_vsub,mirror_length]
@[simp] theorem mirror_gamma (p q : Point) : actualGamma (mirror p) (mirror q)=actualGamma p q := by
  unfold actualGamma
  conv_lhs => rw [← mirror_zero,mirror_vsub,mirror_vsub,mirror_angle]
@[simp] theorem mirror_charge (p q : Point) : charge (mirror p) (mirror q)=charge p q := by
  simp only [charge,mirror_beta,mirror_gamma]
theorem mirror_triangle (a b c : Point) :
    triangleArea (mirror a) (mirror b) (mirror c)=triangleArea a b c := by
  simp only [triangleArea,mirror_vsub,mirror_cross,abs_neg]
theorem origin_area_swap (p q : Point) : triangleArea (0,0) p q=triangleArea (0,0) q p := by
  have he : cross (vsub p (0,0)) (vsub q (0,0))=
      -cross (vsub q (0,0)) (vsub p (0,0)) := by unfold cross;ring
  simp only [triangleArea,he,abs_neg]

def Ring.reindex (R : Ring) (e : Equiv.Perm (Fin 13))
    (he : ∀ i,e (finRotate 13 i)=R.next (e i)) : Ring where
  center := fun i => R.center (e i)
  next := finRotate 13
  witness := fun i => R.witness (e i)
  center_disk := fun i => R.center_disk (e i)
  witness_unit := fun i => R.witness_unit (e i)
  left_rod := fun i => R.left_rod (e i)
  right_rod := by intro i;rw [he];exact R.right_rod (e i)
  winding := by
    simp_rw [he]
    rw [Equiv.sum_comp e (fun j => DiskCovering.Geometry.Basic.SignedAngle.value (R.center j) (R.center (R.next j)))]
    exact R.winding

theorem Ring.reindex_previous (R : Ring) (e : Equiv.Perm (Fin 13))
    (he : ∀ i,e (finRotate 13 i)=R.next (e i)) (i : Fin 13) :
    e ((finRotate 13).symm i)=R.next.symm (e i) := by
  apply R.next.injective
  rw [← he,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem Ring.reindex_area (R : Ring) (e : Equiv.Perm (Fin 13))
    (he : ∀ i,e (finRotate 13 i)=R.next (e i)) : (R.reindex e he).area=R.area := by
  unfold Ring.area Ring.reindex
  simp_rw [he]
  exact Equiv.sum_comp e (fun j => triangleArea (0,0) (R.center j) (R.center (R.next j)))

theorem Ring.reindex_fanBudget (R : Ring) (e : Equiv.Perm (Fin 13))
    (he : ∀ i,e (finRotate 13 i)=R.next (e i)) (i : Fin 13) :
    (R.reindex e he).fanBudget i=R.fanBudget (e i) := by
  simp only [Ring.fanBudget,Ring.reindex,R.reindex_previous e he,he]

theorem Ring.reflected_next (R : Ring) (e : Equiv.Perm (Fin 13))
    (he : ∀ i,e (finRotate 13 i)=R.next.symm (e i)) (i : Fin 13) :
    R.next (e (finRotate 13 i))=e i := by rw [he,Equiv.apply_symm_apply]

theorem Ring.reflected_previous (R : Ring) (e : Equiv.Perm (Fin 13))
    (he : ∀ i,e (finRotate 13 i)=R.next.symm (e i)) (i : Fin 13) :
    e ((finRotate 13).symm i)=R.next (e i) := by
  have hh := congrArg R.next (he ((finRotate 13).symm i))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at hh
  exact hh.symm

theorem Ring.reflected_signed_angle (R : Ring) (e : Equiv.Perm (Fin 13))
    (he : ∀ i,e (finRotate 13 i)=R.next.symm (e i)) (i : Fin 13) :
    DiskCovering.Geometry.Basic.SignedAngle.value (mirror (R.center (e i))) (mirror (R.center (e (finRotate 13 i))))=
      angle (R.center (R.next.symm (e i))) (R.center (R.next (R.next.symm (e i)))) := by
  have hp := R.cross_pos (R.next.symm (e i))
  rw [Equiv.apply_symm_apply] at hp
  have hc : 0≤cross (mirror (R.center (e i)))
      (mirror (R.center (e (finRotate 13 i)))) := by
    rw [he,mirror_cross]
    have hh : -cross (R.center (e i)) (R.center (R.next.symm (e i)))=
        cross (R.center (R.next.symm (e i))) (R.center (e i)) := by unfold cross;ring
    rw [hh]
    exact hp.le
  rw [DiskCovering.Geometry.Basic.SignedAngle.value,ite_eq_left hc,mirror_angle,he,Equiv.apply_symm_apply,angle_symm]

def Ring.reflectReindex (R : Ring) (e : Equiv.Perm (Fin 13))
    (he : ∀ i,e (finRotate 13 i)=R.next.symm (e i)) : Ring where
  center := fun i => mirror (R.center (e i))
  next := finRotate 13
  witness := fun i => mirror (R.witness (R.next.symm (e i)))
  center_disk := by intro i;rw [mirror_sqNorm];exact R.center_disk (e i)
  witness_unit := by intro i;rw [mirror_sqNorm];exact R.witness_unit (R.next.symm (e i))
  left_rod := by
    intro i
    rw [mirror_sqDist]
    have hh := R.right_rod (R.next.symm (e i))
    rwa [Equiv.apply_symm_apply] at hh
  right_rod := by intro i;rw [mirror_sqDist,he];exact R.left_rod (R.next.symm (e i))
  winding := by
    simp_rw [R.reflected_signed_angle e he]
    have hh := Equiv.sum_comp (e.trans R.next.symm)
      (fun i => angle (R.center i) (R.center (R.next i)))
    simp only [Equiv.trans_apply] at hh
    rw [hh]
    exact R.angle_sum

theorem Ring.reflectReindex_area (R : Ring) (e : Equiv.Perm (Fin 13))
    (he : ∀ i,e (finRotate 13 i)=R.next.symm (e i)) : (R.reflectReindex e he).area=R.area := by
  change (∑ i,triangleArea (0,0) (mirror (R.center (e i)))
    (mirror (R.center (e (finRotate 13 i)))))=R.area
  have hp (i : Fin 13) : triangleArea (0,0) (mirror (R.center (e i)))
      (mirror (R.center (e (finRotate 13 i))))=
      triangleArea (0,0) (R.center (R.next.symm (e i)))
        (R.center (R.next (R.next.symm (e i)))) := by
    conv_lhs => rw [← mirror_zero,mirror_triangle]
    rw [he,Equiv.apply_symm_apply,origin_area_swap]
  simp_rw [hp]
  have hh := Equiv.sum_comp (e.trans R.next.symm)
    (fun i => triangleArea (0,0) (R.center i) (R.center (R.next i)))
  simpa only [Equiv.trans_apply,Ring.area] using hh

theorem Ring.reflectReindex_fanBudget (R : Ring) (e : Equiv.Perm (Fin 13))
    (he : ∀ i,e (finRotate 13 i)=R.next.symm (e i)) (i : Fin 13) :
    (R.reflectReindex e he).fanBudget i=R.fanBudget (e i) := by
  simp only [Ring.fanBudget,Ring.reflectReindex,mirror_charge,
    R.reflected_previous e he,he]
  ring

theorem Ring.reindex_budget_sum (R : Ring) (e : Equiv.Perm (Fin 13))
    (he : ∀ i,e (finRotate 13 i)=R.next (e i)) (M : Finset (Fin 13)) :
    (∑ i∈M,(R.reindex e he).fanBudget i)=∑ i∈M.image e,R.fanBudget i := by
  simp_rw [R.reindex_fanBudget e he]
  rw [Finset.sum_image]
  exact e.injective.injOn

theorem Ring.reflectReindex_budget_sum (R : Ring) (e : Equiv.Perm (Fin 13))
    (he : ∀ i,e (finRotate 13 i)=R.next.symm (e i)) (M : Finset (Fin 13)) :
    (∑ i∈M,(R.reflectReindex e he).fanBudget i)=∑ i∈M.image e,R.fanBudget i := by
  simp_rw [R.reflectReindex_fanBudget e he]
  rw [Finset.sum_image]
  exact e.injective.injOn

inductive UniquePosition where
  | adjacent
  | middle
  deriving DecidableEq

def UniquePosition.marked : UniquePosition → Finset (Fin 13)
  | .adjacent => markedOne
  | .middle => markedTwo

def UniquePosition.special : UniquePosition → Fin 13
  | .adjacent => 1
  | .middle => 3

theorem UniquePosition.marked_card (p : UniquePosition) : p.marked.card=5 := by
  cases p
  · exact markedOne_card
  · exact markedTwo_card

theorem Ring.unique_position_excludes (R : Ring) (p : UniquePosition)
    (hnext : R.next=finRotate 13)
    (harea : R.area≤(∑ i∈p.marked,R.fanBudget i)+16*DiskCovering.N23.Lower.Geometry.B13StarLoss.equilateral*U^2+
      U^2*(DiskCovering.N23.Lower.Geometry.FixedFiveStar.starConstant+
        max (DiskCovering.N23.Lower.Geometry.SeamSupport.H1 (actualBeta (R.center p.special) (R.center (R.next p.special))))
          (DiskCovering.N23.Lower.Geometry.FixedFiveStar.H2 (actualBeta (R.center p.special) (R.center (R.next p.special)))))) : False := by
  cases p
  · exact R.unique_one_excludes hnext harea
  · exact R.unique_two_excludes hnext harea

end
end DiskCovering.N23.Lower.Geometry.B13RingPrice
