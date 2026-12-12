module

public import DiskCovering.N30.Lower.B17.OneDeep.MixedRim.Four

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafMixed
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (sqDist_swap)

open DiskCovering.N30.Lower.Classification Classification.PhysicalRim Classification.TwoFanFootprints
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.OneDeep OneDeep.MixedRim
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

private theorem one_edge (i : Fin P.size) :
    rimHalf M P i≤Real.arcsin (1/(length (scaledSite M.diagram (P.support i))-1)) := by
  let D:=M.diagram
  let u:=upperRadius
  let w:=length (carrier P i)
  let l:=length (D.center (P.support i))
  have up : 0<u:=OneDeep.Eleven.u_pos
  have cap : D.rho<u:=D.rho_lt.trans radius_lt_upperRadius
  have low : u<1/3:=by norm_num [u,upperRadius,upperRadiusQ]
  have base:=boundary_center_far D.covering (P.support_outer i)
  change 1-D.rho≤l at base
  have far : D.rho<w:=by
    change _<length (carrier P i)
    linarith only [carrier_radius D P i,cap,low]
  have lo : 0<l-u:=by linarith only [base,cap,low]
  have rel:=witness_radial D P i
  rw [owner_id] at rel
  change l-D.rho≤w at rel
  have mult : D.rho/(w)≤u/(l-u):=by
    apply (div_le_div_iff₀ (D.radius_nonneg.trans_lt far) lo).mpr
    exact (mul_le_mul_of_nonneg_right cap.le lo.le).trans
      (mul_le_mul_of_nonneg_left (by linarith only [rel,cap] : l-u≤w) up.le)
  have ratio : u/(l-u)=1/(length (scaledSite D (P.support i))-1):=by
    rw [OneDeep.Eleven.scaled_length]
    change u/(l-u)=1/(l/u-1)
    have gt : l/u-1≠0:=ne_of_gt (sub_pos.mpr ((one_lt_div up).mpr (by linarith only [lo])))
    field_simp [up.ne',lo.ne',gt]
  have rods:=carrier_rods D P i
  have angle:=DiskCovering.Geometry.Rod.AngularWitness.common_witness_angle D.radius_nonneg far
    ((sqDist_swap _ _).trans_le rods.1) ((sqDist_swap _ _).trans_le rods.2.1)
  have arc:=Real.arcsin_le_arcsin (mult.trans_eq ratio)
  dsimp only [rimHalf]
  linarith only [angle,arc]

theorem tariffs (o : Fin M.diagram.B) :
    weight M P o≤1.402 ∧
    ((B16.OneDeep.edges M.diagram P o).card=1 → weight M P o≤0.973) ∧
    ((B16.OneDeep.edges M.diagram P o).card=0 → weight M P o≤0.21981) := by
  let D:=M.diagram
  let t:=length (scaledSite D (D.boundary.owner o))
  let h:=B16.OneDeep.edges D P o
  have mem:=OneDeep.Eleven.owner_range M o
  have pos : 0<t:=by
    have a:=(OneDeep.Eleven.owner_range M o).1
    norm_num [OneDeep.Eleven.Scalar.Q] at a
    change 0<length (scaledSite D (D.boundary.owner o))
    linarith only [a]
  have wall:=OneDeep.Eleven.actual_arc M o
  have group : weight M P o≤(9/4:ℝ)*outerAngle M o+OneDeep.Eleven.beta OneDeep.Eleven.Scalar.Q t :=
    add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) wall
  have shared:=OneDeep.MixedRim.Rate.sound pos 8 mem OneDeep.MixedRim.Rate.shared
  have sh : (9/4:ℝ)*outerAngle M o+OneDeep.Eleven.beta OneDeep.Eleven.Scalar.Q t≤1.402:=by
    norm_num only [Rat.cast_ofNat,Rat.cast_zero,sub_zero,Rat.cast_div] at shared
    change (9/4:ℝ)*Real.arcsin (2/t)+OneDeep.Eleven.beta OneDeep.Eleven.Scalar.Q t≤1.402
    linarith only [shared]
  refine ⟨group.trans sh,?_,?_⟩
  · intro one
    obtain ⟨i,eq⟩:=Finset.card_eq_one.mp one
    have member : owner D P i=o:=(Finset.mem_filter.mp (show i∈h by change i∈B16.OneDeep.edges D P o;rw [eq];simp)).2
    have names : P.support i=D.boundary.owner o:=(owner_id D P i).symm.trans (congrArg D.boundary.owner member)
    have single:=one_edge M P i
    rw [names] at single
    have fee : groupHalf M P o=rimHalf M P i:=by rw [groupHalf,eq,Finset.sum_singleton]
    have paid : min (groupHalf M P o) (outerAngle M o)≤Real.arcsin (1/(t-1)):=
      (min_le_left _ _).trans (fee.symm ▸ single)
    have cap:=OneDeep.MixedRim.Rate.sound pos 8 mem OneDeep.MixedRim.Rate.single
    norm_num only [Rat.cast_ofNat,Rat.cast_one,Rat.cast_div] at cap
    refine (add_le_add (mul_le_mul_of_nonneg_left paid (by norm_num : (0:ℝ)≤9/4)) wall).trans ?_
    convert cap using 1; norm_num
  · intro none
    have empty:=Finset.card_eq_zero.mp none
    have hl : groupHalf M P o=0:=by rw [groupHalf,empty,Finset.sum_empty]
    have below:=min_le_left (groupHalf M P o) (outerAngle M o)
    rw [hl] at below
    have ceil:=half_cap D (D.rho_lt.trans radius_lt_upperRadius) o
    dsimp only [weight]
    rw [hl]
    linarith only [below,ceil]

def mixedUnits (k : ℕ) : ℕ :=
  if k = 0 then 21981 else if k = 1 then 97300 else 140200

/-- The two physical covers pay the mixed tariff on the same seventeen original owners. -/
theorem paid (size : 0 < P.size)
    (winding : (∑ i, DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i))) = 1) :
    (13/4:ℝ)*Real.pi ≤ ∑ o, (mixedUnits (OneDeep.Eleven.h M P o):ℝ)/100000 := by
  let D := M.diagram
  have need : (9/4:ℝ)*Real.pi + Real.pi ≤ ∑ o, weight M P o := by
    simpa only [weight, Finset.sum_add_distrib, ← Finset.mul_sum, M.diagram.halfArc_sum] using
      add_le_add (mul_le_mul_of_nonneg_left (angular_cover M P size winding) (by norm_num : (0:ℝ) ≤ 9/4))
        (show Real.pi ≤ ∑ j, M.diagram.halfArc j from M.diagram.halfArc_sum.symm.le)
  have rates (o : Fin D.B) : weight M P o ≤ (mixedUnits (OneDeep.Eleven.h M P o):ℝ)/100000 := by
    have localPay := tariffs M P o
    by_cases zero : OneDeep.Eleven.h M P o = 0
    · simpa only [mixedUnits, ite_eq_left zero, Nat.cast_ofNat] using
        (show weight M P o ≤ (21981:ℝ)/100000 by linarith only [localPay.2.2 zero])
    by_cases one : OneDeep.Eleven.h M P o = 1
    · simpa only [mixedUnits, ite_eq_right zero, ite_eq_left one, Nat.cast_ofNat] using
        (show weight M P o ≤ (97300:ℝ)/100000 by linarith only [localPay.2.1 one])
    · simpa only [mixedUnits, ite_eq_right zero, ite_eq_right one, Nat.cast_ofNat] using
        (show weight M P o ≤ (140200:ℝ)/100000 by linarith only [localPay.1])
  have costs := Finset.sum_le_sum (s := Finset.univ) (fun o _ => rates o)
  linarith only [need, costs]

end
end DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafMixed
