module

public import DiskCovering.N30.Lower.B18.K9.Shell.Dual.Ledger

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Dual.B18Actual.NineDual
open DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineDual (coefficients coreBill originalCorner originalJunction physical_inner shapeB sideBill sideFee triangleFee weightsAt)
open Root (upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open B16.StarFaceGeometry
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)} {hk : P.size=9}
variable (back : Bool) (T : Marking M P hk 2 (shapeB back)) (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram

def power (r : Fin 4) (i : Fin 3) : ℝ:=(coefficients back r i:ℝ)
def totalFee (back : Bool) (r : Fin 4) :=
  (∑i : Fin 9,sideFee back r (paint 2 (shapeB back) i))+(∑j,triangleFee back r j)

theorem side_charged (r : Fin 4) (i : Fin 9) (few : ears D≤1) :
    sideBill back T whole r i=deepBill T (power back r) (inside T whole i)+rimBill (outside T whole i):=by
  have shape : (2,shapeB back)∈([(2,3),(2,4),(3,3)] : List (Nat×Nat)):=by cases back <;> decide
  simp only [sideBill,deepBill,power,inside_charge T whole shape,rimBill,outside_sector T whole few]

theorem junction_charged (r j : Fin 4) :
    coreBill back T whole r j = deepBill T (power back r) (originalJunction back T whole j):=by
  have shape : (2,shapeB back)∈([(2,3),(2,4),(3,3)] : List (Nat×Nat)):=by cases back <;> decide
  unfold coreBill deepBill
  dsimp only
  congr 1
  by_cases h:j.val<3
  · let z : Fin 3:=⟨j.val,h⟩
    change _=depthCharge T (power back r) (originalJunction back T whole j)
    rw [originalJunction,dite_eq_left h, junction,listed_charge T whole shape]
    apply Finset.sum_congr rfl
    intro k _
    have small : 9+j.val<12:=by omega
    have gv : finRotate 3 z=z+1:=finRotate_apply _
    fin_cases k <;> simp [originalCorner,weightsAt,junctionLabel,Classification.EighteenFan.Dominant.Triangle.face,h,junctionSlot,small,
      power,deep_coeff,shell_coeff,z,gv]
  · have eq : j=3:=Fin.ext (by have hj:=j.isLt;omega)
    subst j
    rw [originalJunction,dite_eq_right (by decide),hub,listed_charge T whole shape]
    apply Finset.sum_congr rfl
    intro k _
    simp [originalCorner,weightsAt,hubLabel,Classification.EighteenFan.Dominant.Triangle.face,power,deep_coeff]

theorem split_central (F : M.diagram.Face→ℝ) :
    (∑i : Fin 13,F (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inl i)))=
      (∑i : Fin 9,F (inside T whole i))+(∑j : Fin 4,F (originalJunction back T whole j)):=by
  simp only [Fin.sum_univ_succ,inside,originalJunction,junction,junctionSlot,hub]
  norm_num; ring

theorem original_bill_eq (r : Fin 4) (hm : M.diagram.m=30) (hb : M.diagram.B=18) :
    (∑f∈layer D (Q D) 3,area f upperRadius)+(∑f∈layer D (Q D) 2,rimBill f)+
      (∑i,power back r i)*(2*Real.pi)=(∑i,sideBill back T whole r i)+(∑j,coreBill back T whole r j):=by
  have few:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars.at_most_one M hm hb
  have shape : (2,shapeB back)∈([(2,3),(2,4),(3,3)] : List (Nat×Nat)):=by cases back <;> decide
  let p:=power back r
  let c:=centralEquiv T whole hm hb shape few
  let e:=rimEquiv T whole hm hb shape few
  have inner : (∑i : Fin 13,deepBill T p (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace T whole (.inl i)))=
      ∑f∈layer D (Q D) 3,deepBill T p f:=
    (c.sum_comp (fun f=>deepBill T p f.val)).trans
      (Finset.sum_subtype (layer D (Q D) 3) (fun _=>Iff.rfl) (deepBill T p)).symm
  have outer : (∑i : Fin 9,rimBill (outside T whole i))=
      ∑f∈layer D (Q D) 2,rimBill f:=
    (e.sum_comp (fun f=>rimBill f.val)).trans
      (Finset.sum_subtype (layer D (Q D) 2) (fun _=>Iff.rfl) (fun f=>rimBill f)).symm
  simp_rw [side_charged back T whole r _ few,junction_charged back T whole r]
  rw [Finset.sum_add_distrib,outer]
  rw [split_central back T whole] at inner
  simp only [deepBill,Finset.sum_add_distrib,paid_angles] at inner
  simp only [deepBill,Finset.sum_add_distrib]
  dsimp only [p] at inner
  linarith only [inner]

include T whole in
theorem total_upper (r : Fin 4) (hm : M.diagram.m=30) (hb : M.diagram.B=18) :
    (∑f∈layer D (Q D) 3,area f upperRadius)+(∑f∈layer D (Q D) 2,rimBill f)+
      (∑i,power back r i)*(2*Real.pi)≤(totalFee back r:ℝ):=by
  rw [original_bill_eq back T whole r hm hb]
  exact physical_inner back T whole r (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars.at_most_one M hm hb)

include T whole in
theorem margins (r : Fin 4) (hm : M.diagram.m=30) (hb : M.diagram.B=18) :
    7.59*(2*Real.pi)-18*1.5968+(ears D:ℝ)*(2*1.5968-2.63)+
      ((1/2)+(∑i,power back r i))*(2*Real.pi)≤(totalFee back r:ℝ):=by
  have L:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineAnnulus.inner_lower M P whole hm hb
  have U:=total_upper back T whole r hm hb
  dsimp only [rimBill] at U
  linarith only [L,U]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Dual.B18Actual.NineDual
