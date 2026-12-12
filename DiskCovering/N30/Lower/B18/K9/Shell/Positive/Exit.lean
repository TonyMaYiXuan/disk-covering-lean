module

public import DiskCovering.N30.Lower.B18.K9.Shell.Positive.Outer
public import DiskCovering.N30.Lower.B18.K9.Shell.Equal.Remainder

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositiveExit
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open Classification.EighteenFan.OuterPairs B16.StarFaceGeometry B15.PositiveCells.ShellFan Ears.NinePath.Ring
open Equal.B18Actual.NineEqualChart Equal.B18Actual.NineEqualOriginal DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineDual Zero.B18Actual.NineDual Dual.B18Actual.NineDual Equal.B18Actual.NineEqualRemainder DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositiveFaces DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositiveAngles DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositiveOuter
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)} {hk : P.size=9}
variable (T : Marking M P hk 3 3) (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram

def adjustment (p : Bool) (u : Pose) := if p then 0.45*receiver T whole (sh u 0) else 0

theorem priced_angles (hm : M.diagram.m=30) (hb : M.diagram.B=18) (p : Bool) (u : Pose) :
    (∑r : Fin 22,∑v : Fin 12,rate (weight p u v)*angleAt (siteAt T v) (actual T whole r))=
      (((∑v,weight p u v:ℤ):ℝ)/10000)*(2*Real.pi)+adjustment T whole p u:=by
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,inner_angle T whole hm hb,mul_sub]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul]
  have all : (∑v : Fin 12,rate (weight p u v))=((∑v,weight p u v:ℤ):ℝ)/10000:=by
    simp only [rate,Int.cast_sum,Finset.sum_div]
  rw [all]
  have one (v : Fin 9) : rate (weight p u (Fin.castAdd 3 v))=
      if p ∧ v=sh u 0 then (-0.45:ℝ) else 0:=by
    have same : Fin.castAdd 3 v=Fin.ofNat 12 v.val:=Fin.ext (by simp [Fin.ofNat,Nat.mod_eq_of_lt (show v.val<12 by omega)])
    rw [same,shell_weight]
    split <;> norm_num [rate]
  have correction : (∑v : Fin 12,rate (weight p u v)*
      (if h:v.val<9 then receiver T whole ⟨v.val,h⟩ else 0))= -adjustment T whole p u:=by
    rw [Fin.sum_univ_add (a:=9) (b:=3)]
    have small (v : Fin 9) : (Fin.castAdd 3 v).val<9:=v.isLt
    have large (v : Fin 3) : ¬(Fin.natAdd 9 v).val<9:=by change ¬9+v.val<9;omega
    simp only [small,large,dite_true,dite_false,mul_zero,Finset.sum_const_zero,add_zero,one]
    cases p <;> simp [adjustment]
  rw [correction];ring

theorem earned (p : Bool) (u : Pose) (B : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Binding) (few : ears D≤1)
    (jumps : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole B) (marked : p=true → DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole (sh u 0)=4)
    (cut : ∀i : Fin 9,B.mark=i.val+1 → DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i=4) :
    ((∑i,gain p u i (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i):Nat):ℝ)/1000≤
      (∑i,credit T whole i)+adjustment T whole p u:=by
  let correction:=fun i : Fin 9=>if p ∧ i=sh u 0 then 0.45*receiver T whole i else 0
  have total : (∑i,correction i)=adjustment T whole p u:=by cases p <;> simp [correction,adjustment]
  rw [←total,←Finset.sum_add_distrib,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  by_cases c : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i=4
  · have pay:=four T whole i few c
    by_cases enter : p ∧ i=sh u 0
    · rw [gain, ite_eq_left c, ite_eq_left enter]
      dsimp only [correction]
      rw [ite_eq_left enter]
      norm_num at pay ⊢
      exact pay.2
    · rw [gain, ite_eq_left c, ite_eq_right enter]
      simp only [correction, enter, ite_false, add_zero]
      norm_num at pay ⊢
      exact pay.1
  have mark : ¬(p ∧ i=sh u 0):=fun eq=>c (eq.2 ▸ marked eq.1)
  have simple (j : Fin (width M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val))) : jump M P whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val) j=1:=by
    rw [jumps i j,ite_eq_right (fun eq=>c (cut i eq.1))]
  by_cases t : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i=3
  · have h:=three T whole i few t simple
    rw [gain, ite_eq_right c, ite_eq_left t]
    simp only [correction, mark, ite_false, add_zero]
    norm_num at h ⊢
    exact h
  · simpa [gain,c,t,correction,mark] using ordinary T whole i few simple

include T whole in
theorem excluded (hm : M.diagram.m=30) (hb : M.diagram.B=18) : False:=by
  obtain ⟨B,_,jumps,_,go⟩:=Equal.B18Actual.NineEqualRemainder.necessary M P hk whole hb T hm
  let k:=Equal.B18Actual.NineEqualRemainder.input M P hk whole T B
  let p:=portRate k
  let u:=heading k
  have mode : paidFour k=true:=(Bool.and_eq_true_iff.mp go).1
  obtain ⟨stamped,cut,limit⟩:=of_decide_eq_true mode
  have read : Unequal.B18Actual.NineUnequal.width k=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole:=by
    funext i
    dsimp only [Unequal.B18Actual.NineUnequal.width,k,Equal.B18Actual.NineEqualRemainder.input]; rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  rw [read] at stamped cut limit
  have deposits:=earned T whole p u B (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars.at_most_one M hm hb) jumps stamped cut
  have lower:=annulus T whole hm hb
  have upper:=Finset.sum_le_sum (s:=Finset.univ) (fun r _=>DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositiveFaces.one T whole hm hb p u r)
  simp only [Finset.sum_add_distrib,priced_angles T whole hm hb,all_edges,add_zero,←Finset.sum_div,←Int.cast_sum] at upper
  let c:=((∑v,weight p u v:ℤ):ℝ)/10000
  change _+(c*(2*Real.pi)+adjustment T whole p u)≤(DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositiveFaces.mass p u:ℝ)/1000000 at upper
  obtain ⟨pos,cap⟩:=bound p u
  have pp : 0<8.65+c:=by
    have h := Rat.cast_lt (K := ℝ).mpr pos
    push_cast at h
    dsimp only [c]
    norm_num at h ⊢
    linarith only [h]
  have strict : (DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositiveFaces.mass p u:ℝ)/1000000 <
      (8.65+c)*(2*3.141592)-18*1.829+(if p then 2.575 else 2.078):=by
    dsimp only [c]
    rcases Bool.eq_false_or_eq_true p with hp | hp <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at cap ⊢
    · have h := Rat.cast_lt (K := ℝ).mpr cap
      push_cast at h
      norm_num at h ⊢
      linarith only [h]
    · have h := Rat.cast_lt (K := ℝ).mpr cap
      push_cast at h
      norm_num at h ⊢
      linarith only [h]
  have gap:=mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left Real.pi_gt_d6 (by norm_num : (0:ℝ)<2)) pp
  have gain0 : (if p then 2.575 else 2.078:ℝ)≤((∑i,gain p u i (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i):Nat):ℝ)/1000:=by
    change (if p then 2575 else 2078)≤∑i,gain p u i (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i) at limit
    have realLimit : ((if p then 2575 else 2078 : Nat):ℝ) ≤ ((∑i,gain p u i (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i):Nat):ℝ):=by exact_mod_cast limit
    rcases Bool.eq_false_or_eq_true p with hp | hp <;> simp only [hp, Bool.false_eq_true, ↓reduceIte] at realLimit ⊢ <;> norm_num at realLimit ⊢ <;> linarith only [realLimit]
  linarith only [gain0,deposits,lower,upper,strict,gap]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositiveExit
