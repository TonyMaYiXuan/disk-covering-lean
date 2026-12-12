module

public import DiskCovering.N30.Lower.B18.K10.Bare.Eight.Exit
public import DiskCovering.N30.Lower.B18.K10.Bare.UnequalZero
meta import DiskCovering.N30.Lower.B18.K10.Bare.Eight.Exit
meta import DiskCovering.N30.Lower.B18.K10.Bare.UnequalZero

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Equal.B18Actual.TenBareEqualClose

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open Fixed.B18Actual.TenBareFixedPlan DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFullSupply DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSupply DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareZeroWords
open scoped BigOperators

def shape (s : Fin 10) (w : List Nat) :=
  let t:=s+5
  let p:=w.getD s.val 0
  let q:=w.getD t.val 0
  let k:=nThree w
  decide ((∀i : Fin 10,i≠s → i≠t → 0<w.getD i.val 0) ∧ (p≠0 ∨ q≠0) ∧
    1≤k ∧ (p=0 ∨ q=0 → k≤3) ∧ (p≠0 → q≠0 → k≤2) ∧ (p=3 ∨ q=3 → k≤2) ∧ (p≠3 ∨ q≠3))

set_option maxRecDepth 300000 in
private theorem spellings (s : Fin 10) : DiskCovering.N30.Lower.B18.K10.Bare.Equal.B18Actual.TenBareEqualWords.explore
    (fun w=> !shape s w || DiskCovering.N30.Lower.B18.K10.Bare.Equal.B18Actual.TenBareEqualWords.selected s w) 10 18 []=true:=by
  revert s; native_decide

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem empty_bound : (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 4 4).checkAll (Marked.B18Actual.TenMarkedZeroSlots.anchors 4748)=true:=by
  native_decide

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem interior_slots_checked :
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 4 4).checkAll (fun v=>(Finset.univ : Finset (Fin 10)).checkAll
      (fun i=>decide (Marked.B18Actual.TenMarkedZeroSlots.degree (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center v) i=2 ∨ i=v.left ∨ i=v.right)))=true:=by
  native_decide

private theorem interior_slots (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (on : c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 4 4)
    (z : Fin 10) : Marked.B18Actual.TenMarkedZeroSlots.degree (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) z=2 ∨ z=c.left ∨ z=c.right:=by
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp ((Finset.checkAll_eq_true _ _).mp interior_slots_checked c on) z (Finset.mem_univ _))

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb in
theorem original (hm : M.diagram.m=30) (a : T.a=4) (b : T.b=4) (zero : ears D=0)
    (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (on : c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices T.a T.b)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (port_count : ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) c.left=3 ∨ ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) c.right=3 → tripleCount W≤2)
    (separated : ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) c.left≠3 ∨ ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) c.right≠3)
    (ordinary : ∀z : Fin 10,((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) z=0 → z≠c.left → z≠c.right → tripleCount W=1 →
      ∀p : Fin 10,p=c.left ∨ p=c.right → p≠z+1 → p≠z-1 → ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) p≤1) : False:=by
  let alt : (T.a=3 ∧ T.b=5) ∨ (T.a=4 ∧ T.b=4):=Or.inr ⟨a,b⟩
  have layout:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare_center T.a T.b alt c on
  have center : base 5 c.left=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y:=by
    simpa [base,a] using ((congrArg DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center layout).symm.trans src)
  have port:c.right=c.left+5:=by simpa [DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare,a] using congrArg DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code.right layout
  obtain ⟨small,atLeast,_⟩:=facts M T hb hm alt zero
  have on44 : c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 4 4:=by simpa [a,b] using on
  have interior (i : Fin 10) (l : i≠c.left) (r : i≠c.right) : 0<((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i:=by
    by_contra! e
    have empty:((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i=0:=by omega
    have few:tripleCount W=1:=by
      by_contra other
      have amount:=total_gain M T zero
      have negate:=Marked.B18Actual.TenMarkedZeroSlots.selected M T hb hm c src i empty 4748 (by omega)
        (Bool.and_eq_true_iff.mp ((Finset.checkAll_eq_true _ _).mp empty_bound c on44)).2
      exact ((interior_slots c on44 i).resolve_left negate).elim l r
    exact Eight.B18Actual.TenBareEight.original M T hb hm a b zero c on src few i empty l r (ordinary i empty l r few)
  have atMostOne : ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) c.left≠0 ∨ ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) c.right≠0:=by
    by_cases e:((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) c.left=0
    · exact Or.inr (fun h=>Ports.B18Actual.TenBareTwoPorts.original M T hb hm alt c on src e h interior)
    · exact Or.inl e
  have single (back : Bool) (empty : ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) (frame c.left 5 back)=0)
      (full : ∀i∈active (some (frame c.left 5 back)),0<((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) i) : tripleCount W≤3:=by
    by_contra! many
    exact DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareZeroCounts.equal_port M T hb hm c.left center zero back empty full many
  have oneBound : ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) c.left=0 ∨ ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) c.right=0 → tripleCount W≤3:=by
    rintro (left|right)
    · apply single false (by simpa [frame] using left)
      intro i mem
      have diff:i≠c.left:=by simpa [active,frame] using mem
      rcases eq_or_ne i c.right with rfl|r
      · exact Nat.pos_of_ne_zero (atMostOne.resolve_left (fun ne => ne left))
      · exact interior i diff r
    · have e:c.right=frame c.left 5 true:=by simpa [frame] using port
      apply single true (by simpa only [←e] using right)
      intro i mem
      have diff:i≠c.right:=by simpa [active,←e] using mem
      rcases eq_or_ne i c.left with rfl|l
      · exact Nat.pos_of_ne_zero (atMostOne.resolve_right (fun ne => ne right))
      · exact interior i l diff
  have fullBound (left : ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) c.left≠0) (right : ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole).width) c.right≠0) : tripleCount W≤2:=by
    by_contra! many
    apply DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareZeroCounts.equal_positive M T hb hm c.left center zero _ many
    intro i
    by_cases l:i=c.left
    · simpa [l] using Nat.pos_of_ne_zero left
    by_cases r:i=c.right
    · simpa [r] using Nat.pos_of_ne_zero right
    exact interior i l r
  have proper:shape c.left ((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps)=true:=by
    apply decide_eq_true
    change (∀i : Fin 10,i≠c.left → i≠c.left+5 → 0<((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps.getD) i.val 0) ∧ _
    simp only [←port,←width M T zero,count M T zero]
    exact ⟨interior,atMostOne,atLeast,oneBound,fullBound,port_count,separated⟩
  obtain ⟨len,sum,_⟩:=Planar.B18Actual.MeasuredRing.budget M T.P T.ten T.whole hb hm T.ears_max T.tag
  have val:=DiskCovering.N30.Lower.B18.K10.Bare.Equal.B18Actual.TenBareEqualWords.covers _ [] ((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps) small (by rw [len,sum];exact spellings c.left)
  have matchWord:DiskCovering.N30.Lower.B18.K10.Bare.Equal.B18Actual.TenBareEqualWords.selected c.left ((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps)=true:=by simpa [proper] using val
  exact DiskCovering.N30.Lower.B18.K10.Bare.Equal.B18Actual.TenBareEqualWords.excluded M T hm hb a b c on src (T.tag_ear.mpr zero) ((Planar.B18Actual.MeasuredRing.measured (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole) T.tag).steps) rfl small matchWord

end
end DiskCovering.N30.Lower.B18.K10.Bare.Equal.B18Actual.TenBareEqualClose
