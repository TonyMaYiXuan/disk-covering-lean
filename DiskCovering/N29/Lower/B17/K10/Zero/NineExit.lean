module

public import DiskCovering.N29.Lower.B17.K10.Zero.JointRows
public import DiskCovering.N29.Lower.B17.K10.DeepRimExit
public import DiskCovering.N29.Lower.B15.Four.AngleSimplex
public import DiskCovering.Exact.Interval.RationalTrig50
meta import DiskCovering.N29.Lower.B17.K10.Zero.JointRows
meta import DiskCovering.N29.Lower.B17.K10.DeepRimExit
meta import DiskCovering.N29.Lower.B15.Four.AngleSimplex
meta import DiskCovering.Exact.Interval.RationalTrig50

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (check checked original raw)
open Geometry.Basic (dot)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver Residual.Receiver00 Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse (R xy det poly pair own sh oa)
open scoped Classical BigOperators
noncomputable section
variable {r : ℝ}
theorem total_bill (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r) (Z : Placement _ U) (P : Budget U)
    (hr : 0≤r) (cap : r≤(q:ℝ)) (aud : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.audit (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds)=true) :
    let m:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
    value Z.z (original i m)≤(bill i m:ℝ)-(scale:ℝ)*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.chargedFloor:ℝ):=by
  let g:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i;let m:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short g) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
  have hAt (j : Slot) : Z.z (oa j)=U.points j.val:=Z.hands j
  have hc:Z.z∘oa=fun j=>U.points j.val:=funext hAt
  have base:value Z.z ringCharge=Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.charge (fun j=>U.points j.val):=by
    simp only [ringCharge,value_append,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.poly_eval,hc,value_all,value_weight,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.sq,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,hAt,
      DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.area,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.charge,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    ring
  have card (t : Pay) : (funding i t:ℝ)*value Z.z (form i m (kind t))-value Z.z (discount (kind t) (funding i t))≤
      (funding i t:ℝ)*(cost i m (kind t):ℝ):=by
    have pos:(0:ℝ)≤(funding i t:ℝ):=by exact_mod_cast unsigned i (Fin.castAdd 88 t) t.isLt
    have h:=mul_le_mul_of_nonneg_left (basis_bill U Z P hr cap aud (kind t)) pos
    linarith only [h,discount_nonnegative Z.z (kind t) (funding i t)]
  have ineq:=Finset.sum_le_sum (s:=Finset.univ) (fun t _=>card t)
  have constant:=mul_le_mul_of_nonneg_left P.directions.base (show 0≤(scale:ℝ) by norm_num [scale])
  change value Z.z (original i m)≤_
  simp only [original,value_append,value_weight,value_all,value_one,xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Z.auxiliary,Rat.cast_intCast,
    Rat.cast_neg,Rat.cast_one,neg_one_mul,←sub_eq_add_neg,tail_pay U Z P.sites,base,bill,Rat.cast_add,Rat.cast_sum,Rat.cast_mul]
  have zero:dot (0,0) (0,0)=0:=by norm_num [dot]
  rw [zero,add_zero];linarith only [ineq,constant]

theorem fixed (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) r) (P : Budget U) (hr : 0≤r) (cap : r≤(q:ℝ)) :
    certificate i=false:=by
  cases c:certificate i with
  | false=>rfl
  | true=>
    let m := DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)) DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
    change (decide (named (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) ∧ bill i m<scale*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.chargedFloor) &&
      (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.audit m && B15.Classification.OriginalHermitian.check (original i m))) = true at c
    obtain ⟨cheap,tests⟩:=Bool.and_eq_true_iff.mp c
    have prices : named (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i) ∧ bill i m<scale*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.chargedFloor := of_decide_eq_true cheap
    obtain ⟨geo,price⟩ := prices
    obtain ⟨audit,pd⟩:=Bool.and_eq_true_iff.mp tests
    obtain ⟨Z⟩:=place U geo
    have val:=B15.Classification.OriginalHermitian.nonnegative pd Z.z;have budget:=total_bill i U Z P hr cap audit
    have bound:(bill i m:ℝ)<(scale:ℝ)*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.chargedFloor:ℝ):=by exact_mod_cast price
    linarith only [val,budget,bound]
def ticket (c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell) (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) :=(List.finRange 4).all (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked c) && certificate i
theorem pure (c : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Cell) (i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id) {g : Shell→Nat} (id : g=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i)
    (U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (hr : 0≤r) (cap : r≤(q:ℝ)) (sites : SiteCosts U) (paid : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.Paid U)
    (a : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Costs U i) (mm : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments.Charges U) (dirs : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.Prices U) (lower : (target:ℝ)*(q:ℝ)^2<complement U)
    (ps : ∀ k,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked c k=true→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.raw k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get k:ℝ)*r^2) : ticket c i=false:=by
  subst g;unfold ticket
  cases good:(List.finRange 4).all (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked c) with
  | false=>rfl
  | true=>simp only [Bool.true_and];exact fixed i U ⟨sites,paid,a,mm,dirs,lower,fun k=>ps k (List.all_eq_true.mp good k (by simp))⟩ hr cap
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (checked raw)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
structure Located (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends toJointPaths : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.Supplied D Q hb cover where
  original_direct : (origins D hb).card=0 →
    let C:=toJointPaths.toCoordinates
    ∃ i : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id,∃ p : Central.Classification.SeventeenCentral.Catalog.Pose,∃ s b,
      width C.cumulative p=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i ∧ (∀ j,width C.cumulative C.pose j=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.g i (perm s b j)) ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.dispatch C i ∧
      (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i≤1→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.OuterRods.fixed i=false) ∧ (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=2→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.CommonResponse.ticket C.key i=false) ∧
      (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.gate i=3→0<address i ∧ address i≤762 ∧ ticket C.key i=false) ∧
      ∃ U : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical (width C.cumulative p) r,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Crossed.Paid U ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Placed C p U ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.Costs U i ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Moments.Charges U ∧
        DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.Prices U ∧ SiteCosts U ∧ (target:ℝ)*(q:ℝ)^2<complement U ∧
        ∀ k : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.Port,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.checked C.key k=true→DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.raw k (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.shellPoint U)≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Ports.den.get k:ℝ)*r^2

theorem original_direct (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (stock : Nonempty (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.Supplied D Q hb cover)) :
    Nonempty (Located D Q hb cover):=by
  obtain ⟨R⟩:=stock;refine ⟨⟨R,?_⟩⟩;intro none
  let C:=R.toCoordinates
  obtain ⟨i,p,s,b,e,w,src,prior,common,U,paid,loc,area,mom,dir,ports⟩:=R.original_windows none
  have sites:=site_costs C p M coarse cap U loc
  have lower : (target:ℝ)*(q:ℝ)^2<complement U := by
    simpa only [target,q,Rat.cast_div,Rat.cast_ofNat] using
      inner_price C p (Finset.card_eq_zero.mp none) M A hn coarse cap U loc
  refine ⟨i,p,s,b,e,w,src,prior,common,fun gate=>?_,U,paid,loc,area,mom,dir,sites,lower,ports⟩
  have bound:=(index_bound.2 i).mp gate
  exact ⟨bound.1,index_bound.1 ▸ bound.2,pure C.key i e U M.covering.1 cap sites paid area mom dir lower ports⟩
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.DeepRim
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim (Edge chords chords_sound clipped_turns original_edge)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (innerRows)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OriginalArea B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open Bridge.Classification.SeventeenBridgeCorner DiskCovering.Exact.Interval
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17}

def slope : ℚ:=8637/1000
def maximum : ℚ:=16922/10000
def amount : ℚ:=51/2
theorem cash : chords slope maximum false ⟨0,1⟩ 16=true ∧ amount<2*slope*(314159/100000)-17*maximum:=by native_decide

theorem area (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hb : (positiveOwners d).card=17) (hn : n=29)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (none : origins D hb=∅) : (amount:ℝ)<∑ f∈innerRows D,DiskCovering.N29.Lower.Classification.OriginalArea.area T d f :=by
  let s:=origins D hb;let K:=K11.Classification.SeventeenEleven.Ear.Many.kept s;let o:=ownerAt D hb
  let v:=fun i : Slot=>wedge d (o i) (o (K11.Classification.SeventeenEleven.Ear.Many.next s i))
  let a:=DiskCovering.N29.Lower.Classification.OriginalArea.area T d
  have short : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ edge=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le edge
  have two:=(enumerate D hb P A short).1
  obtain ⟨E⟩:=K11.Classification.SeventeenEleven.Ear.Many.packet D hb two
  let f:=K11.Classification.SeventeenEleven.Ear.Many.face E
  have listed:=all_faces D hb E two (outer_count D hb P A short)
  have total : (∑ i∈K,a (f i))=∑ h∈row D 2,a h :=by rw [←listed,Finset.sum_image (face_injective E)]
  have size:K.card=17:=by have h:=K11.Classification.SeventeenEleven.Ear.Many.size s;change K.card+s.card=17 at h;simpa [s,none] using h
  have single (i : Slot) (live : i∈K) : (slope:ℝ)*K11.Classification.SeventeenEleven.Ear.Many.advance D hb i-v i+a (f i)≤maximum:=by
    obtain ⟨h,m,x,edge,turn,line⟩:=original_edge M coarse cap E T pos i live
    have bare : Edge false h m x (a (f i)):=by simpa [none,a,f] using edge
    have lengthBound : Contains ⟨0,1⟩ h := by simpa only [Contains,Rat.cast_zero,Rat.cast_one] using And.intro bare.h0 bare.h1
    have bound:=chords_sound bare lengthBound 16 cash.1
    rw [turn,line] at bound;exact bound.le
  have paid:=Finset.sum_le_sum (s:=K) (fun i mem=>single i mem)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,total,Finset.sum_const,size,nsmul_eq_mul] at paid
  have bound:=graded_area D hb two T pos
  change (∑ i∈K,v i)=(∑ f∈row D 0,a f)+(∑ f∈row D 1,a f)+(∑ f∈row D 2,a f) at bound
  have dis:Disjoint (row D 0) (row D 1):=Finset.disjoint_left.mpr (fun f l h=>by
    have p:=(Finset.mem_filter.mp l).2;have q:=(Finset.mem_filter.mp h).2;omega)
  have times:=mul_le_mul_of_nonneg_left (clipped_turns D hb M) (show 0≤(slope:ℝ) by norm_num [slope])
  have pi:314159/100000<(Real.pi:ℝ):=by linarith only [Real.pi_gt_d6]
  have ppi:=mul_lt_mul_of_pos_left pi (show 0<2*(slope:ℝ) by norm_num [slope])
  have actual : (amount:ℝ)<2*(slope:ℝ)*(314159/100000)-17*(maximum:ℝ):=by
    have h := (Rat.cast_lt (K:=ℝ)).2 cash.2
    push_cast at h
    exact h
  rw [innerRows,Finset.sum_union dis]
  change (amount:ℝ)<(∑ f∈row D 0,a f)+(∑ f∈row D 1,a f)
  change (slope:ℝ)*(2*Real.pi)≤(slope:ℝ)*(∑ i∈K,K11.Classification.SeventeenEleven.Ear.Many.advance D hb i) at times
  norm_num only [Nat.cast_ofNat] at paid
  linarith only [paid,bound,times,ppi,actual]
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.DeepRim

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.NineArea
def cores : Array Nat:=#[439,441,445,457,466,468]
def tips : Array Nat:=#[0,1,2,0,2,10,0,9,10,2,3,10,3,4,10,4,5,10,5,6,10,6,7,10,7,8,11,7,10,11,8,9,11,9,10,11,0,1,12,1,2,13,2,3,14,3,4,15,4,5,16,5,6,17,6,7,18,7,8,19,8,9,20,9,0,21,0,1,2,0,2,10,0,9,10,2,3,10,3,4,10,4,5,10,5,6,10,6,7,11,6,10,11,7,8,11,8,9,10,8,10,11,0,1,12,1,2,13,2,3,14,3,4,15,4,5,16,5,6,17,6,7,18,7,8,19,8,9,20,9,0,21,0,1,2,0,2,10,0,9,10,2,3,10,3,4,10,4,5,10,5,6,11,5,10,11,6,7,11,7,8,10,7,10,11,8,9,10,0,1,12,1,2,13,2,3,14,3,4,15,4,5,16,5,6,17,6,7,18,7,8,19,8,9,20,9,0,21,0,1,2,0,2,10,0,9,10,2,3,11,2,10,11,3,4,11,4,5,10,4,10,11,5,6,10,6,7,10,7,8,10,8,9,10,0,1,12,1,2,13,2,3,14,3,4,15,4,5,16,5,6,17,6,7,18,7,8,19,8,9,20,9,0,21,0,1,2,0,2,10,0,9,10,2,3,11,2,10,11,3,4,11,4,5,11,5,6,11,6,7,11,7,8,11,8,9,11,9,10,11,0,1,12,1,2,13,2,3,14,3,4,15,4,5,16,5,6,17,6,7,18,7,8,19,8,9,20,9,0,21,0,1,10,0,9,10,1,2,10,2,3,10,3,4,10,4,5,10,5,6,10,6,7,11,6,10,11,7,8,11,8,9,11,9,10,11,0,1,12,1,2,13,2,3,14,3,4,15,4,5,16,5,6,17,6,7,18,7,8,19,8,9,20,9,0,21]
def rates : Array Int:=#[174303,-27286,174479,-27659,174064,-27706,174823,-27115,-28144,172655,187219,-8643]
def edges : Array Int:=#[10101,25885,10101,-3098,-2687,-25885,4750,2687,-20649,1568,3098,-20809,-919,-1568,-22296,1430,919,-21616,-2094,-1430,-22637,5337,2094,-20583,178,24042,6009,323,-24042,-5337,24186,-178,6277,-323,-24186,-4750,0,0,-10101,0,0,-10101,0,0,20809,0,0,22296,0,0,21616,0,0,22637,0,0,20583,0,0,-6009,0,0,-6277,0,0,20649,10220,25467,10220,-1565,-674,-25467,-1848,674,-22094,865,1565,-21616,376,-865,-21883,-2333,-376,-22296,5042,2333,-20576,13,24070,5964,-271,-24070,-5042,24131,-13,5964,1848,5459,-20537,271,-24131,-5459,0,0,-10220,0,0,-10220,0,0,21616,0,0,21883,0,0,22296,0,0,20576,0,0,-5964,0,0,-5964,0,0,20537,0,0,22094,10101,25885,10101,-3186,-3186,-25885,2479,3186,-20537,2652,3186,-20537,-2228,-2652,-22408,5222,2228,-20537,0,24044,5964,0,-24044,-5222,24044,0,5964,2228,5222,-20537,0,-24044,-5222,-2479,-2228,-22296,0,0,-10101,0,0,-10101,0,0,20537,0,0,22408,0,0,20537,0,0,-5964,0,0,-5964,0,0,20537,0,0,22296,0,0,20537,10557,24321,10557,4703,1366,-24321,-723,-1366,-22296,-126,24240,6292,-369,-24240,-4703,24136,126,6103,2036,5349,-20704,369,-24136,-5349,-1374,-2036,-22731,1116,1374,-21616,-723,-1116,-22296,723,723,-21877,0,0,-10557,0,0,-10557,0,0,-6292,0,0,-6103,0,0,20704,0,0,22731,0,0,21616,0,0,22296,0,0,21877,0,0,22296,-1913,-5959,-1913,23794,-120,5959,23832,120,5725,2528,5220,-20537,-70,-5220,-23794,-895,-2528,-22296,297,895,-21616,-297,-297,-22012,895,297,-21616,-2433,-895,-22296,5320,2433,-20537,70,-5320,-23832,0,0,1913,0,0,1913,0,0,20537,0,0,22296,0,0,21616,0,0,22012,0,0,21616,0,0,22296,0,0,20537,0,0,-5725,939,939,-23398,-1590,-939,-24113,-939,-939,-24113,939,939,-23398,-939,-939,-24113,939,939,-23398,-1590,-939,-24113,8010,24798,7970,52,-24798,1590,-8010,-8010,-2392,24798,8010,7970,-52,-24798,1590,0,0,23398,0,0,24113,0,0,23398,0,0,24113,0,0,23398,0,0,24113,0,0,-7970,0,0,2392,0,0,-7970,0,0,24113]
def fees : Array Int:=#[73,55509,63,9955,37563,19450,41790,63,85786,85785,85787,85785,162282,162282,79435,76767,77979,76185,79842,148741,149617,79723,73,42367,32539,19038,29730,38260,63,86959,86960,86957,317,86957,162688,162688,77979,77498,76767,79855,148594,148594,79925,77117,73,57702,6134,5532,46327,63,87105,87104,87105,63,87104,45523,162282,162282,79925,76575,79925,148594,148594,79925,76767,79925,73,11554,35794,85250,85250,85249,63,85248,41180,18576,34907,22681,163839,163839,149666,149048,79624,76024,77979,76767,77509,76767,159616,88481,88481,63,88480,42057,24691,31624,24691,41720,63,88480,124286,124286,79925,76767,77979,77265,77979,76767,79925,147812,14891,31665,29356,14891,29356,14891,31665,27224,28668,194419,27224,29030,74887,73721,74887,73721,74887,73721,155152,122877,155152,73721]
def sinLo : Array Int:=#[-1,4906767,9801714,14673047,19509032,24298017,29028467,33688985,38268343,42755509,47139673,51410274,55557023,59569930,63439328,67155895,70710678,74095112,77301045,80320753,83146961,85772861,88192126,90398929,92387953,94154406,95694033,97003125,98078528,98917650,99518472,99879545,99999999,99879545,99518472,98917650,98078528,97003125,95694033,94154406,92387953,90398929,88192126,85772861,83146961,80320753,77301045,74095112,70710678,67155895,63439328,59569930,55557023,51410274,47139673,42755509,38268343,33688985,29028467,24298017,19509032,14673047,9801714,4906767,-1,-4906768,-9801715,-14673048,-19509033,-24298018,-29028468,-33688986,-38268344,-42755510,-47139674,-51410275,-55557024,-59569931,-63439329,-67155896,-70710679,-74095113,-77301046,-80320754,-83146962,-85772862,-88192127,-90398930,-92387954,-94154407,-95694034,-97003126,-98078529,-98917651,-99518473,-99879546,-100000001,-99879546,-99518473,-98917651,-98078529,-97003126,-95694034,-94154407,-92387954,-90398930,-88192127,-85772862,-83146962,-80320754,-77301046,-74095113,-70710679,-67155896,-63439329,-59569931,-55557024,-51410275,-47139674,-42755510,-38268344,-33688986,-29028468,-24298018,-19509033,-14673048,-9801715,-4906768,-1]
def sinHi : Array Int:=#[1,4906768,9801715,14673048,19509033,24298018,29028468,33688986,38268344,42755510,47139674,51410275,55557024,59569931,63439329,67155896,70710679,74095113,77301046,80320754,83146962,85772862,88192127,90398930,92387954,94154407,95694034,97003126,98078529,98917651,99518473,99879546,100000001,99879546,99518473,98917651,98078529,97003126,95694034,94154407,92387954,90398930,88192127,85772862,83146962,80320754,77301046,74095113,70710679,67155896,63439329,59569931,55557024,51410275,47139674,42755510,38268344,33688986,29028468,24298018,19509033,14673048,9801715,4906768,1,-4906767,-9801714,-14673047,-19509032,-24298017,-29028467,-33688985,-38268343,-42755509,-47139673,-51410274,-55557023,-59569930,-63439328,-67155895,-70710678,-74095112,-77301045,-80320753,-83146961,-85772861,-88192126,-90398929,-92387953,-94154406,-95694033,-97003125,-98078528,-98917650,-99518472,-99879545,-99999999,-99879545,-99518472,-98917650,-98078528,-97003125,-95694033,-94154406,-92387953,-90398929,-88192126,-85772861,-83146961,-80320753,-77301045,-74095112,-70710678,-67155895,-63439328,-59569930,-55557023,-51410274,-47139673,-42755509,-38268343,-33688985,-29028467,-24298017,-19509032,-14673047,-9801714,-4906767,1]
def cosLo : Array Int:=#[99999999,99879545,99518472,98917650,98078528,97003125,95694033,94154406,92387953,90398929,88192126,85772861,83146961,80320753,77301045,74095112,70710678,67155895,63439328,59569930,55557023,51410274,47139673,42755509,38268343,33688985,29028467,24298017,19509032,14673047,9801714,4906767,-1,-4906768,-9801715,-14673048,-19509033,-24298018,-29028468,-33688986,-38268344,-42755510,-47139674,-51410275,-55557024,-59569931,-63439329,-67155896,-70710679,-74095113,-77301046,-80320754,-83146962,-85772862,-88192127,-90398930,-92387954,-94154407,-95694034,-97003126,-98078529,-98917651,-99518473,-99879546,-100000001,-99879546,-99518473,-98917651,-98078529,-97003126,-95694034,-94154407,-92387954,-90398930,-88192127,-85772862,-83146962,-80320754,-77301046,-74095113,-70710679,-67155896,-63439329,-59569931,-55557024,-51410275,-47139674,-42755510,-38268344,-33688986,-29028468,-24298018,-19509033,-14673048,-9801715,-4906768,-1,4906767,9801714,14673047,19509032,24298017,29028467,33688985,38268343,42755509,47139673,51410274,55557023,59569930,63439328,67155895,70710678,74095112,77301045,80320753,83146961,85772861,88192126,90398929,92387953,94154406,95694033,97003125,98078528,98917650,99518472,99879545,99999999]
def cosHi : Array Int:=#[100000001,99879546,99518473,98917651,98078529,97003126,95694034,94154407,92387954,90398930,88192127,85772862,83146962,80320754,77301046,74095113,70710679,67155896,63439329,59569931,55557024,51410275,47139674,42755510,38268344,33688986,29028468,24298018,19509033,14673048,9801715,4906768,1,-4906767,-9801714,-14673047,-19509032,-24298017,-29028467,-33688985,-38268343,-42755509,-47139673,-51410274,-55557023,-59569930,-63439328,-67155895,-70710678,-74095112,-77301045,-80320753,-83146961,-85772861,-88192126,-90398929,-92387953,-94154406,-95694033,-97003125,-98078528,-98917650,-99518472,-99879545,-99999999,-99879545,-99518472,-98917650,-98078528,-97003125,-95694033,-94154406,-92387953,-90398929,-88192126,-85772861,-83146961,-80320753,-77301045,-74095112,-70710678,-67155895,-63439328,-59569930,-55557023,-51410274,-47139673,-42755509,-38268343,-33688985,-29028467,-24298017,-19509032,-14673047,-9801714,-4906767,1,4906768,9801715,14673048,19509033,24298018,29028468,33688986,38268344,42755510,47139674,51410275,55557024,59569931,63439329,67155896,70710679,74095113,77301046,80320754,83146962,85772862,88192127,90398930,92387954,94154407,95694034,97003126,98078529,98917651,99518473,99879546,100000001]
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.NineArea

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.NineArea
open DiskCovering.Exact.Interval DiskCovering.Exact.Interval.RationalTrig50
open Fin.NatCast
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh
abbrev Core:=Fin 6
abbrev Face:=Fin 22
abbrev Vertex:=Fin 22
abbrev Axis:=Fin 3
abbrev Node:=Fin 129
def priceScale : ℚ:=100000
def tickScale : ℚ:=100000000
def label (c : Core) (f : Face) (a : Axis) : Vertex:=tips.getD (66*c.val+3*f.val+a.val) 0
def price (c : Core) (v : Vertex) : ℚ:=
  if v=10 then (rates.getD (2*c.val) 0:ℚ)/priceScale else if v=11 then (rates.getD (2*c.val+1) 0:ℚ)/priceScale else 0
def twin (c : Core) (f : Face) (a : Axis) : ℚ:=(edges.getD (66*c.val+3*f.val+a.val) 0:ℚ)/priceScale
def wall (c : Core) (f : Face) : ℚ:=(fees.getD (22*c.val+f.val) 0:ℚ)/priceScale
def angle (i : Node) : ℚ:=2*i.val/128
def sinBox (i : Node) : Bounds:=⟨(sinLo.getD i.val 0:ℚ)/tickScale,(sinHi.getD i.val 0:ℚ)/tickScale⟩
def cosBox (i : Node) : Bounds:=⟨(cosLo.getD i.val 0:ℚ)/tickScale,(cosHi.getD i.val 0:ℚ)/tickScale⟩
theorem trigs : ∀ i : Node,checkSinPi (angle i) (sinBox i)=true ∧ checkCosPi (angle i) (cosBox i)=true:=by native_decide

def pick (u : ℚ) (b : Bounds) := if 0≤u then u*b.hi else u*b.lo
theorem picked (u : ℚ) (b : Bounds) {v : ℝ} (h : Contains b v) : (u:ℝ)*v≤(pick u b:ℝ):=by
  by_cases pos:0≤u
  · simpa only [pick,ite_eq_left pos,Rat.cast_mul] using mul_le_mul_of_nonneg_left h.2 (by exact_mod_cast pos : 0≤(u:ℝ))
  · simpa only [pick,ite_eq_right pos,Rat.cast_mul] using mul_le_mul_of_nonpos_left h.1 (by exact_mod_cast le_of_not_ge pos : (u:ℝ)≤0)
def rateAt (c : Core) (f : Face) (a : Axis):=price c (label c f a)
def sample (p m : ℚ) (i : Node) : ℤ:=
  ⌈tickScale*((sinBox i).hi/2+pick (2*m) (cosBox i)-2*m+pick (-p*i.val/128) piBounds)⌉
noncomputable def term (p m θ : ℝ) :=Real.sin (2*θ)/2+2*m*Real.cos (2*θ)-2*m-p*θ
theorem at_sample (p m : ℚ) (i : Node) :
    term (p:ℝ) (m:ℝ) (i.val*(Real.pi/128))≤(sample p m i:ℝ)/(tickScale:ℝ):=by
  have s:=(checkSinPi_sound (trigs i).1).2
  have c:=picked (2*m) (cosBox i) (checkCosPi_sound (trigs i).2)
  have π:=picked (-p*i.val/128) piBounds piBounds_contains
  have fill:tickScale*((sinBox i).hi/2+pick (2*m) (cosBox i)-2*m+pick (-p*i.val/128) piBounds)≤(sample p m i:ℚ):=Int.le_ceil _
  have fee:(tickScale:ℝ)*(((sinBox i).hi:ℝ)/2+(pick (2*m) (cosBox i):ℝ)-2*(m:ℝ)+(pick (-p*i.val/128) piBounds:ℝ))≤(sample p m i:ℝ):=by exact_mod_cast fill
  have arg : Real.pi*(angle i:ℝ)=2*((i.val:ℝ)*(Real.pi/128)):=by unfold angle;push_cast;ring
  rw [arg] at s c
  push_cast at c π
  unfold term
  apply (le_div_iff₀ (show 0<(tickScale:ℝ) by norm_num [tickScale])).mpr
  norm_num only [tickScale,Rat.cast_ofNat] at fee ⊢
  nlinarith only [s,c,π,fee]

def curvature (m : ℚ) : ℚ:=2+8*|m|
theorem line_term (p m : ℚ) (n : Nat) (h s : ℝ) (s0 : 0≤s) (s1 : s<1) :
    term (p:ℝ) (m:ℝ) (n*h+s*h)≤(1-s)*term (p:ℝ) (m:ℝ) (n*h)+
      s*term (p:ℝ) (m:ℝ) ((n+1:Nat)*h)+(curvature m:ℝ)*h^2/8:=by
  let d:=fun x : ℝ=>Real.cos (2*x)-4*(m:ℝ)*Real.sin (2*x)-(p:ℝ)
  have der (x : ℝ):HasDerivAt (term (p:ℝ) (m:ℝ)) (d x) x:=by
    have dbl:HasDerivAt (fun q : ℝ=>2*q) 2 x:=by simpa using (hasDerivAt_id x).const_mul 2
    have h:=(((((Real.hasDerivAt_sin (2*x)).comp x dbl).div_const 2).add (((Real.hasDerivAt_cos (2*x)).comp x dbl).const_mul (2*(m:ℝ)))).sub_const (2*(m:ℝ))).sub ((hasDerivAt_id x).const_mul (p:ℝ))
    convert h using 1
    · funext t
      dsimp [term,Function.comp_def]
    · dsimp [d]
      ring
  have lip (x y : ℝ):|d y-d x|≤(curvature m:ℝ)*|y-x|:=by
    have bound:=abs_sub (Real.cos (2*y)-Real.cos (2*x)) (4*(m:ℝ)*(Real.sin (2*y)-Real.sin (2*x)))
    have hc:=Real.abs_cos_sub_cos_le (2*y) (2*x);have hs:=Real.abs_sin_sub_sin_le (2*y) (2*x)
    rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hc hs
    have hm:=mul_le_mul_of_nonneg_left hs (show 0≤4*|(m:ℝ)| by positivity)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at bound
    have eq : d y-d x=(Real.cos (2*y)-Real.cos (2*x))-4*(m:ℝ)*(Real.sin (2*y)-Real.sin (2*x)):=by dsimp [d];ring
    rw [eq];unfold curvature;push_cast;linarith only [hc,hm,bound]
  have fund:=line (term (p:ℝ) (m:ℝ)) d (K:=(curvature m:ℝ)) (by unfold curvature;push_cast;positivity) der lip ((n:ℝ)*h) h s s0 s1.le
  push_cast;convert fund using 1; ring_nf
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.NineArea

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.NineArea
open DiskCovering.Exact.Interval DiskCovering.Exact.Interval.RationalTrig50 B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh
open scoped BigOperators
def endSlot (i j : Node) : Node:=⟨128-i.val-j.val,by omega⟩
def remainder (c : Core) (f : Face) : ℚ:=
  (∑ a : Axis,curvature (twin c f a))*(piBounds.hi/128)^2/8
def audit (c : Core) (f : Face) : Bool:=
  let chart:=Array.ofFn (fun a : Axis=>Array.ofFn (fun i : Node=>sample (rateAt c f a) (twin c f a) i))
  let get:=fun (a : Axis) (i : Node)=>(chart.getD a.val #[]).getD i.val 0
  let maximum:=⌊tickScale*(wall c f-remainder c f)⌋
  decide ((∀ a : Axis,pick (-rateAt c f a) piBounds≤wall c f) ∧
    ∀ i j : Node,i.val+j.val≤128 → get 0 i+get 1 j+get 2 (endSlot i j)≤maximum)
theorem checks : ∀ c f,audit c f=true:=by native_decide

theorem one_radius (c : Core) (f : Face) (θ : Axis→ℝ) (zero : ∀ j,0≤θ j) (turn : ∑ j,θ j=Real.pi) :
    (∑ a,term (rateAt c f a:ℝ) (twin c f a:ℝ) (θ a))≤wall c f:=by
  let p:=rateAt c f;let m:=twin c f;let h:=Real.pi/128
  have ok:=of_decide_eq_true (checks c f)
  have grid (i j k : Nat) (total : i+j+k=128) :
      term (p 0:ℝ) (m 0:ℝ) (i*h)+term (p 1:ℝ) (m 1:ℝ) (j*h)+term (p 2:ℝ) (m 2:ℝ) (k*h)≤
         (wall c f:ℝ)-(remainder c f:ℝ):=by
    let I : Node:=⟨i,by omega⟩;let J : Node:=⟨j,by omega⟩;let K : Node:=⟨k,by omega⟩
    have id : endSlot I J=K:=Fin.ext (by dsimp [endSlot,I,J,K];omega)
    have z:=ok.2 I J (show I.val+J.val≤128 by dsimp [I,J];omega)
    simp only [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,Fin.isLt,dite_eq_left,Option.getD_some,id] at z
    have Z : (sample (p 0) (m 0) I:ℚ)+sample (p 1) (m 1) J+sample (p 2) (m 2) K≤tickScale*(wall c f-remainder c f):=
      (by exact_mod_cast z : _≤(⌊tickScale*(wall c f-remainder c f)⌋:ℚ)).trans (Int.floor_le _)
    have pay : (sample (p 0) (m 0) I:ℝ)+sample (p 1) (m 1) J+sample (p 2) (m 2) K≤(tickScale:ℝ)*((wall c f:ℝ)-(remainder c f:ℝ)):=by exact_mod_cast Z
    have u:=at_sample (p 0) (m 0) I;have v:=at_sample (p 1) (m 1) J;have w:=at_sample (p 2) (m 2) K
    change term _ _ (i*h)≤_ at u;change term _ _ (j*h)≤_ at v;change term _ _ (k*h)≤_ at w
    norm_num only [tickScale,Rat.cast_ofNat] at pay u v w
    linarith only [pay,u,v,w]
  let err:=fun a : Axis=>(curvature (m a):ℝ)*h^2/8
  have nz (a : Axis):0≤err a:=by dsimp [err,curvature];push_cast;positivity
  have t:θ 0+θ 1+θ 2=128*h:=by simp only [Fin.sum_univ_three] at turn;dsimp [h];linarith only [turn]
  have pay:=simplex_of_lines (N:=128) (h:=h) (term (p 0:ℝ) (m 0:ℝ)) (term (p 1:ℝ) (m 1:ℝ))
    (term (p 2:ℝ) (m 2:ℝ)) (err 0) (err 1) (err 2) (by dsimp [h];positivity) (nz _) (nz _) (nz _)
    (zero 0) (zero 1) (zero 2) t grid (fun n s=>line_term _ _ n h s) (fun n s=>line_term _ _ n h s) (fun n s=>line_term _ _ n h s)
  have hhi:=piBounds_contains.2
  have sq:=pow_le_pow_left₀ Real.pi_pos.le hhi 2
  have pos : 0≤∑ j : Axis,(curvature (m j):ℝ):=Finset.sum_nonneg (fun a _=>by dsimp [curvature];push_cast;positivity)
  have dif:=mul_le_mul_of_nonneg_left sq pos
  simp [Fin.sum_univ_three] at dif
  have lim:err 0+err 1+err 2≤(remainder c f:ℝ):=by
    dsimp [err,h,remainder,m];push_cast;simp only [Fin.sum_univ_three];nlinarith only [dif]
  rw [Fin.sum_univ_three];linarith only [pay,lim]

theorem scalar (c : Core) (f : Face) (θ : Axis→ℝ) (R : ℝ) (z : Axis→ℝ) (A : ℝ)
    (zero : ∀ j,0≤θ j) (turn : ∑ j,θ j=Real.pi) (rs : 0≤R ∧ R≤1)
    (sides : ∀ j,z j=4*R^2*(Real.sin (θ j))^2)
    (money : A=R^2*(∑ j,Real.sin (2*θ j))/2) :
    A≤(wall c f:ℝ)+∑ j,((rateAt c f j:ℝ)*θ j+(twin c f j:ℝ)*z j):=by
  let p:=rateAt c f;let m:=twin c f
  let a:=∑ j : Axis,((Real.sin (2*θ j))/2-4*(m j:ℝ)*(Real.sin (θ j))^2)
  let b:=∑ j : Axis,(p j:ℝ)*θ j
  have real1:=one_radius c f θ zero turn
  have id (j : Axis):term (p j:ℝ) (m j:ℝ) (θ j)=(Real.sin (2*θ j)/2-4*(m j:ℝ)*(Real.sin (θ j))^2)-(p j:ℝ)*θ j:=by
    dsimp [term];rw [Real.cos_two_mul_eq_one_sub];ring
  change (∑ j,term (p j:ℝ) (m j:ℝ) (θ j))≤_ at real1
  simp_rw [id] at real1;rw [Finset.sum_sub_distrib] at real1
  have upper : a-b≤(wall c f:ℝ):=real1
  have π0:=Real.pi_pos
  have minp (j : Axis):-(p j:ℝ)*Real.pi≤(wall c f:ℝ):=by
    have v:=picked (-(p j)) piBounds piBounds_contains
    have w : (pick (-(p j)) piBounds:ℝ)≤(wall c f:ℝ):=by exact_mod_cast (of_decide_eq_true (checks c f)).1 j
    push_cast at v;linarith only [v,w]
  have each:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>mul_le_mul_of_nonneg_right (minp j) (zero j))
  have low : -b≤(wall c f:ℝ):=by
    rw [←Finset.mul_sum,turn] at each
    apply (mul_le_mul_iff_right₀ Real.pi_pos).mp
    dsimp only [b];simp only [Fin.sum_univ_three] at each ⊢;nlinarith only [each]
  have pos:=sq_nonneg R;have top : R^2≤1:=by nlinarith only [mul_nonneg (sub_nonneg.mpr rs.2) (add_nonneg rs.1 zero_le_one)]
  have l:=mul_le_mul_of_nonneg_left upper pos;have v:=mul_le_mul_of_nonneg_left low (sub_nonneg.mpr top)
  rw [money];simp_rw [sides];rw [Finset.sum_add_distrib];dsimp [a,b] at l v
  simp only [Fin.sum_univ_three] at l v ⊢;dsimp only [p,m] at l v;nlinarith only [l,v]
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.NineArea

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.NineArea
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (high)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped Classical BigOperators Fin.NatCast
abbrev Shell:=Fin 10
def id (c : Core) : Fin 471:=((cores.getD c.val 0:Nat):Fin 471)
def deep0 (i : Fin 12) : Vertex:=Fin.castAdd 10 i
def supporter (i : Shell) : Vertex:=Fin.natAdd 12 i
def point (i : Shell) : Fin 12:=Fin.castAdd 2 i
def tags (c : Core) (f : Face) : Finset Vertex:={label c f 0,label c f 1,label c f 2}
def pair (c : Core) (f : Face) (a : Axis) :=(label c f (a+1),label c f (a+2))
def period (c : Core) (e : Vertex×Vertex) : ℚ:=
  ∑ f : Face,∑ a : Axis,if pair c f a=e ∨ (pair c f a).swap=e then twin c f a else 0
def coreMap : Fin 12 ↪ Vertex:=⟨deep0,(fun _ _ h=>Fin.ext (congrArg (Fin.val (n:=22)) h))⟩
theorem records : (∀ k : Fin 471,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high k=9 ↔ ∃ c : Core,id c=k) ∧
    (∀ c : Core,∀ i : Fin 12,tags c (Fin.castAdd 10 i)=(Central.Classification.SeventeenCentral.Network.faceAt (id c) i).map coreMap) ∧
    (∀ c : Core,∀ j : Shell,tags c (Fin.natAdd 12 j)={deep0 (point j),deep0 (point (j+1)),supporter j}) ∧
    (∀ c : Core,∀ f : Face,Function.Injective (label c f)) ∧
    (∀ c : Core,∀ e : Vertex×Vertex,period c e=0) ∧
    ∀ c : Core,(∑ f : Face,wall c f)+DiskCovering.Exact.Interval.RationalTrig50.piBounds.hi*(2*(price c 10+price c 11))<51/2 ∧
      0<price c 10+price c 11:=by native_decide
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
noncomputable section
def sites (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (v : Vertex) : Fin n:=
  if h:v.val<12 then Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose ⟨v.val,h⟩
  else let j : Shell:=((v.val-12:Nat):Shell);ownerAt D hb (place C.cumulative C.pose (cut C.cumulative C.pose (j.val+1):Slot))
def face (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (c : Core) (f : Face) :=(tags c f).image (sites C)
theorem labels_core (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (v : Fin 12) :
    sites C (deep0 v)=Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose v:=by simp [sites,deep0,v.isLt]
theorem labels_shell (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Shell) :
    sites C (deep0 (point t))=indexAt C C.pose (Central.Classification.SeventeenCentral.Annular.sh t):=(labels_core C (point t)).trans (center_at_pose C C.pose (point t)).symm
theorem labels_owner (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Shell) :
    sites C (supporter t)=ownerAt D hb (place C.cumulative C.pose (cut C.cumulative C.pose (t.val+1):Slot)):=by
  simp [sites,supporter,Fin.natAdd,show ¬12+t.val<12 by omega,Fin.cast_val_eq_self]
theorem core_face (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (c : Core) (key : id c=C.key) (t : Fin 12) :
    face C c (Fin.castAdd 10 t)=Central.Classification.SeventeenCentral.Network.central C.labels C.key C.pose t:=by
  ext x;simp only [face,records.2.1,key,Central.Classification.SeventeenCentral.Network.central,Finset.mem_image,Finset.mem_map]
  constructor
  · rintro ⟨v,⟨w,m,rfl⟩,rfl⟩;exact ⟨w,m,(labels_core C w).symm⟩
  · rintro ⟨w,m,rfl⟩;exact ⟨deep0 w,⟨w,m,rfl⟩,labels_core C w⟩
theorem seam_face (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (c : Core) (t : Shell) :
    face C c (Fin.natAdd 12 t)={sites C (deep0 (point t)),sites C (deep0 (point (t+1))),sites C (supporter t)}:=by
  simp [face,records.2.2.1]
theorem shell_owner (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Shell) : sites C (supporter t)∈positiveOwners d:=by
  rw [labels_owner,←(rim17 D hb).2.1]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
theorem inBlock (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (v : Fin 12) : sites C (deep0 v)∈Q:=by
  rw [labels_core]
  exact (congrArg (fun s : Finset (Fin n) => Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose v ∈ s) C.labels.core_set).mp
    (Finset.mem_image_of_mem C.labels.core (Finset.mem_univ (Central.Classification.SeventeenCentral.Catalog.embedding C.pose v)))
theorem actual (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (c : Core) (key : id c=C.key) (f : Face) :
    face C c f∈D.labels.1:=by
  refine Fin.addCases (m:=12) (n:=10) (fun t=>?_) (fun t=>?_) f
  ·
    rw [core_face C c key]
    have m:Central.Classification.SeventeenCentral.Network.central C.labels C.key C.pose t∈onBlock D.labels.1 Q:=
      Central.Classification.SeventeenCentral.Network.central_image C.labels C.key C.pose C.agrees ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t)
    exact (Finset.mem_filter.mp m).1
  · rw [seam_face,labels_shell,labels_shell,labels_owner];exact seam_at_pose C C.pose t
theorem actual_tags (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (c : Core) (f : Face) (key : id c=C.key) :
    Function.Injective (sites C∘label c f):=by
  let z:=sites C∘label c f
  have all:(Finset.univ.image z)=face C c f:=by
    ext x;simp only [face,tags,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton,z,Function.comp_apply]
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨label c f j, by fin_cases j <;> simp, rfl⟩
    · rintro ⟨v,h,rfl⟩
      rcases h with h|h|h
      · exact ⟨0,congrArg (sites C) h.symm⟩
      · exact ⟨1,congrArg (sites C) h.symm⟩
      · exact ⟨2,congrArg (sites C) h.symm⟩
  have three: (Finset.univ.image z).card=(Finset.univ : Finset Axis).card:=by rw [all,(D.incidences.faces _ (actual C c key f)).1];decide
  exact fun i j h=>Finset.card_image_iff.mp three (Finset.mem_univ i) (Finset.mem_univ j) h
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.NineArea

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.NineArea
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner StarSet inner innerRows inside_count paired_star)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim onBlock positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
theorem complete (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (c : Core) (key : id c=C.key)
    (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) :
    Function.Injective (face C c) ∧ Finset.univ.image (face C c)=innerRows D:=by
  let row:=face C c
  let incl:=fun j : Shell=>sites C (deep0 (point j))
  have no (j : Fin 12):sites C (deep0 j)∉positiveOwners d:=Finset.disjoint_left.mp A.nonowners (inBlock C j)
  have core (j : Fin 12):row (Fin.castAdd 10 j)∈onBlock D.labels.1 Q:=by
    change face C c (Fin.castAdd 10 j)∈onBlock D.labels.1 Q
    rw [core_face C c key j,←Central.Classification.SeventeenCentral.Network.central_image C.labels C.key C.pose C.agrees]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have shell (j : Shell) : row (Fin.natAdd 12 j)∩positiveOwners d={sites C (supporter j)}:=by
    ext v;simp only [row,seam_face,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton];constructor
    · rintro ⟨rfl|rfl|h,m⟩
      · exact (no _ m).elim
      · exact (no _ m).elim
      · exact h
    · rintro rfl;exact ⟨Or.inr (Or.inr rfl),shell_owner C _⟩
  have inner (j : Fin 12):row (Fin.castAdd 10 j)∩positiveOwners d=∅:=
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left (Finset.mem_filter.mp (core j)).2 A.nonowners)
  have outside (j : Shell) : (row (Fin.natAdd 12 j)).filter (·∈Q)=({j,j+1}:Finset Shell).image incl:=by
    have bad : sites C (supporter j)∉Q:=fun h=>Finset.disjoint_left.mp A.nonowners h (shell_owner C j)
    simp [row,seam_face,Finset.filter_insert,Finset.filter_singleton,inBlock,bad,incl]
  have ii : Function.Injective incl:=fun i j h=>Fin.ext (congrArg (Fin.val (n:=12)) ((Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose).injective (by simpa only [incl,labels_core] using h)))
  have inj : Function.Injective row:=by
    intro i j
    refine Fin.addCases (m:=12) (n:=10) (fun a=>?_) (fun a=>?_) i <;>
      refine Fin.addCases (m:=12) (n:=10) (fun b=>?_) (fun b=>?_) j
    · intro eq;change face C c _=face C c _ at eq;rw [core_face C c key,core_face C c key] at eq
      exact congrArg (Fin.castAdd 10) (Central.Classification.SeventeenCentral.Network.central_injective C.labels C.key C.pose eq)
    · intro eq;have k:=(inner a).symm.trans ((congrArg (fun f=>f∩positiveOwners d) eq).trans (shell b));simp at k
    · intro eq;have k:=(inner b).symm.trans ((congrArg (fun f=>f∩positiveOwners d) eq.symm).trans (shell a));simp at k
    · intro eq;have k:=(outside a).symm.trans ((congrArg (fun f : Finset (Fin n)=>f.filter (·∈Q)) eq).trans (outside b))
      have pair : ({a,a+1}:Finset Shell)={b,b+1}:=Finset.image_injective ii k
      exact congrArg (Fin.natAdd 12) ((by decide : Function.Injective (fun t : Shell=>({t,t+1}:Finset Shell))) pair)
  have sub : Finset.univ.image row⊆innerRows D:=by
    rintro f mem;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp mem
    refine Fin.addCases (m:=12) (n:=10) (fun j=>?_) (fun j=>?_) i
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (core j)).1,by rw [inner];rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨actual C c key _,by rw [shell,Finset.card_singleton]⟩)
  have short : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb:=fun _ _ edge=>DiskCovering.N29.Lower.B17.Classification.SeventeenThreeChord.short D hb M coarse cap hn.le edge
  exact ⟨inj,Finset.eq_of_subset_of_card_le sub (by rw [inside_count A C.patch hb hn short,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin])⟩
theorem star_turn (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (c : Core) (key : id c=C.key)
    (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q) (deep : Inner D Q) (hn : n=29)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (v : Fin 12) (big : 10≤v.val) :
    (∑ f : Face,∑ a : Axis,if label c f a=deep0 v then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (face C c f) (sites C (deep0 v)) else 0)=2*Real.pi:=by
  let u:=sites C (deep0 v)
  have hit:u∈Q\shell Q (positiveOwners d) D.labels.1:=by simpa only [u,labels_core] using (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.actual_degree C deep v big).1
  obtain ⟨P⟩:=paired_star M A hit
  have sub:StarSet D u⊆innerRows D:=Finset.subset_union_left.trans P.inside
  obtain ⟨inj,all⟩:=complete C c key M A hn coarse cap
  have eql (x : Vertex) : sites C x=u ↔ x=deep0 v:=by
    constructor
    · refine Fin.addCases (m:=12) (n:=10) (fun i=>?_) (fun i=>?_) x
      · intro eq
        change sites C (deep0 i) = sites C (deep0 v) at eq
        rw [labels_core,labels_core] at eq
        exact congrArg deep0 ((Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose).injective eq)
      · intro eq;exact (Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp hit).1 (eq ▸ shell_owner C i)).elim
    · rintro rfl;rfl
  have each (f : Face) :
      (∑ a : Axis,if label c f a=deep0 v then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (face C c f) u else 0)=
        if u∈face C c f then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (face C c f) u else 0:=by
    have iff : u∈face C c f ↔ ∃ j : Axis,label c f j=deep0 v:=by
      simp only [face,tags,Finset.mem_image,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨t,rfl|rfl|rfl,h⟩ <;> exact ⟨_,(eql _).mp h⟩
      · rintro ⟨j,k⟩;refine ⟨label c f j,?_,(eql _).mpr k⟩;fin_cases j <;> simp
    by_cases h:u∈face C c f
    · obtain ⟨j,jh⟩:=iff.mp h
      rw [ite_eq_left h,Finset.sum_eq_single j]
      · rw [ite_eq_left jh]
      · intro k _ ne
        have bad:label c f k≠deep0 v:=fun eq=>ne ((records.2.2.2.1 c f) (eq.trans jh.symm))
        rw [ite_eq_right bad]
      · simp
    · have none:=not_exists.mp (fun s=>h (iff.mpr s));simp [h,none]
  change (∑ f : Face,∑ a : Axis,if label c f a=deep0 v then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (face C c f) u else 0)=_
  simp_rw [each]
  let fee := fun f : Finset (Fin n) => if u ∈ f then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f u else 0
  change (∑ f, fee (face C c f)) = _
  rw [←Finset.sum_image (f:=fee) inj.injOn,all]
  dsimp only [fee]
  rw [←Finset.sum_filter]
  have eq : (innerRows D).filter (fun f=>u∈f)=StarSet D u:=by
    apply Finset.Subset.antisymm
    · intro f m;obtain ⟨m,j⟩:=Finset.mem_filter.mp m
      rcases Finset.mem_union.mp m with m|m <;> exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).1,j⟩
    · intro f m;exact Finset.mem_filter.mpr ⟨sub m,(Finset.mem_filter.mp m).2⟩
  rw [eq];exact P.angles
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.NineArea

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.NineArea
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner innerRows)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (high limit original)
open Geometry.Radial (sqDist_swap)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

def angleAt (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (c : Core) (f : Face) (a : Axis) :=
  DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (face C c f) (sites C (label c f a))
def distanceAt (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (e : Vertex×Vertex) :=
  sqDist (p d (sites C e.1)) (p d (sites C e.2))
attribute [local irreducible] label in
theorem physical (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (c : Core) (f : Face) (key : id c=C.key)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    area T d (face C c f)≤(wall c f:ℝ)+∑ a,((rateAt c f a:ℝ)*angleAt C c f a+(twin c f a:ℝ)*distanceAt C (pair c f a)):=by
  let g:=face C c f;let v:=sites C∘label c f;let θ:=angleAt C c f
  have m:=actual C c key f;have inj:=actual_tags C c f key
  have seen (a : Axis):v a∈g:=by
    change sites C (label c f a) ∈ (tags c f).image (sites C)
    apply Finset.mem_image.mpr
    refine ⟨label c f a,?_,rfl⟩
    simp only [tags,Finset.mem_insert,Finset.mem_singleton]
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have eq (a : Axis) : DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner (p d (v a)) (p d (v (a+1))) (p d (v (a+2)))=θ a:=
    B15.Classification.AnnularPrice.Cluster.angle_original M m (seen a) (seen _) (seen _)
      (inj.ne ((by decide : ∀ a : Axis,a≠a+1) a)) (inj.ne ((by decide : ∀ a : Axis,a≠a+2) a))
      (inj.ne ((by decide : ∀ a : Axis,a+1≠a+2) a))
  have h0:=eq 0;have h1:=eq 1;have h2:=eq 2
  change DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner (p d (v 0)) (p d (v 1)) (p d (v 2))=θ 0 at h0
  change DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner (p d (v 1)) (p d (v 2)) (p d (v 0))=θ 1 at h1
  change DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner (p d (v 2)) (p d (v 0)) (p d (v 1))=θ 2 at h2
  have angles (a : Axis):0≤θ a:=by rw [←eq];exact (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1
  have geom:=DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.actual M D.incidences.recurs cap m (seen 0) (seen 1) (seen 2)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  unfold DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.Chart at geom;change _ ∧ _ at geom
  simp only [DiskCovering.N29.Lower.Classification.OriginalArea.p] at h0 h1 h2
  rw [h0,h1,h2] at geom
  obtain ⟨turn,R,r0,r1,z0,z1,z2,paid⟩:=geom
  have named : ({v 0,v 1,v 2}:Finset (Fin n))=g:=by simp [g,face,tags,v]
  have namedMem : ({v 0,v 1,v 2}:Finset (Fin n)) ∈ D.labels.1 := by
    rw [named]
    exact m
  have pay := area_three T pos namedMem
  rw [named] at pay
  apply scalar c f θ R (fun j=>distanceAt C (pair c f j)) (area T d g) angles
    (by simpa only [Fin.sum_univ_three] using turn) ⟨r0,r1⟩
  · intro a;fin_cases a <;> first | exact z0 | exact z1 | exact z2
  · simpa only [Fin.sum_univ_three] using pay.trans paid

attribute [local irreducible] label in
theorem no_edges (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (c : Core) :
    (∑ f : Face,∑ a : Axis,(twin c f a:ℝ)*distanceAt C (pair c f a))=0:=by
  let V:=distanceAt C
  have symmetric (e : Vertex×Vertex):V e.swap=V e:=sqDist_swap _ _
  have notEq (f : Face) (a : Axis) : (pair c f a).1≠(pair c f a).2:=
    (records.2.2.2.1 c f).ne ((by decide : ∀ a : Axis,a+1≠a+2) a)
  have one (f : Face) (a : Axis) : 2*((twin c f a:ℝ)*V (pair c f a))=
      ∑ e : Vertex×Vertex,((if pair c f a=e ∨ (pair c f a).swap=e then twin c f a else 0:ℚ):ℝ)*V e:=by
    let v:=pair c f a
    have two:v≠v.swap:=fun e=>notEq f a (congrArg (Prod.fst : Vertex×Vertex→Vertex) e)
    have separate (e : Vertex×Vertex) :
        ((if v=e ∨ v.swap=e then twin c f a else 0:ℚ):ℝ)*V e=
          (if v=e then (twin c f a:ℝ)*V e else 0)+(if v.swap=e then (twin c f a:ℝ)*V e else 0):=by
      by_cases h:v=e <;> by_cases k:v.swap=e <;> simp_all
    change 2*(_*V v)=∑ e,((if v=e ∨ v.swap=e then _ else 0:ℚ):ℝ)*V e
    simp_rw [separate];rw [Finset.sum_add_distrib];simp [symmetric,two_mul]
  have total:=congrArg (fun Z : Face→Axis→ℝ=>∑ f,∑ a,Z f a) (funext (fun f=>funext (one f)))
  simp only [←Finset.mul_sum] at total
  have right : (∑ f : Face,∑ a : Axis,∑ e : Vertex×Vertex,((if pair c f a=e ∨ (pair c f a).swap=e then twin c f a else 0:ℚ):ℝ)*V e)=0:=by
    let w:=fun (f : Face) (a : Axis) (e : Vertex×Vertex)=>((if pair c f a=e ∨ (pair c f a).swap=e then twin c f a else 0:ℚ):ℝ)
    have swap (f : Face) : (∑ a : Axis,∑ e : Vertex×Vertex,w f a e*V e)=∑ e : Vertex×Vertex,∑ a : Axis,w f a e*V e:=Finset.sum_comm
    change (∑ f : Face,∑ a : Axis,∑ e : Vertex×Vertex,w f a e*V e)=0
    simp_rw [swap];rw [Finset.sum_comm]
    apply Finset.sum_eq_zero;intro e _
    have z : (∑ f : Face,∑ a : Axis,w f a e)=0:=by
      dsimp only [w];exact_mod_cast (records.2.2.2.2.1 c e)
    simp_rw [←Finset.sum_mul];rw [z,zero_mul]
  dsimp [V] at total right;linarith only [total,right]
theorem no_nine (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (deep : Inner D Q) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (z : origins D hb=∅) :
    DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key≤8:=by
  have high:DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high C.key≤9:=(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.models.2 C.key).2.1
  by_contra! bad
  obtain ⟨c,key⟩:=(records.1 C.key).mp (by omega)
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have payable:=Finset.sum_le_sum (s:=Finset.univ) (fun f _=>physical C c f key M cap T pos)
  obtain ⟨inj,all⟩:=complete C c key M A hn coarse cap
  have paid:(∑ f : Face,area T d (face C c f))=∑ f∈innerRows D,area T d f:=by rw [←all,Finset.sum_image inj.injOn]
  let X:=sites C (deep0 10);let Y:=sites C (deep0 11)
  have co (f : Face) (a : Axis):
      (rateAt c f a:ℝ)*angleAt C c f a=
        (price c 10:ℝ)*(if label c f a=deep0 10 then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (face C c f) X else 0)+
        (price c 11:ℝ)*(if label c f a=deep0 11 then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (face C c f) Y else 0):=by
    dsimp only [X,Y]
    rw [show deep0 10 = (10:Vertex) from rfl,show deep0 11 = (11:Vertex) from rfl]
    by_cases e:label c f a=10 <;> by_cases k:label c f a=11 <;> simp [angleAt,rateAt,price,e,k]
  have u:=star_turn C c key M A deep hn coarse cap 10 (by decide)
  have v:=star_turn C c key M A deep hn coarse cap 11 (by decide)
  have cost:(∑ f : Face,∑ a : Axis,(rateAt c f a:ℝ)*angleAt C c f a)=2*Real.pi*((price c 10:ℝ)+(price c 11:ℝ)):=by
    simp_rw [co,Finset.sum_add_distrib,←Finset.mul_sum];change (price c 10:ℝ)*_+(price c 11:ℝ)*_=_
    dsimp only [X,Y];rw [u,v];ring
  simp_rw [Finset.sum_add_distrib] at payable;rw [paid,cost,no_edges,add_zero] at payable
  have original:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.DeepRim.area D M A C.patch hb hn coarse cap T pos z
  have sums: (∑ f : Face,(wall c f:ℝ))+(DiskCovering.Exact.Interval.RationalTrig50.piBounds.hi:ℝ)*(2*((price c 10:ℝ)+(price c 11:ℝ)))<51/2:=by
    simpa only [Rat.cast_sum,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_lt (K:=ℝ)).mpr (records.2.2.2.2.2 c).1
  have non:0<(price c 10:ℝ)+(price c 11:ℝ):=by exact_mod_cast (records.2.2.2.2.2 c).2
  have limit:=mul_le_mul_of_nonneg_right DiskCovering.Exact.Interval.RationalTrig50.piBounds_contains.2 (show 0≤2*((price c 10:ℝ)+(price c 11:ℝ)) by linarith only [non])
  norm_num [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.DeepRim.amount] at original
  linarith only [original,sums,payable,limit]
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.NineArea

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.NineArea
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (Inner)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (high)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

def active (c : Fin 471) :=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.high c≤8
instance (c : Fin 471) : Decidable (active c) := by unfold active; infer_instance
theorem counts : ((List.finRange 471).filter (fun c=>decide (active c))).length=465 ∧
    ∀ c : Fin 471,active c → DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.shapeClass c≠2:=by native_decide
structure Graded (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17) (cover : covers n d r)
    extends toJointRows : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Located D Q hb cover where
  no_nine : (origins D hb).card=0 →
    let C:=toJointRows.toCoordinates
    active C.key ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.shapeClass C.key≠2 ∧
      ∀ v : Fin 12,10≤v.val → (neighbors D.labels.1 (Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose v)).card≤8

theorem original_angles (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (deep : Inner D Q) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (stock : Nonempty (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows.Located D Q hb cover)) :
    Nonempty (Graded D Q hb cover):=by
  obtain ⟨L⟩:=stock;refine ⟨⟨L,?_⟩⟩;intro z
  let C:=L.toCoordinates
  have upper:=no_nine C M A deep hn coarse cap (Finset.card_eq_zero.mp z)
  refine ⟨upper,counts.2 _ upper,fun v big=>?_⟩
  rw [←(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.actual_degree C deep v big).2]
  have hit : v=10 ∨ v=11:=(by decide : ∀ v : Fin 12,10≤v.val→v=10 ∨ v=11) v big
  change max (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key 10) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key 11) ≤ 8 at upper
  rcases hit with rfl|rfl
  · exact (le_max_left (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key 10) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key 11)).trans upper
  · exact (le_max_right (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key 10) (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.degree C.key 11)).trans upper
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.NineArea
