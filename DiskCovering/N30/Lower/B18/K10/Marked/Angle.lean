module

public import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Book
meta import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Book

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedAngle
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Ears.B18Actual.TenEarCenterGate Ears.B18Actual.TenEarWordGain

def units (n : Nat) := ([34880,181380,244280,256380]:List Nat).getD (min 3 (min n (13-n))) 0
def benefit (n : Nat) : ℚ:=plainBase+(n:ℚ)/1000000
private theorem arithmetic (n : Fin 14) : benefit (units n.val)=Stars.B18Actual.TenStarZero.floor 830000+Ears.B18Actual.TenEarPaths.due n.val (13-n.val):=by
  revert n; native_decide
private theorem joint : benefit 179860=Ears.Mixed.B18Actual.TenEarMixedExit.quote:=by native_decide

/-- The prefix computation suggests one of ten real triple receivers. The
selected price still checks its underlying doubled entry and physical phase. -/
def offerAt (r : Fans.B18Actual.FanChart.Ring) (e k : Nat) (s : Fin 10) : Nat:=
  let n:=(Fans.B18Actual.FanChart.prefix r s.val+36-(Fans.B18Actual.FanChart.prefix r e+k+2))%18
  if s.val=e ∨ r.steps.getD s.val 0≠3 ∨ 13<n then 0
  else if r.steps.getD e 0=3 ∧ ((k=0 ∧ n=13) ∨ (k=1 ∧ n=0)) then 179860 else units n
def best (r : Fans.B18Actual.FanChart.Ring) (e k : Nat) :=
  (List.finRange 10).foldl (fun a s=>if offerAt r e k a<offerAt r e k s then s else a) 0

def measured (W : Word) (s : Fin 10) (p : Source W) :=
  let n:=stepCount W s p
  if h:n<14 then
    let v:Index W:=(s,p,⟨n,h⟩)
    if Ears.Mixed.B18Actual.TenEarMixedWord.candidate W v then 179860 else if eligible W v then units n else 0
  else 0
def read (r : Fans.B18Actual.FanChart.Ring) := match r.ear with
  | none=>0
  | some (e,k)=>
    let W:=Fans.B18Actual.FanChart.word r
    let j:=Fin.ofNat 10 e
    if h:k<W.width j then measured W (best r e k) ⟨j,⟨k,h⟩⟩ else 0

theorem baseline (W : Word) : benefit 0≤Ears.Mixed.B18Actual.TenEarMixedWord.lower W:=by
  have base:plainBase≤Ears.B18Actual.TenEarWordGain.lower W:=Finset.le_max' _ _ (Finset.mem_insert_self ..)
  have ordinary:Ears.B18Actual.TenEarWordGain.lower W≤Ears.Mixed.B18Actual.TenEarMixedWord.lower W:=by
    unfold Ears.Mixed.B18Actual.TenEarMixedWord.lower
    split <;> first | exact le_max_left .. | exact le_rfl
  simpa only [benefit,Nat.cast_zero,zero_div,add_zero] using base.trans ordinary

theorem safe (W : Word) (s : Fin 10) (p : Source W) : benefit (measured W s p)≤Ears.Mixed.B18Actual.TenEarMixedWord.lower W:=by
  unfold measured
  dsimp only
  split
  next small=>
    let v:Index W:=(s,p,⟨_,small⟩)
    split
    next mixed=>
      have ok:eligible W v=true:=(Bool.and_eq_true_iff.mp mixed).1
      have cut:W.skip p.1 p.2=true:=by
        simp only [eligible,Bool.and_eq_true] at ok
        exact ok.1.1.1
      have present:p∈doubled W:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,cut⟩
      have hit:Ears.Mixed.B18Actual.TenEarMixedWord.found W=true:=(Finset.checkAny_eq_true _ _).mpr ⟨p,present,(Finset.checkAny_eq_true _ _).mpr
        ⟨s,Finset.mem_univ _,by simpa only [Ears.Mixed.B18Actual.TenEarMixedWord.pair,dite_eq_left small] using mixed⟩⟩
      rw [joint,Ears.Mixed.B18Actual.TenEarMixedWord.lower,ite_eq_left hit]
      exact le_max_right .. 
    next _=>
      split
      next ok=>
        have cut:W.skip p.1 p.2=true:=by
          have all:=ok
          simp only [eligible,Bool.and_eq_true] at all
          exact all.1.1.1
        have present:p∈doubled W:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,cut⟩
        have on:selected W p s∈prices W:=Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨p,present,Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩)
        have low:selected W p s≤Ears.B18Actual.TenEarWordGain.lower W:=Finset.le_max' _ _ on
        rw [selected,dite_eq_left small,offer,ite_eq_left ok] at low
        rw [arithmetic (⟨_,small⟩:Fin 14)]
        unfold Ears.Mixed.B18Actual.TenEarMixedWord.lower
        split <;> first | exact low.trans (le_max_left ..) | exact low
      next _=>exact baseline W
  next _=>exact baseline W

theorem lower (r : Fans.B18Actual.FanChart.Ring) : benefit (read r)≤Ears.Mixed.B18Actual.TenEarMixedWord.lower (Fans.B18Actual.FanChart.word r):=by
  cases h:r.ear with
  | none=>simpa only [read,h] using baseline (Fans.B18Actual.FanChart.word r)
  | some u=>
    obtain ⟨i,k⟩:=u
    simp only [read,h]
    split
    next valid=>exact safe _ _ _
    next _=>exact baseline _

end DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedAngle
