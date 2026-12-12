module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBareRows

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeWords
open DiskCovering.Geometry.Basic (length)
open Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket
open scoped Fin.NatCast

def allDigits : Nat→Nat→List (List Nat)
  | 0,n=>if n=0 then [[]] else []
  | k+1,n=>(List.range (min 3 n+1)).flatMap fun d=>
    if n-d≤3*k then (allDigits k (n-d)).map (d::·) else []

theorem digits_cover (v : List Nat) (bound : ∀d∈v,d≤3) : v∈allDigits v.length v.sum:=by
  induction v with
  | nil=>decide
  | cons d v ih=>
    have small:=bound d (by simp)
    have rest : ∀u∈v,u≤3:=fun u h=>bound u (by simp [h])
    have boundSum (xs : List Nat) (cap : ∀i∈xs,i≤3) : xs.sum≤3*xs.length:=by
      induction xs with
      | nil=>decide
      | cons a xs ih=>
        have lo:=cap a (by simp)
        have tail:=ih (fun x h=>cap x (by simp [h]))
        simp only [List.sum_cons,List.length_cons];omega
    have total:=boundSum v rest
    apply List.mem_flatMap.mpr
    refine ⟨d,List.mem_range.mpr (by simp only [List.sum_cons];omega),?_⟩
    simp only [List.sum_cons,Nat.add_sub_cancel_left,ite_eq_left total]
    exact List.mem_map.mpr ⟨v,ih rest,rfl⟩

variable {k : Nat} [NeZero k]

def firstThree (w : Code k) : Motion k:=
  let data:=(rotations k).map (fun s=>(s,movingWord w s))
  (data.foldl (fun (best : Motion k×Nat) (t : Motion k×List Nat)=>
    let ix:=signature t.2
    if t.2.headD 0=3 ∧ ix<best.2 then (t.1,ix) else best) (⟨0,false⟩,4^k)).1

def rep (w : Code k) := movingWord w (firstThree w)
def centered (k : Nat) [NeZero k] (v : List Nat) := v.headD 0==3 && rep (k:=k) (digitCode v)==v
def domain (k : Nat) [NeZero k] := (allDigits k 17).filter (centered k)
def checkedRep (k : Nat) [NeZero k] (v : List Nat):=
  let u:=rep (k:=k) (digitCode v)
  !v.contains 3 || decide (u.length=k ∧ u.sum=17) && u.all (·≤3) && centered k u

theorem readWord (w : Code k) (s : Motion k) (j : Fin k) :
    advance (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code (Model.ZeroBareRows.u k (movingWord w s))) j=advance w (s.site j):=by
  simp [DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code,Model.ZeroBareRows.u,movingWord,advance,List.getD_eq_getElem?_getD]

theorem membership (w : Code k) (none : w.ear=Option.none) (total : (∑i,advance w i)=17)
    (normal : (allDigits k 17).all (checkedRep k)=true) (wide : ∃j,advance w j=3) : rep w∈domain k:=by
  let v:=List.ofFn (advance w)
  have wm : v∈allDigits k 17:=by
    have cap (d) (mem:d∈v) : d≤3:=by
      obtain ⟨j,rfl⟩:=List.mem_ofFn.mp mem
      exact Nat.le_of_lt_succ (w.step j).isLt
    simpa only [v,List.length_ofFn,List.sum_ofFn,total] using digits_cover v cap
  have eq:digitCode v=w:=by
    have read (i : Fin k) : v.getD i.val 0=advance w i:=by
      simp [v,List.getD_eq_getElem?_getD,i.isLt]
    cases w with
    | mk st e=>
      change e=Option.none at none
      subst e
      have d:(fun j : Fin k=>(v.getD j.val 0:Fin 4))=st:=by
        funext i;apply Fin.ext;simp only [read,advance,Fin.val_natCast,Nat.mod_eq_of_lt (st i).isLt]
      simp only [digitCode,d]
  obtain ⟨j,three⟩:=wide
  have has : 3∈v:=List.mem_ofFn.mpr ⟨j,three⟩
  have rez:=List.all_eq_true.mp normal v wm
  simp only [checkedRep,eq,List.contains_iff_mem.mpr has,Bool.not_true,Bool.false_or] at rez
  obtain ⟨left,ready⟩:=Bool.and_eq_true_iff.mp rez
  obtain ⟨len,small⟩:=Bool.and_eq_true_iff.mp left
  obtain ⟨ln,su⟩:=of_decide_eq_true len
  exact List.mem_filter.mpr ⟨by
    simpa only [ln,su] using digits_cover (rep w) (fun d h=>of_decide_eq_true (List.all_eq_true.mp small d h)),ready⟩

end DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeWords
