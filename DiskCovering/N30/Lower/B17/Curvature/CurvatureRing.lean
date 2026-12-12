module

public import DiskCovering.N30.Lower.B17.Curvature.CurvatureCatalog
meta import DiskCovering.N30.Lower.B17.Curvature.CurvatureMass
meta import DiskCovering.N30.Lower.B17.Curvature.CurvatureCatalog

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.CurvatureRing
open Whole.Eleven.ElevenWord Whole.Eleven.ElevenGraph Whole.Eleven.ElevenNumbering FullStars.FullStarPort
open scoped BigOperators Fin.NatCast

def «prefix» (f:Rim→Nat) (n:Nat):Nat:=∑i∈Finset.range n,f (i:Rim)
theorem next (f:Rim→Nat) (n:Nat):«prefix» f (n+1)=«prefix» f n+f (n:Rim):=by
  simp only [«prefix»,Finset.sum_range_succ]
theorem monotone (f:Rim→Nat):Monotone («prefix» f):=by
  intro i j h
  induction h with
  | refl=>rfl
  | step _ ih=>rw [next];omega

theorem through (f:Rim→Nat) {i j:Rim} (h:i<j):«prefix» f i.val+f i≤«prefix» f j.val:=by
  have l:=monotone f (show i.val+1≤j.val from h)
  simpa only [next,Fin.cast_val_eq_self] using l

theorem total (f:Rim→Nat):«prefix» f 11=∑i:Rim,f i:=by
  simpa only [«prefix»,Fin.cast_val_eq_self] using (Fin.sum_univ_eq_sum_range (fun j : ℕ=>f (j:Rim)) 11).symm

section
variable (w:Code) (count:(∑i:Rim,widthAt w i)=16)

def position (z:Outer w):Fin 16:=
  ⟨«prefix» (widthAt w) z.1.val+z.2.val,by
    have h:=monotone (widthAt w) (show z.1.val+1≤11 from z.1.isLt)
    rw [next,total,count,Fin.cast_val_eq_self] at h
    have l:=z.2.isLt;omega⟩

theorem injective:Function.Injective (position w count):=by
  rintro ⟨i,t⟩ ⟨j,u⟩ h
  have n:=congrArg Fin.val h
  change «prefix» (widthAt w) i.val+t.val=«prefix» (widthAt w) j.val+u.val at n
  by_cases eq:i=j
  · subst j;have h:t=u:=Fin.ext (by omega);subst u;rfl
  · have l:=t.isLt;have r:=u.isLt
    rcases lt_or_gt_of_ne eq with lt|lt
    · have:=through (widthAt w) lt;omega
    · have:=through (widthAt w) lt;omega

noncomputable def ranking:Outer w≃Fin 16:=Equiv.ofBijective (position w count)
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨injective w count,by simp [Fintype.card_sigma,count]⟩)
end

def serial (e:Fin 16) (n:Nat):Fin 17:=((n+(if e.val<n then 1 else 0):Nat):Fin 17)
def lo (e i:Fin 16):Fin 17:=serial e i.val
def hi (e i:Fin 16):Fin 17:=serial e (i.val+1)
def skip (e:Fin 16) (i:Fin 16):Bool:=decide (hi e i=lo e i+2)
def onEnd (e:Fin 16) (j:Fin 17):Bool:=decide (j=lo e e ∨ j=lo e e+2)
def charge (e i:Fin 16) (j:Fin 17):ℤ:=
  if skip e i then (if j=lo e i then 1 else 0)+(if j=hi e i then 1 else 0)
  else if onEnd e (lo e i) then (if j=lo e i then -1 else 0)
  else if onEnd e (hi e i) then (if j=hi e i then -1 else 0) else 0
def span (e i:Fin 16) (j:Fin 17):Nat:=
  (if j=lo e i then 1 else 0)+(if skip e i ∧ j=lo e i+1 then 1 else 0)
def baseCost (e i:Fin 16):ℚ:=
  if skip e i then DiskCovering.N30.Lower.B17.Curvature.CurvatureMass.basePrices 2 else if onEnd e (lo e i) || onEnd e (hi e i)
    then DiskCovering.N30.Lower.B17.Curvature.CurvatureMass.basePrices 1 else DiskCovering.N30.Lower.B17.Curvature.CurvatureMass.basePrices 0

theorem circle:∀e:Fin 16,(∀i:Fin 16,if skip e i then lo e i=lo e e else hi e i=lo e i+1) ∧
    (∀j:Fin 17,∑i:Fin 16,span e i j=1) ∧ (∀j:Fin 17,∑i:Fin 16,charge e i j=0) ∧
    ((∑i:Fin 16,if skip e i then 1 else 0:Nat)=1) ∧
    (∑i:Fin 16,baseCost e i)=DiskCovering.N30.Lower.B17.Curvature.CurvatureMass.boundaryBase:=by native_decide

theorem prefixes (w:Code) {a:Rim} {b:Fin 3} (mark:w.ear=some (a,b))
    (fit:b.val+2≤advance w a) {n:Nat} (bound:n≤11):
    «prefix» (advance w) n=«prefix» (widthAt w) n+(if a.val<n then 1 else 0):=by
  induction n with
  | zero=>simp [«prefix»]
  | succ n ih=>
    have n11:n<11:=by omega
    have eq:((n:Rim)=a)↔n=a.val:=by
      constructor
      · intro h;have hv:=congrArg Fin.val h;simpa [Nat.mod_eq_of_lt n11] using hv
      · intro h;exact Fin.ext (by simp [h])
    rw [next,next,ih (by omega)]
    by_cases hit:n=a.val
    · have id:=eq.mpr hit
      rw [id]
      simp only [widthAt,fee,mark,ite_true,hit,lt_irrefl,ite_false,Nat.lt_succ_self]
      omega
    · have ne:=mt eq.mp hit
      by_cases less:a.val<n
      · have l:a.val<n+1:=by omega
        simp only [widthAt,fee,mark,ite_eq_right ne,ite_eq_left less,ite_eq_left l];omega
      · have l:¬a.val<n+1:=by omega
        simp only [widthAt,fee,mark,ite_eq_right ne,ite_eq_right less,ite_eq_right l];omega

theorem original_port (w:Code) (count:(∑i:Rim,widthAt w i)=16) {a:Rim} {b:Fin 3}
    (mark:w.ear=some (a,b)) (fit:b.val+2≤advance w a) (j:Rim) (n:Nat) (hn:n≤widthAt w j):
    let e:=position w count ⟨a,⟨b.val,by simp only [widthAt,fee,mark,ite_true];omega⟩⟩
    location w j n=serial e («prefix» (widthAt w) j.val+n):=by
  have ba:b.val<widthAt w a:=by
    simp only [widthAt,fee,mark,ite_true]
    omega
  have pre:=prefixes w mark fit j.isLt.le
  have hwalk (k:ℕ):walked w k=(«prefix» (advance w) k:Fin 17):=rfl
  simp only [location,hwalk,edgeOffset,mark,serial,position,Fin.val_mk,pre,←Nat.cast_add]
  congr 1
  rcases lt_trichotomy a j with lt|rfl|lt
  · have l:=through (widthAt w) lt
    have aj:a.val<j.val:=Fin.lt_def.mp lt
    have ne:j≠a:=ne_of_gt lt
    have rhs:«prefix» (widthAt w) a.val+b.val<«prefix» (widthAt w) j.val+n:=by omega
    simp only [ne,false_and,ite_false,aj,ite_true,rhs]
    omega
  · have aj:¬a.val<a.val:=Nat.lt_irrefl _
    by_cases hlt:b.val<n
    · have rhs:«prefix» (widthAt w) a.val+b.val<«prefix» (widthAt w) a.val+n:=by omega
      simp only [aj,ite_false,true_and,hlt,ite_true,rhs]
      omega
    · have rhs:¬(«prefix» (widthAt w) a.val+b.val<«prefix» (widthAt w) a.val+n):=by omega
      simp only [aj,ite_false,true_and,hlt,rhs]
      omega
  · have l:=through (widthAt w) lt
    have ja:j.val<a.val:=Fin.lt_def.mp lt
    have aj:¬a.val<j.val:=Nat.not_lt.mpr ja.le
    have ne:j≠a:=ne_of_lt lt
    have rhs:¬(«prefix» (widthAt w) a.val+b.val<«prefix» (widthAt w) j.val+n):=by omega
    simp only [ne,false_and,ite_false,aj,rhs]
    omega

theorem registered (w:Code) (count:(∑i:Rim,widthAt w i)=16) {a:Rim} {b:Fin 3}
    (mark:w.ear=some (a,b)) (fit:b.val+2≤advance w a):
    regular w ∧ (∑z:Outer w,DiskCovering.N30.Lower.B17.Curvature.CurvatureCharge.edgeBase w z)=DiskCovering.N30.Lower.B17.Curvature.CurvatureMass.boundaryBase:=by
  have atMark:b.val<widthAt w a:=by simp only [widthAt,fee,mark,ite_true];omega
  let root:Outer w:=⟨a,⟨b.val,atMark⟩⟩
  let E:=ranking w count
  let e:=E root
  have he : e = position w count root := rfl
  have hz (z:Outer w) : (E z).val = «prefix» (widthAt w) z.1.val + z.2.val := rfl
  have left (z:Outer w):start w z=lo e (E z):=by
    rw [start,lo,he,hz z];exact original_port w count mark fit z.1 z.2.val z.2.isLt.le
  have right (z:Outer w):stop w z=hi e (E z):=by
    rw [stop,hi,he,hz z,Nat.add_assoc];exact original_port w count mark fit z.1 (z.2.val+1) z.2.isLt
  have tip:ear w=lo e e:=by simpa only [ear,mark,root,start,e] using left root
  have cutEq (z:Outer w):cut w z=skip e (E z):=by simp only [cut,skip,left,right]
  have touchesEq (j:Fin 17):touches w j=onEnd e j:=by simp only [touches,onEnd,tip]
  have has (z:Outer w) (j:Fin 17):covered w z j=span e (E z) j:=by simp only [covered,span,left,cutEq]
  have ends (z:Outer w) (j:Fin 17):endCharge w z j=charge e (E z) j:=by
    simp only [endCharge,charge,left,right,cutEq,touchesEq]
  have fees (z:Outer w):DiskCovering.N30.Lower.B17.Curvature.CurvatureCharge.edgeBase w z=baseCost e (E z):=by
    simp only [DiskCovering.N30.Lower.B17.Curvature.CurvatureCharge.edgeBase,baseCost,left,right,cutEq,touchesEq]
  obtain ⟨law,sides,cancel,one,charges⟩:=circle e
  refine ⟨⟨fun z=>?_,fun j=>?_,fun j=>?_,?_⟩,?_⟩
  · simpa only [cutEq,left,right,tip] using law (E z)
  · simp only [has,Equiv.sum_comp E (fun i=>span e i j),sides]
  · simp only [ends,Equiv.sum_comp E (fun i=>charge e i j),cancel]
  · simp only [cutEq,Equiv.sum_comp E (fun i:Fin 16=>if skip e i then (1:Nat) else 0)]
    exact one
  · simpa only [fees,Equiv.sum_comp E (baseCost e)] using charges

end DiskCovering.N30.Lower.B17.Curvature.CurvatureRing
