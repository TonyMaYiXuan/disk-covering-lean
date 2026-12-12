module

public import DiskCovering.N29.Lower.Residual.Bridge.TwinTypes
meta import DiskCovering.N29.Lower.Residual.Bridge.TwinTypes

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins
open scoped BigOperators Classical
noncomputable section

def cap0 : ℚ := 12990381057/10^10
def unit : ℚ := 10^7
def apex (t : Kind) (right : Bool) : ℚ := ((twinAngle.getD t.val #[]).getD (if right then 1 else 0) 0:ℚ)/unit
def limit (t : Kind) (j : Face t) : ℚ := ((twinCeil.getD t.val #[]).getD j.val 0:ℚ)/unit
def rod (t : Kind) (j : Face t) (h : Fin 3) : ℚ := ((twinRod.getD t.val #[]).getD (3*j.val+h.val) 0:ℚ)/unit
def rate (t : Kind) (j : Face t) (h : Fin 3) : ℚ :=
  if triple t j h=left t then apex t false else if triple t j h=right t then apex t true else 0
def endpoints (t : Kind) (j : Face t) (h : Fin 3) : Node t×Node t :=
  let a := triple t j (h+1)
  let b := triple t j (h+2)
  (min a b,max a b)

theorem same_edges : ∀ t : Kind,∀ e : Node t×Node t,
    (∑ j,∑ h : Fin 3,if endpoints t j h=e then rod t j h else 0)=0 := by native_decide

theorem rod_cancel (t : Kind) (cost : Node t×Node t→ℝ) :
    (∑ j,∑ h : Fin 3,(rod t j h:ℝ)*cost (endpoints t j h))=0 := by
  have one (j : Face t) (h : Fin 3) :
      ((rod t j h:ℝ)*cost (endpoints t j h))=∑ e : Node t×Node t,
        (if endpoints t j h=e then (rod t j h:ℝ) else 0)*cost e := by
    simp [ite_mul,Finset.sum_ite_eq]
  let costAt (e : Node t×Node t) (j : Face t) (h : Fin 3) :=
    (if endpoints t j h=e then (rod t j h:ℝ) else 0)*cost e
  have inner (j : Face t) :
      (∑ h : Fin 3,∑ e : Node t×Node t,costAt e j h)=∑ e,∑ h : Fin 3,costAt e j h := Finset.sum_comm
  calc
    _ = ∑ j,∑ h : Fin 3,∑ e : Node t×Node t,costAt e j h :=
      Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun h _ => one j h))
    _ = ∑ j,∑ e,∑ h : Fin 3,costAt e j h := Finset.sum_congr rfl (fun j _ => inner j)
    _ = ∑ e,∑ j,∑ h : Fin 3,costAt e j h := Finset.sum_comm
    _ = ∑ e : Node t×Node t,(∑ j,∑ h : Fin 3,if endpoints t j h=e then (rod t j h:ℝ) else 0)*cost e := by
      simp only [costAt,Finset.sum_mul]
    _ = _ := by
      have z (e : Node t×Node t) : (∑ j,∑ h : Fin 3,if endpoints t j h=e then (rod t j h:ℝ) else 0)=0 := by
        have h := congrArg (fun a : ℚ => (a : ℝ)) (same_edges t e)
        push_cast [apply_ite] at h
        exact h
      simp_rw [z,zero_mul,Finset.sum_const_zero]

theorem apex_rows : ∀ t : Kind,
    (∑ j : Face t,limit t j)-2*(if 0≤apex t false+apex t true then 3141592/1000000 else 3141593/1000000)*
      (apex t false+apex t true)+(11-(8+t.val):ℕ)*cap0 < 13934/1000 := by native_decide

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins
