module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansNormal
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleSelection

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Role
open DiskCovering.Exact.Interval DiskCovering.N29.Lower.B17.B17Unit22 Fan.B17Unit22.FanProduct Fan.B17Unit22.FanFine Fan.B17Unit22.FanArcs
open Fan.B17Unit22.FanOrdinary Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle DiskCovering.Exact.Interval.ScalarTrigInterval

def parent (a:Fin 128):Fin 64:=⟨a.val/2,by omega⟩
def entry (data:Array ℤ) (k:Nat) (jump:Bool) (b:Fin 64) (r:Fin 4):ℤ:=
  data.getD ((((2*k+if jump then 1 else 0)*64+b.val)*4)+r.val) 0
def left (r:Fin 4):Bool:=decide (r=1 ∨ r=3)
def right (r:Fin 4):Bool:=decide (r=2 ∨ r=3)
def number (r:Fin 4):Fin 3:=⟨(if left r then 1 else 0)+(if right r then 1 else 0),by split <;> split <;> decide⟩
def zid (t:Leaf):Fin 4097:=
  ⟨min 4096 (⌊512*(dLow t+min 4 (dHigh t))⌋:ℤ).toNat,by have h:=Nat.min_le_left 4096 (⌊512*(dLow t+min 4 (dHigh t))⌋:ℤ).toNat;omega⟩
def selected (t:Leaf) (r:Fin 4):DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Triangle.Line:=line (number r) (zid t)
def roof (t:Leaf) (r:Fin 4):ℤ:=
  let q:=selected t r
  ⌈(unit:ℚ)*(q.cap+q.slope*(if 0≤q.slope then min 4 (dHigh t) else dLow t))⌉
def indexFor (t:Leaf) (A B:Bounds) (jump:Bool):Nat:=
  max (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays.index A B (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays.sineBox t) (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays.cosBox t)) (if jump then 0 else DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays.normIndex t A)
def credit (t:Leaf) (jump:Bool) (r:Fin 4):ℤ:=
  if r=3 then ⌊(unit:ℚ)*piBounds.lo*(1-(t.hi:ℚ)/65536)/5⌋
  else if r=0 then 0 else
    let k:=if r=1 then indexFor t t.A t.B jump else indexFor t t.B t.A jump
    ⌊(unit:ℚ)*piBounds.lo*((k:ℚ)/512)/5⌋
def fee (t:Leaf) (jump:Bool) (r:Fin 4):ℤ:=
  min (fareAt t t.lo) (fareAt t t.hi)-roof t r+credit t jump r
def dead (t:Leaf) (jump:Bool):Bool:=decide (4<dLow t) ||
   (!jump && (normalBad t || DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays.impossible t t.A || DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Rays.impossible t t.B))
def rowOK (j:Bool) (a b:Fin 128) (cost:Fin 4→ℤ):Bool:=
  let m:=limit j a b
  (List.range (width m)).all fun k=>
    let t:=slice a b m k
    dead t j || decide (∀ r:Fin 4,cost r≤fee t j r)

private theorem credit_nonneg_of_not_both (t : Leaf) (jump : Bool) (r : Fin 4) (hr : r ≠ 3) :
    0 ≤ credit t jump r := by
  unfold credit
  rw [ite_eq_right hr]
  split
  · exact le_rfl
  · apply Int.floor_nonneg.mpr
    have pi_pos : (0 : ℚ) ≤ piBounds.lo := by norm_num [piBounds]
    positivity

private def feeOK (t : Leaf) (jump : Bool) (r : Fin 4) (base cost : ℤ) : Bool :=
  let fare := base - roof t r
  (r != 3 && decide (cost ≤ fare)) || decide (cost ≤ fare + credit t jump r)

private theorem feeOK_eq (t : Leaf) (jump : Bool) (r : Fin 4) (cost : ℤ) :
    feeOK t jump r (min (fareAt t t.lo) (fareAt t t.hi)) cost = decide (cost ≤ fee t jump r) := by
  unfold feeOK fee
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  exact ⟨fun h => h.elim
    (fun ⟨hr, bound⟩ => bound.trans (le_add_of_nonneg_right (credit_nonneg_of_not_both t jump r hr)))
    id, Or.inr⟩

@[no_expose] def rowOKFast (j : Bool) (a b : Fin 128) (cost : Fin 4 → ℤ) : Bool :=
  let m := limit j a b
  (List.range (width m)).all fun k =>
    let t := slice a b m k
    dead t j ||
      let base := min (fareAt t t.lo) (fareAt t t.hi)
      decide (∀ r : Fin 4, feeOK t j r base (cost r) = true)

@[csimp] theorem rowOK_eq_fast : rowOK = rowOKFast := by
  funext j a b cost
  simp only [rowOK, rowOKFast, feeOK_eq, decide_eq_true_eq]

def valid (start size:Nat) (data:Array ℤ):Bool:=decide (data.size=512*size ∧
    ∀ a:Fin 128,start≤(parent a).val→(parent a).val<start+size→
    ∀ j:Bool,∀ b:Fin 128,rowOK j a b (fun r=>entry data ((parent a).val-start) j (parent b) r)=true)
theorem sound_rows (start size:Nat) (data:Array ℤ) (ok:valid start size data=true)
    (j:Bool) (a b:Fin 128) (mem:start≤(parent a).val ∧ (parent a).val<start+size):
    rowOK j a b (fun r=>entry data ((parent a).val-start) j (parent b) r)=true:=
  (of_decide_eq_true ok).2 a mem.1 mem.2 j b

theorem chord_roof {t:Leaf} {a b:Point} (P:Domain t a b) (diam:sqDist a b≤4) (r:Fin 4):
    (unit:ℝ)*(((selected t r).cap:ℝ)+((selected t r).slope:ℝ)*sqDist a b)≤(roof t r:ℝ):=by
  let q:=selected t r
  have B:=boxes P
  have ql:∀ h:ℚ,(unit:ℝ)*((q.cap:ℝ)+(q.slope:ℝ)*(h:ℝ))≤(⌈(unit:ℚ)*(q.cap+q.slope*h)⌉:ℝ):=
    fun h=>by exact_mod_cast Int.le_ceil ((unit:ℚ)*(q.cap+q.slope*h))
  have bounded:sqDist a b≤((min 4 (dHigh t):ℚ):ℝ):=by push_cast;exact le_min diam B.distHi
  by_cases h:0≤q.slope
  · have d:=mul_le_mul_of_nonneg_left bounded (show (0:ℝ)≤q.slope by exact_mod_cast h)
    have upper:=(mul_le_mul_of_nonneg_left (add_le_add (le_refl (q.cap:ℝ)) d) (by norm_num [unit]:(0:ℝ)≤unit)).trans (ql _)
    simpa only [roof,show selected t r=q from rfl,ite_eq_left h] using upper
  · have d:=mul_le_mul_of_nonpos_left B.distLo (show (q.slope:ℝ)≤0 by exact_mod_cast le_of_not_ge h)
    have upper:=(mul_le_mul_of_nonneg_left (add_le_add (le_refl (q.cap:ℝ)) d) (by norm_num [unit]:(0:ℝ)≤unit)).trans (ql _)
    simpa only [roof,show selected t r=q from rfl,ite_eq_right h] using upper

end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Role
