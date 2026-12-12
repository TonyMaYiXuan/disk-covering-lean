module

public import DiskCovering.N29.Lower.Residual.Bridge.AreaPhase
public import DiskCovering.N29.Lower.Residual.Bridge.AreaBounds
public import DiskCovering.N29.Lower.Residual.Twelve.AreaPrice

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea
open DiskCovering.N29.Lower.Residual.Receiver (outer shell)
open Geometry.Basic (dot)
open Geometry.Rod (orient)
open Geometry.Radial (sqDist_swap)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows
open Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price (CellN Valid)
open scoped BigOperators Classical Fin.NatCast
noncomputable section

abbrev N := Fin 72
abbrev T := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site×DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site×DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site
abbrev F := Fin 28
abbrev Tag := Fin 347
def q (i : Slot) : N := ⟨i.val,by omega⟩
def o (i : Slot) : N := ⟨17+i.val,by omega⟩
def s (i : Small) : N := ⟨34+i.val,by omega⟩
def w (i : F) : N := ⟨44+i.val,by omega⟩
def node (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) := (slotCode i).elim s o
def atSite (t : T) (k : Fin 3) := ![t.1,t.2.1,t.2.2] k
def siteSet (t : T) : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site := {t.1,t.2.1,t.2.2}
def trips (g : Run→ℕ) := (List.finRange 11).flatMap (fun t =>
  ((List.range (g t)).map (fun k =>
      let j := ((startAt g t+k:ℕ):Slot)
      (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer j,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (j+1),DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk t)))) ++
  [(DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk (t+1)),DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk t),DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer ((startAt g t+g t:ℕ):Slot))])
def face (g : Run→ℕ) (j : F) : T := (trips g)[j.val]?.getD (0,0,0)
def triangleRows (g : Run→ℕ) := ∀ j,siteSet (face g j)∈centers g
instance (g : Run→ℕ) : Decidable (triangleRows g) := by unfold triangleRows;infer_instance
def edges (g : Run→ℕ) (j : F) (k : Fin 3) := atom (.sq (w j) (node (atSite (face g j) k)))
def poly {m : ℕ} [NeZero m] (k : Fin m→N) := weight (1/2) (all fun i : Fin m => atom (.determinant (k i) (k (i+1))))
def chargeQ := poly q++weight (1/8) (all fun i : Slot => atom (.sq (q i) (q (i+1))))
def row (g : Run→ℕ) (e : Tag) : CellN 72 :=
  let a := e.val
  if a<34 then
    let i : Slot := ((a/2:ℕ):Slot)
    ⟨atom (.sq (q i) (o (if a%2=0 then i else i+1))),1,0,false⟩
  else if a<118 then
    let j : F := (((a-34)/3:ℕ):F)
    let k : Fin 3 := ((a-34:ℕ):Fin 3)
    ⟨edges g j k,1,0,false⟩
  else if a<121 then
    if a=118 then ⟨poly o,39*(13/10),0,false⟩
    else ⟨poly (fun j => s (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j)),11*(13/10),0,false⟩
  else if a<257 then
    let i : Slot := (((a-121)/8:ℕ):Slot)
    let k : Fin 8 := ((a-121:ℕ):Fin 8)
    let j := i+((k.val+1:ℕ):Slot)
    let p := sourceWindow k
    ⟨weight (-p.c) (atom (.scalar (q i) (q j)))++weight (-p.s) (atom (.determinant (q i) (q j))),0,p.intercept,false⟩
  else if a<313 then
    let j : F := (((a-257)/2:ℕ):F)
    let k : Fin 2 := ((a-257:ℕ):Fin 2)
    ⟨edges g j k.succ++weight (-1) (edges g j 0),0,0,true⟩
  else if a<330 then
    let i : Slot := ((a-313:ℕ):Slot)
    ⟨atom (.sq (q i) (o i))++weight (-1) (atom (.sq (q i) (o (i+1)))),0,0,true⟩
  else
    let i : Slot := ((a-330:ℕ):Slot)
    ⟨atom (.scalar (q i) (q i)),0,1,true⟩

def put (q' : Slot→Point) (c : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site→Point) (v : F→Point) (i : N) : Point :=
  if a : i.val<17 then q' ⟨i.val,a⟩ else if b : i.val<34 then c (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer ⟨i.val-17,by omega⟩)
  else if h : i.val<44 then c (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner ⟨i.val-34,by omega⟩) else v ⟨i.val-44,by omega⟩

@[simp] theorem put_q (a c v) (i : Slot) : put a c v (q i)=a i := by simp [put,q,i.isLt]
@[simp] theorem put_o (a c v) (i : Slot) : put a c v (o i)=c (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i) := by
  have lo : ¬17+i.val<17 := by omega
  have hi : 17+i.val<34 := by omega
  simp only [put,o,lo,hi,dite_false,dite_true,Nat.add_sub_cancel_left,Fin.eta]
@[simp] theorem put_s (a c v) (i : Small) : put a c v (s i)=c (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner i) := by
  have low : ¬34+i.val<17 := by omega
  have mid : ¬34+i.val<34 := by omega
  have high : 34+i.val<44 := by omega
  simp only [put,s,low,mid,high,dite_false,dite_true,Nat.add_sub_cancel_left,Fin.eta]
@[simp] theorem put_w (a c v) (i : F) : put a c v (w i)=v i := by
  have low : ¬44+i.val<17 := by omega
  have mid : ¬44+i.val<34 := by omega
  have high : ¬44+i.val<44 := by omega
  simp only [put,w,low,mid,high,dite_false,Nat.add_sub_cancel_left,Fin.eta]
@[simp] theorem put_site (a c v) (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) : put a c v (node i)=c i := by
  rcases (by decide : ∀ i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site,(∃ t,i=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer t) ∨ (∃ t,i=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner t)) i with ⟨t,rfl⟩|⟨t,rfl⟩
  · simp [node,(by decide : ∀ t,slotCode (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer t)=.inr t) t]
  · simp [node,(by decide : ∀ t,slotCode (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner t)=.inl t) t]

theorem poly_eval {m : ℕ} [NeZero m] (z : N→Point) (k : Fin m→N) : value z (poly k)=∑ j,flow (z (k j)) (z (k (j+1))) := by
  simp only [poly,value_weight,value_all,value_one,Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,flow,←Finset.sum_div]
  push_cast;ring

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n} {g : Run→ℕ}

theorem realization (R : Physical D x g) (T₀ : Remaining D Q hb x) (f : Bool) (ok : «matches» g f=true)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) (rows : triangleRows (sourceFor g f)) :
    ∃ z : N→Point,(floorCharge:ℝ)≤value z chargeQ ∧ ∀ e,Valid z r (row (sourceFor g f) e) := by
  obtain ⟨U,qa,cc⟩ := source_geometry R f ok
  let G := sourceFor g f
  have fdata (j : F) := R.rods _ ((of_decide_eq_true ok) _ (rows j))
  choose orig paid using fdata
  let v := fun j => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (orig j)
  let z := put U.anchor (centerSite R f) v
  have centerSame : U.center=centerSite R f := cc
  have hd (j : F) (k : Fin 3) : value z (edges G j k)≤r^2 ∧ value z (edges G j k)=value z (edges G j 0) := by
    have mem (k : Fin 3) : R.label (oldSite g f (atSite (face G j) k))∈((siteSet (face G j)).image (oldSite g f)).image R.label := by
      apply Finset.mem_image_of_mem;apply Finset.mem_image_of_mem;fin_cases k <;> simp [atSite,siteSet]
    simp only [edges,value_one,Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,z,put_w,put_site,v,centerSite,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient,sqDist_swap (orig j)]
    exact ⟨(paid j).2.1 _ (mem k),(paid j).2.2 _ (mem k) _ (mem 0)⟩
  have seam (i : Slot) : sqDist (U.anchor i) (centerSite R f (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i))≤r^2 ∧
      sqDist (U.anchor i) (centerSite R f (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i))=sqDist (U.anchor i) (centerSite R f (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (i+1))) := by
    have key := (by decide : ∀ i,slotCode (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i)=.inr i)
    have eq : oldOwner g f i=(if f then oldHand g f i+1 else oldHand g f i) ∧
        oldOwner g f (i+1)=(if f then oldHand g f i else oldHand g f i+1) := by
      cases f with
      | false => exact ⟨rfl,rfl⟩
      | true =>
        change pivot g-i=pivot g-i-1+1 ∧ pivot g-(i+1)=pivot g-i-1
        constructor <;> abel
    have cost := R.seam (oldHand g f i)
    simp only [qa,centerSite,oldSite,key,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient,eq.1,eq.2,sqDist_swap (R.hand _)]
    cases f <;> simp_all
  have obj : value z chargeQ=charge U.anchor := by
    simp only [chargeQ,poly_eval,value_append,value_weight,value_all,value_one,Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,z,put_q,
      charge,flow,Finset.sum_add_distrib,←Finset.sum_div];push_cast;ring
  refine ⟨z,by rw [obj];exact jensen U.order,fun e => ?_⟩
  unfold row
  dsimp only
  split
  · let i : Slot := ((e.val/2:ℕ):Slot)
    simp only [Valid,Bool.false_eq_true,ite_false,Rat.cast_one,Rat.cast_zero,one_mul,add_zero,
      value_one,Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,z,put_q,put_o]
    split
    · exact (seam i).1
    · exact (seam i).2.symm.trans_le (seam i).1
  split
  · simpa [Valid] using (hd _ _).1
  split
  · split
    · simpa [Valid,poly_eval,z,outerPoly] using charge_owner R f hn
    · simpa [Valid,poly_eval,z,centralPoly,Nine.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows.Patches.flux9] using charge_shell R T₀ f ok A M W hu hn P hs
  split
  · let i : Slot := (((e.val-121)/8:ℕ):Slot)
    let k : Fin 8 := ((e.val-121:ℕ):Fin 8)
    simp only [Valid,Bool.false_eq_true,ite_false,Rat.cast_zero,zero_mul,zero_add,
      value_append,value_weight,value_one,Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_neg,z,put_q]
    have bound := source_support U.order i k
    dsimp only at bound
    simpa only [sub_eq_add_neg,neg_mul] using bound
  split
  · let j : F := (((e.val-257)/2:ℕ):F)
    let k : Fin 2 := ((e.val-257:ℕ):Fin 2)
    have same := (hd j k.succ).2
    simp only [Valid,ite_true,Rat.cast_zero,zero_mul,add_zero,value_append,value_weight,
      Rat.cast_neg,Rat.cast_one,neg_one_mul]
    change value z (edges G j k.succ)+ -value z (edges G j 0)=0
    rw [same,add_neg_cancel]
  split
  · let i : Slot := ((e.val-313:ℕ):Slot)
    simp only [Valid,ite_true,Rat.cast_zero,zero_mul,add_zero,value_append,value_weight,
      value_one,Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,Rat.cast_neg,Rat.cast_one,neg_one_mul,z,put_q,put_o]
    change sqDist (U.anchor i) (centerSite R f (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i))+
      -sqDist (U.anchor i) (centerSite R f (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (i+1)))=0
    rw [(seam i).2,add_neg_cancel]
  · have unit (i : Slot) : Geometry.Basic.dot (U.anchor i) (U.anchor i)=1 := by
      have h := U.order.unit_length i;dsimp [Geometry.Basic.dot,normSq] at *;nlinarith only [h]
    simp only [Valid,ite_true,Rat.cast_zero,Rat.cast_one,zero_mul,zero_add,value_one,
      Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,z,put_q,unit]

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea
