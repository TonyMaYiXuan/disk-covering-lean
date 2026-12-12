module

public import DiskCovering.N24.Lower.B15.OuterSizes
public import DiskCovering.N24.Lower.B15.Circle.Frame
public import DiskCovering.N24.Lower.B15.Rings.Terminal

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.ActualClock
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.N24.Lower.B15.Circle Circle.CoreLabels Circle.CoreCatalogue DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.N24.Lower.B15.SharpMap
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (H : ActualLayer D C)
variable (hb : D.B=15) (a : Action)

def order (i : Fin 8) := (sitePort a i).cast H.shells.symm
def len (i : Fin 8) := DiskCovering.N24.Lower.B15.OuterSizes.steps D C (order D C H a i)
def flip (a : Action) := decide (8≤a.val)
def physical (i : Fin 8) (k : Fin (len D C H a i)) : DiskCovering.N24.Lower.B15.OuterPrices.positions D C :=
  ⟨order D C H a i,⟨if flip a then len D C H a i-1-k.val else k.val,by
    have hk := k.isLt
    change (if flip a then len D C H a i - 1 - k.val else k.val) < len D C H a i
    split <;> omega⟩⟩

def row (i : Fin 8) : List ℕ :=
  List.ofFn (fun k : Fin (len D C H a i)=>DiskCovering.N24.Lower.B15.OuterPrices.span D C H (physical D C H a i k))

def owner (i : Fin 8) (j : ℕ) (hj : j≤len D C H a i) : Fin D.B :=
  let s:=order D C H a i
  ownerAt D C s (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H)
    ⟨if flip a then len D C H a i-j else j,by
      have long:=(end_supports D C s).1
      change j≤(star D C s).length-3 at hj
      change (if flip a then (star D C s).length-3-j else j)<(star D C s).length-2
      split <;> omega⟩

def signed (rev : Bool) (j : ℕ) : Fin 15 := if rev then -Fin.ofNat 15 j else Fin.ofNat 15 j

theorem signed_add (rev : Bool) (i j : ℕ) : signed rev (i+j)=signed rev i+signed rev j := by
  have add : Fin.ofNat 15 (i + j) = Fin.ofNat 15 i + Fin.ofNat 15 j := by
    apply Fin.ext
    rw [Fin.val_ofNat, Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, ← Nat.add_mod]
  cases rev
  · exact add
  · change -Fin.ofNat 15 (i + j) = -Fin.ofNat 15 i + -Fin.ofNat 15 j
    rw [add, neg_add]

theorem endpoints (i : Fin 8) (j : Fin (len D C H a i)) :
    let p:=physical D C H a i j
    let e:=DiskCovering.N24.Lower.B15.OuterPrices.ends D C H p
    (owner D C H a i j.val j.isLt.le,owner D C H a i (j.val+1) j.isLt)=
      if flip a then (e.2,e.1) else e := by
  have jl := j.isLt
  dsimp only [owner, physical, DiskCovering.N24.Lower.B15.OuterPrices.ends, DiskCovering.N24.Lower.B15.OuterPrices.label]
  by_cases rev : flip a = true
  · simp only [rev, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero]
    apply Prod.ext <;>
      apply congrArg (ownerAt D C (order D C H a i) (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H)) <;>
      apply Fin.ext <;> dsimp only <;> omega
  · simp only [rev, ite_false, ite_true, Bool.false_eq_true, Nat.add_zero]

theorem movement (i : Fin 8) (j : Fin (len D C H a i)) :
    (owner D C H a i (j.val+1) j.isLt).cast hb =
    (owner D C H a i j.val j.isLt.le).cast hb+signed (flip a) (DiskCovering.N24.Lower.B15.OuterPrices.span D C H (physical D C H a i j)) := by
  let p:=physical D C H a i j
  let e:=DiskCovering.N24.Lower.B15.OuterPrices.ends D C H p
  let m:=DiskCovering.N24.Lower.B15.OuterPrices.span D C H p
  have step:=(congrArg Fin.val (DiskCovering.N24.Lower.B15.OuterPrices.endpoint D C H p))
  rw [DiskCovering.N24.Lower.Geometry.GuardPocket.step_val] at step
  change (e.1.val + m) % D.B = e.2.val at step
  have step15 := (congrArg (fun n => (e.1.val + m) % n) hb).symm.trans step
  have eq : e.2.cast hb=e.1.cast hb+Fin.ofNat 15 m := Fin.ext (by
    change e.2.val=(e.1.val+(m%15))%15
    rw [Nat.add_mod_mod];exact step15.symm)
  have dir : (owner D C H a i j.val j.isLt.le, owner D C H a i (j.val + 1) j.isLt) =
      if flip a then (e.2, e.1) else e := endpoints D C H a i j
  by_cases rev : flip a=true
  · rw [ite_eq_left rev] at dir
    have left : owner D C H a i j.val j.isLt.le = e.2 := congrArg Prod.fst dir
    have right : owner D C H a i (j.val + 1) j.isLt = e.1 := congrArg Prod.snd dir
    rw [signed, ite_eq_left rev, left, right]
    change e.1.cast hb=e.2.cast hb+ -(Fin.ofNat 15 m)
    rw [eq];abel
  · rw [ite_eq_right rev] at dir
    have left : owner D C H a i j.val j.isLt.le = e.1 := congrArg Prod.fst dir
    have right : owner D C H a i (j.val + 1) j.isLt = e.2 := congrArg Prod.snd dir
    rw [signed, ite_eq_right rev, left, right]
    exact eq

def before (w : List ℕ) (k : ℕ) := (w.take k).sum
def offset (W : Fin 8→List ℕ) (s : ℕ) := ((List.range s).map (fun j=>(W ⟨j % 8, Nat.mod_lt _ (by decide)⟩).sum)).sum
def base := (owner D C H a 0 0 (Nat.zero_le _)).cast hb

theorem nextBefore (xs : List ℕ) {j : ℕ} (lt : j<xs.length) :
    before xs (j+1)=before xs j+xs[j] := by
  rw [before,before,←List.take_concat_get' xs j lt,List.sum_append,List.sum_singleton]

theorem advance (i : Fin 8) (j : ℕ) (hj : j≤len D C H a i) :
    (owner D C H a i j hj).cast hb=(owner D C H a i 0 (Nat.zero_le _)).cast hb+
       signed (flip a) (before (row D C H a i) j) := by
  induction j with
  | zero=>simp [before,signed]
  | succ j ih=>
    let k : Fin (len D C H a i):=⟨j,by omega⟩
    have n : j<(row D C H a i).length := by simpa only [row,List.length_ofFn] using k.isLt
    rw [nextBefore _ n,signed_add,←add_assoc,←ih k.isLt.le]
    simpa [row,k] using movement D C H hb a i k

include hb in
theorem ends (hr : R≤comparisonRadius) (s : Fin C.rim.size) :
    let n:=DiskCovering.N24.Lower.B15.OuterSizes.steps D C s
    let o:=ownerAt D C s (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H)
    (∀ j,j.val=0 → o j=guard D C (previous C.rim s)) ∧
    (∀ j,j.val=n → o j=guard D C s) := by
  obtain ⟨_,_,_,_,first,last⟩:=DiskCovering.N24.Lower.B15.OriginalFans.increasing_fan D hr hb C H s (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H)
  refine ⟨first,fun j h=>last j ?_⟩
  have long:=(end_supports D C s).1
  change j.val=(star D C s).length-3 at h
  omega

include hb in
theorem joins (hr : R≤comparisonRadius) (i : Fin 8) :
    owner D C H a i (len D C H a i) le_rfl=
      owner D C H a (finRotate 8 i) 0 (Nat.zero_le _) := by
  let x:=order D C H a i
  let y:=order D C H a (finRotate 8 i)
  by_cases dir : a.val<8
  · have rev : flip a=false:=by simp [flip,show ¬8≤a.val by omega]
    have ne : y=finRotate C.rim.size x :=
      (congrArg (Fin.cast H.shells.symm) (forward_step a dir i)).trans (transport_step D C H.shells _)
    rw [show owner D C H a i (len D C H a i) le_rfl=guard D C x from
      (ends D C H hb hr x).2 _ (by simp [rev, len, x]),
      show owner D C H a (finRotate 8 i) 0 (Nat.zero_le _)=guard D C (previous C.rim y) from
      (ends D C H hb hr y).1 _ (by simp [rev]),ne]
    exact congrArg (guard D C) ((finRotate C.rim.size).symm_apply_apply x).symm
  · have rev : flip a=true:=by simp [flip,show 8≤a.val by omega]
    have ne : x=finRotate C.rim.size y :=
      (congrArg (Fin.cast H.shells.symm) (backward_step a dir i)).trans (transport_step D C H.shells _)
    rw [show owner D C H a i (len D C H a i) le_rfl=guard D C (previous C.rim x) from
      (ends D C H hb hr x).1 _ (by simp [rev]),
      show owner D C H a (finRotate 8 i) 0 (Nat.zero_le _)=guard D C y from
      (ends D C H hb hr y).2 _ (by
        change (if flip a then len D C H a (finRotate 8 i) - 0 else 0) = len D C H a (finRotate 8 i)
        simp [rev]),ne]
    exact congrArg (guard D C) ((finRotate C.rim.size).symm_apply_apply y)

theorem starts (hr : R≤comparisonRadius) (i : Fin 8) :
    (owner D C H a i 0 (Nat.zero_le _)).cast hb =
      base D C H hb a+signed (flip a) (offset (row D C H a) i.val) := by
  refine Fin.induction ?_ (fun k ih=>?_) i
  · simp [base,offset,signed]
  · let u:=k.castSucc
    have rot : finRotate 8 u=k.succ:=Fin.ext (by rw [finRotate_val]; exact Nat.mod_eq_of_lt k.succ.isLt)
    have endAt:=advance D C H hb a u (len D C H a u) le_rfl
    have last : before (row D C H a u) (len D C H a u)=(row D C H a u).sum := by
      unfold before
      have size : (row D C H a u).length = len D C H a u := List.length_ofFn
      rw [← size, List.take_length]
    have join:=joins D C H hb a hr u
    rw [rot] at join
    rw [←join,endAt,last,ih]
    have next : offset (row D C H a) k.succ.val=offset (row D C H a) u.val+(row D C H a u).sum := by
      have mod := Nat.mod_eq_of_lt (show k.val < 8 from k.isLt.trans (by decide))
      simp [offset, List.range_succ, mod, u]
      rfl
    rw [next,signed_add,add_assoc]

def indexAtSlot (n : ℕ) := (base D C H hb a+signed (flip a) n).cast hb.symm
def ownerAtSlot (n : ℕ) := D.boundary.owner (indexAtSlot D C H hb a n)

theorem placed_node (hr : R≤comparisonRadius) (i : Fin 8) (j : ℕ) (hj : j≤len D C H a i) :
    D.boundary.owner (owner D C H a i j hj)=ownerAtSlot D C H hb a
      (offset (row D C H a) i.val+before (row D C H a i) j) := by
  have hit:=advance D C H hb a i j hj
  rw [starts D C H hb a hr,add_assoc,←signed_add] at hit
  have eq := congrArg (Fin.cast hb.symm) hit
  exact congrArg D.boundary.owner (by simpa only [Fin.cast_cast, Fin.cast_eq_self, indexAtSlot] using eq)

end
end DiskCovering.N24.Lower.B15.Rings.ActualClock
