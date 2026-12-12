module

public import DiskCovering.N24.Lower.B14.LeafBillSum
meta import DiskCovering.N24.Lower.B14.LeafBillSum

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafEarBill
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14.LeafLayouts DiskCovering.N24.Lower.B14.LeafBill

/-- Expand one step in the thirteen-step boundary walk. The seam is the
actual guard at zero; the missing owner is strictly after that seam. -/
def liftOwner (mid k : ℕ) := (k+(if mid≤k then 1 else 0))%14

def centerAt (root sig left j h : ℕ) :=
  if j=root ∧ left≤h ∧ h<left+fan sig 9 then 9 else j

def strip (root sig left mid j : ℕ) : List ℕ :=
  let b:=prefixAt root sig j
  let owner (h : ℕ):=liftOwner mid (b+h)
  let es:=(List.range (widthAt root sig j)).map (fun h=>tri (14+centerAt root sig left j h) (owner h) (owner (h+1)))
  let bridge:=if j=root then [tri (owner left) (14+j) 23,tri (owner (left+fan sig 9)) (14+j) 23] else []
  tri (owner 0) (14+(j+7)%8) (14+j)::(es++bridge)

def capTriangle (mid : ℕ) : Triple := ⟨mid-1,mid,(mid+1)%14⟩
def earStrips (root sig left mid : ℕ) :=
  (List.range 8).flatMap (strip root sig left mid) ++ [(capTriangle mid).id]

def specialSlot (root sig left mid : ℕ) : ℕ :=
  let j:=((List.range 8).find? (fun j=>decide (prefixAt root sig j≤mid-1 ∧ mid-1<prefixAt root sig (j+1)))).getD 10
  centerAt root sig left j (mid-1-prefixAt root sig j)

def cut (root sig left mid : ℕ) : Triple :=
  ⟨mid-1,(mid+1)%14,14+specialSlot root sig left mid⟩

def simple (root sig left mid : ℕ) : List Triple :=
  (List.range 8).flatMap fun j=>
    (List.range (widthAt root sig j)).filterMap fun h=>
      let i:=prefixAt root sig j+h
      if i=mid-1 then none else some ⟨liftOwner mid i,liftOwner mid (i+1),14+centerAt root sig left j h⟩

def payment (g : Fin 40) (sig left mid : ℕ) (j : Fin (DiskCovering.N24.Lower.B14.LeafRoutes.terms g).length) : Payment :=
  let q:=(DiskCovering.N24.Lower.B14.LeafRoutes.terms g).get j
  let a:=q.a.val
  let b:=q.b.val
  let c:=q.c.val
  let root:=DiskCovering.N24.Lower.B14.LeafRoutes.root g
  let edge:=if (a+1)%8=b then b else a
  let guard:=liftOwner mid (prefixAt root sig edge)
  let bridge:=liftOwner mid (prefixAt root sig root+left+(if j.val+1=(DiskCovering.N24.Lower.B14.LeafRoutes.terms g).length then fan sig 9 else 0))
  let v:=if c=10 then (if b=9 then bridge else guard) else 14+c
  ⟨q,⟨14+a,14+b,v⟩,if q.paired then some guard else none⟩

def check (g : Fin 40) (sig left mid : ℕ) : Bool :=
  let r:=DiskCovering.N24.Lower.B14.LeafRoutes.root g
  let ps:=List.ofFn (payment g sig left mid)
  let ns:=simple r sig left mid
  let sp:=cut r sig left mid
  let cap:=capTriangle mid
  let fs:=ps.flatMap LeafBill.Payment.faces ++ ns.map LeafBill.Triple.id ++ [sp.id,cap.id]
  ps.all LeafBill.Payment.valid && ns.all (fun f=>f.valid && decide (f.a<14 ∧ f.b=(f.a+1)%14 ∧ 14≤f.c ∧ f.c<24 ∧ f.c≠22)) &&
  sp.valid && cap.valid && decide (14≤sp.c ∧ sp.c<24 ∧ sp.c≠22) &&
  decide (fs.length=32 ∧ (fs.map labels).Nodup) &&
  (fs.mergeSort (·≤·)==((DiskCovering.N24.Lower.B14.LeafLayouts.core g++earStrips r sig left mid).mergeSort (·≤·))) &&
  (((ns.map LeafBill.Triple.a)++[mid-1,mid]).mergeSort (·≤·)==List.range 14) &&
  (List.range 10).all (fun j=>decide (((sp::ns).filter (fun f=>f.c==14+j)).length=fan sig j))

private def groupOK (g : Fin 40) :=
  let r:=DiskCovering.N24.Lower.B14.LeafRoutes.root g
  decide (DiskCovering.N24.Lower.B14.LeafRoutes.ear g=0) || (DiskCovering.N24.Lower.B14.LeafDomain.keys r 1).all (fun sig=>
    (List.range (fan sig r+1)).all (fun left=>
      (List.range 13).all (fun k=>decide (specialSlot r sig left (k+1)+1≠sig%16) || check g sig left (k+1))))

private theorem verified : (List.finRange 40).all groupOK=true := by native_decide

theorem matched {g : Fin 40} {sig left mid : ℕ} (ear : DiskCovering.N24.Lower.B14.LeafRoutes.ear g=1)
    (legal : sig∈DiskCovering.N24.Lower.B14.LeafDomain.keys (DiskCovering.N24.Lower.B14.LeafRoutes.root g) (DiskCovering.N24.Lower.B14.LeafRoutes.ear g))
    (split : left≤fan sig (DiskCovering.N24.Lower.B14.LeafRoutes.root g)) (lo : 1≤mid) (hi : mid<14)
    (slot : specialSlot (DiskCovering.N24.Lower.B14.LeafRoutes.root g) sig left mid +1=sig%16) : check g sig left mid=true := by
  have a:=List.all_eq_true.mp verified g (List.mem_finRange _)
  simp only [groupOK,ear,one_ne_zero,decide_false,Bool.false_or] at a
  rw [ear] at legal
  have b:=List.all_eq_true.mp (List.all_eq_true.mp a sig legal) left (List.mem_range.mpr (by omega))
  have c:=List.all_eq_true.mp b (mid-1) (List.mem_range.mpr (by omega))
  simpa only [show mid-1+1=mid by omega,slot,ne_eq,not_true_eq_false,decide_false,Bool.false_or] using c

end DiskCovering.N24.Lower.B14.LeafEarBill
