module

public import DiskCovering.N29.Lower.B15.FullDrawing

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners switchPoint)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured side)
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {n m : ℕ} [NeZero m] {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n}

def spin (a : Fin m) (b : Bool) : Fin m ≃ Fin m where
  toFun x := if b then a-x else a+x
  invFun x := if b then a-x else x-a
  left_inv x := by cases b <;> simp
  right_inv x := by cases b <;> simp
theorem spin_eq {T : Frame m} (P : Course T) (j : Fin m) : site P j=spin (T.side P.start) P.flip j := by
  have h : (j.val:Fin m)=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simp only [site,point,spin,Equiv.coe_fn_mk,h]

theorem sources {T : Frame m} {hb : (positiveOwners d).card=15} {A : Full D Q v o} (R : Reading A hb T)
    (P : Course T) (h : m=10) :
    let g := fun j : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.S => runs P (finCongr h.symm j)
    ∃ idx : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.Id,∃ b : Bool,∃ a : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.S,(DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.price idx=(-1) ∨ 0≤DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.price idx) ∧
      ∀ j,g j=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.gAt idx (if b then a-j else a+j) := by
  subst m
  let g := runs P
  let e := spin (T.side P.start) P.flip
  have matchSlot (j) : g j=multiplicity T (e j) := (actual_lengths P j).trans (congrArg (multiplicity T) (spin_eq P j))
  have cap (j) : g j≤2 := (matchSlot j).trans_le (R.caps _)
  have total : (∑ j,g j)=15 := by
    simp only [matchSlot];exact (e.sum_comp (multiplicity T)).trans R.exactSum
  have zeros : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.zeroes g=count T 0 := by
    have p := e.sum_comp (fun j => if multiplicity T j=0 then (1:ℕ) else 0)
    change (∑ j : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.S,if multiplicity T (e j)=0 then 1 else 0)=(∑ j : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.S,if multiplicity T j=0 then 1 else 0) at p
    change (Finset.univ.filter (fun j : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.S => g j=0)).card =
      (Finset.univ.filter (fun j : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.S => multiplicity T j=0)).card
    have filters : (Finset.univ.filter (fun j : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.S => g j=0)) =
        Finset.univ.filter (fun j : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.S => multiplicity T (e j)=0) :=
      Finset.filter_congr (fun j _ => by rw [matchSlot j])
    rw [filters]
    simpa only [Finset.sum_boole,Nat.cast_id] using p
  obtain ⟨_,_,cost,tab⟩ := DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.table g cap total (zeros.trans_le (R.ten rfl).1)
  let a := (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.address g).toNat
  refine ⟨DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.index a,decide (a/10%2≠0),((a%10:ℕ):DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.S),cost,?_⟩
  intro j;by_cases b : a/10%2=0 <;> simpa [a,g,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.axis,b] using tab j

def Placed {hb : (positiveOwners d).card=15} (_A : Full D Q v o) (T : Frame m) :=
  ∃ (P : Course T) (B : Drawn (runs P) r),
    (∀ j,B.inner j=d (v (site P j))) ∧ (∀ i,B.outer i=d (ownerAt D hb (P.start+i))) ∧
    (∀ i,B.hand i=switchPoint D.turns (slot hb (P.start+i))) ∧
    ∀ h : m=10,let g := fun j : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.S => runs P (finCongr h.symm j)
      ∃ idx : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.Id,∃ b : Bool,∃ a : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.S,(DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.price idx=(-1) ∨ 0≤DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.price idx) ∧
        ∀ j,g j=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.gAt idx (if b then a-j else a+j)

def Actual {hb : (positiveOwners d).card=15} (A : Full D Q v o) (T : Frame m) :=
  ∃ h : 0<m,let : NeZero m := ⟨Nat.ne_of_gt h⟩
    Placed (hb:=hb) A T

theorem original (size : m=10 ∨ m=11 ∨ m=12) {hb : (positiveOwners d).card=15} {A : Full D Q v o}
    (M : Measured A) {T : Frame m} (R : Reading A hb T) : Placed (hb:=hb) A T := by
  have even : Balanced T := by simpa only [Balanced,finRotate_apply] using R.balance
  obtain ⟨P⟩ := course size T even
  obtain ⟨B,hv,ho,ha⟩ := drawn M R P
  exact ⟨P,B,hv,ho,ha,sources R P⟩

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths
