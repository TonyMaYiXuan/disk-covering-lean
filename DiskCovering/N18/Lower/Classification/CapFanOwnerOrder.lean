module

public import DiskCovering.N18.Lower.Classification.CapFanOrientation
public import DiskCovering.N18.Lower.Classification.PhysicalSiteLabeling
meta import DiskCovering.N18.Lower.Classification.CapFanOrientation
meta import DiskCovering.N18.Lower.Classification.PhysicalSiteLabeling

@[expose] public section

/-! The outer reindexing is a genuine rotation or reflection of all
original owners.  These small finite checks only establish identities of
the explicit cyclic map; they do not select a cap or a face. -/

namespace DiskCovering.N18.Lower.Classification.Census

open Geometry.FiniteComplex.FiniteDirectedCycles

def outerOrder (B : Nat) (start : Fin B) (reverse : Bool) (i : Fin B) : Fin B :=
  ⟨if reverse then (start.val+B-i.val)%B else (start.val+i.val)%B,by
    have hB : 0<B := Nat.zero_lt_of_lt start.isLt
    split <;> exact Nat.mod_lt _ hB⟩

def outerOrderCheck : Bool :=
  ([11,12,13] : List Nat).all fun B => decide (∀ start : Fin B, ∀ reverse : Bool,
    Function.Bijective (outerOrder B start reverse) ∧
      ∀ i : Fin B, outerOrder B start reverse (finRotate B i)=
        if reverse then (finRotate B).symm (outerOrder B start reverse i)
        else finRotate B (outerOrder B start reverse i))

theorem outerOrderCheck_ok : outerOrderCheck=true := by native_decide

theorem outerOrder_data {B : Nat} (hB : B∈([11,12,13] : List Nat))
    (start : Fin B) (reverse : Bool) :
    Function.Bijective (outerOrder B start reverse) ∧
      ∀ i : Fin B, outerOrder B start reverse (finRotate B i)=
        if reverse then (finRotate B).symm (outerOrder B start reverse i)
        else finRotate B (outerOrder B start reverse i) := by
  have h := List.all_eq_true.mp outerOrderCheck_ok B hB
  have hd : ∀ start : Fin B, ∀ reverse : Bool,
      Function.Bijective (outerOrder B start reverse) ∧
        ∀ i : Fin B, outerOrder B start reverse (finRotate B i)=
          if reverse then (finRotate B).symm (outerOrder B start reverse i)
          else finRotate B (outerOrder B start reverse i) := by
    simpa only [decide_eq_true_eq] using h
  exact hd start reverse

noncomputable def outerOrderEquiv {B : Nat} (hB : B∈([11,12,13] : List Nat))
    (start : Fin B) (reverse : Bool) : Equiv.Perm (Fin B) :=
  Equiv.ofBijective _ (outerOrder_data hB start reverse).1

end DiskCovering.N18.Lower.Classification.Census

namespace DiskCovering.N18.Lower.Classification.ActualDisk

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section

variable {R : ℝ} (P : StrictInput R)

def ownerPosition (start : Fin P.boundary.count) (reverse : Bool) (n : Nat) : ℤ :=
  if reverse then (start.val : ℤ)-(n : ℤ) else (start.val : ℤ)+(n : ℤ)

theorem ownerIndex_add_of_eq {z w : ℤ} (h : P.ownerIndex z=P.ownerIndex w) (t : ℤ) :
    P.ownerIndex (z+t)=P.ownerIndex (w+t) := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  have he := congrArg (fun i : Fin P.boundary.count => (i.val : ℤ)) h
  rw [P.ownerIndex_val_int,P.ownerIndex_val_int] at he ⊢
  calc
    _ = (z % (P.boundary.count : ℤ) + t % (P.boundary.count : ℤ)) %
        (P.boundary.count : ℤ) := Int.add_emod _ _ _
    _ = (w % (P.boundary.count : ℤ) + t % (P.boundary.count : ℤ)) %
        (P.boundary.count : ℤ) := by rw [he]
    _ = _ := (Int.add_emod _ _ _).symm

theorem ownerPosition_add (start : Fin P.boundary.count) (reverse : Bool) (p j : Nat) :
    ownerPosition P start reverse (p+j)=
      ownerPosition P start reverse p+(if reverse then -(j : ℤ) else (j : ℤ)) := by
  cases reverse <;> simp only [ownerPosition,Bool.false_eq_true,
    ite_false,ite_true,Nat.cast_add] <;> ring

theorem ownerOrder_position (_hB : P.boundary.count∈([11,12,13] : List Nat))
    (start : Fin P.boundary.count) (reverse : Bool) (n : Nat) :
    DiskCovering.N18.Lower.Classification.Census.outerOrder P.boundary.count start reverse
      ⟨n%P.boundary.count,Nat.mod_lt _ P.boundary.count_pos⟩=
      P.ownerIndex (ownerPosition P start reverse n) := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [P.ownerIndex_val_int]
  cases reverse with
  | false =>
      change (((start.val+n%P.boundary.count)%P.boundary.count : Nat) : ℤ) =
        ((start.val : ℤ)+(n : ℤ)) % (P.boundary.count : ℤ)
      rw [Int.natCast_emod,Nat.cast_add,Int.natCast_emod]
      simp only [Int.add_emod,Int.emod_emod]
  | true =>
      have hle : n%P.boundary.count ≤ start.val+P.boundary.count := by
        have h := Nat.mod_lt n P.boundary.count_pos
        omega
      change (((start.val+P.boundary.count-n%P.boundary.count)%P.boundary.count : Nat) : ℤ) =
        ((start.val : ℤ)-(n : ℤ)) % (P.boundary.count : ℤ)
      rw [Int.natCast_emod,Nat.cast_sub hle,Nat.cast_add,Int.natCast_emod]
      simp only [Int.sub_emod,Int.add_emod,Int.emod_emod,Int.emod_self,add_zero]

private theorem equiv_cast_fin_val {n m : Nat} (h : n=m) (i : Fin n) :
    ((Equiv.cast (congrArg Fin h)) i).val=i.val := by
  subst m
  rfl

namespace RawInnerLabeling

variable (L : RawInnerLabeling P)

def capOwnerOrder (start : Fin P.boundary.count) (reverse : Bool) :
    Fin L.branch.B ≃ Fin P.boundary.count :=
  (Equiv.cast (congrArg Fin L.boundary_count.symm)).trans
    (DiskCovering.N18.Lower.Classification.Census.outerOrderEquiv (L.boundary_branches P) start reverse)

theorem capOwnerOrder_next (start : Fin P.boundary.count) (reverse : Bool)
    (i : Fin L.branch.B) :
    L.capOwnerOrder P start reverse (finRotate L.branch.B i)=
      if reverse then (finRotate P.boundary.count).symm (L.capOwnerOrder P start reverse i)
      else finRotate P.boundary.count (L.capOwnerOrder P start reverse i) := by
  have hn := (DiskCovering.N18.Lower.Classification.Census.outerOrder_data (L.boundary_branches P) start reverse).2
    ((Equiv.cast (congrArg Fin L.boundary_count.symm)) i)
  have hcomm : (Equiv.cast (congrArg Fin L.boundary_count.symm)) (finRotate L.branch.B i)=
      finRotate P.boundary.count ((Equiv.cast (congrArg Fin L.boundary_count.symm)) i) := by
    apply Fin.ext
    have hx := equiv_cast_fin_val L.boundary_count.symm (finRotate L.branch.B i)
    have hy := equiv_cast_fin_val L.boundary_count.symm i
    simpa only [hx,hy,finRotate_val] using
      congrArg (fun B => (i.val+1)%B) L.boundary_count.symm
  simpa only [capOwnerOrder,Equiv.trans_apply,hcomm,DiskCovering.N18.Lower.Classification.Census.outerOrderEquiv,
    Equiv.ofBijective_apply] using hn

theorem capOwnerOrder_position (start : Fin P.boundary.count) (reverse : Bool) (n : Nat) :
    L.capOwnerOrder P start reverse
      ⟨n%L.branch.B,Nat.mod_lt _ (by rw [← L.boundary_count]; exact P.boundary.count_pos)⟩=
      P.ownerIndex (ownerPosition P start reverse n) := by
  have hcast : (Equiv.cast (congrArg Fin L.boundary_count.symm))
      (⟨n%L.branch.B,Nat.mod_lt _ (by rw [← L.boundary_count]; exact P.boundary.count_pos)⟩ :
        Fin L.branch.B)=⟨n%P.boundary.count,Nat.mod_lt _ P.boundary.count_pos⟩ := by
    apply Fin.ext
    simp only [equiv_cast_fin_val,L.boundary_count]
  simpa only [capOwnerOrder,Equiv.trans_apply,hcast,DiskCovering.N18.Lower.Classification.Census.outerOrderEquiv,
    Equiv.ofBijective_apply] using ownerOrder_position P (L.boundary_branches P) start reverse n

end RawInnerLabeling
end
end DiskCovering.N18.Lower.Classification.ActualDisk
