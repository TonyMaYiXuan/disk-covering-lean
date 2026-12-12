module

public import DiskCovering.Energy.Graph.CyclicAngleTransport
meta import DiskCovering.Energy.Graph.CyclicAngleTransport
public import DiskCovering.N27.Lower.Exact.Bundle00
meta import DiskCovering.N27.Lower.Exact.Bundle00
public import DiskCovering.N27.Lower.Classification.BoundaryGraph
meta import DiskCovering.N27.Lower.Classification.BoundaryGraph

@[expose] public section


/-! Independent dihedral maps of the owner and shell cycles. The edge
map differs from the vertex map on a reflected shell. All physical labels
and all actual anchor gaps use these same maps. -/
namespace DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel
open Energy.Graph.Exact.CyclicAngleTransport

abbrev Support := Fin 10 → Fin 15

structure Data where
  ownerReverse : Bool
  ownerBase : Fin 15
  shellReverse : Bool
  shellBase : Fin 10
  deriving DecidableEq, Repr

def nextOwner (i : Fin 15) : Fin 15 := ⟨(i.val+1)%15,Nat.mod_lt _ (by decide)⟩
def nextShell (j : Fin 10) : Fin 10 := ⟨(j.val+1)%10,Nat.mod_lt _ (by decide)⟩

def owner (r : Data) (i : Fin 15) : Fin 15 :=
  ⟨(if r.ownerReverse then r.ownerBase.val+15-i.val else r.ownerBase.val+i.val)%15,
    Nat.mod_lt _ (by decide)⟩
def ownerInv (r : Data) (i : Fin 15) : Fin 15 :=
  ⟨(if r.ownerReverse then r.ownerBase.val+15-i.val else i.val+15-r.ownerBase.val)%15,
    Nat.mod_lt _ (by decide)⟩
def shell (r : Data) (i : Fin 10) : Fin 10 :=
  ⟨(if r.shellReverse then r.shellBase.val+10-i.val else r.shellBase.val+i.val)%10,
    Nat.mod_lt _ (by decide)⟩
def shellInv (r : Data) (i : Fin 10) : Fin 10 :=
  ⟨(if r.shellReverse then r.shellBase.val+10-i.val else i.val+10-r.shellBase.val)%10,
    Nat.mod_lt _ (by decide)⟩
def edge (r : Data) (i : Fin 10) : Fin 10 :=
  if r.shellReverse then shell r (nextShell i) else shell r i
def edgeInv (r : Data) (i : Fin 10) : Fin 10 :=
  if r.shellReverse then ⟨((shellInv r i).val+9)%10,Nat.mod_lt _ (by decide)⟩
  else shellInv r i

def anchor (r : Data) (i : Fin 15) : Fin 15 :=
  if r.ownerReverse then owner r (nextOwner i) else owner r i
def gap (r : Data) (i : Fin 15) : Fin 15 :=
  if r.ownerReverse then anchor r (nextOwner i) else anchor r i
def inverseGap (r : Data) (i : Fin 15) : Fin 15 :=
  ⟨(if r.ownerReverse then r.ownerBase.val+28-i.val else i.val+15-r.ownerBase.val)%15,
    Nat.mod_lt _ (by decide)⟩
def frame (r : Data) : Energy.Graph.Exact.CyclicAngleTransport.Data 15 where
  reverse := r.ownerReverse
  anchor := anchor r
  gap := gap r
  inverseGap := inverseGap r
  base := anchor r 0
  period := fun i =>
    (if (inverseGap r 0).val< i.val then 1 else 0)-
      (if r.ownerReverse then (-1 : ℤ) else 1)*
        ((if 0<(anchor r i).val then 1 else 0)-(if 0<(anchor r 0).val then 1 else 0))

private theorem owner_checks : ∀ rev : Bool, ∀ base : Fin 15,
    let r : Data := ⟨rev,base,false,0⟩
    (frame r).check=true ∧
      (∀ i,ownerInv r (owner r i)=i ∧ owner r (ownerInv r i)=i) ∧
      (∀ i, (owner r i=anchor r i ∧ owner r (nextOwner i)=nextOwner (anchor r i)) ∨
        (owner r i=nextOwner (anchor r i) ∧ owner r (nextOwner i)=anchor r i)) := by
  native_decide

private theorem shell_checks : ∀ rev : Bool, ∀ base : Fin 10,
    let r : Data := ⟨false,0,rev,base⟩
    (∀ i,shellInv r (shell r i)=i ∧ shell r (shellInv r i)=i) ∧
    (∀ i,edgeInv r (edge r i)=i ∧ edge r (edgeInv r i)=i) ∧
    (∀ i,(shell r i=edge r i ∧ shell r (nextShell i)=nextShell (edge r i)) ∨
      (shell r i=nextShell (edge r i) ∧ shell r (nextShell i)=edge r i)) := by
  native_decide

theorem frame_check (r : Data) : (frame r).check=true :=
  (owner_checks r.ownerReverse r.ownerBase).1
theorem frame_valid (r : Data) : (frame r).Valid :=
  Energy.Graph.Exact.CyclicAngleTransport.Data.check_sound (frame_check r)
theorem owner_left (r : Data) (i : Fin 15) : ownerInv r (owner r i)=i :=
  (owner_checks r.ownerReverse r.ownerBase).2.1 i |>.1
theorem owner_right (r : Data) (i : Fin 15) : owner r (ownerInv r i)=i :=
  (owner_checks r.ownerReverse r.ownerBase).2.1 i |>.2
theorem owner_edge (r : Data) (i : Fin 15) :
    (owner r i=anchor r i ∧ owner r (nextOwner i)=nextOwner (anchor r i)) ∨
      (owner r i=nextOwner (anchor r i) ∧ owner r (nextOwner i)=anchor r i) :=
  (owner_checks r.ownerReverse r.ownerBase).2.2 i
theorem shell_left (r : Data) (i : Fin 10) : shellInv r (shell r i)=i :=
  (shell_checks r.shellReverse r.shellBase).1 i |>.1
theorem shell_right (r : Data) (i : Fin 10) : shell r (shellInv r i)=i :=
  (shell_checks r.shellReverse r.shellBase).1 i |>.2
theorem edge_left (r : Data) (i : Fin 10) : edgeInv r (edge r i)=i :=
  (shell_checks r.shellReverse r.shellBase).2.1 i |>.1
theorem edge_right (r : Data) (i : Fin 10) : edge r (edgeInv r i)=i :=
  (shell_checks r.shellReverse r.shellBase).2.1 i |>.2
theorem shell_edge (r : Data) (i : Fin 10) :
    (shell r i=edge r i ∧ shell r (nextShell i)=nextShell (edge r i)) ∨
      (shell r i=nextShell (edge r i) ∧ shell r (nextShell i)=edge r i) :=
  (shell_checks r.shellReverse r.shellBase).2.2 i

def ownerEquiv (r : Data) : Fin 15 ≃ Fin 15 where
  toFun := owner r
  invFun := ownerInv r
  left_inv := owner_left r
  right_inv := owner_right r
def shellEquiv (r : Data) : Fin 10 ≃ Fin 10 where
  toFun := shell r
  invFun := shellInv r
  left_inv := shell_left r
  right_inv := shell_right r
def edgeEquiv (r : Data) : Fin 10 ≃ Fin 10 where
  toFun := edge r
  invFun := edgeInv r
  left_inv := edge_left r
  right_inv := edge_right r

def Relabels (r : Data) (source target : Support) : Prop :=
  ∀ j,target (edge r j)=owner r (source j)
instance (r : Data) (source target : Support) : Decidable (Relabels r source target) := by
  unfold Relabels
  infer_instance

def center (r : Data) : Fin 25 → Fin 25 :=
  fun v => Fin.addCases (motive := fun _ => Fin 25) (fun i => (owner r i).castAdd 10) (fun j => Fin.natAdd 15 (shell r j)) v

def rebase (r : Data) (base : Fin 15) : Data :=
  { r with ownerBase := ⟨(base.val+r.ownerBase.val)%15,Nat.mod_lt _ (by decide)⟩ }

/-- Apply `inner` first and then `outer`, to both complete physical cycles. -/
def compose (outer inner : Data) : Data where
  ownerReverse := decide (outer.ownerReverse≠inner.ownerReverse)
  ownerBase := owner outer inner.ownerBase
  shellReverse := decide (outer.shellReverse≠inner.shellReverse)
  shellBase := shell outer inner.shellBase

theorem owner_rebase (r : Data) (base i : Fin 15) :
    owner (rebase r base) i=⟨(base.val+(owner r i).val)%15,Nat.mod_lt _ (by decide)⟩ := by
  have h : ∀ rev : Bool, ∀ offset base i : Fin 15,
      owner (rebase ⟨rev,offset,false,0⟩ base) i=
        ⟨(base.val+(owner ⟨rev,offset,false,0⟩ i).val)%15,Nat.mod_lt _ (by decide)⟩ := by
    native_decide
  exact h r.ownerReverse r.ownerBase base i

theorem edge_rebase (r : Data) (base : Fin 15) (i : Fin 10) :
    edge (rebase r base) i=edge r i := rfl

theorem rotate_owner (i : Fin 15) : finRotate 15 i=nextOwner i := by
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  rfl

theorem rotate_shell (j : Fin 10) : finRotate 10 j=nextShell j := by
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  rfl

/-- The finite census and the actual geometry use this same pair of
cycle maps. This adapter supplies no incidence or classification premise. -/
def toBoundary (r : Data) : DiskCovering.N27.Lower.Exact.BoundaryCycleRelabel 15 10 where
  owner := ownerEquiv r
  shell := shellEquiv r
  edge := edgeEquiv r
  frame := frame r
  frame_valid := frame_valid r
  owner_edge := by
    intro i
    simpa only [ownerEquiv,Equiv.coe_fn_mk,frame,rotate_owner] using owner_edge r i
  shell_edge := by
    intro j
    simpa only [shellEquiv,edgeEquiv,Equiv.coe_fn_mk,rotate_shell] using shell_edge r j

def transport (r : Data) (source : Support) : Support :=
  fun j => owner r (source (edgeInv r j))

theorem transport_eq (r : Data) {source target : Support}
    (h : Relabels r source target) : transport r source=target := by
  funext j
  have hj := h (edgeInv r j)
  rw [edge_right] at hj
  exact hj.symm

end DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel
