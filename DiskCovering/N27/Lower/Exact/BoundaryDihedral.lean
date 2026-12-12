module

public import DiskCovering.N27.Lower.Exact.Bundle00
meta import DiskCovering.N27.Lower.Exact.Bundle00
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section


/-! Explicit dihedral coordinates on two finite cycles.  The same maps
are used for site labels, boundary edges and angular gaps.  The finite
identities are uniform for the small cycles used by the actual planar
classification; they do not contain any incidence or classification input. -/
namespace DiskCovering.N27.Lower.Exact.BoundaryDihedral

theorem positive {n : ℕ} (i : Fin n) : 0<n := lt_of_le_of_lt (Nat.zero_le _) i.isLt

def map {n : ℕ} (reverse : Bool) (base i : Fin n) : Fin n :=
  ⟨(if reverse then base.val+n-i.val else base.val+i.val)%n,
    Nat.mod_lt _ (positive base)⟩

def inverse {n : ℕ} (reverse : Bool) (base i : Fin n) : Fin n :=
  ⟨(if reverse then base.val+n-i.val else i.val+n-base.val)%n,
    Nat.mod_lt _ (positive base)⟩

theorem inverse_check : ∀ n : Fin 18, ∀ r : Bool, ∀ base i : Fin n.val,
    inverse r base (map r base i)=i ∧ map r base (inverse r base i)=i := by
  native_decide

def equiv {n : ℕ} (hn : n≤17) (r : Bool) (base : Fin n) : Fin n ≃ Fin n where
  toFun := map r base
  invFun := inverse r base
  left_inv i := (inverse_check ⟨n,by omega⟩ r base i).1
  right_inv i := (inverse_check ⟨n,by omega⟩ r base i).2

structure Data (b k : ℕ) where
  ownerReverse : Bool
  ownerBase : Fin b
  shellReverse : Bool
  shellBase : Fin k
  deriving DecidableEq, Repr

def owner {b k : ℕ} (r : Data b k) : Fin b → Fin b := map r.ownerReverse r.ownerBase
def ownerInv {b k : ℕ} (r : Data b k) : Fin b → Fin b := inverse r.ownerReverse r.ownerBase
def shell {b k : ℕ} (r : Data b k) : Fin k → Fin k := map r.shellReverse r.shellBase
def shellInv {b k : ℕ} (r : Data b k) : Fin k → Fin k := inverse r.shellReverse r.shellBase

def edge {b k : ℕ} (r : Data b k) (j : Fin k) : Fin k :=
  if r.shellReverse then shell r (finRotate k j) else shell r j
def edgeInv {b k : ℕ} (r : Data b k) (j : Fin k) : Fin k :=
  if r.shellReverse then (finRotate k).symm (shellInv r j) else shellInv r j

def anchor {b k : ℕ} (r : Data b k) (i : Fin b) : Fin b :=
  if r.ownerReverse then owner r (finRotate b i) else owner r i
def gap {b k : ℕ} (r : Data b k) (i : Fin b) : Fin b :=
  if r.ownerReverse then anchor r (finRotate b i) else anchor r i
def inverseGap {b k : ℕ} (r : Data b k) (i : Fin b) : Fin b :=
  ⟨(if r.ownerReverse then r.ownerBase.val+2*b-2-i.val
    else i.val+b-r.ownerBase.val)%b,Nat.mod_lt _ (positive r.ownerBase)⟩

def frame {b k : ℕ} (r : Data b k) : Energy.Graph.Exact.CyclicAngleTransport.Data b where
  reverse := r.ownerReverse
  anchor := anchor r
  gap := gap r
  inverseGap := inverseGap r
  base := anchor r ⟨0,positive r.ownerBase⟩
  period := fun i =>
    (if (inverseGap r ⟨0,positive r.ownerBase⟩).val < i.val then 1 else 0)-
      (if r.ownerReverse then (-1 : ℤ) else 1)*
        ((if 0<(anchor r i).val then 1 else 0)-
          (if 0<(anchor r ⟨0,positive r.ownerBase⟩).val then 1 else 0))

theorem frame_checks : ∀ b : Fin 18, 3≤b.val →
    ∀ rev : Bool, ∀ base : Fin b.val,
    let r : Data b.val 1 := ⟨rev,base,false,0⟩
    (frame r).check=true ∧
      (∀ i,(owner r i=anchor r i ∧
        owner r (finRotate b.val i)=finRotate b.val (anchor r i)) ∨
        (owner r i=finRotate b.val (anchor r i) ∧
          owner r (finRotate b.val i)=anchor r i)) := by native_decide

theorem edge_checks : ∀ k : Fin 18, ∀ rev : Bool, ∀ base : Fin k.val,
    let r : Data 1 k.val := ⟨false,0,rev,base⟩
    (∀ j,edgeInv r (edge r j)=j ∧ edge r (edgeInv r j)=j) ∧
    (∀ j,(shell r j=edge r j ∧
      shell r (finRotate k.val j)=finRotate k.val (edge r j)) ∨
      (shell r j=finRotate k.val (edge r j) ∧
        shell r (finRotate k.val j)=edge r j)) := by native_decide

def ownerEquiv {b k : ℕ} (hb : b≤17) (r : Data b k) : Fin b ≃ Fin b :=
  equiv hb r.ownerReverse r.ownerBase
def shellEquiv {b k : ℕ} (hk : k≤17) (r : Data b k) : Fin k ≃ Fin k :=
  equiv hk r.shellReverse r.shellBase
def edgeEquiv {b k : ℕ} (hk : k≤17) (r : Data b k) : Fin k ≃ Fin k where
  toFun := edge r
  invFun := edgeInv r
  left_inv j := (edge_checks ⟨k,by omega⟩ r.shellReverse r.shellBase).1 j |>.1
  right_inv j := (edge_checks ⟨k,by omega⟩ r.shellReverse r.shellBase).1 j |>.2

theorem frame_check {b k : ℕ} (hb : b≤17) (hb3 : 3≤b) (r : Data b k) :
    (frame r).check=true :=
  (frame_checks ⟨b,by omega⟩ hb3 r.ownerReverse r.ownerBase).1

def toBoundary {b k : ℕ} (hb : b≤17) (hb3 : 3≤b) (hk : k≤17)
    (r : Data b k) : BoundaryCycleRelabel b k where
  owner := ownerEquiv hb r
  shell := shellEquiv hk r
  edge := edgeEquiv hk r
  frame := frame r
  frame_valid := Energy.Graph.Exact.CyclicAngleTransport.Data.check_sound (frame_check hb hb3 r)
  owner_edge := (frame_checks ⟨b,by omega⟩ hb3 r.ownerReverse r.ownerBase).2
  shell_edge := (edge_checks ⟨k,by omega⟩ r.shellReverse r.shellBase).2

def Relabels {b k : ℕ} (r : Data b k) (source target : Fin k → Fin b) : Prop :=
  ∀ j,target (edge r j)=owner r (source j)
instance {b k : ℕ} (r : Data b k) (source target : Fin k → Fin b) :
    Decidable (Relabels r source target) := by unfold Relabels;infer_instance

def compose {b k : ℕ} (outer inner : Data b k) : Data b k where
  ownerReverse := decide (outer.ownerReverse≠inner.ownerReverse)
  ownerBase := owner outer inner.ownerBase
  shellReverse := decide (outer.shellReverse≠inner.shellReverse)
  shellBase := shell outer inner.shellBase

private theorem compose_map_check : ∀ n : Fin 18,
    ∀ ra rb : Bool, ∀ a b i : Fin n.val,
      map (decide (ra≠rb)) (map ra a b) i=map ra a (map rb b i) := by native_decide

private theorem compose_edge_check : ∀ n : Fin 18,
    ∀ ra rb : Bool, ∀ a b i : Fin n.val,
      let x : Data 1 n.val := ⟨false,0,ra,a⟩
      let y : Data 1 n.val := ⟨false,0,rb,b⟩
      edge (compose x y) i=edge x (edge y i) := by native_decide

theorem owner_compose {b k : ℕ} (hb : b≤17) (outer inner : Data b k) (i : Fin b) :
    owner (compose outer inner) i=owner outer (owner inner i) :=
  compose_map_check ⟨b,by omega⟩ outer.ownerReverse inner.ownerReverse
    outer.ownerBase inner.ownerBase i

theorem edge_compose {b k : ℕ} (hk : k≤17) (outer inner : Data b k) (i : Fin k) :
    edge (compose outer inner) i=edge outer (edge inner i) :=
  compose_edge_check ⟨k,by omega⟩ outer.shellReverse inner.shellReverse
    outer.shellBase inner.shellBase i

theorem relabels_compose {b k : ℕ} (hb : b≤17) (hk : k≤17)
    (outer inner : Data b k) {a c d : Fin k → Fin b}
    (ho : Relabels outer c d) (hi : Relabels inner a c) :
    Relabels (compose outer inner) a d := by
  intro j
  rw [edge_compose hk,ho,hi,owner_compose hb]

/-- The shell edge indexed zero is the requested start, including when
the shell direction is reversed. -/
def cut {b k : ℕ} (ownerReverse : Bool) (ownerBase : Fin b)
    (shellReverse : Bool) (start : Fin k) : Data b k where
  ownerReverse := ownerReverse
  ownerBase := ownerBase
  shellReverse := shellReverse
  shellBase := if shellReverse then finRotate k start else start

private theorem cut_check : ∀ k : Fin 18, ∀ reverse : Bool, ∀ start j : Fin k.val,
    edge (cut false (0 : Fin 1) reverse start) j=
      (if reverse then ((finRotate k.val).symm)^[j.val] start
        else (finRotate k.val)^[j.val] start) := by native_decide

theorem cut_edge {b k : ℕ} (hk : k≤17) (rev : Bool) (base : Fin b)
    (reverse : Bool) (start j : Fin k) :
    edge (cut rev base reverse start) j=
      (if reverse then ((finRotate k).symm)^[j.val] start
        else (finRotate k)^[j.val] start) :=
  cut_check ⟨k,by omega⟩ reverse start j


end DiskCovering.N27.Lower.Exact.BoundaryDihedral
