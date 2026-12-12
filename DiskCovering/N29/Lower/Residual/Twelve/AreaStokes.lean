module

public import DiskCovering.N29.Lower.Residual.Twelve.AreaFaces

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows
open Bridge.Receiver.BridgeLeaf (Slot)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea
open scoped BigOperators Classical Fin.NatCast
noncomputable section

def flow (a b : Point) := cross a b/2
def mass (p : ℕ→Point) (n : ℕ) := ∑ j∈Finset.range n,flow (p j) (p (j+1))

private theorem fan (s : ℕ→Point) (o : Point) (u h : ℕ) :
    (∑ j∈Finset.range h,orient (s (u+j+1)) (s (u+j)) o/2)=
    mass s u-mass s (u+h)+flow o (s (u+h))-flow o (s u) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ,ih,←Nat.add_assoc u h 1,show mass s (u+h+1)=mass s (u+h)+flow (s (u+h)) (s (u+h+1))
          from Finset.sum_range_succ _ _]
    dsimp [flow,orient,cross,vsub];ring

private theorem strips (w : Slot→ℕ) (o s : ℕ→Point) (N : ℕ) :
    (∑ i∈Finset.range N,
      (orient (o i) (o (i+1)) (s (cursor w (i+1)))/2+
      ∑ j∈Finset.range (w (i:Slot)-1),orient (s (cursor w i+j+1)) (s (cursor w i+j)) (o i)/2))=
    mass o N-mass s (cursor w N)+flow (o N) (s (cursor w N))-flow (o 0) (s 0) := by
  induction N with
  | zero => simp [cursor,mass]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,fan,show cursor w (n+1)=cursor w n+(w (n:Slot)-1) from Finset.sum_range_succ _ _,
      show mass o (n+1)=mass o n+flow (o n) (o (n+1)) from Finset.sum_range_succ _ _]
    dsimp [flow,orient,cross,vsub];ring

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

def shellPoly (K : CanonicalAnnulus Y) := ∑ j : S,flow (realSite K (K.s j)) (realSite K (K.s (j+1)))
def ownersArea (K : CanonicalAnnulus Y) (T : Orientation A.labels) := ∑ i : Slot,raw T d (ownerFace K i)
def shellsArea (K : CanonicalAnnulus Y) (T : Orientation A.labels) :=
  ∑ i : Slot,∑ j∈Finset.range (K.w i-1),raw T d (shellFace K i j)

/-- The canonical 17 SOO and 9 SSO terms all have their true positive
orientation, including reflections. Cancellation at each owner leaves
exactly the two polygonal boundaries of the actual annulus. -/
theorem whole_strip (K : CanonicalAnnulus Y) (T : Orientation A.labels) :
    ownersArea K T+shellsArea K T=ownerPoly K-shellPoly K := by
  let o := fun i : ℕ => realSite K (K.o (i:Slot))
  let s := fun j : ℕ => realSite K (K.s (j:S))
  have ownerCast (i : Slot) : (i.val:Slot)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have shellCast (i : S) : (i.val:S)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have os : mass o 17=ownerPoly K := by
    unfold mass ownerPoly
    rw [←Fin.sum_univ_eq_sum_range (fun i => flow (o i) (o (i+1))) 17]
    apply Finset.sum_congr rfl
    intro i _
    simp only [o,flow,Nat.cast_succ,ownerCast]
  have ss : mass s 9=shellPoly K := by
    unfold mass shellPoly
    rw [←Fin.sum_univ_eq_sum_range (fun j => flow (s j) (s (j+1))) 9]
    apply Finset.sum_congr rfl
    intro j _
    simp only [s,Nat.cast_succ,shellCast]
  let term (i : ℕ) :=
    orient (o i) (o (i+1)) (s (cursor K.w (i+1)))/2+
      ∑ j∈Finset.range (K.w (i:Slot)-1),
        orient (s (cursor K.w i+j+1)) (s (cursor K.w i+j)) (o i)/2
  have balance : (∑ i∈Finset.range 17,term i)=ownerPoly K-shellPoly K := by
    have eq := strips K.w o s 17
    change (∑ i∈Finset.range 17,term i)=
      mass o 17-mass s (cursor K.w 17)+flow (o 17) (s (cursor K.w 17))-flow (o 0) (s 0) at eq
    have count : cursor K.w 17=9 := K.read.count
    have closesO : o 17=o 0 := rfl
    have closesS : s 9=s 0 := rfl
    rw [count,closesO,closesS,add_sub_cancel_right,os,ss] at eq
    exact eq
  have pieces (i : Slot) :
      raw T d (ownerFace K i)+(∑ j∈Finset.range (K.w i-1),raw T d (shellFace K i j))=term i.val := by
    dsimp only [term]
    rw [ownerCast,owner_raw K T i]
    have shells :
        (∑ j∈Finset.range (K.w i-1),raw T d (shellFace K i j))=
        ∑ j∈Finset.range (K.w i-1),orient (s (cursor K.w i.val+j+1)) (s (cursor K.w i.val+j)) (o i.val)/2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [shell_raw K T i j (Finset.mem_range.mp hj)]
      simp only [s,o,baseShell,Nat.cast_succ,ownerCast]
    rw [shells]
    simp only [o,s,tipShell,Nat.cast_succ,ownerCast]
  unfold ownersArea shellsArea
  rw [←Finset.sum_add_distrib]
  calc
    _ = ∑ i : Slot, term i.val := Finset.sum_congr rfl (fun i _ => pieces i)
    _ = ∑ i∈Finset.range 17,term i := Fin.sum_univ_eq_sum_range term 17
    _ = _ := balance

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows
