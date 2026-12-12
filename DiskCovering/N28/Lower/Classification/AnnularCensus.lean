module

public import DiskCovering.N28.Lower.Classification.AnnularProfile
public import DiskCovering.Exact.Certificate.FinsetMembershipIndex

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.AnnularCensus
open Root (upperRadius)
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.Classification.AnnularReading Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N28.Lower.Energy.Area.BandWords
open scoped BigOperators

def digits : List Nat := [0,1,2,3]

/-- Compare rotations using base four and an integer shift, materializing only
the winning list. Soundness uses the actual selected dihedral move. -/
def pack4 (w : List Nat) := w.foldl (fun n a => 4*n+a) 0

def rotate4 (p x : Nat) := 4*(x%p)+x/p
def scan (p : Nat) : Nat → Nat → Nat → Nat → Nat → Move → Move
  | 0,_,_,_,_,best => best
  | fuel+1,t,x,y,value,best =>
    let n := min x y
    let better := n < value
    let m : Move := if better then ⟨y < x,t⟩ else best
    scan p fuel (t+1) (rotate4 p x) (rotate4 p y) (min value n) m

def selectMove (w : List Nat) : Move :=
  let x := pack4 w
  scan (4^(w.length-1)) w.length 0 x (pack4 w.reverse) x ⟨false,0⟩

def lookupIndex {α : Type*} [DecidableEq α] (code : α → Nat) (keys : List α) :=
  Exact.Certificate.FinsetMembershipIndex.ofList (S := keys.toFinset) keys
    (fun _ hx => List.mem_toFinset.mpr hx) code

def present {α : Type*} [DecidableEq α] {keys : List α}
    (code : α → Nat) (idx : Array {x // x ∈ keys.toFinset}) (v : α) :=
  Exact.Certificate.FinsetMembershipIndex.contains code idx v

theorem present_mem {α : Type*} [DecidableEq α] {keys : List α} (code : α → Nat)
    (idx : Array {x // x ∈ keys.toFinset}) {v : α}
    (h : present (keys := keys) code idx v = true) : v ∈ keys :=
  List.mem_toFinset.mp (Exact.Certificate.FinsetMembershipIndex.contains_mem code idx v h)

def row (b k : Nat) (accept : List Nat → Bool) (w : List Nat) : Bool :=
  (b == 15 && decide (1 < w.count 3)) || !(DiskCovering.N28.Lower.Classification.AnnularProfile.supported b k w) ||
    let m := selectMove w
    decide (m.turn < k) && accept (m.word w)

def slice (b k first : Nat) (accept : List Nat → Bool) : Bool :=
  (words digits (k-1) (b-first)).all fun w => row b k accept (first::w)

theorem accepted {b k : Nat} [NeZero k] (accept : List Nat → Bool)
    (pass : ∀ a ∈ digits, slice b k a accept = true) {w : List Nat}
    (length : w.length = k) (sum : w.sum = b) (small : ∀ a ∈ w, a ≤ 3)
    (triple : b = 15 → w.count 3 ≤ 1) (supported : DiskCovering.N28.Lower.Classification.AnnularProfile.supported b k w = true) :
    (selectMove w).turn < k ∧ accept ((selectMove w).word w) = true := by
  cases w with
  | nil =>
    simp only [List.length_nil] at length
    exact (NeZero.ne k length.symm).elim
  | cons a w =>
    have digitIn {x : Nat} (h : x ≤ 3) : x ∈ digits := by
      simp [digits]
      omega
    have head := digitIn (small a List.mem_cons_self)
    have tail := complete digits w (fun x hx => digitIn (small x (List.mem_cons_of_mem _ hx)))
    have lk : w.length=k-1 := by simp only [List.length_cons] at length; omega
    have sb : w.sum=b-a := by simp only [List.sum_cons] at sum; omega
    rw [lk,sb] at tail
    have ok := List.all_eq_true.mp (pass a head) w tail
    have good : (b == 15 && decide (1 < (a::w).count 3)) = false := by
      by_cases h : b=15
      · simp [h, Nat.not_lt_of_ge (triple h)]
      · simp [h]
    change row b k accept (a::w) = true at ok
    simp only [row,good,supported,Bool.not_true,Bool.false_or,Bool.and_eq_true_iff,
      decide_eq_true_eq] at ok
    exact ok

noncomputable section

/-- Any surviving original diagram is read in a concrete dihedral ordering.
Every rotated or reflected price therefore still describes the same physical
faces. The fifteen-owner cap on threes is explicit for its caller. -/
theorem physical {b k : Nat} [NeZero k] {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d}
    (A : Frame d σ C) (hb : C.count=b) (range : 15≤b ∧ b≤18) (hk : A.rim.size=k)
    (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius)
    (span : ∀ i,A.advance i≤3)
    (triple : b=15 → (word A (DiskCovering.N28.Lower.Classification.AnnularOrbit.base A hk)).count 3 ≤ 1)
    (accept : List Nat → Bool) (pass : ∀ a ∈ digits,slice b k a accept=true) :
    ∃ (rev : Bool) (S : Reading k A.rim.size rev),accept (word A S)=true := by
  let R := DiskCovering.N28.Lower.Classification.AnnularOrbit.base A hk
  let w := word A R
  have sum : w.sum=b := by
    change (List.ofFn (fun i => A.advance (R.map i))).sum=b
    rw [List.sum_ofFn,R.map.sum_comp A.advance]
    have h := A.advance_sum hQ
    rw [Fintype.card_eq_zero_iff.mpr ho, Nat.add_zero] at h
    exact h.trans hb
  have small (a : Nat) (ha : a ∈ w) : a ≤ 3 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact span _
  have sup := DiskCovering.N28.Lower.Classification.AnnularProfile.read_supported A hQ ho R (by omega) hu hn
  rw [hb] at sup
  obtain ⟨ht,hm⟩ := accepted accept pass (word_length A R) sum small triple sup
  obtain ⟨S,eq⟩ := DiskCovering.N28.Lower.Classification.AnnularOrbit.reindex A hk (selectMove w) ht
  exact ⟨_,S,by rw [eq]; exact hm⟩

end
end DiskCovering.N28.Lower.Classification.AnnularCensus
