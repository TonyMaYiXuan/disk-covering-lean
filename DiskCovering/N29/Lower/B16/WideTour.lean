module

public import DiskCovering.N29.Lower.B16.WidePaths

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open Geometry.Basic (length)
open B15.Classification.OwnerAnnulus.Fifteen.Paths (travel travel_append complete counted only_tours tourCheck)
open scoped BigOperators Classical Fin.NatCast
variable {m : ℕ} [NeZero m]

def readSlots (start : O) (word : O→List (Fin m)) : ℕ→List (Fin m)
  | 0 => []
  | m+1 => readSlots start word m ++ word (start+(m:O)+1)

theorem read_end (start : O) (word : O→List (Fin m)) (side : O→(Fin m))
    (path : ∀ k,travel (side (k-1)) (word k)=some (side k)) (m : ℕ) :
    travel (side start) (readSlots start word m)=some (side (start+(m:O))) := by
  induction m with
  | zero => simp [readSlots,travel]
  | succ m ih =>
    rw [readSlots,travel_append,ih]
    have back : (start+(m:O)+1)-1=start+(m:O) := by abel
    have step := path (start+(m:O)+1)
    rw [back] at step
    rw [Option.bind_some,Nat.cast_succ,←add_assoc]
    exact step

omit [NeZero m] in
private theorem read_count_prefix (start : O) (word : O→List (Fin m)) (e : (Fin m)) (m : ℕ) :
    (readSlots start word m).count e=∑ i∈Finset.range m,(word (start+(i:O)+1)).count e := by
  induction m with
  | zero => simp [readSlots]
  | succ n ih => rw [readSlots,List.count_append,ih,Finset.sum_range_succ]

omit [NeZero m] in
theorem read_count (start : O) (word : O→List (Fin m)) (e : (Fin m)) :
    (readSlots start word 16).count e=∑ k : O,(word k).count e := by
  rw [read_count_prefix,←Fin.sum_univ_eq_sum_range (fun i : ℕ => (word (start+(i:O)+1)).count e) 16]
  calc
    _ = ∑ k : O,(word (k+(start+1))).count e := by
      apply Finset.sum_congr rfl
      intro k _
      have val : (k.val : O)=k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
      have eq : start+(k.val:O)+1=k+(start+1) := by rw [val]; abel
      rw [eq]
    _ = _ := Equiv.sum_comp (Equiv.addRight (start+1)) (fun k : O => (word k).count e)

theorem tour (size : m=10 ∨ m=11 ∨ m=12) (T : Frame m) (L : Local T) (s : O) :
    ∃ b : Bool,readSlots s L.tokens 16=B15.Classification.OwnerAnnulus.Fifteen.Paths.walk (T.side s) b m := by
  let l := readSlots s L.tokens 16
  have counts (e : Fin m) : l.count e=1 := by
    simp [l,read_count,L.paid]
  have len : l.length=m := by rw [←counted];simp [counts]
  have path : travel (T.side s) l=some (T.side s) := by
    simpa only [l,show ((16:ℕ):O)=0 by decide,add_zero] using read_end s L.tokens T.side L.path 16
  have allowed := complete l (T.side s) (T.side s) (fun _ => 1) path (fun a => (counts a).le)
  have yes : tourCheck m := by
    rcases size with h|h|h
    · subst m;exact only_tours.1
    · subst m;exact only_tours.2.1
    · subst m;exact only_tours.2.2
  rw [len] at allowed
  have hit := List.mem_toFinset.mpr allowed
  rw [yes (T.side s)] at hit
  rcases Finset.mem_insert.mp hit with p|q
  · exact ⟨false,p⟩
  · exact ⟨true,Finset.mem_singleton.mp q⟩

end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths
