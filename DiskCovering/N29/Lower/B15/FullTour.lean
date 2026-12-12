module

public import DiskCovering.N29.Lower.B15.FullPaths
meta import DiskCovering.N29.Lower.B15.FullPaths

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open Geometry.Basic (length)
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
    (readSlots start word 15).count e=∑ k : O,(word k).count e := by
  rw [read_count_prefix,←Fin.sum_univ_eq_sum_range (fun i : ℕ => (word (start+(i:O)+1)).count e) 15]
  calc
    _ = ∑ k : O,(word (k+(start+1))).count e := by
      apply Finset.sum_congr rfl
      intro k _
      have val : (k.val : O)=k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
      have eq : start+(k.val:O)+1=k+(start+1) := by rw [val]; abel
      rw [eq]
    _ = _ := Equiv.sum_comp (Equiv.addRight (start+1)) (fun k : O => (word k).count e)

def continuations : ℕ→(Fin m)→((Fin m)→ℕ)→List (List (Fin m))
  | 0,_,_ => [[]]
  | n+1,x,c => (List.finRange m).flatMap (fun e =>
      if c e=0 then [] else
      match step x e with
      | none => []
      | some y => (continuations n y (fun a => if a=e then c a-1 else c a)).map (e::·))

theorem complete (l : List (Fin m)) (x v : (Fin m)) (c : (Fin m)→ℕ)
    (h : travel x l=some v) (budget : ∀ a,l.count a≤c a) : l∈continuations l.length x c := by
  induction l generalizing x c with
  | nil => simp [continuations]
  | cons e t ih =>
    have pos : c e≠0 := by have hh := budget e; simp at hh; omega
    have remaining (a : (Fin m)) : t.count a≤(if a=e then c a-1 else c a) := by
      have hh := budget a
      by_cases eq : a=e
      · subst a; simp at hh ⊢; omega
      · simpa [List.count_cons,eq,Ne.symm eq] using hh
    cases next : step x e with
    | none => simp [travel,next] at h
    | some y =>
      have hy : travel y t=some v := by simpa [travel,next] using h
      simp only [List.length_cons,continuations,List.mem_flatMap]
      refine ⟨e,List.mem_finRange _,?_⟩
      simp only [pos,ite_false,next,List.mem_map]
      exact ⟨t,ih y _ hy remaining,rfl⟩

omit [NeZero m] in
theorem counted (l : List (Fin m)) : (∑ e : (Fin m),l.count e)=l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp [List.count_cons,Finset.sum_add_distrib,ih,beq_iff_eq]

def tourCheck (m : ℕ) [NeZero m] := ∀ x : Fin m,
  (continuations m x (fun _ => 1)).toFinset = {walk x false m,walk x true m}
instance (m : ℕ) [NeZero m] : Decidable (tourCheck m) := by unfold tourCheck;infer_instance
set_option maxHeartbeats 0 in
theorem only_tours : tourCheck 10 ∧ tourCheck 11 ∧ tourCheck 12 := by native_decide

theorem tour (size : m=10 ∨ m=11 ∨ m=12) (T : Frame m) (L : Local T) (s : O) :
    ∃ b : Bool,readSlots s L.tokens 15=walk (T.side s) b m := by
  let l := readSlots s L.tokens 15
  have counts (e : Fin m) : l.count e=1 := by
    simp [l,read_count,L.paid]
  have len : l.length=m := by rw [←counted];simp [counts]
  have path : travel (T.side s) l=some (T.side s) := by
    simpa only [l,show ((15:ℕ):O)=0 by decide,add_zero] using read_end s L.tokens T.side L.path 15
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

end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths
