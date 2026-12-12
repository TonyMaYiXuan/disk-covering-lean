module

public import DiskCovering.N29.Lower.B15.Bridge.SpokeTrail
meta import DiskCovering.N29.Lower.B15.Bridge.SpokeTrail

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace
open Geometry.Basic (length)
open scoped BigOperators Classical Fin.NatCast
noncomputable section

/-- Process the original owner slots in increasing cyclic order, starting
immediately after the initial SOO of the leaf's actual run. -/
def readSlots (start : Slot) (word : Slot→List Small) : ℕ→List Small
  | 0 => []
  | m+1 => readSlots start word m ++ word (start+(m:Slot)+1)

theorem read_end (start : Slot) (word : Slot→List Small) (side : Slot→Small)
    (path : ∀ k,travel (side (prevOwner k)) (word k)=some (side k)) (m : ℕ) :
    travel (side start) (readSlots start word m)=some (side (start+(m:Slot))) := by
  induction m with
  | zero => simp only [readSlots,Nat.cast_zero,add_zero]; rfl
  | succ m ih =>
    rw [readSlots,travel_append,ih]
    have back : prevOwner (start+(m:Slot)+1)=start+(m:Slot) := by unfold prevOwner; abel
    have fit := path (start+(m:Slot)+1)
    rw [back] at fit
    simpa only [Nat.cast_succ,add_assoc,Option.bind_some] using fit

private theorem read_count_prefix (start : Slot) (word : Slot→List Small) (e : Small) (m : ℕ) :
    (readSlots start word m).count e=∑ i∈Finset.range m,(word (start+(i:Slot)+1)).count e := by
  induction m with
  | zero => simp [readSlots]
  | succ n ih => rw [readSlots,List.count_append,ih,Finset.sum_range_succ]

theorem read_count (start : Slot) (word : Slot→List Small) (e : Small) :
    (readSlots start word 15).count e=∑ k : Slot,(word k).count e := by
  rw [read_count_prefix,←Fin.sum_univ_eq_sum_range (fun i : ℕ => (word (start+(i:Slot)+1)).count e) 15]
  calc
    _ = ∑ k : Slot,(word (k+(start+1))).count e := by
      apply Finset.sum_congr rfl
      intro k _
      have val : (k.val : Slot)=k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
      have eq : start+(k.val:Slot)+1=k+(start+1) := by rw [val]; abel
      rw [eq]
    _ = _ := Equiv.sum_comp (Equiv.addRight (start+1)) (fun k : Slot => (word k).count e)

def prefixWalk (T : Frame) (L : LocalReplay T) := readSlots T.first L.word

theorem prefix_end (T : Frame) (L : LocalReplay T) (m : ℕ) :
    travel (T.side T.first) (prefixWalk T L m)=some (T.side (T.first+(m:Slot))) :=
  read_end T.first L.word T.side L.path m

def allowance (e : Small) : ℕ := if e=10 then 2 else 1

theorem inventory (T : Frame) (L : LocalReplay T) (e : Small) :
    (prefixWalk T L 15).count e=allowance e := by
  rw [prefixWalk,read_count]
  rcases (by decide : ∀ e : Small,e=10 ∨ ∃ j : Fin 10,e=shell j) e with rfl|⟨j,rfl⟩
  · have ne := (by decide : ∀ (i : Slot) (m : Fin 6),2≤m.val → finish i m≠i) T.first (2:Fin 6) (by decide)
    have each (k : Slot) : (if bridgeAt T k then 1 else (0:ℕ))=
        (if k=T.first then 1 else 0)+(if k=finish T.first (2:Fin 6) then 1 else 0) := by
      by_cases a : k=T.first <;> by_cases b : k=finish T.first (2:Fin 6) <;> simp_all [bridgeAt]
    simp only [L.bridgeCount,each,Finset.sum_add_distrib]
    simp [allowance]
  · have ne := (by decide : ∀ j : Fin 10,shell j≠10) j
    simp [L.shellCount,allowance,ne]

def continuations : ℕ→Small→(Small→ℕ)→List (List Small)
  | 0,_,_ => [[]]
  | n+1,x,c => (List.finRange 11).flatMap (fun e =>
      if c e=0 then [] else
      match step x e with
      | none => []
      | some y => (continuations n y (fun a => if a=e then c a-1 else c a)).map (e::·))

theorem complete (l : List Small) (x v : Small) (c : Small→ℕ)
    (h : travel x l=some v) (budget : ∀ a,l.count a≤c a) : l∈continuations l.length x c := by
  induction l generalizing x c with
  | nil => simp [continuations]
  | cons e t ih =>
    have pos : c e≠0 := by have hh := budget e; simp at hh; omega
    have remaining (a : Small) : t.count a≤(if a=e then c a-1 else c a) := by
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

def positiveTour : List Small := [10,0,1,2,3,4,5,6,7,8,9,10]
def negativeTour : List Small := [10,9,8,7,6,5,4,3,2,1,0,10]

private theorem both_tours : continuations 12 10 allowance=[positiveTour,negativeTour] := by native_decide

theorem counted (l : List Small) : (∑ e : Small,l.count e)=l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp [List.count_cons,Finset.sum_add_distrib,ih,beq_iff_eq,add_comm]

/-- Every original twelve-switch exterior runs once around the shell.
Its only orientation ambiguity is reflection. Simultaneous switches at
one owner have already been ordered by their actual incoming/outgoing
SOO side. The displayed words are ring-edge IDs with a separate leaf
bridge at either end. -/
theorem original_tour (T : Frame) (bal : Balanced T)
    (many : 9≤(Finset.univ.image T.support).card)
    (leaf : T.side T.first=10) :
    ∃ L : LocalReplay T,prefixWalk T L 15=positiveTour ∨ prefixWalk T L 15=negativeTour := by
  obtain ⟨L⟩ := replay T bal many
  let l := prefixWalk T L 15
  have tot : l.length=12 := by
    rw [←counted]
    simp_rw [show ∀ e,l.count e=allowance e from inventory T L]
    decide
  have closed : travel 10 l=some 10 := by
    have p := prefix_end T L 15
    have mod : ((15:ℕ):Slot)=0 := by decide
    simpa only [leaf,mod,add_zero] using p
  have got := complete l 10 10 allowance closed (fun e => (inventory T L e).le)
  rw [tot,both_tours] at got
  exact ⟨L,by simpa only [List.mem_cons,List.not_mem_nil,or_false] using got⟩

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace
