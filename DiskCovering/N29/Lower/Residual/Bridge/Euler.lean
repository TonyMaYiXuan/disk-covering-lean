module

public import DiskCovering.N29.Lower.Residual.Bridge.Trail
meta import DiskCovering.N29.Lower.Residual.Bridge.Trail

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace
open Geometry.Basic (length)
open scoped BigOperators Classical
noncomputable section

/-- Process the original owner slots in increasing cyclic order, starting
immediately after the initial SOO of the leaf's actual run. -/
def readSlots {n : ℕ} [NeZero n] (start : Fin n) (word : Fin n→List Small) : ℕ→List Small
  | 0 => []
  | m+1 => readSlots start word m ++ word (start+Fin.ofNat n m+1)

theorem read_end_of {n : ℕ} [NeZero n] (size : 1 < n) (start : Fin n) (word : Fin n→List Small)
    (side : Fin n→Small) (path : ∀ k,travel (side (k-1)) (word k)=some (side k)) (m : ℕ) :
    travel (side start) (readSlots start word m)=some (side (start+Fin.ofNat n m)) := by
  induction m with
  | zero => simp [readSlots,travel]
  | succ m ih =>
    rw [readSlots,travel_append,ih]
    have one : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt size
    have next : Fin.ofNat n (m+1)=Fin.ofNat n m+1 := by rw [Fin.ofNat_add, one]
    have back : start+Fin.ofNat n m+1-1=start+Fin.ofNat n m := by abel
    have h := path (start+Fin.ofNat n m+1)
    rw [back] at h
    simpa only [next,add_assoc,Option.bind_some] using h

theorem read_end (start : Slot) (word : Slot→List Small) (side : Slot→Small)
    (path : ∀ k,travel (side (prevOwner k)) (word k)=some (side k)) (m : ℕ) :
    travel (side start) (readSlots start word m)=some (side (start+Fin.ofNat 17 m)) :=
  read_end_of (by decide) start word side path m

private theorem read_count_prefix {n : ℕ} [NeZero n] (start : Fin n) (word : Fin n→List Small)
    (e : Small) (m : ℕ) :
    (readSlots start word m).count e=∑ i∈Finset.range m,(word (start+Fin.ofNat n i+1)).count e := by
  induction m with
  | zero => simp [readSlots]
  | succ n ih => rw [readSlots,List.count_append,ih,Finset.sum_range_succ]

theorem read_count {n : ℕ} [NeZero n] (start : Fin n) (word : Fin n→List Small) (e : Small) :
    (readSlots start word n).count e=∑ k : Fin n,(word k).count e := by
  rw [read_count_prefix,←Fin.sum_univ_eq_sum_range (fun i : ℕ => (word (start+Fin.ofNat n i+1)).count e) n]
  calc
    _ = ∑ k : Fin n,(word (k+(start+1))).count e := by
      apply Finset.sum_congr rfl
      intro k _
      have eq : start+Fin.ofNat n k.val+1=k+(start+1) := by rw [Fin.ofNat_val_eq_self]; abel
      rw [eq]
    _ = _ := Equiv.sum_comp (Equiv.addRight (start+1)) (fun k : Fin n => (word k).count e)

def prefixWalk (T : Frame) (L : LocalReplay T) := readSlots T.first L.word

theorem prefix_end (T : Frame) (L : LocalReplay T) (m : ℕ) :
    travel (T.side T.first) (prefixWalk T L m)=some (T.side (T.first+Fin.ofNat 17 m)) :=
  read_end T.first L.word T.side L.path m

def allowance (e : Small) : ℕ := if e=9 then 2 else 1

theorem inventory (T : Frame) (L : LocalReplay T) (hw : 2≤T.width.val) (e : Small) :
    (prefixWalk T L 17).count e=allowance e := by
  rw [prefixWalk,read_count]
  rcases (by decide : ∀ e : Small,e=9 ∨ ∃ j : Fin 9,e=shell j) e with rfl|⟨j,rfl⟩
  · have ne := (by decide : ∀ (i : Slot) (m : Fin 6),2≤m.val → finish i m≠i) T.first T.width hw
    have each (k : Slot) : (if bridgeAt T k then 1 else (0:ℕ))=
        (if k=T.first then 1 else 0)+(if k=finish T.first T.width then 1 else 0) := by
      by_cases a : k=T.first <;> by_cases b : k=finish T.first T.width <;> simp_all [bridgeAt]
    simp only [L.bridgeCount,each,Finset.sum_add_distrib]
    simp [allowance]
  · have ne := (by decide : ∀ j : Fin 9,shell j≠9) j
    simp [L.shellCount,allowance,ne]

def continuations : ℕ→Small→(Small→ℕ)→List (List Small)
  | 0,_,_ => [[]]
  | n+1,x,c => (List.finRange 10).flatMap (fun e =>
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

def positiveTour : List Small := [9,0,1,2,3,4,5,6,7,8,9]
def negativeTour : List Small := [9,8,7,6,5,4,3,2,1,0,9]

theorem both_tours : continuations 11 9 allowance=[positiveTour,negativeTour] := by native_decide

theorem counted (l : List Small) : (∑ e : Small,l.count e)=l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp [List.count_cons,Finset.sum_add_distrib,ih,beq_iff_eq,add_comm]

/-- Every original eleven-switch exterior runs once around the shell.
Its only orientation ambiguity is reflection. Simultaneous switches at
one owner have already been ordered by their actual incoming/outgoing
SOO side. The displayed words are ring-edge IDs with a separate leaf
bridge at either end. -/
theorem original_tour (T : Frame) (hw : 2≤T.width.val) (bal : Balanced T)
    (many : 8≤(Finset.univ.image T.support).card)
    (leaf : T.side T.first=9) :
    ∃ L : LocalReplay T,prefixWalk T L 17=positiveTour ∨ prefixWalk T L 17=negativeTour := by
  obtain ⟨L⟩ := replay T hw bal many
  let l := prefixWalk T L 17
  have tot : l.length=11 := by
    rw [←counted]
    simp_rw [show ∀ e,l.count e=allowance e from inventory T L hw]
    decide
  have closed : travel 9 l=some 9 := by
    have p := prefix_end T L 17
    simpa only [leaf,Fin.ofNat_self,add_zero] using p
  have got := complete l 9 9 allowance closed (fun e => (inventory T L hw e).le)
  rw [tot,both_tours] at got
  exact ⟨L,by simpa only [List.mem_cons,List.not_mem_nil,or_false] using got⟩

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace
