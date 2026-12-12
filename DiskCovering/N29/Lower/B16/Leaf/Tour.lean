module

public import DiskCovering.N29.Lower.B16.Leaf.Trail
public import DiskCovering.N29.Lower.Residual.Bridge.Euler

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen (ownerAt)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut (Slot nextOwner prevOwner rim16 knot two_rods)
open Residual.Bridge.Receiver.BridgeLeaf (steps rest site_cases sideFaces NoChord linkFaces supportTri only_shell_support parent_faces three_owners_two_sides original_owner_link_at)
open scoped Classical BigOperators Fin.NatCast
noncomputable section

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
    (readSlots start word 16).count e=∑ k : Slot,(word k).count e := by
  rw [read_count_prefix,←Fin.sum_univ_eq_sum_range (fun i : ℕ => (word (start+(i:Slot)+1)).count e) 16]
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

abbrev allowance := Residual.Bridge.Receiver.BridgeLeaf.Trace.allowance

theorem inventory (T : Frame) (L : LocalReplay T) (hw : 2≤T.width.val) (e : Small) :
    (prefixWalk T L 16).count e=allowance e := by
  rw [prefixWalk,read_count]
  rcases (by decide : ∀ e : Small,e=9 ∨ ∃ j : Fin 9,e=shell j) e with rfl|⟨j,rfl⟩
  · have ne := (by decide : ∀ (i : Slot) (m : Fin 6),2≤m.val → finish i m≠i) T.first T.width hw
    have each (k : Slot) : (if bridgeAt T k then 1 else (0:ℕ))=
        (if k=T.first then 1 else 0)+(if k=finish T.first T.width then 1 else 0) := by
      by_cases a : k=T.first <;> by_cases b : k=finish T.first T.width <;> simp_all [bridgeAt]
    simp only [L.bridgeCount,each,Finset.sum_add_distrib]
    simp [allowance,Residual.Bridge.Receiver.BridgeLeaf.Trace.allowance]
  · have ne := (by decide : ∀ j : Fin 9,shell j≠9) j
    simp [L.shellCount,allowance,Residual.Bridge.Receiver.BridgeLeaf.Trace.allowance,ne]

abbrev positiveTour := Residual.Bridge.Receiver.BridgeLeaf.Trace.positiveTour
abbrev negativeTour := Residual.Bridge.Receiver.BridgeLeaf.Trace.negativeTour

theorem original_tour (T : Frame) (hw : 2≤T.width.val) (bal : Balanced T)
    (many : 8≤(Finset.univ.image T.support).card)
    (leaf : T.side T.first=9) :
    ∃ L : LocalReplay T,prefixWalk T L 16=positiveTour ∨ prefixWalk T L 16=negativeTour := by
  obtain ⟨L⟩ := replay T hw bal many
  let l := prefixWalk T L 16
  have tot : l.length=11 := by
    rw [←Residual.Bridge.Receiver.BridgeLeaf.Trace.counted]
    simp_rw [show ∀ e,l.count e=allowance e from inventory T L hw]
    decide
  have closed : travel 9 l=some 9 := by
    have p := prefix_end T L 16
    have mod : ((16:ℕ):Slot)=0 := by decide
    simpa only [leaf,mod,add_zero] using p
  have got := Residual.Bridge.Receiver.BridgeLeaf.Trace.complete l 9 9 allowance closed (fun e => (inventory T L hw e).le)
  rw [tot,Residual.Bridge.Receiver.BridgeLeaf.Trace.both_tours] at got
  exact ⟨L,by simpa only [List.mem_cons,List.not_mem_nil,or_false] using got⟩

end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace
