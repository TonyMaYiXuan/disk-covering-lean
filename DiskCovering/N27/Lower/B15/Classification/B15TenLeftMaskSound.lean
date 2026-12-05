module

public import DiskCovering.N27.Lower.B15.Classification.B15TenLeftMaskChecks

@[expose] public section

/-! Sound restrictions for the left-deep neighbors of one actual ten-shell graph. -/
namespace DiskCovering.N27.Classification.B15TenLeftMasks
open Exact.TwoDeepGraph

/-- A shell edge has exactly its prescribed number of incident triangles. All shell-only
thirds have already been counted. Two missing triangles force both deep labels. -/
def edgeBits (shell : Fin 10 → Fin 10 → Bool) (a b : Fin 10) : ℕ :=
  if shell a b then
    let count := (thirds shell a b).card
    if count = target a b then (rows a b).2.1
    else if count + 1 < target a b then (rows a b).1 else All
  else All

theorem edge_bits_actual (d : Data 10) (hi : IncidenceValid d) (x : Fin 1024)
    (hx : d.left = mask x) (a b : Fin 10) : (edgeBits d.shell a b).testBit x.val = true := by
  by_cases he : d.shell a b = true
  · have hcount := hi.2.2.2.1 a b he
    change (thirds d.shell a b).card + bit (d.left a && d.left b) +
      bit (d.right a && d.right b) = target a b at hcount
    rw [hx] at hcount
    have hr := bit_le_one (d.right a && d.right b)
    have hpair := binding a b x
    simp only [edgeBits, he, ite_true]
    split
    · rename_i hs
      rw [hpair.2.1]
      cases hb : (mask x a && mask x b)
      · rfl
      · rw [hb] at hcount
        simp only [bit, ite_true] at hcount
        omega
    · split
      · rename_i hs
        rw [hpair.1]
        apply (bit_eq_one_iff _).mp
        have hl := bit_le_one (mask x a && mask x b)
        omega
      · exact all_bits x
  · simpa only [edgeBits, Bool.eq_false_iff.mpr he, Bool.false_eq_true, ite_false] using all_bits x

def intersect (items : List ℕ) : ℕ := items.foldr (· &&& ·) All

theorem intersect_accepts (items : List ℕ) (x : Fin 1024)
    (h : ∀ v ∈ items, v.testBit x.val = true) : (intersect items).testBit x.val = true := by
  induction items with
  | nil => exact all_bits x
  | cons a items ih =>
      change (a &&& intersect items).testBit x.val = true
      rw [Nat.testBit_and, h a List.mem_cons_self]
      exact ih (fun v hv => h v (List.mem_cons_of_mem _ hv))

/-- The explicit pair list avoids recomputing a geometric graph on every possible left mask. -/
def shellPairs : List (Fin 10 × Fin 10) :=
  (List.finRange 10).flatMap (fun a =>
    ((List.finRange 10).filter fun b => decide (a < b)).map (fun b => (a,b)))

def edgeIntersection (shell : Fin 10 → Fin 10 → Bool) : ℕ :=
  intersect (shellPairs.map (fun p => edgeBits shell p.1 p.2))

theorem edge_intersection_actual (d : Data 10) (hi : IncidenceValid d) (x : Fin 1024)
    (hx : d.left = mask x) : (edgeIntersection d.shell).testBit x.val = true := by
  apply intersect_accepts
  intro z hz
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hz
  exact edge_bits_actual d hi x hx p.1 p.2

end DiskCovering.N27.Classification.B15TenLeftMasks
