module

public import DiskCovering.N29.Lower.Classification.CensusAddresses
meta import DiskCovering.N29.Lower.Classification.CensusAddresses

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.CensusBits

structure IncidenceDepth where
  once : Nat
  twice : Nat
  three : Nat

def visitedCount {n : Nat} (edges : Finset (Fin n)) (seen : Nat) :=
  (edges.filter (fun i => seen.testBit i.val = true)).card

def depthMask {m n : Nat} (edges : Fin m → Finset (Fin n)) (seen level : Nat) :=
  pack (fun i => decide (level ≤ visitedCount (edges i) seen))

def incidenceDepth {m n : Nat} (edges : Fin m → Finset (Fin n)) (seen : Nat) : IncidenceDepth :=
  ⟨depthMask edges seen 1, depthMask edges seen 2, depthMask edges seen 3⟩

def neighborMask {m n : Nat} (edges : Fin m → Finset (Fin n)) (e : Fin n) :=
  pack (fun i => decide (e ∈ edges i))

def grow (t : IncidenceDepth) (near : Nat) : IncidenceDepth :=
  ⟨t.once ||| near, t.twice ||| (t.once &&& near), t.three ||| (t.twice &&& near)⟩

private theorem mark_eq {n : Nat} (e i : Fin n) :
    (2^e.val : Nat).testBit i.val = decide (i = e) := by
  rw [Nat.testBit_two_pow]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Fin.val_inj]
  exact eq_comm

theorem visitedCount_add {n : Nat} (edges : Finset (Fin n)) (e : Fin n) (seen : Nat)
    (fresh : seen.testBit e.val = false) :
    visitedCount edges (seen ||| 2^e.val) = visitedCount edges seen + if e ∈ edges then 1 else 0 := by
  unfold visitedCount
  by_cases contains : e ∈ edges
  · have same : edges.filter (fun i => (seen ||| 2^e.val).testBit i.val = true) =
        insert e (edges.filter (fun i => seen.testBit i.val = true)) := by
      ext i
      by_cases isEdge : i = e
      · subst i
        simp [Nat.testBit_or, mark_eq, contains]
      · simp [Nat.testBit_or, mark_eq, isEdge]
    rw [same, Finset.card_insert_of_notMem, ite_eq_left contains]
    simp [fresh]
  · have same : edges.filter (fun i => (seen ||| 2^e.val).testBit i.val = true) =
        edges.filter (fun i => seen.testBit i.val = true) := by
      ext i
      by_cases isEdge : i = e
      · subst i
        simp [contains]
      · simp [Nat.testBit_or, mark_eq, isEdge]
    rw [same, ite_eq_right contains, Nat.add_zero]

private theorem update_level {m n : Nat} (edges : Fin m → Finset (Fin n)) (seen : Nat)
    (e : Fin n) (fresh : seen.testBit e.val = false) (k : Nat) :
    depthMask edges seen (k+1) ||| (depthMask edges seen k &&& neighborMask edges e) =
      depthMask edges (seen ||| 2^e.val) (k+1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  unfold depthMask neighborMask
  simp only [Nat.testBit_or, Nat.testBit_and, bit_pack]
  by_cases bound : j < m
  · simp only [dite_eq_left bound, visitedCount_add _ _ _ fresh]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases e ∈ edges (⟨j,bound⟩ : Fin m) <;> simp_all; omega
  · simp only [dite_eq_right bound, Bool.false_and, Bool.false_or]

private theorem zero_and_neighbor {m n : Nat} (edges : Fin m → Finset (Fin n)) (seen : Nat)
    (e : Fin n) : depthMask edges seen 0 &&& neighborMask edges e = neighborMask edges e := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [depthMask, neighborMask, Nat.testBit_and, bit_pack, Nat.zero_le, decide_true]
  split <;> simp

theorem grow_eq {m n : Nat} (edges : Fin m → Finset (Fin n)) (seen : Nat) (e : Fin n)
    (fresh : seen.testBit e.val = false) :
    grow (incidenceDepth edges seen) (neighborMask edges e) =
      incidenceDepth edges (seen ||| 2^e.val) := by
  unfold grow incidenceDepth
  congr 1
  · have step := update_level edges seen e fresh 0
    rwa [zero_and_neighbor] at step
  · exact update_level edges seen e fresh 1
  · exact update_level edges seen e fresh 2

def addMarks {n : Nat} (seen : Nat) (add : List (Fin n)) :=
  add.foldl (fun state e => state ||| 2^e.val) seen

theorem addMarks_spec {n : Nat} (seen : Nat) (add : List (Fin n)) (j : Nat) :
    (addMarks seen add).testBit j = true ↔ seen.testBit j = true ∨ ∃ e ∈ add, e.val = j := by
  induction add generalizing seen with
  | nil => simp [addMarks]
  | cons e rest ih =>
    rw [addMarks, List.foldl_cons, ←addMarks, ih]
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      List.mem_cons]
    constructor
    · rintro ((hit | head) | ⟨f,hf,loc⟩)
      · exact Or.inl hit
      · exact Or.inr ⟨e,Or.inl rfl,head⟩
      · exact Or.inr ⟨f,Or.inr hf,loc⟩
    · rintro (hit | ⟨f,same | member,loc⟩)
      · exact Or.inl (Or.inl hit)
      · exact Or.inl (Or.inr (same ▸ loc))
      · exact Or.inr ⟨f,member,loc⟩

theorem addMarks_addresses (seen marks n : Nat)
    (outside : ∀ j, n ≤ j → marks.testBit j = false) :
    addMarks seen (addressesFin n marks) = seen ||| marks := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [addMarks_spec, Nat.testBit_or, Bool.or_eq_true]
  apply or_congr_right
  constructor
  · rintro ⟨i, hit, rfl⟩
    exact mem_addressesFin.mp hit
  · intro hit
    have below : j < n := by
      by_contra! beyond
      rw [outside _ beyond] at hit
      contradiction
    exact ⟨⟨j, below⟩, mem_addressesFin.mpr hit, rfl⟩

theorem fold_grow_eq {m n : Nat} (edges : Fin m → Finset (Fin n)) (neighbors : Vector Nat n)
    (exactNeighbor : ∀ e, neighbors.get e = neighborMask edges e)
    (seen : Nat) (add : List (Fin n)) (distinct : add.Nodup)
    (fresh : ∀ e ∈ add, seen.testBit e.val = false) :
    add.foldl (fun depth e => grow depth (neighbors.get e)) (incidenceDepth edges seen) =
      incidenceDepth edges (addMarks seen add) := by
  induction add generalizing seen with
  | nil => rfl
  | cons e rest ih =>
    have separate := List.nodup_cons.mp distinct
    rw [List.foldl_cons,exactNeighbor,grow_eq edges seen e (fresh e (List.mem_cons_self ..))]
    change _ = incidenceDepth edges (addMarks (seen ||| 2^e.val) rest)
    apply ih _ separate.2
    intro i hit
    have diff : e.val ≠ i.val := fun same => separate.1 ((Fin.ext same : e = i).symm ▸ hit)
    simp only [Nat.testBit_or, Nat.testBit_two_pow, diff, decide_false, Bool.or_false]
    exact fresh i (List.mem_cons_of_mem _ hit)

end DiskCovering.N29.Lower.Classification.CensusBits
