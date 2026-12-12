module

public import DiskCovering.Exact.Certificate.FiniteBitset
public import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.Exact.Certificate.FiniteBitset
meta import DiskCovering.N29.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N29.Lower.B17.OrbitBridge

open DiskCovering.N29.Lower.NativeKernel

private theorem bit29_eq_shift (i : Fin 29) : Orbit.bit29 i.val = (1 : Nat) <<< i.val := by
  simp [Orbit.bit29, Nat.mod_eq_of_lt i.isLt]

private theorem testBit_bit29 (i : Fin 29) (k : Nat) :
    (Orbit.bit29 i.val).testBit k = decide (i.val = k) := by
  rw [bit29_eq_shift, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private theorem testBit_foldUnion_bit (f : Finset (Fin 29)) (k : Nat) :
    (Exact.Certificate.FiniteBitset.foldUnion f (fun i => (1 : Nat) <<< i.val)).testBit k =
      decide (∃ u ∈ f, u.val = k) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  change Exact.Certificate.FiniteBitset.mem (Exact.Certificate.FiniteBitset.foldUnion f (fun i => (1 : Nat) <<< i.val)) k = true ↔ _
  rw [Exact.Certificate.FiniteBitset.mem_foldUnion]
  constructor
  · rintro ⟨u, hu, hbit⟩
    simp only [Exact.Certificate.FiniteBitset.mem, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      decide_eq_true_eq] at hbit
    exact ⟨u, hu, hbit⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    simp [Exact.Certificate.FiniteBitset.mem, Nat.shiftLeft_eq]

/-- Exact bitmask equality replacing `Finset (Fin 29)` + `FiniteBitset.foldUnion` on 3-element faces. -/
theorem faceBits_triple (a b c : Fin 29) :
    Exact.Certificate.FiniteBitset.foldUnion ({a, b, c} : Finset (Fin 29)) (fun i => (1 : Nat) <<< i.val) =
      Orbit.bit29 a.val ||| Orbit.bit29 b.val ||| Orbit.bit29 c.val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_foldUnion_bit, Nat.testBit_or, Nat.testBit_or,
    testBit_bit29 a, testBit_bit29 b, testBit_bit29 c]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.or_eq_true, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨u, rfl | rfl | rfl, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl
  · rintro ((rfl | rfl) | rfl)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩

/-- Exact equivalence between `Orbit.turnAtAux` and `List.range 10 |>.find?`. -/
theorem turnAtAux_eq_find? (cuts : Array Int) (j t : Nat) (ht : t ≤ 10) :
    Orbit.turnAtAux cuts j t =
      ((List.range' t (10 - t)).find? fun s =>
        let wt := cuts[s]?.getD 0
        let m := (wt - (j : Int) + 16) / 17
        let x := (j : Int) + 17 * m
        decide (wt ≤ x ∧ x < cuts[s + 1]?.getD 0)).getD 0 := by
  unfold Orbit.turnAtAux
  split
  · next hlt =>
    have hsub : 10 - t = (10 - (t + 1)) + 1 := by omega
    rw [hsub, List.range'_succ, List.find?_cons]
    dsimp only
    simp only [Array.getD_eq_getD_getElem?]
    let wt := cuts[t]?.getD 0
    let m := (wt - (j : Int) + 16) / 17
    let x := (j : Int) + 17 * m
    by_cases hc : wt ≤ x ∧ x < cuts[t + 1]?.getD 0
    · have hb : (decide (wt ≤ x) && decide (x < cuts[t + 1]?.getD 0)) = true := by
        simp [hc.1, hc.2]
      have hd : decide (wt ≤ x ∧ x < cuts[t + 1]?.getD 0) = true := decide_eq_true hc
      change (if (decide (wt ≤ x) && decide (x < cuts[t + 1]?.getD 0)) = true then t
        else Orbit.turnAtAux cuts j (t + 1)) = _
      rw [hb, hd]
      rfl
    · have hb : (decide (wt ≤ x) && decide (x < cuts[t + 1]?.getD 0)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
        exact hc ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
      have hd : decide (wt ≤ x ∧ x < cuts[t + 1]?.getD 0) = false := decide_eq_false hc
      change (if (decide (wt ≤ x) && decide (x < cuts[t + 1]?.getD 0)) = true then t
        else Orbit.turnAtAux cuts j (t + 1)) = _
      rw [hb, hd]
      simpa using turnAtAux_eq_find? cuts j (t + 1) (by omega)
  · next hge =>
    have hsub : 10 - t = 0 := by omega
    simp [hsub]
termination_by 10 - t

theorem turnAt_eq (cuts : Array Int) (j : Nat) :
    Orbit.turnAtAux cuts j 0 =
      ((List.range 10).find? fun s =>
        let wt := cuts[s]?.getD 0
        let m := (wt - (j : Int) + 16) / 17
        let x := (j : Int) + 17 * m
        decide (wt ≤ x ∧ x < cuts[s + 1]?.getD 0)).getD 0 := by
  simpa [List.range_eq_range'] using turnAtAux_eq_find? cuts j 0 (Nat.zero_le 10)

/-- Exact equivalence between `Orbit.growArr` and `List.foldr`. -/
private theorem growArrAux_eq (rows : Array Nat) (front : Nat) (n : Nat) (hn : n ≤ rows.size) (acc : Nat) :
    Orbit.growArrAux rows front n acc =
      (rows.toList.take n).foldr (fun r out => if r &&& front = 0 then out else r ||| out) acc := by
  induction n generalizing acc with
  | zero => simp [Orbit.growArrAux]
  | succ n ih =>
    have hlt : n < rows.toList.length := by simpa using hn
    rw [List.take_succ_eq_append_getElem hlt, List.foldr_append, List.foldr_cons, List.foldr_nil]
    unfold Orbit.growArrAux
    have hget : rows.getD n 0 = rows.toList[n] := by
      simp [Array.getD, show n < rows.size by omega]
    rw [hget]
    by_cases h : (rows.toList[n] &&& front) = 0 <;> simp [ih (by omega)]

theorem growArr_eq (rows : Array Nat) (front : Nat) :
    Orbit.growArr rows front =
      rows.toList.foldr (fun r out => if r &&& front = 0 then out else r ||| out) front := by
  unfold Orbit.growArr
  rw [growArrAux_eq rows front rows.size (Nat.le_refl _) front,
    show rows.size = rows.toList.length from rfl, List.take_length]

/-- Exact equivalence between `Orbit.edgeArr` and `edgeAt rows.toList a b`. -/
private theorem edgeArrAux_eq (rows : Array Nat) (a b : Fin 29) (n : Nat) (hn : n ≤ rows.size) :
    Orbit.edgeArrAux rows (((1 : Nat) <<< a.val) ||| ((1 : Nat) <<< b.val)) n =
      (rows.toList.take n).any (fun f => f.testBit a.val && f.testBit b.val) := by
  induction n with
  | zero => simp [Orbit.edgeArrAux]
  | succ n ih =>
    have hlt : n < rows.toList.length := by simpa using hn
    rw [List.take_succ_eq_append_getElem hlt, List.any_append, List.any_cons, List.any_nil,
      Bool.or_false, Bool.or_comm]
    unfold Orbit.edgeArrAux
    rw [ih (by omega)]
    congr 1
    have hget : rows.getD n 0 = rows.toList[n] := by
      simp [Array.getD, show n < rows.size by omega]
    rw [hget]
    let f := rows.toList[n]
    let mask := ((1 : Nat) <<< a.val) ||| ((1 : Nat) <<< b.val)
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, Bool.and_eq_true]
    constructor
    · intro h
      have htest : ∀ k, (f &&& mask).testBit k = mask.testBit k := fun k => congrArg (fun x => x.testBit k) h
      have ha := htest a.val
      have hb := htest b.val
      simp only [Nat.testBit_and, mask, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, decide_true, Bool.true_or, Bool.or_true, Bool.and_true] at ha hb
      exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases hka : a.val = k
      · subst hka; simpa using ha
      · by_cases hkb : b.val = k
        · subst hkb; simpa using hb
        · simp [hka, hkb]

theorem edgeArr_eq (rows : Array Nat) (a b : Fin 29) :
    Orbit.edgeArr rows a.val b.val =
      (decide (a ≠ b) && rows.toList.any (fun f => f.testBit a.val && f.testBit b.val)) := by
  unfold Orbit.edgeArr
  rw [edgeArrAux_eq rows a b rows.size (Nat.le_refl _),
    show rows.size = rows.toList.length from rfl, List.take_length]
  by_cases h : a = b
  · subst h; simp
  · have hne : a.val ≠ b.val := fun hv => h (Fin.ext hv)
    simp [h, hne]

/-- Soundness of `Orbit.stepArr` and `Orbit.walkArr` against any `allowed` matching `caps`. -/
def stepSpec (allowed : Nat → Nat → Bool) (rows : List Nat) (u h k : Nat) : Bool :=
  if k = 2 then decide (h = 1)
  else
    let grow := fun front => rows.foldr (fun r out => if r &&& front = 0 then out else r ||| out) front
    let one := grow (Orbit.pairMask u)
    let visited := if k = 4 then one else if k = 6 then grow one else if k = 8 then grow (grow one) else 0
    allowed h k && decide (visited &&& Orbit.pairMask (u + h) ≠ 0)

def walkSpec (allowed : Nat → Nat → Bool) (rows : List Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (h, k) :: xs, u => stepSpec allowed rows u h k && walkSpec allowed rows xs (u + h)

theorem stepArr_sound (caps : Array Bool) (allowed : Nat → Nat → Bool)
    (hcaps : ∀ h k, h < 17 → k < 9 → caps.getD (9 * h + k) false = allowed h k)
    (rows : Array Nat) (u h k : Nat)
    (ok : Orbit.stepArr caps rows u h k = true) :
    stepSpec allowed rows.toList u h k = true := by
  unfold Orbit.stepArr at ok
  unfold stepSpec
  by_cases hk2 : k = 2
  · subst hk2; simpa using ok
  · have hk2f : (k == 2) = false := beq_false_of_ne hk2
    simp only [hk2f, Bool.false_eq_true, ↓reduceIte] at ok
    simp only [hk2, ↓reduceIte]
    obtain ⟨hal, hvis⟩ := Bool.and_eq_true_iff.mp ok
    unfold Orbit.allowedFast at hal
    by_cases hbd : (h < 17 && k < 9) = true
    · obtain ⟨hh, hk⟩ := Bool.and_eq_true_iff.mp hbd
      have hh' : h < 17 := of_decide_eq_true hh
      have hk' : k < 9 := of_decide_eq_true hk
      simp only [hbd, ↓reduceIte, hcaps h k hh' hk'] at hal
      apply Bool.and_eq_true_iff.mpr
      refine ⟨hal, ?_⟩
      simp only [growArr_eq] at hvis
      by_cases hk4 : k = 4
      · subst hk4; simpa using hvis
      · by_cases hk6 : k = 6
        · subst hk6; simpa using hvis
        · by_cases hk8 : k = 8
          · subst hk8; simpa using hvis
          · have h4f : (k == 4) = false := beq_false_of_ne hk4
            have h6f : (k == 6) = false := beq_false_of_ne hk6
            have h8f : (k == 8) = false := beq_false_of_ne hk8
            simp [h4f, h6f, h8f] at hvis
    · have hbdf : (h < 17 && k < 9) = false := Bool.eq_false_iff.mpr hbd
      simp [hbdf] at hal

theorem walkArr_sound (caps : Array Bool) (allowed : Nat → Nat → Bool)
    (hcaps : ∀ h k, h < 17 → k < 9 → caps.getD (9 * h + k) false = allowed h k)
    (rows : Array Nat) (xs : List (Nat × Nat)) (u : Nat)
    (ok : Orbit.walkArr caps rows xs u = true) :
    walkSpec allowed rows.toList xs u = true := by
  induction xs generalizing u with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨h, k⟩
    obtain ⟨hs, hw⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨stepArr_sound caps allowed hcaps rows u h k hs, ih (u + h) hw⟩

end DiskCovering.N29.Lower.B17.OrbitBridge
