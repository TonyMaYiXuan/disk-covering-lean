module

public import DiskCovering.N29.Lower.B15.Bridge.RingEnergy
public import DiskCovering.N29.Lower.Energy.SparseNetwork
public import DiskCovering.N29.Lower.Classification.NativeBridge
meta import DiskCovering.N29.Lower.B15.Bridge.RingEnergy
meta import DiskCovering.N29.Lower.Energy.SparseNetwork
meta import DiskCovering.N29.Lower.Classification.NativeBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Plain
open DiskCovering.Energy.Graph (weightedEnergy)
open Geometry.Basic (length)
open DiskCovering.Energy DiskCovering.Energy.Graph
open scoped BigOperators Classical Fin.NatCast
noncomputable section
abbrev Triple := DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.Site×DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.Site×DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.Site
abbrev Table := Vector Triple 27
abbrev Weights := Vector ℕ 111

abbrev Id := DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Id
@[no_expose] private def decodedBlocks : Array (Array ℤ) :=
  blocks.map (fun p => (DiskCovering.Exact.Certificate.CompactStream.Payload.decode p).getD #[])

def prices (i : Id) : Weights :=
  let n := (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i).toNat
  let a := ((blocks[n/16]?).bind DiskCovering.Exact.Certificate.CompactStream.Payload.decode).getD #[]
  Vector.ofFn (fun j => (a.getD (111*(n%16)+j.val) 0).toNat)

@[no_expose] def pricesFast (i : Id) : Weights :=
  let n := (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i).toNat
  let a := decodedBlocks.getD (n / 16) #[]
  Vector.ofFn (fun j => (a.getD (111 * (n % 16) + j.val) 0).toNat)

@[csimp] theorem prices_eq_fast : prices = pricesFast := by
  funext i
  unfold prices pricesFast decodedBlocks
  dsimp only
  set idx := (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i).toNat / 16
  rcases h : blocks[idx]? with _ | p
  · have hlt : ¬(idx < blocks.size) := by
      intro hlt; rw [Array.getElem?_eq_getElem hlt] at h; cases h
    have hget : (blocks.map (fun p => (DiskCovering.Exact.Certificate.CompactStream.Payload.decode p).getD #[])).getD idx #[] = #[] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simpa using Nat.le_of_not_lt hlt), Option.getD_none]
    simp [hget]
  · have hget : (blocks.map (fun p => (DiskCovering.Exact.Certificate.CompactStream.Payload.decode p).getD #[])).getD idx #[] = (DiskCovering.Exact.Certificate.CompactStream.Payload.decode p).getD #[] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, h]; rfl
    simp [hget]

def row (t : Triple) : Finset DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.Site := {t.1,t.2.1,t.2.2}

private def rawTriples (g : Run→ℕ) : List Triple :=
  (List.finRange 12).flatMap fun j =>
    ((List.range (g j)).map fun k =>
      let u : Slot := ((startAt g j + k : ℕ) : Slot)
      (inner (walk j), outer u, outer (u + 1))) ++
    [(inner (walk j), inner (walk (j + 1)), outer ((startAt g j + g j : ℕ) : Slot))]

private theorem mem_centers_iff (g : Run→ℕ) (S : Finset DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.Site) :
    S ∈ centers g ↔ ∃ t ∈ rawTriples g, row t = S := by
  simp only [centers, rawTriples, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_univ, Finset.mem_range, true_and, List.mem_flatMap, List.mem_finRange,
    List.mem_append, List.mem_map, List.mem_range, List.mem_singleton, row]
  constructor
  · rintro (⟨j, k, hk, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨_, ⟨j, Or.inl ⟨k, hk, rfl⟩⟩, rfl⟩
    · exact ⟨_, ⟨j, Or.inr rfl⟩, rfl⟩
  · rintro ⟨t, ⟨j, ⟨k, hk, rfl⟩ | rfl⟩, rfl⟩
    · exact Or.inl ⟨j, k, hk, rfl⟩
    · exact Or.inr ⟨j, rfl⟩

private def norm3 (t : Triple) : Option Triple :=
  let (x, y, z) := t
  let p1 := if x ≤ y then (x, y) else (y, x)
  let x := p1.1; let y := p1.2
  let p2 := if y ≤ z then (y, z) else (z, y)
  let y := p2.1; let z := p2.2
  let p3 := if x ≤ y then (x, y) else (y, x)
  let x := p3.1; let y := p3.2
  if x < y ∧ y < z then some (x, y, z) else none

private theorem sort3_prop (x y z : Fin 26) :
    let p1 := if x ≤ y then (x, y) else (y, x)
    let p2 := if p1.2 ≤ z then (p1.2, z) else (z, p1.2)
    let p3 := if p1.1 ≤ p2.1 then (p1.1, p2.1) else (p2.1, p1.1)
    p3.1 ≤ p3.2 ∧ p3.2 ≤ p2.2 ∧ row (p3.1, p3.2, p2.2) = row (x, y, z) := by
  dsimp only
  split_ifs <;> dsimp only at * <;> refine ⟨by omega, by omega, ?_⟩ <;> ext w <;>
    simp only [row, Finset.mem_insert, Finset.mem_singleton] <;> tauto

private theorem row_eq_ordered {u v w a b c : Fin 26}
    (huv : u < v) (hvw : v < w) (hab : a < b) (hbc : b < c)
    (hrow : row (u, v, w) = row (a, b, c)) : (u, v, w) = (a, b, c) := by
  have hmem : ∀ s : Fin 26, (s = u ∨ s = v ∨ s = w) ↔ (s = a ∨ s = b ∨ s = c) := by
    intro s; simpa [row] using Finset.ext_iff.mp hrow s
  have hu : u = a := by
    rcases (hmem u).mp (Or.inl rfl) with rfl | rfl | rfl
    · rfl
    · rcases (hmem a).mpr (Or.inl rfl) with rfl | rfl | rfl <;> omega
    · rcases (hmem a).mpr (Or.inl rfl) with rfl | rfl | rfl <;> omega
  subst hu
  have hv : v = b := by
    rcases (hmem v).mp (Or.inr (Or.inl rfl)) with rfl | rfl | rfl
    · omega
    · rfl
    · rcases (hmem b).mpr (Or.inr (Or.inl rfl)) with rfl | rfl | rfl <;> omega
  subst hv
  have hw : w = c := by
    rcases (hmem w).mp (Or.inr (Or.inr rfl)) with rfl | rfl | rfl <;> omega
  subst hw
  rfl

private theorem norm3_ordered {t u : Triple} (h : norm3 t = some u) : u.1 < u.2.1 ∧ u.2.1 < u.2.2 := by
  rcases t with ⟨x, y, z⟩
  unfold norm3 at h
  dsimp only at h
  set p1 := if x ≤ y then (x, y) else (y, x)
  set p2 := if p1.2 ≤ z then (p1.2, z) else (z, p1.2)
  set p3 := if p1.1 ≤ p2.1 then (p1.1, p2.1) else (p2.1, p1.1)
  change (if p3.1 < p3.2 ∧ p3.2 < p2.2 then some (p3.1, p3.2, p2.2) else none) = some u at h
  split_ifs at h with hlt
  have heq := Option.some.inj h
  rw [← heq]
  exact hlt

private theorem norm3_iff {x y z a b c : Fin 26} (hab : a < b) (hbc : b < c) :
    norm3 (x, y, z) = some (a, b, c) ↔ row (x, y, z) = row (a, b, c) := by
  have hs := sort3_prop x y z
  dsimp only at hs
  set p1 := if x ≤ y then (x, y) else (y, x)
  set p2 := if p1.2 ≤ z then (p1.2, z) else (z, p1.2)
  set p3 := if p1.1 ≤ p2.1 then (p1.1, p2.1) else (p2.1, p1.1)
  have hlt_iff : p3.1 < p3.2 ∧ p3.2 < p2.2 ↔ p3.1 ≠ p3.2 ∧ p3.2 ≠ p2.2 := by
    constructor <;> intro h <;> exact ⟨by omega, by omega⟩
  constructor
  · intro h
    unfold norm3 at h
    dsimp only at h
    change (if p3.1 < p3.2 ∧ p3.2 < p2.2 then some (p3.1, p3.2, p2.2) else none) = some (a, b, c) at h
    split_ifs at h with hlt
    have heq := Option.some.inj h
    rw [heq] at hs
    exact hs.2.2.symm
  · intro hrow
    have hcard3 : (row (p3.1, p3.2, p2.2)).card = 3 := by
      rw [hs.2.2, hrow]
      simp [row, show a ≠ b by omega, show b ≠ c by omega, show a ≠ c by omega]
    have hne1 : p3.1 ≠ p3.2 := by
      intro heq
      have hsub : (row (p3.1, p3.2, p2.2)).card ≤ 2 := by
        rw [row, heq]
        have : ({p3.2, p3.2, p2.2} : Finset (Fin 26)) = {p3.2, p2.2} := by ext w; simp
        rw [this]
        exact (Finset.card_insert_le _ _).trans (by simp)
      omega
    have hne2 : p3.2 ≠ p2.2 := by
      intro heq
      have hsub : (row (p3.1, p3.2, p2.2)).card ≤ 2 := by
        rw [row, heq]
        have : ({p3.1, p2.2, p2.2} : Finset (Fin 26)) = {p3.1, p2.2} := by ext w; simp
        rw [this]
        exact (Finset.card_insert_le _ _).trans (by simp)
      omega
    have hlt : p3.1 < p3.2 ∧ p3.2 < p2.2 := hlt_iff.mpr ⟨hne1, hne2⟩
    have heq := row_eq_ordered hlt.1 hlt.2 hab hbc (hs.2.2.trans hrow)
    unfold norm3
    dsimp only
    change (if p3.1 < p3.2 ∧ p3.2 < p2.2 then some (p3.1, p3.2, p2.2) else none) = some (a, b, c)
    simp only [hlt, ite_true, and_self, heq]

private def triplesList (g : Run→ℕ) : List Triple :=
  (rawTriples g).filterMap norm3

private theorem mem_triplesList_iff (g : Run→ℕ) {a b c : Fin 26} (hab : a < b) (hbc : b < c) :
    (a, b, c) ∈ triplesList g ↔ row (a, b, c) ∈ centers g := by
  unfold triplesList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, hnorm⟩
    rcases t with ⟨x, y, z⟩
    have hrow := (norm3_iff hab hbc).mp hnorm
    rw [← hrow]
    exact (mem_centers_iff g (row (x, y, z))).mpr ⟨(x, y, z), ht, rfl⟩
  · intro hmem
    obtain ⟨⟨x, y, z⟩, ht, hrow⟩ := (mem_centers_iff g _).mp hmem
    exact ⟨(x, y, z), ht, (norm3_iff hab hbc).mpr hrow⟩

private def key3 (t : Triple) : ℕ := t.1.val * 676 + t.2.1.val * 26 + t.2.2.val

private theorem key3_inj {x y : Triple} (h : key3 x = key3 y) : x = y := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨d, e, f⟩
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have hd := d.isLt; have he := e.isLt; have hf := f.isLt
  simp only [key3] at h
  have h1 : a.val = d.val := by omega
  have h2 : b.val = e.val := by omega
  have h3 : c.val = f.val := by omega
  exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3))

private def insertTriple (x : Triple) : List Triple → List Triple
  | [] => [x]
  | y :: ys =>
    if key3 x < key3 y then x :: y :: ys
    else if key3 x == key3 y then y :: ys
    else y :: insertTriple x ys

private theorem mem_insertTriple (x z : Triple) (l : List Triple) :
    z ∈ insertTriple x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertTriple]
  | cons y ys ih =>
    unfold insertTriple
    by_cases hlt : key3 x < key3 y
    · simp [hlt]
    · simp only [hlt, ite_false]
      by_cases heq : key3 x = key3 y
      · have hxy : x = y := key3_inj heq
        subst hxy
        simp only [beq_self_eq_true, ite_true, List.mem_cons, or_self_left]
      · have hbeq : (key3 x == key3 y) = false := by simp [heq]
        simp only [hbeq, Bool.false_eq_true, ite_false, List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | hz)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hz)
        · rintro (rfl | rfl | hz)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hz)

private theorem pairwise_insertTriple (x : Triple) (l : List Triple)
    (hp : l.Pairwise (fun u v => key3 u < key3 v)) :
    (insertTriple x l).Pairwise (fun u v => key3 u < key3 v) := by
  induction l with
  | nil => simp [insertTriple]
  | cons y ys ih =>
    unfold insertTriple
    rw [List.pairwise_cons] at hp
    by_cases hlt : key3 x < key3 y
    · simp only [hlt, ite_true, List.pairwise_cons, List.mem_cons]
      refine ⟨?_, hp.1, hp.2⟩
      rintro z (rfl | hz)
      · exact hlt
      · exact lt_trans hlt (hp.1 z hz)
    · simp only [hlt, ite_false]
      by_cases heq : key3 x = key3 y
      · have hbeq : (key3 x == key3 y) = true := by simp [heq]
        simp only [hbeq, ite_true]
        exact List.pairwise_cons.mpr hp
      · have hbeq : (key3 x == key3 y) = false := by simp [heq]
        have hgt : key3 y < key3 x := by omega
        simp only [hbeq, Bool.false_eq_true, ite_false, List.pairwise_cons]
        refine ⟨?_, ih hp.2⟩
        intro z hz
        rcases (mem_insertTriple x z ys).mp hz with rfl | hz'
        · exact hgt
        · exact hp.1 z hz'

private def sortDedup (l : List Triple) : List Triple :=
  l.foldl (fun acc t => insertTriple t acc) []

private theorem mem_sortDedup (l : List Triple) (z : Triple) :
    z ∈ sortDedup l ↔ z ∈ l := by
  suffices ∀ acc, z ∈ l.foldl (fun a t => insertTriple t a) acc ↔ z ∈ acc ∨ z ∈ l by
    simpa [sortDedup] using this []
  induction l with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, ih, mem_insertTriple, List.mem_cons]
    tauto

private theorem pairwise_sortDedup (l : List Triple) :
    (sortDedup l).Pairwise (fun u v => key3 u < key3 v) := by
  suffices ∀ acc, acc.Pairwise (fun u v => key3 u < key3 v) →
      (l.foldl (fun a t => insertTriple t a) acc).Pairwise (fun u v => key3 u < key3 v) by
    exact this [] List.Pairwise.nil
  induction l with
  | nil => intro acc h; exact h
  | cons x xs ih =>
    intro acc h
    exact ih (insertTriple x acc) (pairwise_insertTriple x acc h)

private theorem eq_of_pairwise_key3 {l1 l2 : List Triple}
    (h1 : l1.Pairwise (fun u v => key3 u < key3 v))
    (h2 : l2.Pairwise (fun u v => key3 u < key3 v))
    (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y ys => exfalso; exact (List.not_mem_nil (a := y)) ((hmem y).mpr (by simp))
  | cons x xs ih =>
    cases l2 with
    | nil => exfalso; exact (List.not_mem_nil (a := x)) ((hmem x).mp (by simp))
    | cons y ys =>
      rw [List.pairwise_cons] at h1 h2
      have hx : x = y ∨ x ∈ ys := by simpa using (hmem x).mp (by simp)
      have hy : y = x ∨ y ∈ xs := by simpa using (hmem y).mpr (by simp)
      have hxy : x = y := by
        rcases hx with rfl | hxin
        · rfl
        · rcases hy with rfl | hyin
          · rfl
          · have hlt1 := h2.1 x hxin
            have hlt2 := h1.1 y hyin
            omega
      subst hxy
      congr 1
      apply ih h1.2 h2.2
      intro z
      constructor
      · intro hz
        have hz' : z = x ∨ z ∈ ys := by simpa using (hmem z).mp (List.mem_cons_of_mem x hz)
        rcases hz' with rfl | hz'
        · exact absurd (h1.1 z hz) (Nat.lt_irrefl _)
        · exact hz'
      · intro hz
        have hz' : z = x ∨ z ∈ xs := by simpa using (hmem z).mpr (List.mem_cons_of_mem x hz)
        rcases hz' with rfl | hz'
        · exact absurd (h2.1 z hz) (Nat.lt_irrefl _)
        · exact hz'

def triples (g : Run→ℕ) : List Triple :=
  let F := centers g
  (List.finRange 26).flatMap fun a => (List.finRange 26).flatMap fun b =>
    if a<b then (List.finRange 26).filterMap fun c => if b<c ∧ row (a,b,c)∈F then some (a,b,c) else none
    else []

@[no_expose] def triplesFast (g : Run→ℕ) : List Triple :=
  sortDedup (triplesList g)

private theorem pairwise_finRange_lt {n : ℕ} : (List.finRange n).Pairwise (fun a b => a.val < b.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [hij]

private theorem pairwise_triples (g : Run→ℕ) :
    (triples g).Pairwise (fun u v => key3 u < key3 v) := by
  unfold triples
  dsimp only
  apply List.pairwise_flatMap.mpr
  refine ⟨?_, ?_⟩
  · intro a _
    apply List.pairwise_flatMap.mpr
    refine ⟨?_, ?_⟩
    · intro b _
      split_ifs with hab
      · apply List.Pairwise.filterMap (f := fun c : Fin 26 => if b < c ∧ row (a, b, c) ∈ centers g then some (a, b, c) else none)
          (R := fun c1 c2 => c1.val < c2.val) _ pairwise_finRange_lt
        intro c1 c2 hlt u hu v hv
        split_ifs at hu with h1; split_ifs at hv with h2
        have hu' := Option.some.inj hu; have hv' := Option.some.inj hv
        subst u; subst v; simp only [key3]; omega
      · exact List.Pairwise.nil
    · apply List.Pairwise.imp _ pairwise_finRange_lt
      intro b1 b2 hlt u hu v hv
      split_ifs at hu with hb1; swap; · cases hu
      split_ifs at hv with hb2; swap; · cases hv
      rw [List.mem_filterMap] at hu hv
      obtain ⟨c1, _, hc1⟩ := hu; obtain ⟨c2, _, hc2⟩ := hv
      split_ifs at hc1; split_ifs at hc2
      have hu' := Option.some.inj hc1; have hv' := Option.some.inj hc2
      subst u; subst v
      have hc1lt := c1.isLt; have hc2lt := c2.isLt
      simp only [key3]; omega
  · apply List.Pairwise.imp _ pairwise_finRange_lt
    intro a1 a2 hlt u hu v hv
    rw [List.mem_flatMap] at hu hv
    obtain ⟨b1, _, hu⟩ := hu; obtain ⟨b2, _, hv⟩ := hv
    split_ifs at hu with hb1; swap; · cases hu
    split_ifs at hv with hb2; swap; · cases hv
    rw [List.mem_filterMap] at hu hv
    obtain ⟨c1, _, hc1⟩ := hu; obtain ⟨c2, _, hc2⟩ := hv
    split_ifs at hc1; split_ifs at hc2
    have hu' := Option.some.inj hc1; have hv' := Option.some.inj hc2
    subst u; subst v
    have hb1lt := b1.isLt; have hc1lt := c1.isLt
    simp only [key3]; omega

private theorem mem_triples_iff (g : Run→ℕ) (t : Triple) :
    t ∈ triples g ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ row t ∈ centers g := by
  rcases t with ⟨a, b, c⟩
  unfold triples
  dsimp only
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a', b', hb⟩
    split_ifs at hb with hab
    · rw [List.mem_filterMap] at hb
      obtain ⟨c', _, hc⟩ := hb
      split_ifs at hc with hbc
      have heq := Option.some.inj hc
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq |>.imp id Prod.mk.inj
      exact ⟨hab, hbc.1, hbc.2⟩
    · cases hb
  · rintro ⟨hab, hbc, hmem⟩
    refine ⟨a, b, ?_⟩
    simp only [hab, ite_true, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨c, by simp [hbc, hmem]⟩

@[csimp] theorem triples_eq_fast : triples = triplesFast := by
  funext g
  unfold triplesFast
  apply eq_of_pairwise_key3 (pairwise_triples g) (pairwise_sortDedup (triplesList g))
  intro t
  rw [mem_triples_iff, mem_sortDedup]
  rcases t with ⟨a, b, c⟩
  constructor
  · rintro ⟨hab, hbc, hmem⟩
    exact (mem_triplesList_iff g hab hbc).mpr hmem
  · intro ht
    have hord := norm3_ordered (List.mem_filterMap.mp ht).choose_spec.2
    exact ⟨hord.1, hord.2, (mem_triplesList_iff g hord.1 hord.2).mp ht⟩

private theorem triplesFast_mem_centers (g : Run→ℕ) :
    ∀ t ∈ triplesFast g, row t ∈ centers g := by
  intro t ht
  rw [← congrFun triples_eq_fast g] at ht
  exact ((mem_triples_iff g t).mp ht).2.2
def table (g : Run→ℕ) : Table :=
  let a := (triples g).toArray
  Vector.ofFn (fun j => a.getD j.val (0,0,0))
def edge (t : Table) (e : Net.E) : Net.Node×Net.Node :=
  if h : e.val<81 then
    let f : Fin 27 := ⟨e.val/3,by omega⟩
    let a := t.get f
    (Net.site (if e.val%3=0 then a.1 else if e.val%3=1 then a.2.1 else a.2.2),Net.witness f)
  else
    let i : Slot := ⟨(e.val-81)/2,by omega⟩
    (Net.site (outer (if (e.val-81)%2=0 then i else i+1)),Net.anchor i)
def money (w : Weights) (e : Net.E) : ℤ := (w.get e*scale:ℕ)
def pivots := (List.range 53).reverse.map (·+15)
def input (t : Table) (w : Weights) := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (Net.graph (edge t) (money w))
@[no_expose] def inputSparse (t : Table) (w : Weights) :=
  Lower.Energy.SparseNetwork.table (List.finRange 111) (edge t) (money w)
@[csimp] theorem input_eq_sparse : input = inputSparse := by
  funext t w
  exact (Lower.Energy.SparseNetwork.table_eq _ (List.nodup_finRange _) (by ext e; simp) _ _).symm

def terminal (t : Table) (w : Weights) := (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runCached (n:=68) pivots (input t w)).getD #[]
def keep (a : Array (Array ℤ)) (p : Net.Pair) :=
  if p.1<p.2 then (a.getD p.1.val #[]).getD p.2.val 0 else 0
def limit (w : Weights) : ℚ := (∑ e : Net.E,(money w e:ℚ))*Root.cap^2

@[no_expose] def limitFast (w : Weights) : ℚ :=
  (((List.finRange 111).foldl (fun acc e => acc + money w e) 0 : ℤ) : ℚ) * Root.cap^2

@[csimp] theorem limit_eq_fast : limit = limitFast := by
  funext w
  unfold limit limitFast
  refine congrArg (· * Root.cap ^ 2) ?_
  have hfold : ∀ (l : List Net.E) (init : ℤ),
      l.foldl (fun acc e => acc + money w e) init = init + (l.map (money w)).sum := by
    intro l init
    induction l generalizing init with
    | nil => simp
    | cons x xs ih => simp [List.foldl_cons, ih, add_assoc]
  rw [hfold, zero_add, ← List.sum_toFinset _ (List.nodup_finRange _)]
  have huniv : (List.finRange 111).toFinset = Finset.univ := by ext x; simp
  rw [huniv, Int.cast_sum]
def responseOutput (a : Array (Array ℤ)) := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (Net.graph Net.boundary (keep a))
@[no_expose] def responseOutputSparse (a : Array (Array ℤ)) :=
  Lower.Energy.SparseNetwork.table ((List.finRange 15).product (List.finRange 15)) Net.boundary (keep a)
@[csimp] theorem responseOutput_eq_sparse : responseOutput = responseOutputSparse := by
  funext a
  exact (Lower.Energy.SparseNetwork.table_eq _
    ((List.nodup_finRange _).product (List.nodup_finRange _))
    (by ext p; rcases p with ⟨u,v⟩; simp) _ _).symm

def cert (t : Table) (w : Weights) (a : Array (Array ℤ)) : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Certificate 68 where
  boundary := 15
  pivots := pivots
  input := input t w
  output := responseOutput a

private def upperPairs15 : Array Net.Pair :=
  ((List.finRange 15).flatMap fun i =>
    ((List.finRange 15).filter fun j => decide (i < j)).map fun j => (i, j)).toArray

private theorem upperPairs15_nodup : upperPairs15.toList.Nodup := by native_decide
private theorem upperPairs15_mem : ∀ p : Net.Pair, p ∈ upperPairs15.toList ↔ p.1 < p.2 := by native_decide

private theorem list_foldl_add {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun s x => s + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, add_assoc]

private theorem upperPairs15_sum (g : Net.Pair → ℤ) (hzero : ∀ p : Net.Pair, ¬p.1 < p.2 → g p = 0) :
    (upperPairs15.toList.map g).sum = ∑ p : Net.Pair, g p := by
  rw [← List.sum_toFinset g upperPairs15_nodup]
  set U := upperPairs15.toList.toFinset
  apply Finset.sum_subset (Finset.subset_univ U)
  intro p _ hp
  exact hzero p (fun hlt => hp (List.mem_toFinset.mpr ((upperPairs15_mem p).mpr hlt)))

private def quadEntries15 (a : Array (Array ℤ)) : Array (Nat × Nat × Int × Int × Int) :=
  upperPairs15.map fun p =>
    let k := (a.getD p.1.val #[]).getD p.2.val 0
    let pr := angleFloor.get (Net.mode p)
    (p.1.val, p.2.val, 2 * k * pr.get 0, 2 * k * pr.get 1, 2 * k * pr.get 2)

@[no_expose] private def positivityNative15 (a : Array (Array ℤ)) : Bool :=
  Lower.NativeKernel.Simplex.allRangeFrom 0 15 fun i =>
    Lower.NativeKernel.Simplex.allRangeFrom (i + 1) (14 - i) fun j =>
      decide (0 ≤ (a.getD i #[]).getD j 0)

private theorem positivityNative15_eq (a : Array (Array ℤ)) :
    positivityNative15 a = decide (∀ p : Net.Pair, 0 ≤ keep a p) := by
  apply Bool.eq_iff_iff.mpr
  unfold positivityNative15
  rw [decide_eq_true_eq, Lower.Classification.NativeBridge.allRangeFrom_eq_true]
  constructor
  · intro h p
    unfold keep
    by_cases hlt : p.1 < p.2
    · have hlt' : p.1.val < p.2.val := hlt
      rw [ite_eq_left hlt]
      have h1 := h p.1.val (Nat.zero_le _) (by omega)
      rw [Lower.Classification.NativeBridge.allRangeFrom_eq_true] at h1
      exact of_decide_eq_true (h1 p.2.val (by omega) (by omega))
    · rw [ite_eq_right hlt]
  · intro h i _ hi
    rw [Lower.Classification.NativeBridge.allRangeFrom_eq_true]
    intro j hj1 hj2
    have hp := h (⟨i, by omega⟩, ⟨j, by omega⟩)
    have hlt : (⟨i, by omega⟩ : Net.I) < ⟨j, by omega⟩ := by show i < j; omega
    simp only [keep, hlt, ite_true] at hp
    exact decide_eq_true hp

private theorem quadEntries15_foldl_eq (a : Array (Array ℤ)) (u v : Slot) :
    (((quadEntries15 a).foldl (fun s (i, j, v0, v1, v2) =>
      let c := (if i ≤ u.val && u.val < j then 1 else 0) + (if i ≤ v.val && v.val < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else v2)) 0 : ℤ) : ℚ) / grid =
    ∑ p : Net.Pair, 2 * (keep a p : ℚ) * low (Net.mode p) (Net.mask p u) (Net.mask p v) := by
  rw [← Array.foldl_toList, quadEntries15, Array.toList_map, List.foldl_map]
  rw [list_foldl_add upperPairs15.toList, zero_add]
  have hmap : upperPairs15.toList.map (fun p =>
      let k := (a.getD p.1.val #[]).getD p.2.val 0
      let pr := angleFloor.get (Net.mode p)
      let c := (if p.1.val ≤ u.val && u.val < p.2.val then 1 else 0) +
               (if p.1.val ≤ v.val && v.val < p.2.val then 1 else 0)
      if c == 0 then 2 * k * pr.get 0 else if c == 1 then 2 * k * pr.get 1 else 2 * k * pr.get 2) =
      upperPairs15.toList.map (fun p =>
        2 * keep a p * (angleFloor.get (Net.mode p)).get (idx (Net.mask p u) (Net.mask p v))) := by
    apply List.map_congr_left
    intro p hp
    have hlt : p.1 < p.2 := (upperPairs15_mem p).mp hp
    have hkeep : keep a p = (a.getD p.1.val #[]).getD p.2.val 0 := by simp [keep, hlt]
    rw [hkeep]
    have hb1 : (p.1.val ≤ u.val && u.val < p.2.val) = Net.mask p u := by
      apply Bool.eq_iff_iff.mpr
      simp only [Net.mask, Bool.and_eq_true, decide_eq_true_eq, Fin.le_def, Fin.lt_def]
    have hb2 : (p.1.val ≤ v.val && v.val < p.2.val) = Net.mask p v := by
      apply Bool.eq_iff_iff.mpr
      simp only [Net.mask, Bool.and_eq_true, decide_eq_true_eq, Fin.le_def, Fin.lt_def]
    rw [hb1, hb2]
    cases Net.mask p u <;> cases Net.mask p v <;> rfl
  rw [hmap, upperPairs15_sum _ (fun p hp => by simp [keep, hp]), Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold low; push_cast; ring

@[no_expose] private def quadraticOnlyNative15 (a : Array (Array ℤ)) (budget : ℚ) : Bool :=
  Lower.NativeKernel.Simplex.checkSymInt2 15 (quadEntries15 a)
    ⌈(budget + 1) * grid⌉

private theorem quadraticOnlyNative15_eq (a : Array (Array ℤ)) (budget : ℚ) :
    quadraticOnlyNative15 a budget =
      decide (∀ u v : Slot, budget + 1 ≤
        ∑ p : Net.Pair, 2 * (keep a p : ℚ) * low (Net.mode p) (Net.mask p u) (Net.mask p v)) := by
  apply Bool.eq_iff_iff.mpr
  unfold quadraticOnlyNative15
  rw [decide_eq_true_eq, Lower.Classification.NativeBridge.checkSymInt2_iff]
  have hgrid : (0 : ℚ) < grid := by norm_num [grid]
  refine forall₂_congr fun u v => ?_
  rw [← quadEntries15_foldl_eq a u v, le_div_iff₀ hgrid, Int.ceil_le]

def costStatus (a : Array (Array ℤ)) (budget : ℚ) : Bool :=
  decide ((∀ p, 0 ≤ keep a p) ∧ ∀ u v : Slot, budget + 1 ≤ ∑ p : Net.Pair,
    2 * (keep a p : ℚ) * low (Net.mode p) (Net.mask p u) (Net.mask p v))

@[no_expose] def costStatusNative (a : Array (Array ℤ)) (budget : ℚ) : Bool :=
  positivityNative15 a && quadraticOnlyNative15 a budget

@[csimp] theorem costStatus_eq_native : costStatus = costStatusNative := by
  funext a budget
  apply Bool.eq_iff_iff.mpr
  unfold costStatus costStatusNative
  rw [Bool.and_eq_true, positivityNative15_eq, quadraticOnlyNative15_eq]
  simp [decide_eq_true_eq]

private theorem costStatus_sound (a : Array (Array ℤ)) (budget : ℚ) (ok : costStatus a budget = true) :
    (∀ p, 0 ≤ keep a p) ∧ ∀ u v : Slot, budget + 1 ≤ ∑ p : Net.Pair,
      2 * (keep a p : ℚ) * low (Net.mode p) (Net.mask p u) (Net.mask p v) := by
  unfold costStatus at ok
  exact of_decide_eq_true ok

def checked (i : Id) : Bool :=
  let g := DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i
  let t := table g
  let w := prices i
  let a := terminal t w
  decide (0≤DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i ∧ DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i<208 ∧ (triples g).length=27 ∧ ∀ j,row (t.get j)∈centers g) &&
  (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 53 (cert t w a) && costStatus a (limit w))

@[no_expose] def checkedFast (i : Id) : Bool :=
  let g := DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i
  let ts := triplesFast g
  if !(decide (0 ≤ DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i ∧ DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i < 208 ∧ ts.length = 27)) then false
  else
    let arr := ts.toArray
    let t : Table := Vector.ofFn (fun j => arr.getD j.val (0, 0, 0))
    let w := pricesFast i
    let inp := input t w
    let a := (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runLocal (n:=68) 53 pivots inp).getD #[]
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal (n:=68) 53 { boundary := 15, pivots := pivots, input := inp, output := responseOutput a } &&
      costStatus a (limitFast w)

@[csimp] theorem checked_eq_fast : checked = checkedFast := by
  funext i
  unfold checked checkedFast table terminal cert
  dsimp only
  have hts : triples (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i) = triplesFast (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i) :=
    congrFun triples_eq_fast (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i)
  have hpr : prices i = pricesFast i := congrFun prices_eq_fast i
  have hlim : limit (pricesFast i) = limitFast (pricesFast i) := congrFun limit_eq_fast (pricesFast i)
  rw [hts, hpr, hlim]
  set ts := triplesFast (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i)
  by_cases hpre : 0 ≤ DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i ∧ DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i < 208 ∧ ts.length = 27
  · have hall : ∀ j : Fin 27,
        row ((Vector.ofFn fun j : Fin 27 => ts.toArray.getD j.val (0, 0, 0)).get j) ∈
          centers (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i) := by
      intro j
      have hget : (Vector.ofFn fun j : Fin 27 => ts.toArray.getD j.val (0, 0, 0)).get j =
          ts.toArray.getD j.val (0, 0, 0) := by
        change (Vector.ofFn fun j : Fin 27 => ts.toArray.getD j.val (0, 0, 0))[j.val] = _
        exact Vector.getElem_ofFn j.isLt
      rw [hget]
      have hj : j.val < ts.toArray.size := by simp [hpre.2.2]
      have hmem : ts.toArray.getD j.val (0, 0, 0) ∈ ts := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
        exact Array.getElem_mem_toList hj
      exact triplesFast_mem_centers (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i) _ hmem
    have h1 : decide (0 ≤ DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i ∧ DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i < 208 ∧ ts.length = 27 ∧
        ∀ j : Fin 27, row ((Vector.ofFn fun j : Fin 27 => ts.toArray.getD j.val (0, 0, 0)).get j) ∈
          centers (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i)) = true :=
      decide_eq_true ⟨hpre.1, hpre.2.1, hpre.2.2, hall⟩
    have h2 : decide (0 ≤ DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i ∧ DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i < 208 ∧ ts.length = 27) = true :=
      decide_eq_true hpre
    simp only [h1, h2, Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and,
      DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runCached_eq, DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runLocal_eq]
  · have h1 : decide (0 ≤ DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i ∧ DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i < 208 ∧ ts.length = 27 ∧
        ∀ j : Fin 27, row ((Vector.ofFn fun j : Fin 27 => ts.toArray.getD j.val (0, 0, 0)).get j) ∈
          centers (DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord i)) = false :=
      decide_eq_false (fun h => hpre ⟨h.1, h.2.1, h.2.2.1⟩)
    have h2 : decide (0 ≤ DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i ∧ DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i < 208 ∧ ts.length = 27) = false :=
      decide_eq_false hpre
    simp only [h1, h2, Bool.not_false, ite_true, Bool.false_and]

private def place {g : Run→ℕ} {r : ℝ} (B : ChargePlacement g r) (w : Fin 27→Point) (k : Net.Node) :=
  if h : k.val<15 then B.anchor ⟨k.val,h⟩ else if h' : k.val<41 then B.center ⟨k.val-15,by omega⟩
  else w ⟨k.val-41,by omega⟩

theorem physical {g : Run→ℕ} {r : ℝ} (B : ChargePlacement g r) (t : Table)
    (orig : ∀ j,row (t.get j)∈centers g) :
    ∃ z : Net.Node→Point,(∀ j,z (Net.anchor j)=B.anchor j) ∧ (∀ j,z (Net.site j)=B.center j) ∧
      ∀ e,sqDist (z (edge t e).1) (z (edge t e).2)≤r^2 := by
  have each (j : Fin 27) := B.face (row (t.get j)) (orig j)
  choose p cost using each
  let z := place B p
  have qa (i) : z (Net.anchor i)=B.anchor i := by simp [z,place,Net.anchor,i.isLt]
  have cen (i : Fin 26) : z (Net.site i)=B.center i := by
    have lo : ¬15+i.val<15 := by omega
    have hi : 15+i.val<41 := by omega
    simp [z,place,Net.site,lo,hi]
  have wit (i : Fin 27) : z (Net.witness i)=p i := by
    have lo : ¬41+i.val<15 := by omega
    have hi : ¬41+i.val<41 := by omega
    simp [z,place,Net.witness,lo,hi]
  have rods (e : Net.E) : sqDist (z (edge t e).1) (z (edge t e).2)≤r^2 := by
    by_cases h : e.val<81
    · simp only [edge,dite_eq_left h,cen,wit]
      apply cost
      split_ifs <;> simp [row]
    · simp only [edge,dite_eq_right h,cen,qa]
      split_ifs
      · exact (B.seam _).1
      · exact (B.seam _).2
  exact ⟨z,qa,cen,rods⟩

/-- The positive rod network bound on a physically realized bridge, for an arbitrary
retained price vector and its checked 53-site elimination. -/
theorem network_budget {g : Run→ℕ} {r : ℝ} (B : ChargePlacement g r) (t : Table) (w : Weights)
    (a : Array (Array ℤ)) (orig : ∀ j,row (t.get j)∈centers g)
    (net : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 53 (cert t w a)=true) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) :
    (∑ p : Net.Pair,(keep a p:ℝ)*sqDist (B.anchor p.1) (B.anchor p.2))≤(limit w:ℝ) := by
  obtain ⟨z,qa,_,rods⟩ := physical B t orig
  rw [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal_eq] at net
  have cut := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.check_sound (cert t w a) net z z (fun _ _ => rfl)
  have bound : weightedEnergy Net.boundary (fun p => (keep a p:ℝ)) z≤weightedEnergy (edge t) (fun e => (money w e:ℝ)) z := by
    simpa only [cert,input,responseOutput,DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView_ofMatrix,Net.graph_cast,networkEnergy_edgeNetwork] using cut
  have pay : weightedEnergy (edge t) (fun e => (money w e:ℝ)) z≤(limit w:ℝ) := by
    unfold weightedEnergy limit
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_left ((rods e).trans (pow_le_pow_left₀ hr hu 2))
    unfold money;positivity
  have upper := bound.trans pay
  change (∑ p : Net.Pair,(keep a p:ℝ)*sqDist (z (Net.anchor p.1)) (z (Net.anchor p.2)))≤_ at upper
  simp only [qa] at upper
  exact upper

theorem exclude {g : Run→ℕ} {r : ℝ} (B : ChargePlacement g r) (id : Id) (same : g=DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord id)
    (ok : checked id=true) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : False := by
  subst g
  let g := DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.originalWord id
  let t := table g
  let w := prices id
  let a := terminal t w
  obtain ⟨src,yes⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨net,charge⟩ := Bool.and_eq_true_iff.mp yes
  have orig := (of_decide_eq_true src).2.2.2
  obtain ⟨pos,coeff⟩ := costStatus_sound a (limit w) charge
  obtain ⟨base,phase⟩ := Net.ordered_phases B.order
  have lo := Net.whole_circle (keep a) (limit w) pos (fun p hp => by simp [keep,hp]) coeff
    B.order.degree_one (fun i => ⟨B.order.nonnegative i,B.order.capped i⟩) B.anchor phase
  exact lo.not_ge (network_budget B t w a orig net hr hu)

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Plain
