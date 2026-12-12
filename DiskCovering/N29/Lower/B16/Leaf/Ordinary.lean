module

public import DiskCovering.N29.Lower.B16.Leaf.Energy

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee
open Geometry.Basic (length)
open scoped Classical Fin.NatCast
noncomputable section

@[no_expose] private def decodedPlainBlocks : Array (Array ℤ) :=
  plainBlocks.map (fun p => (Exact.Certificate.PackedData.decode p).getD #[])

def plainPrice (id : ℕ) (j : Leg 27) : ℕ := weights plainBlocks id 113 j

@[no_expose] def plainPriceFast (id : ℕ) (j : Leg 27) : ℕ :=
  ((decodedPlainBlocks.getD (id / 16) #[]).getD (113 * (id % 16) + j.val) 0).toNat

@[csimp] theorem plainPrice_eq_fast : plainPrice = plainPriceFast := by
  funext id j
  unfold plainPrice plainPriceFast weights decodedPlainBlocks
  rcases h : plainBlocks[id / 16]? with _ | p
  · have hlt : ¬(id / 16 < plainBlocks.size) := by
      intro hlt; rw [Array.getElem?_eq_getElem hlt] at h; cases h
    have hget : (plainBlocks.map (fun p => (Exact.Certificate.PackedData.decode p).getD #[])).getD (id / 16) #[] = #[] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simpa using Nat.le_of_not_lt hlt), Option.getD_none]
    simp [hget]
  · have hlt : id / 16 < plainBlocks.size := by
      by_contra hge
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
    have hget : (plainBlocks.map (fun p => (Exact.Certificate.PackedData.decode p).getD #[])).getD (id / 16) #[] = (Exact.Certificate.PackedData.decode p).getD #[] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, h]; rfl
    simp [hget]

private def rawTriples (g : Run→ℕ) : List (Triple 26) :=
  (List.finRange 11).flatMap fun j =>
    ((List.range (g j)).map fun k =>
      let u : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.Slot := ((startAt g j + k : ℕ) : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.Slot)
      (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (walk j), DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer u, DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (u + 1))) ++
    [(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (walk j), DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (walk (j + 1)),
      DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer ((startAt g j + g j : ℕ) : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.Slot))]

private theorem mem_centers_iff (g : Run→ℕ) (S : Finset DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Site) :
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

private def norm3 (t : Triple 26) : Option (Triple 26) :=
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

private def triplesList (g : Run→ℕ) : List (Triple 26) :=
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

def triples (g : Run→ℕ) : List (Triple 26) :=
  let F := centers g
  (List.finRange 26).flatMap fun a => (List.finRange 26).flatMap fun b =>
    if a<b then (List.finRange 26).filterMap fun c => if b<c ∧ row (a,b,c)∈F then some (a,b,c) else none
    else []

@[no_expose] def triplesFast (g : Run→ℕ) : List (Triple 26) :=
  let ts := triplesList g
  (List.finRange 26).flatMap fun a => (List.finRange 26).flatMap fun b =>
    if a < b then (List.finRange 26).filterMap fun c =>
      if b < c ∧ (a, b, c) ∈ ts then some (a, b, c) else none
    else []

@[csimp] theorem triples_eq_fast : triples = triplesFast := by
  funext g
  unfold triples triplesFast
  dsimp only
  congr 1; funext a
  congr 1; funext b
  by_cases hab : a < b
  · simp only [hab, ite_true]
    congr 1; funext c
    by_cases hbc : b < c
    · simp [hbc, mem_triplesList_iff g hab hbc]
    · simp [hbc]
  · simp [hab]

private theorem triplesFast_mem_centers (g : Run→ℕ) :
    ∀ t ∈ triplesFast g, row t ∈ centers g := by
  intro t ht
  unfold triplesFast at ht
  rw [List.mem_flatMap] at ht
  obtain ⟨a, _, ht⟩ := ht
  rw [List.mem_flatMap] at ht
  obtain ⟨b, _, ht⟩ := ht
  split_ifs at ht with hab
  · rw [List.mem_filterMap] at ht
    obtain ⟨c, _, hc⟩ := ht
    split_ifs at hc with hbc
    have heq := Option.some.inj hc
    subst t
    exact (mem_triplesList_iff g hab hbc.1).mp hbc.2
  · cases ht

def ordinaryNet (i : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.Id) : Network 26 27 where
  faces := let a := (triples (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.originalWord i)).toArray
           Vector.ofFn (fun j => a.getD j.val (0,0,0))
  owners := DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer
  price := plainPrice (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag i).toNat
def ordinaryCheck (i : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.Id) :=
  let N := ordinaryNet i
  decide (0≤DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag i ∧ (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag i).toNat<templates ∧ (triples (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.originalWord i)).length=27 ∧
    ∀ j,row (N.faces.get j)∈centers (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.originalWord i)) && checked N

@[no_expose] def ordinaryCheckFast (i : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.Id) : Bool :=
  let g := DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.originalWord i
  let ts := triplesFast g
  if !(decide (0 ≤ DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag i ∧ (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag i).toNat < templates ∧ ts.length = 27)) then false
  else
    let a := ts.toArray
    let N : Network 26 27 := {
      faces := Vector.ofFn (fun j => a.getD j.val (0, 0, 0))
      owners := DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer
      price := plainPrice (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag i).toNat
    }
    checked N

@[csimp] theorem ordinaryCheck_eq_fast : ordinaryCheck = ordinaryCheckFast := by
  funext i
  unfold ordinaryCheck ordinaryCheckFast ordinaryNet
  have hts : triples (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.originalWord i) = triplesFast (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.originalWord i) :=
    congrFun triples_eq_fast (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.originalWord i)
  rw [hts]
  dsimp only
  set ts := triplesFast (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.originalWord i)
  by_cases hpre : 0 ≤ DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag i ∧ (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag i).toNat < templates ∧ ts.length = 27
  · have hall : ∀ j : Fin 27,
        row ((Vector.ofFn fun j : Fin 27 => ts.toArray.getD j.val (0, 0, 0)).get j) ∈
          centers (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.originalWord i) := by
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
      exact triplesFast_mem_centers (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.originalWord i) _ hmem
    have h1 : decide (0 ≤ DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag i ∧ (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag i).toNat < templates ∧ ts.length = 27 ∧
        ∀ j : Fin 27, row ((Vector.ofFn fun j : Fin 27 => ts.toArray.getD j.val (0, 0, 0)).get j) ∈
          centers (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.originalWord i)) = true :=
      decide_eq_true ⟨hpre.1, hpre.2.1, hpre.2.2, hall⟩
    have h2 : decide (0 ≤ DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag i ∧ (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag i).toNat < templates ∧ ts.length = 27) = true :=
      decide_eq_true hpre
    rw [h1, h2, Bool.true_and, Bool.not_true, ite_eq_right Bool.false_ne_true]
  · have h1 : decide (0 ≤ DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag i ∧ (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag i).toNat < templates ∧ ts.length = 27 ∧
        ∀ j : Fin 27, row ((Vector.ofFn fun j : Fin 27 => ts.toArray.getD j.val (0, 0, 0)).get j) ∈
          centers (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.originalWord i)) = false :=
      decide_eq_false (fun h => hpre ⟨h.1, h.2.1, h.2.2.1⟩)
    have h2 : decide (0 ≤ DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag i ∧ (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.tag i).toNat < templates ∧ ts.length = 27) = false :=
      decide_eq_false hpre
    rw [h1, h2, Bool.false_and, Bool.not_false, ite_eq_left rfl]

theorem plain_exclude (i : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.Id) {r : ℝ} (R : ChargePlacement (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Census.originalWord i) r)
    (ok : ordinaryCheck i=true) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : False := by
  obtain ⟨src,test⟩ := Bool.and_eq_true_iff.mp ok
  have rows := (of_decide_eq_true src).2.2.2
  exact exclude (ordinaryNet i) test hr hu R.anchor R.angle R.order R.center
    (fun j => R.face _ (rows j)) R.seam
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee
