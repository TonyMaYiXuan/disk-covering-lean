module

public import DiskCovering.N29.Lower.Residual.Twelve.Quadratic
public import DiskCovering.N29.Lower.Residual.Twelve.BankData
meta import DiskCovering.N29.Lower.Residual.Twelve.Quadratic
meta import DiskCovering.N29.Lower.Residual.Twelve.BankData

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank
open DiskCovering.N29.Lower.Residual.Receiver (FaceTable edges offset shell weights)
open Bridge.Receiver.BridgeLeaf (rest)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 Fin.NatCast
open scoped Classical
noncomputable section

abbrev Id := Fin 2072
def indexData : Array ℤ := (Exact.Certificate.PackedData.decode sourceIndex).getD #[]
def number (i : Id) : ℕ := ((indexData.getD (3*i.val) 0)).toNat
def degree (i : Id) : ℤ := indexData.getD (3*i.val+1) (-99)
def template (i : Id) : ℤ := indexData.getD (3*i.val+2) (-99)
def word (i : Id) (j : Fin 9) : ℕ := (number i/18^(8-j.val))%18
def weightData (i : Id) : Array ℤ :=
  let id := (template i).toNat
  match weightBlocks[id/32]? with
  | some b => (Exact.Certificate.PackedData.decode b).getD #[]
  | none => #[]

private def decodedWeightBlocks : Array (Array ℤ) :=
  weightBlocks.map fun b => (Exact.Certificate.PackedData.decode b).getD #[]

@[no_expose] def weightDataFast (i : Id) : Array ℤ :=
  decodedWeightBlocks.getD ((template i).toNat / 32) #[]

@[csimp] theorem weightData_eq_fast : weightData = weightDataFast := by
  funext i
  unfold weightData weightDataFast decodedWeightBlocks
  dsimp only
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases weightBlocks[(template i).toNat / 32]? <;> rfl

def rowWeight (i : Id) : WeightRow :=
  let raw := weightData i
  let offset := ((template i).toNat%32)*151
  Vector.ofFn (fun e => (raw.getD (offset+e.val) 0).toNat)

abbrev Triple := Fin 29 × Fin 29 × Fin 29

/-- Lexicographic triples in exactly the order of the upper triangle of
the original 29-site triple index. This fixes the 117 face columns. -/
def sorted (g : Fin 9→ℕ) : List Triple :=
  let F := sourceGraph g
  (List.finRange 29).flatMap fun a => (List.finRange 29).flatMap fun b =>
    if a<b then (List.finRange 29).filterMap (fun c => if b<c ∧ ({a,b,c}:Finset (Fin 29))∈F then some (a,b,c) else none)
    else []

private def tripleKey (t : Triple) : ℕ := 841 * t.1.val + 29 * t.2.1.val + t.2.2.val

private theorem tripleKey_inj {p q : Triple} (h : tripleKey p = tripleKey q) : p = q := by
  rcases p with ⟨a1, b1, c1⟩
  rcases q with ⟨a2, b2, c2⟩
  simp only [tripleKey] at h
  have := a1.isLt; have := b1.isLt; have := c1.isLt
  have := a2.isLt; have := b2.isLt; have := c2.isLt
  have ha : a1.val = a2.val := by omega
  have hb : b1.val = b2.val := by omega
  have hc : c1.val = c2.val := by omega
  exact Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext hb) (Fin.ext hc))

private def sort3 (x y z : Fin 29) : Triple :=
  let a := min x y
  let b := max x y
  (min a z, max a (min b z), max b z)

private theorem sort3_le (x y z : Fin 29) :
    (sort3 x y z).1 ≤ (sort3 x y z).2.1 ∧ (sort3 x y z).2.1 ≤ (sort3 x y z).2.2 := by
  unfold sort3
  constructor
  · exact le_trans (min_le_left _ _) (le_max_left _ _)
  · exact max_le (le_trans (min_le_max) (le_max_left _ _)) (le_trans (min_le_left _ _) (le_max_left _ _))

private theorem sort3_set (x y z : Fin 29) :
    ({(sort3 x y z).1, (sort3 x y z).2.1, (sort3 x y z).2.2} : Finset (Fin 29)) = {x, y, z} := by
  unfold sort3
  dsimp only
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy]
    rcases le_total x z with hxz | hzx
    · rw [min_eq_left hxz]
      rcases le_total y z with hyz | hzy
      · rw [min_eq_left hyz, max_eq_right hxy, max_eq_right hyz]
      · rw [min_eq_right hzy, max_eq_right hxz, max_eq_left hzy]
        ext w; simp; tauto
    · rw [min_eq_right hzx, min_eq_right (le_trans hzx hxy), max_eq_left hzx, max_eq_left (le_trans hzx hxy)]
      ext w; simp; tauto
  · rw [min_eq_right hyx, max_eq_left hyx]
    rcases le_total y z with hyz | hzy
    · rw [min_eq_left hyz]
      rcases le_total x z with hxz | hzx
      · rw [min_eq_left hxz, max_eq_right hyx, max_eq_right hxz]
        ext w; simp; tauto
      · rw [min_eq_right hzx, max_eq_right hyz, max_eq_left hzx]
        ext w; simp; tauto
    · rw [min_eq_right hzy, min_eq_right (le_trans hzy hyx), max_eq_left hzy, max_eq_left (le_trans hzy hyx)]
      ext w; simp; tauto

private theorem triple_eq_of_set_eq {p q : Triple} (hp1 : p.1 < p.2.1) (hp2 : p.2.1 < p.2.2)
    (hq1 : q.1 ≤ q.2.1) (hq2 : q.2.1 ≤ q.2.2)
    (heq : ({p.1, p.2.1, p.2.2} : Finset (Fin 29)) = {q.1, q.2.1, q.2.2}) : p = q := by
  have h1 : p.1 ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin 29)) := heq ▸ by simp
  have h2 : p.2.1 ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin 29)) := heq ▸ by simp
  have h3 : p.2.2 ∈ ({q.1, q.2.1, q.2.2} : Finset (Fin 29)) := heq ▸ by simp
  have k1 : q.1 ∈ ({p.1, p.2.1, p.2.2} : Finset (Fin 29)) := heq.symm ▸ by simp
  have k2 : q.2.1 ∈ ({p.1, p.2.1, p.2.2} : Finset (Fin 29)) := heq.symm ▸ by simp
  have k3 : q.2.2 ∈ ({p.1, p.2.1, p.2.2} : Finset (Fin 29)) := heq.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1 h2 h3 k1 k2 k3
  have : p.1.val < p.2.1.val := hp1
  have : p.2.1.val < p.2.2.val := hp2
  have : q.1.val ≤ q.2.1.val := hq1
  have : q.2.1.val ≤ q.2.2.val := hq2
  rcases p with ⟨a1, b1, c1⟩
  rcases q with ⟨a2, b2, c2⟩
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private def coreTriples : List Triple :=
  (List.finRange 29).flatMap fun a => (List.finRange 29).flatMap fun b =>
    if a < b then (List.finRange 29).filterMap fun c =>
      if b < c ∧ ({a, b, c} : Finset (Fin 29)) ∈ DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.fixedCore then some (a, b, c) else none
    else []

private theorem coreTriples_mem (t : Triple) :
    t ∈ coreTriples ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ ({t.1, t.2.1, t.2.2} : Finset (Fin 29)) ∈ DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.fixedCore := by
  rcases t with ⟨a, b, c⟩
  simp only [coreTriples, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a', b', h⟩
    split_ifs at h with hab
    · obtain ⟨c', _, hc⟩ := List.mem_filterMap.mp h
      split_ifs at hc with hbc
      cases hc; exact ⟨hab, hbc.1, hbc.2⟩
    · cases h
  · rintro ⟨hab, hbc, hmem⟩
    refine ⟨a, b, ?_⟩
    rw [ite_eq_left hab]
    exact List.mem_filterMap.mpr ⟨c, List.mem_finRange c, by rw [ite_eq_left ⟨hbc, hmem⟩]⟩

private def dedupSorted : List Triple → List Triple
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x = y then dedupSorted (y :: rest) else x :: dedupSorted (y :: rest)

private theorem dedupSorted_mem (l : List Triple) (t : Triple) :
    t ∈ dedupSorted l ↔ t ∈ l := by
  induction l with
  | nil => simp [dedupSorted]
  | cons x xs ih =>
    cases xs with
    | nil => simp [dedupSorted]
    | cons y rest =>
      unfold dedupSorted
      by_cases hxy : x = y
      · subst hxy; simp [ih]
      · simp [hxy, ih]

private theorem dedupSorted_pairwise (l : List Triple)
    (hl : l.Pairwise (fun p q => tripleKey p ≤ tripleKey q)) :
    (dedupSorted l).Pairwise (fun p q => tripleKey p < tripleKey q) := by
  induction l with
  | nil => simp [dedupSorted]
  | cons x xs ih =>
    cases xs with
    | nil => simp [dedupSorted]
    | cons y rest =>
      obtain ⟨hx, htail⟩ := List.pairwise_cons.mp hl
      unfold dedupSorted
      by_cases hxy : x = y
      · rw [ite_eq_left hxy]; exact ih htail
      · rw [ite_eq_right hxy]
        refine List.pairwise_cons.mpr ⟨?_, ih htail⟩
        intro z hz
        have hz' : z ∈ y :: rest := (dedupSorted_mem (y :: rest) z).mp hz
        have hle : tripleKey x ≤ tripleKey z := hx z hz'
        have hne : tripleKey x ≠ tripleKey z := by
          intro heq
          have hxz : x = z := tripleKey_inj heq
          subst hxz
          rcases List.mem_cons.mp hz' with rfl | hrest
          · exact hxy rfl
          · have h1 : tripleKey x ≤ tripleKey y := hx y (List.mem_cons_self ..)
            have h2 : tripleKey y ≤ tripleKey x := (List.pairwise_cons.mp htail).1 x hrest
            exact hxy (tripleKey_inj (Nat.le_antisymm h1 h2))
        omega

@[no_expose] def sortedFast (g : Fin 9 → ℕ) : List Triple :=
  let edges := (List.finRange 9).map fun j =>
    sort3 (DiskCovering.N29.Lower.Residual.Receiver.shell j) (DiskCovering.N29.Lower.Residual.Receiver.shell (j + 1)) (ownerSlot («prefix» g j + ↑(g j)))
  let sides := (List.finRange 9).flatMap fun j =>
    ((List.finRange 17).filter fun t => decide (t.val < g j)).map fun t =>
      sort3 (DiskCovering.N29.Lower.Residual.Receiver.shell j) (ownerSlot («prefix» g j + t)) (ownerSlot («prefix» g j + t + 1))
  let raw := (coreTriples ++ edges ++ sides).filter fun t => decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)
  dedupSorted (raw.mergeSort (fun p q => decide (tripleKey p ≤ tripleKey q)))

private theorem sorted_mem (g : Fin 9 → ℕ) (t : Triple) :
    t ∈ sorted g ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ ({t.1, t.2.1, t.2.2} : Finset (Fin 29)) ∈ sourceGraph g := by
  rcases t with ⟨a, b, c⟩
  simp only [sorted, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a', b', h⟩
    split_ifs at h with hab
    · obtain ⟨c', _, hc⟩ := List.mem_filterMap.mp h
      split_ifs at hc with hbc
      cases hc; exact ⟨hab, hbc.1, hbc.2⟩
    · cases h
  · rintro ⟨hab, hbc, hmem⟩
    refine ⟨a, b, ?_⟩
    rw [ite_eq_left hab]
    exact List.mem_filterMap.mpr ⟨c, List.mem_finRange c, by rw [ite_eq_left ⟨hbc, hmem⟩]⟩

private theorem sortedFast_mem (g : Fin 9 → ℕ) (t : Triple) :
    t ∈ sortedFast g ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ ({t.1, t.2.1, t.2.2} : Finset (Fin 29)) ∈ sourceGraph g := by
  unfold sortedFast
  rw [dedupSorted_mem, List.mem_mergeSort, List.mem_filter]
  simp only [decide_eq_true_eq, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    List.mem_finRange, true_and, sourceGraph, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_univ, Finset.mem_filter]
  constructor
  · rintro ⟨(hcore | ⟨j, rfl⟩) | ⟨j, u, hu, rfl⟩, h1, h2⟩
    · exact ⟨h1, h2, Or.inl ((coreTriples_mem t).mp hcore).2.2⟩
    · refine ⟨h1, h2, Or.inr (Or.inl ⟨j, ?_⟩)⟩
      exact (sort3_set _ _ _).symm
    · refine ⟨h1, h2, Or.inr (Or.inr ⟨j, u, hu, ?_⟩)⟩
      simpa only [centerSide, add_assoc] using (sort3_set _ _ _).symm
  · rintro ⟨h1, h2, hcore | ⟨j, hj⟩ | ⟨j, u, hu, hju⟩⟩
    · exact ⟨Or.inl (Or.inl ((coreTriples_mem t).mpr ⟨h1, h2, hcore⟩)), h1, h2⟩
    · refine ⟨Or.inl (Or.inr ⟨j, ?_⟩), h1, h2⟩
      let s := sort3 (DiskCovering.N29.Lower.Residual.Receiver.shell j) (DiskCovering.N29.Lower.Residual.Receiver.shell (j + 1)) (ownerSlot («prefix» g j + ↑(g j)))
      have hset : ({t.1, t.2.1, t.2.2} : Finset (Fin 29)) = {s.1, s.2.1, s.2.2} := by
        rw [sort3_set]; exact hj.symm
      exact (triple_eq_of_set_eq h1 h2 (sort3_le _ _ _).1 (sort3_le _ _ _).2 hset).symm
    · refine ⟨Or.inr ⟨j, u, hu, ?_⟩, h1, h2⟩
      let s := sort3 (DiskCovering.N29.Lower.Residual.Receiver.shell j) (ownerSlot («prefix» g j + u)) (ownerSlot («prefix» g j + u + 1))
      have hset : ({t.1, t.2.1, t.2.2} : Finset (Fin 29)) = {s.1, s.2.1, s.2.2} := by
        rw [sort3_set]; simpa only [centerSide, add_assoc] using hju.symm
      exact (triple_eq_of_set_eq h1 h2 (sort3_le _ _ _).1 (sort3_le _ _ _).2 hset).symm

private theorem sorted_pairwise (g : Fin 9 → ℕ) :
    (sorted g).Pairwise (fun p q => tripleKey p < tripleKey q) := by
  unfold sorted
  have hfin : (List.finRange 29).Pairwise (fun x y : Fin 29 => x.val < y.val) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [hij]
  refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
  · intro a _
    refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
    · intro b _
      by_cases hab : a < b
      · rw [ite_eq_left hab]
        refine List.pairwise_filterMap.mpr ?_
        refine hfin.imp ?_
        intro c1 c2 hlt x hx y hy
        split_ifs at hx; split_ifs at hy
        cases hx; cases hy; simp only [tripleKey]; omega
      · rw [ite_eq_right hab]; simp
    · refine hfin.imp ?_
      intro b1 b2 hlt x hx y hy
      split_ifs at hx with h1 <;> try cases hx
      split_ifs at hy with h2 <;> try cases hy
      obtain ⟨c1, _, hc1⟩ := List.mem_filterMap.mp hx
      obtain ⟨c2, _, hc2⟩ := List.mem_filterMap.mp hy
      split_ifs at hc1; split_ifs at hc2
      cases hc1; cases hc2
      simp only [tripleKey]
      have := c1.isLt; have := c2.isLt; omega
  · refine hfin.imp ?_
    intro a1 a2 hlt x hx y hy
    obtain ⟨b1, _, hb1⟩ := List.mem_flatMap.mp hx
    obtain ⟨b2, _, hb2⟩ := List.mem_flatMap.mp hy
    split_ifs at hb1 <;> try cases hb1
    split_ifs at hb2 <;> try cases hb2
    obtain ⟨c1, _, hc1⟩ := List.mem_filterMap.mp hb1
    obtain ⟨c2, _, hc2⟩ := List.mem_filterMap.mp hb2
    split_ifs at hc1; split_ifs at hc2
    cases hc1; cases hc2
    simp only [tripleKey]
    have := b1.isLt; have := b2.isLt; have := c1.isLt; have := c2.isLt; omega

private theorem pairwise_eq_of_mem_iff {l₁ l₂ : List Triple}
    (h1 : l₁.Pairwise (fun p q => tripleKey p < tripleKey q))
    (h2 : l₂.Pairwise (fun p q => tripleKey p < tripleKey q))
    (hmem : ∀ t, t ∈ l₁ ↔ t ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys => exact absurd ((hmem y).mpr (List.mem_cons_self ..)) (by simp)
  | cons x xs ih =>
    cases l₂ with
    | nil => exact absurd ((hmem x).mp (List.mem_cons_self ..)) (by simp)
    | cons y ys =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp h1
      obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h2
      have hxy : x = y := by
        rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_self ..)) with rfl | hxys
        · rfl
        · rcases List.mem_cons.mp ((hmem y).mpr (List.mem_cons_self ..)) with rfl | hyxs
          · rfl
          · have hlt1 : tripleKey y < tripleKey x := hy x hxys
            have hlt2 : tripleKey x < tripleKey y := hx y hyxs
            omega
      subst hxy
      congr 1
      apply ih hxs hys
      intro t
      constructor
      · intro ht
        rcases List.mem_cons.mp ((hmem t).mp (List.mem_cons_of_mem x ht)) with rfl | hty
        · exact absurd (hx t ht) (Nat.lt_irrefl _)
        · exact hty
      · intro ht
        rcases List.mem_cons.mp ((hmem t).mpr (List.mem_cons_of_mem x ht)) with rfl | htx
        · exact absurd (hy t ht) (Nat.lt_irrefl _)
        · exact htx

@[csimp] theorem sorted_eq_fast : sorted = sortedFast := by
  funext g
  refine pairwise_eq_of_mem_iff (sorted_pairwise g) ?_ (fun t => by rw [sorted_mem, sortedFast_mem])
  unfold sortedFast
  apply dedupSorted_pairwise
  have hms := List.pairwise_mergeSort (le := fun p q : Triple => decide (tripleKey p ≤ tripleKey q))
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    ((coreTriples ++
      (List.finRange 9).map (fun j => sort3 (DiskCovering.N29.Lower.Residual.Receiver.shell j) (DiskCovering.N29.Lower.Residual.Receiver.shell (j + 1)) (ownerSlot («prefix» g j + ↑(g j)))) ++
      (List.finRange 9).flatMap (fun j =>
        ((List.finRange 17).filter fun t => decide (t.val < g j)).map fun t =>
          sort3 (DiskCovering.N29.Lower.Residual.Receiver.shell j) (ownerSlot («prefix» g j + t)) (ownerSlot («prefix» g j + t + 1)))).filter
      fun t => decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2))
  exact hms.imp fun h => of_decide_eq_true h

def faceTable (g : Fin 9→ℕ) : FaceTable :=
  let x := (sorted g).toArray
  Vector.ofFn (fun j => x.getD j.val (0,0,0))

def sourceCheck (i : Id) : Bool :=
  let g := word i
  let t := faceTable g
  decide ((sorted g).length=39 ∧ ∀ j,verticesAt t j∈sourceGraph g)

@[no_expose] def sourceCheckFast (i : Id) : Bool :=
  decide ((sorted (word i)).length = 39)

private theorem vector_get_ofFn_apply {α : Type*} {n : ℕ} (f : Fin n → α) (j : Fin n) :
    (Vector.ofFn f).get j = f j := by
  simp only [Vector.get, Vector.ofFn, Array.getElem_ofFn]
  apply congrArg f
  exact Fin.ext rfl

private theorem verticesAt_eq (t : FaceTable) (j : Fin 39) :
    verticesAt t j = {(t.get j).1, (t.get j).2.1, (t.get j).2.2} := by
  ext x
  simp only [verticesAt, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
  simp only [faceVertex, eq_comm]
  rfl

private theorem array_getD_mem_of_lt {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.toArray.getD i d ∈ l := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

private theorem sourceCheck_aux (g : Fin 9 → ℕ) :
    ((sorted g).length = 39 ∧ ∀ j, verticesAt (faceTable g) j ∈ sourceGraph g) ↔
      (sorted g).length = 39 := by
  constructor
  · exact And.left
  · intro hlen
    refine ⟨hlen, fun j => ?_⟩
    have hj : j.val < (sorted g).length := by omega
    have hget : (faceTable g).get j = (sorted g).toArray.getD j.val (0, 0, 0) :=
      vector_get_ofFn_apply (fun k : Fin 39 => (sorted g).toArray.getD k.val (0, 0, 0)) j
    have hmem : (sorted g).toArray.getD j.val (0, 0, 0) ∈ sorted g :=
      array_getD_mem_of_lt (sorted g) j.val (0, 0, 0) hj
    rw [verticesAt_eq, hget]
    exact ((sorted_mem g _).mp hmem).2.2

@[csimp] theorem sourceCheck_eq_fast : sourceCheck = sourceCheckFast := by
  funext i
  apply Bool.eq_iff_iff.mpr
  unfold sourceCheck sourceCheckFast
  dsimp only
  rw [decide_eq_true_eq, decide_eq_true_eq]
  exact sourceCheck_aux (word i)
def checkOne (i : Id) : Bool :=
  decide (degree i=2 ∧ 0≤template i ∧ template i<1903) && sourceCheck i &&
    quadratic (faceTable (word i)) (rowWeight i)

def keyIndex (g : Fin 9→ℕ) : ℕ := ∑ j : Fin 9,g j*18^(8-j.val)
def lookup (g : Fin 9→ℕ) : Option Id := (List.finRange 2072).find? (fun i => number i=keyIndex g)

/-- Scope of the independent source inventory. These checks do not
evaluate the 1,988 quadratic Schur problems. -/
theorem inventory : indexData.size=6216 ∧ weightBlocks.size=60 ∧
    (Finset.univ.filter (fun i : Id => degree i=2)).card=1988 ∧
    (Finset.univ.filter (fun i : Id => degree i=3)).card=47 ∧
    (Finset.univ.filter (fun i : Id => degree i=4)).card=25 ∧
    (Finset.univ.filter (fun i : Id => degree i=(-2))).card=2 ∧
    (Finset.univ.filter (fun i : Id => degree i=(-1))).card=10 ∧
    ∀ i : Id,lookup (word i)=some i := by native_decide

/-- Binding both the selected input prices and the sorted 39 triples to
the independently generated first Schur example. -/
theorem first_inputs : word 0=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.sampleWord.get ∧ degree 0=2 ∧ template 0=0 ∧
    rowWeight 0=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.weights ∧ faceTable (word 0)=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.faceRows := by
  refine ⟨funext (by native_decide),?_⟩
  native_decide

/-- Every executable quadratic row uses one oriented or reflected
canonical disk. A successful gate is inconsistent with the actual
competitor; the other rows can be selected for timing independently. -/
theorem actual_row {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17} {g : Fin 9→ℕ}
    (K : CanonicalDisk D hb g) (cover : covers n d r) (hu : r≤(Root.cap:ℝ))
    {i : Id} (id : wordAt g K.symmetry=word i) : checkOne i=false := by
  cases h : checkOne i with
  | false => rfl
  | true =>
    obtain ⟨pre,ok⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨_,src⟩ := Bool.and_eq_true_iff.mp pre
    obtain ⟨_,faces⟩ := of_decide_eq_true src
    exact (canonical_exclude K (faceTable (word i)) (rowWeight i)
      (fun j => id.symm ▸ faces j) ok cover hu).elim

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank
