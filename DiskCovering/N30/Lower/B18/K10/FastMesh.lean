module

public import DiskCovering.N30.Lower.B18.K10.FareCache
public import DiskCovering.N30.Lower.B18.K10.Scalar.Domain

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastMesh
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle
open DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarGeometry
open DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget
open DiskCovering.N30.Lower.B18.K10.Grades.B18Actual.TenGradeExit
open DiskCovering.N30.Lower.B18.Planar.Mesh.B18Actual.RawMesh
open DiskCovering.N30.Lower.B17.FullStars.FullStarRates
open scoped BigOperators Classical

def interiorIdx : Interior → Fin 12
  | .inl i => ⟨i.val, by omega⟩
  | .inr false => ⟨10, by decide⟩
  | .inr true => ⟨11, by decide⟩

def interiorOfIdx (j : Fin 12) : Interior :=
  if h : j.val < 10 then .inl ⟨j.val, h⟩
  else if j.val = 10 then .inr false
  else .inr true

theorem interiorOfIdx_idx (i : Interior) : interiorOfIdx (interiorIdx i) = i := by
  rcases i with i | b
  · simp [interiorIdx, interiorOfIdx, i.isLt]
  · cases b <;> decide

theorem interiorIdx_ofIdx (j : Fin 12) : interiorIdx (interiorOfIdx j) = j := by
  fin_cases j <;> rfl

def degTable (S : Finset Tile) : Array Nat :=
  Array.ofFn (fun j : Fin 12 => degree S (interiorOfIdx j))

def degOf (dt : Array Nat) (i : Interior) : Nat :=
  dt.getD (interiorIdx i).val 0

theorem degOf_eq (S : Finset Tile) (i : Interior) :
    degOf (degTable S) i = degree S i := by
  unfold degOf degTable
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left (interiorIdx i).isLt,
    Option.getD_some, interiorOfIdx_idx]

theorem degTable_getD (S : Finset Tile) (j : Fin 12) :
    (degTable S).getD j.val 0 = degree S (interiorOfIdx j) := by
  have h := degOf_eq S (interiorOfIdx j)
  simpa only [degOf, interiorIdx_ofIdx] using h

def qTable (q : Interior → Price) : Array Price :=
  Array.ofFn (fun j : Fin 12 => q (interiorOfIdx j))

def qOf (qt : Array Price) (i : Interior) : Price :=
  qt.getD (interiorIdx i).val default

theorem qOf_eq (q : Interior → Price) (i : Interior) :
    qOf (qTable q) i = q i := by
  unfold qOf qTable
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left (interiorIdx i).isLt,
    Option.getD_some, interiorOfIdx_idx]

theorem qTable_getD (q : Interior → Price) (j : Fin 12) :
    (qTable q).getD j.val default = q (interiorOfIdx j) := by
  have h := qOf_eq q (interiorOfIdx j)
  simpa only [qOf, interiorIdx_ofIdx] using h

def qTableOfDeg (r : Rate) (dt : Array Nat) (ds : Option (Price × Price)) : Array Price :=
  Array.ofFn fun j : Fin 12 =>
    match interiorOfIdx j, ds with
    | .inr false, some p => p.1
    | .inr true, some p => p.2
    | i, _ => Stars.B18Actual.TenStarOwners.tariff r (Fin.ofNat 10 (dt.getD (interiorIdx i).val 0 - 4))

theorem qOf_qTableOfDeg (r : Rate) (S : Finset Tile) (ds : Option (Price × Price)) (i : Interior) :
    qOf (qTableOfDeg r (degTable S) ds) i = Stars.B18Actual.TenStarZero.fees r S ds i := by
  unfold qOf qTableOfDeg
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left (interiorIdx i).isLt,
    Option.getD_some, interiorOfIdx_idx]
  have hdeg : (degTable S).getD (interiorIdx i).val 0 = degree S i := degOf_eq S i
  rcases i with s | b
  · cases ds <;> simp [Stars.B18Actual.TenStarZero.fees, Stars.B18Actual.TenStarZero.key, hdeg]
  · cases b <;> cases ds <;> simp [Stars.B18Actual.TenStarZero.fees, Stars.B18Actual.TenStarZero.key, hdeg]

theorem qTableOfDeg_eq_qTable (r : Rate) (S : Finset Tile) (ds : Option (Price × Price)) :
    qTableOfDeg r (degTable S) ds = qTable (Stars.B18Actual.TenStarZero.fees r S ds) := by
  apply Array.ext
  · simp [qTableOfDeg, qTable]
  · intro i hi1 hi2
    have hi : i < 12 := by simpa [qTable] using hi2
    let j : Fin 12 := ⟨i, hi⟩
    have h1 : (qTableOfDeg r (degTable S) ds).getD j.val default =
        Stars.B18Actual.TenStarZero.fees r S ds (interiorOfIdx j) := by
      have h := qOf_qTableOfDeg r S ds (interiorOfIdx j)
      simpa only [qOf, interiorIdx_ofIdx] using h
    have h2 : (qTable (Stars.B18Actual.TenStarZero.fees r S ds)).getD j.val default =
        Stars.B18Actual.TenStarZero.fees r S ds (interiorOfIdx j) :=
      qTable_getD (Stars.B18Actual.TenStarZero.fees r S ds) j
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi1, Option.getD_some] at h1
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi2, Option.getD_some] at h2
    exact h1.trans h2.symm

def validFast (dt : Array Nat) (qt : Array Price) : Bool :=
  (List.finRange 12).all fun j =>
    active (dt.getD j.val 0) (qt.getD j.val default)

theorem validFast_eq (S : Finset Tile) (q : Interior → Price) :
    validFast (degTable S) (qTable q) = Stars.B18Actual.TenStarBudget.valid S q := by
  apply Bool.eq_iff_iff.mpr
  rw [validFast, List.all_eq_true, Stars.B18Actual.TenStarBudget.valid, decide_eq_true_eq]
  constructor
  · intro h i
    have hi := h (interiorIdx i) (List.mem_finRange _)
    have hd : (degTable S).getD (interiorIdx i).val 0 = degree S i := degOf_eq S i
    have hq : (qTable q).getD (interiorIdx i).val default = q i := qOf_eq q i
    simpa only [hd, hq] using hi
  · intro h j _
    rw [degTable_getD S j, qTable_getD q j]
    exact h (interiorOfIdx j)

theorem vertex_lt (s : Site) : vertex s < 64 := by
  rcases s with i | i | b
  · simp [vertex]; omega
  · simp [vertex]; omega
  · cases b <;> decide

theorem vertex_inj : Function.Injective vertex := by
  intro a b h
  rcases a with i | i | u <;> rcases b with j | j | v
  · simp only [vertex] at h; exact congrArg Sum.inl (Fin.ext (by omega))
  · simp only [vertex] at h; omega
  · cases v <;> simp only [vertex] at h <;> omega
  · simp only [vertex] at h; omega
  · simp only [vertex] at h; exact congrArg (fun x => Sum.inr (Sum.inl x)) (Fin.ext (by omega))
  · cases v <;> simp only [vertex] at h <;> omega
  · cases u <;> simp only [vertex] at h <;> omega
  · cases u <;> simp only [vertex] at h <;> omega
  · cases u <;> cases v <;> first | rfl | (simp [vertex] at h)

def edgeKey (a b : Site) : Nat :=
  let u := vertex a
  let v := vertex b
  min u v * 64 + max u v

theorem edgeKey_eq_iff (a b c d : Site) :
    edgeKey a b = edgeKey c d ↔ ({a, b} : Tile) = {c, d} := by
  have ha := vertex_lt a; have hb := vertex_lt b
  have hc := vertex_lt c; have hd := vertex_lt d
  constructor
  · intro h
    dsimp only [edgeKey] at h
    have hmin : min (vertex a) (vertex b) = min (vertex c) (vertex d) := by omega
    have hmax : max (vertex a) (vertex b) = max (vertex c) (vertex d) := by omega
    rcases le_total (vertex a) (vertex b) with hab | hba <;>
      rcases le_total (vertex c) (vertex d) with hcd | hdc
    · rw [min_eq_left hab, min_eq_left hcd] at hmin
      rw [max_eq_right hab, max_eq_right hcd] at hmax
      rw [vertex_inj hmin, vertex_inj hmax]
    · rw [min_eq_left hab, min_eq_right hdc] at hmin
      rw [max_eq_right hab, max_eq_left hdc] at hmax
      rw [vertex_inj hmin, vertex_inj hmax, Finset.pair_comm]
    · rw [min_eq_right hba, min_eq_left hcd] at hmin
      rw [max_eq_left hba, max_eq_right hcd] at hmax
      rw [vertex_inj hmin, vertex_inj hmax, Finset.pair_comm]
    · rw [min_eq_right hba, min_eq_right hdc] at hmin
      rw [max_eq_left hba, max_eq_left hdc] at hmax
      rw [vertex_inj hmin, vertex_inj hmax]
  · intro h
    have hca : a = c ∨ a = d := by
      have : a ∈ ({c, d} : Tile) := h ▸ Finset.mem_insert_self a {b}
      simpa using this
    have hcb : b = c ∨ b = d := by
      have : b ∈ ({c, d} : Tile) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simpa using this
    have hcc : c = a ∨ c = b := by
      have : c ∈ ({a, b} : Tile) := h.symm ▸ Finset.mem_insert_self c {d}
      simpa using this
    have hcd : d = a ∨ d = b := by
      have : d ∈ ({a, b} : Tile) := h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
      simpa using this
    rcases hca with rfl | rfl <;> rcases hcb with rfl | rfl
    · rcases hcd with rfl | rfl <;> rfl
    · rfl
    · simp only [edgeKey, min_comm, max_comm]
    · rcases hcc with rfl | rfl <;> rfl

theorem tiles_nodup (F : Finset Tile) : (TenFaceLists.tiles F).Nodup := by
  unfold TenFaceLists.tiles
  apply List.Nodup.map_on
  · intro ns1 h1 ns2 h2 heq
    obtain ⟨t1, _, rfl⟩ := Finset.mem_image.mp (by simpa only [rows, Finset.mem_sort] using h1)
    obtain ⟨t2, _, rfl⟩ := Finset.mem_image.mp (by simpa only [rows, Finset.mem_sort] using h2)
    have ht : t1 = t2 := by
      rw [← read t1, ← read t2]
      exact heq
    exact congrArg label ht
  · exact Finset.sort_nodup _ _

theorem sum_retained_eq {α : Type*} [AddCommMonoid α] (F : Finset Tile) (f : Tile → α) :
    ∑ t ∈ F, f t = ((TenFaceLists.tiles F).map f).sum := by
  conv_lhs => rw [← TenFaceLists.tiles_read F]
  exact List.sum_toFinset f (tiles_nodup F)

structure TileEntry where
  tile : Tile
  x0 : Site
  x1 : Site
  x2 : Site
  k : Nat
  e0 : Nat
  e1 : Nat
  e2 : Nat

def mkEntry (t : Tile) : TileEntry :=
  let lbl := label t
  let x0 := TenFaceMap.decode zero (lbl.getD 0 0)
  let x1 := TenFaceMap.decode zero (lbl.getD 1 0)
  let x2 := TenFaceMap.decode zero (lbl.getD 2 0)
  ⟨t, x0, x1, x2, Stars.B18Actual.TenStarGeometry.kind t, edgeKey x1 x2, edgeKey x0 x2, edgeKey x0 x1⟩

structure AdjEntry where
  te : TileEntry
  adj0 : List (Nat × Site)
  adj1 : List (Nat × Site)
  adj2 : List (Nat × Site)

def findAdj (entries : List TileEntry) (ec : Nat) : List (Nat × Site) :=
  entries.flatMap fun s =>
    (if ec == s.e0 then [(s.k, s.x0)] else []) ++
    (if ec == s.e1 then [(s.k, s.x1)] else []) ++
    (if ec == s.e2 then [(s.k, s.x2)] else [])

structure FastMesh where
  S : Finset Tile
  F : Finset Tile
  deg : Array Nat
  entries : List AdjEntry
  shapedOk : Bool

def buildMesh (S : Finset Tile) : FastMesh :=
  let F := retained S
  let ts := TenFaceLists.tiles F
  let ok := ts.all TenGrade.shaped
  let raw := ts.map mkEntry
  let adjs := raw.map fun te => ⟨te, findAdj raw te.e0, findAdj raw te.e1, findAdj raw te.e2⟩
  ⟨S, F, degTable S, adjs, ok⟩

theorem shaped_corners {t : Tile} (h : TenGrade.shaped t = true) :
    let e := mkEntry t
    e.x0 ≠ e.x1 ∧ e.x0 ≠ e.x2 ∧ e.x1 ≠ e.x2 ∧ t = {e.x0, e.x1, e.x2} := by
  exact of_decide_eq_true h

theorem erase_x0 {t : Tile} {x0 x1 x2 : Site} (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (ht : t = {x0, x1, x2}) :
    t.erase x0 = {x1, x2} := by
  rw [ht, Finset.erase_insert (by simp [h01, h02])]

theorem erase_x1 {t : Tile} {x0 x1 x2 : Site} (h01 : x0 ≠ x1) (h12 : x1 ≠ x2) (ht : t = {x0, x1, x2}) :
    t.erase x1 = {x0, x2} := by
  rw [ht, Finset.insert_comm x0 x1, Finset.erase_insert (by simp [h01.symm, h12])]

theorem erase_x2 {t : Tile} {x0 x1 x2 : Site} (h02 : x0 ≠ x2) (h12 : x1 ≠ x2) (ht : t = {x0, x1, x2}) :
    t.erase x2 = {x0, x1} := by
  rw [ht]; ext v
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hne rfl).elim
  · rintro (rfl | rfl)
    · exact ⟨h02, Or.inl rfl⟩
    · exact ⟨h12, Or.inr (Or.inl rfl)⟩

theorem sum_findAdj {entries : List TileEntry}
    (hsh : ∀ s ∈ entries, s.x0 ≠ s.x1 ∧ s.x0 ≠ s.x2 ∧ s.x1 ≠ s.x2 ∧
      s.tile = {s.x0, s.x1, s.x2} ∧ s.k = Stars.B18Actual.TenStarGeometry.kind s.tile ∧
      s.e0 = edgeKey s.x1 s.x2 ∧ s.e1 = edgeKey s.x0 s.x2 ∧ s.e2 = edgeKey s.x0 s.x1)
    (e : Tile) (ec : Nat) (hec : ∀ a b : Site, ec = edgeKey a b ↔ e = {a, b})
    (g : Nat → Site → Int) :
    ((findAdj entries ec).map (fun p => g p.1 p.2)).sum =
      (entries.map (fun s => ∑ u ∈ s.tile, if e = s.tile.erase u then g (Stars.B18Actual.TenStarGeometry.kind s.tile) u else 0)).sum := by
  induction entries with
  | nil => rfl
  | cons s ss ih =>
    have hs := hsh s (by simp)
    obtain ⟨h01, h02, h12, htile, hk, he0, he1, he2⟩ := hs
    have ih' := ih (fun x hx => hsh x (List.mem_cons_of_mem _ hx))
    simp only [findAdj, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih']
    congr 1
    have hsum : (∑ u ∈ s.tile, if e = s.tile.erase u then g (Stars.B18Actual.TenStarGeometry.kind s.tile) u else 0) =
        (if e = s.tile.erase s.x0 then g s.k s.x0 else 0) +
        (if e = s.tile.erase s.x1 then g s.k s.x1 else 0) +
        (if e = s.tile.erase s.x2 then g s.k s.x2 else 0) := by
      have h3 : ∀ f : Site → Int, (∑ u ∈ s.tile, f u) = f s.x0 + f s.x1 + f s.x2 := by
        intro f
        rw [htile, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
        ring
      rw [h3, ← hk]
    rw [hsum, erase_x0 h01 h02 htile, erase_x1 h01 h12 htile, erase_x2 h02 h12 htile]
    have c0 : (ec == s.e0) = decide (e = {s.x1, s.x2}) := by
      rw [he0]; apply Bool.eq_iff_iff.mpr; simp [hec]
    have c1 : (ec == s.e1) = decide (e = {s.x0, s.x2}) := by
      rw [he1]; apply Bool.eq_iff_iff.mpr; simp [hec]
    have c2 : (ec == s.e2) = decide (e = {s.x0, s.x1}) := by
      rw [he2]; apply Bool.eq_iff_iff.mpr; simp [hec]
    rw [c0, c1, c2]
    have hb : ∀ (b : Bool) (a : Nat × Site),
        ((if b = true then [a] else []).map (fun p => g p.1 p.2)).sum = if b = true then g a.1 a.2 else 0 := by
      intro b a; cases b <;> simp
    rw [hb, hb, hb]
    simp only [decide_eq_true_eq]

def transferFast (r : Rate) (kt : Nat) (adj : List (Nat × Site)) : Int :=
  adj.foldl (fun acc p => acc + sideFee r kt p.1) 0

private theorem foldl_add_eq {α : Type*} (f : α → Int) (ls : List α) (init : Int) :
    ls.foldl (fun acc x => acc + f x) init = init + (ls.map f).sum := by
  induction ls generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    ring

theorem transferFast_eq {F : Finset Tile} (hsh : (TenFaceLists.tiles F).all TenGrade.shaped = true)
    (r : Rate) (t : Tile) (u v x : Site) (he : t.erase x = {u, v}) :
    let raw := (TenFaceLists.tiles F).map mkEntry
    transferFast r (Stars.B18Actual.TenStarGeometry.kind t) (findAdj raw (edgeKey u v)) = transfer r F t x := by
  intro raw
  rw [transferFast, foldl_add_eq, zero_add]
  have hraw : ∀ s ∈ raw, s.x0 ≠ s.x1 ∧ s.x0 ≠ s.x2 ∧ s.x1 ≠ s.x2 ∧
      s.tile = {s.x0, s.x1, s.x2} ∧ s.k = Stars.B18Actual.TenStarGeometry.kind s.tile ∧
      s.e0 = edgeKey s.x1 s.x2 ∧ s.e1 = edgeKey s.x0 s.x2 ∧ s.e2 = edgeKey s.x0 s.x1 := by
    intro s hs
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hs
    have hst := shaped_corners (List.all_eq_true.mp hsh t' ht')
    exact ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2, rfl, rfl, rfl, rfl⟩
  have hec : ∀ a b : Site, edgeKey u v = edgeKey a b ↔ t.erase x = {a, b} := by
    intro a b; rw [he]; exact edgeKey_eq_iff u v a b
  have h1 := sum_findAdj hraw (t.erase x) (edgeKey u v) hec (fun ks _ => sideFee r (Stars.B18Actual.TenStarGeometry.kind t) ks)
  rw [h1]
  unfold transfer pairFee
  rw [sum_retained_eq F]
  dsimp only [raw]
  rw [List.map_map]
  rfl

def rawRoleFast (dt : Array Nat) : Site → Nat
  | .inl _ => 0
  | .inr (.inr false) => 10
  | .inr (.inr true) => 11
  | .inr (.inl s) => let d := dt.getD s.val 0; if 4 ≤ d ∧ d ≤ 12 then d - 3 else 20 + d

theorem rawRoleFast_eq (S : Finset Tile) (x : Site) :
    rawRoleFast (degTable S) x = rawRole S x := by
  rcases x with j | s | b
  · rfl
  · have hd : (degTable S).getD s.val 0 = degree S (.inl s) := degOf_eq S (.inl s)
    simp only [rawRoleFast, rawRole, hd]
  · cases b <;> rfl

private theorem mergeSort_pair_nat (a b : Nat) :
    ([a, b] : List Nat).mergeSort (· ≤ ·) = [min a b, max a b] := by
  have hperm : ([a, b].mergeSort (· ≤ ·)).Perm [a, b] := List.mergeSort_perm [a, b] _
  have hlen : ([a, b].mergeSort (· ≤ ·)).length = 2 := by simpa using hperm.length_eq
  have hp : ([a, b].mergeSort (· ≤ ·)).Pairwise (fun x y => decide (x ≤ y) = true) :=
    List.pairwise_mergeSort (le := (fun x y => decide (x ≤ y)))
      (fun x y z h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
      (fun x y => by cases Nat.le_total x y with | inl h => simp [h] | inr h => simp [h]) [a, b]
  cases h : [a, b].mergeSort (· ≤ ·) with
  | nil => simp [h] at hlen
  | cons x rest =>
    cases rest with
    | nil => simp [h] at hlen
    | cons y tail =>
      cases tail with
      | cons _ _ => simp [h] at hlen
      | nil =>
        rw [h] at hperm hp
        have hxy : x ≤ y := of_decide_eq_true ((List.pairwise_cons.mp hp).1 y (by simp))
        have h1 : x = a ∧ y = b ∨ x = b ∧ y = a := by
          have hmemx : x = a ∨ x = b := by simpa using hperm.subset (show x ∈ [x, y] by simp)
          have hmemy : y = a ∨ y = b := by simpa using hperm.subset (show y ∈ [x, y] by simp)
          have hmema : a = x ∨ a = y := by simpa using hperm.symm.subset (show a ∈ [a, b] by simp)
          have hmemb : b = x ∨ b = y := by simpa using hperm.symm.subset (show b ∈ [a, b] by simp)
          have hsum : x + y = a + b := by simpa using hperm.sum_eq
          omega
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [min_eq_left hxy, max_eq_right hxy]
        · simp [min_eq_right hxy, max_eq_left hxy]

theorem endpoint_pair (u v : Site) (hne : u ≠ v) (fn : Site → Nat) :
    endpoint ({u, v} : Tile) fn = [min (fn u) (fn v), max (fn u) (fn v)] := by
  have hv_card : ({u, v} : Tile).card = 2 := Finset.card_pair hne
  have hlbl_len : (label ({u, v} : Tile)).length = 2 := by
    simp only [label, Finset.length_sort, Finset.card_image_of_injective _ vertex_inj, hv_card]
  have hverts := TenFaceLists.vertices_read ({u, v} : Tile)
  have hlen : (TenFaceLists.vertices ({u, v} : Tile)).length = 2 := by
    simp [TenFaceLists.vertices, hlbl_len]
  cases hvs : TenFaceLists.vertices ({u, v} : Tile) with
  | nil => simp [hvs] at hlen
  | cons a rest =>
    cases rest with
    | nil => simp [hvs] at hlen
    | cons b tail =>
      cases tail with
      | cons c _ => simp [hvs] at hlen
      | nil =>
        rw [hvs] at hverts
        have hmem_a : a = u ∨ a = v := by
          have : a ∈ ({u, v} : Tile) := hverts ▸ List.mem_toFinset.mpr (by simp)
          simpa using this
        have hmem_b : b = u ∨ b = v := by
          have : b ∈ ({u, v} : Tile) := hverts ▸ List.mem_toFinset.mpr (by simp)
          simpa using this
        have hmem_u : u = a ∨ u = b := by
          have : u ∈ [a, b].toFinset := hverts.symm ▸ Finset.mem_insert_self u {v}
          simpa using this
        have hmem_v : v = a ∨ v = b := by
          have : v ∈ [a, b].toFinset := hverts.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
          simpa using this
        have hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
          rcases hmem_a with rfl | rfl <;> rcases hmem_b with rfl | rfl
          · rcases hmem_v with h | h <;> exact (hne h.symm).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · rcases hmem_u with h | h <;> exact (hne h).elim
        unfold endpoint
        rw [hvs]
        rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb, List.map_cons, List.map_cons, List.map_nil]
          exact mergeSort_pair_nat (fn u) (fn v)
        · rw [ha, hb, List.map_cons, List.map_cons, List.map_nil, mergeSort_pair_nat, min_comm, max_comm]

def markExitFast (dt : Array Nat) (bank : Bank) (fine : Bool) (u v x : Site) (adj : List (Nat × Site)) : Int :=
  let grade := fun s => if fine then rawRoleFast dt s else rough (rawRoleFast dt s)
  let epFn := if fine then grade else Grades.B18Actual.TenGradeExit.kind
  let fu := epFn u
  let fv := epFn v
  let l := min fu fv
  let h := max fu fv
  let gx := grade x
  adj.foldl (fun acc p =>
    let gy := grade p.2
    let a := min gx gy
    let b := max gx gy
    let k := if fine then 1 + ((l * 64 + h) * 64 + a) * 64 + b else 1 + ((l * 3 + h) * 6 + a) * 6 + b
    let q := bank.getD k 0
    acc + (if gx < gy then q else if gy < gx then -q else 0)) 0

theorem markExitFast_eq {S : Finset Tile}
    (hsh : (TenFaceLists.tiles (retained S)).all TenGrade.shaped = true)
    (bank : Bank) (fine : Bool) (t : Tile) (u v x : Site) (huv : u ≠ v) (he : t.erase x = {u, v}) :
    let raw := (TenFaceLists.tiles (retained S)).map mkEntry
    markExitFast (degTable S) bank fine u v x (findAdj raw (edgeKey u v)) =
      TenGrade.mark (field S bank fine) (retained S) t x := by
  intro raw
  rw [markExitFast, foldl_add_eq, zero_add]
  have hraw : ∀ s ∈ raw, s.x0 ≠ s.x1 ∧ s.x0 ≠ s.x2 ∧ s.x1 ≠ s.x2 ∧
      s.tile = {s.x0, s.x1, s.x2} ∧ s.k = Stars.B18Actual.TenStarGeometry.kind s.tile ∧
      s.e0 = edgeKey s.x1 s.x2 ∧ s.e1 = edgeKey s.x0 s.x2 ∧ s.e2 = edgeKey s.x0 s.x1 := by
    intro s hs
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hs
    have hst := shaped_corners (List.all_eq_true.mp hsh t' ht')
    exact ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2, rfl, rfl, rfl, rfl⟩
  have hec : ∀ a b : Site, edgeKey u v = edgeKey a b ↔ t.erase x = {a, b} := by
    intro a b; rw [he]; exact edgeKey_eq_iff u v a b
  have hfn : (fun s => if fine then rawRoleFast (degTable S) s else rough (rawRoleFast (degTable S) s)) =
      (fun s => if fine then rawRole S s else rough (rawRole S s)) := by
    funext s; simp only [rawRoleFast_eq]
  have hstep : ∀ y : Site,
      (let grade := fun s => if fine then rawRoleFast (degTable S) s else rough (rawRoleFast (degTable S) s)
       let epFn := if fine then grade else Grades.B18Actual.TenGradeExit.kind
       let l := min (epFn u) (epFn v)
       let h := max (epFn u) (epFn v)
       let gx := grade x
       let gy := grade y
       let a := min gx gy
       let b := max gx gy
       let k := if fine then 1 + ((l * 64 + h) * 64 + a) * 64 + b else 1 + ((l * 3 + h) * 6 + a) * 6 + b
       let q := bank.getD k 0
       if gx < gy then q else if gy < gx then -q else 0) =
      TenGrade.signed (field S bank fine) (t.erase x) x y := by
    intro y
    rw [he]
    dsimp only
    unfold TenGrade.signed field
    dsimp only
    rw [endpoint_pair u v huv]
    simp only [rawRoleFast_eq, List.getD_cons_zero, List.getD_cons_succ]
  have h1 := sum_findAdj hraw (t.erase x) (edgeKey u v) hec
    (fun _ y => TenGrade.signed (field S bank fine) (t.erase x) x y)
  have hmap : ((findAdj raw (edgeKey u v)).map fun p =>
      let grade := fun s => if fine then rawRoleFast (degTable S) s else rough (rawRoleFast (degTable S) s)
      let epFn := if fine then grade else Grades.B18Actual.TenGradeExit.kind
      let l := min (epFn u) (epFn v)
      let h := max (epFn u) (epFn v)
      let gx := grade x
      let gy := grade p.2
      let a := min gx gy
      let b := max gx gy
      let k := if fine then 1 + ((l * 64 + h) * 64 + a) * 64 + b else 1 + ((l * 3 + h) * 6 + a) * 6 + b
      let q := bank.getD k 0
      if gx < gy then q else if gy < gx then -q else 0) =
      (findAdj raw (edgeKey u v)).map (fun p => TenGrade.signed (field S bank fine) (t.erase x) x p.2) := by
    congr 1; funext p; exact hstep p.2
  rw [hmap, h1]
  unfold TenGrade.mark TenGrade.pair
  rw [sum_retained_eq (retained S)]
  dsimp only [raw]
  rw [List.map_map]
  rfl

def markGenFast (fld : TenGrade.Field) (e : Tile) (x : Site) (adj : List (Nat × Site)) : Int :=
  adj.foldl (fun acc p => acc + TenGrade.signed fld e x p.2) 0

theorem markGenFast_eq {F : Finset Tile} (hsh : (TenFaceLists.tiles F).all TenGrade.shaped = true)
    (fld : TenGrade.Field) (t : Tile) (u v x : Site) (he : t.erase x = {u, v}) :
    let raw := (TenFaceLists.tiles F).map mkEntry
    markGenFast fld {u, v} x (findAdj raw (edgeKey u v)) = TenGrade.mark fld F t x := by
  intro raw
  rw [markGenFast, foldl_add_eq, zero_add]
  have hraw : ∀ s ∈ raw, s.x0 ≠ s.x1 ∧ s.x0 ≠ s.x2 ∧ s.x1 ≠ s.x2 ∧
      s.tile = {s.x0, s.x1, s.x2} ∧ s.k = Stars.B18Actual.TenStarGeometry.kind s.tile ∧
      s.e0 = edgeKey s.x1 s.x2 ∧ s.e1 = edgeKey s.x0 s.x2 ∧ s.e2 = edgeKey s.x0 s.x1 := by
    intro s hs
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hs
    have hst := shaped_corners (List.all_eq_true.mp hsh t' ht')
    exact ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2, rfl, rfl, rfl, rfl⟩
  have hec : ∀ a b : Site, edgeKey u v = edgeKey a b ↔ t.erase x = {a, b} := by
    intro a b; rw [he]; exact edgeKey_eq_iff u v a b
  have h1 := sum_findAdj hraw (t.erase x) (edgeKey u v) hec (fun _ y => TenGrade.signed fld (t.erase x) x y)
  rw [← he, h1]
  unfold TenGrade.mark TenGrade.pair
  rw [sum_retained_eq F]
  dsimp only [raw]
  rw [List.map_map]
  rfl

def namedFast (v : Site) (qt : Array Price) : Price :=
  match v with
  | .inl _ => default
  | .inr i => qOf qt i

def angleFast (v : Site) (qt : Array Price) (flux : Int) : Int :=
  match v with
  | .inl _ => -flux
  | .inr i => (qOf qt i).angle

def checkOneKey (k : List Int) : Option Int :=
  match Stars.B18Actual.TenStarLocal.positions.get? k with
  | none => none
  | some i =>
    match Stars.B18Actual.TenStarLocal.numbers[i]? with
    | none => none
    | some p => if Stars.B18Actual.TenStarLocal.key p = k then some p.fare else none

def lookupKey6 (m a0 s0 a1 s1 a2 s2 : Int) : Option Int :=
  match checkOneKey [m, a0, s0, a1, s1, a2, s2] with
  | none => match checkOneKey [m, a0, s0, a2, s2, a1, s1] with
    | none => match checkOneKey [m, a1, s1, a0, s0, a2, s2] with
      | none => match checkOneKey [m, a1, s1, a2, s2, a0, s0] with
        | none => match checkOneKey [m, a2, s2, a0, s0, a1, s1] with
          | none => match checkOneKey [m, a2, s2, a1, s1, a0, s0] with
            | none => none
            | some v => some v
          | some v => some v
        | some v => some v
      | some v => some v
    | some v => some v
  | some v => some v

def priceEntryFast (r : Rate) (qt : Array Price) (ae : AdjEntry) : Option Int :=
  let te := ae.te
  let p0 := namedFast te.x0 qt
  let p1 := namedFast te.x1 qt
  let p2 := namedFast te.x2 qt
  let m : Int := 100000 - ((p0.polygon : Int) + (p1.polygon : Int) + (p2.polygon : Int))
  let a0 := angleFast te.x0 qt r.flux
  let a1 := angleFast te.x1 qt r.flux
  let a2 := angleFast te.x2 qt r.flux
  let s0 := (p0.square : Int) + transferFast r te.k ae.adj0
  let s1 := (p1.square : Int) + transferFast r te.k ae.adj1
  let s2 := (p2.square : Int) + transferFast r te.k ae.adj2
  lookupKey6 m a0 s0 a1 s1 a2 s2

private theorem checkOneKey_eq_proposal (r : Rate) (q : Interior → Price) (F : Finset Tile) (t : Tile)
    (x y z : Site) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hset : t = {x, y, z}) :
    checkOneKey (Stars.B18Actual.TenStarLocal.request r q F t x y z) =
      Stars.B18Actual.TenStarLocal.proposal r q F t (x, y, z) := by
  unfold checkOneKey Stars.B18Actual.TenStarLocal.proposal
  simp only [Bind.bind, Option.bind, Pure.pure]
  cases hpos : Stars.B18Actual.TenStarLocal.positions.get? (Stars.B18Actual.TenStarLocal.request r q F t x y z) with
  | none => rfl
  | some i =>
    dsimp only
    cases hnum : Stars.B18Actual.TenStarLocal.numbers[i]? with
    | none => rfl
    | some p =>
      dsimp only
      by_cases hk : Stars.B18Actual.TenStarLocal.key p = Stars.B18Actual.TenStarLocal.request r q F t x y z
      · simp [hxy, hxz, hyz, hset, hk]
      · simp [hxy, hxz, hyz, hset]

private theorem priceEntryFast_eq {F : Finset Tile}
    (hsh : (TenFaceLists.tiles F).all TenGrade.shaped = true)
    (r : Rate) (q : Interior → Price) (t : Tile) (ht : t ∈ TenFaceLists.tiles F) :
    let raw := (TenFaceLists.tiles F).map mkEntry
    let te := mkEntry t
    let ae : AdjEntry := ⟨te, findAdj raw te.e0, findAdj raw te.e1, findAdj raw te.e2⟩
    priceEntryFast r (qTable q) ae = Stars.B18Actual.TenStarLocal.price r q F t := by
  intro raw te ae
  have hst := shaped_corners (List.all_eq_true.mp hsh t ht)
  obtain ⟨h01, h02, h12, htile⟩ := hst
  have hcard : t.card = 3 := by
    rw [htile, Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  have hlen : (label t).length = 3 := by
    simp only [label, Finset.length_sort, Finset.card_image_of_injective _ vertex_inj, hcard]
  have hget (i : Nat) (hi : i < 3) : ((label t).map (TenFaceMap.decode zero)).getD i (own 0) =
      TenFaceMap.decode zero ((label t).getD i 0) := by
    have hi' : i < (label t).length := by omega
    rw [List.getD_eq_getElem _ _ (by simp [hi']), List.getElem_map, List.getD_eq_getElem _ _ hi']
  have hguess : Stars.B18Actual.TenStarLocal.guess t =
      [(te.x0, te.x1, te.x2), (te.x0, te.x2, te.x1), (te.x1, te.x0, te.x2),
       (te.x1, te.x2, te.x0), (te.x2, te.x0, te.x1), (te.x2, te.x1, te.x0)] := by
    unfold Stars.B18Actual.TenStarLocal.guess
    dsimp only
    rw [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide)]; rfl
  have hnamed : ∀ s : Site, namedFast s (qTable q) = named s q := by
    intro s; rcases s with _ | i <;> simp [namedFast, named, qOf_eq]
  have hangle : ∀ s : Site, angleFast s (qTable q) r.flux = angle s q r.flux := by
    intro s; rcases s with _ | i <;> simp [angleFast, angle, qOf_eq]
  have hmass : (100000 : Int) - (((named te.x0 q).polygon : Int) + ((named te.x1 q).polygon : Int) + ((named te.x2 q).polygon : Int)) =
      mass q t := by
    unfold mass
    conv_rhs => rw [htile]
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]; ring
  have htr0 : transferFast r te.k ae.adj0 = transfer r F t te.x0 :=
    transferFast_eq hsh r t te.x1 te.x2 te.x0 (erase_x0 h01 h02 htile)
  have htr1 : transferFast r te.k ae.adj1 = transfer r F t te.x1 :=
    transferFast_eq hsh r t te.x0 te.x2 te.x1 (erase_x1 h01 h12 htile)
  have htr2 : transferFast r te.k ae.adj2 = transfer r F t te.x2 :=
    transferFast_eq hsh r t te.x0 te.x1 te.x2 (erase_x2 h02 h12 htile)
  have hs0 : t = {te.x0, te.x1, te.x2} := htile
  have hs1 : t = {te.x0, te.x2, te.x1} := by rw [htile]; ext v; simp; tauto
  have hs2 : t = {te.x1, te.x0, te.x2} := by rw [htile]; ext v; simp; tauto
  have hs3 : t = {te.x1, te.x2, te.x0} := by rw [htile]; ext v; simp; tauto
  have hs4 : t = {te.x2, te.x0, te.x1} := by rw [htile]; ext v; simp; tauto
  have hs5 : t = {te.x2, te.x1, te.x0} := by rw [htile]; ext v; simp; tauto
  unfold Stars.B18Actual.TenStarLocal.price
  rw [hguess]
  unfold Stars.B18Actual.TenStarLocal.scan priceEntryFast lookupKey6
  dsimp only [ae] at htr0 htr1 htr2 ⊢
  simp only [hnamed, hangle, hmass, htr0, htr1, htr2]
  have hr0 : [mass q t, angle te.x0 q r.flux, ↑(named te.x0 q).square + transfer r F t te.x0,
      angle te.x1 q r.flux, ↑(named te.x1 q).square + transfer r F t te.x1,
      angle te.x2 q r.flux, ↑(named te.x2 q).square + transfer r F t te.x2] =
      Stars.B18Actual.TenStarLocal.request r q F t te.x0 te.x1 te.x2 := rfl
  have hr1 : [mass q t, angle te.x0 q r.flux, ↑(named te.x0 q).square + transfer r F t te.x0,
      angle te.x2 q r.flux, ↑(named te.x2 q).square + transfer r F t te.x2,
      angle te.x1 q r.flux, ↑(named te.x1 q).square + transfer r F t te.x1] =
      Stars.B18Actual.TenStarLocal.request r q F t te.x0 te.x2 te.x1 := rfl
  have hr2 : [mass q t, angle te.x1 q r.flux, ↑(named te.x1 q).square + transfer r F t te.x1,
      angle te.x0 q r.flux, ↑(named te.x0 q).square + transfer r F t te.x0,
      angle te.x2 q r.flux, ↑(named te.x2 q).square + transfer r F t te.x2] =
      Stars.B18Actual.TenStarLocal.request r q F t te.x1 te.x0 te.x2 := rfl
  have hr3 : [mass q t, angle te.x1 q r.flux, ↑(named te.x1 q).square + transfer r F t te.x1,
      angle te.x2 q r.flux, ↑(named te.x2 q).square + transfer r F t te.x2,
      angle te.x0 q r.flux, ↑(named te.x0 q).square + transfer r F t te.x0] =
      Stars.B18Actual.TenStarLocal.request r q F t te.x1 te.x2 te.x0 := rfl
  have hr4 : [mass q t, angle te.x2 q r.flux, ↑(named te.x2 q).square + transfer r F t te.x2,
      angle te.x0 q r.flux, ↑(named te.x0 q).square + transfer r F t te.x0,
      angle te.x1 q r.flux, ↑(named te.x1 q).square + transfer r F t te.x1] =
      Stars.B18Actual.TenStarLocal.request r q F t te.x2 te.x0 te.x1 := rfl
  have hr5 : [mass q t, angle te.x2 q r.flux, ↑(named te.x2 q).square + transfer r F t te.x2,
      angle te.x1 q r.flux, ↑(named te.x1 q).square + transfer r F t te.x1,
      angle te.x0 q r.flux, ↑(named te.x0 q).square + transfer r F t te.x0] =
      Stars.B18Actual.TenStarLocal.request r q F t te.x2 te.x1 te.x0 := rfl
  rw [hr0, hr1, hr2, hr3, hr4, hr5,
    checkOneKey_eq_proposal r q F t _ _ _ h01 h02 h12 hs0,
    checkOneKey_eq_proposal r q F t _ _ _ h02 h01 h12.symm hs1,
    checkOneKey_eq_proposal r q F t _ _ _ h01.symm h12 h02 hs2,
    checkOneKey_eq_proposal r q F t _ _ _ h12 h01.symm h02.symm hs3,
    checkOneKey_eq_proposal r q F t _ _ _ h02.symm h12.symm h01 hs4,
    checkOneKey_eq_proposal r q F t _ _ _ h12.symm h02.symm h01.symm hs5]
  rfl

def sumPricesFast (r : Rate) (qt : Array Price) : List AdjEntry → Int → Option Int
  | [], acc => some acc
  | ae :: rest, acc =>
    match priceEntryFast r qt ae with
    | none => none
    | some v => sumPricesFast r qt rest (acc + v)

private theorem sumPricesFast_spec (r : Rate) (qt : Array Price) (ls : List AdjEntry) (acc : Int) :
    match sumPricesFast r qt ls acc with
    | none => ls.all (fun ae => (priceEntryFast r qt ae).isSome) = false
    | some tot => ls.all (fun ae => (priceEntryFast r qt ae).isSome) = true ∧
        tot = acc + (ls.map fun ae => (priceEntryFast r qt ae).getD 0).sum := by
  induction ls generalizing acc with
  | nil => simp [sumPricesFast]
  | cons ae rest ih =>
    unfold sumPricesFast
    cases hp : priceEntryFast r qt ae with
    | none => simp [hp]
    | some v =>
      have hih := ih (acc + v)
      cases hs : sumPricesFast r qt rest (acc + v) with
      | none =>
        rw [hs] at hih
        simp only [hp, hs, List.all_cons, Option.isSome_some, Bool.true_and]
        exact hih
      | some tot =>
        rw [hs] at hih
        simp only [hp, hs, List.all_cons, Option.isSome_some, Bool.true_and,
          List.map_cons, List.sum_cons, Option.getD_some, hih.1, true_and]
        rw [hih.2]; ring

def requiredFast (r : Rate) (qt : Array Price) : ℚ :=
  Stars.B18Actual.TenStarZero.floor (r.flux + r.turn) +
    ((List.finRange 12).map fun j => Stars.B18Actual.TenStarZero.floor (qt.getD j.val default).angle).sum

private theorem sum_fin12_eq (f : Fin 12 → ℚ) :
    (∑ j : Fin 12, f j) = ((List.finRange 12).map f).sum :=
  Fin.sum_univ_def f

private theorem sum_interior_eq (f : Interior → ℚ) :
    (∑ i : Interior, f i) = ((List.finRange 12).map fun j => f (interiorOfIdx j)).sum := by
  let e : Fin 12 ≃ Interior := ⟨interiorOfIdx, interiorIdx, interiorIdx_ofIdx, interiorOfIdx_idx⟩
  rw [← Equiv.sum_comp e, sum_fin12_eq]
  rfl

theorem requiredFast_eq (r : Rate) (q : Interior → Price) :
    requiredFast r (qTable q) = Stars.B18Actual.TenStarZero.required r q := by
  unfold requiredFast Stars.B18Actual.TenStarZero.required
  apply congrArg (Stars.B18Actual.TenStarZero.floor (r.flux + r.turn) + ·)
  rw [sum_interior_eq (fun i => Stars.B18Actual.TenStarZero.floor (q i).angle)]
  exact congrArg List.sum (List.map_congr_left fun j _ => by rw [qTable_getD q j])

def starZeroFailsMesh (m : FastMesh) (C : Finset Tile) (w : Word) (r : Rate)
    (ds : Option (Price × Price)) (payments : B17.FullStars.FullStarPolygon.Key → ℚ) : Bool :=
  if !m.shapedOk then Stars.B18Actual.TenStarZero.fails C w r ds payments
  else
    let qt := qTableOfDeg r m.deg ds
    if !validFast m.deg qt then false
    else
      match sumPricesFast r qt m.entries 0 with
      | none => false
      | some tot =>
        let outer : ℚ := ((List.finRange 10).map fun i =>
          (w.width i : ℚ) * payments (Fin.ofNat 10 (m.deg.getD i.val 0 - 4))).sum
        decide ((tot : ℚ) / B17.FullStars.Faces.FullFaceGrid.den + outer < requiredFast r qt)

private theorem sum_int_map_rat {α : Type*} (f : α → Int) (ls : List α) :
    (((ls.map f).sum : Int) : ℚ) = (ls.map fun a => ((f a : Int) : ℚ)).sum := by
  induction ls with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem starZeroFailsMesh_eq (C : Finset Tile) (w : Word) (r : Rate)
    (ds : Option (Price × Price)) (payments : B17.FullStars.FullStarPolygon.Key → ℚ) :
    starZeroFailsMesh (buildMesh (region C w)) C w r ds payments =
      Stars.B18Actual.TenStarZero.fails C w r ds payments := by
  let S := region C w
  let F := retained S
  let q := Stars.B18Actual.TenStarZero.fees r S ds
  unfold starZeroFailsMesh
  dsimp only [buildMesh]
  by_cases hsh : (TenFaceLists.tiles F).all TenGrade.shaped = true
  · have hsh' : (TenFaceLists.tiles (retained (region C w))).all TenGrade.shaped = true := hsh
    simp only [hsh', Bool.not_true, Bool.false_eq_true, ↓reduceIte, qTableOfDeg_eq_qTable, validFast_eq]
    unfold Stars.B18Actual.TenStarZero.fails
    dsimp only
    cases hv : Stars.B18Actual.TenStarBudget.valid S q with
    | false =>
      change (if (!false) = true then false else _) = (false && _ && _)
      rfl
    | true =>
      change (if (!true) = true then false else _) = (true && _ && _)
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      let raw := (TenFaceLists.tiles F).map mkEntry
      let adjs := raw.map fun te => (⟨te, findAdj raw te.e0, findAdj raw te.e1, findAdj raw te.e2⟩ : AdjEntry)
      have hspec := sumPricesFast_spec r (qTable q) adjs 0
      have hall_eq : adjs.all (fun ae => (priceEntryFast r (qTable q) ae).isSome) =
          Stars.B18Actual.TenStarInner.covers r q F := by
        apply Bool.eq_iff_iff.mpr
        rw [List.all_eq_true, Stars.B18Actual.TenStarInner.covers, Finset.checkAll_eq_true]
        constructor
        · intro h t ht
          have hmem : t ∈ TenFaceLists.tiles F := List.mem_toFinset.mp ((TenFaceLists.tiles_read F).symm ▸ ht)
          have hae : ⟨mkEntry t, findAdj raw (mkEntry t).e0, findAdj raw (mkEntry t).e1, findAdj raw (mkEntry t).e2⟩ ∈ adjs :=
            List.mem_map.mpr ⟨mkEntry t, List.mem_map.mpr ⟨t, hmem, rfl⟩, rfl⟩
          have h1 := h _ hae
          rwa [priceEntryFast_eq hsh r q t hmem] at h1
        · intro h ae hae
          obtain ⟨te, hte, rfl⟩ := List.mem_map.mp hae
          obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp hte
          have ht : t ∈ F := (TenFaceLists.tiles_read F) ▸ List.mem_toFinset.mpr hmem
          rw [priceEntryFast_eq hsh r q t hmem]
          exact h t ht
      cases hs : sumPricesFast r (qTable q) adjs 0 with
      | none =>
        dsimp only
        rw [hs, hall_eq] at hspec
        dsimp only at hspec
        rw [hspec]; rfl
      | some tot =>
        dsimp only
        rw [hs, hall_eq] at hspec
        obtain ⟨hcov, htot⟩ := hspec
        rw [hcov, Bool.true_and, requiredFast_eq r q]
        have hup : (tot : ℚ) / B17.FullStars.Faces.FullFaceGrid.den =
            Stars.B18Actual.TenStarInner.upper r q F := by
          unfold Stars.B18Actual.TenStarInner.upper Stars.B18Actual.TenStarInner.fare
          apply congrArg (· / (B17.FullStars.Faces.FullFaceGrid.den : ℚ))
          rw [sum_retained_eq F, htot, zero_add]
          dsimp only [adjs, raw]
          simp only [List.map_map]
          rw [sum_int_map_rat]
          exact congrArg List.sum (List.map_congr_left fun t ht => by
            simpa only [Function.comp_def] using congrArg (fun o : Option Int => ((o.getD 0 : Int) : ℚ)) (priceEntryFast_eq hsh r q t ht))
        have hout : ((List.finRange 10).map fun i =>
            (w.width i : ℚ) * payments (Fin.ofNat 10 ((degTable S).getD i.val 0 - 4))).sum =
            ∑ i : Fin 10, (w.width i : ℚ) * payments (Stars.B18Actual.TenStarZero.key S (.inl i)) := by
          rw [Fin.sum_univ_def]
          exact congrArg List.sum (List.map_congr_left fun i _ => by
            have hd : (degTable S).getD i.val 0 = degree S (.inl i) := degOf_eq S (.inl i)
            rw [hd]; rfl)
        rw [hup, hout]
  · have hshf : (TenFaceLists.tiles F).all TenGrade.shaped = false := Bool.eq_false_iff.mpr hsh
    change (if (!((TenFaceLists.tiles F).all TenGrade.shaped)) = true then _ else _) = _
    rw [hshf]; rfl

def starOneFailsMesh (m : FastMesh) (C : Finset Tile) (w : Word) (e : Fin 18) (r : Rate)
    (ds : Option (Price × Price)) (o n c : B17.FullStars.FullStarPolygon.Key → ℚ) : Bool :=
  if !Stars.B18Actual.TenStarPorts.regular w e then false
  else if !m.shapedOk then Stars.B18Actual.TenStarOne.fails C w e r ds o n c
  else
    let qt := qTableOfDeg r m.deg ds
    if !validFast m.deg qt then false
    else
      match sumPricesFast r qt m.entries 0 with
      | none => false
      | some tot =>
        let k := fun j : Fin 10 => Fin.ofNat 10 (m.deg.getD j.val 0 - 4)
        let exp : ℚ := ∑ p : Stars.B18Actual.TenStarPorts.Slot w,
          Stars.B18Actual.TenStarCutBoundary.quote w e (o ∘ k) (n ∘ k) (c ∘ k) p
        decide ((tot : ℚ) / B17.FullStars.Faces.FullFaceGrid.den + exp < requiredFast r qt)

theorem starOneFailsMesh_eq (C : Finset Tile) (w : Word) (e : Fin 18) (r : Rate)
    (ds : Option (Price × Price)) (o n c : B17.FullStars.FullStarPolygon.Key → ℚ) :
    starOneFailsMesh (buildMesh (region C w)) C w e r ds o n c =
      Stars.B18Actual.TenStarOne.fails C w e r ds o n c := by
  let S := region C w
  let F := retained S
  let q := Stars.B18Actual.TenStarZero.fees r S ds
  unfold starOneFailsMesh Stars.B18Actual.TenStarOne.fails
  dsimp only [buildMesh]
  cases hreg : Stars.B18Actual.TenStarPorts.regular w e with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    by_cases hsh : (TenFaceLists.tiles F).all TenGrade.shaped = true
    · have hsh' : (TenFaceLists.tiles (retained (region C w))).all TenGrade.shaped = true := hsh
      simp only [hsh', Bool.not_true, Bool.false_eq_true, ↓reduceIte, qTableOfDeg_eq_qTable, validFast_eq]
      cases hv : Stars.B18Actual.TenStarBudget.valid S q with
      | false =>
        change (if (!false) = true then false else _) = (false && _ && _)
        rfl
      | true =>
        change (if (!true) = true then false else _) = (true && _ && _)
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        let raw := (TenFaceLists.tiles F).map mkEntry
        let adjs := raw.map fun te => (⟨te, findAdj raw te.e0, findAdj raw te.e1, findAdj raw te.e2⟩ : AdjEntry)
        have hspec := sumPricesFast_spec r (qTable q) adjs 0
        have hall_eq : adjs.all (fun ae => (priceEntryFast r (qTable q) ae).isSome) =
            Stars.B18Actual.TenStarInner.covers r q F := by
          apply Bool.eq_iff_iff.mpr
          rw [List.all_eq_true, Stars.B18Actual.TenStarInner.covers, Finset.checkAll_eq_true]
          constructor
          · intro h t ht
            have hmem : t ∈ TenFaceLists.tiles F := List.mem_toFinset.mp ((TenFaceLists.tiles_read F).symm ▸ ht)
            have hae : ⟨mkEntry t, findAdj raw (mkEntry t).e0, findAdj raw (mkEntry t).e1, findAdj raw (mkEntry t).e2⟩ ∈ adjs :=
              List.mem_map.mpr ⟨mkEntry t, List.mem_map.mpr ⟨t, hmem, rfl⟩, rfl⟩
            have h1 := h _ hae
            rwa [priceEntryFast_eq hsh r q t hmem] at h1
          · intro h ae hae
            obtain ⟨te, hte, rfl⟩ := List.mem_map.mp hae
            obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp hte
            have ht : t ∈ F := (TenFaceLists.tiles_read F) ▸ List.mem_toFinset.mpr hmem
            rw [priceEntryFast_eq hsh r q t hmem]
            exact h t ht
        cases hs : sumPricesFast r (qTable q) adjs 0 with
        | none =>
          dsimp only
          rw [hs, hall_eq] at hspec
          dsimp only at hspec
          rw [hspec]; rfl
        | some tot =>
          dsimp only
          rw [hs, hall_eq] at hspec
          obtain ⟨hcov, htot⟩ := hspec
          rw [hcov, Bool.true_and, requiredFast_eq r q]
          have hup : (tot : ℚ) / B17.FullStars.Faces.FullFaceGrid.den =
              Stars.B18Actual.TenStarInner.upper r q F := by
            unfold Stars.B18Actual.TenStarInner.upper Stars.B18Actual.TenStarInner.fare
            apply congrArg (· / (B17.FullStars.Faces.FullFaceGrid.den : ℚ))
            rw [sum_retained_eq F, htot, zero_add]
            dsimp only [adjs, raw]
            simp only [List.map_map]
            rw [sum_int_map_rat]
            exact congrArg List.sum (List.map_congr_left fun t ht => by
              simpa only [Function.comp_def] using congrArg (fun o : Option Int => ((o.getD 0 : Int) : ℚ)) (priceEntryFast_eq hsh r q t ht))
          have hkfn : (fun j : Fin 10 => Fin.ofNat 10 ((degTable S).getD j.val 0 - 4)) =
              (fun j : Fin 10 => Stars.B18Actual.TenStarZero.key S (.inl j)) := by
            funext j
            have hd : (degTable S).getD j.val 0 = degree S (.inl j) := degOf_eq S (.inl j)
            rw [hd]; rfl
          rw [hup, hkfn]; rfl
    · have hshf : (TenFaceLists.tiles (retained (region C w))).all TenGrade.shaped = false := Bool.eq_false_iff.mpr hsh
      simp only [hshf, Bool.not_false, ↓reduceIte]

def commonBlockedMesh (m : FastMesh) (c : TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring) : Bool :=
  let C := TenCanonical.center c
  let w := Fans.B18Actual.FanChart.word r
  match r.ear with
  | none => starZeroFailsMesh m C w bare none (B17.FullStars.FullStarSwitch.cost false)
  | some _ => starOneFailsMesh m C w (Fin.ofNat 18 (Fans.B18Actual.FanChart.origin r))
      oneEar none (B17.FullStars.FullStarSwitch.cost true) B17.FullStars.FullStarNeighbor.cost B17.FullStars.FullStarCut.cost

theorem commonBlockedMesh_eq (c : TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring) :
    commonBlockedMesh (buildMesh (region (TenCanonical.center c) (Fans.B18Actual.FanChart.word r))) c r =
      Scalar.B18Actual.TenScalarDomain.commonBlocked c r := by
  unfold commonBlockedMesh Scalar.B18Actual.TenScalarDomain.commonBlocked
  cases r.ear with
  | none => exact starZeroFailsMesh_eq ..
  | some _ => exact starOneFailsMesh_eq ..

def lookupFill (book : Book) (r : Weights) : ℚ × Book :=
  let k := TenFareCache.key r
  match book[k]? with
  | some s =>
    if s.recipe = k then (s.cost, book)
    else
      let c := fareFast r
      (c, book.insert k ⟨k, c, by change fareFast r = TenTriangle.fare (decode (TenFareCache.key r)); rw [fareFast_eq, decode_key]⟩)
  | none =>
    let c := fareFast r
    (c, book.insert k ⟨k, c, by change fareFast r = TenTriangle.fare (decode (TenFareCache.key r)); rw [fareFast_eq, decode_key]⟩)

theorem lookupFill_fst (book : Book) (r : Weights) :
    (lookupFill book r).1 = TenTriangle.fare r := by
  unfold lookupFill
  dsimp only
  split
  · rename_i s _
    split
    · rename_i h
      rw [s.exact_cost, h, decode_key]
    · exact fareFast_eq r
  · exact fareFast_eq r

def recipeExitFast (r : Rate) (dt : Array Nat) (qt : Array Price) (bank : Bank) (fine : Bool) (ae : AdjEntry) : Weights :=
  let te := ae.te
  let p0 := namedFast te.x0 qt
  let p1 := namedFast te.x1 qt
  let p2 := namedFast te.x2 qt
  let m : Int := 100000 - ((p0.polygon : Int) + (p1.polygon : Int) + (p2.polygon : Int))
  let a0 := angleFast te.x0 qt r.flux
  let a1 := angleFast te.x1 qt r.flux
  let a2 := angleFast te.x2 qt r.flux
  let e0 := (p0.square : Int) + transferFast r te.k ae.adj0 + markExitFast dt bank fine te.x1 te.x2 te.x0 ae.adj0
  let e1 := (p1.square : Int) + transferFast r te.k ae.adj1 + markExitFast dt bank fine te.x0 te.x2 te.x1 ae.adj1
  let e2 := (p2.square : Int) + transferFast r te.k ae.adj2 + markExitFast dt bank fine te.x0 te.x1 te.x2 ae.adj2
  ⟨m, fun i => match i.val with | 0 => a0 | 1 => a1 | _ => a2,
      fun i => match i.val with | 0 => e0 | 1 => e1 | _ => e2⟩

theorem recipeExitFast_eq {S : Finset Tile}
    (hsh : (TenFaceLists.tiles (retained S)).all TenGrade.shaped = true)
    (r : Rate) (q : Interior → Price) (bank : Bank) (fine : Bool) (t : Tile)
    (ht : t ∈ TenFaceLists.tiles (retained S)) :
    let raw := (TenFaceLists.tiles (retained S)).map mkEntry
    let te := mkEntry t
    let ae : AdjEntry := ⟨te, findAdj raw te.e0, findAdj raw te.e1, findAdj raw te.e2⟩
    recipeExitFast r (degTable S) (qTable q) bank fine ae =
      TenGrade.recipe r q (field S bank fine) (retained S) t := by
  intro raw te ae
  have hst := shaped_corners (List.all_eq_true.mp hsh t ht)
  obtain ⟨h01, h02, h12, htile⟩ := hst
  have hnamed : ∀ s : Site, namedFast s (qTable q) = named s q := by
    intro s; rcases s with _ | i <;> simp [namedFast, named, qOf_eq]
  have hangle : ∀ s : Site, angleFast s (qTable q) r.flux = angle s q r.flux := by
    intro s; rcases s with _ | i <;> simp [angleFast, angle, qOf_eq]
  have hmass : (100000 : Int) - (((named te.x0 q).polygon : Int) + ((named te.x1 q).polygon : Int) + ((named te.x2 q).polygon : Int)) =
      mass q t := by
    unfold mass; conv_rhs => rw [htile]
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]; ring
  have htr0 : transferFast r te.k ae.adj0 = transfer r (retained S) t te.x0 :=
    transferFast_eq hsh r t te.x1 te.x2 te.x0 (erase_x0 h01 h02 htile)
  have htr1 : transferFast r te.k ae.adj1 = transfer r (retained S) t te.x1 :=
    transferFast_eq hsh r t te.x0 te.x2 te.x1 (erase_x1 h01 h12 htile)
  have htr2 : transferFast r te.k ae.adj2 = transfer r (retained S) t te.x2 :=
    transferFast_eq hsh r t te.x0 te.x1 te.x2 (erase_x2 h02 h12 htile)
  have hmk0 : markExitFast (degTable S) bank fine te.x1 te.x2 te.x0 ae.adj0 =
      TenGrade.mark (field S bank fine) (retained S) t te.x0 :=
    markExitFast_eq hsh bank fine t te.x1 te.x2 te.x0 h12 (erase_x0 h01 h02 htile)
  have hmk1 : markExitFast (degTable S) bank fine te.x0 te.x2 te.x1 ae.adj1 =
      TenGrade.mark (field S bank fine) (retained S) t te.x1 :=
    markExitFast_eq hsh bank fine t te.x0 te.x2 te.x1 h02 (erase_x1 h01 h12 htile)
  have hmk2 : markExitFast (degTable S) bank fine te.x0 te.x1 te.x2 ae.adj2 =
      TenGrade.mark (field S bank fine) (retained S) t te.x2 :=
    markExitFast_eq hsh bank fine t te.x0 te.x1 te.x2 h01 (erase_x2 h02 h12 htile)
  unfold recipeExitFast TenGrade.recipe Stars.B18Actual.TenStarLocal.squareFee
  dsimp only [ae] at htr0 htr1 htr2 hmk0 hmk1 hmk2 ⊢
  simp only [hnamed, hangle, hmass, htr0, htr1, htr2, hmk0, hmk1, hmk2]
  congr 1
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl

def recipeGenFast (r : Rate) (qt : Array Price) (fld : TenGrade.Field) (ae : AdjEntry) : Weights :=
  let te := ae.te
  let p0 := namedFast te.x0 qt
  let p1 := namedFast te.x1 qt
  let p2 := namedFast te.x2 qt
  let m : Int := 100000 - ((p0.polygon : Int) + (p1.polygon : Int) + (p2.polygon : Int))
  let a0 := angleFast te.x0 qt r.flux
  let a1 := angleFast te.x1 qt r.flux
  let a2 := angleFast te.x2 qt r.flux
  let e0 := (p0.square : Int) + transferFast r te.k ae.adj0 + markGenFast fld {te.x1, te.x2} te.x0 ae.adj0
  let e1 := (p1.square : Int) + transferFast r te.k ae.adj1 + markGenFast fld {te.x0, te.x2} te.x1 ae.adj1
  let e2 := (p2.square : Int) + transferFast r te.k ae.adj2 + markGenFast fld {te.x0, te.x1} te.x2 ae.adj2
  ⟨m, fun i => match i.val with | 0 => a0 | 1 => a1 | _ => a2,
      fun i => match i.val with | 0 => e0 | 1 => e1 | _ => e2⟩

theorem recipeGenFast_eq {F : Finset Tile}
    (hsh : (TenFaceLists.tiles F).all TenGrade.shaped = true)
    (r : Rate) (q : Interior → Price) (fld : TenGrade.Field) (t : Tile)
    (ht : t ∈ TenFaceLists.tiles F) :
    let raw := (TenFaceLists.tiles F).map mkEntry
    let te := mkEntry t
    let ae : AdjEntry := ⟨te, findAdj raw te.e0, findAdj raw te.e1, findAdj raw te.e2⟩
    recipeGenFast r (qTable q) fld ae = TenGrade.recipe r q fld F t := by
  intro raw te ae
  have hst := shaped_corners (List.all_eq_true.mp hsh t ht)
  obtain ⟨h01, h02, h12, htile⟩ := hst
  have hnamed : ∀ s : Site, namedFast s (qTable q) = named s q := by
    intro s; rcases s with _ | i <;> simp [namedFast, named, qOf_eq]
  have hangle : ∀ s : Site, angleFast s (qTable q) r.flux = angle s q r.flux := by
    intro s; rcases s with _ | i <;> simp [angleFast, angle, qOf_eq]
  have hmass : (100000 : Int) - (((named te.x0 q).polygon : Int) + ((named te.x1 q).polygon : Int) + ((named te.x2 q).polygon : Int)) =
      mass q t := by
    unfold mass; conv_rhs => rw [htile]
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]; ring
  have htr0 : transferFast r te.k ae.adj0 = transfer r F t te.x0 :=
    transferFast_eq hsh r t te.x1 te.x2 te.x0 (erase_x0 h01 h02 htile)
  have htr1 : transferFast r te.k ae.adj1 = transfer r F t te.x1 :=
    transferFast_eq hsh r t te.x0 te.x2 te.x1 (erase_x1 h01 h12 htile)
  have htr2 : transferFast r te.k ae.adj2 = transfer r F t te.x2 :=
    transferFast_eq hsh r t te.x0 te.x1 te.x2 (erase_x2 h02 h12 htile)
  have hmk0 : markGenFast fld {te.x1, te.x2} te.x0 ae.adj0 = TenGrade.mark fld F t te.x0 :=
    markGenFast_eq hsh fld t te.x1 te.x2 te.x0 (erase_x0 h01 h02 htile)
  have hmk1 : markGenFast fld {te.x0, te.x2} te.x1 ae.adj1 = TenGrade.mark fld F t te.x1 :=
    markGenFast_eq hsh fld t te.x0 te.x2 te.x1 (erase_x1 h01 h12 htile)
  have hmk2 : markGenFast fld {te.x0, te.x1} te.x2 ae.adj2 = TenGrade.mark fld F t te.x2 :=
    markGenFast_eq hsh fld t te.x0 te.x1 te.x2 (erase_x2 h02 h12 htile)
  unfold recipeGenFast TenGrade.recipe Stars.B18Actual.TenStarLocal.squareFee
  dsimp only [ae] at htr0 htr1 htr2 hmk0 hmk1 hmk2 ⊢
  simp only [hnamed, hangle, hmass, htr0, htr1, htr2, hmk0, hmk1, hmk2]
  congr 1
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl

def sumFares (f : AdjEntry → Weights) : List AdjEntry → ℚ → Book → ℚ × Book
  | [], acc, b => (acc, b)
  | ae :: rest, acc, b =>
    let res := lookupFill b (f ae)
    sumFares f rest (acc + res.1) res.2

theorem sumFares_fst (f : AdjEntry → Weights) (ls : List AdjEntry) (acc : ℚ) (b : Book) :
    (sumFares f ls acc b).1 = acc + (ls.map fun ae => TenTriangle.fare (f ae)).sum := by
  induction ls generalizing acc b with
  | nil => simp [sumFares]
  | cons ae rest ih =>
    simp only [sumFares, List.map_cons, List.sum_cons]
    rw [ih, lookupFill_fst]
    ring

def quotesMesh (m : FastMesh) (qt : Array Price) (r : Rate) (bank : Bank) (fine : Bool) (b : Book) : ℚ × Book :=
  sumFares (recipeExitFast r m.deg qt bank fine) m.entries 0 b

theorem quotesMesh_eq {S : Finset Tile}
    (hsh : (TenFaceLists.tiles (retained S)).all TenGrade.shaped = true)
    (q : Interior → Price) (r : Rate) (bank : Bank) (fine : Bool) (b : Book) :
    (quotesMesh (buildMesh S) (qTable q) r bank fine b).1 =
      TenGrade.cap r q (field S bank fine) (retained S) := by
  unfold quotesMesh TenGrade.cap
  rw [sumFares_fst, zero_add, sum_retained_eq (retained S)]
  dsimp only [buildMesh]
  rw [List.map_map, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun t ht =>
    congrArg TenTriangle.fare (recipeExitFast_eq hsh r q bank fine t ht))

def capsMesh (m : FastMesh) (qt : Array Price) (r : Rate) (fld : TenGrade.Field) (b : Book) : ℚ × Book :=
  sumFares (recipeGenFast r qt fld) m.entries 0 b

theorem capsMesh_eq {S : Finset Tile}
    (hsh : (TenFaceLists.tiles (retained S)).all TenGrade.shaped = true)
    (q : Interior → Price) (r : Rate) (fld : TenGrade.Field) (b : Book) :
    (capsMesh (buildMesh S) (qTable q) r fld b).1 =
      TenGrade.cap r q fld (retained S) := by
  unfold capsMesh TenGrade.cap
  rw [sumFares_fst, zero_add, sum_retained_eq (retained S)]
  dsimp only [buildMesh]
  rw [List.map_map, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun t ht =>
    congrArg TenTriangle.fare (recipeGenFast_eq hsh r q fld t ht))

theorem shapedOk_eq (S : Finset Tile) :
    (buildMesh S).shapedOk = (retained S).checkAll TenGrade.shaped := by
  dsimp only [buildMesh]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, Finset.checkAll_eq_true]
  constructor
  · intro h t ht
    exact h t (List.mem_toFinset.mp ((TenFaceLists.tiles_read (retained S)).symm ▸ ht))
  · intro h t ht
    exact h t ((TenFaceLists.tiles_read (retained S)) ▸ List.mem_toFinset.mpr ht)

private theorem zeroMesh_ok (C : Finset Tile) (w : Word) (r : Rate) (ds : Option (Price × Price))
    (tariff : B17.FullStars.FullStarPolygon.Key → ℚ) (bank : Bank) (fine : Bool) (current : Book)
    (hshT : (buildMesh (region C w)).shapedOk = true)
    (hvT : validFast (buildMesh (region C w)).deg (qTableOfDeg r (buildMesh (region C w)).deg ds) = true) :
    let m := buildMesh (region C w)
    let qt := qTableOfDeg r m.deg ds
    let row := quotesMesh m qt r bank fine current
    let total : ℚ := ((List.finRange 10).map fun i =>
      (w.width i : ℚ) * tariff (Fin.ofNat 10 (m.deg.getD i.val 0 - 4))).sum
    decide (row.1 + total < requiredFast r qt) = Grades.B18Actual.TenGradeExit.zero C w r ds tariff bank fine := by
  let S := region C w
  let q := Stars.B18Actual.TenStarZero.fees r S ds
  have hqt : qTableOfDeg r (degTable S) ds = qTable q := qTableOfDeg_eq_qTable r S ds
  have hsh_raw : (TenFaceLists.tiles (retained S)).all TenGrade.shaped = true := hshT
  have hsh_fin : (retained S).checkAll TenGrade.shaped = true := by
    rw [← shapedOk_eq]; exact hshT
  have hvt : Stars.B18Actual.TenStarBudget.valid S q = true := by
    rw [← validFast_eq, ← hqt]; exact hvT
  have hcap : (quotesMesh (buildMesh S) (qTableOfDeg r (degTable S) ds) r bank fine current).1 =
      TenGrade.cap r q (field S bank fine) (retained S) := by
    rw [hqt]; exact quotesMesh_eq hsh_raw q r bank fine current
  have hout : ((List.finRange 10).map fun i =>
      (w.width i : ℚ) * tariff (Fin.ofNat 10 ((degTable S).getD i.val 0 - 4))).sum =
      ∑ i : Fin 10, (w.width i : ℚ) * tariff (Stars.B18Actual.TenStarZero.key S (.inl i)) := by
    rw [Fin.sum_univ_def]
    exact congrArg List.sum (List.map_congr_left fun i _ => by
      have hd : (degTable S).getD i.val 0 = degree S (.inl i) := degOf_eq S (.inl i)
      rw [hd]; rfl)
  have hreq : requiredFast r (qTableOfDeg r (degTable S) ds) = Stars.B18Actual.TenStarZero.required r q := by
    rw [hqt]; exact requiredFast_eq r q
  have hmdeg : (buildMesh S).deg = degTable S := rfl
  change decide ((quotesMesh (buildMesh S) (qTableOfDeg r (buildMesh S).deg ds) r bank fine current).1 +
    ((List.finRange 10).map fun i => (w.width i : ℚ) * tariff (Fin.ofNat 10 ((buildMesh S).deg.getD i.val 0 - 4))).sum <
    requiredFast r (qTableOfDeg r (buildMesh S).deg ds)) = _
  rw [hmdeg, hcap, hout, hreq]
  unfold Grades.B18Actual.TenGradeExit.zero
  dsimp only
  rw [hvt, hsh_fin]; rfl

def zeroMesh (C : Finset Tile) (w : Word) (m : FastMesh) (hm : m = buildMesh (region C w))
    (r : Rate) (ds : Option (Price × Price))
    (tariff : B17.FullStars.FullStarPolygon.Key → ℚ) (bank : Bank) (fine : Bool) :
    StateM Book (Computed (Grades.B18Actual.TenGradeExit.zero C w r ds tariff bank fine)) := do
  if hsh : m.shapedOk = false then
    return ⟨false, by
      subst hm
      have hf : (retained (region C w)).checkAll TenGrade.shaped = false := by
        rw [← shapedOk_eq]; exact hsh
      unfold Grades.B18Actual.TenGradeExit.zero
      dsimp only
      rw [hf]; simp only [Bool.and_false, Bool.false_and]⟩
  else
    have hshT : m.shapedOk = true := by cases h : m.shapedOk <;> simp_all
    let qt := qTableOfDeg r m.deg ds
    if hv : validFast m.deg qt = false then
      return ⟨false, by
        subst hm
        have hqt := qTableOfDeg_eq_qTable r (region C w) ds
        have hvf : Stars.B18Actual.TenStarBudget.valid (region C w) (Stars.B18Actual.TenStarZero.fees r (region C w) ds) = false := by
          rw [← validFast_eq, ← hqt]; exact hv
        unfold Grades.B18Actual.TenGradeExit.zero
        dsimp only
        rw [hvf]; simp only [Bool.false_and]⟩
    else
      have hvT : validFast m.deg qt = true := by cases h : validFast m.deg qt <;> simp_all
      let current ← get
      let row := quotesMesh m qt r bank fine current
      set row.2
      let total : ℚ := ((List.finRange 10).map fun i =>
        (w.width i : ℚ) * tariff (Fin.ofNat 10 (m.deg.getD i.val 0 - 4))).sum
      return ⟨decide (row.1 + total < requiredFast r qt), by
        subst hm
        exact zeroMesh_ok C w r ds tariff bank fine current hshT hvT⟩

def singleMesh (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) (m : FastMesh)
    (hm : m = buildMesh (region C (Fans.B18Actual.FanChart.word r))) :
    StateM Book (Computed (Single.B18Actual.TenSingleStar.blocked 2 5 C r)) := do
  if e : r.ear.isNone = false then
    return ⟨false, by simp [Single.B18Actual.TenSingleStar.blocked, e]⟩
  else
    have positive : r.ear.isNone = true := by cases h : r.ear.isNone <;> simp_all
    let w := Fans.B18Actual.FanChart.word r
    let fares := fun l v f => Single.B18Actual.TenSingleStar.prices l C w v f
    let byAngle := fun l v => any (fares l v) (fun f =>
      zeroMesh C w m hm (Stars.B18Actual.TenStarRates.rates l)
        (Single.B18Actual.TenSingleStar.fees l v)
        (Stars.B18Actual.TenStarOrdinaryRates.cost l)
        (Grades.B18Actual.TenGradeBanks.bank l f) f) [false, true]
    let byLayer := fun l => any (fun v => [false, true].any (fares l v)) (byAngle l) (Single.B18Actual.TenSingleStar.axis l)
    let result ← any (fun l => (Single.B18Actual.TenSingleStar.axis l).any (fun v => [false, true].any (fares l v)))
      byLayer Single.B18Actual.TenSingleStar.donors
    return ⟨result.val, by simpa [Single.B18Actual.TenSingleStar.blocked, positive, fares, w] using result.property⟩

end DiskCovering.N30.Lower.B18.K10.B18Actual.TenFastMesh
