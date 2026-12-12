module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarBareRates
meta import DiskCovering.N30.Lower.B17.FullStars.FullStarBareRates

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarFast
open DiskCovering.N30.Lower.B17.FullStars.FullStarRates
open DiskCovering.N30.Lower.B17.FullStars.FullStarModel
open DiskCovering.N30.Lower.B17.FullStars.FullStarSides
open DiskCovering.N30.Lower.B17.FullStars.FullStarTriangle
open DiskCovering.N30.Lower.B17.FullStars.FullStarZero
open DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph
open DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase (native)
open scoped BigOperators

structure TileData where
  tile : Tile
  x0 : Site
  x1 : Site
  x2 : Site
  uc0 : ℤ
  uc1 : ℤ
  uc2 : ℤ

structure ModelData where
  inner : Array ℕ
  tiles : List TileData

def allTriples13 : List (Fin 13 × Fin 13 × Fin 13) :=
  (List.finRange 13).flatMap fun a =>
    ((List.finRange 13).filter (a < ·)).flatMap fun b =>
      ((List.finRange 13).filter (b < ·)).map fun c => (a, b, c)

def tileList (m : Fin 1038) : List Tile :=
  let g := base m
  let inner := allTriples13.filterMap fun (a, b, c) =>
    let va := Unmarked.ZeroTaxOriginal.decode a
    let vb := Unmarked.ZeroTaxOriginal.decode b
    let vc := Unmarked.ZeroTaxOriginal.decode c
    if g.adj va vb && g.adj va vc && g.adj vb vc then
      some ({innerIndex va, innerIndex vb, innerIndex vc} : Tile)
    else none
  inner ++ (List.finRange 11).map cap

def mkTileData (ts : Finset Tile) (t : Tile) : TileData :=
  let xs := t.sort (· ≤ ·)
  let x0 := xs.getD 0 0
  let x1 := xs.getD 1 0
  let x2 := xs.getD 2 0
  let uc (i : Site) : ℤ :=
    ∑ s ∈ ts, if t.erase i = t ∩ s then coefficient bare t s else 0
  ⟨t, x0, x1, x2, uc x0, uc x1, uc x2⟩

def mkModelData (m : Fin 1038) : ModelData :=
  let g := base m
  let ts := tiles m
  let inner := Array.ofFn fun i : Fin 13 => g.inner (Unmarked.ZeroTaxOriginal.decode i)
  let tds := (tileList m).map (mkTileData ts)
  ⟨inner, tds⟩

def bareModelTable : Array ModelData :=
  Array.ofFn fun m : Fin 664 => mkModelData (native m)

def bareFeeArr : Array ℤ := Array.ofFn fun k : FullStarPolygon.Key => Fee bare k
def barePolyArr : Array ℤ := Array.ofFn fun k : FullStarPolygon.Key => (U bare k : ℤ)
def bareSideArr : Array ℤ := Array.ofFn fun k : FullStarPolygon.Key => (B bare k : ℤ)
def bareLowerQArr : Array ℚ := Array.ofFn fun k : FullStarPolygon.Key => lowerQ (Fee bare k)
def bareTurnFluxQ : ℚ := lowerQ (bare.turn + bare.flux)
def bareRatesArr : Array ℚ := Array.ofFn FullStarBareRates.rates

def tileListValid (m : Fin 664) : Bool :=
  let b := native m
  let ls := tileList b
  decide (ls.Nodup ∧ ls.toFinset = tiles b) &&
    ls.all fun t =>
      let xs := t.sort (· ≤ ·)
      let x0 := xs.getD 0 0
      let x1 := xs.getD 1 0
      let x2 := xs.getD 2 0
      decide (x0 ≠ x1 ∧ x0 ≠ x2 ∧ x1 ≠ x2 ∧ t = {x0, x1, x2})

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem allTileListsValid : (List.finRange 664).all tileListValid = true := by native_decide

def offerPure (wt ax ay az ex ey ez : ℤ) : Option ℤ := do
  let i ← FullStarLookup.index[FullStarLookup.three wt ax ex ay ey az ez]?
  let q ← FullStarLookup.numbers[i]?
  if q.w = wt ∧ q.a 0 = ax ∧ q.a 1 = ay ∧ q.a 2 = az ∧
      q.b 0 = ex ∧ q.b 1 = ey ∧ q.b 2 = ez then some q.fare
  else none

def pricePure (wt a0 a1 a2 e0 e1 e2 : ℤ) : Option ℤ :=
  match offerPure wt a0 a1 a2 e0 e1 e2 with
  | some v => some v
  | none => match offerPure wt a0 a2 a1 e0 e2 e1 with
    | some v => some v
    | none => match offerPure wt a1 a0 a2 e1 e0 e2 with
      | some v => some v
      | none => match offerPure wt a1 a2 a0 e1 e2 e0 with
        | some v => some v
        | none => match offerPure wt a2 a0 a1 e2 e0 e1 with
          | some v => some v
          | none => offerPure wt a2 a1 a0 e2 e1 e0

def keyArrOf (inner : Array ℕ) (w : Code) : Array ℕ :=
  Array.ofFn fun i : Fin 13 =>
    let d := if h : i.val < 11 then
      inner.getD i.val 0 + widthAt w ⟨i.val, h⟩ + 1
    else
      inner.getD i.val 0
    min 9 (d - 4)

def sumTilesFast (kArr : Array ℕ) : List TileData → ℤ → Option ℤ
  | [], acc => some acc
  | td :: rest, acc =>
    let poly (s : Site) : ℤ := if s.val < 13 then barePolyArr.getD (kArr.getD s.val 0) 0 else 0
    let ang (s : Site) : ℤ := if s.val < 13 then bareFeeArr.getD (kArr.getD s.val 0) 0 else -bare.flux
    let sd (s : Site) : ℤ := if s.val < 13 then bareSideArr.getD (kArr.getD s.val 0) 0 else 0
    let wt := 100000 - (poly td.x0 + poly td.x1 + poly td.x2)
    match pricePure wt (ang td.x0) (ang td.x1) (ang td.x2)
        (sd td.x0 + td.uc0) (sd td.x1 + td.uc1) (sd td.x2 + td.uc2) with
    | none => none
    | some v => sumTilesFast kArr rest (acc + v)

def failsBareFast (m : Fin 664) (w : Code) : Bool :=
  let md := bareModelTable.getD m.val ⟨#[], []⟩
  let kArr := keyArrOf md.inner w
  match sumTilesFast kArr md.tiles 0 with
  | none => false
  | some tot =>
    let outer : ℚ := ((List.finRange 11).map fun j =>
      (widthAt w j : ℚ) * bareRatesArr.getD (kArr.getD j.val 0) 0).sum
    let req : ℚ := bareTurnFluxQ + ((List.finRange 13).map fun i =>
      bareLowerQArr.getD (kArr.getD i.val 0) 0).sum
    decide ((tot : ℚ) / Faces.FullFaceGrid.den + outer < req)

private theorem keyArrOf_getD (m : Fin 1038) (w : Code) (i : Fin 13) :
    (keyArrOf (mkModelData m).inner w).getD i.val 0 = (key m w i).val := by
  unfold keyArrOf mkModelData
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
  have hinner : (Array.ofFn fun j : Fin 13 => (base m).inner (Unmarked.ZeroTaxOriginal.decode j)).getD i.val 0 =
      (base m).inner (Unmarked.ZeroTaxOriginal.decode i) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
  rw [hinner]
  unfold key Whole.Eleven.ElevenWord.degree Unmarked.ZeroTaxOriginal.decode
  by_cases hi : i.val < 11
  · simp only [hi, ↓reduceDIte]
  · simp only [hi, ↓reduceDIte]

private theorem barePolyArr_getD (k : FullStarPolygon.Key) :
    barePolyArr.getD k.val 0 = (U bare k : ℤ) := by
  unfold barePolyArr
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left k.isLt, Option.getD_some]

private theorem bareFeeArr_getD (k : FullStarPolygon.Key) :
    bareFeeArr.getD k.val 0 = Fee bare k := by
  unfold bareFeeArr
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left k.isLt, Option.getD_some]

private theorem bareSideArr_getD (k : FullStarPolygon.Key) :
    bareSideArr.getD k.val 0 = (B bare k : ℤ) := by
  unfold bareSideArr
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left k.isLt, Option.getD_some]

private theorem bareLowerQArr_getD (k : FullStarPolygon.Key) :
    bareLowerQArr.getD k.val 0 = lowerQ (Fee bare k) := by
  unfold bareLowerQArr
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left k.isLt, Option.getD_some]

private theorem bareRatesArr_getD (k : FullStarPolygon.Key) :
    bareRatesArr.getD k.val 0 = FullStarBareRates.rates k := by
  unfold bareRatesArr
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left k.isLt, Option.getD_some]

private theorem offerPure_eq (m : Fin 1038) (w : Code) (t : Tile) (x y z : Site)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (ht : t = {x, y, z}) :
    offerPure (weight bare m w t) (angle bare m w x) (angle bare m w y) (angle bare m w z)
      (edgeFee bare m w t x) (edgeFee bare m w t y) (edgeFee bare m w t z) =
      FullStarLookup.offer bare m w t (x, y, z) := by
  unfold offerPure FullStarLookup.offer FullStarLookup.query binds
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  cases hpos : FullStarLookup.index[FullStarLookup.three (weight bare m w t)
      (angle bare m w x) (edgeFee bare m w t x) (angle bare m w y) (edgeFee bare m w t y)
      (angle bare m w z) (edgeFee bare m w t z)]? with
  | none => rfl
  | some i =>
    dsimp only
    cases hnum : FullStarLookup.numbers[i]? with
    | none => rfl
    | some q =>
      dsimp only
      simp [hxy, hxz, hyz, ht]

private theorem pricePure_tile (m : Fin 1038) (w : Code) (t : Tile)
    (hshape : let xs := t.sort (· ≤ ·); let x0 := xs.getD 0 0; let x1 := xs.getD 1 0; let x2 := xs.getD 2 0
      x0 ≠ x1 ∧ x0 ≠ x2 ∧ x1 ≠ x2 ∧ t = {x0, x1, x2}) :
    let td := mkTileData (tiles m) t
    let kArr := keyArrOf (mkModelData m).inner w
    let poly (s : Site) : ℤ := if s.val < 13 then barePolyArr.getD (kArr.getD s.val 0) 0 else 0
    let ang (s : Site) : ℤ := if s.val < 13 then bareFeeArr.getD (kArr.getD s.val 0) 0 else -bare.flux
    let sd (s : Site) : ℤ := if s.val < 13 then bareSideArr.getD (kArr.getD s.val 0) 0 else 0
    pricePure (100000 - (poly td.x0 + poly td.x1 + poly td.x2))
      (ang td.x0) (ang td.x1) (ang td.x2)
      (sd td.x0 + td.uc0) (sd td.x1 + td.uc1) (sd td.x2 + td.uc2) =
      FullStarLookup.price bare m w t := by
  dsimp only
  obtain ⟨h01, h02, h12, hteq⟩ := hshape
  have hpoly : ∀ s : Site, (if s.val < 13 then barePolyArr.getD ((keyArrOf (mkModelData m).inner w).getD s.val 0) 0 else 0) =
      polygon bare m w s := by
    intro s; unfold polygon atVertex deepOrShell
    by_cases hs : s.val < 13
    · simp only [hs, ↓reduceIte, ↓reduceDIte]
      rw [keyArrOf_getD m w ⟨s.val, hs⟩, barePolyArr_getD]
    · simp only [hs, ↓reduceIte, ↓reduceDIte]
  have hang : ∀ s : Site, (if s.val < 13 then bareFeeArr.getD ((keyArrOf (mkModelData m).inner w).getD s.val 0) 0 else -bare.flux) =
      angle bare m w s := by
    intro s; unfold angle atVertex deepOrShell
    by_cases hs : s.val < 13
    · simp only [hs, ↓reduceIte, ↓reduceDIte]
      rw [keyArrOf_getD m w ⟨s.val, hs⟩, bareFeeArr_getD]
    · simp only [hs, ↓reduceIte, ↓reduceDIte]
  have hsd : ∀ s : Site, (if s.val < 13 then bareSideArr.getD ((keyArrOf (mkModelData m).inner w).getD s.val 0) 0 else 0) =
      side bare m w s := by
    intro s; unfold side atVertex deepOrShell
    by_cases hs : s.val < 13
    · simp only [hs, ↓reduceIte, ↓reduceDIte]
      rw [keyArrOf_getD m w ⟨s.val, hs⟩, bareSideArr_getD]
    · simp only [hs, ↓reduceIte, ↓reduceDIte]
  have hwt : 100000 - (polygon bare m w (mkTileData (tiles m) t).x0 +
      polygon bare m w (mkTileData (tiles m) t).x1 + polygon bare m w (mkTileData (tiles m) t).x2) =
      weight bare m w t := by
    unfold weight
    conv_rhs => rw [hteq]
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩), Finset.sum_pair h12]
    dsimp only [mkTileData]; ring
  have hef : ∀ s : Site, side bare m w s + (∑ u ∈ tiles m, if t.erase s = t ∩ u then coefficient bare t u else 0) =
      edgeFee bare m w t s := by
    intro s
    unfold edgeFee unitCoefficient
    have h0 : bare.interface = 0 := rfl
    rw [h0, ite_self, sub_zero]
  simp only [hpoly, hang, hsd, hwt]
  have he0 : side bare m w (mkTileData (tiles m) t).x0 + (mkTileData (tiles m) t).uc0 =
      edgeFee bare m w t (mkTileData (tiles m) t).x0 := hef _
  have he1 : side bare m w (mkTileData (tiles m) t).x1 + (mkTileData (tiles m) t).uc1 =
      edgeFee bare m w t (mkTileData (tiles m) t).x1 := hef _
  have he2 : side bare m w (mkTileData (tiles m) t).x2 + (mkTileData (tiles m) t).uc2 =
      edgeFee bare m w t (mkTileData (tiles m) t).x2 := hef _
  rw [he0, he1, he2]
  dsimp only [mkTileData]
  have hs0 : t = {(t.sort (· ≤ ·)).getD 0 0, (t.sort (· ≤ ·)).getD 1 0, (t.sort (· ≤ ·)).getD 2 0} := hteq
  have hs1 : t = {(t.sort (· ≤ ·)).getD 0 0, (t.sort (· ≤ ·)).getD 2 0, (t.sort (· ≤ ·)).getD 1 0} := by
    conv_lhs => rw [hteq]
    ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hs2 : t = {(t.sort (· ≤ ·)).getD 1 0, (t.sort (· ≤ ·)).getD 0 0, (t.sort (· ≤ ·)).getD 2 0} := by
    conv_lhs => rw [hteq]
    ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hs3 : t = {(t.sort (· ≤ ·)).getD 1 0, (t.sort (· ≤ ·)).getD 2 0, (t.sort (· ≤ ·)).getD 0 0} := by
    conv_lhs => rw [hteq]
    ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hs4 : t = {(t.sort (· ≤ ·)).getD 2 0, (t.sort (· ≤ ·)).getD 0 0, (t.sort (· ≤ ·)).getD 1 0} := by
    conv_lhs => rw [hteq]
    ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hs5 : t = {(t.sort (· ≤ ·)).getD 2 0, (t.sort (· ≤ ·)).getD 1 0, (t.sort (· ≤ ·)).getD 0 0} := by
    conv_lhs => rw [hteq]
    ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  unfold pricePure FullStarLookup.price FullStarLookup.corners
  simp only [FullStarLookup.first]
  rw [offerPure_eq m w t _ _ _ h01 h02 h12 hs0,
    offerPure_eq m w t _ _ _ h02 h01 h12.symm hs1,
    offerPure_eq m w t _ _ _ h01.symm h12 h02 hs2,
    offerPure_eq m w t _ _ _ h12 h01.symm h02.symm hs3,
    offerPure_eq m w t _ _ _ h02.symm h12.symm h01 hs4,
    offerPure_eq m w t _ _ _ h12.symm h02.symm h01.symm hs5]
  cases FullStarLookup.offer bare m w t _ <;> simp only []
  cases FullStarLookup.offer bare m w t _ <;> simp only []
  cases FullStarLookup.offer bare m w t _ <;> simp only []
  cases FullStarLookup.offer bare m w t _ <;> simp only []
  cases FullStarLookup.offer bare m w t _ <;> simp only []
  cases FullStarLookup.offer bare m w t _ <;> rfl

private theorem sumTilesFast_spec (m : Fin 1038) (w : Code) (ls : List Tile) (acc : ℤ)
    (hsh : ∀ t ∈ ls, let xs := t.sort (· ≤ ·); let x0 := xs.getD 0 0; let x1 := xs.getD 1 0; let x2 := xs.getD 2 0
      x0 ≠ x1 ∧ x0 ≠ x2 ∧ x1 ≠ x2 ∧ t = {x0, x1, x2}) :
    match sumTilesFast (keyArrOf (mkModelData m).inner w) (ls.map (mkTileData (tiles m))) acc with
    | none => ls.all (fun t => (FullStarLookup.price bare m w t).isSome) = false
    | some tot => ls.all (fun t => (FullStarLookup.price bare m w t).isSome) = true ∧
        tot = acc + (ls.map fun t => (FullStarLookup.price bare m w t).getD 0).sum := by
  induction ls generalizing acc with
  | nil => simp [sumTilesFast]
  | cons t rest ih =>
    have ht := hsh t (by simp)
    have hrest : ∀ u ∈ rest, _ := fun u hu => hsh u (List.mem_cons_of_mem _ hu)
    simp only [List.map_cons, sumTilesFast]
    rw [pricePure_tile m w t ht]
    cases hp : FullStarLookup.price bare m w t with
    | none => simp [hp]
    | some v =>
      have hih := ih (acc + v) hrest
      cases hs : sumTilesFast (keyArrOf (mkModelData m).inner w) (rest.map (mkTileData (tiles m))) (acc + v) with
      | none =>
        rw [hs] at hih
        simp only [hp, hs, List.all_cons, Option.isSome_some, Bool.true_and]
        exact hih
      | some tot =>
        rw [hs] at hih
        simp only [hp, hs, List.all_cons, Option.isSome_some, Bool.true_and,
          List.sum_cons, Option.getD_some, hih.1, true_and]
        rw [hih.2]; ring

private theorem sum_int_map_rat {α : Type*} (f : α → ℤ) (ls : List α) :
    (((ls.map f).sum : ℤ) : ℚ) = (ls.map fun a => ((f a : ℤ) : ℚ)).sum := by
  induction ls with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem failsBareFast_eq (m : Fin 664) (w : Code) :
    failsBareFast m w = FullStarZero.fails FullStarBareRates.rates (native m) w := by
  have hval := List.all_eq_true.mp allTileListsValid m (List.mem_finRange m)
  obtain ⟨hset, hshapes⟩ := Bool.and_eq_true_iff.mp hval
  obtain ⟨hnodup, hfinset⟩ := of_decide_eq_true hset
  have hsh : ∀ t ∈ tileList (native m),
      let xs := t.sort (· ≤ ·); let x0 := xs.getD 0 0; let x1 := xs.getD 1 0; let x2 := xs.getD 2 0
      x0 ≠ x1 ∧ x0 ≠ x2 ∧ x1 ≠ x2 ∧ t = {x0, x1, x2} :=
    fun t ht => of_decide_eq_true (List.all_eq_true.mp hshapes t ht)
  have hmd : bareModelTable.getD m.val ⟨#[], []⟩ = mkModelData (native m) := by
    unfold bareModelTable
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left m.isLt, Option.getD_some]
  unfold failsBareFast FullStarZero.fails
  rw [hmd]
  have hspec := sumTilesFast_spec (native m) w (tileList (native m)) 0 hsh
  have hall_eq : (tileList (native m)).all (fun t => (FullStarLookup.price bare (native m) w t).isSome) =
      (tiles (native m)).checkAll (fun t => (FullStarLookup.price bare (native m) w t).isSome) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, Finset.checkAll_eq_true]
    constructor
    · intro h t ht; exact h t (List.mem_toFinset.mp (hfinset.symm ▸ ht))
    · intro h t ht; exact h t (hfinset ▸ List.mem_toFinset.mpr ht)
  dsimp only [mkModelData] at hspec ⊢
  cases hs : sumTilesFast (keyArrOf (Array.ofFn fun i : Fin 13 => (base (native m)).inner (Unmarked.ZeroTaxOriginal.decode i)) w)
      ((tileList (native m)).map (mkTileData (tiles (native m)))) 0 with
  | none =>
    dsimp only
    rw [hs, hall_eq] at hspec
    dsimp only at hspec
    rw [hspec]; rfl
  | some tot =>
    dsimp only
    rw [hs, hall_eq] at hspec
    obtain ⟨hcov, htot⟩ := hspec
    rw [hcov, Bool.true_and]
    have hsum_tile : (tot : ℚ) / Faces.FullFaceGrid.den =
        ∑ t ∈ tiles (native m), ((FullStarLookup.price bare (native m) w t).getD 0 : ℚ) / Faces.FullFaceGrid.den := by
      rw [← Finset.sum_div]
      apply congrArg (· / (Faces.FullFaceGrid.den : ℚ))
      rw [← hfinset, List.sum_toFinset _ hnodup, htot, zero_add, sum_int_map_rat]
    have houter : ((List.finRange 11).map fun j =>
        (widthAt w j : ℚ) * bareRatesArr.getD ((keyArrOf (Array.ofFn fun i : Fin 13 => (base (native m)).inner (Unmarked.ZeroTaxOriginal.decode i)) w).getD j.val 0) 0).sum =
        ∑ j : Rim, (widthAt w j : ℚ) * FullStarBareRates.rates (key (native m) w (FullStarOwners.shellId j)) := by
      rw [Fin.sum_univ_def]
      exact congrArg List.sum (List.map_congr_left fun j _ => by
        have hk : (keyArrOf (mkModelData (native m)).inner w).getD (FullStarOwners.shellId j).val 0 =
            (key (native m) w (FullStarOwners.shellId j)).val := keyArrOf_getD (native m) w (FullStarOwners.shellId j)
        dsimp only [mkModelData] at hk
        have hjval : (FullStarOwners.shellId j).val = j.val := rfl
        rw [← hjval, hk, bareRatesArr_getD])
    have hreq : bareTurnFluxQ + ((List.finRange 13).map fun i =>
        bareLowerQArr.getD ((keyArrOf (Array.ofFn fun i : Fin 13 => (base (native m)).inner (Unmarked.ZeroTaxOriginal.decode i)) w).getD i.val 0) 0).sum =
        required bare (native m) w := by
      unfold bareTurnFluxQ required
      apply congrArg (lowerQ (bare.turn + bare.flux) + ·)
      rw [Fin.sum_univ_def]
      exact congrArg List.sum (List.map_congr_left fun i _ => by
        have hk : (keyArrOf (mkModelData (native m)).inner w).getD i.val 0 =
            (key (native m) w i).val := keyArrOf_getD (native m) w i
        dsimp only [mkModelData] at hk
        rw [hk, bareLowerQArr_getD])
    rw [hsum_tile, houter, hreq]

end DiskCovering.N30.Lower.B17.FullStars.FullStarFast
