module

public import DiskCovering.N24.Lower.Exact.SortedArraySearch
public import DiskCovering.N24.Lower.B15.Split.Data
public import DiskCovering.N24.Lower.B15.Split.Angular
public import DiskCovering.N24.Lower.B15.Circle.RadMinPayBridge
public import DiskCovering.N24.Lower.NativeKernel
public import Init.Data.Array.BinSearch
meta import DiskCovering.N24.Lower.B15.Split.Data
meta import DiskCovering.N24.Lower.B15.Split.Angular
meta import DiskCovering.N24.Lower.B15.Circle.RadMinPayBridge
meta import DiskCovering.N24.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Split
open DiskCovering.N24.Lower.B15.Circle DiskCovering.Energy Energy.Graph Energy.Graph.RoundedSchur
open DiskCovering.N24.Lower.NativeKernel
open Circle.RadMinPayBridge
open scoped BigOperators

abbrev PriceID := Fin 18
def netWords := Data.networks.decode.getD #[]
def modelWords := Data.models.decode.getD #[]
def seedWords := Data.seeds.decode.getD #[]
attribute [irreducible] netWords modelWords seedWords

def priceID (l : ℕ) : PriceID := ⟨(modelWords.getD l 0).toNat%18,by omega⟩
def word (m : PriceID) (k : ℕ) := (netWords.getD (70*m.val+k) 0).toNat
def price (m : PriceID) : ℚ := (word m 0:ℚ)/(word m 1:ℚ)
def mass (m : PriceID) (e : Rod) := word m (2+e.val)
def stiff (m : PriceID) (p : Pair) := word m (42+p.val)
def conductance (m : PriceID) (p : Pair) : ℚ := (stiff m p:ℚ)/massScale

private def netCheck (m : PriceID) :=
  match runIndices order (net (rod 35) (mass m)) with
  | none => false
  | some W => decide (∀ i j : DiskCovering.N24.Lower.B15.Circle.V,W i j=net portPair (stiff m) i j)

private theorem networks_ok : ∀ m : PriceID,netCheck m=true ∧ WellFormed (net (rod 35) (mass m)) ∧
    ∑ e,mass m e≤massScale := by native_decide

def digits : ℕ := 10001^8
def reference (l : ℕ) (v : Index) : Vector ℚ 8 :=
  let key:=l*792+Circle.RadiusPrice.rank v
  match DiskCovering.N24.Lower.Exact.SortedArraySearch.search seedWords (Int.ofNat (key*digits)) (fun a b=>decide (a.toNat/digits<b.toNat/digits)) with
  | none => Vector.replicate 8 (23/10)
  | some w => Vector.ofFn fun i : Port =>
    let digit : Nat := (w.toNat % digits / 10001 ^ i.val) % 10001
    ((20000 + digit : Nat) : ℚ) / 10000

def up (q : ℚ) : ℚ := (⌈q*(2*coeffScale)⌉:ℚ)/(2*coeffScale)
def rounded (V : Cell) (v : Index) (p : Pair) := up (cosine V p v)
private theorem le_up (q : ℚ) : q≤up q :=
  (le_div_iff₀ (by norm_num [coeffScale])).mpr (Int.le_ceil _)

def evalRow (l : ℕ) (w : Vector ℚ 28) (A : Vector (Vector (ℚ×ℚ) 8) 28) (v : Index) : Bool :=
  let co:=Vector.ofFn (fun p : Pair=>
    up (kernel (fun i b=>if b then (A[p.val][i.val]).2 else (A[p.val][i.val]).1)
      (baseCos p) (List.ofFn v) 0))
  let s:=reference l v
  decide (0≤price (priceID l) ∧ (∀ i : Port, 2≤s[i.val] ∧ s[i.val]≤3) ∧
    1+1/100000 ≤ Circle.RadiusPrice.Tangent.score (fun p=>w[p.val]) (fun p=>co[p.val])
      (price (priceID l)) 8 (fun i=>s[i.val]))

def leafCheck (l : ℕ) (V : Cell) :=
  let w:=Vector.ofFn (conductance (priceID l))
  let A:=Vector.ofFn (fun p : Pair => Vector.ofFn (fun i : Port=>(chance V p i false,chance V p i true)))
  decide (∀ a b c d e : Port,a≤b → b≤c → c≤d → d≤e → evalRow l w A (tuple a b c d e)=true)

private def packTree : Tree → SplitTree
  | .leaf l => .leaf l
  | .branch a b L R => .branch a.val b.val (packTree L) (packTree R)

private def splitPairEnds : Array (Nat × Nat) :=
  Array.ofFn (n := 28) fun p => ((pair p).1.val, (pair p).2.val)

private def splitInsideTable : Array (Array Bool) :=
  Array.ofFn (n := 28) fun p => Array.ofFn (n := 8) fun k => inside p k

private def splitBaseCosTable : Array (Array Rat) :=
  Array.ofFn (n := 28) fun p => Array.ofFn (n := 6) fun n => baseCos p n.val

private theorem seedWords_strict_adj :
    (List.range (seedWords.size - 1)).all (fun i =>
      decide ((seedWords.getD i 0).toNat / splitDigits <
              (seedWords.getD (i + 1) 0).toNat / splitDigits)) = true := by
  native_decide

private theorem seedWords_size_lt : seedWords.size < 2 ^ 20 := by
  native_decide

private theorem getD_ofFn {α : Type*} {n : Nat} (f : Fin n → α) (k : Fin n) (d : α) :
    (Array.ofFn f).getD k.val d = f k := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [k.isLt]

private theorem sum_fin_tail_step {n : Nat} (f : Fin n → ℚ) {r : Nat} (hr : r + 1 ≤ n) :
    (∑ i : Fin n, if n - (r + 1) ≤ i.val then f i else 0) =
      f ⟨n - (r + 1), by omega⟩ + ∑ i : Fin n, if n - r ≤ i.val then f i else 0 := by
  let i0 : Fin n := ⟨n - (r + 1), by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hhead : (if n - (r + 1) ≤ i0.val then f i0 else 0) = f i0 := by simp [i0]
  rw [hhead]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hzero : (if n - r ≤ i0.val then f i0 else 0) = 0 := by
    have hlt : ¬ (n - r ≤ i0.val) := by dsimp [i0]; omega
    simp [hlt]
  rw [hzero, zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  have hne : i.val ≠ n - (r + 1) := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
  have hiff : (n - (r + 1) ≤ i.val) ↔ (n - r ≤ i.val) := by omega
  simp [hiff]

private def CellEq (VArr : Array (Array Rat)) (V : Cell) : Prop :=
  VArr.size = 8 ∧ ∀ j k : Port, (VArr.getD j.val #[]).getD k.val 0 = V j k

private theorem splitRoot_eq : CellEq splitRoot root := by
  refine ⟨by unfold splitRoot; simp, fun j k => ?_⟩
  unfold splitRoot root
  rw [getD_ofFn (n := 8) _ j #[], getD_ofFn (n := 8) _ k 0]
  by_cases h : j = k
  · subst h; simp
  · have hne : (j.val == k.val) = false := beq_false_of_ne (fun heq => h (Fin.ext heq))
    simp [h, hne]

private theorem splitChild_eq {VArr : Array (Array Rat)} {V : Cell} (hV : CellEq VArr V)
    (a b : Port) :
    CellEq (splitChild VArr a.val b.val) (child V a b) := by
  unfold splitChild
  dsimp only
  set newRow : Array Rat :=
    Array.ofFn (n := 8) fun k => ((VArr.getD a.val #[]).getD k.val 0 + (VArr.getD b.val #[]).getD k.val 0) / 2
  have hsize : (VArr.set! a.val newRow).size = 8 := by
    simpa [Array.set!, Array.size_setIfInBounds] using hV.1
  refine ⟨hsize, fun j k => ?_⟩
  have hjltV : j.val < VArr.size := by rw [hV.1]; exact j.isLt
  have hjlt : j.val < (VArr.setIfInBounds a.val newRow).size := by
    rw [Array.size_setIfInBounds]; exact hjltV
  have hget : (VArr.set! a.val newRow).getD j.val #[] =
      if a.val = j.val then newRow else VArr[j.val]'hjltV := by
    change (VArr.setIfInBounds a.val newRow).getD j.val #[] = _
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hjlt, Option.getD_some,
      Array.getElem_setIfInBounds (hj := hjltV)]
  rw [hget]
  unfold child
  by_cases hj : j = a
  · subst hj
    simp only [↓reduceIte, newRow]
    rw [getD_ofFn (n := 8) _ k 0, hV.2 j k, hV.2 b k]
  · have hne : a.val ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp only [hne, hj, ↓reduceIte]
    have hVget : VArr[j.val]'hjltV = VArr.getD j.val #[] := by
      simp [Array.getD, hjltV]
    rw [hVget, hV.2 j k]

private theorem splitChance_go_eq (p : Pair) (VArr : Array (Array Rat)) (V : Cell)
    (hV : CellEq VArr V) (i : Port) (b : Bool) :
    ∀ r ≤ 8, ∀ acc : ℚ,
      splitChance.go (splitInsideTable.getD p.val #[]) b (VArr.getD i.val #[]) r acc =
        acc + ∑ k : Port, if 8 - r ≤ k.val then (if inside p k = b then V i k else 0) else 0 := by
  intro r hr
  induction r with
  | zero =>
      intro acc
      unfold splitChance.go
      have h0 : ∀ k : Port, ¬ (8 - 0 ≤ k.val) := fun k => by omega
      simp [h0]
  | succ r ih =>
      intro acc
      unfold splitChance.go
      dsimp only
      rw [ih (by omega), sum_fin_tail_step _ hr]
      let k0 : Port := ⟨8 - (r + 1), by omega⟩
      have hins : (splitInsideTable.getD p.val #[]).getD (8 - (r + 1)) false = inside p k0 := by
        unfold splitInsideTable
        rw [getD_ofFn (n := 28) _ p #[], getD_ofFn (n := 8) _ k0 false]
      have hv0 : (VArr.getD i.val #[]).getD (8 - (r + 1)) 0 = V i k0 := hV.2 i k0
      rw [hins, hv0]
      by_cases hb : inside p k0 = b
      · have hbt : (inside p k0 == b) = true := beq_iff_eq.mpr hb
        dsimp only [k0] at hb
        rw [hbt]; simp only [hb, ↓reduceIte]; ring
      · have hbf : (inside p k0 == b) = false := beq_false_of_ne hb
        dsimp only [k0] at hb
        rw [hbf]; simp only [hb, Bool.false_eq_true, ↓reduceIte]; ring

private theorem splitChance_eq (p : Pair) (VArr : Array (Array Rat)) (V : Cell)
    (hV : CellEq VArr V) (i : Port) (b : Bool) :
    splitChance (splitInsideTable.getD p.val #[]) VArr i.val b = chance V p i b := by
  unfold splitChance chance
  rw [splitChance_go_eq p VArr V hV i b 8 (le_refl _) 0]
  simp

private theorem upRat_coeffScale_eq (q : ℚ) :
    upRat (Int.ofNat (2 * coeffScale)) q = up q := by
  rw [upRat_eq]
  unfold up
  rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]

private theorem splitReference_eq (l : ℕ) (a b c d e : Port) (j : Port) :
    (splitReference seedWords l a.val b.val c.val d.val e.val).getD j.val 0 =
      (reference l (tuple a b c d e))[j.val] := by
  have hrk : rank5 a.val b.val c.val d.val e.val = Circle.RadiusPrice.rank (tuple a b c d e) := by
    unfold Circle.RadiusPrice.rank
    rw [rank5_eq, Fin.sum_univ_five]
    simp only [tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
    rfl
  unfold splitReference reference
  dsimp only
  have hstrict := strict_sorted_of_adj seedWords splitDigits seedWords_strict_adj
  rw [hrk, splitSeedBinSearch_eq_binSearch seedWords _ hstrict seedWords_size_lt]
  have hdig : splitDigits = digits := rfl
  rw [hdig]
  cases DiskCovering.N24.Lower.Exact.SortedArraySearch.search seedWords (Int.ofNat ((l * 792 + Circle.RadiusPrice.rank (tuple a b c d e)) * digits))
      (fun a b => decide (a.toNat / digits < b.toNat / digits)) with
  | none =>
      dsimp only
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      simp only [j.isLt, ↓reduceIte, Option.getD_some, Vector.getElem_replicate]
      rw [Rat.divInt_eq_div]
      norm_num
  | some w =>
      dsimp only
      rw [getD_ofFn (n := 8) _ j 0, Vector.getElem_ofFn, Rat.divInt_eq_div]
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_ofNat]

private theorem splitSlope_go_eq (wArr coArr sArr : Array Rat) (wF coF : Pair → ℚ) (sF : Port → ℚ)
    (hw : ∀ p : Pair, wArr.getD p.val 0 = wF p)
    (hco : ∀ p : Pair, coArr.getD p.val 0 = coF p)
    (hs : ∀ j : Port, sArr.getD j.val 0 = sF j)
    (i : Port) :
    ∀ r ≤ 28, ∀ acc : ℚ,
      splitSlope.go splitPairEnds wArr coArr sArr i.val r acc =
        acc + ∑ p : Pair, if 28 - r ≤ p.val then
          (if i = (pair p).1 then wF p * (sF (pair p).1 - coF p * sF (pair p).2) else 0) +
          (if i = (pair p).2 then wF p * (sF (pair p).2 - coF p * sF (pair p).1) else 0)
        else 0 := by
  intro r hr
  induction r with
  | zero =>
      intro acc
      unfold splitSlope.go
      have h0 : ∀ p : Pair, ¬ (28 - 0 ≤ p.val) := fun p => by omega
      simp [h0]
  | succ r ih =>
      intro acc
      unfold splitSlope.go
      dsimp only
      rw [ih (by omega), sum_fin_tail_step _ hr]
      let p0 : Pair := ⟨28 - (r + 1), by omega⟩
      have hpe : splitPairEnds.getD (28 - (r + 1)) (0, 0) = ((pair p0).1.val, (pair p0).2.val) :=
        getD_ofFn (n := 28) (fun p => ((pair p).1.val, (pair p).2.val)) p0 (0, 0)
      have hw0 : wArr.getD (28 - (r + 1)) 0 = wF p0 := hw p0
      have hco0 : coArr.getD (28 - (r + 1)) 0 = coF p0 := hco p0
      rw [hpe, hw0, hco0, hs (pair p0).1, hs (pair p0).2]
      have hbeq1 : (i.val == (pair p0).1.val) = decide (i = (pair p0).1) := by
        apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]
      have hbeq2 : (i.val == (pair p0).2.val) = decide (i = (pair p0).2) := by
        apply Bool.eq_iff_iff.mpr; simp [Fin.ext_iff]
      rw [hbeq1, hbeq2]
      simp only [decide_eq_true_eq]
      ring

private theorem splitSlope_eq (wArr coArr sArr : Array Rat) (wF coF : Pair → ℚ) (sF : Port → ℚ)
    (hw : ∀ p : Pair, wArr.getD p.val 0 = wF p)
    (hco : ∀ p : Pair, coArr.getD p.val 0 = coF p)
    (hs : ∀ j : Port, sArr.getD j.val 0 = sF j)
    (i : Port) :
    splitSlope splitPairEnds wArr coArr sArr i.val = Circle.RadiusPrice.Tangent.slope wF coF sF i := by
  unfold splitSlope Circle.RadiusPrice.Tangent.slope
  rw [splitSlope_go_eq wArr coArr sArr wF coF sF hw hco hs i 28 (le_refl _) 0]
  simp

private theorem splitLoss_go_eq (wArr coArr : Array Rat) (wF coF : Pair → ℚ)
    (hw : ∀ p : Pair, wArr.getD p.val 0 = wF p)
    (hco : ∀ p : Pair, coArr.getD p.val 0 = coF p) :
    ∀ r ≤ 28, ∀ acc : ℚ,
      splitLoss.go wArr coArr r acc =
        2 * (acc + ∑ p : Pair, if 28 - r ≤ p.val then wF p * max 0 (|coF p| - 1) else 0) := by
  intro r hr
  induction r with
  | zero =>
      intro acc
      unfold splitLoss.go
      have h0 : ∀ p : Pair, ¬ (28 - 0 ≤ p.val) := fun p => by omega
      simp [h0]
  | succ r ih =>
      intro acc
      unfold splitLoss.go
      dsimp only
      rw [ih (by omega), sum_fin_tail_step _ hr]
      let p0 : Pair := ⟨28 - (r + 1), by omega⟩
      have hw0 : wArr.getD (28 - (r + 1)) 0 = wF p0 := hw p0
      have hco0 : coArr.getD (28 - (r + 1)) 0 = coF p0 := hco p0
      rw [hw0, hco0, ratAbs_eq, ratMax_eq]
      ring

private theorem splitLoss_eq (wArr coArr : Array Rat) (wF coF : Pair → ℚ)
    (hw : ∀ p : Pair, wArr.getD p.val 0 = wF p)
    (hco : ∀ p : Pair, coArr.getD p.val 0 = coF p) :
    splitLoss wArr coArr = Circle.RadiusPrice.Tangent.loss wF coF := by
  unfold splitLoss Circle.RadiusPrice.Tangent.loss
  rw [splitLoss_go_eq wArr coArr wF coF hw hco 28 (le_refl _) 0]
  simp

private theorem splitScore_go_eq (wArr coArr sArr : Array Rat) (wF coF : Pair → ℚ) (sF : Port → ℚ)
    (costPrice : ℚ)
    (hw : ∀ p : Pair, wArr.getD p.val 0 = wF p)
    (hco : ∀ p : Pair, coArr.getD p.val 0 = coF p)
    (hs : ∀ j : Port, sArr.getD j.val 0 = sF j) :
    ∀ r ≤ 8, ∀ acc : ℚ,
      splitScore.go loTable hiTable splitPairEnds wArr coArr sArr costPrice (Circle.RadiusPrice.Tangent.need 8) r acc =
        (acc + ∑ i : Port, if 8 - r ≤ i.val then
          Circle.RadiusPrice.minPay costPrice (Circle.RadiusPrice.Tangent.slope wF coF sF i) -
            Circle.RadiusPrice.Tangent.slope wF coF sF i * sF i
        else 0) - Circle.RadiusPrice.Tangent.loss wF coF + costPrice * Circle.RadiusPrice.Tangent.need 8 := by
  intro r hr
  induction r with
  | zero =>
      intro acc
      unfold splitScore.go
      have h0 : ∀ i : Port, ¬ (8 - 0 ≤ i.val) := fun i => by omega
      simp [h0, splitLoss_eq wArr coArr wF coF hw hco]
  | succ r ih =>
      intro acc
      unfold splitScore.go
      dsimp only
      rw [ih (by omega), sum_fin_tail_step _ hr]
      let i0 : Port := ⟨8 - (r + 1), by omega⟩
      have hsl : splitSlope splitPairEnds wArr coArr sArr (8 - (r + 1)) =
          Circle.RadiusPrice.Tangent.slope wF coF sF i0 :=
        splitSlope_eq wArr coArr sArr wF coF sF hw hco hs i0
      have hs0 : sArr.getD (8 - (r + 1)) 0 = sF i0 := hs i0
      rw [hsl, radMinPay_eq, hs0]
      ring

private theorem splitScore_eq (wArr coArr sArr : Array Rat) (wF coF : Pair → ℚ) (sF : Port → ℚ)
    (costPrice : ℚ)
    (hw : ∀ p : Pair, wArr.getD p.val 0 = wF p)
    (hco : ∀ p : Pair, coArr.getD p.val 0 = coF p)
    (hs : ∀ j : Port, sArr.getD j.val 0 = sF j) :
    splitScore loTable hiTable splitPairEnds wArr coArr sArr costPrice (Circle.RadiusPrice.Tangent.need 8) =
      Circle.RadiusPrice.Tangent.score wF coF costPrice 8 sF := by
  unfold splitScore Circle.RadiusPrice.Tangent.score
  rw [splitScore_go_eq wArr coArr sArr wF coF sF costPrice hw hco hs 8 (le_refl _) 0]
  simp

private theorem splitCheckBounds_go_iff (sArr : Array Rat) (sF : Port → ℚ)
    (hs : ∀ j : Port, sArr.getD j.val 0 = sF j) :
    ∀ r ≤ 8, splitCheckBounds.go sArr r = true ↔
      ∀ i : Port, 8 - r ≤ i.val → 2 ≤ sF i ∧ sF i ≤ 3 := by
  intro r hr
  induction r with
  | zero =>
      simp only [splitCheckBounds.go, Nat.sub_zero, true_iff]
      intro i hi; omega
  | succ r ih =>
      unfold splitCheckBounds.go
      dsimp only
      let i0 : Port := ⟨8 - (r + 1), by omega⟩
      have hs0 : sArr.getD (8 - (r + 1)) 0 = sF i0 := hs i0
      rw [hs0, Bool.and_eq_true, Bool.and_eq_true, ratLe_eq, ratLe_eq,
        decide_eq_true_eq, decide_eq_true_eq, ih (by omega)]
      constructor
      · rintro ⟨⟨h2, h3⟩, htail⟩ i hi
        by_cases heq : i.val = 8 - (r + 1)
        · have hiEq : i = i0 := Fin.ext heq
          rw [hiEq]; exact ⟨h2, h3⟩
        · exact htail i (by omega)
      · intro hall
        exact ⟨hall i0 (le_refl _), fun i hi => hall i (by omega)⟩

private theorem splitEvalRow_sound (l : ℕ)
    (wArr : Array Rat) (wVec : Vector ℚ 28)
    (AArr : Array (Array (Rat × Rat))) (AVec : Vector (Vector (ℚ × ℚ) 8) 28)
    (hw : ∀ p : Pair, wArr.getD p.val 0 = wVec[p.val])
    (hA : ∀ (p : Pair) (i : Port), (AArr.getD p.val #[]).getD i.val (0, 0) = AVec[p.val][i.val])
    (a b c d e : Port)
    (h : splitEvalRow loTable hiTable splitPairEnds splitBaseCosTable seedWords
      (Int.ofNat (2 * coeffScale)) (Circle.RadiusPrice.Tangent.need 8) l (price (priceID l))
      wArr AArr a.val b.val c.val d.val e.val = true) :
    evalRow l wVec AVec (tuple a b c d e) = true := by
  unfold splitEvalRow at h
  dsimp only at h
  set v : Index := tuple a b c d e
  let coArr : Array Rat := Array.ofFn (n := 28) fun p =>
    let rowA := AArr.getD p.val #[]
    let fa := rowA.getD a.val (0, 0)
    let fb := rowA.getD b.val (0, 0)
    let fc := rowA.getD c.val (0, 0)
    let fd := rowA.getD d.val (0, 0)
    let fe := rowA.getD e.val (0, 0)
    let bc := splitBaseCosTable.getD p.val #[]
    upRat (Int.ofNat (2 * coeffScale))
      (kernel5 fa.1 fa.2 fb.1 fb.2 fc.1 fc.2 fd.1 fd.2 fe.1 fe.2
        (bc.getD 0 0) (bc.getD 1 0) (bc.getD 2 0) (bc.getD 3 0) (bc.getD 4 0) (bc.getD 5 0))
  let coVec : Vector ℚ 28 := Vector.ofFn (fun p : Pair =>
    up (kernel (fun i b => if b then (AVec[p.val][i.val]).2 else (AVec[p.val][i.val]).1)
      (baseCos p) (List.ofFn v) 0))
  have hcoArr : ∀ p : Pair, coArr.getD p.val 0 = coVec[p.val] := by
    intro p
    rw [getD_ofFn (n := 28) _ p 0]
    dsimp only [coVec]
    rw [Vector.getElem_ofFn]
    have hbc : ∀ k : Fin 6, (splitBaseCosTable.getD p.val #[]).getD k.val 0 = baseCos p k.val := by
      intro k
      unfold splitBaseCosTable
      rw [getD_ofFn (n := 28) _ p #[], getD_ofFn (n := 6) _ k 0]
    have hbc0 := hbc ⟨0, by decide⟩
    have hbc1 := hbc ⟨1, by decide⟩
    have hbc2 := hbc ⟨2, by decide⟩
    have hbc3 := hbc ⟨3, by decide⟩
    have hbc4 := hbc ⟨4, by decide⟩
    have hbc5 := hbc ⟨5, by decide⟩
    dsimp only at hbc0 hbc1 hbc2 hbc3 hbc4 hbc5
    rw [hA p a, hA p b, hA p c, hA p d, hA p e, hbc0, hbc1, hbc2, hbc3, hbc4, hbc5,
      upRat_coeffScale_eq]
    congr 1
  have hsArr : ∀ j : Port,
      (splitReference seedWords l a.val b.val c.val d.val e.val).getD j.val 0 =
        (reference l v)[j.val] :=
    splitReference_eq l a b c d e
  have hsc : splitScore loTable hiTable splitPairEnds wArr coArr
      (splitReference seedWords l a.val b.val c.val d.val e.val) (price (priceID l))
      (Circle.RadiusPrice.Tangent.need 8) =
      Circle.RadiusPrice.Tangent.score (fun p => wVec[p.val]) (fun p => coVec[p.val])
        (price (priceID l)) 8 (fun i => (reference l v)[i.val]) :=
    splitScore_eq wArr coArr _ (fun p => wVec[p.val]) (fun p => coVec[p.val])
      (fun i => (reference l v)[i.val]) (price (priceID l)) hw hcoArr hsArr
  simp only [Bool.and_eq_true, ratLe_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨hq, hbd⟩, hscore⟩
  have hbd' : ∀ i : Port, 2 ≤ (reference l v)[i.val] ∧ (reference l v)[i.val] ≤ 3 := by
    unfold splitCheckBounds at hbd
    exact fun i => ((splitCheckBounds_go_iff _ (fun j => (reference l v)[j.val]) hsArr 8 (le_refl _)).mp hbd)
      i (Nat.zero_le _)
  have hgoal : (Rat.divInt 100001 100000 : ℚ) = 1 + 1 / 100000 := by
    rw [Rat.divInt_eq_div]; norm_num
  rw [hgoal, hsc] at hscore
  unfold evalRow
  exact decide_eq_true ⟨hq, hbd', hscore⟩

private theorem splitLeafCheck_goE_sound (l : ℕ)
    (wArr : Array Rat) (wVec : Vector ℚ 28)
    (AArr : Array (Array (Rat × Rat))) (AVec : Vector (Vector (ℚ × ℚ) 8) 28)
    (hw : ∀ p : Pair, wArr.getD p.val 0 = wVec[p.val])
    (hA : ∀ (p : Pair) (i : Port), (AArr.getD p.val #[]).getD i.val (0, 0) = AVec[p.val][i.val])
    (a b c d : Port) :
    ∀ r ≤ 8,
      splitLeafCheck.goE loTable hiTable splitPairEnds splitBaseCosTable seedWords
        (Int.ofNat (2 * coeffScale)) (Circle.RadiusPrice.Tangent.need 8) l (price (priceID l))
        wArr AArr a.val b.val c.val d.val r = true →
      ∀ e : Port, 8 - r ≤ e.val → d ≤ e → evalRow l wVec AVec (tuple a b c d e) = true := by
  intro r hr
  induction r with
  | zero => intro _ e he _; omega
  | succ r ih =>
      intro h e he hde
      unfold splitLeafCheck.goE at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      by_cases heq : e.val = 8 - (r + 1)
      · have hle : d.val ≤ 8 - (r + 1) := by have := Fin.le_iff_val_le_val.mp hde; omega
        have h1 := h.1
        simp only [hle, ↓reduceIte] at h1
        have heEq : e = ⟨8 - (r + 1), by omega⟩ := Fin.ext heq
        rw [heEq]
        exact splitEvalRow_sound l wArr wVec AArr AVec hw hA a b c d ⟨8 - (r + 1), by omega⟩ h1
      · exact ih (by omega) h.2 e (by omega) hde

private theorem splitLeafCheck_goD_sound (l : ℕ)
    (wArr : Array Rat) (wVec : Vector ℚ 28)
    (AArr : Array (Array (Rat × Rat))) (AVec : Vector (Vector (ℚ × ℚ) 8) 28)
    (hw : ∀ p : Pair, wArr.getD p.val 0 = wVec[p.val])
    (hA : ∀ (p : Pair) (i : Port), (AArr.getD p.val #[]).getD i.val (0, 0) = AVec[p.val][i.val])
    (a b c : Port) :
    ∀ r ≤ 8,
      splitLeafCheck.goD loTable hiTable splitPairEnds splitBaseCosTable seedWords
        (Int.ofNat (2 * coeffScale)) (Circle.RadiusPrice.Tangent.need 8) l (price (priceID l))
        wArr AArr a.val b.val c.val r = true →
      ∀ d e : Port, 8 - r ≤ d.val → c ≤ d → d ≤ e → evalRow l wVec AVec (tuple a b c d e) = true := by
  intro r hr
  induction r with
  | zero => intro _ d _ hd _ _; omega
  | succ r ih =>
      intro h d e hd hcd hde
      unfold splitLeafCheck.goD at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      by_cases heq : d.val = 8 - (r + 1)
      · have hle : c.val ≤ 8 - (r + 1) := by have := Fin.le_iff_val_le_val.mp hcd; omega
        have h1 := h.1
        simp only [hle, ↓reduceIte] at h1
        have hdEq : d = ⟨8 - (r + 1), by omega⟩ := Fin.ext heq
        rw [hdEq] at hde ⊢
        exact splitLeafCheck_goE_sound l wArr wVec AArr AVec hw hA a b c ⟨8 - (r + 1), by omega⟩
          8 (le_refl _) h1 e (Nat.zero_le _) hde
      · exact ih (by omega) h.2 d e (by omega) hcd hde

private theorem splitLeafCheck_goC_sound (l : ℕ)
    (wArr : Array Rat) (wVec : Vector ℚ 28)
    (AArr : Array (Array (Rat × Rat))) (AVec : Vector (Vector (ℚ × ℚ) 8) 28)
    (hw : ∀ p : Pair, wArr.getD p.val 0 = wVec[p.val])
    (hA : ∀ (p : Pair) (i : Port), (AArr.getD p.val #[]).getD i.val (0, 0) = AVec[p.val][i.val])
    (a b : Port) :
    ∀ r ≤ 8,
      splitLeafCheck.goC loTable hiTable splitPairEnds splitBaseCosTable seedWords
        (Int.ofNat (2 * coeffScale)) (Circle.RadiusPrice.Tangent.need 8) l (price (priceID l))
        wArr AArr a.val b.val r = true →
      ∀ c d e : Port, 8 - r ≤ c.val → b ≤ c → c ≤ d → d ≤ e →
        evalRow l wVec AVec (tuple a b c d e) = true := by
  intro r hr
  induction r with
  | zero => intro _ c _ _ hc _ _ _; omega
  | succ r ih =>
      intro h c d e hc hbc hcd hde
      unfold splitLeafCheck.goC at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      by_cases heq : c.val = 8 - (r + 1)
      · have hle : b.val ≤ 8 - (r + 1) := by have := Fin.le_iff_val_le_val.mp hbc; omega
        have h1 := h.1
        simp only [hle, ↓reduceIte] at h1
        have hcEq : c = ⟨8 - (r + 1), by omega⟩ := Fin.ext heq
        rw [hcEq] at hcd ⊢
        exact splitLeafCheck_goD_sound l wArr wVec AArr AVec hw hA a b ⟨8 - (r + 1), by omega⟩
          8 (le_refl _) h1 d e (Nat.zero_le _) hcd hde
      · exact ih (by omega) h.2 c d e (by omega) hbc hcd hde

private theorem splitLeafCheck_goB_sound (l : ℕ)
    (wArr : Array Rat) (wVec : Vector ℚ 28)
    (AArr : Array (Array (Rat × Rat))) (AVec : Vector (Vector (ℚ × ℚ) 8) 28)
    (hw : ∀ p : Pair, wArr.getD p.val 0 = wVec[p.val])
    (hA : ∀ (p : Pair) (i : Port), (AArr.getD p.val #[]).getD i.val (0, 0) = AVec[p.val][i.val])
    (a : Port) :
    ∀ r ≤ 8,
      splitLeafCheck.goB loTable hiTable splitPairEnds splitBaseCosTable seedWords
        (Int.ofNat (2 * coeffScale)) (Circle.RadiusPrice.Tangent.need 8) l (price (priceID l))
        wArr AArr a.val r = true →
      ∀ b c d e : Port, 8 - r ≤ b.val → a ≤ b → b ≤ c → c ≤ d → d ≤ e →
        evalRow l wVec AVec (tuple a b c d e) = true := by
  intro r hr
  induction r with
  | zero => intro _ b _ _ _ hb _ _ _ _; omega
  | succ r ih =>
      intro h b c d e hb hab hbc hcd hde
      unfold splitLeafCheck.goB at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      by_cases heq : b.val = 8 - (r + 1)
      · have hle : a.val ≤ 8 - (r + 1) := by have := Fin.le_iff_val_le_val.mp hab; omega
        have h1 := h.1
        simp only [hle, ↓reduceIte] at h1
        have hbEq : b = ⟨8 - (r + 1), by omega⟩ := Fin.ext heq
        rw [hbEq] at hbc ⊢
        exact splitLeafCheck_goC_sound l wArr wVec AArr AVec hw hA a ⟨8 - (r + 1), by omega⟩
          8 (le_refl _) h1 c d e (Nat.zero_le _) hbc hcd hde
      · exact ih (by omega) h.2 b c d e (by omega) hab hbc hcd hde

private theorem splitLeafCheck_goA_sound (l : ℕ)
    (wArr : Array Rat) (wVec : Vector ℚ 28)
    (AArr : Array (Array (Rat × Rat))) (AVec : Vector (Vector (ℚ × ℚ) 8) 28)
    (hw : ∀ p : Pair, wArr.getD p.val 0 = wVec[p.val])
    (hA : ∀ (p : Pair) (i : Port), (AArr.getD p.val #[]).getD i.val (0, 0) = AVec[p.val][i.val]) :
    ∀ r ≤ 8,
      splitLeafCheck.goA loTable hiTable splitPairEnds splitBaseCosTable seedWords
        (Int.ofNat (2 * coeffScale)) (Circle.RadiusPrice.Tangent.need 8) l (price (priceID l))
        wArr AArr r = true →
      ∀ a b c d e : Port, 8 - r ≤ a.val → a ≤ b → b ≤ c → c ≤ d → d ≤ e →
        evalRow l wVec AVec (tuple a b c d e) = true := by
  intro r hr
  induction r with
  | zero => intro _ a _ _ _ _ ha _ _ _ _; omega
  | succ r ih =>
      intro h a b c d e ha hab hbc hcd hde
      unfold splitLeafCheck.goA at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      by_cases heq : a.val = 8 - (r + 1)
      · have haEq : a = ⟨8 - (r + 1), by omega⟩ := Fin.ext heq
        rw [haEq] at hab ⊢
        exact splitLeafCheck_goB_sound l wArr wVec AArr AVec hw hA ⟨8 - (r + 1), by omega⟩
          8 (le_refl _) h.1 b c d e (Nat.zero_le _) hab hbc hcd hde
      · exact ih (by omega) h.2 a b c d e (by omega) hab hbc hcd hde

private theorem splitLeafCheck_sound (l : ℕ) (VArr : Array (Array Rat)) (V : Cell)
    (hV : CellEq VArr V)
    (h : splitLeafCheck loTable hiTable splitPairEnds splitInsideTable splitBaseCosTable
      netWords modelWords seedWords
      (Rat.ofInt (Int.ofNat massScale)) (Int.ofNat (2 * coeffScale))
      (Circle.RadiusPrice.Tangent.need 8) l VArr = true) :
    leafCheck l V = true := by
  unfold splitLeafCheck at h
  dsimp only at h
  have hcp : Rat.divInt (Int.ofNat (netWords.getD (70 * ((modelWords.getD l 0).toNat % 18)) 0).toNat)
      ((netWords.getD (70 * ((modelWords.getD l 0).toNat % 18) + 1) 0).toNat : Int) =
      price (priceID l) := by
    unfold price word priceID
    rw [Rat.divInt_eq_div]
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.add_zero]
  let wArr : Array Rat := Array.ofFn (n := 28) fun p =>
    Rat.ofInt (Int.ofNat (netWords.getD (70 * ((modelWords.getD l 0).toNat % 18) + 42 + p.val) 0).toNat) /
      Rat.ofInt (Int.ofNat massScale)
  let wVec : Vector ℚ 28 := Vector.ofFn (conductance (priceID l))
  have hwArr : ∀ p : Pair, wArr.getD p.val 0 = wVec[p.val] := by
    intro p
    rw [getD_ofFn (n := 28) _ p 0]
    dsimp only [wVec]
    rw [Vector.getElem_ofFn]
    unfold conductance stiff word priceID
    rw [Rat.ofInt_eq_cast, Rat.ofInt_eq_cast]
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.add_assoc]
  let AArr : Array (Array (Rat × Rat)) := Array.ofFn (n := 28) fun p =>
    let ins := splitInsideTable.getD p.val #[]
    Array.ofFn (n := 8) fun i => (splitChance ins VArr i.val false, splitChance ins VArr i.val true)
  let AVec : Vector (Vector (ℚ × ℚ) 8) 28 :=
    Vector.ofFn (fun p : Pair => Vector.ofFn (fun i : Port => (chance V p i false, chance V p i true)))
  have hAArr : ∀ (p : Pair) (i : Port), (AArr.getD p.val #[]).getD i.val (0, 0) = AVec[p.val][i.val] := by
    intro p i
    rw [getD_ofFn (n := 28) _ p #[], getD_ofFn (n := 8) _ i (0, 0)]
    dsimp only [AVec]
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn,
      splitChance_eq p VArr V hV i false, splitChance_eq p VArr V hV i true]
  rw [hcp] at h
  unfold leafCheck
  exact decide_eq_true (fun a b c d e hab hbc hcd hde =>
    splitLeafCheck_goA_sound l wArr wVec AArr AVec hwArr hAArr 8 (le_refl _) h
      a b c d e (Nat.zero_le _) hab hbc hcd hde)

private theorem splitTestTree_sound (T : Tree) :
    ∀ (VArr : Array (Array Rat)) (V : Cell), CellEq VArr V →
      splitTestTree loTable hiTable splitPairEnds splitInsideTable splitBaseCosTable
        netWords modelWords seedWords
        (Rat.ofInt (Int.ofNat massScale)) (Int.ofNat (2 * coeffScale))
        (Circle.RadiusPrice.Tangent.need 8) (packTree T) VArr = true →
      test leafCheck T V = true := by
  induction T with
  | leaf l =>
      intro VArr V hV h
      simp only [packTree, splitTestTree] at h
      rw [test]
      exact splitLeafCheck_sound l VArr V hV h
  | branch a b L R ihL ihR =>
      intro VArr V hV h
      simp only [packTree, splitTestTree, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [test]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨fun hab => h.1.1 (congrArg Fin.val hab), ?_⟩, ?_⟩
      · exact ihL _ _ (splitChild_eq hV a b) h.1.2
      · exact ihR _ _ (splitChild_eq hV b a) h.2

private theorem splitTestTree_native :
    splitTestTree loTable hiTable splitPairEnds splitInsideTable splitBaseCosTable
      netWords modelWords seedWords
      (Rat.ofInt (Int.ofNat massScale)) (Int.ofNat (2 * coeffScale))
      (Circle.RadiusPrice.Tangent.need 8) (packTree Data.tree) splitRoot = true := by
  native_decide

private theorem allCells : test leafCheck Data.tree root = true :=
  splitTestTree_sound Data.tree splitRoot root splitRoot_eq splitTestTree_native

theorem locate_actual (x : Port → ℝ) (hn : ∀ i,0≤x i) (hs : ∑ i,x i=1) :
    ∃ l V,leafCheck l V=true ∧ Nonempty (Representation x V) := by
  obtain ⟨X⟩:=root_representation x hn hs
  exact locate leafCheck Data.tree root x X allCells

theorem accepted {l : ℕ} {V : Cell} (ok : leafCheck l V=true) (v : Index) {z : DiskCovering.N24.Lower.B15.Circle.V → Point}
    (F : RadialFrame 8 z) : 1+1/100000 ≤ Circle.RadiusPrice.Tangent.quad (conductance (priceID l)) (rounded V v) F.r := by
  let w := Vector.ofFn (conductance (priceID l))
  let A : Vector (Vector (ℚ × ℚ) 8) 28 :=
    Vector.ofFn (fun p : Pair => Vector.ofFn (fun i : Port => (chance V p i false, chance V p i true)))
  unfold leafCheck at ok
  dsimp only at ok
  have all : ∀ a b c d e : Port, a≤b → b≤c → c≤d → d≤e →
      evalRow l w A (tuple a b c d e) = true := of_decide_eq_true ok
  obtain ⟨ab,bc,cd,de⟩:=sorted_order v
  have val := all (sorted v 0) (sorted v 1) (sorted v 2) (sorted v 3) (sorted v 4) ab bc cd de
  have eq : tuple (sorted v 0) (sorted v 1) (sorted v 2) (sorted v 3) (sorted v 4)=sorted v := by
    funext j; fin_cases j <;> rfl
  rw [eq] at val
  unfold evalRow at val
  have passed := of_decide_eq_true val
  dsimp only [w, A] at passed
  have proj (p : Pair) (i : Port) (b : Bool) : (if b then chance V p i true else chance V p i false)=chance V p i b := by cases b <;> rfl
  simp only [Vector.getElem_ofFn, proj] at passed
  have co (p : Pair) : up (kernel (chance V p) (baseCos p) (List.ofFn (sorted v)) 0) =
      rounded V v p := congrArg up (sorted_cosine V p v)
  simp only [co] at passed
  obtain ⟨hp,hs,score⟩:=passed
  have hn (p : Pair) : (0:ℝ)≤conductance (priceID l) p := by unfold conductance; positivity
  have h:=Circle.RadiusPrice.Tangent.accepted (conductance (priceID l)) (rounded V v) hn F
    (fun i=>(reference l (sorted v))[i.val]) hp hs score
  norm_num at h ⊢
  exact h

noncomputable section
theorem upper (m : PriceID) (z : DiskCovering.N24.Lower.B15.Circle.V → Point) (hr : ∀ e,
    sqDist (z (rod 35 e).1) (z (rod 35 e).2)≤1) :
    ∑ p,(conductance m p:ℝ)*sqDist (z (anchor (pair p).1)) (z (anchor (pair p).2))≤1 := by
  obtain ⟨ck,wf,am⟩:=networks_ok m
  unfold netCheck at ck
  cases h : runIndices order (net (rod 35) (mass m)) with
  | none => simp [h] at ck
  | some out =>
    simp only [h] at ck
    have he : out=net portPair (stiff m) := funext fun i=>funext fun j=>(of_decide_eq_true ck) i j
    have b:=network_bound (rod 35) (mass m) (stiff m) z (show (0:ℝ)≤1 by norm_num) hr wf am h he
    have eq : (∑ p,(conductance m p:ℝ)*sqDist (z (anchor (pair p).1)) (z (anchor (pair p).2))) =
      (∑ p,(stiff m p:ℝ)*sqDist (z (anchor (pair p).1)) (z (anchor (pair p).2)))/(massScale:ℝ) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro p _
      dsimp [conductance]; push_cast; ring
    rw [eq]; apply (div_le_iff₀ (by norm_num [massScale])).mpr
    linarith
end

theorem rounded_ge (V : Cell) (v : Index) (p : Pair) : cosine V p v≤rounded V v p :=
  le_up _

end DiskCovering.N24.Lower.B15.Split
