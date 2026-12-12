module

public import DiskCovering.N24.Lower.B15.Stride.RadialCheck
meta import DiskCovering.N24.Lower.B15.Stride.RadialCheck

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride.RadialCost
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.N24.Lower.B15.Stride.Cells
open scoped BigOperators

def cellCheck (c : Cell) := (tuples (degree c) (m c) 0).all (sampleTest c)
def sectionTest (b : ℕ) := (List.finRange 32).all fun j=>
  if h : 32*b+j.val<2683 then cellCheck ⟨32*b+j.val,h⟩ else true
private structure EdgeInput (n : ℕ) where
  left : Fin n
  right : Fin n
  weight : Int
  classes : Nat
  coefficients : Array Int

private def edgeInputs (c : Cell) : Vector (EdgeInput (m c)) 28 :=
  Vector.ofFn (fun p : Pair =>
    ⟨lft c p, rgt c p, stiffness (cellModel c) p, pointer c p, (template c p).values⟩)

private def evaluatedEdges {n : ℕ} (data : Vector (EdgeInput n) 28)
    (β : List ℕ) : Vector (QEdge n) 28 :=
  Vector.ofFn (fun p : Pair =>
    let e := data[p.val]
    let k := rank (β.map (fun h => e.classes / 8^h % 8))
    ⟨e.left, e.right, e.weight, e.coefficients.getD k 0⟩)

private theorem evaluatedEdges_eq (c : Cell) (β : List ℕ) :
    evaluatedEdges (edgeInputs c) β = edges c β := by
  apply Vector.ext
  intro i hi
  simp only [evaluatedEdges, edgeInputs, edges, Vector.getElem_ofFn, ticks]
  rfl

private abbrev MatrixRows (n : ℕ) := Vector (Vector Int n) n

private def deposit {n : ℕ} (W : MatrixRows n) (a b : Fin n) (w : Int) : MatrixRows n :=
  let row := W[a.val]
  W.set a.val (row.set b.val (row[b.val] + w))

private theorem deposit_at {n : ℕ} (W : MatrixRows n) (a b i j : Fin n) (w : Int) :
    (deposit W a b w)[i.val][j.val] = W[i.val][j.val] + if i = a ∧ j = b then w else 0 := by
  by_cases hi : a.val = i.val <;> by_cases hj : b.val = j.val <;>
    simp [deposit, Fin.ext_iff, hi, hj, eq_comm]

private def accumulate {n : ℕ} : List (QEdge n) → MatrixRows n
  | [] => Vector.replicate n (Vector.replicate n 0)
  | e :: es =>
    let W := accumulate es
    let diag := e.w * cosUnit
    let cross := -(e.w * e.t)
    deposit (deposit (deposit (deposit W e.i e.i diag) e.j e.j diag) e.i e.j cross)
      e.j e.i cross

private theorem accumulate_at {n : ℕ} (es : List (QEdge n)) (i j : Fin n) :
    (accumulate es)[i.val][j.val] = (es.map (fun e => entry e i j)).sum := by
  induction es with
  | nil => simp [accumulate]
  | cons e es ih =>
    simp only [accumulate, deposit_at, ih, List.map_cons, List.sum_cons, entry]
    split_ifs <;> ring

@[noinline] private def gramTable {n : ℕ} (es : Vector (QEdge n) 28) : MatrixTable :=
  (accumulate (List.ofFn (fun p : Pair => es[p.val]))).toArray.map Vector.toArray

private theorem gramTable_eq {n : ℕ} (es : Vector (QEdge n) 28) :
    gramTable es = Array.ofFn (fun i : Fin n => Array.ofFn (gram es i)) := by
  have same : accumulate (List.ofFn (fun p : Pair => es[p.val])) =
      Vector.ofFn (fun i : Fin n => Vector.ofFn (gram es i)) := by
    apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    rw [accumulate_at _ ⟨i, hi⟩ ⟨j, hj⟩]
    simp only [Vector.getElem_ofFn, List.map_ofFn, List.sum_ofFn, Function.comp_def, gram]
  rw [gramTable, same]
  simp only [Vector.toArray_ofFn, Array.map_ofFn, Function.comp_def]

private def vertexDiff (c : Cell) (i : Port c) (h : ℕ) : ℚ :=
  vertex c h (i.val + 1) - vertex c h i.val

private structure CreditInput (n : ℕ) where
  base : ℚ
  multipliers : Vector ℚ n
  offsets : Vector ℚ n
  gaps : Vector (Vector ℚ n) n

private def creditInputs (c : Cell) : CreditInput (m c) where
  base := globalPrice c * (1 - (15 - (m c : ℚ)) * (78888 / 10^6))
  multipliers := Vector.ofFn (nu c)
  offsets := Vector.ofFn fun i : Port c => ((steps c i.val - 1 : ℕ) : ℚ) * (78888 / 10^6)
  gaps := Vector.ofFn fun i : Port c => Vector.ofFn fun h => vertexDiff c i h.val

private def gapAt (c : Cell) (data : CreditInput (m c)) (i : Port c) (h : ℕ) : ℚ :=
  if valid : h < m c then data.gaps[i.val][h] else vertexDiff c i h

private theorem gapAt_eq (c : Cell) (i : Port c) (h : ℕ) :
    gapAt c (creditInputs c) i h = vertexDiff c i h := by
  by_cases valid : h < m c <;> simp [gapAt, creditInputs, valid]

private def creditFrom (c : Cell) (data : CreditInput (m c)) (β : List ℕ) : ℚ :=
  data.base + ∑ i : Port c, data.multipliers[i.val] *
    ((β.map (gapAt c data i)).sum / (degree c : ℚ) - data.offsets[i.val])

private theorem creditFrom_eq (c : Cell) (β : List ℕ) :
    creditFrom c (creditInputs c) β = credit c β := by
  have same (i : Port c) : gapAt c (creditInputs c) i = vertexDiff c i := funext (gapAt_eq c i)
  simp only [creditFrom, same]
  simp only [creditInputs, Vector.getElem_ofFn, credit, gapSample, vertexDiff]
  rfl

@[noinline] private def sampleFrom (c : Cell) (data : Vector (EdgeInput (m c)) 28)
    (prices : Vector ℚ (m c)) (fees : CreditInput (m c)) (β : List ℕ) : Bool :=
  let A := gramTable (evaluatedEdges data β)
  positive (get (n := m c) A) && (seedWith c prices (creditFrom c fees β) A 23 (initial c)).isSome

private theorem sampleFrom_eq (c : Cell) (β : List ℕ) :
    sampleFrom c (edgeInputs c) (Vector.ofFn (price c)) (creditInputs c) β = sampleTest c β := by
  simp only [sampleFrom, evaluatedEdges_eq, gramTable_eq, creditFrom_eq, seedWith_eq, sampleTest, materialize]

@[noinline] private def cellFast (c : Cell) : Bool :=
  let data := edgeInputs c
  let prices := Vector.ofFn (price c)
  let fees := creditInputs c
  (tuples (degree c) (m c) 0).all (sampleFrom c data prices fees)

private theorem cellFast_eq (c : Cell) : cellFast c = cellCheck c := by
  have same : sampleFrom c (edgeInputs c) (Vector.ofFn (price c)) (creditInputs c) =
      sampleTest c := funext (sampleFrom_eq c)
  change (tuples (degree c) (m c) 0).all
      (sampleFrom c (edgeInputs c) (Vector.ofFn (price c)) (creditInputs c)) =
    (tuples (degree c) (m c) 0).all (sampleTest c)
  rw [same]

private def sectionFast (b : ℕ) : Bool := (List.finRange 32).all fun j =>
  if h : 32*b+j.val<2683 then cellFast ⟨32*b+j.val,h⟩ else true

set_option maxRecDepth 8192 in
private theorem fastParts : ∀ j : Fin 84, sectionFast j.val = true := by native_decide

private theorem parts (j : Fin 84) : sectionTest j.val = true := by
  simpa only [sectionFast, sectionTest, cellFast_eq] using fastParts j

private theorem coverage (c : Cell) : cellCheck c=true := by
  let b : Fin 84:=⟨c.val/32,by have:=c.isLt;omega⟩
  let j : Fin 32:=⟨c.val%32,by omega⟩
  have eq : 32*b.val+j.val=c.val := by dsimp [b,j];omega
  have h:=List.all_eq_true.mp (parts b) j (List.mem_finRange j)
  have inBounds : 32*b.val+j.val<2683 := by rw [eq];exact c.isLt
  change (if h : 32*b.val+j.val<2683 then cellCheck ⟨32*b.val+j.val,h⟩ else true)=true at h
  rw [dite_eq_left inBounds] at h
  simpa only [show (⟨32*b.val+j.val,inBounds⟩ : Cell)=c from Fin.ext eq] using h

noncomputable section

theorem sample (c : Cell) (β : List ℕ) (len : β.length=degree c) (cap : ∀ i∈β,i<m c)
    (r s : Port c→ℝ) (bins : ∀ i,∃ k : Bin,(floorR k:ℝ)≤r i ∧ s i≤(shareHi k:ℝ))
    (top : ∀ i,r i≤(RadiusData.top:ℝ)) :
    1<quadratic c β r-(∑ i,(price c i:ℝ)*s i)+(credit c β:ℝ) := by
  have sm:=sorted_mem _ _ β len cap
  have h:=checked_sample c (sorted β) (List.all_eq_true.mp (coverage c) _ sm) r s bins top
  have perm : (sorted β).Perm β:=List.mergeSort_perm β _
  simpa only [quadratic,co_perm c perm,credit_perm c perm] using h

end
end DiskCovering.N24.Lower.B15.Stride.RadialCost
