module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Matrix.SparseAccum
public import DiskCovering.Exact.Matrix.RationalLDL
public import DiskCovering.N26.Lower.Candidate.Curvature
public import DiskCovering.N26.Lower.NativeKernel
meta import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Matrix.SparseAccum
meta import DiskCovering.Exact.Matrix.RationalLDL
meta import DiskCovering.N26.Lower.Candidate.Curvature
meta import DiskCovering.N26.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.Hessian
open Geometry.Basic (length)
open Exact.Certificate.CompactStream

structure Mode where
  width : Nat
  positive : Nat
  negative : Nat
  cosine : Int
  sine : Int
  error : Int
  frequency : List (Nat × Int)
  deriving Inhabited, DecidableEq

structure Packet where
  safety : Int
  tables : Array (Int × Int)
  modes : List Mode
  deriving Inhabited, DecidableEq

def readEntry : Reader (Nat × Int) := fun c => do
  let (i,c) ← readNat c
  let (v,c) ← readInt c
  return ((i,v),c)

def readCell : Reader (Int × Int) := fun c => do
  let (v,c) ← readInt c
  let (w,c) ← readInt c
  return ((v,w),c)

def readMode : Reader Mode := fun c => do
  let (r,c) ← readNat c
  let (plus,c) ← readNat c
  let (minus,c) ← readNat c
  let (u,c) ← readInt c
  let (v,c) ← readInt c
  let (e,c) ← readInt c
  let (α,c) ← readList readEntry c
  return (⟨r,plus,minus,u,v,e,α⟩,c)

def readPacket : Reader Packet := fun c => do
  let (s,c) ← readInt c
  let (t,c) ← readMany readCell 75 c
  let (m,c) ← readList readMode c
  return (⟨s,t.toArray,m⟩,c)

def valid (p : Packet) : Bool :=
  decide (0 < p.safety ∧ p.tables.size = 75 ∧ p.modes.length = 7380) &&
  p.modes.all (fun m => decide ((m.width = 1 ∨ m.width = 2) ∧
    m.positive < 65536 ∧ m.negative < 65536 ∧ (m.positive &&& m.negative) = 0 ∧ 0 ≤ m.error) &&
    m.frequency.all (fun a => decide (a.1 < 16 ∧ a.2 ≠ 0)))

def scaleFor (p : Packet) (m : Mode) (k : List Nat) : Int :=
  let n := k.foldl (fun count i => count +
    (if m.positive.testBit i then 5 else 0) + (if m.negative.testBit i then 1 else 0)) 0
  let cs := p.tables.getD (25*m.width+n) (0,0)
  m.cosine*cs.1 + m.sine*cs.2 - m.error*10000000

def outer (m : Mode) (s : Int) : List (Nat × Int) :=
  let a := m.frequency.filter (fun v => decide (0 < v.1 ∧ v.1 < 16))
  a.flatMap fun i => a.map fun j => ((i.1-1)*15+(j.1-1),s*i.2*j.2)

def shift (p : Packet) : Array Int :=
  Array.ofFn (fun i : Fin 225 => if i.val%16 = 0 then -p.safety else 0)

def plainMatrix (p : Packet) (k : List Nat) : Array Int :=
  Exact.Matrix.SparseAccum.sparseFold (shift p) (p.modes.flatMap fun m => outer m (scaleFor p m k))

theorem plain_entry (p : Packet) (k : List Nat) (i j : Fin 15) :
    (plainMatrix p k).getD (15*i.val+j.val) 0 = (shift p).getD (15*i.val+j.val) 0 +
      Exact.Matrix.SparseAccum.sparseProjection (p.modes.flatMap fun m => outer m (scaleFor p m k))
        (15*i.val+j.val) := by
  apply Exact.Matrix.SparseAccum.sparseFold_read
  simp only [shift,Array.size_ofFn]
  have := i.isLt
  have := j.isLt
  omega

inductive Job
  | plain (k : List Nat)
  | elevated (a b j : Nat)
  deriving Inhabited, DecidableEq

def indices : List (List Nat) := (List.range 16).flatMap fun i =>
  (List.range (16-i)).flatMap fun d =>
    let j := i+d
    (List.range (16-j)).flatMap fun e =>
      let k := j+e
      (List.range (16-k)).map fun f => [i,j,k,k+f]

def inPair (k : List Nat) (a b : Nat) : Bool := k.all fun i => i == a || i == b

def jobs : List Job :=
  ((indices.filter fun k => !(inPair k 0 8 || inPair k 6 14)).map Job.plain) ++
  ((List.range 6).map (Job.elevated 0 8)) ++ ((List.range 6).map (Job.elevated 6 14))

theorem job_count : jobs.length = 3878 := by native_decide

def pairIndex (a b j : Nat) : List Nat := List.replicate (4-j) a ++ List.replicate j b

def jobMatrix (p : Packet) (job : Job) : Array Int :=
  match job with
  | .plain k => plainMatrix p k
  | .elevated a b j =>
    let left := if j < 5 then plainMatrix p (pairIndex a b j) else #[]
    let right := if 0 < j then plainMatrix p (pairIndex a b (j-1)) else #[]
    Array.ofFn fun i : Fin 225 =>
      ((5-j : Nat) : Int)*left.getD i.val 0 + (j : Int)*right.getD i.val 0

def rationalEntries (a : Array Int) : Matrix (Fin 15) (Fin 15) ℚ :=
  fun i j => (a.getD (15*i.val+j.val) 0 : ℚ)

def checkJob (p : Packet) (j : Job) : Bool :=
  let a := jobMatrix p j
  Exact.Matrix.RationalLDL.checkCached (rationalEntries a)

theorem checkJob_sound (p : Packet) (j : Job) (h : checkJob p j = true) :
    ((rationalEntries (jobMatrix p j)).map ((↑) : ℚ → ℝ)).PosDef := by
  apply Exact.Matrix.RationalLDL.check_sound
  rwa [← Exact.Matrix.RationalLDL.checkCached_eq]

def checkBlock (p : Packet) (start count : Nat) : Bool :=
  ((jobs.drop start).take count).all (checkJob p)

theorem block_sound (p : Packet) {start count : Nat} (h : checkBlock p start count = true)
    (j : Job) (hj : j ∈ (jobs.drop start).take count) :
    ((rationalEntries (jobMatrix p j)).map ((↑) : ℚ → ℝ)).PosDef :=
  checkJob_sound p j (List.all_eq_true.mp h j hj)

/-! ### Compiled NativeKernel bridges for `plainMatrix`, `checkJob`, and `checkBlock` -/

abbrev EncodedMode := Nat × Nat × Nat × Int × Int × Int × Array (Nat × Int)

def encodeMode (m : Mode) : EncodedMode :=
  (m.width, m.positive, m.negative, m.cosine, m.sine, m.error,
    (m.frequency.filter fun v => decide (0 < v.1 ∧ v.1 < 16)).toArray)

def encodeModes (p : Packet) : Array EncodedMode :=
  (p.modes.map encodeMode).toArray

private theorem sparseAdd_eq_set (acc : Array Int) (idx : Nat) (v : Int) :
    (if h : idx < acc.size then acc.set idx (acc[idx] + v) else acc) =
      Exact.Matrix.SparseAccum.sparseAdd acc idx v := by
  unfold Exact.Matrix.SparseAccum.sparseAdd
  by_cases h : idx < acc.size
  · simp only [h, ↓reduceDIte, ↓reduceIte, Array.set!_eq_setIfInBounds,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]
    unfold Array.setIfInBounds
    simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte, ↓reduceIte]

private theorem sparseFold_append (acc : Array Int) (xs ys : List (Nat × Int)) :
    Exact.Matrix.SparseAccum.sparseFold acc (xs ++ ys) =
      Exact.Matrix.SparseAccum.sparseFold (Exact.Matrix.SparseAccum.sparseFold acc xs) ys := by
  simp only [Exact.Matrix.SparseAccum.sparseFold, List.foldl_append]

private theorem hessianAccumOuterInner_eq (acc : Array Int) (s ci : Int) (rowOff : Nat)
    (freq : Array (Nat × Int)) (r : Nat) (hr : r ≤ freq.size) :
    DiskCovering.N26.Lower.NativeKernel.hessianAccumOuterInner acc s ci rowOff freq r =
      Exact.Matrix.SparseAccum.sparseFold acc
        ((freq.toList.drop (freq.size - r)).map fun j => (rowOff + (j.1 - 1), s * ci * j.2)) := by
  induction r generalizing acc with
  | zero =>
    have hnil : freq.toList.drop freq.size = [] := List.drop_eq_nil_of_le (by simp)
    simp only [DiskCovering.N26.Lower.NativeKernel.hessianAccumOuterInner, Nat.sub_zero, hnil, List.map_nil,
      Exact.Matrix.SparseAccum.sparseFold, List.foldl_nil]
  | succ r ih =>
    have hlt : freq.size - (r + 1) < freq.toList.length := by simp; omega
    have hlt' : freq.size - (r + 1) < freq.size := by omega
    have hdrop : freq.toList.drop (freq.size - (r + 1)) =
        freq[freq.size - (r + 1)] :: freq.toList.drop (freq.size - r) := by
      rw [List.drop_eq_getElem_cons hlt]
      simp only [Array.getElem_toList]
      congr 1
      rw [show freq.size - (r + 1) + 1 = freq.size - r by omega]
    rw [DiskCovering.N26.Lower.NativeKernel.hessianAccumOuterInner, hdrop, List.map_cons,
      Exact.Matrix.SparseAccum.sparseFold, List.foldl_cons, ← Exact.Matrix.SparseAccum.sparseFold, ih _ (by omega)]
    congr 1
    have hget : freq.getD (freq.size - (r + 1)) (0, 0) = freq[freq.size - (r + 1)] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some]
    dsimp only
    rw [hget, sparseAdd_eq_set]

private theorem hessianAccumOuterOuter_eq (acc : Array Int) (s : Int)
    (freq : Array (Nat × Int)) (r : Nat) (hr : r ≤ freq.size) :
    DiskCovering.N26.Lower.NativeKernel.hessianAccumOuterOuter acc s freq r =
      Exact.Matrix.SparseAccum.sparseFold acc
        ((freq.toList.drop (freq.size - r)).flatMap fun i =>
          freq.toList.map fun j => ((i.1 - 1) * 15 + (j.1 - 1), s * i.2 * j.2)) := by
  induction r generalizing acc with
  | zero =>
    have hnil : freq.toList.drop freq.size = [] := List.drop_eq_nil_of_le (by simp)
    simp only [DiskCovering.N26.Lower.NativeKernel.hessianAccumOuterOuter, Nat.sub_zero, hnil, List.flatMap_nil,
      Exact.Matrix.SparseAccum.sparseFold, List.foldl_nil]
  | succ r ih =>
    have hlt : freq.size - (r + 1) < freq.toList.length := by simp; omega
    have hlt' : freq.size - (r + 1) < freq.size := by omega
    have hdrop : freq.toList.drop (freq.size - (r + 1)) =
        freq[freq.size - (r + 1)] :: freq.toList.drop (freq.size - r) := by
      rw [List.drop_eq_getElem_cons hlt]
      simp only [Array.getElem_toList]
      congr 1
      rw [show freq.size - (r + 1) + 1 = freq.size - r by omega]
    rw [DiskCovering.N26.Lower.NativeKernel.hessianAccumOuterOuter, hdrop, List.flatMap_cons, sparseFold_append,
      ih _ (by omega)]
    congr 1
    have hget : freq.getD (freq.size - (r + 1)) (0, 0) = freq[freq.size - (r + 1)] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some]
    rw [hget, hessianAccumOuterInner_eq _ _ _ _ freq freq.size (le_refl _)]
    simp only [Nat.sub_self, List.drop_zero]

private theorem hessianPlainMatrixAux_eq (p : Packet) (k : List Nat) (r : Nat)
    (hr : r ≤ (encodeModes p).size) (acc : Array Int) :
    DiskCovering.N26.Lower.NativeKernel.hessianPlainMatrixAux p.tables (encodeModes p) k r acc =
      Exact.Matrix.SparseAccum.sparseFold acc
        ((p.modes.drop (p.modes.length - r)).flatMap fun m => outer m (scaleFor p m k)) := by
  have hsz : (encodeModes p).size = p.modes.length := by
    simp only [encodeModes, List.size_toArray, List.length_map]
  induction r generalizing acc with
  | zero =>
    have hnil : p.modes.drop p.modes.length = [] := List.drop_eq_nil_of_le (le_refl _)
    simp only [DiskCovering.N26.Lower.NativeKernel.hessianPlainMatrixAux, Nat.sub_zero, hnil, List.flatMap_nil,
      Exact.Matrix.SparseAccum.sparseFold, List.foldl_nil]
  | succ r ih =>
    have hhr : r + 1 ≤ p.modes.length := hsz ▸ hr
    have hlt : p.modes.length - (r + 1) < p.modes.length := by omega
    have hlt' : p.modes.length - (r + 1) < (encodeModes p).size := hsz ▸ hlt
    have hdrop : p.modes.drop (p.modes.length - (r + 1)) =
        p.modes[p.modes.length - (r + 1)] :: p.modes.drop (p.modes.length - r) := by
      rw [List.drop_eq_getElem_cons hlt]
      congr 1
      rw [show p.modes.length - (r + 1) + 1 = p.modes.length - r by omega]
    rw [DiskCovering.N26.Lower.NativeKernel.hessianPlainMatrixAux, hdrop, List.flatMap_cons, sparseFold_append,
      ih (by omega)]
    congr 1
    have hget : (encodeModes p).getD ((encodeModes p).size - (r + 1)) (0, 0, 0, 0, 0, 0, #[]) =
        encodeMode p.modes[p.modes.length - (r + 1)] := by
      rw [hsz, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt', Option.getD_some]
      simp only [encodeModes, List.getElem_toArray, List.getElem_map]
    rw [hget]
    have houter := hessianAccumOuterOuter_eq acc
      (scaleFor p p.modes[p.modes.length - (r + 1)] k)
      ((p.modes[p.modes.length - (r + 1)].frequency.filter fun v => decide (0 < v.1 ∧ v.1 < 16)).toArray)
      ((p.modes[p.modes.length - (r + 1)].frequency.filter fun v => decide (0 < v.1 ∧ v.1 < 16)).toArray.size)
      (le_refl _)
    simp only [Nat.sub_self, List.drop_zero] at houter
    exact houter

def plainMatrixFast (p : Packet) (k : List Nat) : Array Int :=
  DiskCovering.N26.Lower.NativeKernel.hessianPlainMatrix p.safety p.tables (encodeModes p) k

private theorem plainMatrixFast_eq (p : Packet) (k : List Nat) :
    plainMatrixFast p k = plainMatrix p k := by
  unfold plainMatrixFast DiskCovering.N26.Lower.NativeKernel.hessianPlainMatrix plainMatrix
  have hinit : (Array.ofFn (n := 225) fun i => if i.val % 16 == 0 then -p.safety else 0) = shift p := by
    unfold shift
    apply congrArg (@Array.ofFn _ 225)
    funext i
    by_cases h : i.val % 16 = 0
    · simp [h]
    · simp [h]
  rw [hinit, hessianPlainMatrixAux_eq p k (encodeModes p).size (le_refl _)]
  have hsz : (encodeModes p).size = p.modes.length := by
    simp only [encodeModes, List.size_toArray, List.length_map]
  rw [hsz, Nat.sub_self, List.drop_zero]

@[csimp] theorem plainMatrix_eq_fast : @plainMatrix = @plainMatrixFast := by
  funext p k
  exact (plainMatrixFast_eq p k).symm

private def RepLDL (st : Array (Array Rat) × Array Rat) (s : Exact.Matrix.RationalLDL.State 15) : Prop :=
  (∀ i j : Fin 15, (st.1.getD i.val #[]).getD j.val 0 = s.lower i j) ∧
  (∀ i : Fin 15, st.2.getD i.val 0 = s.pivots i)

private theorem array_ofFn_getD_val {α : Type*} {n : Nat} (f : Fin n → α) (d : α) (i : Fin n) :
    (Array.ofFn f).getD i.val d = f i := by
  have hi : i.val < (Array.ofFn f).size := by simp [i.isLt]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some, Array.getElem_ofFn]

private theorem finRange_drop_cons (N r : Nat) (hr : r + 1 ≤ N) :
    (List.finRange N).drop (N - (r + 1)) =
      ⟨N - (r + 1), by omega⟩ :: (List.finRange N).drop (N - r) := by
  have hlt : N - (r + 1) < (List.finRange N).length := by simp; omega
  rw [List.drop_eq_getElem_cons hlt, List.getElem_finRange]
  congr 1
  congr 1
  omega

private theorem rat_foldl_shift (f : Fin 15 → Rat) (xs : List (Fin 15)) (x : Rat) :
    xs.foldl (fun a j => a + f j) x = x + xs.foldl (fun a j => a + f j) 0 := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, zero_add, ih (x + f y), ih (f y), add_assoc]

private theorem sum_fin_lt_eq_foldl (f : Fin 15 → Rat) (k : Nat) (hk : k ≤ 15) :
    (∑ j : Fin 15, if j.val < k then f j else 0) =
      ((List.finRange 15).take k).foldl (fun a j => a + f j) 0 := by
  have hfold_sum : ∀ (xs : List (Fin 15)) (acc : Rat),
      xs.foldl (fun a j => a + f j) acc = acc + (xs.map f).sum := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons y ys ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]
  rw [hfold_sum, zero_add, Fin.sum_univ_def]
  have hsplit : (List.finRange 15) = (List.finRange 15).take k ++ (List.finRange 15).drop k :=
    (List.take_append_drop k (List.finRange 15)).symm
  conv_lhs => rw [hsplit, List.map_append, List.sum_append]
  have hleft : ((List.finRange 15).take k).map (fun j : Fin 15 => if j.val < k then f j else 0) =
      ((List.finRange 15).take k).map f := by
    apply List.map_congr_left
    intro j hj
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hj
    have hidx1 : idx < k := by
      rw [List.length_take, List.length_finRange] at hidx
      omega
    have hval : ((List.finRange 15).take k)[idx].val = idx := by
      rw [List.getElem_take, List.getElem_finRange]; rfl
    rw [hval, ite_eq_left hidx1]
  have hright : (((List.finRange 15).drop k).map (fun j : Fin 15 => if j.val < k then f j else 0)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hj
    have hval : ((List.finRange 15).drop k)[idx].val = k + idx := by
      rw [List.getElem_drop, List.getElem_finRange]; rfl
    rw [hval, ite_eq_right (by omega)]
  rw [hleft, hright, add_zero]

private theorem ldlSumPivotAux_eq {st : Array (Array Rat) × Array Rat} {s : Exact.Matrix.RationalLDL.State 15}
    (hrep : RepLDL st s) (k : Fin 15) (r : Nat) (hr : r ≤ k.val) (acc : Rat) :
    DiskCovering.N26.Lower.NativeKernel.ldlSumPivotAux st.1 st.2 k.val r acc =
      acc + (((List.finRange 15).drop (k.val - r)).take r).foldl
        (fun a j => a + s.lower k j * s.lower k j * s.pivots j) 0 := by
  induction r generalizing acc with
  | zero => simp [DiskCovering.N26.Lower.NativeKernel.ldlSumPivotAux]
  | succ r ih =>
    have hlt : k.val - (r + 1) < (List.finRange 15).length := by simp; have := k.isLt; omega
    have hdrop : (List.finRange 15).drop (k.val - (r + 1)) =
        ⟨k.val - (r + 1), by have := k.isLt; omega⟩ :: (List.finRange 15).drop (k.val - r) := by
      rw [List.drop_eq_getElem_cons hlt, List.getElem_finRange]
      congr 1; congr 1; omega
    rw [DiskCovering.N26.Lower.NativeKernel.ldlSumPivotAux, hdrop, List.take_succ_cons, List.foldl_cons, zero_add]
    have hterm : ((st.1.getD k.val #[]).getD (k.val - (r + 1)) 0 *
        (st.1.getD k.val #[]).getD (k.val - (r + 1)) 0 * st.2.getD (k.val - (r + 1)) 0) =
        s.lower k ⟨k.val - (r + 1), by have := k.isLt; omega⟩ *
        s.lower k ⟨k.val - (r + 1), by have := k.isLt; omega⟩ *
        s.pivots ⟨k.val - (r + 1), by have := k.isLt; omega⟩ := by
      rw [hrep.1 k ⟨k.val - (r + 1), by have := k.isLt; omega⟩,
          hrep.2 ⟨k.val - (r + 1), by have := k.isLt; omega⟩]
    rw [hterm, ih (by omega)]
    rw [rat_foldl_shift (fun j => s.lower k j * s.lower k j * s.pivots j) _
      (s.lower k ⟨k.val - (r + 1), by have := k.isLt; omega⟩ *
       s.lower k ⟨k.val - (r + 1), by have := k.isLt; omega⟩ *
       s.pivots ⟨k.val - (r + 1), by have := k.isLt; omega⟩), add_assoc]

private theorem ldlSumOffAux_eq {st : Array (Array Rat) × Array Rat} {s : Exact.Matrix.RationalLDL.State 15}
    (hrep : RepLDL st s) (i k : Fin 15) (r : Nat) (hr : r ≤ k.val) (acc : Rat) :
    DiskCovering.N26.Lower.NativeKernel.ldlSumOffAux st.1 st.2 i.val k.val r acc =
      acc + (((List.finRange 15).drop (k.val - r)).take r).foldl
        (fun a j => a + s.lower i j * s.lower k j * s.pivots j) 0 := by
  induction r generalizing acc with
  | zero => simp [DiskCovering.N26.Lower.NativeKernel.ldlSumOffAux]
  | succ r ih =>
    have hlt : k.val - (r + 1) < (List.finRange 15).length := by simp; have := k.isLt; omega
    have hdrop : (List.finRange 15).drop (k.val - (r + 1)) =
        ⟨k.val - (r + 1), by have := k.isLt; omega⟩ :: (List.finRange 15).drop (k.val - r) := by
      rw [List.drop_eq_getElem_cons hlt, List.getElem_finRange]
      congr 1; congr 1; omega
    rw [DiskCovering.N26.Lower.NativeKernel.ldlSumOffAux, hdrop, List.take_succ_cons, List.foldl_cons, zero_add]
    have hterm : ((st.1.getD i.val #[]).getD (k.val - (r + 1)) 0 *
        (st.1.getD k.val #[]).getD (k.val - (r + 1)) 0 * st.2.getD (k.val - (r + 1)) 0) =
        s.lower i ⟨k.val - (r + 1), by have := k.isLt; omega⟩ *
        s.lower k ⟨k.val - (r + 1), by have := k.isLt; omega⟩ *
        s.pivots ⟨k.val - (r + 1), by have := k.isLt; omega⟩ := by
      rw [hrep.1 i ⟨k.val - (r + 1), by have := k.isLt; omega⟩,
          hrep.1 k ⟨k.val - (r + 1), by have := k.isLt; omega⟩,
          hrep.2 ⟨k.val - (r + 1), by have := k.isLt; omega⟩]
    rw [hterm, ih (by omega)]
    rw [rat_foldl_shift (fun j => s.lower i j * s.lower k j * s.pivots j) _
      (s.lower i ⟨k.val - (r + 1), by have := k.isLt; omega⟩ *
       s.lower k ⟨k.val - (r + 1), by have := k.isLt; omega⟩ *
       s.pivots ⟨k.val - (r + 1), by have := k.isLt; omega⟩), add_assoc]

private theorem ldlStep15_rep (a : Array Int) {st : Array (Array Rat) × Array Rat}
    {s : Exact.Matrix.RationalLDL.State 15} (hrep : RepLDL st s) (k : Fin 15) :
    let A : Array Rat := Array.ofFn (n := 225) fun idx => Rat.ofInt (a.getD idx.val 0)
    RepLDL (DiskCovering.N26.Lower.NativeKernel.ldlStep15 A st k.val) (Exact.Matrix.RationalLDL.step (rationalEntries a) s k) := by
  intro A
  have hA : ∀ i j : Fin 15, A.getD (15 * i.val + j.val) 0 = rationalEntries a i j := by
    intro i j
    have hij : 15 * i.val + j.val < 225 := by have := i.isLt; have := j.isLt; omega
    exact array_ofFn_getD_val (fun idx : Fin 225 => Rat.ofInt (a.getD idx.val 0)) 0 ⟨15 * i.val + j.val, hij⟩
  have hpiv : A.getD (15 * k.val + k.val) 0 - DiskCovering.N26.Lower.NativeKernel.ldlSumPivotAux st.1 st.2 k.val k.val 0 =
      rationalEntries a k k - ∑ j : Fin 15, if j.val < k.val then s.lower k j * s.lower k j * s.pivots j else 0 := by
    rw [hA k k, ldlSumPivotAux_eq hrep k k.val (le_refl _), Nat.sub_self, List.drop_zero, zero_add,
      sum_fin_lt_eq_foldl _ k.val (Nat.le_of_lt k.isLt)]
  constructor
  · intro i j
    unfold DiskCovering.N26.Lower.NativeKernel.ldlStep15 Exact.Matrix.RationalLDL.step
    dsimp only
    rw [array_ofFn_getD_val, array_ofFn_getD_val]
    by_cases hjk : j = k
    · subst hjk
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hik : i = j
      · subst hik; simp only [beq_self_eq_true, ↓reduceIte]
      · have hikb : (i.val == j.val) = false := beq_false_of_ne (fun h => hik (Fin.ext h))
        simp only [hik, hikb, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : j < i
        · have hlt' : j.val < i.val := hlt
          simp only [hlt, hlt', ↓reduceIte]
          have hoff : A.getD (15 * i.val + j.val) 0 - DiskCovering.N26.Lower.NativeKernel.ldlSumOffAux st.1 st.2 i.val j.val j.val 0 =
              rationalEntries a i j - ∑ t : Fin 15, if t.val < j.val then s.lower i t * s.lower j t * s.pivots t else 0 := by
            rw [hA i j, ldlSumOffAux_eq hrep i j j.val (le_refl _), Nat.sub_self,
              List.drop_zero, zero_add, sum_fin_lt_eq_foldl _ j.val (Nat.le_of_lt j.isLt)]
          rw [hpiv, hoff]
        · have hlt' : ¬ j.val < i.val := hlt
          simp only [hlt, hlt', ↓reduceIte]
    · have hjkb : (j.val == k.val) = false := beq_false_of_ne (fun h => hjk (Fin.ext h))
      simp only [hjk, hjkb, Bool.false_eq_true, ↓reduceIte, hrep.1 i j]
  · intro i
    unfold DiskCovering.N26.Lower.NativeKernel.ldlStep15 Exact.Matrix.RationalLDL.step
    dsimp only
    rw [array_ofFn_getD_val]
    by_cases hik : i = k
    · subst hik
      simp only [beq_self_eq_true, ↓reduceIte, Function.update_self, hpiv]
    · have hikb : (i.val == k.val) = false := beq_false_of_ne (fun h => hik (Fin.ext h))
      simp only [hikb, Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hik, hrep.2 i]

private theorem ldlRun15Aux_rep (a : Array Int) (r : Nat) (hr : r ≤ 15) :
    let A : Array Rat := Array.ofFn (n := 225) fun idx => Rat.ofInt (a.getD idx.val 0)
    ∀ st, RepLDL st (Exact.Matrix.RationalLDL.run (rationalEntries a) (15 - r)) →
      RepLDL (DiskCovering.N26.Lower.NativeKernel.ldlRun15Aux A r st) (Exact.Matrix.RationalLDL.run (rationalEntries a) 15) := by
  intro A
  induction r with
  | zero =>
    intro st hrep
    simpa [DiskCovering.N26.Lower.NativeKernel.ldlRun15Aux] using hrep
  | succ r ih =>
    intro st hrep
    rw [DiskCovering.N26.Lower.NativeKernel.ldlRun15Aux]
    apply ih (by omega)
    have hlt : 15 - (r + 1) < 15 := by omega
    have hstep := ldlStep15_rep a hrep ⟨15 - (r + 1), hlt⟩
    have heq : 15 - r = (15 - (r + 1)) + 1 := by omega
    rw [heq, Exact.Matrix.RationalLDL.run, dite_eq_left hlt]
    exact hstep

private theorem ldlFactorSumAux_eq {st : Array (Array Rat) × Array Rat} {s : Exact.Matrix.RationalLDL.State 15}
    (hrep : RepLDL st s) (i j : Fin 15) (r : Nat) (hr : r ≤ 15) (acc : Rat) :
    DiskCovering.N26.Lower.NativeKernel.ldlFactorSumAux st.1 st.2 i.val j.val r acc =
      acc + (((List.finRange 15).drop (15 - r)).map fun k => s.lower i k * s.pivots k * s.lower j k).sum := by
  induction r generalizing acc with
  | zero =>
    have hnil : (List.finRange 15).drop 15 = [] := List.drop_eq_nil_of_le (by simp)
    simp only [DiskCovering.N26.Lower.NativeKernel.ldlFactorSumAux, Nat.sub_zero, hnil, List.map_nil, List.sum_nil, add_zero]
  | succ r ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.ldlFactorSumAux, finRange_drop_cons 15 r hr, List.map_cons, List.sum_cons, ih (by omega)]
    set k : Fin 15 := ⟨15 - (r + 1), by omega⟩
    dsimp only
    rw [hrep.1 i k, hrep.1 j k, hrep.2 k]
    by_cases h1 : s.lower i k = 0
    · simp only [h1, beq_self_eq_true, ↓reduceIte, zero_mul, add_zero, zero_add]
    · have h1b : (s.lower i k == 0) = false := beq_false_of_ne h1
      by_cases h2 : s.lower j k = 0
      · simp only [h1b, h2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, zero_add]
      · have h2b : (s.lower j k == 0) = false := beq_false_of_ne h2
        simp only [h1b, h2b, Bool.false_eq_true, ↓reduceIte, add_assoc]

private theorem ldlCheckUnitLowerRowAux_eq {st : Array (Array Rat) × Array Rat}
    {s : Exact.Matrix.RationalLDL.State 15} (hrep : RepLDL st s) (i : Fin 15) (r : Nat) (hr : r ≤ 15) :
    DiskCovering.N26.Lower.NativeKernel.ldlCheckUnitLowerRowAux st.1 i.val r =
      ((List.finRange 15).drop (15 - r)).all fun j =>
        if i = j then decide (s.lower i j = 1)
        else if i < j then decide (s.lower i j = 0)
        else true := by
  induction r with
  | zero =>
    have hnil : (List.finRange 15).drop 15 = [] := List.drop_eq_nil_of_le (by simp)
    simp only [DiskCovering.N26.Lower.NativeKernel.ldlCheckUnitLowerRowAux, Nat.sub_zero, hnil, List.all_nil]
  | succ r ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.ldlCheckUnitLowerRowAux, finRange_drop_cons 15 r hr, List.all_cons]
    set j : Fin 15 := ⟨15 - (r + 1), by omega⟩
    have hfirst : (if (i.val == j.val) then (st.1.getD i.val #[]).getD j.val 0 == 1
        else if i.val < j.val then (st.1.getD i.val #[]).getD j.val 0 == 0 else true) =
        (if i = j then decide (s.lower i j = 1) else if i < j then decide (s.lower i j = 0) else true) := by
      rw [hrep.1 i j]
      by_cases hij : i = j
      · subst hij
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      · have hijb : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
        simp only [hij, hijb, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : i < j
        · have hlt' : i.val < j.val := hlt
          simp only [hlt, hlt', ↓reduceIte]
          rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
        · have hlt' : ¬ i.val < j.val := hlt
          simp only [hlt, hlt', ↓reduceIte]
    exact congrArg₂ Bool.and hfirst (ih (by omega))

private theorem ldlCheckUnitLowerAux_eq {st : Array (Array Rat) × Array Rat}
    {s : Exact.Matrix.RationalLDL.State 15} (hrep : RepLDL st s) (r : Nat) (hr : r ≤ 15) :
    DiskCovering.N26.Lower.NativeKernel.ldlCheckUnitLowerAux st.1 r =
      ((List.finRange 15).drop (15 - r)).all fun i =>
        (List.finRange 15).all fun j =>
          if i = j then decide (s.lower i j = 1)
          else if i < j then decide (s.lower i j = 0)
          else true := by
  induction r with
  | zero =>
    have hnil : (List.finRange 15).drop 15 = [] := List.drop_eq_nil_of_le (by simp)
    simp only [DiskCovering.N26.Lower.NativeKernel.ldlCheckUnitLowerAux, Nat.sub_zero, hnil, List.all_nil]
  | succ r ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.ldlCheckUnitLowerAux, finRange_drop_cons 15 r hr, List.all_cons]
    have hrow := ldlCheckUnitLowerRowAux_eq hrep ⟨15 - (r + 1), by omega⟩ 15 (le_refl 15)
    simp only [Nat.sub_self, List.drop_zero] at hrow
    exact congrArg₂ Bool.and hrow (ih (by omega))

private theorem ldlCheckFactorRowAux_eq (a : Array Int) (A : Array Rat)
    (hA : ∀ i j : Fin 15, A.getD (15 * i.val + j.val) 0 = rationalEntries a i j)
    {st : Array (Array Rat) × Array Rat}
    {s : Exact.Matrix.RationalLDL.State 15} (hrep : RepLDL st s) (i : Fin 15) (r : Nat) (hr : r ≤ 15) :
    DiskCovering.N26.Lower.NativeKernel.ldlCheckFactorRowAux A st.1 st.2 i.val r =
      ((List.finRange 15).drop (15 - r)).all fun j =>
        decide (rationalEntries a i j =
          ((List.finRange 15).map fun k => s.lower i k * s.pivots k * s.lower j k).sum) := by
  induction r with
  | zero =>
    have hnil : (List.finRange 15).drop 15 = [] := List.drop_eq_nil_of_le (by simp)
    simp only [DiskCovering.N26.Lower.NativeKernel.ldlCheckFactorRowAux, Nat.sub_zero, hnil, List.all_nil]
  | succ r ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.ldlCheckFactorRowAux, finRange_drop_cons 15 r hr, List.all_cons]
    have hfirst : (A.getD (15 * i.val + (15 - (r + 1))) 0 ==
        DiskCovering.N26.Lower.NativeKernel.ldlFactorSumAux st.1 st.2 i.val (15 - (r + 1)) 15 0) =
        decide (rationalEntries a i ⟨15 - (r + 1), by omega⟩ =
          ((List.finRange 15).map fun k =>
            s.lower i k * s.pivots k * s.lower ⟨15 - (r + 1), by omega⟩ k).sum) := by
      rw [hA i ⟨15 - (r + 1), by omega⟩,
        ldlFactorSumAux_eq hrep i ⟨15 - (r + 1), by omega⟩ 15 (le_refl 15) 0,
        Nat.sub_self, List.drop_zero, zero_add, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact congrArg₂ Bool.and hfirst (ih (by omega))

private theorem ldlCheckFactorAux_eq (a : Array Int) (A : Array Rat)
    (hA : ∀ i j : Fin 15, A.getD (15 * i.val + j.val) 0 = rationalEntries a i j)
    {st : Array (Array Rat) × Array Rat}
    {s : Exact.Matrix.RationalLDL.State 15} (hrep : RepLDL st s) (r : Nat) (hr : r ≤ 15) :
    DiskCovering.N26.Lower.NativeKernel.ldlCheckFactorAux A st.1 st.2 r =
      ((List.finRange 15).drop (15 - r)).all fun i =>
        (List.finRange 15).all fun j =>
          decide (rationalEntries a i j =
            ((List.finRange 15).map fun k => s.lower i k * s.pivots k * s.lower j k).sum) := by
  induction r with
  | zero =>
    have hnil : (List.finRange 15).drop 15 = [] := List.drop_eq_nil_of_le (by simp)
    simp only [DiskCovering.N26.Lower.NativeKernel.ldlCheckFactorAux, Nat.sub_zero, hnil, List.all_nil]
  | succ r ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.ldlCheckFactorAux, finRange_drop_cons 15 r hr, List.all_cons]
    have hrow := ldlCheckFactorRowAux_eq a A hA hrep ⟨15 - (r + 1), by omega⟩ 15 (le_refl 15)
    simp only [Nat.sub_self, List.drop_zero] at hrow
    exact congrArg₂ Bool.and hrow (ih (by omega))

private theorem ldlCheckPivotsAux_eq {st : Array (Array Rat) × Array Rat}
    {s : Exact.Matrix.RationalLDL.State 15} (hrep : RepLDL st s) (r : Nat) (hr : r ≤ 15) :
    DiskCovering.N26.Lower.NativeKernel.ldlCheckPivotsAux st.2 r =
      ((List.finRange 15).drop (15 - r)).all fun i => decide (0 < s.pivots i) := by
  induction r with
  | zero =>
    have hnil : (List.finRange 15).drop 15 = [] := List.drop_eq_nil_of_le (by simp)
    simp only [DiskCovering.N26.Lower.NativeKernel.ldlCheckPivotsAux, Nat.sub_zero, hnil, List.all_nil]
  | succ r ih =>
    rw [DiskCovering.N26.Lower.NativeKernel.ldlCheckPivotsAux, finRange_drop_cons 15 r hr, List.all_cons]
    have hfirst : decide ((0 : Rat) < st.2.getD (15 - (r + 1)) 0) =
        decide (0 < s.pivots ⟨15 - (r + 1), by omega⟩) := by
      rw [hrep.2 ⟨15 - (r + 1), by omega⟩]
    exact congrArg₂ Bool.and hfirst (ih (by omega))

private theorem ldlCheck15_eq (a : Array Int) :
    DiskCovering.N26.Lower.NativeKernel.ldlCheck15 a = Exact.Matrix.RationalLDL.checkCached (rationalEntries a) := by
  rw [Exact.Matrix.RationalLDL.checkCached_eq]
  unfold DiskCovering.N26.Lower.NativeKernel.ldlCheck15 Exact.Matrix.RationalLDL.check Exact.Matrix.RationalLDL.final
  dsimp only
  have hA : ∀ i j : Fin 15,
      (Array.ofFn (n := 225) fun idx => Rat.ofInt (a.getD idx.val 0)).getD (15 * i.val + j.val) 0 =
        rationalEntries a i j := by
    intro i j
    have hij : 15 * i.val + j.val < 225 := by have := i.isLt; have := j.isLt; omega
    exact array_ofFn_getD_val (fun idx : Fin 225 => Rat.ofInt (a.getD idx.val 0)) 0 ⟨15 * i.val + j.val, hij⟩
  have hinit : RepLDL
      (Array.ofFn (n := 15) fun i => Array.ofFn (n := 15) fun j => if i.val == j.val then (1 : Rat) else 0,
       Array.replicate 15 (0 : Rat))
      (Exact.Matrix.RationalLDL.run (rationalEntries a) 0) := by
    constructor
    · intro i j
      rw [array_ofFn_getD_val, array_ofFn_getD_val]
      change (if i.val == j.val then (1 : Rat) else 0) = (1 : Matrix (Fin 15) (Fin 15) ℚ) i j
      rw [Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hijb : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
        simp [hij, hijb]
    · intro i
      have hi : i.val < (Array.replicate 15 (0 : Rat)).size := by simp [i.isLt]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some,
        Array.getElem_replicate]
      rfl
  have hrep := ldlRun15Aux_rep a 15 (le_refl 15) _ hinit
  have h1 : DiskCovering.N26.Lower.NativeKernel.ldlCheckUnitLowerAux
      (DiskCovering.N26.Lower.NativeKernel.ldlRun15Aux
        (Array.ofFn (n := 225) fun idx => Rat.ofInt (a.getD idx.val 0)) 15
        (Array.ofFn (n := 15) fun i => Array.ofFn (n := 15) fun j => if i.val == j.val then 1 else 0,
         Array.replicate 15 0)).1 15 =
      Exact.Matrix.FiniteMatrixCertificate.unitLowerCheck (Exact.Matrix.RationalLDL.run (rationalEntries a) 15).lower := by
    rw [ldlCheckUnitLowerAux_eq hrep 15 (le_refl 15), Nat.sub_self, List.drop_zero,
      Bool.eq_iff_iff, Exact.Matrix.FiniteMatrixCertificate.unitLowerCheck_eq_true_iff]
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Exact.Matrix.FiniteMatrixCertificate.UnitLower]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · have hi := h i i
        simp only [↓reduceIte, decide_eq_true_eq] at hi
        exact hi
      · have hne : i ≠ j := ne_of_lt hij
        have hij' := h i j
        simp only [hne, hij, ↓reduceIte, decide_eq_true_eq] at hij'
        exact hij'
    · rintro ⟨hdiag, hup⟩ i j
      by_cases hij : i = j
      · subst hij; simp [hdiag]
      · simp only [hij, ↓reduceIte]
        by_cases hlt : i < j
        · simp [hlt, hup i j hlt]
        · simp [hlt]
  have h2 : DiskCovering.N26.Lower.NativeKernel.ldlCheckFactorAux
      (Array.ofFn (n := 225) fun idx => Rat.ofInt (a.getD idx.val 0))
      (DiskCovering.N26.Lower.NativeKernel.ldlRun15Aux
        (Array.ofFn (n := 225) fun idx => Rat.ofInt (a.getD idx.val 0)) 15
        (Array.ofFn (n := 15) fun i => Array.ofFn (n := 15) fun j => if i.val == j.val then 1 else 0,
         Array.replicate 15 0)).1
      (DiskCovering.N26.Lower.NativeKernel.ldlRun15Aux
        (Array.ofFn (n := 225) fun idx => Rat.ofInt (a.getD idx.val 0)) 15
        (Array.ofFn (n := 15) fun i => Array.ofFn (n := 15) fun j => if i.val == j.val then 1 else 0,
         Array.replicate 15 0)).2 15 =
      Exact.Matrix.FiniteMatrixCertificate.matrixEqb (rationalEntries a)
        ((Exact.Matrix.RationalLDL.run (rationalEntries a) 15).lower *
          Matrix.diagonal (Exact.Matrix.RationalLDL.run (rationalEntries a) 15).pivots *
          (Exact.Matrix.RationalLDL.run (rationalEntries a) 15).lower.transpose) := by
    rw [ldlCheckFactorAux_eq a _ hA hrep 15 (le_refl 15), Nat.sub_self, List.drop_zero,
      Bool.eq_iff_iff, Exact.Matrix.FiniteMatrixCertificate.matrixEqb_eq_true_iff]
    simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
    constructor
    · intro h
      ext i j
      simpa only [← Fin.sum_univ_def, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true] using h i j
    · intro h i j
      have hij := congrFun (congrFun h i) j
      simpa only [← Fin.sum_univ_def, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true] using hij
  have h3 : DiskCovering.N26.Lower.NativeKernel.ldlCheckPivotsAux
      (DiskCovering.N26.Lower.NativeKernel.ldlRun15Aux
        (Array.ofFn (n := 225) fun idx => Rat.ofInt (a.getD idx.val 0)) 15
        (Array.ofFn (n := 15) fun i => Array.ofFn (n := 15) fun j => if i.val == j.val then 1 else 0,
         Array.replicate 15 0)).2 15 =
      Exact.Matrix.FiniteMatrixCertificate.allFin (fun i : Fin 15 => 0 < (Exact.Matrix.RationalLDL.run (rationalEntries a) 15).pivots i) := by
    rw [ldlCheckPivotsAux_eq hrep 15 (le_refl 15), Nat.sub_self, List.drop_zero,
      Bool.eq_iff_iff, Exact.Matrix.FiniteMatrixCertificate.allFin_eq_true_iff]
    simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  rw [h1, h2, h3]

def jobMatrixWithModes (p : Packet) (modes : Array EncodedMode) (job : Job) : Array Int :=
  match job with
  | .plain k => DiskCovering.N26.Lower.NativeKernel.hessianPlainMatrix p.safety p.tables modes k
  | .elevated a b j =>
    let left := if j < 5 then DiskCovering.N26.Lower.NativeKernel.hessianPlainMatrix p.safety p.tables modes (pairIndex a b j) else #[]
    let right := if 0 < j then DiskCovering.N26.Lower.NativeKernel.hessianPlainMatrix p.safety p.tables modes (pairIndex a b (j-1)) else #[]
    Array.ofFn fun i : Fin 225 =>
      ((5-j : Nat) : Int)*left.getD i.val 0 + (j : Int)*right.getD i.val 0

private theorem jobMatrixWithModes_eq (p : Packet) (job : Job) :
    jobMatrixWithModes p (encodeModes p) job = jobMatrix p job := by
  cases job with
  | plain k => exact plainMatrixFast_eq p k
  | elevated a b j =>
    simp only [jobMatrixWithModes, jobMatrix]
    have hl : DiskCovering.N26.Lower.NativeKernel.hessianPlainMatrix p.safety p.tables (encodeModes p) (pairIndex a b j) =
        plainMatrix p (pairIndex a b j) := plainMatrixFast_eq p _
    have hr : DiskCovering.N26.Lower.NativeKernel.hessianPlainMatrix p.safety p.tables (encodeModes p) (pairIndex a b (j - 1)) =
        plainMatrix p (pairIndex a b (j - 1)) := plainMatrixFast_eq p _
    rw [hl, hr]

def checkJobFast (p : Packet) (j : Job) : Bool :=
  DiskCovering.N26.Lower.NativeKernel.ldlCheck15 (jobMatrix p j)

@[csimp] theorem checkJob_eq_fast : @checkJob = @checkJobFast := by
  funext p j
  unfold checkJob checkJobFast
  exact (ldlCheck15_eq (jobMatrix p j)).symm

def checkBlockFast (p : Packet) (start count : Nat) : Bool :=
  let modes := encodeModes p
  ((jobs.drop start).take count).all fun j =>
    DiskCovering.N26.Lower.NativeKernel.ldlCheck15 (jobMatrixWithModes p modes j)

@[csimp] theorem checkBlock_eq_fast : @checkBlock = @checkBlockFast := by
  funext p start count
  unfold checkBlock checkBlockFast
  dsimp only
  apply congrArg (fun f => ((jobs.drop start).take count).all f)
  funext j
  rw [jobMatrixWithModes_eq, checkJob, ldlCheck15_eq]

end DiskCovering.N26.Lower.Candidate.Hessian
