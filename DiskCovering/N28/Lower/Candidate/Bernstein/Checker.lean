module

public import DiskCovering.Energy.Graph.RationalGramRemainder
public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.Exact.Certificate.DecodedBlocks
public import DiskCovering.N28.Lower.Energy.IntegerGram

@[expose] public section

/-! Evaluate the degree-two coefficient for the given pair of simplex vertices.
The integer mode contributions carry the denominator 10^30. The diagonal
shift is 10^25, hence the unshifted form has margin 1/100000.
The factor proposals have integer coordinates, so only exact products and
symmetric diagonal dominance are needed to check a pair. -/
namespace DiskCovering.N28.Lower.Candidate.Bernstein
open scoped BigOperators
open Exact.Certificate.CompactData
open DiskCovering.Energy.Graph.RationalGramRemainder

abbrev Key := Fin 16 × Fin 16

def readFin (n : Nat) : Reader (Fin n) := fun c => do
  let (v, c) ← readNat c
  if h : v < n then return (⟨v, h⟩, c) else none

/-- The signed frequency is encoded on all 16 anchors. Coordinate zero is
frozen when computing the Hessian, leaving 15 variable coordinates. -/
structure Mode where
  posMask : Nat
  negMask : Nat
  numerator : Int
  bounds : Array Int
  frequency : List (Fin 16 × Int)

/-- Recompute the centered simplex vertex signs from the tail sums of a
Fourier frequency, before allowing its six quadratic coefficients to be read. -/
def readMode : Reader Mode := fun c => do
  let (p,c) ← readNat c
  let (n,c) ← readNat c
  let (a,c) ← readInt c
  let (v,c) ← readMany readInt 6 c
  let term : Reader (Fin 16 × Int) := fun t => do
    let (i,t) ← readFin 16 t
    let (a,t) ← readInt t
    return ((i,a),t)
  let (f,c) ← readList term c
  let tail := fun j : Fin 16 => (f.map fun z => if j < z.1 then z.2 else 0).sum
  let tails := (List.finRange 16).map tail
  let lo := tails.foldl min 0
  let hi := tails.foldl max 0
  let select := fun (q : Int → Bool) => ((List.finRange 16).filter fun j =>
    q (2*tail j-lo-hi)).foldl (fun mask j => mask+2^j.val) 0
  if (f.map Prod.fst).Nodup ∧ (f.map Prod.snd).sum = 0 ∧
      (f.map fun z => max 0 z.2).sum ≤ 2 ∧
      (hi-lo = 1 ∨ hi-lo = 2) ∧
      (∀ j : Fin 16, 2*tail j-lo-hi = lo-hi ∨ 2*tail j-lo-hi = 0 ∨ 2*tail j-lo-hi = hi-lo) ∧
      p = select (fun t => decide (t<0)) ∧ n = select (fun t => decide (0<t)) then
    return (⟨p,n,a,v.toArray,f⟩,c)
  else none

def scalar (m : Mode) (k : Key) : Int :=
  let count := fun mask : Nat =>
    (mask.testBit k.1.val).toNat + (mask.testBit k.2.val).toNat
  let p := count m.posMask
  let n := count m.negMask
  m.bounds.getD ((if p = 0 then 0 else if p = 1 then 3 else 5) + n) 0

def live (m : Mode) : DiskCovering.N28.Lower.Energy.Area.IntegerGram.Vector 15 :=
  m.frequency.filterMap fun t =>
    if h : t.1.val=0 then none else some (⟨t.1.val-1,by omega⟩,t.2)

def modeForm (m : Mode) (k : Key) : DiskCovering.N28.Lower.Energy.Area.IntegerGram.Form 15 :=
  DiskCovering.N28.Lower.Energy.Area.IntegerGram.scale (scalar m k) (DiskCovering.N28.Lower.Energy.Area.IntegerGram.outer (live m) (live m))

def evaluate (modes : List Mode) (k : Key) : Array Int :=
  DiskCovering.N28.Lower.Energy.Area.IntegerGram.table (modes.flatMap fun m => modeForm m k)

def coefficient (modes : List Mode) (k : Key) : QMatrix 15 :=
  let values := evaluate modes k
  fun i j => (values.getD (DiskCovering.N28.Lower.Energy.Area.IntegerGram.address (i,j)) 0 : ℚ)

def shiftedForm (modes : List Mode) (k : Key) : QMatrix 15 :=
  let a := coefficient modes k
  fun i j => a i j - (if i=j then 10^25 else 0)

structure Row where
  key : Key
  columns : Array GramRow

def readKey : Reader Key := fun c => do
  let (i, c) ← readFin 16 c
  let (j, c) ← readFin 16 c
  if j < i then none else return ((i,j),c)

def readColumn : Reader GramRow := fun c => do
  let (v,c) ← readMany readInt 15 c
  return (⟨1, (v.map fun a => (a : ℚ)).toArray⟩,c)

def readRow : Reader Row := fun c => do
  let (k,c) ← readKey c
  let (cols,c) ← readMany readColumn 15 c
  return (⟨k,cols.toArray⟩,c)

def decodeRows (p : Payload) := parse p (readList readRow)

/-- Keep the materialized first-order table outside the rational checker's
matrix-valued argument, so each sparse mode sum is performed once per key. -/
@[noinline] def checkEntries (values : Array Int) (r : Row) : Bool :=
  check (n := 15) (fun i j => (values.getD (DiskCovering.N28.Lower.Energy.Area.IntegerGram.address (i,j)) 0 : ℚ) -
    (if i=j then 10^25 else 0)) ⟨r.columns, #[], 0⟩

def rowCheck (ms : List Mode) (r : Row) : Bool :=
  checkEntries (evaluate ms r.key) r

def accepts (ms : List Mode) (p : Payload) (keys : List Key) : Bool :=
  match decodeRows p with
  | none => false
  | some rs => decide (rs.map Row.key = keys) && rs.all (rowCheck ms)

theorem row_sound (ms : List Mode) (r : Row) (h : rowCheck ms r = true) (v : Fin 15 → ℝ) :
    0 ≤ scalarQuad (shiftedForm ms r.key) v := by
  have hg (i j : Fin 15) : gram #[] i j = 0 := by
    unfold gram
    change (∑ k : Fin 0, _) = 0
    simp
  have hshift : shifted (shiftedForm ms r.key) ⟨r.columns, #[], 0⟩ = shiftedForm ms r.key := by
    funext i j
    simp [shifted, hg]
  simpa only [hshift] using check_sound (shiftedForm ms r.key) ⟨r.columns, #[], 0⟩ h v

def decodedBlock (ms : List Mode) (p : Payload) (keys : List Key)
    (h : accepts ms p keys = true) : Exact.Certificate.IndexedBlocks.DecodedBlock decodeRows :=
  ⟨p, (decodeRows p).getD [], rfl, by
    cases hd : decodeRows p with
    | none => simp [accepts, hd] at h
    | some rs => rfl⟩

theorem accepted_keys_sound (ms : List Mode) (p : Payload) (keys : List Key)
    (h : accepts ms p keys = true) :
    ∀ k ∈ keys, ∀ v : Fin 15 → ℝ, 0 ≤ scalarQuad (shiftedForm ms k) v := by
  intro k hk v
  cases he : decodeRows p with
  | none => simp [accepts, he] at h
  | some rs =>
    rw [accepts, he] at h
    obtain ⟨hk', hrows⟩ := Bool.and_eq_true_iff.mp h
    rw [← (of_decide_eq_true hk' : rs.map Row.key = keys)] at hk
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk
    exact row_sound ms r (List.all_eq_true.mp hrows r hr) v

theorem coefficient_margin (ms : List Mode) (k : Key) (v : Fin 15 → ℝ)
    (h : 0 ≤ scalarQuad (shiftedForm ms k) v) :
    (10^25 : ℝ) * (∑ i, v i ^ 2) ≤ scalarQuad (coefficient ms k) v := by
  let diag : QMatrix 15 := fun i j => if i=j then 10^25 else 0
  have hd : scalarQuad diag v = (10^25 : ℝ) * ∑ i, v i^2 := by
    unfold scalarQuad DiskCovering.Energy.Graph.JointQuadraticForm.qEval
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [diag, pow_two, mul_assoc]
    · intro j _ hji
      simp [diag, Ne.symm hji]
    · simp
  have he := DiskCovering.Energy.Graph.JointQuadraticForm.eval_sub (coefficient ms k) diag v
  change scalarQuad (shiftedForm ms k) v =
    scalarQuad (coefficient ms k) v - scalarQuad diag v at he
  linarith

end DiskCovering.N28.Lower.Candidate.Bernstein
