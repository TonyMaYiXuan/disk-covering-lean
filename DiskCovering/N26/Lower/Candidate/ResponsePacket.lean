module

public import DiskCovering.Energy.Schur.CandidateVarianceFlow
public import DiskCovering.N26.Lower.Candidate.Hessian.Matrix

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.Response
open Exact.Certificate.CompactStream

structure Packet where
  squared : Int
  refs : Array Nat
  weights : Array Int
  rows : Array (List (Nat × Int))
  deriving Inhabited, DecidableEq

def readPacket : Reader Packet := fun c => do
  let (s,c) ← readInt c
  let (refs,c) ← readMany readNat 92 c
  let (weights,c) ← readMany readInt 92 c
  let (rows,c) ← readMany (readList DiskCovering.N26.Lower.Candidate.Hessian.readEntry) 92 c
  return (⟨s,refs.toArray,weights.toArray,rows.toArray⟩,c)

def valid (p : Packet) : Bool :=
  decide (0 < p.squared ∧ p.refs.size = 92 ∧ p.weights.size=92 ∧ p.rows.size=92) &&
    p.refs.all (fun r => decide (r<16)) && p.weights.all (fun w => decide (0<w)) &&
    p.rows.all (fun row => decide ((row.map Prod.fst).Nodup) &&
      row.all (fun j => decide (j.1<16 ∧ j.2 ≠ 0)))

/-- The integer response rows use the original sixteen anchor indices. -/
def sparseDifferences (p : Packet) : Energy.Schur.CandidateVarianceFlow.SparseRows 92 16 := fun e =>
  (p.rows.getD e.val []).filterMap fun t =>
    if h : t.1<16 then some (⟨t.1,h⟩,(t.2 : ℚ)) else none

def coord (p : Packet) (e : Rod) (j : Anchor) : ℚ :=
  Energy.Schur.CandidateVarianceFlow.coefficient (sparseDifferences p) e j / (2^60 : ℚ)

def reference (p : Packet) (e : Rod) : Anchor :=
  ⟨p.refs.getD e.val 0 % 16,Nat.mod_lt _ (by decide)⟩

def weight (p : Packet) (e : Rod) : ℚ := (p.weights.getD e.val 0 : ℚ)/2^60

def target (p : Packet) : ℚ := (p.squared : ℚ)/2^60

end DiskCovering.N26.Lower.Candidate.Response

namespace DiskCovering.N26.Lower.Candidate.Response
open Exact.Certificate.CompactStream

structure Precondition where
  values : Array Int
  paths : Array (Nat × List Int)
  deriving Inhabited, DecidableEq

def readGroup : Reader (Int × List Nat) := fun c => do
  let (k,c) ← readInt c
  let (indices,c) ← readList readNat c
  return ((k,indices),c)

def readPath : Reader (Nat × List Int) := fun c => do
  let (start,c) ← readNat c
  let (steps,c) ← readList readInt c
  return ((start,steps),c)

def readPrecondition : Reader Precondition := fun c => do
  let (groups,c) ← readList readGroup c
  let (paths,c) ← readMany readPath 46 c
  let entries := groups.flatMap fun (k,is) => is.map fun i => (i,k)
  return (⟨Exact.Matrix.SparseAccum.sparseFold (Array.replicate (46*46) 0) entries,paths.toArray⟩,c)

def approximateInverse (p : Precondition) (i j : Fin 46) : ℚ :=
  (p.values.getD (46*i.val+j.val) 0:ℚ)/10^4

def extensionValue (p : Packet) (r : Precondition) (i : Fin 46) (j : Anchor) : ℚ :=
  let path := r.paths.getD i.val (0,[])
  (if path.1=j.val then 1 else 0) + (path.2.map fun s =>
    let e : Rod := ⟨(s.natAbs-1)%92,Nat.mod_lt _ (by decide)⟩
    if 0<s then coord p e j else -(coord p e j)).sum

end DiskCovering.N26.Lower.Candidate.Response
