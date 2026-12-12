module

public import DiskCovering.N12.Lower.Energy.Geometry
public import DiskCovering.N12.Lower.Classification.Counts

@[expose] public section

/-! Executable binding of the original topology and metric tables.  This
module deliberately separates exhaustive *finite-table* checks from the
topological theorem that every real competitor occurs in the tables. -/

namespace DiskCovering.N12.Lower.Energy.Metric
open Root (angleCap)
open Geometry.Basic (length)

structure Face where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq, BEq, Repr

def Face.has (f : Face) (v : ℕ) : Bool := v == f.a || v == f.b || v == f.c

def shareFace (fs : List Face) (u v : ℕ) : Bool :=
  fs.any (fun f => f.has u && f.has v)

/-- Only path lengths two and four are needed for the metric rows.  The
value six means that no row is emitted; it is never used as a path theorem.
The length-four witness is one of the *actual* face witnesses. -/
def shortDistance (B : ℕ) (fs : List Face) (i j : ℕ) : ℕ :=
  let ip := (i+1)%B
  let jp := (j+1)%B
  if i == j then 0
  else if i == jp || ip == j || ip == jp then 2
  else if shareFace fs i j || shareFace fs i jp ||
      shareFace fs ip j || shareFace fs ip jp then 4
  else 6

def gapMask (B i j : ℕ) : ℕ :=
  ((List.range B).filter (fun k => decide
    (if 2*(j-i) < B then i ≤ k ∧ k < j else j ≤ k ∨ k < i))).foldl
    (fun m k => m + 2^k) 0

def rawRows (B : ℕ) (fs : List Face) : List GapRow :=
  (List.range B).flatMap (fun i => (List.range B).filterMap (fun j =>
    if i < j ∧ 2*(j-i) ≠ B then
      let len := min (j-i) (B-(j-i))
      let d := shortDistance B fs i j
      if (len : ℚ)*angleCap < piLower ∧ 2 ≤ d ∧ d ≤ 5 then
        some ⟨gapMask B i j, d⟩
      else none
    else none))

structure CatalogEntry where
  faces : List Face
  metricIndex : Option ℕ
  deriving DecidableEq, Repr

def entryCheck (B : ℕ) (certs : List FarkasInput) (e : CatalogEntry) : Bool :=
  match e.metricIndex with
  | none => true
  | some k => match certs[k]? with
    | none => false
    | some c => decide (c.boundary = B ∧ c.rows = rawRows B e.faces)

theorem entryCheck_some {B k : ℕ} {certs : List FarkasInput} {e : CatalogEntry}
    (he : e.metricIndex = some k) (hc : entryCheck B certs e = true) :
    ∃ c, certs[k]? = some c ∧ c.boundary = B ∧ c.rows = rawRows B e.faces := by
  simp only [entryCheck, he] at hc
  cases h : certs[k]? with
  | none => simp [h] at hc
  | some c =>
    have hc' : c.boundary = B ∧ c.rows = rawRows B e.faces := by
      simpa [h] using hc
    exact ⟨c, rfl, hc'⟩

def residualIndices (es : List CatalogEntry) : List ℕ :=
  ((List.range es.length).filter (fun k =>
    (es[k]?.map CatalogEntry.metricIndex).getD none == none))

end DiskCovering.N12.Lower.Energy.Metric
