module

public import DiskCovering.N13.Lower.Metric.Partition
public import DiskCovering.N13.Lower.Orbits.Catalog
public import DiskCovering.N13.Lower.Forest.Domain
public import DiskCovering.N13.Lower.Forest.TreeData

@[expose] public section

namespace DiskCovering.N13.Metric

open DiskCovering.N13.Lower.Forest

def residual (b : Nat) (rows : List Orbit.Representative) : List (Nat × Nat) :=
  (rows.filter (fun row => row.kind == 2)).map fun r => (b,r.faces)

def residualList : List (Nat × Nat) :=
  residual 9 Orbit.catalog9 ++ residual 10 Orbit.catalog10 ++
   residual 11 Orbit.catalog11 ++ residual 12 Orbit.catalog12

def residualRows : Array (Nat × Nat) := residualList.toArray

def perm : Array Nat := #[6,5,4,3,2,1,0,9,8,7,10,12,11]

def faceCode (x : Triple) : Nat :=
  let a := min x.1 (min x.2.1 x.2.2)
  let c := max x.1 (max x.2.1 x.2.2)
  let b := x.1+x.2.1+x.2.2-a-c
  169*a+13*b+c

def reindex (x : Triple) : Triple := (perm.getD x.1 13,perm.getD x.2.1 13,perm.getD x.2.2 13)

def segmentMask (b i j : Nat) : Nat :=
  (List.range b).foldl (fun bits k =>
    if (if i < j then i ≤ k && k < j else i ≤ k || k < j) then bits ||| 2^k else bits) 0

def tables : Array (Array Nat) := (Array.range 4).map fun i => Orbit.triples.map (contribution (i+9))

def treeMatch (rows : Array (Nat × Nat)) (t : Tree) : Bool := Id.run do
  let some (b,code) := rows[t.residual]? | return false
  if t.boundary != b then return false
  let faces := (Orbit.faceIds b code).map fun f => Orbit.triples.getD f (13,13,13)
  let sig := signature (tables.getD (b-9) #[]) b code
  if t.residual = 1138 then
    return b == 10 && t.segments.isEmpty &&
      (faces.map faceCode).mergeSort == (t.faces.map (fun f => faceCode (reindex f))).mergeSort
  let bits := t.segments.foldl (fun acc s => acc ||| 2^(segmentMask b s.1 s.2)) 0
  return faces == t.faces && sig == bits

def checkAssignment : Bool :=
  match CompactData.parse treeCode (CompactData.readList readTree) with
  | none => false
  | some ts =>
    decide (residualRows.size = 1761) &&
    ((ts.map Tree.residual).mergeSort == List.range 1761) &&
    ts.all (treeMatch residualRows)

/-- The residual identifier selects the geometry of that very representative.
All declared gap caps are rebuilt from its faces. -/
theorem assignment_member (h : checkAssignment = true) {ts : List Tree}
    (hd : CompactData.parse treeCode (CompactData.readList readTree) = some ts)
    {t : Tree} (ht : t ∈ ts) : treeMatch residualRows t = true := by
  unfold checkAssignment at h
  rw [hd] at h
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 t ht

end DiskCovering.N13.Metric
