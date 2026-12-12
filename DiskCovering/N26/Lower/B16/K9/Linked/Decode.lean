module

public import DiskCovering.N26.Lower.B16.K9.Linked.Exclusion

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Linked.Residual.B16NineLinked
open DiskCovering.N26.Lower.B16.K9.Residual.B16Nine DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear Exact.Certificate.CompactStream

def constraintOf (kind a : Nat) : Option Constraint :=
  let neg := a.testBit 0
  let i : Shell := ⟨a/2%9,by omega⟩
  let u := a/18
  match kind with
  | 0 => some (.localRow (descOf a))
  | 1 => if a<2 then some (.arcTotal neg) else some (.turnTotal neg)
  | 2 => some (.shell i u neg)
  | 3 => some (.witness i u neg)
  | 4 => some (.mid i ⟨u%8,by omega⟩ neg)
  | _ => none

def readRow : Reader (Constraint × Nat) := fun s => do
  let (k,s) ← readNat s
  let c ← constraintOf (k%5) (k/5)
  let (w,s) ← readNat s
  return ((c,w),s)

def readEntry : Reader Entry := fun s => do
  let (v,s) ← readNat s
  let (n,s) ← readNat s
  let (z,s) ← readNat s
  let (rows,s) ← readList readRow s
  return (⟨(List.range 9).map (fun i => v/6^(8-i)%6),roleOf n z,rows⟩,s)

def entries (p : Payload) := (parse p (readList readEntry)).getD []
def checkData (p : Payload) : Bool :=
  match parse p (readList readEntry) with | some es => !es.isEmpty && es.all Entry.checked | none => false

structure Series where
  data : Payload
  ok : checkData data=true

theorem Series.accepted (b : Series) {e : Entry} (mem : e∈entries b.data) : e.checked=true := by
  have ok := b.ok
  cases out : parse b.data (readList readEntry) with
  | none => simp [checkData,out] at ok
  | some es =>
    have pass : es.all Entry.checked=true := (Bool.and_eq_true_iff.mp (by simpa only [checkData,out] using ok)).2
    exact List.all_eq_true.mp pass _ (by simpa [entries,out] using mem)

end DiskCovering.N26.Lower.B16.K9.Linked.Residual.B16NineLinked
