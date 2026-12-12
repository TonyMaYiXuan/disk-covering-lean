module

public import DiskCovering.N20.Lower.Classification.NormalForms.Parameters
public import DiskCovering.N20.Lower.Residual.RawData

@[expose] public section

/-! The complete labelled face model of a core and its cap/fan annulus.
Every core face and every cap diagonal is retained.  No face is supplied by
the force catalogue during this construction. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms
open DiskCovering.N20.Lower.Classification.CoreEnumeration

def shiftCore (B : ℕ) (core : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex :=
  core.image (fun f => f.image (fun v => B+v))

def outerCap (B position : ℕ) (cap : Cap) : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex :=
  cap.filling.image (fun f => f.image (fun v => (position+v)%B))

def capRun (B owner : ℕ) : ℕ → Fan → DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex × ℕ
  | position,[] => (∅,position)
  | position,cap::rest =>
    let step := cap.removed+1
    let next := capRun B owner (position+step) rest
    (insert (triangle (position%B) ((position+step)%B) owner)
      (outerCap B position cap ∪ next.1),next.2)

theorem capRun_position (B owner position : ℕ) (fan : Fan) :
    (capRun B owner position fan).2 = position+weight fan := by
  induction fan generalizing position with
  | nil => simp [capRun,weight]
  | cons cap rest ih => simp [capRun,weight,ih,Nat.add_assoc]

def annulusRun (B k : ℕ) : ℕ → ℕ → FanRow → DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex × ℕ
  | _,position,[] => (∅,position)
  | index,position,fan::rest =>
    let segment := capRun B (B+index) position fan
    let next := annulusRun B k (index+1) segment.2 rest
    (insert (triangle (position%B) (B+(index+k-1)%k) (B+index))
      (segment.1 ∪ next.1),next.2)

theorem annulusRun_position (B k index position : ℕ) (fans : FanRow) :
    (annulusRun B k index position fans).2 = position+rowWeight fans := by
  induction fans generalizing index position with
  | nil => simp [annulusRun,rowWeight]
  | cons fan rest ih =>
    simp [annulusRun,capRun_position,ih,rowWeight,Nat.add_assoc]

def model (B k : ℕ) (p : Parameter) : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex :=
  shiftCore B p.core ∪ (annulusRun B k 0 0 p.fans).1

theorem core_faces_preserved (B k : ℕ) (p : Parameter) {f : Face} (hf : f ∈ p.core) :
    f.image (fun v => B+v) ∈ model B k p :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f,hf,rfl⟩)

def faceRows (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) : Array (ℕ × ℕ × ℕ) :=
  let codes := F.image (fun f =>
    let v := f.sort (· ≤ ·)
    400*v[0]?.getD 20 + 20*v[1]?.getD 20 + v[2]?.getD 20)
  ((codes.sort (· ≤ ·)).map (fun v => (v/400,v/20%20,v%20))).toArray

def rowsComplex (rows : Array (ℕ × ℕ × ℕ)) : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex :=
  Finset.univ.image (fun j : Fin rows.size =>
    let (a,b,c) := rows[j]
    triangle a b c)

def recordOfFaces (boundary : ℕ) (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) : Residual.Forest.RawRecord :=
  ⟨boundary, faceRows F, 0, #[], #[]⟩

def modelRow (branch : Fin 5) (p : Parameter) : Residual.Forest.RawRecord :=
  let c := DiskCovering.N20.Lower.Classification.CoreData.actual branch
  recordOfFaces c.boundary (model c.boundary c.circle p)

/-- This identity check prevents a failed three-entry extraction, a fourth
vertex, a repeated face or a wrong face count from being hidden by a default.
It is consumed together with `RawRecord.ValidAt` at the matching layer. -/
def checkRecordFaces (F : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex) (row : Residual.Forest.RawRecord) : Bool :=
  decide (rowsComplex row.faces = F ∧ row.faces.size = F.card)

def modelBindingCheck (branch : Fin 5) (p : Parameter) : Bool :=
  let c := DiskCovering.N20.Lower.Classification.CoreData.actual branch
  checkRecordFaces (model c.boundary c.circle p) (modelRow branch p)

theorem modelBinding_sound (branch : Fin 5) (p : Parameter)
    (h : modelBindingCheck branch p = true) :
    rowsComplex (modelRow branch p).faces =
      model (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p :=
  by
    unfold modelBindingCheck checkRecordFaces at h
    exact (of_decide_eq_true h).1

end DiskCovering.N20.Lower.Classification.NormalForms
