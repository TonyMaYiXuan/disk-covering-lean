module

public import DiskCovering.N30.Lower.Candidate.RelativeFilling
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Embeddings

structure Row where
  diamond : Nat
  switchMask : Nat
  word : List Nat
  images : Array Nat
  originalFaces : List Face
  deriving DecidableEq

abbrev Parser (α : Type) := StateT Exact.Certificate.CompactStream.Cursor Option α

def readFace : Parser Face := do
  let a ← Exact.Certificate.CompactStream.readNat
  let b ← Exact.Certificate.CompactStream.readNat
  let c ← Exact.Certificate.CompactStream.readNat
  return (a,b,c)

def readRow : Parser Row := do
  let d ← Exact.Certificate.CompactStream.readNat
  let mask ← Exact.Certificate.CompactStream.readNat
  let word ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readNat 10
  let perm ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readNat 30
  let faces ← Exact.Certificate.CompactStream.readMany readFace 42
  return ⟨d,mask,word,perm.toArray,faces⟩

def decode (p : Exact.Certificate.CompactStream.Payload) : Option (List Row) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readMany readRow 44)

def Row.label (r : Row) (v : Nat) : Nat := r.images.getD v 30

def mappedEdges (r : Row) (f : Face) : Bool :=
  allowed (r.label f.1) (r.label f.2.1) &&
  allowed (r.label f.1) (r.label f.2.2) &&
  allowed (r.label f.2.1) (r.label f.2.2)

def Valid (r : Row) : Prop :=
  r.images.size = 30 ∧ (∀ i : Fin 30, r.label i.val < 30) ∧
  (∀ i j : Fin 30, r.label i.val = r.label j.val → i = j) ∧
  (∃ s : Fin 16, (∀ i : Fin 16, r.label i.val = (s.val+i.val)%16) ∨
    (∀ i : Fin 16, r.label i.val = (s.val+16-i.val)%16)) ∧
  r.word.length = 10 ∧ r.word.sum = 16 ∧ r.originalFaces.length = 42 ∧
  r.originalFaces.Nodup ∧
  (∀ f ∈ r.originalFaces, f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < 30 ∧ mappedEdges r f = true)

instance (r : Row) : Decidable (Valid r) := by unfold Valid; infer_instance

def accepts (p : Exact.Certificate.CompactStream.Payload) : Bool :=
  match decode p with
  | none => false
  | some rs => decide (rs.length = 44 ∧ (rs.map (fun r => (r.diamond, r.word))).Nodup) &&
      rs.all (fun r => decide (Valid r))

theorem accepted (p : Exact.Certificate.CompactStream.Payload) (h : accepts p = true) :
    ((decode p).getD []).length = 44 ∧ ∀ r ∈ (decode p).getD [], Valid r := by
  cases he : decode p with
  | none => simp [accepts, he] at h
  | some rs =>
    rw [accepts, he] at h
    obtain ⟨hcount, hall⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨(of_decide_eq_true hcount).1,
      fun r hr => of_decide_eq_true (List.all_eq_true.mp hall r hr)⟩

def Row.vertexMap (r : Row) (h : Valid r) (i : Fin 30) : Fin 30 :=
  ⟨r.label i.val, h.2.1 i⟩

theorem Row.vertexMap_bijective (r : Row) (h : Valid r) :
    Function.Bijective (r.vertexMap h) := by
  apply (Finite.injective_iff_bijective).mp
  intro i j hij
  exact h.2.2.1 i j (congrArg Fin.val hij)

end DiskCovering.N30.Lower.Candidate.Embeddings
