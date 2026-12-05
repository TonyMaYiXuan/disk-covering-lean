module

public import DiskCovering.N27.Lower.Posterior.Dictionary
public import DiskCovering.N27.Lower.PhaseClosure.CompactSourcesKernel

@[expose] public section

namespace DiskCovering.N27.Posterior.EndpointBlock

open PhaseClosure PhaseClosure.CompactSourcesCodec PhaseClosure.CompactSourcesKernel

def entry (n : Nat) : Parser (Nat × Packed n) := do
  let key ← nat
  let source ← CompactOrdinaryKernel.data
  let auxiliary ← CompactOrdinaryKernel.data
  let bound ← nat
  let st ← get
  if st.position + bound ≤ st.words.size then
    let some p := parseWords (recordUsing true n source auxiliary)
      (st.words.extract st.position (st.position+bound)) | reject
    set {st with position := st.position+bound}
    return (key,p)
  else reject

def parser (n : Nat) : Parser (List (Nat × Packed n)) := do
  let version ← nat
  let owner ← nat
  let count ← nat
  if version = 1 ∧ owner = n+1 ∧ 5 ≤ count ∧ count ≤ 30 then fixedList count (entry n)
  else reject

def decode (n : Nat) (code : String) : Option (List (Nat × Packed n)) := do
  parseWords (parser n) (← dictionaryWords code)

def accepts {n : Nat} (family : Family n) (keys : List Nat) (code : String) : Bool :=
  match decode n code with
  | none => false
  | some rows => decide (rows.map Prod.fst = keys) && CompactSourcesKernel.check family rows

abbrev Block {n : Nat} (family : Family n) := {keys : List Nat //
  ∀ i : Fin family.count, i.val ∈ keys → PairedSourceFamily.Excluded n (family.source i) (family.auxiliary i)}

def checked {n : Nat} (hn : 0 < n) (family : Family n) (keys : List Nat) (code : String)
    (h : accepts family keys code = true) : Block family := by
  refine ⟨keys, ?_⟩
  intro i hi
  cases hp : decode n code with
  | none => simp [accepts,hp] at h
  | some rows =>
    rw [accepts,hp] at h
    obtain ⟨he,ok⟩ := Bool.and_eq_true_iff.mp h
    have hk : rows.map Prod.fst = keys := of_decide_eq_true he
    rw [← hk] at hi
    intro R C hcount frame hframe source paths same
    exact complete_key family rows (checked_member hn family rows ok) i hi C hcount frame hframe source paths same

def join {n : Nat} {f : Family n} (bs : List (Block f)) : Block f :=
  ⟨bs.flatMap Subtype.val, by
    intro i hi
    obtain ⟨b,_,h⟩ := List.mem_flatMap.mp hi
    exact b.property i h⟩

end DiskCovering.N27.Posterior.EndpointBlock
