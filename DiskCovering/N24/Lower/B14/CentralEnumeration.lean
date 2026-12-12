module

public import DiskCovering.N24.Lower.B14.CentralOrientation
meta import DiskCovering.N24.Lower.B14.CentralOrientation

@[expose] public section

namespace DiskCovering.N24.Lower.B14.CentralEnumeration

open B13.CoreExtension DiskCovering.N24.Lower.B14.CentralOrientation DiskCovering.N24.Lower.B14.CentralIncidence DiskCovering.N24.Lower.B14.InnerDispatch
open scoped BigOperators

def vertexCode (s : Finset V) : ℕ :=
  let high := s.sup Fin.val
  let low := 9-s.sup (fun v => 9-v.val)
  low + ((∑ v∈s,v.val)-low-high).choose 2 + high.choose 3

def fingerprint (P : Family V) := ∑ f∈P,2^(vertexCode (f.image Prod.fst))

def findCore (xs : Array ℕ) (key : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0,_,_ => none
  | steps+1,lo,hi =>
    if lo < hi then
      let m := (lo+hi)/2
      let atM := xs[m]?.getD 0
      if atM < key then findCore xs key steps (m+1) hi else
      if key < atM then findCore xs key steps lo m else some m
    else none

def ten (n : ℕ) : V := ⟨n%10,Nat.mod_lt _ (by decide)⟩
def candidate (P : Family V) (x : ℕ) : Bool :=
  let a := ten (x/576-14)
  let b := ten ((x/24)%24-14)
  let c := ten (x%24-14)
  decide (a≠b ∧ a≠c ∧ b≠c ∧ x=DiskCovering.N24.Lower.B14.AnnularPacket.code (14+a.val) (14+b.val) (14+c.val)) &&
    P.checkAny (fun f => decide (f.image Prod.fst={a,b,c}))

def lookup (k : ℕ) (P : Family V) :=
  let xs := keys k
  match findCore xs (fingerprint P) 13 0 xs.size with
  | none => false
  | some j =>
    match (table k)[j]? with
    | none => false
    | some q => q.all (candidate P)

def slot {n : ℕ} (h : n≤10) (i : Fin n) : V := ⟨i.val,by have := i.isLt; omega⟩
def standard (k : ℕ) : Finset (Edge V) :=
  if hn : k≤10 then Finset.univ.image fun i : Fin k => (slot hn i,slot hn (finRotate k i)) else ∅

def keep (k : ℕ) (P : Family V) (left : ℕ) : Bool :=
  decide ((pending (standard k) P).card≤3*left) && (Finset.univ : Finset V).checkAll
    (fun v => decide (k≤v.val → 4≤(incident P v).card+left))

def terminal (k : ℕ) (P : Family V) : Bool :=
  if rim P=standard k then lookup k P else true

-- There are 3,960 different positive oriented eight-rim disks and 2,002 nine-rim disks.
set_option maxRecDepth 8192 in
theorem eight : check (List.finRange 10) (standard 8) (keep 8) (terminal 8) 10 ∅=true := by native_decide
set_option maxRecDepth 8192 in
theorem nine : check (List.finRange 10) (standard 9) (keep 9) (terminal 9) 9 ∅=true := by native_decide

theorem all_physical {F : Family V} (H : Realization (List.finRange 10) F)
    (k : ℕ) (hk : k=8 ∨ k=9) (bd : rim F=standard k) (sz : F.card=18-k)
    (degrees : ∀ v : V,k≤v.val → 4≤(incident F v).card) :
    ∃ j : Fin (table k).size,∀ x∈(table k)[j.val],candidate F x=true := by
  have trace : check (List.finRange 10) (standard k) (keep k) (terminal k) (18-k) ∅=true := by
    rcases hk with rfl|rfl
    · exact eight
    · exact nine
  have geometric (P : Family V) (sub : P⊆F) : keep k P (F.card-P.card)=true := by
    let T := F\P
    have count : T.card=F.card-P.card := Finset.card_sdiff_of_subset sub
    have face_card (f : Face V) (hf : f∈T) : f.card≤3 := by
      by_cases emp : f.Nonempty
      · obtain ⟨e,he⟩ := emp
        obtain ⟨c,_,_,_,_,shape⟩ := H.cyclic _ (Finset.mem_sdiff.mp hf).1 e he
        rw [shape,triangle]
        have p := Finset.card_insert_le e {(e.2,c),(c,e.1)}
        have q := Finset.card_insert_le (e.2,c) {(c,e.1)}
        rw [Finset.card_singleton] at q
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp emp]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      rw [←bd]
      have inRest := Finset.card_le_card (pending_subset H sub)
      have upper := Finset.card_biUnion_le_card_mul T id 3 face_card
      change _≤(edges T).card at inRest
      change (edges T).card≤T.card*3 at upper
      omega
    · apply (Finset.checkAll_eq_true _ _).mpr
      intro v _
      apply decide_eq_true
      intro deep
      have inc : incident P v⊆incident F v := by
        intro f mem
        obtain ⟨hf,hv⟩ := Finset.mem_filter.mp mem
        exact Finset.mem_filter.mpr ⟨sub hf,hv⟩
      have rem : incident F v\incident P v⊆T := by
        intro f mem
        obtain ⟨hf,not⟩ := Finset.mem_sdiff.mp mem
        obtain ⟨inside,hv⟩ := Finset.mem_filter.mp hf
        exact Finset.mem_sdiff.mpr ⟨inside,fun present => not (Finset.mem_filter.mpr ⟨present,hv⟩)⟩
      have le := Finset.card_le_card rem
      have add := Finset.card_sdiff_add_card_eq_card inc
      have lo := degrees v deep
      omega
  rw [←bd] at trace
  have ok := B13.CoreExtension.sound H geometric (Finset.empty_subset _)
    (by simpa using sz.symm) trace
  rw [terminal, ite_eq_left bd] at ok
  unfold lookup at ok
  dsimp only at ok
  cases key : findCore (keys k) (fingerprint F) 13 0 (keys k).size with
  | none => rw [key] at ok; contradiction
  | some j =>
    rw [key] at ok
    dsimp only at ok
    cases eq : (table k)[j]? with
    | none => rw [eq] at ok; contradiction
    | some q =>
      rw [eq] at ok
      obtain ⟨lt, get⟩ := Array.getElem?_eq_some_iff.mp eq
      exact ⟨⟨j,lt⟩, fun v hv => List.all_eq_true.mp ok v (get ▸ hv)⟩

end DiskCovering.N24.Lower.B14.CentralEnumeration
