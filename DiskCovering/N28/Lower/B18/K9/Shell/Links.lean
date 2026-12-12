module

public import DiskCovering.N28.Lower.B18.K9.Shell.PortRows
public import DiskCovering.N28.Lower.B18.K9.Shell.LinkData
public import Init.Data.BitVec.Lemmas
public import DiskCovering.N28.Lower.Energy.IndexedWords
public import DiskCovering.N28.Lower.Classification.WordKey
meta import DiskCovering.N28.Lower.B18.K9.Shell.PortRows
meta import DiskCovering.N28.Lower.B18.K9.Shell.LinkData
meta import DiskCovering.N28.Lower.Energy.IndexedWords
meta import DiskCovering.N28.Lower.Classification.WordKey

@[expose] public section

namespace DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Links
open DiskCovering.N28.Lower.B18.K9.NineShell (keyGroups)
open Geometry.Basic (length)
open DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.Energy.Area.IndexedWords DiskCovering.N28.Lower.Energy.Area.Network
abbrev Mask := Fin 512

def neighbor (m : Mask) (i : Fin 9) : Bool := m.val.testBit i.val

def count (m : Mask) : Nat := (Finset.univ.filter (fun i : Fin 9 => neighbor m i = true)).card

def maskOf (f : Fin 9 → Bool) : Mask :=
  ⟨(BitVec.ofBoolListLE (List.ofFn f)).toNat,by
    have h := (BitVec.ofBoolListLE (List.ofFn f)).isLt
    simpa using h⟩

theorem neighbor_maskOf (f : Fin 9 → Bool) (i : Fin 9) :
    neighbor (maskOf f) i = f i := by
  change (BitVec.ofBoolListLE (List.ofFn f)).getLsbD i.val = f i
  rw [BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]

def priceKeys : Array Nat := keyGroups.flatten.toArray

structure Port where
  kind : Nat
  a : Nat
  b : Nat
  rowIndex : Nat
  deriving Inhabited,DecidableEq

structure Bank where
  word : Nat
  slots : Array Nat
  deriving Inhabited

def ports : Array Port := ((Exact.Certificate.CompactData.parse DiskCovering.N28.Lower.B18.K9.Shell.NineShell.LinkData.records (Exact.Certificate.CompactData.readList (fun cursor => do
  let (k, cursor) ← Exact.Certificate.CompactData.readNat cursor
  let (a, cursor) ← Exact.Certificate.CompactData.readNat cursor
  let (b, cursor) ← Exact.Certificate.CompactData.readNat cursor
  let (j, cursor) ← Exact.Certificate.CompactData.readNat cursor
  return (⟨k, a, b, j⟩, cursor)))).getD []).toArray

def banks : List Bank := (Exact.Certificate.CompactData.parse DiskCovering.N28.Lower.B18.K9.Shell.NineShell.LinkData.choices (Exact.Certificate.CompactData.readList (fun cursor => do
  let (w, cursor) ← Exact.Certificate.CompactData.readNat cursor
  let (slots, cursor) ← Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat cursor
  return (⟨w, slots.toArray⟩, cursor)))).getD []

def bankWords := banks.map Bank.word
def orientations := (Exact.Certificate.CompactData.parse DiskCovering.N28.Lower.B18.K9.Shell.NineShell.LinkData.moves (Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat)).getD []

def cyclic (w : List Nat) : Bool :=
  (w.zip (w.drop 1 ++ w.take 1)).all (fun p => decide (0<p.1 ∨ 0<p.2))

def domain := (words digits 9 18).filter (fun w => decide (w.count 0≤2) && cyclic w)

theorem words_checked : DiskCovering.N28.Lower.Energy.Area.IndexedWords.test (appendDigits "") bankWords.toArray (#[] : Array Nat)
    domain orientations = true := by native_decide

def occupied (m : Mask) (i : Nat) : Bool := neighbor m (Fin.ofNat 9 i)
def admissible (m : Mask) : Prop :=
  5≤count m ∧ count m≤8 ∧ ∀ i : Fin 9,occupied m i.val=true ∨ occupied m (i.val+1)=true
instance (m : Mask) : Decidable (admissible m) := by unfold admissible; infer_instance

def isEar (m : Mask) (i : Nat) : Prop :=
  i<9 ∧ occupied m i=true ∧ occupied m (i+1)=false ∧ occupied m (i+2)=true
instance (m : Mask) (i : Nat) : Decidable (isEar m i) := by unfold isEar; infer_instance

/-- Ear i is the actual triangle on shell vertices i,i+1,i+2. The star budgets
are applicable only at the displayed true degree of the unique deep center. -/
def Fits (p : Port) (m : Mask) : Prop :=
  match p.kind with
  | 0 => True
  | 1 => isEar m p.a
  | 2 => isEar m p.a ∧ count m=8
  | 3 => isEar m p.a ∧ isEar m p.b ∧ p.a<p.b
  | 4 => isEar m p.a ∧ isEar m p.b ∧ p.a<p.b ∧ count m=7
  | _ => False
instance (p : Port) (m : Mask) : Decidable (Fits p m) := by
  unfold Fits
  split <;> infer_instance

def suffix (word : Nat) (s : String) : Nat := s.toList.foldl (fun n c => 256*n+c.toNat) word

def portKey (w : Nat) (p : Port) : Nat := suffix w (match p.kind with
  | 0 => ":base:"
  | 1 => ":ear:" ++ toString p.a
  | 2 => ":ear8:" ++ toString p.a
  | 3 => ":ears:" ++ toString p.a ++ toString p.b
  | _ => ":full7:" ++ toString p.a ++ toString p.b)

def choose (b : Bank) (m : Mask) : Option Port := do
  let j ← b.slots[m.val]?
  ports[j]?

def audit (b : Bank) : Bool :=
  if b.word = ascii "222222222" then true else
    decide (∀ m : Mask,admissible m →
      ∀ p ∈ (choose b m).toList,Fits p m ∧
        priceKeys[p.rowIndex]? = some (portKey b.word p)) &&
    decide (∀ m : Mask,admissible m → (choose b m).isSome=true)

theorem all_links_checked : banks.all audit=true := by native_decide

theorem supplied {b : Bank} (hb : b ∈ banks) (hother : b.word≠ascii "222222222")
    (m : Mask) (hm : admissible m) : ∃ p,Fits p m ∧ portKey b.word p ∈ keyGroups.flatten := by
  have ok := List.all_eq_true.mp all_links_checked b hb
  rw [audit,ite_eq_right hother] at ok
  obtain ⟨h,h'⟩ := Bool.and_eq_true_iff.mp ok
  have found := (of_decide_eq_true h') m hm
  cases hchoose : choose b m with
  | none => simp [hchoose] at found
  | some p =>
    have hin : p ∈ (choose b m).toList := by simp [hchoose]
    obtain ⟨hf,hr⟩ := (of_decide_eq_true h) m hm p hin
    exact ⟨p,hf,List.mem_of_getElem? (by simpa only [priceKeys,List.getElem?_toArray] using hr)⟩

def fitsShape (s : DiskCovering.N28.Lower.B18.PortShape.Shape) (m : Mask) : Prop :=
  (∀ i∈s.marks,occupied m (i+1)=false) ∧
  (s.full=true → ∀ t∈DiskCovering.N28.Lower.B18.PortShape.pairs s,
    occupied m t.1=true ∧ occupied m t.2=true ∧
    (t.2%9=(t.1+1)%9 ∨ (t.2%9=(t.1+2)%9 ∧ occupied m (t.1+1)=false))) ∧
  (s.credit=0 ∨ (count m=7 ∧ s.credit≤208/1000) ∨ (8≤count m ∧ s.credit≤735/1000))
instance (s : DiskCovering.N28.Lower.B18.PortShape.Shape) (m : Mask) : Decidable (fitsShape s m) := by
  unfold fitsShape
  infer_instance

def bankDigits (b : Bank) := List.ofFn (fun i : Fin 9 => Classification.WordKey.digit 9 b.word i.val)

def priceShapes := priceKeys.map (DiskCovering.N28.Lower.B18.PortShape.read false)

def geometryAudit (b : Bank) (m : Mask) : Bool :=
  if b.word = ascii "222222222" ∨ ¬admissible m then true else
    match choose b m with
    | none => false
    | some p =>
      match priceShapes[p.rowIndex]? with
      | some (some s) => decide (s.word = bankDigits b ∧ s.cut = none ∧ fitsShape s m)
      | _ => false

theorem bank_geometry : banks.all (fun b => decide (∀ m : Mask,geometryAudit b m=true))=true := by
  native_decide

theorem realized_pattern {b : Bank} (hb : b∈banks) (hother : b.word≠ascii "222222222")
    (m : Mask) (hm : admissible m) : ∃ k∈keyGroups.flatten,∃ s,
    DiskCovering.N28.Lower.B18.PortShape.read false k=some s ∧ s.word=bankDigits b ∧ s.cut=none ∧ fitsShape s m := by
  have ok := List.all_eq_true.mp all_links_checked b hb
  rw [audit,ite_eq_right hother] at ok
  obtain ⟨cost,_⟩ := Bool.and_eq_true_iff.mp ok
  have av := of_decide_eq_true (List.all_eq_true.mp bank_geometry b hb) m
  have active : ¬(b.word = ascii "222222222" ∨ ¬admissible m) :=
    fun h => h.elim hother (fun hn => hn hm)
  rw [geometryAudit, ite_eq_right active] at av
  cases he : choose b m with
  | none => simp [he] at av
  | some p =>
    have member : p∈(choose b m).toList := by simp [he]
    obtain ⟨_,paid⟩ := of_decide_eq_true cost m hm p member
    have hk : portKey b.word p∈keyGroups.flatten :=
      List.mem_of_getElem? (by simpa only [priceKeys,List.getElem?_toArray] using paid)
    have cached : priceShapes[p.rowIndex]?=some (DiskCovering.N28.Lower.B18.PortShape.read false (portKey b.word p)) := by
      simp only [priceShapes,Array.getElem?_map,paid,Option.map_some]
    cases hs : DiskCovering.N28.Lower.B18.PortShape.read false (portKey b.word p) with
    | none => simp [he,cached,hs] at av
    | some s => exact ⟨_,hk,s,hs,by simpa [he,cached,hs] using av⟩

theorem bank_at_word (w : List Nat) (hn : w.length=9) (hs : w.sum=18)
    (hd : ∀ d∈w,d∈digits) (hz : w.count 0≤2) (hc : cyclic w=true) :
    ∃ o : Move,o.turn<w.length ∧ ∃ b∈banks,appendDigits "" (o.word w)=b.word := by
  have hw := complete digits w hd
  rw [hn,hs] at hw
  have m : w∈domain := List.mem_filter.mpr ⟨hw,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hz,hc⟩⟩
  have test : DiskCovering.N28.Lower.Energy.Area.IndexedWords.test (appendDigits "") bankWords.toArray ([]:List Nat).toArray
      domain orientations=true := words_checked
  obtain ⟨o,ho,found|extra⟩ := DiskCovering.N28.Lower.Energy.Area.IndexedWords.route m test
  · obtain ⟨b,hb,eq⟩ := List.mem_map.mp found
    exact ⟨o,ho,b,hb,eq.symm⟩
  · simp at extra

/-- The isolated all-two word uses the separately audited uniform-wheel branch. -/
theorem at_word_link (w : List Nat) (hn : w.length=9) (hs : w.sum=18)
    (hd : ∀ d ∈ w,d ∈ digits) (hz : w.count 0≤2) (hc : cyclic w=true) :
    ∃ o : Move,o.turn<w.length ∧
      (appendDigits "" (o.word w)=ascii "222222222" ∨
       ∀ f : Fin 9 → Bool,admissible (maskOf f) → ∃ p,Fits p (maskOf f) ∧
         ∃ s, DiskCovering.N28.Lower.B18.PortShape.read false (portKey (appendDigits "" (o.word w)) p)=some s ∧
         ∀ z, ¬DiskCovering.N28.Lower.B18.PortShape.Deployment s z) := by
  have hw := complete digits w hd
  rw [hn,hs] at hw
  have hm : w∈domain :=
    List.mem_filter.mpr ⟨hw,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hz,hc⟩⟩
  have test : DiskCovering.N28.Lower.Energy.Area.IndexedWords.test (appendDigits "") bankWords.toArray ([]:List Nat).toArray
      domain orientations=true := words_checked
  obtain ⟨o,ho,hbank|he⟩ := DiskCovering.N28.Lower.Energy.Area.IndexedWords.route hm test
  · obtain ⟨b,hb,he⟩ := List.mem_map.mp hbank
    refine ⟨o,ho,?_⟩
    by_cases hu : b.word=ascii "222222222"
    · exact Or.inl (he.symm.trans hu)
    · right
      intro f hf
      obtain ⟨p,hp,hk⟩ := supplied hb hu (maskOf f) hf
      rw [he] at hk
      exact ⟨p,hp,DiskCovering.N28.Lower.B18.K9.Shell.NineShell.PortRows.shape_at _ hk⟩
  · simp at he

end DiskCovering.N28.Lower.B18.K9.Shell.NineShell.Links
