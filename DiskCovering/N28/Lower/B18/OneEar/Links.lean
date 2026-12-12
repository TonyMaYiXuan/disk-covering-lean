module

public import DiskCovering.N28.Lower.B18.OneEar.PortRows
public import DiskCovering.N28.Lower.B18.OneEar.LinkData
public import DiskCovering.N28.Lower.B18.K9.Shell.Links
public import DiskCovering.N28.Lower.Energy.IndexedWords
meta import DiskCovering.N28.Lower.B18.OneEar.PortRows
meta import DiskCovering.N28.Lower.B18.OneEar.LinkData
meta import DiskCovering.N28.Lower.B18.K9.Shell.Links

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OneEar.Links
open Geometry.Basic (length)
open DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.Energy.Area.IndexedWords DiskCovering.N28.Lower.Energy.Area.Network
open K9.Shell.NineShell.Links (Port Fits cyclic suffix admissible)
open K9.Shell.NineShell.Links (Mask maskOf count)

def priceKeys : Array Nat := keyGroups.flatten.toArray

def ports : Array Port := ((Exact.Certificate.CompactData.parse DiskCovering.N28.Lower.B18.OneEar.LinkData.portRows (Exact.Certificate.CompactData.readList (fun cursor => do
  let (k, cursor) ← Exact.Certificate.CompactData.readNat cursor
  let (a, cursor) ← Exact.Certificate.CompactData.readNat cursor
  let (b, cursor) ← Exact.Certificate.CompactData.readNat cursor
  let (j, cursor) ← Exact.Certificate.CompactData.readNat cursor
  return (⟨k, a, b, j⟩, cursor)))).getD []).toArray

structure Bank where
  word : List Nat
  cuts : Array (Array Nat)

def banks : List Bank := (Exact.Certificate.CompactData.parse DiskCovering.N28.Lower.B18.OneEar.LinkData.rings (Exact.Certificate.CompactData.readList (fun cursor => do
  let (w, cursor) ← Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat cursor
  let (rs, cursor) ← Exact.Certificate.CompactData.readList (Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat) cursor
  return (⟨w, (rs.map List.toArray).toArray⟩, cursor)))).getD []

def bankWords := banks.map Bank.word
def slots := (Exact.Certificate.CompactData.parse DiskCovering.N28.Lower.B18.OneEar.LinkData.orientations (Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat)).getD []
def domain := (words digits 9 17).filter (fun w => decide (w.count 0≤2) && cyclic w)
theorem words_checked : DiskCovering.N28.Lower.Energy.Area.IndexedWords.test id bankWords.toArray (#[] : Array (List Nat))
    domain slots=true := by native_decide

/-- The clipped owner edge is contained in an original occupied advance of size one or two. -/
def cutOK (w : List Nat) (cut : Fin 17) : Bool := ((positions w).zip w).any
  (fun p => decide ((p.2=1 ∨ p.2=2) ∧ p.1≤cut.val ∧ cut.val<p.1+p.2))

def clippedKey (w : List Nat) (cut : Fin 17) (p : Port) : Nat :=
  suffix (appendDigits "" w) (":" ++ toString cut.val ++ ":" ++ (match p.kind with
  | 0 => ""
  | 1 => toString p.a
  | _ => toString p.a ++ toString p.b))

def portMarks (p : Port) : List Nat :=
  if p.kind=0 then [] else if p.kind=1 then [p.a] else [p.a,p.b]

def priceShapes := priceKeys.map (DiskCovering.N28.Lower.B18.PortShape.read true)

def geometry (w : List Nat) (c : Fin 17) (p : Port) (s : DiskCovering.N28.Lower.B18.PortShape.Shape) : Prop :=
  s.word=w ∧ s.cut=some c.val ∧ s.marks=portMarks p ∧ s.full=false ∧ s.credit=0
instance (w : List Nat) (c : Fin 17) (p : Port) (s : DiskCovering.N28.Lower.B18.PortShape.Shape) :
    Decidable (geometry w c p s) := by unfold geometry; infer_instance

def paid (w : List Nat) (cut : Fin 17) (p : Port) : Prop :=
  (p.kind=0 ∨ p.kind=1 ∨ p.kind=3) ∧
    priceKeys[p.rowIndex]? = some (clippedKey w cut p) ∧
    ∃ s ∈ (priceShapes[p.rowIndex]?.join).toList, geometry w cut p s
instance (w : List Nat) (i : Fin 17) (p : Port) : Decidable (paid w i p) := by unfold paid; infer_instance

def selected (s : Array Nat) (k : Nat) : Option Port := do
  let i ← s[k]?
  ports[i]?

def checkedRing (w : List Nat) (i : Fin 17) (s : Array Nat) : Bool :=
  if s.size=1 then decide (∃ p ∈ (selected s 0).toList,p.kind=0 ∧ paid w i p)
  else decide (∀ m : Mask,admissible m → count m≤7 →
    ∃ p ∈ (selected s m.val).toList,Fits p m ∧ paid w i p)

def audited (b : Bank) : Bool :=
  decide (∀ i : Fin 17,cutOK b.word i=true → checkedRing b.word i (b.cuts.getD i.val #[])=true)

theorem all_cuts_checked : banks.all audited=true := by native_decide

theorem selected_at (b : Bank) (hb : b ∈ banks) (i : Fin 17) (hi : cutOK b.word i=true) (m : Mask)
    (hm : admissible m) (h7 : count m≤7) :
    ∃ p,Fits p m ∧ paid b.word i p := by
  have checked := List.all_eq_true.mp all_cuts_checked b hb
  unfold audited at checked
  have hv := of_decide_eq_true checked
  have h := hv i hi
  unfold checkedRing at h
  split at h
  · obtain ⟨p,_,h0,hp⟩ := of_decide_eq_true h
    exact ⟨p,by simp [Fits,h0],hp⟩
  · obtain ⟨p,_,hf,hp⟩ := (of_decide_eq_true h) m hm h7
    exact ⟨p,hf,hp⟩

theorem at_cut (b : Bank) (hb : b∈banks) (i : Fin 17) (hi : cutOK b.word i=true)
    (m : Mask) (hm : admissible m) (h7 : count m≤7) :
    ∃ p,Fits p m ∧ clippedKey b.word i p∈keyGroups.flatten := by
  obtain ⟨p,fit,_,hk,_⟩ := selected_at b hb i hi m hm h7
  exact ⟨p,fit,List.mem_of_getElem? (by simpa only [priceKeys,List.getElem?_toArray] using hk)⟩

theorem shape_at_cut (b : Bank) (hb : b∈banks) (c : Fin 17) (hc : cutOK b.word c=true)
    (m : Mask) (hm : admissible m) (h7 : count m≤7) :
    ∃ k∈keyGroups.flatten,∃ s, DiskCovering.N28.Lower.B18.PortShape.read true k=some s ∧ s.word=b.word ∧
      s.cut=some c.val ∧ s.full=false ∧ s.credit=0 ∧
      ∀ i∈s.marks,K9.Shell.NineShell.Links.occupied m (i+1)=false := by
  obtain ⟨p,fit,tag,pk,s,mem,word,cut,marks,full,credit⟩ := selected_at b hb c hc m hm h7
  have key : clippedKey b.word c p∈keyGroups.flatten :=
    List.mem_of_getElem? (by simpa only [priceKeys,List.getElem?_toArray] using pk)
  have he : DiskCovering.N28.Lower.B18.PortShape.read true (clippedKey b.word c p)=some s := by
    simpa only [priceShapes,Array.getElem?_map,pk,Option.map_some,Option.join_some,Option.mem_toList] using mem
  refine ⟨_,key,s,he,word,cut,full,credit,?_⟩
  rw [marks]
  intro i hi
  rcases tag with h|h|h
  · simp [portMarks,h] at hi
  · have f : K9.Shell.NineShell.Links.isEar m p.a := by simpa [Fits,h] using fit
    have e : i=p.a := by simpa [portMarks,h] using hi
    exact e ▸ f.2.2.1
  · have f : K9.Shell.NineShell.Links.isEar m p.a ∧ K9.Shell.NineShell.Links.isEar m p.b ∧ p.a<p.b := by
      simpa [Fits,h] using fit
    have e : i=p.a ∨ i=p.b := by simpa [portMarks,h] using hi
    rcases e with rfl|rfl
    · exact f.1.2.2.1
    · exact f.2.1.2.2.1

theorem bank_at_word (w : List Nat) (hn : w.length=9) (hs : w.sum=17)
    (hd : ∀ d∈w,d∈digits) (hz : w.count 0≤2) (hc : cyclic w=true) :
    ∃ o : Move,o.turn<w.length ∧ ∃ b∈banks,b.word=o.word w := by
  have hw := complete digits w hd
  rw [hn,hs] at hw
  have m : w∈domain := List.mem_filter.mpr ⟨hw,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hz,hc⟩⟩
  have test : DiskCovering.N28.Lower.Energy.Area.IndexedWords.test id bankWords.toArray ([]:List (List Nat)).toArray domain slots=true := words_checked
  obtain ⟨o,ho,found|extra⟩ := DiskCovering.N28.Lower.Energy.Area.IndexedWords.route m test
  · obtain ⟨b,hb,eq⟩ := List.mem_map.mp found
    exact ⟨o,ho,b,hb,eq⟩
  · simp at extra

/-- The cut is any original edge in its actual fan. Both selected ears are
faces of the supplied true inner link. Single-face budgets require no degree deficit. -/
theorem at_word_cut_link (w : List Nat) (hn : w.length=9) (hs : w.sum=17)
    (hd : ∀ d ∈ w,d ∈ digits) (hz : w.count 0≤2) (hc : cyclic w=true) :
    ∃ o : Move,o.turn<w.length ∧ ∀ i : Fin 17,cutOK (o.word w) i=true →
      ∀ f : Fin 9 → Bool,admissible (maskOf f) → count (maskOf f)≤7 →
      ∃ p,Fits p (maskOf f) ∧ ∃ s, DiskCovering.N28.Lower.B18.PortShape.read true (clippedKey (o.word w) i p)=some s ∧
        ∀ z, ¬DiskCovering.N28.Lower.B18.PortShape.Deployment s z := by
  have hw := complete digits w hd
  rw [hn,hs] at hw
  have hm : w ∈ domain := List.mem_filter.mpr ⟨hw,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hz,hc⟩⟩
  have tests : DiskCovering.N28.Lower.Energy.Area.IndexedWords.test id bankWords.toArray ([]:List (List Nat)).toArray domain slots=true :=
    words_checked
  obtain ⟨o,ho,hbank|he⟩ := DiskCovering.N28.Lower.Energy.Area.IndexedWords.route hm tests
  · obtain ⟨b,hb,he⟩ := List.mem_map.mp hbank
    refine ⟨o,ho,?_⟩
    intro i hi f hf h7
    have he' : b.word=o.word w := he
    obtain ⟨p,hp,hk⟩ := at_cut b hb i (by simpa only [he'] using hi) (maskOf f) hf h7
    rw [he'] at hk
    exact ⟨p,hp,DiskCovering.N28.Lower.B18.OneEar.PortRows.shape_at _ hk⟩
  · simp at he

end DiskCovering.N28.Lower.B18.OneEar.Links
