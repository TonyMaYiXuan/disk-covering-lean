module

public import DiskCovering.N28.Lower.B17.ClippedNinePorts.MarkedWords
public import DiskCovering.N28.Lower.B17.ClippedNinePorts.PortData
public import DiskCovering.N28.Lower.B18.K9.Shell.Links
meta import DiskCovering.N28.Lower.B17.ClippedNinePorts.MarkedWords
meta import DiskCovering.N28.Lower.B17.ClippedNinePorts.PortData
meta import DiskCovering.N28.Lower.B18.K9.Shell.Links

@[expose] public section

namespace DiskCovering.N28.Lower.B17.ClippedNinePorts.PortLinks
open Geometry.Basic (length)
open DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.Energy.Area.IndexedWords DiskCovering.N28.Lower.Energy.Area.Network
open B18.K9.Shell.NineShell.Links (Mask maskOf neighbor)

structure Shape where
  a : Fin 9
  b : Fin 9
  tips : Mask
  deriving DecidableEq

def between (s : Shape) (i : Fin 9) : Prop := s.a < i ∧ i < s.b
instance (s : Shape) (i : Fin 9) : Decidable (between s i) := by unfold between; infer_instance
def tipsOn (s : Shape) (inside : Bool) : Nat :=
  (Finset.univ.filter (fun i : Fin 9 =>
    neighbor s.tips i=true ∧ decide (between s i)=inside)).card
def leftDegree (s : Shape) := 2+(s.b.val-s.a.val)-tipsOn s true
def rightDegree (s : Shape) := 11-(s.b.val-s.a.val)-tipsOn s false
def degreeLoss : Nat → Nat | 4 => 11960 | 5 => 2704 | 6 => 0 | 7 => 2081 | 8 => 7354 | _ => 0
def loss (s : Shape) := max (degreeLoss (leftDegree s)) (degreeLoss (rightDegree s))

/-- Two non-ear tips bound the common deep edge. Consecutive ear tips share a
shell edge and cannot both occur. Degree counts include the opposite deep and both endpoints. -/
def allowed (s : Shape) : Prop :=
  s.a.val+2≤s.b.val ∧ s.b.val≤s.a.val+7 ∧ neighbor s.tips s.a=false ∧
  neighbor s.tips s.b=false ∧ (∀ i : Fin 9,neighbor s.tips i=true →
    neighbor s.tips (Fin.ofNat 9 (i.val+1))=false) ∧
  4≤leftDegree s ∧ leftDegree s≤9 ∧ 4≤rightDegree s ∧ rightDegree s≤9
instance (s : Shape) : Decidable (allowed s) := by unfold allowed; infer_instance

def consistent (w : List Nat) (s : Shape) : Prop := ∀ i : Fin 9,
  neighbor s.tips i=true → w.getD i.val 0≠0
instance (w : List Nat) (s : Shape) : Decidable (consistent w s) := by unfold consistent; infer_instance

def shapes := ((List.finRange 9).flatMap fun a => (List.finRange 9).flatMap fun b =>
  (List.finRange 512).map fun m => Shape.mk a b m).filter (fun s => decide (allowed s))
def domain (w : List Nat) := shapes.filter (fun s => decide (consistent w s))

theorem mem_domain (w : List Nat) (s : Shape) (hs : allowed s) (hw : consistent w s) :
    s ∈ domain w := by
  refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_,decide_eq_true hs⟩,decide_eq_true hw⟩
  exact List.mem_flatMap.mpr ⟨s.a,List.mem_finRange _,List.mem_flatMap.mpr ⟨s.b,List.mem_finRange _,
    List.mem_map.mpr ⟨s.tips,List.mem_finRange _,rfl⟩⟩⟩

structure Entry where
  kind : Nat
  a : Nat
  b : Nat
  yes : Nat
  no : Nat
  debt : Nat
  labelIndex : Nat
  rowIndex : Nat
  deriving Inhabited,DecidableEq

structure Bank where
  word : List Nat
  choices : List Nat

def entries : List Entry := (Exact.Certificate.CompactData.parse DiskCovering.N28.Lower.B17.ClippedNinePorts.PortData.entries (Exact.Certificate.CompactData.readList (fun cursor => do
  let (k, cursor) ← Exact.Certificate.CompactData.readNat cursor
  let (a, cursor) ← Exact.Certificate.CompactData.readNat cursor
  let (b, cursor) ← Exact.Certificate.CompactData.readNat cursor
  let (y, cursor) ← Exact.Certificate.CompactData.readNat cursor
  let (n, cursor) ← Exact.Certificate.CompactData.readNat cursor
  let (d, cursor) ← Exact.Certificate.CompactData.readNat cursor
  let (i, cursor) ← Exact.Certificate.CompactData.readNat cursor
  let (j, cursor) ← Exact.Certificate.CompactData.readNat cursor
  return (⟨k, a, b, y, n, d, i, j⟩, cursor)))).getD []
def banks : List Bank := (Exact.Certificate.CompactData.parse DiskCovering.N28.Lower.B17.ClippedNinePorts.PortData.banks (Exact.Certificate.CompactData.readList (fun cursor => do
  let (w, cursor) ← Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat cursor
  let (xs, cursor) ← Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat cursor
  return (⟨w, xs⟩, cursor)))).getD []

def tipText (m : Nat) : String := String.join (((List.range 9).filter (fun i => m.testBit i)).map toString)
def originalKey (w : List Nat) (e : Entry) : Nat :=
  let k := appendDigits "" w
  if e.kind=0 then DiskCovering.N28.Lower.B17.ClippedNinePorts.MarkedWords.residualKey k else
    let ends := if e.kind=1 then "None_None" else toString e.a ++ "_" ++ toString e.b
    B18.K9.Shell.NineShell.Links.suffix k (":" ++ toString e.labelIndex ++ ":" ++ ends ++ ":" ++
      tipText e.yes ++ ":" ++ tipText e.no ++ ":" ++ toString e.debt)

def Fits (e : Entry) (s : Shape) : Prop :=
  e.debt≤loss s ∧ (e.kind=0 ∨ (e.kind=1 ∧ e.debt=0 ∧ e.yes=0 ∧ e.no=0) ∨
    (e.kind=2 ∧ e.a=s.a.val ∧ e.b=s.b.val ∧ e.yes<512 ∧ e.no<512 ∧
      (∀ i : Fin 9,e.yes.testBit i.val=true → neighbor s.tips i=true) ∧
      (∀ i : Fin 9,e.no.testBit i.val=true → neighbor s.tips i=false)))
instance (e : Entry) (s : Shape) : Decidable (Fits e s) := by unfold Fits; infer_instance

def Accepts (w : List Nat) (s : Shape) (j : Nat) : Bool :=
  match entries.toArray[j]? with
  | none => false
  | some e => decide (Fits e s ∧ DiskCovering.N28.Lower.B17.ClippedNinePorts.Domain.sourceKeys.toArray[e.rowIndex]? = some (originalKey w e))

def checked (b : Bank) : Bool :=
  (domain b.word).length=b.choices.length &&
    ((domain b.word).zip b.choices).all (fun p => Accepts b.word p.1 p.2)

theorem all_ports_checked : banks.all checked=true := by native_decide
theorem exact_words : banks.map (fun b => appendDigits "" b.word) = DiskCovering.N28.Lower.B17.ClippedNinePorts.MarkedWords.restKeys := by native_decide

private theorem pick {w : List Nat} {ss : List Shape} {js : List Nat} {s : Shape}
    (hmem : s ∈ ss) (hlen : ss.length=js.length)
    (hall : (ss.zip js).all (fun p => Accepts w p.1 p.2)=true) :
    ∃ e ∈ entries,Fits e s ∧ DiskCovering.N28.Lower.B17.ClippedNinePorts.Domain.sourceKeys.toArray[e.rowIndex]? = some (originalKey w e) := by
  induction ss generalizing js with
  | nil => simp at hmem
  | cons v vs ih =>
    cases js with
    | nil => simp at hlen
    | cons j tail =>
      have hv : Accepts w v j=true ∧ (vs.zip tail).all (fun p => Accepts w p.1 p.2)=true := by
        simpa only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true_iff] using hall
      rcases List.mem_cons.mp hmem with he|he
      · subst v
        have h := hv.1
        unfold Accepts at h
        cases hg : entries.toArray[j]? with
        | none => simp [hg] at h
        | some e =>
          rw [hg] at h
          obtain ⟨hfit,hrow⟩ := of_decide_eq_true h
          exact ⟨e,List.mem_of_getElem? (by simpa using hg),hfit,hrow⟩
      · exact ih he (by simpa using hlen) hv.2

def cap (q : Charge) : Option ℚ :=
  match q with | .upperArea _ _ c => some c | _ => none

/-- The first two true budget entries are the outer and shell area caps.
They accept the whole deficit requested in ten-thousandths. -/
def areaFits (e : Entry) (r : Row) : Bool :=
  let upper : ℚ := 129903810568 / 10^11
  let saving : ℚ := e.debt / 10000
  match r.charges.filterMap cap with
  | x::y::_ => decide (36*upper-saving≤x ∧ 11*upper-saving≤y)
  | _ => false

def findEntry (key : Nat) : Option Entry := entries.find?
  (fun e => DiskCovering.N28.Lower.B17.ClippedNinePorts.Domain.sourceKeys.toArray[e.rowIndex]? == some key)

def uniqueEntries : Bool := entries.all (fun e =>
  match DiskCovering.N28.Lower.B17.ClippedNinePorts.Domain.sourceKeys.toArray[e.rowIndex]? with
  | some k => findEntry k == some e
  | none => false)

def budgetRows : Bool := blocks.all (fun b => b.2.rows.all (fun r =>
  match findEntry r.key with | some e => areaFits e r | none => false))

theorem entry_unique : uniqueEntries=true := by native_decide
theorem true_budgets : budgetRows=true := by native_decide

theorem area_fits {b} (hb : b∈blocks) {r : Row} (hr : r∈b.2.rows)
    {e : Entry} (he : e∈entries) (hk : DiskCovering.N28.Lower.B17.ClippedNinePorts.Domain.sourceKeys.toArray[e.rowIndex]?=some r.key) :
    areaFits e r=true := by
  have hi := List.all_eq_true.mp entry_unique e he
  rw [hk] at hi
  have hu : findEntry r.key=some e := by simpa only [beq_iff_eq] using hi
  have hrow := List.all_eq_true.mp (List.all_eq_true.mp true_budgets b hb) r hr
  simpa only [hu] using hrow

def Routed (w : List Nat) (s : Shape) : Prop :=
  ∃ e ∈ entries,Fits e s ∧ ∃ b∈blocks, ∃ r∈b.2.rows,
    r.key=originalKey w e ∧ DiskCovering.N28.Lower.B17.ClippedNinePorts.Domain.sourceKeys.toArray[e.rowIndex]?=some r.key ∧ areaFits e r=true ∧
      (∀ z : Site → Point,¬ (∀ q∈r.charges,q.Physical z))

theorem routed (b : Bank) (hb : b∈banks) (s : Shape) (hs : allowed s) (hw : consistent b.word s) :
    Routed b.word s := by
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_ports_checked b hb)
  obtain ⟨e,hm,hf,hk⟩ := pick (mem_domain _ _ hs hw) (of_decide_eq_true h.1) h.2
  obtain ⟨b',hb',r,hr,hkey,hex⟩ :=
    DiskCovering.N28.Lower.B17.ClippedNinePorts.Domain.at_source _ (List.mem_of_getElem? (by simpa only [List.getElem?_toArray] using hk))
  exact ⟨e,hm,hf,b',hb',r,hr,hkey,by simpa only [hkey] using hk,area_fits hb' hr hm (by simpa only [hkey] using hk),hex⟩

/-- Each permitted DDS pair and exact set of ear tips selects an original
row. The requested area deficit, in units of 1/10000, is bounded by the
displayed lower estimate for one of the two actual complete deep stars. -/
theorem at_ports (k : Nat) (hk : k ∈ DiskCovering.N28.Lower.B17.ClippedNinePorts.MarkedWords.restKeys) :
    ∃ w : List Nat,appendDigits "" w=k ∧ ∀ s : Shape,allowed s → consistent w s → Routed w s := by
  rw [← exact_words] at hk
  obtain ⟨b,hb,he⟩ := List.mem_map.mp hk
  exact ⟨b.word,he,routed b hb⟩

end DiskCovering.N28.Lower.B17.ClippedNinePorts.PortLinks
