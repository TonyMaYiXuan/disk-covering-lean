module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Catalog

@[expose] public section

/-! All entries retain their proof. Indexing by word only reduces the
cost of finding applicable incidences on the same labelled physical core. -/
namespace DiskCovering.N25.Lower.B15.NonWheel.LocalGates
open DiskCovering.N25.Lower.Classification K9.Exterior.NineExterior DiskCovering.N25.Lower.B15.NonWheel.PriceModel

def directory {α : Type} (rows : List α) (key : α → Fin 674) : Array (List α) :=
  ((List.finRange 674).map fun i=>rows.filter fun q=>key q==i).toArray

def certified {α : Type} {p : α → Bool} (b : {xs : List α // xs.all p=true}) :
    List {x : α // p x=true} :=
  b.val.attach.map fun x=>⟨x.val,List.all_eq_true.mp b.property x.val x.property⟩

abbrev Face := {q : DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit.RowEntry // q.checked=true}
abbrev PriceMap := {q : DiskCovering.N25.Lower.B15.NonWheel.PriceModel.Ticket 335 // q.checked Headers.OldHeaders.bank=true}
abbrev PathMap := {q : DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket // q.test DiskCovering.N25.Lower.B15.NonWheel.PathRows.bank=true}

@[noinline] def faceTable : Array (List Face) :=
  directory (DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.tables.flatMap certified) (fun q=>q.val.wordIndex)
@[noinline] def priceTable : Array (List PriceMap) :=
  directory (Maps.OldMaps.catalog.flatMap certified) (fun q=>q.val.key)
@[noinline] def pathTable : Array (List PathMap) :=
  directory (DiskCovering.N25.Lower.B15.NonWheel.PathMaps.catalog.flatMap certified) (fun q=>q.val.key)

def cutFaces (i : Fin 674) (fs : Finset (Finset Nat)) : Bool :=
  (faceTable[i.val]?.getD []).any (fun e=>decide (e.val.wordIndex=i) &&
    e.val.rules.any (FaceCircuit.Obstruction.presentIn fs))
def cut (i : Fin 674) (t : Core) : Bool := cutFaces i t.faces

def links (i key : Fin 674) (adj : Fin 10 → Fin 10 → Bool) (tip : Tip)
    (es : List Edge) (ts : List Tip) : Bool :=
  decide (key=i ∧ tip∈ts) && es.all (fun e=>adj e.1 e.2)

def pricesBy (i : Fin 674) (adj : Fin 10 → Fin 10 → Bool) (tip : Tip) : Bool :=
  (priceTable[i.val]?.getD []).any (fun r=>links i r.val.key adj tip r.val.central r.val.marks)
def prices (i : Fin 674) (t : Core) (tip : Tip) : Bool :=
  pricesBy i (fun a b=>decide (t.edge a b)) tip

def pathsBy (i : Fin 674) (adj : Fin 10 → Fin 10 → Bool) (tip : Tip) : Bool :=
  (pathTable[i.val]?.getD []).any (fun r=>links i r.val.key adj tip r.val.central r.val.marks)
def paths (i : Fin 674) (t : Core) (tip : Tip) : Bool :=
  pathsBy i (fun a b=>decide (t.edge a b)) tip

variable {ρ : ℝ} {C : Prepared25 ρ} {D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock}
  {P : K9.Core.NineCore.Actual.Parameters C} {hB : C.boundary.count=15}

theorem cut_allowed (s : Source C D P hB) : cut s.key s.core=false := by
  cases h : cut s.key s.core
  · rfl
  obtain ⟨e,_,hit⟩ := List.any_eq_true.mp h
  exact (e.val.sound s.feasible s.key s.word_eq e.property hit).elim

theorem prices_allowed (s : Source C D P hB) : prices s.key s.core s.book.mark=false := by
  cases h : prices s.key s.core s.book.mark
  · rfl
  obtain ⟨e,_,hit⟩ := List.any_eq_true.mp h
  exact (e.val.rejects Headers.OldHeaders.bank e.property s hit).elim

theorem paths_allowed (s : Source C D P hB) : paths s.key s.core s.book.mark=false := by
  cases h : paths s.key s.core s.book.mark
  · rfl
  obtain ⟨e,_,hit⟩ := List.any_eq_true.mp h
  exact (PathTicket.Ticket.rejects s DiskCovering.N25.Lower.B15.NonWheel.PathRows.bank e.val e.property hit).elim

end DiskCovering.N25.Lower.B15.NonWheel.LocalGates
