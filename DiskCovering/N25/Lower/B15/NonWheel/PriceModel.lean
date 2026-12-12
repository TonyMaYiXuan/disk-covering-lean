module

public import DiskCovering.N25.Lower.B15.NonWheel.PhysicalGraph
public import DiskCovering.N25.Lower.B15.K8.Annulus.Transport

@[expose] public section

/-! Price the labelled source once, independently of the different genuine
target cores. The only central information a particular map uses is its
short list of required centre pairs, in the relative nine-shell frame. -/
namespace DiskCovering.N25.Lower.B15.NonWheel.PriceModel
open DiskCovering.N25.Lower.Classification K9.Exterior.NineExterior
open K8.Annulus.EightAnnulus (Star)
abbrev Edge := Fin 10 × Fin 10
abbrev Tip := Option (Fin 15)

structure Price where
  e : Entry
  paid : entryCheck e=true
  stars : Array Star
  checked : K8.Annulus.EightAnnulus.check e stars=true

structure Header (n : Nat) where
  source : Fin n
  stars : Array Star

def Header.checked {n : Nat} (bank : Fin n → {e : Entry // entryCheck e=true}) (h : Header n) :=
  K8.Annulus.EightAnnulus.check (bank h.source).val h.stars

def Header.price {n : Nat} (bank : Fin n → {e : Entry // entryCheck e=true})
    (h : Header n) (ok : h.checked bank=true) : Price :=
  ⟨(bank h.source).val,(bank h.source).property,h.stars,ok⟩

abbrev oldCount := 536 + K9.Exterior.WheelPrices.NineExterior.count

def old (i : Fin oldCount) : {e : Entry // entryCheck e=true} :=
  if h : i.val<536 then K8.Annulus.EightAnnulus.Transport.spectrum ⟨i.val,h⟩
  else K9.Exterior.WheelPrices.NineExterior.rows ⟨i.val-536,by have := i.isLt; dsimp only [oldCount] at *; omega⟩

def required (es : List Edge) (a b : Fin 10) : Bool := decide ((a,b)∈es ∨ (b,a)∈es)

structure Ticket (n : Nat) where
  key : Fin 674
  head : Fin n
  map : K8.Annulus.EightAnnulus.Layout.Map
  central : List Edge
  marks : List Tip

def Ticket.checkedStars {n : Nat} (stars : Array Star) (p : Ticket n) : Bool :=
  p.marks.all (fun tip=>(List.finRange stars.size).all (fun i=>
    DiskCovering.N25.Lower.B15.NonWheel.PhysicalGraph.test (K9.Exterior.NineExterior.WheelAtlas.word p.key) (required p.central) tip p.map stars[i.val]!))

def Ticket.checked {n : Nat} (bank : Fin n → Price) (p : Ticket n) : Bool :=
  p.checkedStars (bank p.head).stars

def Ticket.fires {n : Nat} (p : Ticket n) (i : Fin 674) (t : Core) (tip : Tip) : Bool :=
  decide (p.key=i ∧ tip∈p.marks) && p.central.all (fun e=>decide (t.edge e.1 e.2))

theorem Ticket.rejects {n : Nat} (bank : Fin n→Price) (q : Ticket n) (checked : q.checked bank=true)
    {ρ : ℝ} {C : Prepared25 ρ} {D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock}
    {P : K9.Core.NineCore.Actual.Parameters C} {hB : C.boundary.count=15} (s : Source C D P hB)
    (hit : q.fires s.key s.core s.book.mark=true) : False := by
  obtain ⟨id,uses⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨eqn,mark⟩ := of_decide_eq_true id
  let r := bank q.head
  refine DiskCovering.N25.Lower.B15.NonWheel.PhysicalGraph.impossible s.book (core:=required q.central) ?_ r.e r.paid r.stars r.checked q.map ?_
  · intro a b on
    obtain h|h := of_decide_eq_true on
    · exact (s.matches a b).mp (of_decide_eq_true (List.all_eq_true.mp uses (a,b) h))
    · exact ((s.matches b a).mp (of_decide_eq_true (List.all_eq_true.mp uses (b,a) h))).symm
  · have active := List.all_eq_true.mp checked s.book.mark mark
    have wordEq : DiskCovering.N25.Lower.B15.NonWheel.FaceWindows.W C D P hB s.map s.reversed = K9.Exterior.NineExterior.WheelAtlas.word s.key := s.word_eq
    rw [eqn, ←wordEq] at active
    exact active

end DiskCovering.N25.Lower.B15.NonWheel.PriceModel
