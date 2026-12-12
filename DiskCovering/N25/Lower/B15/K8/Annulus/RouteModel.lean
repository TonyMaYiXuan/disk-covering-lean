module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Transport

@[expose] public section

/-! A source map at a shoulder uses only the incidences paid at that
level. A central row fixes the true cap and shorter deep fan as well. -/
namespace DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Transport K9.Exterior.SupportOrder.NineExterior
open DoubleFan.Balanced (Site Shell Anchor)
abbrev Bank := Fin 180 → Certified

def digits (n : Nat) : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word := fun i=>n/5^(7-i.val)%5

def markAt (i : Fin 16) : Option Anchor :=
  if h : i.val<15 then some ⟨i.val,h⟩ else none

def markIndex : Option Anchor → Fin 16
  | none => 15
  | some a => ⟨a.val,by have := a.isLt; omega⟩

theorem mark_inverse : ∀ m,markAt (markIndex m)=m := by
  intro m; cases m with
  | none => rfl
  | some a => simp [markAt,markIndex,a.isLt]

def eligible (w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word) : Option Anchor → Bool
  | none => true
  | some a => (List.finRange 8).any (fun i=>
      decide (0<K9.Exterior.SupportOrder.NineExterior.Arc.position (left w i) a ∧ K9.Exterior.SupportOrder.NineExterior.Arc.position (left w i) a<w i))

structure Ticket where
  source : Fin 180
  map : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Map
  deriving Inhabited

def Ticket.check (bank : Bank) (w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word) (s : Scope) (t : Ticket) : Bool :=
  headerFits (bank t.source) w s t.map

inductive AtMark where
  | window (path : List DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Windows.Step)
  | source (t : Ticket)
  | balanced
  | central (tickets : Array Ticket)
  | absent
  deriving Inhabited

inductive AtWord where
  | window (path : List DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Windows.Step)
  | source (t : Ticket)
  | marks (rows : Array AtMark)
  deriving Inhabited

def centralIndex (i : Shell) (k : Fin 3) : Nat := i.val*3+k.val

def AtMark.check (bank : Bank) (w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word) (m : Option Anchor) : AtMark → Bool
  | .absent => !(eligible w m)
  | .window rs => DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Windows.excludes w m rs
  | .source t => t.check bank w (.marked m)
  | .balanced => decide (m=none) && (List.finRange 8).all (fun i=>decide (w i=balancedWord i))
  | .central ts => (List.finRange 8).all (fun s=>(List.finRange 3).all
      (fun l=>(ts.getD (centralIndex s l) default).check bank w (.central m s ⟨l.val,by omega⟩)))

def AtWord.check (bank : Bank) (w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word) : AtWord → Bool
  | .window rs => DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Windows.excludes w none rs
  | .source t => t.check bank w .sparse
  | .marks rs => (List.finRange 16).all fun i=>(rs.getD i.val .absent).check bank w (markAt i)

theorem AtMark.sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {p : Pattern}
    (D : Realized C hB p) (bank : Bank) (r : AtMark) (ok : r.check bank p.word p.marked=true)
    (short : ∀i,p.word i≤4) (shallow : p.length.val≤2) (ear : eligible p.word p.marked=true) : False := by
  cases r with
  | absent => simp [AtMark.check,ear] at ok
  | window rs => exact DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Windows.impossible (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Windows.physical D short) rs ok
  | source t => exact header_impossible D (bank t.source) (.marked p.marked) rfl t.map ok
  | balanced =>
    have h := Bool.and_eq_true_iff.mp ok
    have e : p.word=balancedWord := funext (fun i=>
      of_decide_eq_true (List.all_eq_true.mp h.2 i (List.mem_finRange _)))
    exact balanced_impossible D e (of_decide_eq_true h.1)
  | central ts =>
    let k : Fin 3 := ⟨p.length.val,by omega⟩
    have row := List.all_eq_true.mp (List.all_eq_true.mp ok p.cap (List.mem_finRange _)) k (List.mem_finRange _)
    let t := ts.getD (centralIndex p.cap k) default
    exact header_impossible D (bank t.source) (.central p.marked p.cap p.length) ⟨rfl,rfl,rfl⟩ t.map row

theorem AtWord.sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {p : Pattern}
    (D : Realized C hB p) (bank : Bank) (r : AtWord) (ok : r.check bank p.word=true)
    (short : ∀i,p.word i≤4) (shallow : p.length.val≤2) (ear : eligible p.word p.marked=true) : False := by
  cases r with
  | window rs => exact DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Windows.impossible (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Windows.empty_mark (DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Windows.physical D short)) rs ok
  | source t => exact header_impossible D (bank t.source) .sparse trivial t.map ok
  | marks rs =>
    have row := List.all_eq_true.mp ok (markIndex p.marked) (List.mem_finRange _)
    rw [mark_inverse] at row
    exact AtMark.sound D bank _ row short shallow ear

structure Spelling where
  key : Nat
  route : AtWord
  deriving Inhabited

def Spelling.check (bank : Bank) (s : Spelling) : Bool := s.route.check bank (digits s.key)

def certifiedRows (bank : Bank) (rows : List Spelling) (ok : rows.all (Spelling.check bank)=true) :
    List {r : Spelling // r.check bank=true} :=
  rows.attach.map fun r=>⟨r.val,List.all_eq_true.mp ok r.val r.property⟩

end DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Routing

namespace DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Enumeration
open DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase
open DoubleFan.Balanced (Shell)

def rim (m : CyclicMap 8) (i : Shell) : Shell := ⟨m.index i.val,m.index_lt _⟩
def action (m : CyclicMap 8) (w : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word) : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout.Word := fun i=>w (rim m i)

end DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Enumeration
