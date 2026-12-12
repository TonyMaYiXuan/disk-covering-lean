module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Actual
public import DiskCovering.N25.Lower.B15.K9.Exterior.Transport
public import DiskCovering.N25.Lower.B15.K9.Exterior.WindowFrame

@[expose] public section

/-! Positive stars may fold onto the actual twenty-five sites. Each tested
edge is either a genuine original incidence or equality of its endpoints.
The two original owner rods always use the same outside orientation. -/

namespace DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi K9.Exterior.NineExterior
open DoubleFan.Balanced (Site Shell Anchor)
open K9.Exterior.SupportOrder.NineExterior

abbrev Word := Shell → Nat

def «prefix» (w : Word) : Nat → Nat
  | 0 => 0
  | n+1 => «prefix» w n + w (Fin.ofNat 8 n)

def left (w : Word) (i : Shell) : Anchor := Fin.ofNat 15 («prefix» w i.val)
def right (w : Word) (i : Shell) : Anchor := left w i + Fin.ofNat 15 (w i)

inductive Vertex where
  | outside (i : Anchor)
  | shell (i : Shell)
  | deep (second : Bool)
  deriving DecidableEq, Inhabited

def decode (v : Site) : Vertex :=
  if h : v.val<15 then .outside ⟨v.val,h⟩
  else if h' : v.val<23 then .shell ⟨v.val-15,by omega⟩ else .deep (decide (v.val=24))

def inner (i : Fin 10) : Site := ⟨15+i.val,by have := i.isLt; omega⟩
def out (i : Anchor) : Site := ⟨i.val,by have := i.isLt; omega⟩

structure Pattern where
  word : Word
  marked : Option Anchor
  cap : Shell
  length : Fin 5
  deriving Inhabited

def Pattern.side (p : Pattern) (i : Shell) : Bool := decide (p.length.val+2≤(i-p.cap).val)
def Pattern.onFan (p : Pattern) (i : Shell) (a : Anchor) : Bool := decide
  (a=left p.word i ∨ a=right p.word i ∨
    K9.Exterior.SupportOrder.NineExterior.Arc.position (left p.word i) a≤p.word i ∧ p.marked≠some a)

def Pattern.ownerEdge (p : Pattern) (a b : Anchor) : Bool := decide
  (b=a+1 ∨ a=b+1 ∨
    (p.marked=some (a+1) ∧ b=a+2) ∨ (p.marked=some (b+1) ∧ a=b+2))

def Pattern.edge (p : Pattern) (u v : Site) : Bool :=
  decide (u=v) || match decode u,decode v with
  | .outside a,.outside b => p.ownerEdge a b
  | .outside a,.shell i | .shell i,.outside a => p.onFan i a
  | .shell i,.shell j => decide (j=i+1 ∨ i=j+1)
  | .deep b,.shell j | .shell j,.deep b => decide (p.side j=b ∨ p.side (j-1)=b)
  | .deep _,.deep _ => true
  | _,_ => false

structure Realized {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15) (p : Pattern) where
  frame : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15
  sites : Site ↪ Fin C.m
  owners : ∀i, sites (out i)=C.boundary.owner (Fin.cast hB.symm
    (⟨frame.index i.val,frame.index_lt _⟩ : Fin 15))
  edges : ∀ i j, p.edge i j=true → DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Touch C (sites i) (sites j)

structure Map where
  owners : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15
  centers : Array Site

instance : Inhabited Map := ⟨⟨⟨0,false⟩,#[]⟩⟩

def Map.apply (m : Map) (i : Site) : Site :=
  if i.val<15 then out ⟨m.owners.index i.val,m.owners.index_lt _⟩
  else m.centers.getD (i.val-15) 0

def good (p : Pattern) (m : Map) : Star → Bool
  | .empty | .single _ => true
  | .edge a b => p.edge (m.apply a) (m.apply b)
  | .triangle a b c => (p.edge (m.apply a) (m.apply b) &&
      p.edge (m.apply b) (m.apply c)) && p.edge (m.apply c) (m.apply a)

theorem good_sound {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {p : Pattern}
    (D : Realized C hB p) (m : Map) (t : Star) (ok : good p m t=true) :
    t.Actual C (fun v=>D.sites (m.apply v)) := by
  cases t with
  | empty | single _ => trivial
  | edge a b => exact D.edges _ _ ok
  | triangle a b c =>
    obtain ⟨⟨x,y⟩,z⟩ := (by simpa only [good,Bool.and_eq_true_iff] using ok :
      (p.edge (m.apply a) (m.apply b)=true ∧ p.edge (m.apply b) (m.apply c)=true) ∧
      p.edge (m.apply c) (m.apply a)=true)
    exact ⟨D.edges _ _ x,D.edges _ _ y,D.edges _ _ z⟩

noncomputable section

theorem mapped_owner {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15}
    (sites : Site → Fin C.m) (frame : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15)
    (owners : ∀ i : Anchor,sites (out i)=C.boundary.owner (Fin.cast hB.symm
      (⟨frame.index i.val,frame.index_lt _⟩ : Fin 15))) (m : Map) (a : Anchor) (i : Site) (hi : i∈ownerPair a) :
    DoubleFan.Balanced.HasOwner C (originalIndex C hB (switchFrame frame m.owners) a) (sites (m.apply i)) := by
  have k := a.isLt
  change i∈({DoubleFan.Balanced.outer a.val,DoubleFan.Balanced.outer (a.val+1)} : Finset Site) at hi
  rcases Finset.mem_insert.mp hi with hl | hr
  · subst i
    let j := a
    have ap : m.apply (DoubleFan.Balanced.outer a.val)=
        out ⟨m.owners.index j.val,m.owners.index_lt _⟩ := by
      simp [Map.apply,DoubleFan.Balanced.outer,j,Nat.mod_eq_of_lt k,k]
    rw [ap,owners]
    rcases switch_incidence frame m.owners a j (Or.inl rfl) with h | h
    · left; exact congrArg C.boundary.owner (Fin.ext h)
    · right
      apply congrArg C.boundary.owner
      apply Fin.ext
      simpa only [originalIndex,DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next,Fin.val_mk,Fin.val_cast,hB] using h
  · obtain rfl := Finset.mem_singleton.mp hr
    let j := nextOuter a
    have hj : (a.val + 1) % 15 < 15 := Nat.mod_lt _ (by decide)
    have ap : m.apply (DoubleFan.Balanced.outer (a.val+1))=
        out ⟨m.owners.index j.val,m.owners.index_lt _⟩ := by
      simp [Map.apply,DoubleFan.Balanced.outer,j,nextOuter,hj]
    rw [ap,owners]
    rcases switch_incidence frame m.owners a j (Or.inr rfl) with h | h
    · left; exact congrArg C.boundary.owner (Fin.ext h)
    · right
      apply congrArg C.boundary.owner
      apply Fin.ext
      simpa only [originalIndex,DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next,Fin.val_mk,Fin.val_cast,hB] using h

theorem endpoint_owner {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15} {p : Pattern}
    (D : Realized C hB p) (m : Map) (a : Anchor) (i : Site) (hi : i∈ownerPair a) :
    DoubleFan.Balanced.HasOwner C (originalIndex C hB (switchFrame D.frame m.owners) a) (D.sites (m.apply i)) :=
  mapped_owner D.sites D.frame D.owners m a i hi

theorem spectrum_impossible {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15}
    {p : Pattern} (D : Realized C hB p) (m : Map) {entry : Entry}
    (harmonic : entry.stress.check=true) {stars : Array Star} (costed : DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.check entry stars=true)
    (matchAll : (List.finRange stars.size).all (fun i=>good p m stars[i.val]!)=true) : False := by
  apply K9.Exterior.NineExterior.impossible entry.pairs harmonic
  apply ofNeighbors C hB entry stars costed (switchFrame D.frame m.owners)
    (fun i=>D.sites (m.apply i)) (endpoint_owner D m)
  intro f
  have hs : stars.size=entry.stars :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp costed).1
  have hf : f.val<stars.size := hs.symm ▸ f.isLt
  let i : Fin stars.size := ⟨f.val,hf⟩
  exact good_sound D m _ (List.all_eq_true.mp matchAll i (List.mem_finRange i))

end
end DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus.Layout
