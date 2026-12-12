module

public import DiskCovering.N27.Lower.B15.OneDeep.Bundle00
meta import DiskCovering.N27.Lower.B15.OneDeep.Bundle00
public import DiskCovering.N27.Lower.B15.Elimination.AttachmentData
meta import DiskCovering.N27.Lower.B15.Elimination.AttachmentData

@[expose] public section

/-! The finite end of the single-attachment reduction.  First one
dihedral map normalizes the complete five-label actual X star.  Then a
literal color test embeds that star in one of the original length-2/3
gap-chain states.  Both gates retain the same owner ear and shell root. -/

namespace DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.N27.Lower.B15.Classification.B15HighAnnulus OneDeep.Classification.B15OneDeepOuter DiskCovering.N27.Lower.Geometry.FiniteDirectedCycles DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open Elimination.Residual.AttachmentB15Data
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

abbrev Shape := Fin 15 × Fin 4

def shapeChain (e : EarChoice) (p : Shape) : List (Fin 15) :=
  ((List.range (p.2.val+1)).map (fun t =>
    (⟨(p.1.val+t)%15,Nat.mod_lt _ (by decide)⟩ : Fin 15))).filter
      (fun a => decide (e≠some a))

def ownerSlot (a : Fin 15) : Fin 16 := ⟨a.val,by have := a.isLt;omega⟩
def shapeBoundary (e : EarChoice) (p : Shape) : List (Fin 16) :=
  15::(shapeChain e p).map ownerSlot

def transportEar (reverse : Bool) (base : Fin 15) (e : EarChoice) : EarChoice :=
  e.map (DiskCovering.N27.Lower.Exact.BoundaryDihedral.inverse reverse base)

def localMap (reverse : Bool) (base start : Fin 15) (a : Fin 5) : Fin 16 :=
  if h : a.val<4 then ownerSlot
    (DiskCovering.N27.Lower.Exact.BoundaryDihedral.inverse reverse base (Elimination.Residual.AttachmentB15Data.owner start ⟨a.val,h⟩))
  else 15

def rawChain (start : Fin 15) (alive : Fin 5 → Bool) : List (Fin 15) :=
  (chainSlots alive).map (Elimination.Residual.AttachmentB15Data.owner start)

def Normalized (reverse : Bool) (base start : Fin 15) (ear : EarChoice)
    (alive : Fin 5 → Bool) (rootEdge : Fin 4 → Bool) (p : Shape) : Prop :=
  let e := transportEar reverse base ear
  ((shapeChain e p).length=3 ∨ (shapeChain e p).length=4) ∧
  (shapeChain e p).toFinset=(rawChain start alive).toFinset.image (DiskCovering.N27.Lower.Exact.BoundaryDihedral.inverse reverse base) ∧
  ∀ q∈pairs (shapeBoundary e p++(shapeBoundary e p).take 1),
    ∃ a b : Fin 5,a∈live alive ∧ b∈live alive ∧
      localMap reverse base start a=q.1 ∧ localMap reverse base start b=q.2 ∧
      adjacent start ear rootEdge a b

instance (reverse : Bool) (base start : Fin 15) (ear : EarChoice)
    (alive : Fin 5 → Bool) (rootEdge : Fin 4 → Bool) (p : Shape) :
    Decidable (Normalized reverse base start ear alive rootEdge p) := by
  unfold Normalized
  infer_instance

def NormalizationPass (reverse : Bool) (base : Fin 15) : Prop :=
  ∀ start : Fin 15,∀ ear : EarChoice,∀ alive : Fin 5 → Bool,∀ rootEdge : Fin 4 → Bool,
    Valid start ear alive rootEdge → ∃ p : Shape,Normalized reverse base start ear alive rootEdge p

opaque normalizationDecision (reverse : Bool) (base : Fin 15) :
    Decidable (NormalizationPass reverse base) := by
  unfold NormalizationPass
  infer_instance

def normalizationCheck (reverse : Bool) (base : Fin 15) : Bool :=
  @decide (NormalizationPass reverse base) (normalizationDecision reverse base)

theorem normalization_checked (reverse : Bool) (base : Fin 15) :
    normalizationCheck reverse base=true := by
  revert reverse base; native_decide

theorem normalize (reverse : Bool) (base start : Fin 15) (ear : EarChoice)
    (alive : Fin 5 → Bool) (rootEdge : Fin 4 → Bool)
    (h : Valid start ear alive rootEdge) :
    ∃ p : Shape,Normalized reverse base start ear alive rootEdge p :=
  (@of_decide_eq_true (NormalizationPass reverse base) (normalizationDecision reverse base)
    (normalization_checked reverse base)) start ear alive rootEdge h

def label (root : Fin 10) (a : Fin 16) : Fin 27 :=
  ⟨if a.val<15 then a.val else 15+root.val,by
    have ha := a.isLt
    have hr := root.isLt
    split_ifs <;> omega⟩

def shapeFaces (root : Fin 10) (e : EarChoice) (p : Shape) : Finset (Finset ℕ) :=
  ((pairs (shapeBoundary e p++(shapeBoundary e p).take 1)).map
    (fun q => ({(label root q.1).val,(label root q.2).val,25} : Finset ℕ))).toFinset

def internal (e : EarChoice) (p : Shape) (i : Fin (present e).card) : Prop :=
  subsetOrder (present e) i∈shapeChain e p ∧
    subsetOrder (present e) (finRotate (present e).card i)∈shapeChain e p

instance (e : EarChoice) (p : Shape) (i : Fin (present e).card) : Decidable (internal e p i) := by
  unfold internal
  infer_instance

def safeMixed (w : Word 10) (e : EarChoice) (p : Shape) : Finset (Finset ℕ) :=
  (Finset.univ.filter (fun i : Fin (present e).card => ¬internal e p i)).image
    (fun i => {(subsetOrder (present e) i).val,
      (subsetOrder (present e) (finRotate (present e).card i)).val,
      15+(color (by decide : 0<10) (present e) w i).val})

def permitted (w : Word 10) (e : EarChoice) (p : Shape) (root : Fin 10) : Finset (Finset ℕ) :=
  supportFaces w ∪ safeMixed w e p ∪ shapeFaces root e p ∪ earFaces e

def Ready (w : Word 10) (e : EarChoice) (p : Shape) (root : Fin 10) : Prop :=
  GoodSupport (present e) w ∧
  ((shapeChain e p).length=3 ∨ (shapeChain e p).length=4) ∧
  ∀ i : Fin (present e).card,internal e p i → color (by decide) (present e) w i=root

instance (w : Word 10) (e : EarChoice) (p : Shape) (root : Fin 10) :
    Decidable (Ready w e p root) := by unfold Ready;infer_instance

def FormatPass (w : Word 10) : Prop := ∀ e : EarChoice,∀ p : Shape,∀ root : Fin 10,
  Ready w e p root → ∃ s∈states (by decide : 0<10) w,
    s.ear=e ∧ outerFaces w s⊆permitted w e p root

opaque formatDecision (w : Word 10) : Decidable (FormatPass w) := by
  unfold FormatPass
  infer_instance

def format (w : Word 10) : Bool := @decide (FormatPass w) (formatDecision w)

theorem complete (w : Word 10) (hformat : format w=true)
    (e : EarChoice) (p : Shape) (root : Fin 10) (h : Ready w e p root) :
    ∃ s∈states (by decide : 0<10) w,s.ear=e ∧ outerFaces w s⊆permitted w e p root :=
  (@of_decide_eq_true (FormatPass w) (formatDecision w) hformat) e p root h

end DiskCovering.N27.Lower.B15.K10.Classification.B15AttachmentStateData
