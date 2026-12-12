module

public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenNecklaces
public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenRoles
public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxExit
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroFluxExit
public import DiskCovering.N30.Lower.B17.FullStars.FullStarBareRates
public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutWords
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenPaths

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBaseTests
open Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenNecklaces
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def deep (m:Fin 664) := DeepGeometry.Flux.DeepFlux.coverage DeepGeometry.Flux.DeepFlux.profiles (native m) false
def positions (m : Fin 664) : List (Fin 11) × List (Fin 11×Bool) :=
  let zero:=(List.finRange 11).filter (fun i=>DiskCovering.N30.Lower.B17.Unmarked.ZeroFlux.priced (native m) i false)
  (zero,Model.ZeroCutWords.chords (eleven m))

/-- The original zero-corner prices and the two types of true shell chord
depend only on the central disk. Construct them once outside the receiver scan. -/
def positionTable : Vector (List (Fin 11) × List (Fin 11×Bool)) 664:=Vector.ofFn positions

theorem position_at (m : Fin 664) : positionTable.get m=positions m:=by
  change (Vector.ofFn positions)[m.val] = positions m
  exact Vector.getElem_ofFn m.isLt

def emptyCorner (m:Fin 664) (w:Code 11):=
  (positionTable.get m).1.any (fun i=>decide (advance w i=0))
def long (m:Fin 664) (w:Code 11):=
  (positionTable.get m).2.any fun (s,b)=>decide (6≤Model.ZeroCutWords.total (advance w) s b)
def annulus (m:Fin 664) (w:Code 11):=
  Three.ZeroThreeElevenRoles.available (Three.ZeroThreeElevenRoles.first w) (fee m).1 (fee m).2
def star (m:Fin 664) (w:Code 11):=FullStars.FullStarZero.fails FullStars.FullStarBareRates.rates (native m) (originalWord w)
def innerTable : Array (Array Nat) := Array.ofFn innerArr
def edgesTable : Array (List (Fin 13 × Fin 13)) := Array.ofFn adjEdges

def localDegrees (m:Fin 664) (w:Code 11):=decide (admissible m w) && !emptyCorner m w && !long m w

def localDegreesFast (m : Fin 664) (w : Code 11) : Bool :=
  !emptyCorner m w && !long m w &&
    if w.ear.isNone then
      admissibleFast (innerTable.getD m.val #[]) (edgesTable.getD m.val [])
        (Array.ofFn (fun j : Fin 11 => advance w j + 1))
    else decide (admissible m w)

@[csimp] theorem localDegrees_eq_fast : localDegrees = localDegreesFast := by
  funext m w
  unfold localDegrees localDegreesFast
  have h1 : (if w.ear.isNone then
      admissibleFast (innerTable.getD m.val #[]) (edgesTable.getD m.val [])
        (Array.ofFn (fun j : Fin 11 => advance w j + 1))
    else decide (admissible m w)) = decide (admissible m w) := by
    cases he : w.ear with
    | none =>
      simp only [Option.isNone_none, ↓reduceIte]
      have hi : innerTable.getD m.val #[] = innerArr m := by
        unfold innerTable
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left m.isLt, Option.getD_some]
      have he2 : edgesTable.getD m.val [] = adjEdges m := by
        unfold edgesTable
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left m.isLt, Option.getD_some]
      rw [hi, he2]
      exact admissibleFast_eq m w he
    | some _ => simp
  rw [h1]
  cases decide (admissible m w) <;> cases emptyCorner m w <;> cases long m w <;> rfl
def viable (m:Fin 664) (w:Code 11) :=localDegrees m w && !annulus m w && !star m w

theorem factors {m : Fin 664} {w : Code 11} (h : viable m w=true) :
    localDegrees m w=true ∧ star m w=false:=by
  obtain ⟨pair,c⟩:=Bool.and_eq_true_iff.mp h
  exact ⟨(Bool.and_eq_true_iff.mp pair).1,by cases q:star m w <;> simp_all⟩

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb whole in
theorem deep_real (none:ears D=0) (p:Whole.Eleven.ElevenCatalog.Placement) (lim:p.model.val<664)
    (place:Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p) : deep ⟨p.model.val,lim⟩=false:=by
  cases yes:deep ⟨p.model.val,lim⟩ with
  | false=>rfl
  | true=>exact False.elim (DeepGeometry.Flux.DeepFlux.physical M P hk two hm hb whole p place false none yes)

include hm hb in
theorem physical (S:Classification.OriginalShape.Shape M P) (none:ears D=0) (p:Whole.Eleven.ElevenCatalog.Placement)
    (lim:p.model.val<664) (place:Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (w:Whole.Eleven.ElevenWord.Code) (H:Whole.Eleven.ElevenWord.Synchronized M P hk p whole w)
    (deg:Whole.Eleven.ElevenWord.DegreeRules p.model w) (low:∃i,Whole.Eleven.ElevenWord.degree p.model w i≤5) :
    viable ⟨p.model.val,lim⟩ (word w)=true:=by
  let m:Fin 664:=⟨p.model.val,lim⟩
  have actual:admissible m (word w):=⟨deg.lower,low,deg.isolated⟩
  have N:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.eleven_network M P whole hk two hm hb p lim place
  have sync:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.sync M P hk whole p w H
  have noCorner:emptyCorner m (word w)=false:=by
    cases yes:emptyCorner m (word w) with
    | false=>rfl
    | true=>
      obtain ⟨i,eligible,zero⟩:=List.any_eq_true.mp yes
      change i∈(positionTable.get m).1 at eligible
      rw [position_at] at eligible
      have hit:= (List.mem_filter.mp eligible).2
      have price:=DiskCovering.N30.Lower.B17.Unmarked.ZeroFlux.no_zero M P hk two hm hb whole p place w H false none i (of_decide_eq_true zero)
      change DiskCovering.N30.Lower.B17.Unmarked.ZeroFlux.priced p.model i false=true at hit
      rw [price] at hit;exact (Bool.false_ne_true hit).elim
  have noLong:long m (word w)=false:=by
    cases yes:long m (word w) with
    | false=>rfl
    | true=>
      obtain ⟨⟨s,q⟩,slots,len⟩:=List.any_eq_true.mp yes
      change (s,q)∈(positionTable.get m).2 at slots
      rw [position_at] at slots
      have a:=of_decide_eq_true len
      obtain ⟨f,fm,near,far⟩:=Model.ZeroCutWords.chord_mem slots
      exact False.elim (Model.ZeroCutWords.impossible_at M P hk whole hm hb none _ N sync s q a f fm near far)
  have outer:=Three.ZeroThreeElevenRoles.physical M P hk two hm hb whole S none p lim place w H low
  have allStars:=FullStars.FullStarBareRates.physical M P hk two p whole hm hb none w H lim place
  change annulus m (word w)=false at outer
  change star m (word w)=false at allStars
  change viable m (word w)=true
  simp [viable,localDegrees,actual,noCorner,noLong,outer,allStars]

end
end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBaseTests
