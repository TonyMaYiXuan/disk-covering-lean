module

public import DiskCovering.N27.Lower.Residual.PhaseBatch

@[expose] public section

namespace DiskCovering.N27.Lower.Residual.PhaseBatchReplay
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators
open DiskCovering.N27.Lower.Residual.ActualAugmentation DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PathDomain

abbrev RodTable (g : Geometry) := { rows : List (Hub × Nat) // rows = g.rods }

@[noinline] def materialize (g : Geometry) : RodTable g := ⟨g.rods,rfl⟩

def arm {g : Geometry} (t : RodTable g) (e : g.Rod) : Hub × Nat :=
  t.val.get (Fin.cast (congrArg List.length t.property).symm e)

def ends {g : Geometry} (t : RodTable g) (e : g.Rod) : DiskCovering.N27.Lower.Residual.PathDomain.Vertex × DiskCovering.N27.Lower.Residual.PathDomain.Vertex :=
  let r := arm t e
  (.inl r.1,.inr r.2)

def path {d : Data} (t : RodTable d.geometry) (p : Path d) : Bool :=
  decide (∀ i, d.Required (p.arm i) ∧
    (if p.reversed i then (ends t (p.arm i)).swap else ends t (p.arm i)) =
      (p.node i.castSucc,p.node i.succ))

def pair {d : Data} {B : Nat} (t : RodTable d.geometry) (c : PairRule d B) : Bool :=
  decide (path t c.path = true ∧ c.path.steps ≤ c.cap.val+1 ∧
    c.path.start = .inl (.anchor c.left.val) ∧
    c.path.finish = .inl (.anchor c.right.val) ∧
    (SourcePathDomain.Cyclic.steps c.left c.right : ℚ)*gapCap < 1-pairCap c.cap)

def ball {d : Data} {B : Nat} (t : RodTable d.geometry) (c : BallRule d B) : Bool :=
  decide (Function.Bijective c.next ∧
    c.index c.selected ≠ c.index (c.next c.selected) ∧
    (∀ i, path t (c.paths i) = true ∧ (c.paths i).start = c.node ∧
      (c.paths i).finish = .inl (.anchor (c.index i).val) ∧
      (c.paths i).steps ≤ c.cap.val+1) ∧
    (∑ i, wrap (c.index i) (c.index (c.next i))) = 1 ∧
    ∀ i, i ≠ c.selected →
      (SourcePathDomain.Cyclic.steps (c.index i) (c.index (c.next i)) : ℚ)*gapCap+ballCap c.cap < 1)

def rule {d : Data} {B : Nat} (t : RodTable d.geometry) : Rule d B → Bool
  | .adjacent _ | .order _ => true
  | .pair c => pair t c
  | .ball c => ball t c

def Support {d : Data} (t : RodTable d.geometry) (p : PairSupport d) (a b : Nat) : Prop :=
  d.Required p.first ∧ d.Required p.second ∧
    (arm t p.first).1 = (arm t p.second).1 ∧ (arm t p.first).2 = a ∧ (arm t p.second).2 = b

instance {d : Data} (t : RodTable d.geometry) (p : PairSupport d) (a b : Nat) :
    Decidable (Support t p a b) := by unfold Support; infer_instance

def clique {d : Data} (t : RodTable d.geometry) (q : CliqueRecipe d) : Bool :=
  decide (Support t q.ab q.a q.b ∧ Support t q.bc q.b q.c ∧ Support t q.ca q.c q.a)

def AugArm {d a : Data} (old : RodTable d.geometry) (new : RodTable a.geometry)
    (t : DiskCovering.N27.Lower.Residual.ActualAugmentation.Certificate d a) (e : a.Rod) : Prop :=
  let raw := arm new e
  match raw.1 with
  | .anchor i => d.Required (t.oldRod e) ∧ arm old (t.oldRod e) = (.anchor i,raw.2)
  | .face f => match t.recipe f with
    | .original h => d.Required (t.oldRod e) ∧ arm old (t.oldRod e) = (h,raw.2)
    | .clique q => clique old q=true ∧ (raw.2=q.a ∨ raw.2=q.b ∨ raw.2=q.c)

instance {d a : Data} (old : RodTable d.geometry) (new : RodTable a.geometry)
    (t : DiskCovering.N27.Lower.Residual.ActualAugmentation.Certificate d a) (e : a.Rod) : Decidable (AugArm old new t e) := by
  unfold AugArm
  dsimp only
  generalize hhub : (arm new e).1 = hub
  cases hub with
  | anchor i => infer_instance
  | face f =>
    dsimp only
    cases t.recipe f <;> dsimp only <;> infer_instance

@[noinline] def augment {d a : Data} (old : RodTable d.geometry) (new : RodTable a.geometry)
    (t : DiskCovering.N27.Lower.Residual.ActualAugmentation.Certificate d a) : Bool :=
  decide (∀ e : a.Rod, a.Required e → AugArm old new t e)

end DiskCovering.N27.Lower.Residual.PhaseBatchReplay
