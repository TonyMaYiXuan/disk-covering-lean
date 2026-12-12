module

public import DiskCovering.N29.Lower.Residual.Twelve.IrregularCensus
public import DiskCovering.N29.Lower.Residual.Twelve.IrregularAreaData

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows
open Bridge.Receiver.BridgeLeaf (Slot liftDiff lifted_step_bound steps)
open DiskCovering.N29.Lower.Residual.Receiver (edges)
open DiskCovering.N29.Lower.Classification
open scoped Classical Fin.NatCast
noncomputable section

abbrev Id := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.Id
abbrev Table := Vector (Vector ℚ 17) 17
def entry (t : Table) (i j : Slot) := (t.get i).get j
def tab (f : Slot→Slot→ℚ) : Table := Vector.ofFn (fun i => Vector.ofFn (f i))
private theorem get_fn {α : Type*} {m : ℕ} (f : Fin m→α) (i : Fin m) : (Vector.ofFn f).get i=f i := by
  change (Vector.ofFn f)[i.val]=f i
  simp only [Vector.getElem_ofFn]
@[simp] theorem tab_get (f : Slot→Slot→ℚ) (i j : Slot) : entry (tab f) i j=f i j := by
  simp only [tab,entry,get_fn]

structure Leg where
  src : Slot
  dst : Slot
  guard : ℕ

def ends := (Exact.Certificate.PackedData.decode endRaw).getD #[]
def pathCodes := (Exact.Certificate.PackedData.decode pathRaw).getD #[]
def offset (i : ℕ) := (ends.getD i 0).toNat
def legs (i : Id) : List Leg := (List.range (offset (i.val+1)-offset i.val)).map fun j =>
  let code := (pathCodes.getD (offset i.val+j) 0).toNat
  ⟨(code:Slot),((code/17:ℕ):Slot),code/17/17⟩

/-- Forward travel across k original owner arcs costs at most k caps.
Backward travel over an adjacent seam also has its zero-length lower bound. -/
def direct (i j : Slot) : ℚ := (steps i j:ℚ)*arcTurnCap-Bridge.Receiver.BridgeLeaf.Window.wrap i j
def initial := tab fun i j => if i=j+1 then min (direct i j) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.price i j 1) else direct i j
def insert (w : Slot→ℕ) (t : Table) (e : Leg) : Table :=
  if DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.legal w e.src e.dst e.guard then
    tab fun i j => if i=e.src ∧ j=e.dst then min (entry t i j) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.price i j e.guard) else entry t i j
  else t

def relax (t : Table) (k : Slot) : Table :=
  tab fun i j => min (entry t i j) (entry t i k+entry t k j)
def table (i : Id) : Table :=
  (List.finRange 17).foldl relax ((legs i).foldl (insert (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word i)) initial)
def upper (i : Id) (a b : Slot) := entry (table i) a b+Bridge.Receiver.BridgeLeaf.Window.wrap a b
def lower (i : Id) (a b : Slot) := -entry (table i) b a+Bridge.Receiver.BridgeLeaf.Window.wrap a b

def Bounds (u : Slot→ℝ) (t : Table) := ∀ i j,u j-u i≤(entry t i j:ℝ)

private theorem fold_invariant {α β : Type*} (P : β→Prop) (g : β→α→β)
    (step : ∀ b a,P b → P (g b a)) (l : List α) (b : β) (h : P b) : P (l.foldl g b) := by
  induction l generalizing b with
  | nil => exact h
  | cons a as ih => exact ih (g b a) (step b a h)

private theorem insert_sound {u : Slot→ℝ} {w : Slot→ℕ}
    (edges : ∀ i j c,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.legal w i j c → u j-u i≤(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.price i j c:ℝ))
    (t : Table) (e : Leg) (h : Bounds u t) : Bounds u (insert w t e) := by
  unfold insert
  split
  next ok =>
    intro i j
    rw [tab_get]
    split
    next eq =>
      obtain ⟨rfl,rfl⟩ := eq
      rw [Rat.cast_min];exact le_min (h e.src e.dst) (edges _ _ _ ok)
    next => exact h i j
  next => exact h

private theorem relax_sound {u : Slot→ℝ} (t : Table) (k : Slot) (h : Bounds u t) : Bounds u (relax t k) := by
  intro i j
  simp only [relax,tab_get,Rat.cast_min,Rat.cast_add]
  exact le_min (h i j) (by linarith only [h i k,h k j])

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

theorem original (K : CanonicalAnnulus Y) (id : Id) (same : K.w=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) (i j : Slot) :
    (lower id i j:ℝ)≤DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.originalTurn K) i j ∧
      DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.originalTurn K) i j≤(upper id i j:ℝ) := by
  let u := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.originalTurn K
  have edges := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.physical_edges K hc hu
  have main (a b : Slot) : u b-u a≤(direct a b:ℝ) := by
    let c := K.action
    have eq : DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc u a b=
        liftDiff A.turns (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first c.1 c.2 a b)) (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last c.1 c.2 a b)) := by
      rw [Bridge.Receiver.BridgeLeaf.Window.delta];exact DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.lift_arc _ _ _ _ _
    have span := lifted_step_bound A.arcs (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first c.1 c.2 a b))
      (finCongr hb.symm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last c.1 c.2 a b))
    rw [←eq,Bridge.Receiver.BridgeLeaf.Window.castStep,(by decide : ∀ f s a b,
      steps (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first f s a b) (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last f s a b)=steps a b) c.1 c.2 a b] at span
    unfold DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc at span
    unfold direct;push_cast;linarith only [span]
  have start : Bounds u initial := by
    intro a b
    simp only [initial,tab_get]
    split
    next near =>
      simp only [Rat.cast_min]
      exact le_min (main a b) (edges a b 1 (by simpa [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.legal] using near))
    next => exact main a b
  have edges' : ∀ a b c,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.legal (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id) a b c → u b-u a≤(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.price a b c:ℝ) := same ▸ edges
  have paid := fold_invariant (Bounds u) _ (insert_sound edges') (legs id) initial start
  have full : Bounds u (table id) := fold_invariant (Bounds u) relax relax_sound (List.finRange 17) _ paid
  simp only [lower,upper,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc,Rat.cast_add,Rat.cast_neg]
  constructor <;> linarith only [full i j,full j i]

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows
