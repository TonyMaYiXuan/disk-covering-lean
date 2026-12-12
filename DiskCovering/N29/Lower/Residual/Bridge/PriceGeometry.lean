module

public import DiskCovering.N29.Lower.Residual.Bridge.MatchedWord
public import DiskCovering.N29.Lower.Residual.EnergyOrdering

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow
open scoped BigOperators Classical Fin.NatCast
noncomputable section

def flipRun (j : Run) := 2-j
def reflected (g : Run→ℕ) := g∘flipRun
def pivot (g : Run→ℕ) : Slot := ((g 0+g 1+g 2:ℕ):Slot)
def oldOwner (g : Run→ℕ) (f : Bool) (i : Slot) := if f then pivot g-i else i
def oldHand (g : Run→ℕ) (f : Bool) (i : Slot) := if f then pivot g-i-1 else i
def oldSite (g : Run→ℕ) (f : Bool) (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) :=
  match slotCode i with
  | .inl j => DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (site f j)
  | .inr j => DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (oldOwner g f j)
def sourceFor (g : Run→ℕ) (f : Bool) := if f then reflected g else g
def «matches» (g : Run→ℕ) (f : Bool) := decide (∀ a∈centers (sourceFor g f),a.image (oldSite g f)∈centers g)

/-- Check only the faces in the source ring. -/
def matchesBounded (g : Run → ℕ) (f : Bool) : Bool :=
  let target := centers g
  @decide (∀ a ∈ centers (sourceFor g f), a.image (oldSite g f) ∈ target)
    Finset.decidableDforallFinset

@[csimp] theorem matches_eq_bounded : «matches» = matchesBounded := by
  funext g f
  unfold «matches» matchesBounded
  exact congrArg (fun d => @decide _ d) (Subsingleton.elim _ _)


structure ChargePlacement (g : Run→ℕ) (r : ℝ) where
  anchor : Slot→Point
  center : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site→Point
  angle : Slot→ℝ
  order : OrderedAnchors anchor angle
  seam : ∀ i,sqDist (center (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i)) (anchor i)≤r^2 ∧
    sqDist (center (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (i+1))) (anchor i)≤r^2
  face : ∀ t∈centers g,∃ w,∀ j∈t,sqDist (center j) w≤r^2

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

private theorem shift {q : Slot→Point} {g : Slot→ℝ} (H : OrderedAnchors q g) (s : Slot) :
    OrderedAnchors (fun i => q (s+i)) (fun i => g (s+i)) := by
  refine ⟨fun i => H.unit_length _,fun i => H.nonnegative _,fun i => H.capped _,?_,?_⟩
  · exact (Equiv.sum_comp (Equiv.addLeft s) g).trans H.degree_one
  · intro i;simpa only [(by decide : ∀ s i : Slot,next (s+i)=s+next i)] using H.transport (s+i)

theorem source_geometry {x : Fin n} {g : Run→ℕ} (R : Physical D x g) (f : Bool) (ok : «matches» g f=true) :
    ∃ U : ChargePlacement (sourceFor g f) r,
      U.anchor=(fun i => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (R.hand (oldHand g f i))) ∧
      U.center=(fun i => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (R.label (oldSite g f i)))) := by
  let k := if f then pivot g else (0:Slot)
  let q := fun i => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (R.hand (oldHand g f i))
  let c := fun i => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (R.label (oldSite g f i)))
  obtain ⟨G,order⟩ := ordering f _ _ (shift R.ordered k)
  have right (j:Slot) : k+DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.hand f j=oldHand g f j := by
    cases f <;> simp [k,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.hand,oldHand]; abel
  have converted : OrderedAnchors q G := by simpa only [right,q] using order
  refine ⟨⟨q,c,G,converted,?_,?_⟩,rfl,rfl⟩
  · intro i
    have key : ∀ i,slotCode (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i)=.inr i := by decide
    have eq : oldOwner g f i=(if f then oldHand g f i+1 else oldHand g f i) ∧
        oldOwner g f (i+1)=(if f then oldHand g f i else oldHand g f i+1) := by
      cases f <;> simp [oldOwner,oldHand]; abel
    have cost := R.seam (oldHand g f i)
    simp only [c,q,oldSite,key,dist_orient,eq.1,eq.2]
    cases f <;> simp_all
  · intro t h
    have row := (of_decide_eq_true ok) t h
    obtain ⟨w,_,rods,_⟩ := R.rods _ row
    exact ⟨DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f w,fun j hj => by
      dsimp only [c];rw [dist_orient]
      exact rods _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hj))⟩

theorem charge_placement {x : Fin n} {g : Run→ℕ} (R : Physical D x g) (f : Bool) (ok : «matches» g f=true) :
    Nonempty (ChargePlacement (sourceFor g f) r) := by
  obtain ⟨U,_,_⟩ := source_geometry R f ok
  exact ⟨U⟩

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook
