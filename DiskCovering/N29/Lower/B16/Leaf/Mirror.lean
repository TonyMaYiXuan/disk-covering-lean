module

public import DiskCovering.N29.Lower.B16.Leaf.Original
public import DiskCovering.N29.Lower.Residual.EnergyOrdering

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (sqNorm)
open Geometry.Rod (orient)
open Residual.Receiver (mirror)
open Residual.Receiver00 (rotate)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut (Slot)
open DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window (inner outer)
open K9.Classification.SixteenNinePlain (Ordered)
open scoped Classical BigOperators Fin.NatCast
noncomputable section
def next16 (i : Slot) := i+1
def turnHand (flip : Bool) (i : Slot) : Slot := if flip then -i-1 else i
def flipRun (j : Run) := 2-j
def reflected (g : Run→ℕ) := g∘flipRun
def pivot (g : Run→ℕ) : Slot := ((g 0+g 1+g 2:ℕ):Slot)
def oldOwner (g : Run→ℕ) (f : Bool) (i : Slot) := if f then pivot g-i else i
def oldHand (g : Run→ℕ) (f : Bool) (i : Slot) := if f then pivot g-i-1 else i
def oldSite (g : Run→ℕ) (f : Bool) (i : Site) :=
  match slotCode i with
  | .inl j => inner (site f j)
  | .inr j => outer (oldOwner g f j)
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
  center : Site→Point
  angle : Slot→ℝ
  order : Ordered anchor angle
  seam : ∀ i,sqDist (center (outer i)) (anchor i)≤r^2 ∧
    sqDist (center (outer (i+1))) (anchor i)≤r^2
  face : ∀ t∈centers g,∃ w,∀ j∈t,sqDist (center j) w≤r^2

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

private theorem reflected_step (p : Point) (u : ℝ) : Geometry.Circle.mirror p=rotate u (Geometry.Circle.mirror (rotate u p)) := by
  have h := Real.sin_sq_add_cos_sq u
  have hx := congrArg (fun a : ℝ => a*p.1) h
  have hy := congrArg (fun a : ℝ => a*p.2) h
  ext <;> dsimp [Geometry.Circle.mirror,rotate] <;> nlinarith only [hx,hy]

theorem ordering (f : Bool) (q : Slot→Point) (g : Slot→ℝ) (h : Ordered q g) :
    ∃ G : Slot→ℝ,Ordered (fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (q (turnHand f i))) G := by
  cases f with
  | false => exact ⟨g,h⟩
  | true =>
    let t := fun i : Slot => turnHand true (next16 i)
    have bij : Function.Bijective t := by decide
    let e := Equiv.ofBijective t bij
    refine ⟨g ∘ t,fun i => ?_,fun i => h.nonnegative _,fun i => h.capped _,
      (Equiv.sum_comp e g).trans h.degree_one,fun i => ?_⟩
    · simpa [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,Geometry.Circle.mirror,sqNorm] using h.unit_length (turnHand true i)
    · have eq := (by decide : ∀ k,next16 (turnHand true (next16 k))=turnHand true k) i
      have step := h.transport (t i)
      change q (next16 (turnHand true (next16 i)))=_ at step
      rw [eq] at step
      change Geometry.Circle.mirror (q (t i))=rotate (g (t i)) (Geometry.Circle.mirror (q (turnHand true i)))
      rw [step]
      exact reflected_step _ _
theorem shift {q : Slot→Point} {g : Slot→ℝ} (H : Ordered q g) (s : Slot) :
    Ordered (fun i => q (s+i)) (fun i => g (s+i)) := by
  refine ⟨fun i => H.unit_length _,fun i => H.nonnegative _,fun i => H.capped _,?_,?_⟩
  · exact (Equiv.sum_comp (Equiv.addLeft s) g).trans H.degree_one
  · intro i
    change q (s+(i+1))=rotate (g (s+i)) (q (s+i))
    rw [←add_assoc]
    exact H.transport (s+i)

theorem source_geometry {x : Fin n} {g : Run→ℕ} (R : Physical D x g) (f : Bool) (ok : «matches» g f=true) :
    ∃ U : ChargePlacement (sourceFor g f) r,
      U.anchor=(fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (R.hand (oldHand g f i))) ∧
      U.center=(fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (R.label (oldSite g f i)))) := by
  let k := if f then pivot g else (0:Slot)
  let q := fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (R.hand (oldHand g f i))
  let c := fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (R.label (oldSite g f i)))
  obtain ⟨G,order⟩ := ordering f _ _ (shift R.ordered k)
  have right (j:Slot) : k+turnHand f j=oldHand g f j := by
    cases f <;> simp [k,turnHand,oldHand]
    abel
  have converted : Ordered q G := by simpa only [right,q] using order
  refine ⟨⟨q,c,G,converted,?_,?_⟩,rfl,rfl⟩
  · intro i
    have key : ∀ i,slotCode (outer i)=.inr i := by decide
    have eq : oldOwner g f i=(if f then oldHand g f i+1 else oldHand g f i) ∧
        oldOwner g f (i+1)=(if f then oldHand g f i else oldHand g f i+1) := by
      cases f <;> simp [oldOwner,oldHand]
      abel
    have cost := R.seam (oldHand g f i)
    simp only [c,q,oldSite,key,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient,eq.1,eq.2]
    cases f <;> simp_all
  · intro t h
    unfold «matches» at ok
    have row := (of_decide_eq_true ok) t h
    obtain ⟨w,_,rods,_⟩ := R.rods _ row
    exact ⟨Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f w,fun j hj => by
      dsimp only [c];rw [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient]
      exact rods _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hj))⟩

theorem charge_placement {x : Fin n} {g : Run→ℕ} (R : Physical D x g) (f : Bool) (ok : «matches» g f=true) :
    Nonempty (ChargePlacement (sourceFor g f) r) := by
  obtain ⟨U,_,_⟩ := source_geometry R f ok
  exact ⟨U⟩

end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook
