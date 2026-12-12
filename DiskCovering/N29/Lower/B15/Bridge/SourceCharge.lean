module

public import DiskCovering.N29.Lower.B15.Bridge.CensusAll

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch positiveOwners)
open Geometry.Basic (cross)
open Geometry.Circle (mirror)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore (Shell boundary)
open DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort (spin cost)
open DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior (Carriers area10 sign)

open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=15}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hk : P.size=10}

def outerArea (z : Slot→Point) := (∑ i,cross (z i) (z (i+1)))/2

private theorem outer_order (f : Bool) (s : Slot) (z : Slot→Point) :
    outerArea (fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (z (if f then s-i else s+i)))=outerArea z := by
  let next := fun i : Slot => if f then s-i-1 else s+i
  have bij : Function.Bijective next := (by decide : ∀ s : Slot,∀ f : Bool,Function.Bijective
    (fun i : Slot => if f then s-i-1 else s+i)) s f
  let e := Equiv.ofBijective next bij
  have each (i : Slot) : cross (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (z (if f then s-i else s+i)))
        (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (z (if f then s-(i+1) else s+(i+1))))=cross (z (e i)) (z (e i+1)) := by
    change _=cross (z (next i)) (z (next i+1))
    cases f
    · simp [next,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,add_assoc]
    · have a : s-(i+1)=s-i-1 := by abel
      have b : s-i-1+1=s-i := by abel
      simp only [next,ite_true,a,b,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,cross];ring
  unfold outerArea
  simp_rw [each]
  rw [Equiv.sum_comp e (fun i => cross (z i) (z (i+1)))]
  
private theorem physical_rim (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=15) :
    outerArea (fun j => d (DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb j))=DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D := by
  let o := DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb
  let ed := fun i : Slot => (o i,o (i+1))
  have inj : Function.Injective ed := fun i j eq => (rim15 D hb).1 (congrArg Prod.fst eq)
  rw [DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole,(rim15 D hb).2.2]
  change outerArea (fun j => d (o j))=∑ e∈Finset.univ.image ed,cross (d e.1) (d e.2)/2
  rw [Finset.sum_image inj.injOn]
  simp only [outerArea,Finset.sum_div,ed]

theorem original_outer_area (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=15) (s : Slot) (f : Bool) :
    outerArea (fun i=>Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb (if f then s-i else s+i))))=DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D := by
  exact (outer_order f s (fun j => d (DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb j))).trans (physical_rim D hb)

def Charges {w : Run→ℕ} (U : ChargePlacement w r) (D : PhysicalDiagram d mark r) :=
  (∀ h : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort.H,cost h (fun j => U.center (inner (shell j)))≤r^2) ∧
    outerArea (fun j => U.center (outer j))=DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D

theorem placed (Z : Carriers D Q hb P hk) {T : Frame} {Y : Realization D hb (rows T)}
    (p : Physical Z T Y) {g : Run→ℕ} (b f : Bool) (R : Ring D Z.x g) (U : ChargePlacement (sourceFor g f) r)
    (labelsEq : ∀ j,R.label j=Y.l (labels T g b j))
    (centersEq : U.center=(fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (R.label (oldSite g f j)))))
    (ports : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort.Charges D P hk) : Charges U D := by
  obtain ⟨a,sites⟩ := p.shellOrder
  let rev := Bool.xor b f
  have effect : ∀ (b f : Bool) (j : Shell),site b (site f (shell j))=shell (if Bool.xor b f then -j else j) := by decide +kernel
  have enter : ∀ j,slotCode (inner j)=.inl j := by decide +kernel
  have exitSlot : ∀ j,slotCode (outer j)=.inr j := by decide +kernel
  have sh (j : Shell) : U.center (inner (shell j))=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (boundary P hk (spin rev a j))) := by
    rw [centersEq];simp only [oldSite,enter,labelsEq,labels,effect]
    exact congrArg (fun x => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d x)) (sites _).1
  have co (j : Slot) : U.center (outer j)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb (owner T g (oldOwner g f j)))) := by
    rw [centersEq];simp only [oldSite,exitSlot,labelsEq,labels,Y.rim]
  constructor
  · intro h
    let q := fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (Bool.xor rev f) (d (boundary P hk j))
    have turn (x : Point) : Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f x=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient rev (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (Bool.xor rev f) x) := by
      cases f <;> cases b <;> simp [rev,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror]
    have eq : (fun j => U.center (inner (shell j)))=(fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient rev (q (spin rev a i))) := by
      funext j;rw [sh];exact turn _
    rw [eq,DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort.change_cost];exact ports h (Bool.xor rev f)
  · let s := owner T g (if f then pivot g else 0)
    have order (i : Slot) : owner T g (oldOwner g f i)=(if f then s-i else s+i) := by
      cases f <;> simp [s,owner,oldOwner]
      abel
    have eq : (fun i => U.center (outer i))=(fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb (if f then s-i else s+i)))) :=
      funext (fun i => by rw [co,order])
    rw [eq]
    exact original_outer_area D hb s f

/-- Geometry for the same selected bank row, without imposing an original-orientation
labeling on the reflected word. -/
def BoundPrice (Z : Carriers D Q hb P hk) := ∃ (i : Id) (g : Run→ℕ) (f : Bool) (R : Ring D Z.x g)
    (U : ChargePlacement (sourceFor g f) r),sourceFor g f=originalWord i ∧
  (price i=(-1) ∨ 0≤price i ∧ price i<208) ∧ Charges U D ∧
  U.anchor=(fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (R.hand (oldHand g f j))) ∧
  U.center=(fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (R.label (oldSite g f j))))

theorem bind (Z : Carriers D Q hb P hk) (sourced : Sourced Z) (ports : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgePort.Charges D P hk) :
    BoundPrice Z := by
  obtain ⟨T,Y,L,b,p,_,R,i,f,U,lab,_,eq,cls,anc,loc⟩ := sourced
  exact ⟨i,word T L,f,R,U,eq,cls,placed Z p b f R U lab loc ports,anc,loc⟩

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census
