module

public import DiskCovering.N29.Lower.B16.ShiftMoment
public import DiskCovering.N29.Lower.Classification.AnnularCrossedAffine
meta import DiskCovering.N29.Lower.B16.ShiftMoment
meta import DiskCovering.N29.Lower.Classification.AnnularCrossedAffine

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Index Measured original)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cycleNext positiveOwners switchPoint)
open Geometry.Basic (sqNorm vadd vsub)
open Geometry.Circle (mirror)
open Geometry.Rod (orient)
open scoped BigOperators Classical Fin.NatCast
noncomputable section

def carrier (p : Pose) (i : O) : Shell := (((ptr p (atFace (smallFace i) 2)).val-16:ℕ):Shell)
def position (p : Pose) (i : O) : ℕ := (oldAnchor p i).val-DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (rawWord p) (carrier p i).val
set_option maxHeartbeats 0 in
theorem carriers : ∀ (p : Pose) (i : O),
    ptr p (atFace (smallFace i) 2)=inner (carrier p i) ∧
    position p i<rawWord p (carrier p i) ∧
    ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt (rawWord p) (carrier p i).val+position p i:ℕ):O)=oldAnchor p i := by native_decide

def handPerm (a : O) (p : Pose) : O ≃ O where
  toFun i := a+oldAnchor p i
  invFun k := if p.reverse then cut p-(k-a)-1 else k-a+cut p
  left_inv i := by cases b : p.reverse <;> simp [oldAnchor,oldOwner,b]; abel
  right_inv k := by cases b : p.reverse <;> simp [oldAnchor,oldOwner,b]; abel

variable {n m : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {hb : (positiveOwners d).card=16} {Q : Finset (Fin n)} {v o : Fin m→Fin n}
structure Edges (A : Full D Q v o) (p : Pose) (z : Node→Point) where
  addr : O ≃ Index d
  hand : ∀ i,z (anchorN i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient p.reverse (switchPoint D.turns (addr i))
  third : ∀ i,z (apexN i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient p.reverse (d (A.third (addr i)))
  first : ∀ i,z (centerO i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient p.reverse (d (D.owner (if p.reverse then cycleNext (addr i) else addr i)))
  last : ∀ i,z (centerO (i+1))=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient p.reverse (d (D.owner (if p.reverse then addr i else cycleNext (addr i))))

theorem edges {v o : Shell→Fin n} (A : Full D Q v o) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (R : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.OnRing A W) {p : Pose} (hit : W.g=rawWord p)
    (Z : Placed p W.drawing.hand W.drawing.outer W.drawing.inner r) : Nonempty (Edges A p Z.z) := by
  let m := handPerm W.start p
  let e := m.trans (slot hb)
  have origin (i : O) : e i=slot hb (W.start+oldAnchor p i) := rfl
  have cutNext (i : O) : cycleNext (e i)=slot hb (W.start+(oldAnchor p i+1)) := by
    rw [origin]
    unfold slot
    rw [slot_next hb]
    congr 1
    abel
  have pair : ∀ (p : Pose) (i : O),ptr p (oSite i)=outer (oldOwner p i) ∧
      oldOwner p i=(if p.reverse then oldAnchor p i+1 else oldAnchor p i) ∧
      oldOwner p (i+1)=(if p.reverse then oldAnchor p i else oldAnchor p i+1) := by native_decide
  have owner (i : O) : Z.z (centerO i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient p.reverse (d (D.owner (slot hb (W.start+oldOwner p i)))) := by
    rw [centerO,Z.sites,(pair p i).1,out_eq,W.outer,ownerAt]
  refine ⟨⟨e,fun i => by rw [Z.anchors,W.anchor,origin],?_,?_,?_⟩⟩
  · intro i
    obtain ⟨bind,small,whereAt⟩ := carriers p i
    have pay := R (carrier p i) (position p i) (hit.symm ▸ small)
    have address : ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt W.g (carrier p i).val+position p i:ℕ):O)=oldAnchor p i := by
      rw [hit,whereAt]
    rw [address] at pay
    rw [apexN,Z.sites,bind,in_eq,origin,pay]
  · intro i
    rw [owner,(pair p i).2.1]
    cases p.reverse
    · simp only [Bool.false_eq_true,ite_false,origin]
    · simp only [ite_true,cutNext]
  · intro i
    rw [owner,(pair p i).2.2]
    cases p.reverse
    · simp only [Bool.false_eq_true,ite_false,cutNext]
    · simp only [ite_true,origin]

def Crossed (z : Node→Point) (r : ℝ) : Prop := ∀ i,
  DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine (z (anchorN i)) (z (apexN i)) (z (centerO i)) (z (centerO (i+1)))+
    (49/10)*sqDist (z (anchorN i)) (z (centerO i))≤(59/10)*r^2

theorem crossed {A : Full D Q v o} {p : Pose} {z : Node→Point} (E : Edges A p z)
    (Y : Measured A) (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (own : 3≤(positiveOwners d).card) :
    Crossed z r := by
  have mirror (b : Bool) (h t a c : Point) :
      DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b h) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b t) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b a) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient b c)=DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine h t a c := by
    cases b <;> dsimp [Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine,sqNorm,vsub,vadd]; ring
  have swap (h t a c : Point) : DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine h t c a=DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine h t a c := by
    dsimp [DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.affine,sqNorm,vsub,vadd];ring
  intro i
  have price := DiskCovering.N29.Lower.Classification.OwnerAnnulus.CrossedAffine.original M coarse own A Y (E.addr i)
  have eq := (Y.anchor (E.addr i)).2.1
  rw [E.hand,E.third,E.first,E.last,mirror,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient]
  cases b : p.reverse
  · simpa [b] using price
  · simp only [ite_true]
    rwa [swap,←eq]

end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
