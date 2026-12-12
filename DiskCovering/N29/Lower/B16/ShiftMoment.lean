module

public import DiskCovering.N29.Lower.B16.OwnerMoment
public import DiskCovering.N29.Lower.B16.ShiftRadii
meta import DiskCovering.N29.Lower.B16.OwnerMoment
meta import DiskCovering.N29.Lower.B16.ShiftRadii

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Circle (mirror)
open Geometry.Basic (sqNorm)
open Geometry.Rod (orient)
open scoped BigOperators Classical
noncomputable section
def OwnerMoment (z : Node→Point) : Prop := 248/(DiskCovering.N29.Lower.B16.Classification.SixteenMoment.q:ℝ)^2≤∑ i,sqNorm (z (centerO i))

def clockwise (a : O) (p : Pose) : O ≃ O where
  toFun i := a+oldOwner p i
  invFun k := if p.reverse then cut p-(k-a) else k-a+cut p
  left_inv i := by cases b : p.reverse <;> simp [oldOwner,b]
  right_inv k := by cases b : p.reverse <;> simp [oldOwner,b]

theorem original_moment {n m : ℕ} [NeZero m] {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=16} {v o : Fin m→Fin n}
    (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) {p : Pose} {j' : Shell→Fin m} (Z : Placed p W.drawing.hand W.drawing.outer
      (fun j => W.drawing.inner (j' j)) r)
    (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) : OwnerMoment Z.z := by
  let e := clockwise W.start p
  have f (i : O) : sqNorm (Z.z (centerO i))=sqNorm (d (ownerAt D hb (e i))) := by
    have address : ∀ (t : Pose) (i : O),ptr t (oSite i)=outer (oldOwner t i) := by native_decide
    rw [centerO,Z.sites,address,out_eq,W.outer]
    cases b : p.reverse <;> simp [e,clockwise,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Residual.Receiver.mirror,sqNorm]
  have sum : (∑ i,sqNorm (Z.z (centerO i)))=∑ k∈positiveOwners d,sqNorm (d k) := by
    simp_rw [f];rw [e.sum_comp (fun k => sqNorm (d (ownerAt D hb k))),←(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1,
      Finset.sum_image ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.injOn)]
  unfold OwnerMoment
  rw [sum]
  exact DiskCovering.N29.Lower.B16.Classification.SixteenMoment.actual M hu hb

def Bound {n m : ℕ} [NeZero m] {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=16} {v o : Fin m→Fin n}
    (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) : Prop :=
  ∀ h : m=11,
    let t := finCongr h.symm
    (∀ p : Pose,¬∀ j,W.g (t j)=rawWord p j) ∨ ∃ p : Pose,(∀ j,W.g (t j)=rawWord p j) ∧
      ∃ Z : Placed p W.drawing.hand W.drawing.outer (fun j => W.drawing.inner (t j)) r,Radii Z.z ∧ OwnerMoment Z.z

theorem bound {n m : ℕ} [NeZero m] {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=16} {v o : Fin m→Fin n}
    (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) : Bound W := by
  intro h
  rcases priced W.drawing M.covering.1 hu h with miss|⟨p,fit,Z,rad⟩
  · exact Or.inl miss
  · exact Or.inr ⟨p,fit,Z,rad,original_moment W Z M hu⟩
end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
