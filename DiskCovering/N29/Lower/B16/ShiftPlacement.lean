module

public import DiskCovering.N29.Lower.B16.ShiftFrames
meta import DiskCovering.N29.Lower.B16.ShiftFrames

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
open Geometry.Radial (sqDist_swap)
open Geometry.Basic (cross dot vsub)
open Geometry.Rod (orient)
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (dist_orient)
open Leaf.Classification.SixteenLeaf.Trace.RunBook (shift ordering turnHand)
open scoped Classical BigOperators
noncomputable section
def place (a : O→Point) (s : Source→Point) (w : Fin 27→Point) (i : Node) :=
  if h : i.val<16 then a ⟨i.val,h⟩ else if k : i.val<47 then s ⟨i.val-16,by omega⟩ else w ⟨i.val-47,by omega⟩

def lhs (z : Node→Point) (h : Fin 2) (which : Bool) :=
  if which then vsub (z (siteN (zSite h))) (z (siteN (sSite (moving.get h+1))))
  else vsub (z (siteN (ySite h))) (z (siteN (oSite (after h))))
def rhs (z : Node→Point) (h : Fin 2) (which : Bool) :=
  if which then vsub (z (siteN (zSite h))) (z (siteN (sSite (moving.get h))))
  else vsub (z (siteN (ySite h))) (z (siteN (oSite (after h+1))))

structure Placed (p : Pose) (h : O→Point) (o : O→Point) (s : Shell→Point) (r : ℝ) where
  z : Node→Point
  angle : O→ℝ
  order : K9.Classification.SixteenNinePlain.Ordered (z ∘ anchorN) angle
  anchors : ∀ i,z (anchorN i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient p.reverse (h (oldAnchor p i))
  sites : ∀ i,z (siteN i)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient p.reverse (coord o s (ptr p i))
  rods : ∀ i,sqDist (z (leg.get i).1) (z (leg.get i).2)≤r^2
  zero : ∀ j a b,dot (lhs z j a) (rhs z j b)=0 ∧ cross (lhs z j a) (rhs z j b)=0

theorem realize (p : Pose) {g : Shell→ℕ} {r : ℝ} (R : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r) (hits : g=rawWord p) :
    Nonempty (Placed p R.hand R.outer R.inner r) := by
  let a := fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient p.reverse (R.hand (oldAnchor p j))
  let s := fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient p.reverse (coord R.outer R.inner (ptr p j))
  have yes (j : Fin 27) : (triple (face.get j)).image (ptr p)∈rawFaces g := hits.symm ▸ actual_faces p j
  have cost (j : Fin 27) := raw_paid R (yes j)
  choose w pay using cost
  let z := place a s (fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient p.reverse (w j))
  have A (i : O) : z (anchorN i)=a i := by simp [z,place,anchorN,i.isLt]
  have S (i : Source) : z (siteN i)=s i := by
    simp [z,place,siteN,show ¬16+i.val<16 by omega,show 16+i.val<47 by omega]
  have F (j : Fin 27) : z (faceN j)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient p.reverse (w j) := by
    simp [z,place,faceN,show ¬47+j.val<16 by omega,show ¬47+j.val<47 by omega]
  let off := if p.reverse then cut p else -(cut p)
  have eq (j : O) : off+turnHand p.reverse j=oldAnchor p j := by
    cases b : p.reverse <;> simp [off,oldAnchor,oldOwner,turnHand,b] <;> abel
  obtain ⟨ang,ord⟩ := ordering p.reverse _ _ (shift R.ordered off)
  have order : K9.Classification.SixteenNinePlain.Ordered (z ∘ anchorN) ang := by
    simpa only [Function.comp_def,A,a,eq] using ord
  have outer_slot : ∀ (p : Pose) (j : O),ptr p (oSite j)=outer (oldOwner p j) := by native_decide
  have steps : ∀ (p : Pose) (j : O),oldOwner p j=(if p.reverse then oldAnchor p j+1 else oldAnchor p j) ∧
    oldOwner p (j+1)=(if p.reverse then oldAnchor p j else oldAnchor p j+1) := by native_decide
  have legPay (i : Fin 113) : sqDist (z (leg.get i).1) (z (leg.get i).2)≤r^2 := by
    rw [original_legs]
    by_cases b : i.val<32
    · let j : O := ⟨i.val/2,by omega⟩
      simp only [rod,dite_eq_left b,A,S,a,s,outer_slot,out_eq,dist_orient]
      have cost := R.seam (oldAnchor p j)
      change sqDist (R.hand (oldAnchor p j)) (R.outer (oldOwner p (if i.val%2=0 then j else j+1)))≤r^2
      rw [sqDist_swap]
      by_cases even : i.val%2=0 <;> simp only [even,ite_true,ite_false,(steps p j).1,(steps p j).2] <;>
        cases rev : p.reverse <;> simp_all
    · simp only [rod,dite_eq_right b,F,S,s,dist_orient]
      apply pay
      apply Finset.mem_image_of_mem
      unfold vertex
      split_ifs <;> simp [triple]
  have zeros (j : Fin 2) (v t : Bool) : dot (lhs z j v) (rhs z j t)=0 ∧ cross (lhs z j v) (rhs z j t)=0 := by
    obtain ⟨yEq,zEq⟩ := interfaces p j
    cases b : p.flags j <;> simp only [b,Bool.false_eq_true,ite_false,ite_true] at yEq zEq
    · have zero : lhs z j v=(0,0) := by
        cases v <;> simp [lhs,S,s,yEq,zEq,vsub]
      simp [zero,dot,cross]
    · have zero : rhs z j t=(0,0) := by
        cases t <;> simp [rhs,S,s,yEq,zEq,vsub]
      simp [zero,dot,cross]
  exact ⟨⟨z,ang,order,A,S,legPay,zeros⟩⟩

def Tested {m : ℕ} [NeZero m] {g : Fin m→ℕ} {r : ℝ} (B : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r) : Prop :=
  ∀ h : m=11,
    let t := finCongr h.symm
    (∀ p : Pose,¬∀ j,g (t j)=rawWord p j) ∨ ∃ p : Pose,(∀ j,g (t j)=rawWord p j) ∧
      Nonempty (Placed p B.hand B.outer (fun j => B.inner (t j)) r)

theorem tested {m : ℕ} [NeZero m] {g : Fin m→ℕ} {r : ℝ} (B : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Drawn g r) : Tested B := by
  intro eq
  subst m
  by_cases hit : ∃ p : Pose,∀ j,g j=rawWord p j
  · obtain ⟨p,fit⟩ := hit
    exact Or.inr ⟨p,fit,realize p B (funext fit)⟩
  · exact Or.inl (fun p hp => hit ⟨p,hp⟩)

end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
