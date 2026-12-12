module

public import DiskCovering.N29.Lower.B16.NetFloor
public import DiskCovering.N29.Lower.B16.ShiftShellArea

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured original)
open scoped BigOperators Classical
noncomputable section
structure Paid (z : Node→Point) (r : ℝ) : Prop where
  radial : Radii z
  moment : OwnerMoment z
  sides : Crossed z r
  whole : outerArea z≤40*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2
  remaining : net z≤24*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2
  floor : (DiskCovering.N29.Lower.B16.Classification.SixteenNet.target:ℝ)*(Root.cap:ℝ)^2≤net z
  innerLo : 0≤shellMass z
  innerHi : shellMass z≤13*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2
variable {n m : ℕ} [NeZero m] {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {hb : (positiveOwners d).card=16} {Q : Finset (Fin n)} {v o : Fin m→Fin n}

def Payable (A : Full D Q v o) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) : Prop :=
  ∀ h : m=11,
    let t := finCongr h.symm
    (∀ p : Pose,¬∀ j,W.g (t j)=rawWord p j) ∨ ∃ p : Pose,(∀ j,W.g (t j)=rawWord p j) ∧
      ∃ Z : Placed p W.drawing.hand W.drawing.outer (fun j => W.drawing.inner (t j)) r,
        Nonempty (Edges A p Z.z) ∧ Paid Z.z r

theorem payable (A : Full D Q v o) (Y : Measured A) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (R : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.OnRing A W)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (hu : r≤(Root.cap:ℝ))
    (count : m=11 → (onBlock D.labels.1 Q).card≤13)
    (stokes : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) : Payable A W := by
  intro h
  subst m
  rcases bound W M hu rfl with miss|⟨p,fit,Z,rad,mom⟩
  · exact Or.inl miss
  · obtain ⟨E⟩ := edges A W R (funext fit) Z
    obtain ⟨upper,rest⟩ := outer_caps E Y M hb
    have floor := (DiskCovering.N29.Lower.B16.Classification.SixteenNet.original A Y M hu hb).trans_eq (net_id E).symm
    have numeric : (137/5)*(Root.cap:ℝ)^2≤net Z.z := by
      simpa only [DiskCovering.N29.Lower.B16.Classification.SixteenNet.target,Rat.cast_div,Rat.cast_ofNat] using floor
    exact Or.inr ⟨p,fit,Z,⟨E⟩,rad,mom,crossed E Y M coarse (by omega),upper,rest,floor,
      shell_nonneg Z M.covering.1 hu numeric,shell_cap W Z M (count rfl) stokes⟩
end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
