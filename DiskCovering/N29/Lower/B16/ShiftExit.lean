module

public import DiskCovering.N29.Lower.B16.ShiftGram

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full)
open scoped Classical
noncomputable section
variable {n m : ℕ} [NeZero m] {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {hb : (positiveOwners d).card=16} {Q : Finset (Fin n)} {v o : Fin m→Fin n}

/-- On the first shared source the four interface choices and every physical
orientation of its eleven-shell boundary have now been excluded. -/
def Misses (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) := ∀ h : m=11,
  ∀ p : Pose,¬∀ j,W.g ((finCongr h.symm) j)=rawWord p j

theorem original {A : Full D Q v o} {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} (src : Payable A W)
    (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : Misses W := by
  intro h
  rcases src h with miss|⟨p,_,Z,_,X⟩
  · exact miss
  · exact (Price.excluded Z X hr hu).elim
end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift
