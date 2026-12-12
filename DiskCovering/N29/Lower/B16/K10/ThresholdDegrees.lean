module

public import DiskCovering.N29.Lower.B16.K10.Threshold
public import DiskCovering.N29.Lower.B16.RingLowShape

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (LowShape)
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell → Fin n} {hb : (positiveOwners d).card=16}

theorem loss_excluded (M : CappedMinimum 29 n r d) (count : (onBlock D.labels.1 Q).card ≤ 14)
    (identity : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) {p : ℚ}
    (paid : (p:ℝ)*r^2 < |poly (d ∘ v)|) {loss : ℝ}
    (cut : 14*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-loss ≤ (p:ℝ)) :
    ¬DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Four.Loss D (onBlock D.labels.1 Q) loss := by
  rintro lossActual
  obtain ⟨T,positive⟩ := D.incidences.recurs.original_orientation M
  have cash := lossActual T positive
  rw [physical_area T positive (identity T)] at paid
  have size : ((onBlock D.labels.1 Q).card:ℝ) ≤ 14 := by exact_mod_cast count
  have price := mul_le_mul_of_nonneg_right size (by norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap] : 0≤(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ))
  have upper : ((onBlock D.labels.1 Q).card:ℝ)*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-loss ≤ (p:ℝ) := by linarith only [price,cut]
  exact paid.not_ge (cash.trans (mul_le_mul_of_nonneg_right upper (sq_nonneg r)))

theorem high_of_threshold (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (M : CappedMinimum 29 n r d)
    (count : (onBlock D.labels.1 Q).card ≤ 14) (identity : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (low : LowShape D Q W) {p : ℚ} (paid : (p:ℝ)*r^2 < |poly (d ∘ v)|)
    (price : 14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-27/100 ≤ p) :
    ∀ x∈B15.Classification.FifteenOuter.deep D Q,6≤(neighbors D.labels.1 x).card := by
  have bound := (Rat.cast_le (K:=ℝ)).2 price
  push_cast at bound
  rcases low.2 with ⟨x,hx,deg,loss,_⟩ | ⟨x,hx,deg,_,loss⟩ | ⟨h,_⟩
  · exact (loss_excluded M count identity paid (by linarith only [bound] : 14*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-133/100 ≤ (p:ℝ)) loss).elim
  · exact (loss_excluded M count identity paid bound loss).elim
  · exact h

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
