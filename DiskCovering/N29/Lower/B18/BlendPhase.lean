module

public import DiskCovering.N29.Lower.B18.BlendGeometry
meta import DiskCovering.N29.Lower.B18.BlendGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open scoped BigOperators Classical
noncomputable section

theorem arrival (p : Fin 36) : slot (portData.get p).1 (steps p)=(portData.get p).2 :=
  (show ∀ p : Fin 36,slot (portData.get p).1 (steps p)=(portData.get p).2 by native_decide) p

theorem segment (p : Fin 36) (f : Fin 9→ℝ) :
    (∑ h∈Finset.range (steps p),f (slot (portData.get p).1 h))=share p f := by
  let i := (portData.get p).1
  let j := (portData.get p).2
  let k := steps p
  have ordering := (affine_tests.2.2 p).2
  change i<j at ordering
  have endn : i.val+k=j.val := by dsimp [i,j,k,steps] at *; omega
  have image : (Finset.range k).image (slot i)=mask p :=
    (show ∀ t : Fin 36,(Finset.range (steps t)).image (slot (portData.get t).1)=mask t by native_decide) p
  have inj : Set.InjOn (slot i) (↑(Finset.range k) : Set ℕ) := by
    intro a ha b hb e
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have ea := congrArg Fin.val e
    change (i.val+a)%9=(i.val+b)%9 at ea
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at ea
    omega
  rw [share,←image,Finset.sum_image inj]

theorem phaseSum {n : ℕ} (o : Fin 9→Fin n) (w : Fin 9→Point)
    (nr : ∀ i,o i≠o (finRotate 9 i)) (wind : (∑ i,turn w i)=2*Real.pi)
    (caps : ∀ i,|turn w i|≤(capAt o i:ℝ)) (p : Fin 36) :
    turnSum w (portData.get p).1 (steps p)=(ceilingAngle p:ℝ)-surplus*share p (coordinate o w) := by
  have uniform (i) : capAt o i=gapCap := by
    unfold capAt
    rw [decide_eq_false (nr i)]
    rfl
  have d : deficit o=surplus := by simp [deficit,capSum,uniform,surplus,nsmul_eq_mul]
  have term := (simplex o w wind caps).2.2.2
  unfold turnSum
  simp_rw [term,uniform,d]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,segment]
  simp [ceilingAngle,nsmul_eq_mul]

theorem displaced_chord {n : ℕ} (o : Fin 9→Fin n) (w : Fin 9→Point)
    (a b : Fin 9→ℝ) (nr : ∀ i,o i≠o (finRotate 9 i)) (hw : ∀ i,0<length (w i))
    (wind : (∑ i,turn w i)=2*Real.pi) (caps : ∀ i,|turn w i|≤(capAt o i:ℝ)) (p : Fin 36) :
    let i := (portData.get p).1
    let j := (portData.get p).2
    let θ := (ceilingAngle p:ℝ)-surplus*share p (coordinate o w)
    sqDist (displaced (a i) (b i) (w i)) (displaced (a j) (b j) (w j))=
      (a i)^2+(b i)^2+(a j)^2+(b j)^2-2*(a i*a j+b i*b j)*Real.cos θ+
        2*(a i*b j-b i*a j)*Real.sin θ := by
  intro i j θ
  have endrep := DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.lifted w hw i (steps p)
  change w (slot (portData.get p).1 (steps p))=_ at endrep
  rw [arrival] at endrep
  rw [displaced_polar (hw i) (Geometry.CentralPatch.DiskRayCone.phase_rep _ (hw i)),
    displaced_polar (hw j) endrep,frame_chord]
  simp only [i,θ,phaseSum o w nr wind caps]

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend
