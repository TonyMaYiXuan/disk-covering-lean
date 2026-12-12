module

public import DiskCovering.N29.Lower.B18.PortAffine
meta import DiskCovering.N29.Lower.B18.PortAffine

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports
open scoped BigOperators Classical
noncomputable section

theorem unrestricted_chord {n : ℕ} (o : Fin 9→Fin n) (w : Fin 9→Point)
    (hw : ∀ i,0<length (w i))
    (wind : (∑ i,turn w i)=2*Real.pi) (caps : ∀ i,|turn w i|≤(capAt o i:ℝ)) :
    ∀ p : Fin 36, sqDist (DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.anchor (w (portData.get p).1)) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.anchor (w (portData.get p).2)) =
      2*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)^2*(1-Real.cos ((∑ i∈mask p,(capAt o i:ℝ))-deficit o*share p (coordinate o w))) := by
  let x := coordinate o w
  intro p
  let i := (portData.get p).1
  let j := (portData.get p).2
  let k := steps p
  have ordering := (affine_tests.2.2 p).2
  change i<j at ordering
  have hi : i.val+k=j.val := by dsimp [i,j,k,steps] at *; omega
  have finish : slot i k=j := by apply Fin.ext; dsimp only [slot]; rw [hi,Nat.mod_eq_of_lt j.isLt]
  have image : (Finset.range k).image (slot i)=mask p := by
    exact (show ∀ p : Fin 36,(Finset.range (steps p)).image (slot (portData.get p).1)=mask p by native_decide) p
  have distinctSlots : Set.InjOn (slot i) (↑(Finset.range k) : Set ℕ) := by
    intro a ha b hb eqn
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have ea := congrArg Fin.val eqn
    change (i.val+a)%9=(i.val+b)%9 at ea
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at ea
    omega
  have acc : (∑ a∈Finset.range k,x (slot i a))=share p x := by
    rw [share,←image,Finset.sum_image distinctSlots]
  have chord := port_chord o w hw wind caps i k
  rw [finish] at chord
  have ceilings : (∑ a∈Finset.range k,(capAt o (slot i a):ℝ))=∑ i∈mask p,(capAt o i:ℝ) := by
    rw [←image,Finset.sum_image distinctSlots]
  rw [ceilings] at chord
  change sqDist _ _=2*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)^2*(1-Real.cos ((∑ a∈mask p,(capAt o a:ℝ))-deficit o*∑ a∈Finset.range k,x (slot i a))) at chord
  rw [acc] at chord
  exact chord

theorem actual_chord {n : ℕ} (o : Fin 9→Fin n) (w : Fin 9→Point)
    (distinct : ∀ i,o i≠o (finRotate 9 i)) (hw : ∀ i,0<length (w i))
    (wind : (∑ i,turn w i)=2*Real.pi) (caps : ∀ i,|turn w i|≤(capAt o i:ℝ)) :
    ∀ p : Fin 36, sqDist (DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.anchor (w (portData.get p).1)) (DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.anchor (w (portData.get p).2)) =
      2*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)^2*(1-Real.cos ((ceilingAngle p:ℝ)-surplus*share p (coordinate o w))) := by
  have cap (i) : capAt o i=gapCap := by
    unfold capAt
    rw [decide_eq_false (distinct i)]
    rfl
  have d : deficit o=surplus := by simp [deficit,capSum,cap,surplus,nsmul_eq_mul]
  intro p
  have count : (mask p).card=steps p := (show ∀ p : Fin 36,(mask p).card=steps p by native_decide) p
  simpa only [cap,d,Finset.sum_const,nsmul_eq_mul,count,ceilingAngle,Rat.cast_mul,Rat.cast_natCast] using
    unrestricted_chord o w hw wind caps p

theorem actual_angular_lower {n : ℕ} (o : Fin 9→Fin n) (w : Fin 9→Point)
    (distinct : ∀ i,o i≠o (finRotate 9 i)) (hw : ∀ i,0<length (w i))
    (wind : (∑ i,turn w i)=2*Real.pi) (caps : ∀ i,|turn w i|≤(capAt o i:ℝ)) :
    1458/1000 ≤ response w := by
  obtain ⟨_,pos,one,_⟩ := simplex o w wind caps
  apply (angular_lower (coordinate o w) pos one).trans_eq
  apply Finset.sum_congr rfl
  intro p _
  rw [actual_chord o w distinct hw wind caps p]
  simp only [amp,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
  ring
end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
