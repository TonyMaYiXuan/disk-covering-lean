module

public import DiskCovering.N29.Lower.B17.K10.DeepRimData
meta import DiskCovering.N29.Lower.B17.K10.DeepRimData
public import DiskCovering.N29.Lower.B17.ThreeEarsExit
public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
meta import DiskCovering.N29.Lower.B17.ThreeEarsExit

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim
open Exact.Interval

theorem roots : ∀ e : Fin 3, chords (rate.get e) (ordinary.get e) false ⟨0,1⟩ (ordSteps.get e)=true ∧
    (e≠0 → chords (rate.get e) (jump.get e) true ⟨0,1⟩ (jumpSteps.get e)=true) := by native_decide
theorem margins : ∀ e : Fin 3,0<rate.get e ∧
    target.get e<2*(rate.get e)*(31415/10000)-(17-2*(e.val:ℚ))*(ordinary.get e)-(e.val:ℚ)*jump.get e := by native_decide

theorem tariff (e : Fin 3) {j : Bool} {h m x A : ℝ} (seen : j=true → e≠0) (E : Edge j h m x A) :
    (rate.get e:ℝ)*Real.arctan x-(m^2-h^2)*x/2+A<(if j then jump.get e else ordinary.get e : ℚ) := by
  have hit : Contains ⟨0,1⟩ h := by simpa [Contains] using And.intro E.h0 E.h1
  cases j with
  | false => exact chords_sound E hit _ (roots e).1
  | true => exact chords_sound E hit _ ((roots e).2 (seen rfl))

end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim
open Geometry.Basic (cross dot length length_nonneg length_sq length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot Energy.SupportCapacity.SupportCapacityGeometry Geometry.Basic.VectorAngle DiskCovering.N29.Lower.Classification.OriginalArea
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open scoped BigOperators Classical
noncomputable section

theorem side_area {θ A R h : ℝ} (r0 : 0≤R) (r1 : R≤1) (ang : θ∈Set.Icc 0 Real.pi)
    (half : h=R*Real.sin θ) (pay : A≤R^2*(Real.sin (2*θ)/2+Real.sin θ)) :
    0≤h ∧ h≤1 ∧ A≤h*(1+Real.sqrt (1-h^2)) := by
  let v:=R*Real.cos θ
  have hp : 0≤h := by rw [half];exact mul_nonneg r0 (Real.sin_nonneg_of_nonneg_of_le_pi ang.1 ang.2)
  have hu : h≤1 := by rw [half];exact (mul_le_mul_of_nonneg_left (Real.sin_le_one _) r0).trans (by simpa using r1)
  have sq : h^2+v^2≤1 := by
    dsimp [v];rw [half,mul_pow,mul_pow,←mul_add,Real.sin_sq_add_cos_sq,mul_one]
    simpa using pow_le_pow_left₀ r0 r1 2
  have cap : v≤Real.sqrt (1-h^2) := (Real.le_sqrt_of_sq_le (by linarith only [sq]))
  have ar : A≤h*(R+v) := by rw [Real.sin_two_mul] at pay;rw [half];dsimp [v];nlinarith only [pay]
  exact ⟨hp,hu,ar.trans (mul_le_mul_of_nonneg_left (add_le_add r1 cap) hp)⟩

theorem lens_data (a b : Point) (j : Bool)
    (ar : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)-1≤length a)
    (br : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)-1≤length b)
    (common : j=false → ∃ w,length w=(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) ∧ sqDist w a≤1 ∧ sqDist w b≤1)
    (h1 : edgeLength a b/2≤1) :
    let h:=edgeLength a b/2;let m:=length (edgeMidpoint a b)
    h<m ∧ (if j then ((DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)-1)^2≤m^2+h^2 else (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)≤m+Real.sqrt (1-h^2)) := by
  let h:=edgeLength a b/2
  let m:=length (edgeMidpoint a b)
  have q0 : 0≤(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)-1 := by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]
  have far : ((DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)-1)^2≤m^2+h^2 := by
    have geom : length a^2+length b^2=2*(m^2+h^2) := midpoint_parallelogram a b
    linarith only [geom,pow_le_pow_left₀ q0 ar 2,pow_le_pow_left₀ q0 br 2]
  have h0 : 0≤h := div_nonneg (length_nonneg _) (by norm_num)
  have sharp : h<m := by
    have m0 : 0≤m := length_nonneg _
    by_contra! order
    nlinarith only [far,pow_le_pow_left₀ h0 h1 2,pow_le_pow_left₀ m0 order 2,show (9:ℝ)<((DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)-1)^2 by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]]
  refine ⟨sharp,?_⟩
  cases j with
  | true => exact far
  | false =>
    obtain ⟨w,wr,wa,wb⟩:=common rfl
    have l:=midpoint_lens_square (p:=a) (q:=b) (r:=1) (w:=w) (by simpa using wa) (by simpa using wb)
    have rd : length (vsub w (edgeMidpoint a b))≤Real.sqrt (1-h^2) := by
      apply Real.le_sqrt_of_sq_le
      rw [length_sq]
      rw [one_pow] at l
      change sqDist w (edgeMidpoint a b)+h^2≤1 at l
      change sqDist w (edgeMidpoint a b)≤1-h^2
      linarith only [l]
    have tri:=length_vsub_triangle w (edgeMidpoint a b) (0,0)
    rw [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero,wr] at tri
    change (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)≤length (vsub w (edgeMidpoint a b))+m at tri
    change (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)≤m+Real.sqrt (1-h^2)
    exact tri.trans (by linarith only [rd])

theorem exact_coordinates (j : Bool) (a b : Point) (A : ℝ)
    (radi : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)-1≤length a ∧ (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)-1≤length b)
    (common : j=false → ∃ w,length w=(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) ∧ sqDist w a≤1 ∧ sqDist w b≤1)
    (cr : 0≤cross a b) (h0 : 0≤edgeLength a b/2) (h1 : edgeLength a b/2≤1)
    (pay : A≤(edgeLength a b/2)*(1+Real.sqrt (1-(edgeLength a b/2)^2))) :
    let h:=edgeLength a b/2
    ∃ m x,Edge j h m x A ∧ Real.arctan x=angle a b ∧ (m^2-h^2)*x=cross a b := by
  let h:=edgeLength a b/2;let m:=length (edgeMidpoint a b);let x:=cross a b/dot a b
  obtain ⟨far,src⟩:=lens_data a b j radi.1 radi.2 common h1
  have dotId : dot a b=m^2-h^2 := midpoint_dot a b
  change h<m at far
  change 0≤h at h0
  have dp : 0<dot a b := by
    rw [dotId]
    nlinarith only [mul_pos (sub_pos.mpr far) (show 0<m+h by linarith only [far,h0])]
  have eq : (m^2-h^2)*x=cross a b := by rw [←dotId];dsimp [x];field_simp [dp.ne']
  let mid:=edgeMidpoint a b
  let e:=vsub b a
  have lens : cross mid e=cross a b := by dsimp [mid,e,edgeMidpoint,vsub,cross];ring
  have c:=Geometry.Basic.SignedAngle.cross_value mid e
  have bound:=mul_le_mul_of_nonneg_left (Real.sin_le_one (Geometry.Basic.SignedAngle.value mid e)) (mul_nonneg (length_nonneg mid) (length_nonneg e))
  rw [←c,lens,mul_one] at bound
  have len : length e=2*h := by rw [show length e=edgeLength a b from length_vsub_swap b a];dsimp [h];ring
  have fee : cross a b≤2*h*m := by rw [len] at bound;dsimp [mid,m] at *;linarith only [bound]
  have ap : 0<length a := by linarith only [radi.1,show (2:ℝ)<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)-1 by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]]
  have bp : 0<length b := by linarith only [radi.2,show (2:ℝ)<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)-1 by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]]
  have limit : angle a b<Real.pi/2 := Real.arccos_lt_pi_div_two.mpr (div_pos dp (mul_pos ap bp))
  have tc : Real.tan (angle a b)=x := by
    dsimp [x];rw [Real.tan_eq_sin_div_cos,cross_eq_of_nonneg cr,gram a b]
    exact (mul_div_mul_left _ _ (mul_ne_zero ap.ne' bp.ne')).symm
  refine ⟨m,x,⟨h0,h1,length_nonneg _,div_nonneg cr dp.le,by rw [mul_comm x,eq];exact fee,src,pay⟩,?_,eq⟩
  rw [←tc,Real.arctan_tan (by linarith [Real.pi_pos,(angle_mem_Icc a b).1]) limit]

theorem coordinates (j : Bool) (a b : Point) (A : ℝ)
    (radi : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)-1≤length a ∧ (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)-1≤length b)
    (common : j=false → ∃ w,length w=(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) ∧ sqDist w a≤1 ∧ sqDist w b≤1)
    (cr : 0≤cross a b) (h0 : 0≤edgeLength a b/2) (h1 : edgeLength a b/2≤1)
    (pay : A≤(edgeLength a b/2)*(1+Real.sqrt (1-(edgeLength a b/2)^2))) :
    ∃ h m x,Edge j h m x A ∧ Real.arctan x=angle a b ∧ (m^2-h^2)*x=cross a b := by
  obtain ⟨m,x,law,turn,prod⟩:=exact_coordinates j a b A radi common cr h0 h1 pay
  exact ⟨edgeLength a b/2,m,x,law,turn,prod⟩
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim
