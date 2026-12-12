module

public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxAccount
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Faces.Rows

@[expose] public section

namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxScalar
open scoped BigOperators

/-- Scalar data measured on the same 24 original faces. The two defect terms
use precisely the complete incident stars of the two deep sites. -/
theorem total {T : Type*} [DecidableEq T] (ts : Finset T)
    (A O X Y U V debit fare : T→ℝ) (px py ax ay L : ℝ)
    (xp : 0≤px) (yp : 0≤py)
    (supply : L≤∑t∈ts,(A t-O t))
    (turnX : (∑t∈ts,X t)=2*Real.pi) (turnY : (∑t∈ts,Y t)=2*Real.pi)
    (starX : 0≤∑t∈ts,U t) (starY : 0≤∑t∈ts,V t)
    (balance : (∑t∈ts,debit t)=0)
    (localPay : ∀t∈ts,100000*(A t-O t)+ax*X t+ay*Y t+px*U t+py*V t+debit t≤fare t)
    (short : (∑t∈ts,fare t)<100000*L+(ax+ay)*(2*Real.pi)) : False := by
  have h:=Finset.sum_le_sum localPay
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,turnX,turnY,balance,add_zero] at h
  linarith only [h,short,mul_le_mul_of_nonneg_left supply (by norm_num : (0:ℝ)≤100000),
    mul_nonneg xp starX,mul_nonneg yp starY]

/-- Directed transfer across an edge vanishes when the two triangles coincide.
All other transfers cancel in pairs before any triangle price is applied. -/
theorem exchange {T : Type*} (ts : Finset T) (f : T→T→ℝ)
    (anti : ∀u∈ts,∀v∈ts, f u v = -f v u) : (∑u∈ts,∑v∈ts,f u v)=0 := by
  have h : (∑u∈ts,∑v∈ts,f u v)= -(∑u∈ts,∑v∈ts,f u v) := by
    calc _=∑u∈ts,∑v∈ts,-f v u:=Finset.sum_congr rfl (fun u hu=>Finset.sum_congr rfl (fun v hv=>anti u hu v hv))
         _= -(∑u∈ts,∑v∈ts,f v u):=by simp only [Finset.sum_neg_distrib]
         _=_:=by rw [Finset.sum_comm]
  linarith

/-- A signed area weight may be negative. Only its positive majorant
multiplies the verified three-corner support. -/
theorem triangle (A X Y Z S T U : ℝ) (area h : ℝ)
    (ap bp cp sp tp up aw bw cw sw tw uw fee : ℝ)
    (nonneg : 0≤A ∧ 0≤X ∧ 0≤Y ∧ 0≤Z ∧ 0≤S ∧ 0≤T ∧ 0≤U)
    (pos : 0≤h) (major : area≤h)
    (rates : ap≤h*aw ∧ bp≤h*bw ∧ cp≤h*cw ∧ sp≤h*sw ∧ tp≤h*tw ∧ up≤h*uw)
    (row : A+aw*X+bw*Y+cw*Z+sw*S+tw*T+uw*U≤fee) :
    area*A+ap*X+bp*Y+cp*Z+sp*S+tp*T+up*U≤h*fee := by
  obtain ⟨a,x,y,z,s,t,u⟩:=nonneg
  obtain ⟨hx,hy,hz,hs,ht,hu⟩:=rates
  have h1:=mul_le_mul_of_nonneg_right major a
  have h2:=mul_le_mul_of_nonneg_right hx x
  have h3:=mul_le_mul_of_nonneg_right hy y
  have h4:=mul_le_mul_of_nonneg_right hz z
  have h5:=mul_le_mul_of_nonneg_right hs s
  have h6:=mul_le_mul_of_nonneg_right ht t
  have h7:=mul_le_mul_of_nonneg_right hu u
  have pay:=mul_le_mul_of_nonneg_left row pos
  linarith only [h1,h2,h3,h4,h5,h6,h7,pay]

end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxScalar
