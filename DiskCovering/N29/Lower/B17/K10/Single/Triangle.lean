module

public import DiskCovering.N29.Lower.Residual.Bridge.TwinPrice
public import DiskCovering.N29.Lower.B17.Fan.ScalarData
public import DiskCovering.N29.Lower.Classification.OriginalScaledFaceArea
public import DiskCovering.N29.Lower.B15.ClusterFaces

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim tripleArea)
open DiskCovering.N29.Lower.B17.B17Unit22 Fan.B17Unit22.FanScalar DiskCovering.N29.Lower.Classification.OriginalArea
open Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins
open scoped BigOperators Classical

def tariff (w d : Fin 3→ℚ) (price : ℚ) : Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.Price.Tariff :=
  let c:=fun i=>(⟨w i,d i,0⟩:Coeff);⟨c 0,c 1,c 2,price⟩
def checked (w d : Fin 3→ℚ) (price : ℚ) := let p:=tariff w d price
  decide (Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.Price.zeroPrice p*Exact.Interval.ScalarTrigInterval.piBounds.hi≤p.cap) && Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.Price.walk samples p 30 Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.Price.fullBand Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.Price.fullBand

noncomputable section
variable {n : Nat} {sites : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram sites mark r}

theorem triangle_fee (M : CappedMinimum 29 n r sites) (cap : r≤(Root.cap:ℝ)) (T:Orientation D.labels)
    (pos:∀f,0<tripleArea sites (T.val f)) (v : Fin 3→Fin n) (inj:Function.Injective v)
    (real:Finset.univ.image v∈D.labels.1) (w d : Fin 3→ℚ) (limit:ℚ) (ok:checked w d limit=true) :
    let f:=Finset.univ.image v
    area T sites f + (∑ i:Fin 3,(w i:ℝ)*sqDist (p sites (v (i+1))) (p sites (v (i+2)))) -
      (∑ i:Fin 3,(d i:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner sites f (v i)) ≤ (limit:ℝ) := by
  let f:=Finset.univ.image v
  let y:=fun i=>p sites (v i)
  let θ:=fun i=>DiskCovering.N29.Lower.Classification.OriginalAngles.corner sites f (v i)
  have mem (i) : v i∈f:=Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have diff (i:Fin 3) : v i≠v (i+1) ∧ v i≠v (i+2) ∧ v (i+1)≠v (i+2):=by
    obtain ⟨a,b,c⟩:=(by decide : ∀ i:Fin 3,i≠i+1 ∧ i≠i+2 ∧ i+1≠i+2) i
    exact ⟨inj.ne a,inj.ne b,inj.ne c⟩
  have angles (i) : DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner (y i) (y (i+1)) (y (i+2))=θ i:=
    B15.Classification.AnnularPrice.Cluster.angle_original M real (mem i) (mem _) (mem _) (diff i).1 (diff i).2.1 (diff i).2.2
  have chart:=DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.actual M D.incidences.recurs cap real (mem 0) (mem 1) (mem 2)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  change DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.Chart (y 0) (y 1) (y 2) at chart
  obtain ⟨sum,R,r0,r1,x0,x1,x2,vol⟩:=chart
  have br (i): θ i∈Set.Icc (0:ℝ) Real.pi:=by rw [←angles i];exact Geometry.Basic.VectorAngle.angle_mem_Icc _ _
  have a0 := angles 0
  have a1 := angles 1
  have a2 := angles 2
  change DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner (y 0) (y 1) (y 2) = θ 0 at a0
  change DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner (y 1) (y 2) (y 0) = θ 1 at a1
  change DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.corner (y 2) (y 0) (y 1) = θ 2 at a2
  have total : θ 0+θ 1+θ 2=Real.pi := by rwa [a0,a1,a2] at sum
  have sides (i:Fin 3) : sqDist (y (i+1)) (y (i+2))=4*R^2*(Real.sin (θ i))^2 := by
    rw [←angles];fin_cases i <;> first | exact x0 | exact x1 | exact x2
  have feq : ({v 0,v 1,v 2}:Finset (Fin n))=f:=B15.Classification.AnnularPrice.Cluster.pos_three real (mem 0) (mem 1) (mem 2) (diff 0).1 (diff 0).2.1 (diff 0).2.2
  have trueArea : area T sites f=R^2*(∑ h:Fin 3,Real.sin (2*θ h))/2 := by
    have memFace : ({v 0,v 1,v 2}:Finset (Fin n))∈D.labels.1 := by rw [feq]; exact real
    have tv:=area_three T pos memFace
    rw [feq] at tv
    rw [tv,Fin.sum_univ_three]; rwa [a0,a1,a2] at vol
  let pp:=tariff w d limit
  obtain ⟨z,o⟩:=Bool.and_eq_true_iff.mp ok
  have a:=Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.Price.zero_bound pp (of_decide_eq_true z) (br 0).1 (br 1).1 (br 2).1 total
  have b:=Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.Price.unit_bound pp o (br 0) (br 1) (br 2) total
  let ang:=∑ i:Fin 3,(d i:ℝ)*θ i
  let dist:=∑ i:Fin 3,(w i:ℝ)*4*(Real.sin (θ i))^2
  let surf:=(∑ i:Fin 3,Real.sin (2*θ i))/2
  have zero : -ang≤(limit:ℝ):=by dsimp only [pp,tariff] at a;unfold ang; rw [Fin.sum_univ_three]; linarith only [a]
  have one : surf+dist-ang≤(limit:ℝ):=by
    have trig (u:ℝ) : 1-Real.cos (2*u)=2*(Real.sin u)^2:=by rw [Real.cos_two_mul];nlinarith only [Real.sin_sq_add_cos_sq u]
    dsimp only [pp,tariff,val] at b
    simp only [Rat.cast_zero,zero_mul,add_zero,trig] at b
    unfold surf dist ang
    simp only [Fin.sum_univ_three]
    linarith only [b]
  have scaled : (∑ i:Fin 3,(w i:ℝ)*sqDist (y (i+1)) (y (i+2)))=R^2*dist := by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;rw [sides];ring
  have r2 : R^2≤1:=by simpa using pow_le_pow_left₀ r0 r1 2
  change area T sites f+(∑ i:Fin 3,(w i:ℝ)*sqDist (y (i+1)) (y (i+2)))-ang≤_
  rw [trueArea,scaled];change R^2*(∑ i:Fin 3,Real.sin (2*θ i))/2+R^2*dist-ang≤_
  have upper:=mul_le_mul_of_nonneg_left one (sq_nonneg R)
  have lower:=mul_le_mul_of_nonneg_left zero (sub_nonneg.mpr r2)
  dsimp only [surf] at upper;linarith only [upper,lower]
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight
