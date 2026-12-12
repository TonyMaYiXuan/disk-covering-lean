module

public import DiskCovering.Energy.Schur.SharedSchurKernel
meta import DiskCovering.Energy.Schur.SharedSchurKernel
public import DiskCovering.Exact.Interval.UnitTurnCosineBounds
meta import DiskCovering.Exact.Interval.UnitTurnCosineBounds
public import DiskCovering.N30.Lower.B16.Individual.PhysicalFloor
meta import DiskCovering.N30.Lower.B16.Individual.PhysicalFloor
public import DiskCovering.N30.Lower.B16.Leaf.Area
meta import DiskCovering.N30.Lower.B16.Leaf.Area
public import DiskCovering.N30.Lower.B16.Leaf.ParentOrder
meta import DiskCovering.N30.Lower.B16.Leaf.ParentOrder
public import DiskCovering.N30.Lower.B16.Leaf.Sound
meta import DiskCovering.N30.Lower.B16.Leaf.Sound
public import DiskCovering.N30.Lower.Classification.MarkedLeaf
meta import DiskCovering.N30.Lower.Classification.MarkedLeaf
public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Pins
meta import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Pins
public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Simplex
meta import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Simplex
public import DiskCovering.N30.Root.Comparison
meta import DiskCovering.N30.Root.Comparison

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.Leaf.Price
open DiskCovering.N30.Lower.B16.Leaf.Price (Site cycle distance floorCap objective pin side_value sum_value valuation)
open DiskCovering.Geometry.Basic (cross)
open B18.Terminal DiskCovering.N30.Lower.B16.Individual.PhysicalFloor Classification.B16Profile.PathNet.SixteenProfile
open Energy.Graph.IntegerGram
open scoped BigOperators
noncomputable section

private theorem center_floor : (floorCap : ℝ)≤16*summand (Real.pi/8) := by
  have hs : Exact.Interval.RationalTrig50.checkSinPi (1/8) ⟨38268343/10^8,38268344/10^8⟩=true:=by native_decide
  have hc : Exact.Interval.RationalTrig50.checkCosPi (1/8) ⟨92387953/10^8,92387954/10^8⟩=true:=by native_decide
  have l:=(Exact.Interval.RationalTrig50.checkSinPi_sound hs).1
  have u:=(Exact.Interval.RationalTrig50.checkCosPi_sound hc).2
  have e : Real.pi*((1/8:ℚ):ℝ)=Real.pi/8:=by push_cast;ring
  rw [e] at l u
  norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow] at l u
  unfold summand floorCap
  push_cast
  linarith only [l,u]

theorem objective_of_rows (z : Site→Point) (g : Fin 16→ℝ)
    (bounds : ∀ i,g i∈Set.Icc 0 (11/25:ℝ)) (total : (∑ i,g i)=2*Real.pi)
    (row : ∀ i : Fin 16, 4*cross (z (pin i.val)) (z (pin (i.val+1)))+
      sqDist (z (pin i.val)) (z (pin (i.val+1)))=8*summand (g i)) :
    8*(floorCap:ℝ)≤valuation z objective := by
  have h:=convex.map_sum_le (t:=Finset.univ) (w:=fun _ : Fin 16=>(1/16:ℝ))
    (p:=g) (by intros;norm_num) (by norm_num) (fun j _=>bounds j)
  simp only [smul_eq_mul,←Finset.mul_sum,total] at h
  rw [show (1/16:ℝ)*(2*Real.pi)=Real.pi/8 by ring] at h
  rw [objective]
  change 8*(floorCap:ℝ)≤value (cycle pin ++ _) _
  rw [value_append]
  change 8*(floorCap:ℝ)≤valuation z (cycle pin)+valuation z _
  rw [cycle,sum_value,sum_value]
  simp_rw [side_value,distance]
  simp only [Int.cast_one,one_mul,range_sum,←Finset.sum_add_distrib]
  simp_rw [row]
  rw [←Finset.mul_sum]
  linarith only [h,center_floor]

theorem objective_floor (z : Site→Point) (p : Fin 16→ℝ)
    (pos : ∀i : Fin 16,z (pin i.val)=Classification.B16Profile.PathNet.SixteenProfile.Net.circle (2*Real.pi*p i))
    (interval : ∀i,0≤Classification.B16Profile.PathNet.SixteenProfile.Net.gap p i ∧ Classification.B16Profile.PathNet.SixteenProfile.Net.gap p i≤7/100) :
    8*(floorCap:ℝ)≤valuation z objective := by
  let g (i : Fin 16):=2*Real.pi*Classification.B16Profile.PathNet.SixteenProfile.Net.gap p i
  have bounds (i : Fin 16) : g i∈Set.Icc 0 (11/25:ℝ):=by
    refine ⟨mul_nonneg (by positivity) (interval i).1,?_⟩
    have u:=mul_le_mul_of_nonneg_left (interval i).2 (show 0≤2*Real.pi by positivity)
    dsimp [g];linarith only [u,Real.pi_lt_d4]
  have total : (∑ i,g i)=2*Real.pi:=by simp only [g,←Finset.mul_sum,Classification.B16Profile.PathNet.SixteenProfile.Net.gap_total,mul_one]
  have fstep (i : Fin 16) : pin (i.val+1)=pin (i+1).val:=by
    apply Fin.ext
    change ((i.val+1)%16)%96=(((i.val+1)%16)%16)%96
    simp
  have row (i : Fin 16) : 4*cross (z (pin i.val)) (z (pin (i.val+1)))+
      sqDist (z (pin i.val)) (z (pin (i.val+1)))=8*summand (g i):=by
    rw [fstep,pos,pos]
    have v:=circle_term (2*Real.pi*p i) (2*Real.pi*p (i+1))
    obtain ⟨si,co⟩:=periodic p i
    change Real.sin _=Real.sin (g i) at si
    change Real.cos _=Real.cos (g i) at co
    unfold summand at v ⊢
    rw [si,co] at v
    dsimp only [Classification.B16Profile.PathNet.SixteenProfile.Net.circle];linarith only [v]
  exact objective_of_rows z g bounds total row

end
end DiskCovering.N30.Lower.B17.Base16.B16.Leaf.Price
end
