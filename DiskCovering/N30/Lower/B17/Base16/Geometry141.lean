module

public import DiskCovering.N30.Lower.B17.Base16.Geometry013
meta import DiskCovering.N30.Lower.B17.Base16.Geometry013
public import DiskCovering.N30.Lower.B17.Base16.Geometry140
meta import DiskCovering.N30.Lower.B17.Base16.Geometry140
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
open DiskCovering.Geometry.Basic (cross vsmul)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open Energy.Graph.IntegerGram Energy.Analytic.CircleAnchorArea DiskCovering.N30.Lower.B16.Individual.PhysicalFloor
open scoped BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (hb : (original M).val.B=16) (a : Fin 16) (rev : Bool)

private theorem cross_gap (i : Fin (((original M).val).B)) :
    cross (originalPin M i) (originalPin M ((((original M).val).boundary.next) i))=Real.sin (2*assignedArc M i):=by
  have eq:=assigned_sine_any M i
  have sc (x y : Point) : cross (vsmul (Q M) x) (vsmul (Q M) y)=(Q M)^2*cross x y:=by dsimp [vsmul,cross];ring
  change cross (vsmul (Q M) _) (vsmul (Q M) _)=(Q M)^2*_ at eq
  rw [sc] at eq
  exact mul_left_cancel₀ (sq_pos_of_pos (zero_lt_one.trans (admissible M).1)).ne' eq

theorem area_floor (y : Site→Point) : 8*(threshold:ℝ)≤valuation (circleChart M hb a rev y) (cycle pin):=by
  let z:=circleChart M hb a rev y
  let g (i : Fin 16):=2*assignedArc M (edge M hb a rev i)
  have bound (i : Fin 16) : 0≤g i ∧ g i≤11/25:=by
    obtain ⟨lo,hi⟩:=common_gap_bound M (edge M hb a rev i)
    exact ⟨lo,by dsimp [g];linarith only [hi,Real.pi_lt_d4]⟩
  have total : (∑i,g i)=2*Real.pi:=by simp only [g,←Finset.mul_sum,(edge M hb a rev).sum_comp (assignedArc M),(assigned_budget M).1]
  have lower:=sineArea_lower g (cap:=11/25) (δ:=0) 14 (by norm_num) bound total
    (by norm_num;linarith only [Real.pi_gt_d4]) (by norm_num;linarith only [Real.pi_lt_d4])
  have angular : (threshold:ℝ)≤(1/2)*∑i,Real.sin (g i):=by
    norm_num only [threshold,Rat.cast_div,Rat.cast_ofNat] at *
    linarith only [lower,Real.pi_gt_d6]
  have next (i : Fin 16) : pin (i.val+1)=pin (i+1).val:=by
    change node ((i.val+1)%16)=node (((i.val+1)%16)%16)
    rw [Nat.mod_mod]
  have term (i : Fin 16) : cross (z (pin i.val)) (z (pin (i.val+1)))=Real.sin (g i):=by
    obtain ⟨s,t⟩:=positions M hb a rev i
    dsimp only [z]
    rw [next,on_pin,on_pin,physicalPin,physicalPin,s,t]
    cases rev
    · exact cross_gap M _
    · rw [←cross_gap M (edge M hb a true i)]
      dsimp [reflect,cross];ring
  rw [cycle,sum_value]
  simp only [side_value,DiskCovering.N30.Lower.B16.Individual.PhysicalFloor.range_sum]
  change 8*(threshold:ℝ)≤∑i : Fin 16,4*cross (z (pin i.val)) (z (pin (i.val+1)))
  simp_rw [term]
  rw [←Finset.mul_sum]
  linarith only [angular]

private theorem keys : ∀i : Fin 6,(words[i.val]?)=some [3+i.val,0]:=by native_decide

theorem impossible (i : Fin 6) (z : Site→Point) {r : ℝ} (r0 : 0≤r) (rU : r≤(unitCap:ℝ))
    (paid : ∀a∈bills (3+i.val),Fits z r a) (floor : 8*(threshold:ℝ)≤valuation z (cycle pin)) : False:=by
  have word:=(Option.some.inj ((entry_word i).symm.trans (keys i)))
  have k : (entry i).shape=3+i.val:=List.cons.inj word |>.1
  have ok:=entry_checked i
  unfold checkRow at ok
  rw [k] at ok
  exact Eight.TwoSite.rejectObjective (cycle pin) threshold _ z r r0 rU _ ok paid floor

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
end
