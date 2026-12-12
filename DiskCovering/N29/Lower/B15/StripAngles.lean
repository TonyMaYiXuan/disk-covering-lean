module

public import DiskCovering.N29.Lower.B15.StripMatrix
public import DiskCovering.N29.Lower.B15.Small
public import DiskCovering.N29.Lower.Residual.Bridge.Turns
meta import DiskCovering.N29.Lower.B15.StripMatrix
meta import DiskCovering.N29.Lower.B15.Small

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenStrip
open DiskCovering.N29.Lower.Classification (StrictArcFamily TurnBox arcGap arcTurnCap cycleNext switchPoint)
open Geometry.Basic (cross dot)
open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Residual.Bridge.Receiver.BridgeLeaf
open scoped Classical BigOperators
noncomputable section

def low (k : Mode) : ℚ := 1-((15-(k.val+1):ℕ):ℚ)*arcTurnCap
def high (k : Mode) : ℚ := ((k.val+1:ℕ):ℚ)*arcTurnCap
def mid (k : Mode) := (low k+high k)/2
def rad (k : Mode) := (high k-low k)/2

theorem trig_checks : ∀ k : Mode,
    (0≤rad k ∧ rad k≤1/2) ∧
    Exact.Interval.RationalTrig.checkCosTurn (mid k) (centerCos k-1/1000000) (centerCos k+1/1000000)=true ∧
    Exact.Interval.RationalTrig.checkSinTurn (mid k) (centerSin k-1/1000000) (centerSin k+1/1000000)=true ∧
    Exact.Interval.RationalTrig.checkCosTurn (rad k) (widthCos k) 1=true := by native_decide

private theorem coeff {a b t : ℝ} (near : |a-b|≤1/1000000) (absT : |t|≤1) :
    b*t-a*t≤1/1000000 := by
  have bound := mul_le_mul near absT (abs_nonneg _) (by norm_num)
  rw [←abs_mul,mul_one] at bound
  have neg := neg_le_abs ((a-b)*t)
  nlinarith only [bound,neg]

theorem support (k : Mode) {t : ℝ} (l : (low k:ℝ)≤t) (h : t≤(high k:ℝ)) :
    -(centerCos k:ℝ)*Real.cos (2*Real.pi*t)-(centerSin k:ℝ)*Real.sin (2*Real.pi*t)≤(costPhase k:ℝ) := by
  obtain ⟨⟨w0,wh⟩,hc,hs,hw⟩ := trig_checks k
  let c := 2*Real.pi*(mid k:ℝ)
  let θ := 2*Real.pi*t
  let w := 2*Real.pi*(rad k:ℝ)
  have co := Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hc
  have si := Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hs
  have edge := (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ hw).1
  have ac : |(centerCos k:ℝ)-Real.cos c|≤1/1000000 := by
    rw [abs_le];dsimp [c];push_cast at co;constructor <;> linarith only [co.1,co.2]
  have as' : |(centerSin k:ℝ)-Real.sin c|≤1/1000000 := by
    rw [abs_le];dsimp [c];push_cast at si;constructor <;> linarith only [si.1,si.2]
  have up := coeff ac (Real.abs_cos_le_one θ)
  have vp := coeff as' (Real.abs_sin_le_one θ)
  have radVal : |t-(mid k:ℝ)|≤(rad k:ℝ) := by
    rw [abs_le];dsimp [mid,rad];push_cast;constructor <;> linarith only [l,h]
  have dist : |θ-c|≤w := by
    dsimp [θ,c,w]
    rw [←mul_sub,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)]
    exact mul_le_mul_of_nonneg_left radVal (by positivity)
  have rs : (rad k:ℝ)≤1/2 := by
    have b : (rad k : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr wh
    push_cast at b
    exact b
  have wlim : w≤Real.pi := by
    have bd := mul_le_mul_of_nonneg_left rs (by positivity : 0≤2*Real.pi)
    dsimp [w];linarith only [bd]
  have sc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (θ-c)) wlim dist
  rw [Real.cos_abs,Real.cos_sub] at sc
  change _≤Real.cos w at edge
  change -(centerCos k:ℝ)*Real.cos θ-(centerSin k:ℝ)*Real.sin θ≤_
  dsimp only [costPhase];push_cast
  linarith only [up,vp,sc,edge]

private theorem shift_table : ∀ (s j : Owner) (k : Mode),
    steps (cycleNext (j+s)) (cycleNext (j+step k+s))=k.val+1 ∧
    steps (cycleNext (j+step k+s)) (cycleNext (j+s))=15-(k.val+1) ∧
    cycleNext (j+s)≠cycleNext (j+step k+s) := by decide +kernel

theorem physical_phase {n : ℕ} {o : Owner→Fin n} {d : Fin n→Point} {t : TurnBox 15}
    (H : StrictArcFamily o d t) (s j : Owner) (k : Mode) :
    let u := switchPoint t (j+s)
    let v := switchPoint t (j+step k+s);
    -(centerCos k:ℝ)*Geometry.Basic.dot u v-(centerSin k:ℝ)*cross u v ≤ (costPhase k:ℝ) := by
  let i := cycleNext (j+s)
  let m := cycleNext (j+step k+s)
  let u := (t i.castSucc).val
  let v := (t m.castSucc).val
  let z := liftDiff t i m
  have eqs := shift_table s j k
  have im : i≠m := eqs.2.2
  have fw := lifted_step_bound H i m
  have rv := lifted_step_bound H m i
  rw [show steps i m=k.val+1 from eqs.1] at fw
  rw [show steps m i=15-(k.val+1) from eqs.2.1] at rv
  have complement : z+liftDiff t m i=1 := by
    dsimp only [z,liftDiff]
    have ne : i.val≠m.val := fun e => im (Fin.ext e)
    split <;> split <;> first | omega | ring
  have lower : (low k:ℝ)≤z := by
    have eq : 15 - (k.val + 1) = 14 - k.val := by omega
    rw [eq] at rv
    dsimp [low]
    push_cast
    linarith only [complement,rv]
  have upper : z≤(high k:ℝ) := by simpa only [high,Rat.cast_mul,Rat.cast_natCast] using fw
  have cmp:=support k lower upper
  have dot' : Geometry.Basic.dot (boundaryPoint u) (boundaryPoint v)=Real.cos (2*Real.pi*z) := by
    rw [boundaryPoint_dot,show u-v= -(v-u) by ring,mul_neg,Real.cos_neg]
    change _=Real.cos (2*Real.pi*((v-u)+(if m.val < i.val then 1 else 0)))
    split <;> simp [mul_add,Real.cos_add_two_pi]
  have cr : cross (boundaryPoint u) (boundaryPoint v)=Real.sin (2*Real.pi*z) := by
    have r0 : cross (boundaryPoint u) (boundaryPoint v)=Real.sin (2*Real.pi*(v-u)) := by
      rw [mul_sub,Real.sin_sub];dsimp [cross,boundaryPoint];ring
    rw [r0]
    change _=Real.sin (2*Real.pi*((v-u)+(if m.val < i.val then 1 else 0)))
    split <;> simp [mul_add,Real.sin_add_two_pi]
  dsimp only
  rw [H.closed_arcs.switch_next (j+s),H.closed_arcs.switch_next (j+step k+s)]
  change -(centerCos k:ℝ)*Geometry.Basic.dot (boundaryPoint u) (boundaryPoint v)-
    (centerSin k:ℝ)*cross (boundaryPoint u) (boundaryPoint v)≤_
  rw [dot',cr];exact cmp

theorem physical_winding {n : ℕ} {o : Owner→Fin n} {d : Fin n→Point} {t : TurnBox 15}
    (H : StrictArcFamily o d t) (s : Owner) (z : Node→Point) (hit : ∀ j,z (anchor j)=switchPoint t (j+s)) :
    (67494/20000:ℝ)≤winding z := by
  let pt := switchPoint t
  let g (i : Owner) := 2*Real.pi*arcGap t (cycleNext (i+s))
  have cap (i) := mul_le_mul_of_nonneg_left (H.gap_capped (cycleNext (i+s))).le (by positivity : 0≤2*Real.pi)
  have gp (i) : g i∈Set.Icc (0:ℝ) (449/1000) := by
    refine ⟨mul_nonneg (by positivity) (H.gap_positive _).le,?_⟩
    have f := cap i
    dsimp [arcTurnCap] at f;norm_num at f; dsimp [g];linarith only [f,Real.pi_lt_d4]
  have rot : ∀ i : Owner,cycleNext i=i+1 := by decide +kernel
  have gs : (∑ i,g i)=2*Real.pi := by
    have move : (∑ i : Owner,arcGap t (i+s+1))=∑ i:Owner,arcGap t i := by
      simp only [add_assoc]
      exact Equiv.sum_comp (Equiv.addRight (s+1)) (arcGap t)
    simp only [g,rot,←Finset.mul_sum,move,H.degree_one,mul_one]
  have advance (i : Owner) : pt (i+1+s)=rotatePoint (arcGap t (cycleNext (i+s))) (pt (i+s)) := by
    have eq : i+1+s=cycleNext (i+s) := by rw [rot]; ac_rfl
    rw [eq];dsimp [pt];rw [H.closed_arcs.switch_next (cycleNext (i+s)),H.closed_arcs.switch_next (i+s)]
    exact H.closed_arcs.arc_transport _
  have cost (i : Owner) : cross (pt (i+s)) (pt (i+1+s))+sqDist (pt (i+s)) (pt (i+1+s))/4=DiskCovering.N29.Lower.B15.Classification.FifteenSmall.h (g i) := by
    rw [advance i]
    exact DiskCovering.N29.Lower.B15.Classification.FifteenSmall.rotate_cost _ (boundaryPoint_sqNorm _) _
  have b := DiskCovering.N29.Lower.B15.Classification.FifteenSmall.jensen g gp gs
  simp_rw [←cost] at b
  rw [Finset.sum_add_distrib,←Finset.sum_div] at b
  unfold winding objective polygon
  simp only [hit,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  change _≤1/2*(∑ i,cross (pt (i+s)) (pt (i+1+s)))+1/8*(∑ i,sqDist (pt (i+s)) (pt (i+1+s)))
  linarith only [b]

end
end DiskCovering.N29.Lower.B15.Classification.FifteenStrip
