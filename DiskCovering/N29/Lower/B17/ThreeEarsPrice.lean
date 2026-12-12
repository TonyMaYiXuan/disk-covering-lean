module

public import DiskCovering.N29.Lower.B17.ThreeEarsCells
public import DiskCovering.N29.Lower.B17.ThreeEarsData
public import DiskCovering.N29.Lower.B17.CompoundGeometry
meta import DiskCovering.N29.Lower.B17.ThreeEarsCells
meta import DiskCovering.N29.Lower.B17.ThreeEarsData
meta import DiskCovering.N29.Lower.B17.CompoundGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Exact.Interval SeventeenEleven.Domain K11.Classification.SeventeenEleven.Domain SeventeenEleven.Ear.Compound
open scoped BigOperators

def rate : ℚ := 97/5
def weight (b : Bool) (i j : Fin 48) : ℤ :=
  cellPrices[(if b then 2304 else 0)+48*i.val+j.val]?.getD 0
def value (k : Fin 15) (e : Fin 4) (i : Fin 48) : ℤ :=
  values[(4*k.val+e.val)*48+i.val]?.getD 0
def legal (k : Fin 14) (b : Bool) (e f : Fin 4) : Prop :=
  if b then 2≤k.val ∧ k.val<12 ∧ e.val=f.val+1 else e=f
instance (k b e f) : Decidable (legal k b e f) := by unfold legal;infer_instance

theorem weights : ∀ (b : Bool) (i j : Fin 48), let u := (cached b)[i]+(cached b)[j]
    u≤1 ∧ (weight b i j:ℚ)/10000≤u*min 0 ((cell i).lo*(cell j).lo/2*(1-u^2/6)-rate) := by native_decide
theorem transitions : ∀ (k : Fin 14) (b : Bool) (e f : Fin 4),legal k b e f →
    ∀ i j,value k.castSucc e i≤weight b i j+value k.succ f j := by native_decide
theorem endpoints : ∀ i,value 14 0 i=0 ∧
    (36*(13/10):ℚ)<rate*(2*(3141592/1000000))+(value 0 3 i:ℚ)/10000 := by native_decide

noncomputable section
theorem physical_edge {b : Bool} {i j : Fin 48} {x y t : ℝ}
    (left : Contains (cell i) x) (right : Contains (cell j) y) (pos : 0≤t)
    (bound : t≤SeventeenEleven.Ear.Compound.Price.turnLimit b x+SeventeenEleven.Ear.Compound.Price.turnLimit b y) :
    (rate:ℝ)*t+(weight b i j:ℝ)/10000≤x*y/2*Real.sin t := by
  obtain ⟨ca,pa⟩ := rows b i
  obtain ⟨cb,pb⟩ := rows b j
  let u := SeventeenEleven.Ear.Compound.Price.angle b (cell i)+SeventeenEleven.Ear.Compound.Price.angle b (cell j)
  have wc := weights b i j
  simp only [cached_at] at wc
  change u≤1 ∧ (weight b i j:ℚ)/10000≤u*min 0 ((cell i).lo*(cell j).lo/2*(1-u^2/6)-rate) at wc
  have limited : t≤(u:ℝ) := by
    apply bound.trans
    simpa only [u,Rat.cast_add] using (add_le_add (SeventeenEleven.Ear.Compound.Price.angle_sound ca pa left) (SeventeenEleven.Ear.Compound.Price.angle_sound cb pb right))
  have top : (u:ℝ)≤1 := by exact_mod_cast wc.1
  have cube := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos limited 2) pos
  have slope : (1-(u:ℝ)^2/6)*t≤Real.sin t := by nlinarith only [cube,Real.sin_ge_sub_cube pos]
  have sine := Real.sin_nonneg_of_nonneg_of_le_pi pos (limited.trans (top.trans (by linarith only [Real.pi_gt_d2])))
  have ra : 0<((cell i).lo:ℝ) := by exact_mod_cast pa
  have rb : 0<((cell j).lo:ℝ) := by exact_mod_cast pb
  have fee := mul_le_mul_of_nonneg_right (mul_le_mul left.1 right.1 rb.le (ra.le.trans left.1)) sine
  have val := mul_le_mul_of_nonneg_left slope (mul_nonneg ra.le rb.le)
  let m := ((cell i).lo:ℝ)*((cell j).lo:ℝ)/2*(1-(u:ℝ)^2/6)-(rate:ℝ)
  have pr : (weight b i j:ℝ)/10000≤(u:ℝ)*min 0 m := by
    have cast := (Rat.cast_le (K:=ℝ)).2 wc.2
    simpa only [m,Rat.cast_mul,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat,Rat.cast_min,
      Rat.cast_zero,Rat.cast_sub,Rat.cast_one,Rat.cast_pow] using cast
  have paid : (u:ℝ)*min 0 m≤t*m := (mul_le_mul_of_nonpos_right limited (min_le_left 0 m)).trans
    (mul_le_mul_of_nonneg_left (min_le_right 0 m) pos)
  have cost := pr.trans paid
  dsimp only [m] at cost
  nlinarith only [cost,fee,val]

theorem path (b : Fin 14→Bool) (e : Fin 15→Fin 4) (bin : Fin 15→Fin 48)
    (first : e 0=3) (last : e 14=0) (steps : ∀ k,legal k (b k) (e k.castSucc) (e k.succ))
    (turn area : Fin 14→ℝ) (winding : 2*Real.pi≤∑ k,turn k)
    (physical : ∀ k,(rate:ℝ)*turn k+(weight (b k) (bin k.castSucc) (bin k.succ):ℝ)/10000≤area k) :
    36*(13/10:ℝ)<∑ k,area k := by
  let V := fun k : Fin 15 => (value k (e k) (bin k):ℝ)/10000
  have side (k : Fin 14) : (rate:ℝ)*turn k+V k.castSucc-V k.succ≤area k := by
    have arcs := transitions k (b k) _ _ (steps k) (bin k.castSucc) (bin k.succ)
    have cast : (value k.castSucc (e k.castSucc) (bin k.castSucc):ℝ)≤
        (weight (b k) (bin k.castSucc) (bin k.succ):ℝ)+(value k.succ (e k.succ) (bin k.succ):ℝ) := by exact_mod_cast arcs
    dsimp [V];linarith only [cast,physical k]
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => side k)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at all
  have sums := (Fin.sum_univ_castSucc V).symm.trans (Fin.sum_univ_succ V)
  have boundary := (endpoints (bin 0)).2
  have start : 36*(13/10:ℝ)<(rate:ℝ)*(2*(3141592/1000000))+(value 0 3 (bin 0):ℝ)/10000 := by
    have cast := (Rat.cast_lt (K:=ℝ)).2 boundary
    simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_intCast] using cast
  have v0 : V 0=(value 0 3 (bin 0):ℝ)/10000 := by simp [V,first]
  have v14 : V (Fin.last 14)=0 := by change (value 14 (e 14) (bin 14):ℝ)/10000=0;rw [last,(endpoints (bin 14)).1];norm_num
  rw [v0,v14] at sums
  have w := mul_le_mul_of_nonneg_left winding (by norm_num [rate] : 0≤(rate:ℝ))
  norm_num [rate] at start w all
  linarith only [all,sums,start,w,Real.pi_gt_d6]
end
end DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars
