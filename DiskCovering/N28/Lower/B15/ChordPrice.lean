module

public import DiskCovering.N28.Lower.B15.ChordCells
public import DiskCovering.N28.Lower.Classification.SupportPrice
public import DiskCovering.N28.Lower.Classification.OwnerJensen
meta import DiskCovering.N28.Lower.B15.ChordCells
meta import DiskCovering.N28.Lower.Classification.SupportPrice

@[expose] public section

namespace DiskCovering.N28.Lower.B15.ChordPrice
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length length_le_of_sq_le)
open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open scoped BigOperators
noncomputable section

abbrev Cell := Fin 20
def nums := (Exact.Certificate.CompactData.parse DiskCovering.N28.Lower.B15.ChordCells.angles (Exact.Certificate.CompactData.readArray Exact.Certificate.CompactData.readNat)).getD #[]
def vals := (Exact.Certificate.CompactData.parse DiskCovering.N28.Lower.B15.ChordCells.values (Exact.Certificate.CompactData.readArray Exact.Certificate.CompactData.readInt)).getD #[]
def rad (i : Cell) : ℚ := 1/upperRadiusQ-1+((DiskCovering.N28.Lower.B15.ChordCells.starts[i.val]?.getD 0 : Nat):ℚ)/512
def ang (i : Cell) : ℚ := (nums[i.val]?.getD 0:ℚ)/100000
def cut (i j : Cell) : ℚ := (nums[20+20*i.val+j.val]?.getD 0:ℚ)/100000
def v (k : Nat) (i : Cell) : ℚ := (vals[20*k+i.val]?.getD 0:ℚ)/100000
def energy (i j : Cell) (t : ℚ) : ℚ := rad i*rad j*(t-t^3/6)/2-22*t
/-- Select the final lower endpoint whose fine radius index is at most i.
All 512 selected cells are checked on the complete physical interval. -/
def box (i : Fin 512) : Cell :=
  Fin.ofNat 20 ((DiskCovering.N28.Lower.B15.ChordCells.starts.toList.takeWhile (fun k => decide (k ≤ i.val))).length-1)

/-- Check the coarse angular price directly on each one of the 512 physical radius
cells. The third bound is the same endpoint/tangent disjunction as angle_in_box. -/
private def footprintOK (i : Fin 512) : Prop :=
  let l := Classification.SupportPrice.left i
  let b := Classification.SupportPrice.left (i.val+1)
  let c := Classification.SupportPrice.cosine (ang (box i))
  let k := 1-upperRadiusQ^2
  c^2 ≤ k ∨ (b≤c ∧ 2*c*b ≤ b^2+k) ∨ (c≤l ∧ 2*c*l ≤ l^2+k)

private instance (i : Fin 512) : Decidable (footprintOK i) := by
  unfold footprintOK
  infer_instance

private theorem cells_checked : ∀ i : Fin 512, rad (box i)*upperRadiusQ ≤ Classification.SupportPrice.left i ∧
    footprintOK i := by native_decide

theorem bounds_checked : ∀ i : Cell,0<rad i ∧ rad i<9/2 ∧ 0≤ang i ∧ ang i≤23/100 := by native_decide
theorem ends_checked : ∀ i j : Cell,0≤cut i j ∧ cut i j≤1 ∧
    2≤(rad i+rad j)*(cut i j/2-(cut i j/2)^3/6) ∧
    v 0 i+v 0 j≤energy i j (cut i j) := by native_decide
theorem transition_checked (k : Fin 13) : ∀ i j : Cell,
    v (k.val+1) j ≤ v k.val i+energy i j (ang i+ang j) := by
  revert k; native_decide
theorem final_checked : ∀ i : Cell,38*(129904/100000:ℚ) <
    44*(3141592/1000000:ℚ)+v 13 i+v 0 i := by native_decide

theorem actual_cell {n : Nat} {d : Fin n → Point} (C : BoundaryCycle d)
    (hn : NormalizedCover d upperRadius) (o : Fin C.count) :
    ∃ i : Cell, (rad i:ℝ)*upperRadius ≤ length (d (C.owner o)) ∧
      Energy.SupportCapacity.UnitCircleFootprint.halfAngle upperRadius (d (C.owner o))≤(ang i:ℝ) := by
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have hu : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hlen := Classification.OwnerJensen.owner_bounds C hn hu hh o
  have lower := Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far hn.covering (C.owner_boundary o)
  have upper : length (d (C.owner o))≤1 := length_le_of_sq_le (by norm_num)
    (by nlinarith [hn.radial_wall (C.owner o),sq_nonneg upperRadius])
  obtain ⟨k,hl,hr⟩ := Classification.SupportPrice.in_cell lower upper
  have a := cells_checked k
  have ha := (bounds_checked (box k)).2.2
  have r : ((rad (box k) * upperRadiusQ : ℚ):ℝ) ≤ (Classification.SupportPrice.left k:ℝ) := Rat.cast_le.mpr a.1
  rw [Rat.cast_mul] at r
  exact ⟨box k,r.trans hl,
    Classification.SupportPrice.angle_in_box _ _ _ _ hl hr hlen.1 ha.1 (ha.2.trans (by norm_num)) a.2⟩

/-- Lower bound for area minus 22 times the lifted angle. Only a lower
endpoint product and an upper angular cutoff enter the rational polynomial. -/
theorem cost (i j : Cell) {x y θ : ℝ} {t : ℚ} (hx : (rad i:ℝ)≤x) (hy : (rad j:ℝ)≤y)
    (hθ : 0≤θ) (ht : θ≤(t:ℝ)) (h1 : t≤1) :
    (energy i j t:ℝ) ≤ x*y*Real.sin θ/2-22*θ := by
  obtain ⟨hi,hi',_⟩ := bounds_checked i
  obtain ⟨hj,hj',_⟩ := bounds_checked j
  have pi : (0:ℝ)<rad i := by exact_mod_cast hi
  have pj : (0:ℝ)<rad j := by exact_mod_cast hj
  have ub : (rad i:ℝ)*rad j≤44 := by
    have lift (q : ℚ) (h : q≤9/2) : (q:ℝ)≤9/2 := by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h
    have ii := lift _ hi'.le
    have jj := lift _ hj'.le
    nlinarith only [mul_le_mul ii jj pj.le (by norm_num)]
  have ts : (t:ℝ)≤1 := by exact_mod_cast h1
  have sn := Real.sin_nonneg_of_nonneg_of_le_pi hθ (by linarith [Real.pi_gt_three])
  have a := mul_le_mul_of_nonneg_right (mul_le_mul hx hy pj.le (pi.le.trans hx)) sn
  have b := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube hθ) (mul_nonneg pi.le pj.le)
  have c := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ ht 3) (mul_nonneg pi.le pj.le)
  have v := mul_nonneg (sub_nonneg.mpr ub) (sub_nonneg.mpr ht)
  unfold energy
  push_cast
  nlinarith only [a,b,c,v]

/-- The short chord test retains both actual radii. It follows from the
half-angle distance identity without an inverse trigonometric evaluation. -/
theorem short_angle (i j : Cell) {x y θ : ℝ} (hx : (rad i:ℝ)≤x) (hy : (rad j:ℝ)≤y)
    (_hθ : 0≤θ) (hπ : θ≤Real.pi) (ch : (x+y)*Real.sin (θ/2)≤2) : θ≤(cut i j:ℝ) := by
  obtain ⟨h0,h1,h2,_⟩ := ends_checked i j
  have p : (0:ℝ)<rad i := by exact_mod_cast (bounds_checked i).1
  have q : (0:ℝ)<rad j := by exact_mod_cast (bounds_checked j).1
  let t : ℝ := (cut i j:ℚ)
  have h0' : 0≤t := by change 0≤(cut i j:ℝ); exact_mod_cast h0
  have h1' : t≤1 := by change (cut i j:ℝ)≤1; exact_mod_cast h1
  have bound : 2≤((rad i:ℝ)+rad j)*(t/2-(t/2)^3/6) := by
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,t]
      using (Rat.cast_le (K:=ℝ)).mpr h2
  by_contra! fail
  have strict := Real.strictMonoOn_sin
    (a:=t/2) (b:=θ/2) (show t/2 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
      constructor <;> linarith [Real.pi_gt_three]) (show θ/2 ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
      constructor <;> linarith [Real.pi_pos]) (by change (cut i j:ℝ)/2<θ/2; linarith)
  have sin0 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤θ/2 by linarith) (by linarith [Real.pi_pos])
  have lhs := mul_lt_mul_of_pos_left ((Real.sin_ge_sub_cube (show 0≤t/2 by linarith)).trans_lt strict)
    (show 0<(rad i:ℝ)+rad j by positivity)
  linarith only [ch,bound,lhs,mul_le_mul_of_nonneg_right (add_le_add hx hy) sin0]

/-- A path starts and ends at two actual endpoints of the omitted two-step
cap. A single state is used by both consecutive edges at every common site. -/
theorem chain (s : Nat → Cell) (a t : Nat → ℝ)
    (step : ∀ k<13,(energy (s k) (s (k+1)) (ang (s k)+ang (s (k+1))):ℝ) ≤ a k-22*t k)
    {ac tc : ℝ} (cap : (v 0 (s 0):ℝ)+v 0 (s 13)≤ac-22*tc)
    (turn : (∑ k∈Finset.range 13,t k)+tc=2*Real.pi) :
    38*(3*Real.sqrt 3/4)<(∑ k∈Finset.range 13,a k)+ac := by
  have ind (n : Nat) (hn : n≤13) : (v n (s n):ℝ)≤v 0 (s 0)+
      ∑ k∈Finset.range n,(a k-22*t k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have tr := transition_checked ⟨n,by omega⟩ (s n) (s (n+1))
      have tr' : (v (n+1) (s (n+1)):ℝ) ≤ v n (s n)+
        (energy (s n) (s (n+1)) (ang (s n)+ang (s (n+1))):ℝ) := by exact_mod_cast tr
      rw [Finset.sum_range_succ]
      linarith only [tr',ih (by omega),step n (by omega)]
  have sum := ind 13 le_rfl
  rw [Finset.sum_sub_distrib,←Finset.mul_sum] at sum
  have last : 38*(129904/100000:ℝ) <
      44*(3141592/1000000:ℝ)+(v 13 (s 13):ℝ)+v 0 (s 13) := by
    simpa only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using
      (Rat.cast_lt (K:=ℝ)).mpr (final_checked (s 13))
  have sq : Real.sqrt 3≤1732051/1000000 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  linarith only [sq,cap,last,sum,turn,Real.pi_gt_d6]

end
end DiskCovering.N28.Lower.B15.ChordPrice
