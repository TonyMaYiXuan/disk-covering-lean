module

public import DiskCovering.N30.Lower.B15.PositiveCells.Force
public import DiskCovering.N30.Lower.Classification.LimitBoundary
meta import DiskCovering.N30.Lower.B15.PositiveCells.Force
meta import DiskCovering.N30.Lower.Classification.LimitBoundary

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open Root (radius)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.Geometry.Basic (cross length length_sq vsmul vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.LimitDiagram Classification.MinimumStress
open Classification.MinimumWeights Classification.FaceStressModel Classification.LocalBalance
open Classification.OwnerWindows DiskCovering.N30.Lower.B15.PhysicalLongCells DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Filter
open scoped BigOperators Topology
noncomputable section

private theorem small_sine (x : ℝ) (hx : 1/50 ≤ x) (h' : x ≤ 1/2) :
    1/25 ≤ Real.sin (Real.pi*x) := by
  have hx0 : 0≤x := by linarith
  have h := Real.mul_le_sin (x:=Real.pi*x) (mul_nonneg Real.pi_pos.le hx0)
    (by nlinarith only [mul_le_mul_of_nonneg_left h' Real.pi_pos.le] : Real.pi*x≤Real.pi/2)
  have hid : 2/Real.pi*(Real.pi*x)=2*x := by field_simp [Real.pi_ne_zero]
  rw [hid] at h
  linarith

/-- With fifteen owners every nonempty physical responsibility has a uniformly
positive length. The same estimate separates every pair of switches, so
different labels cannot collapse at the limiting minimizer. -/
theorem sample_separation {n : ℕ} (D : RadialStrictVoronoiCover n radius) (hB : D.B=15)
    (i j : Fin 15) (hne : i≠j) :
    (2/25:ℝ)^2 ≤ sqDist (D.boundary.switch (i.cast hB.symm)) (D.boundary.switch (j.cast hB.symm)) := by
  have hlim : ∀ i j : Fin 15, (steps i j:ℚ)*maxTurn≤49/50 := by native_decide
  have bound (a b : Fin 15) : (steps a b:ℝ)*(maxTurn:ℝ)≤49/50 := by
    have lifted : ((↑((steps a b:ℚ)*maxTurn)):ℝ)≤((49/50:ℚ):ℝ) :=
      Rat.cast_le.mpr (hlim a b)
    simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat] using lifted
  have hu : delta D i j≤49/50 := (actual_window_upper D hB i j).trans (bound i j)
  have hr : delta D j i≤49/50 := (actual_window_upper D hB j i).trans (bound j i)
  have hsum := swap_delta D hne
  have hlo : 1/50 ≤ delta D i j := by linarith
  have hs : 1/25 ≤ Real.sin (Real.pi*delta D i j) := by
    by_cases h : delta D i j≤1/2
    · exact small_sine _ hlo h
    · rw [←Real.sin_pi_sub (Real.pi*delta D i j),
        show Real.pi-Real.pi*delta D i j = Real.pi*(1-delta D i j) by ring]
      exact small_sine _ (by linarith) (by linarith)
  let u:=(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn D.boundary) i.val
  let v:=(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn D.boundary) j.val + (if j < i then 1 else 0)
  have hd : v-u=delta D i j := by
    dsimp only [u,v,delta,Classification.PinRodWindow.delta]
    ring
  have hh := DiskCovering.Geometry.FiniteComplex.FiniteRodArc.chord_sine_le (u:=u) (v:=v) (by linarith) (by linarith) le_rfl
  rw [hd] at hh
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2/25)
    (by linarith only [hs,hh] : (2/25:ℝ)≤length (vsub (boundaryPoint u) (boundaryPoint v))) 2
  rw [length_sq] at hsq
  change (2/25:ℝ)^2 ≤ sqDist (boundaryPoint u) (boundaryPoint v) at hsq
  have hu' : boundaryPoint u = (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint D.boundary) (D.boundary.switch (i.cast hB.symm)) :=
    ((DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_switch D.boundary) (i.cast hB.symm)).symm
  have hv' : boundaryPoint v = (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint D.boundary) (D.boundary.switch (j.cast hB.symm)) := by
    dsimp only [v]
    by_cases h : j < i
    · rw [ite_eq_left h,boundaryPoint_period_one]; exact ((DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_switch D.boundary) (j.cast hB.symm)).symm
    · rw [ite_eq_right h,add_zero]; exact ((DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_switch D.boundary) (j.cast hB.symm)).symm
  rwa [hu',hv',(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_sqDist D.boundary)] at hsq

theorem limit_separation {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15)
    (i j : Fin (original M).val.B) (hne : i≠j) :
    (2/25:ℝ)^2 ≤ sqDist (pin M.positions (idx (ownerCount (original M)) i))
      (pin M.positions (idx (ownerCount (original M)) j)) := by
  let b := ownerCount (original M)
  have hb : (original M).val.B=15 := by rw [show (original M).val=M.diagram from M.trace_initial,hB]
  have hBk (k : ℕ) : (M.trace k).val.B = 15 := calc
    _ = (original M).val.B := congrArg Fin.val (ownerCount_eq (M.frozen k))
    _ = _ := hb
  have cont : Continuous (fun p : Slot M.count → Point =>
      sqDist (pin p (idx b i)) (pin p (idx b j))) := by fun_prop [pin,sqDist]
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds ((cont.tendsto _).comp M.trace_points)
  intro k
  have hij : i.cast hb ≠ j.cast hb := fun he =>
    hne (Fin.ext (congrArg (fun v : Fin 15 => v.val) he))
  have h := sample_separation (M.trace k).val (hBk k) (i.cast hb) (j.cast hb) hij
  have hp (v : Fin (original M).val.B) : pin (points (M.trace k)) (idx b v) =
      (M.trace k).val.boundary.switch ((v.cast hb).cast (hBk k).symm) := by
    have hval : v.val < (M.trace k).val.B := by rw [hBk k,←hb]; exact v.isLt
    simp [pin,points,idx,b,hval]
    exact congrArg (M.trace k).val.boundary.switch (Fin.ext rfl)
  exact calc
    (2/25:ℝ)^2 ≤ sqDist ((M.trace k).val.boundary.switch ((i.cast hb).cast (hBk k).symm))
        ((M.trace k).val.boundary.switch ((j.cast hb).cast (hBk k).symm)) := h
    _ = sqDist (pin (points (M.trace k)) (idx b i)) (pin (points (M.trace k)) (idx b j)) :=
      congrArg₂ sqDist (hp i).symm (hp j).symm

theorem positive_switch_injective {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15) :
    Function.Injective (scaled M).q := by
  intro i j hij
  by_contra hn
  have h := limit_separation M hB i j hn
  have hs := congrArg (fun t => sqDist t ((scaled M).q j)) hij
  change sqDist (vsmul (Q M) _) (vsmul (Q M) _) = sqDist _ _ at hs
  rw [sqDist_scale] at hs
  have hQ : 0<Q M := by
    dsimp [Q]
    exact inv_pos.mpr (by linarith [M.above_fifth])
  have hz : sqDist ((scaled M).q j) ((scaled M).q j)=0 := by simp [sqDist]
  rw [hz] at hs
  have hbad := mul_pos (sq_pos_of_pos hQ) (lt_of_lt_of_le (by norm_num : (0:ℝ)<(2/25)^2) h)
  linarith

/-- The tangent equation of one physical limiting switch now involves only
its two own incident labels, even though the general minimum theorem permits
coincident switches. -/
theorem two_switch_forces_of_unique {ρ : ℝ} (M : StrictModel ρ)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)
    (i : Fin (original M).val.B)
    (unique : ∀ j,(scaled M).q j=(scaled M).q i → j=i) :
    let s := scaled M
    w (.inr (i,false))*cross (s.q i) (vsub (s.q i) (s.c (site (.inr (i,false))))) +
      w (.inr (i,true))*cross (s.q i) (vsub (s.q i) (s.c (site (.inr (i,true))))) = 0 := by
  have same (j : Fin (original M).val.B) : (scaled M).q j=(scaled M).q i ↔ j=i :=
    ⟨unique j,fun e=>congrArg (scaled M).q e⟩
  have he := H.switch ((scaled M).q i)
  rw [Fintype.sum_prod_type] at he
  simp only [same, Fintype.sum_bool, Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at he
  linarith

theorem two_switch_forces {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)
    (i : Fin (original M).val.B) :
    let s := scaled M
    w (.inr (i,false))*cross (s.q i) (vsub (s.q i) (s.c (site (.inr (i,false))))) +
      w (.inr (i,true))*cross (s.q i) (vsub (s.q i) (s.c (site (.inr (i,true))))) = 0 :=
  two_switch_forces_of_unique M H i (fun _ eq=>positive_switch_injective M hB eq)

end
end DiskCovering.N30.Lower.B15.PositiveCells
