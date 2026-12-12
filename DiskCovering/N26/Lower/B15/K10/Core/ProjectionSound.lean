module

public import DiskCovering.N26.Lower.B15.K10.Core.Projection
public import DiskCovering.N26.Lower.B15.K10.Core.CenteredChart

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Projection
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (planePoint)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (dot dot_le_length_mul length length_le_of_sq_le length_nonneg length_vsub_swap sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N26.Lower.Classification RimLast.Residual.B15RimLast RimLast.Residual.B15RimLast.ChartPath DiskCovering.N26.Lower.Residual.FanTopology
open DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.PinEnvelope DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent DiskCovering.N26.Lower.Minimality
open scoped BigOperators
noncomputable section

def values (P : V → Point) (z : I → ℝ) (i : X) : ℝ :=
  if h : i.val<160 then
    let v : V := ⟨i.val/2,by omega⟩
    if i.val%2=0 then (P v).1 else (P v).2
  else z ⟨i.val-160,by omega⟩

@[simp] private theorem values_x (P : V → Point) (z : I → ℝ) (v : V) :
    values P z (xIndex v)=(P v).1 := by
  simp [values,xIndex,show 2*v.val<160 by omega]
@[simp] private theorem values_y (P : V → Point) (z : I → ℝ) (v : V) :
    values P z (yIndex v)=(P v).2 := by
  have address : (⟨(2*v.val+1)/2,by omega⟩ : V)=v := Fin.ext (by
    change (2*v.val+1)/2=v.val
    omega)
  simp [values,yIndex,show 2*v.val+1<160 by omega,address]
@[simp] private theorem values_z (P : V → Point) (z : I → ℝ) (i : I) :
    values P z (zIndex i)=z i := by
  simp [values,zIndex,show ¬160+i.val<160 by omega]

private theorem rowValue (r : Row 175) (x : X → ℝ) :
    r.value x=(r.terms.map (fun t => (t.2:ℝ)*x t.1)).sum := by
  obtain ⟨l,b⟩ := r
  induction l with
  | nil => simp [DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.Row.value,DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.Row.coeff]
  | cons t l ih =>
    have step (i : X) : ((⟨t::l,b⟩ : Row 175).coeff i:ℝ)=
        (if t.1=i then (t.2:ℝ) else 0)+((⟨l,b⟩ : Row 175).coeff i:ℝ) := by
      simp only [DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.Row.coeff,List.map_cons,List.sum_cons,Int.cast_add]
      split_ifs <;> simp
    simp only [DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.Row.value,step,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,List.map_cons,List.sum_cons] at ih ⊢
    exact congrArg ((t.2:ℝ)*x t.1+·) ih

private theorem norm_nodes {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : Faces}
    (T : DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.Chart D fs) (θ : I → ℝ) (v : V) : sqNorm (DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.CenteredChart.point T 11 θ v.val)≤1 := by
  rw [DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.CenteredChart.point,sqNorm_rotatePoint,RimLast.Residual.B15RimLast.ChartPath.point]
  have same (rev : Bool) (p : Point) : sqNorm (planePoint rev p)=sqNorm p := by
    cases rev <;> simp [planePoint,sqNorm]
  rw [same]
  cases T.node (label 11 v.val) with
  | pin i => exact (D.boundary.switch_unit i).le
  | ownerSite j => exact (D.radial_wall j).le.trans (by linarith only [sq_nonneg D.rho])
  | faceWitness f => exact (D.witness_interior f).le

private theorem components (z : Point) (h : sqNorm z≤1) : |z.1|≤1 ∧ |z.2|≤1 := by
  dsimp [sqNorm] at h
  constructor <;> apply abs_le.mpr <;> constructor <;>
    nlinarith only [h,sq_nonneg z.1,sq_nonneg z.2,sq_nonneg (z.1-1),sq_nonneg (z.1+1),
      sq_nonneg (z.2-1),sq_nonneg (z.2+1)]

private theorem row_holds (s : System) (P : V → Point) (u : I → ℝ)
    (pins : ∀ i,P (vertex i)=DiskCovering.N26.Lower.Candidate.unitAt (2*Real.pi*u i))
    (band : ∀ i,(s.band i).pin.check=true ∧ |u i-((s.band i).pin.mid:ℝ)|≤((s.band i).pin.width:ℝ))
    (sum : (∑ i,u i)=7) (pair : ∀ i j,u j-u i≤(DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Phase.bound s.mat i j:ℝ))
    (rod : ∀ a b : V,DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.allowed s.faces (label 11 a.val) (label 11 b.val)=true →
      length (vsub (P a) (P b))≤workingUpper)
    (r : Form) (allowed : r.allowed s.faces=true) :
    (r.row s.band s.mat).value (values P (fun i => u i-(s.band i).pin.mid))≤((r.row s.band s.mat).bound:ℝ) := by
  rw [rowValue]
  apply le_trans (b := (r.upper s.band s.mat:ℝ))
  swap
  · exact_mod_cast Int.le_ceil (r.upper s.band s.mat)
  cases r with
  | rod a b x y =>
    obtain ⟨linked,norm⟩ := Bool.and_eq_true_iff.mp allowed
    have cut : length (vsub (P a) (P b))≤workingUpper := by
      rcases Bool.or_eq_true_iff.mp linked with f|g
      · exact rod a b f
      · rw [length_vsub_swap]; exact rod b a g
    let d : Point := ((x:ℝ),(y:ℝ))
    have size : length d≤(grid+2:ℤ) := by
      apply length_le_of_sq_le (by norm_num [grid])
      change (x:ℝ)^2+(y:ℝ)^2≤_
      exact_mod_cast (of_decide_eq_true norm : x^2+y^2≤(grid+2)^2)
    have up := (dot_le_length_mul d (vsub (P a) (P b))).trans
      (mul_le_mul size cut (length_nonneg _) (by norm_num [grid]))
    have radii : (DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u:ℝ)=workingUpper := by norm_num [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper]
    simp [Form.row,Form.terms,two,Form.upper,d,dot,vsub,radii] at up ⊢
    linarith only [up]
  | pin k i =>
    have hs := (s.band i).pin.rows (band i).1 (band i).2
    dsimp only at hs
    obtain ⟨r0,r1,r2,r3⟩ := hs
    have r4 := (abs_le.mp (band i).2).2
    have r5 := (abs_le.mp (band i).2).1
    fin_cases k <;>
      simp [Form.row,Form.terms,Form.upper,two,pins,DiskCovering.N26.Lower.Candidate.unitAt,Band.pin,grid,DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.PinEnvelope.eps,
        DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.PinEnvelope.tau] at r0 r1 r2 r3 r4 r5 ⊢ <;>
      push_cast at * <;> linarith only [r0,r1,r2,r3,r4,r5]
  | pair i j =>
    simp [Form.row,Form.terms,Form.upper,grid]
    linarith only [pair i j]
  | total neg =>
    have total_value (k : ℝ) : (∑ i,k*(u i-((s.band i).pin.mid:ℝ)))=k*(7-(totalMid s.band:ℝ)) := by
      rw [←Finset.mul_sum,Finset.sum_sub_distrib,sum]
      simp [totalMid]
    let weight : Int := if neg then -grid else grid
    change (((List.finRange 15).map fun i => (zIndex i,weight)).map
      (fun t => (t.2:ℝ)*values P (fun i => u i-(s.band i).pin.mid) t.1)).sum≤_
    rw [List.map_map]
    change ((List.finRange 15).map fun i => (weight:ℝ)*values P
      (fun j => u j-(s.band j).pin.mid) (zIndex i)).sum≤_
    simp only [values_z,←List.ofFn_eq_map,List.sum_ofFn,total_value,Form.upper]
    cases neg
    · simp [weight,grid]
    · simp [weight,grid]
      ring_nf
      exact le_rfl

theorem system_excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
    (s : System) (T : DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.Chart D s.faces) (cap : R≤workingUpper) (ok : s.check=true) : False := by
  obtain ⟨θ,geom,pins,fixed,rods⟩ := DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.CenteredChart.actual T 11 cap
  let a : I → ℝ := fun i => θ i/(2*Real.pi)
  let u := DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.CenteredChart.centered a
  let p : V → Point := fun v => DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.CenteredChart.point T 11 θ v.val
  have ub (i j : I) : u j-u i≤(DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Phase.bound s.mat i j:ℝ) := by
    rw [show u j-u i=a j-a i from DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.CenteredChart.centered_diff _ _ _]
    exact DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Phase.pair T cap θ geom pins s.paths i j
  rcases Bool.or_eq_true_iff.mp ok with neg|checked
  · obtain ⟨i,_,v⟩ := List.any_eq_true.mp neg
    have tiny : (DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Phase.bound s.mat i i:ℝ)<0 := by exact_mod_cast (of_decide_eq_true v : DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Phase.bound s.mat i i<0)
    linarith only [ub i i,tiny]
  obtain ⟨tested,data⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨per,paid⟩ := Bool.and_eq_true_iff.mp data
  have band (i : I) : (s.band i).pin.check=true ∧ |u i-((s.band i).pin.mid:ℝ)|≤((s.band i).pin.width:ℝ) := by
    have ck := List.all_eq_true.mp tested i (List.mem_finRange i)
    obtain ⟨trig,bounds⟩ := Bool.and_eq_true_iff.mp ck
    obtain ⟨lo,hi⟩ := of_decide_eq_true bounds
    have low : ((s.band i).pin.mid:ℝ)-(s.band i).pin.width≤(DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Phase.low s.mat i:ℝ) := by exact_mod_cast lo
    have high : (DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Phase.high s.mat i:ℝ)≤((s.band i).pin.mid:ℝ)+(s.band i).pin.width := by exact_mod_cast hi
    have mid := DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.CenteredChart.center_bounds a (DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Phase.bound s.mat) (fun j k => DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Phase.pair T cap θ geom pins s.paths j k) i
    simp only [DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Phase.low,DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Phase.high] at low high
    push_cast at low high
    exact ⟨trig,abs_le.mpr ⟨by dsimp [u]; linarith only [low,mid.1],by dsimp [u]; linarith only [high,mid.2]⟩⟩
  apply DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.sound _ (fun _ => 2) s.weights paid (values p fun i => u i-(s.band i).pin.mid)
  · intro i
    unfold values
    split_ifs with h h'
    · exact (components _ (norm_nodes T θ _)).1.trans (by norm_num)
    · exact (components _ (norm_nodes T θ _)).2.trans (by norm_num)
    · let j : I := ⟨i.val-160,by omega⟩
      have sz := (of_decide_eq_true (Bool.and_eq_true_iff.mp (band j).1).1).2
      have half : ((s.band j).pin.width:ℝ)≤1/2 := by
        simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr sz
      exact (band j).2.trans (half.trans (by norm_num))
  · intro j
    exact row_holds s p u fixed band (DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.CenteredChart.centered_sum a) ub
      (fun a b => rods a.val b.val) s.rows[j].1
      (List.all_eq_true.mp per _ (Array.getElem_mem_toList j.isLt))

end
end DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.Projection
