module

public import DiskCovering.N26.Lower.B16.TrialWindows.Model

@[expose] public section

namespace DiskCovering.N26.Lower.B16.TrialWindows.Residual.B16TrialWindows
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (dot dot_le_length_mul length length_nonneg length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Ring.Residual.B16Ring Ring.Residual.B16Ring.Metric
open Uniform.Residual.B16Uniform Spatial.Residual.B16Spatial B15.K10.Core.Residual.B15TenCore.PinEnvelope DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent Exact.Certificate.CompactStream DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

def values (P : V → Point) (z : I → ℝ) (i : X) : ℝ :=
  if h : i.val<152 then
    let v : V := ⟨i.val/2,by omega⟩
    if i.val%2=0 then (P v).1 else (P v).2
  else z ⟨i.val-152,by omega⟩

@[simp] private theorem values_x (P : V → Point) (z : I → ℝ) (v : V) :
    values P z (xIndex v)=(P v).1 := by
  simp [values,xIndex,show 2*v.val<152 by omega]
@[simp] private theorem values_y (P : V → Point) (z : I → ℝ) (v : V) :
    values P z (yIndex v)=(P v).2 := by
  have idx : (⟨(2*v.val+1)/2,by omega⟩ : V)=v := Fin.ext (by
    change (2*v.val+1)/2=v.val
    omega)
  simp [values,yIndex,show 2*v.val+1<152 by omega,idx]
@[simp] private theorem values_z (P : V → Point) (z : I → ℝ) (i : I) :
    values P z (zIndex i)=z i := by
  simp [values,zIndex,show ¬152+i.val<152 by omega]

private theorem rowValue (r : Row 168) (x : X → ℝ) :
    r.value x=(r.terms.map (fun t => (t.2:ℝ)*x t.1)).sum := by
  obtain ⟨l,b⟩ := r
  induction l with
  | nil => simp [DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.Row.value,DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.Row.coeff]
  | cons t l ih =>
    have step (i : X) : ((⟨t::l,b⟩ : Row 168).coeff i:ℝ)=
        (if t.1=i then (t.2:ℝ) else 0)+((⟨l,b⟩ : Row 168).coeff i:ℝ) := by
      simp only [DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.Row.coeff,List.map_cons,List.sum_cons,Int.cast_add]
      split_ifs <;> simp
    simp only [DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.Row.value,step,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,List.map_cons,List.sum_cons] at ih ⊢
    exact congrArg ((t.2:ℝ)*x t.1+·) ih


variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : Faces}

private theorem joined_distance (T : RealizationOf D fs) (c d : Center) (h : joined fs c d=true) :
    length (vsub (D.center (T.label c)) (D.center (T.label d)))≤2*D.rho := by
  obtain ⟨g,mem,yes⟩ := List.any_eq_true.mp h
  obtain ⟨hc,hd⟩ := of_decide_eq_true yes
  exact same_group T mem hc hd

private theorem Link.distance (r : Link) (T : RealizationOf D fs) (p : Packet) (present : Uniform.Residual.B16Uniform.present p fs=true)
    (cap : R≤workingUpper) (h : r.ok p fs=true) :
    DiskCovering.Geometry.Basic.length (vsub (placement T p r.vertices.1)
      (placement T p r.vertices.2))≤r.length*workingUpper := by
  cases r with
  | pin i b =>
    let walk : List (Bool × Paid) := [(false,.edgePin i b)]
    have pass : follow p (pinIx i) (siteIx (rightSite i b)) walk=true := by
      simp [walk,follow,Uniform.Residual.B16Uniform.endpoints,cornerOK]
    simpa [walk,Link.vertices,Link.length] using
      (road_length T p present cap (pinIx i) (siteIx (rightSite i b)) walk pass)
  | corner j c =>
    let walk : List (Bool × Paid) := [(false,.corner j c)]
    have pass : follow p (faceIx j) (siteIx c) walk=true := by
      simpa [walk,follow,Uniform.Residual.B16Uniform.endpoints,Link.ok] using h
    simpa [walk,Link.vertices,Link.length] using
      (road_length T p present cap (faceIx j) (siteIx c) walk pass)
  | edge c d =>
    obtain ⟨g,mem,yes⟩ := List.any_eq_true.mp h
    obtain ⟨hc,hd⟩ := of_decide_eq_true yes
    have short := same_group T mem hc hd
    simp only [Link.vertices,at_site,Link.length,Nat.cast_ofNat]
    linarith only [short,D.rho_lt.trans_le cap]
  | two c d =>
    obtain ⟨v,_,both⟩ := List.any_eq_true.mp h
    obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp both
    have p := joined_distance T c v f
    have q := joined_distance T v d g
    have tri := length_vsub_triangle (D.center (T.label c)) (D.center (T.label v)) (D.center (T.label d))
    simp only [Link.vertices,at_site,Link.length,Nat.cast_ofNat]
    linarith only [p,q,tri,D.rho_lt.trans_le cap]
  | fan c i =>
    have short := ball_bound T i 1 (of_decide_eq_true h : c∈ball fs i 1)
    simp only [Link.vertices,at_site,at_pin,Link.length,Nat.cast_ofNat]
    rw [length_vsub_swap]
    norm_num1 at short
    linarith only [short,D.rho_lt.trans_le cap]

private theorem row_holds (s : System) (P : V → Point) (u : I → ℝ)
    (pins : ∀ i,P (pinIx i)=DiskCovering.N26.Lower.Candidate.unitAt (2*Real.pi*u i))
    (band : ∀ i,(s.band i).pin.check=true ∧ |u i-((s.band i).pin.mid:ℝ)|≤((s.band i).pin.width:ℝ))
    (sum : (∑ i,u i)=15/2) (pair : ∀i j,(D0:ℝ)*(u j-u i)≤(cost fs i j:ℝ))
    (rod : ∀ l : Link,l.ok s.packet fs=true →
      length (vsub (P l.vertices.1) (P l.vertices.2))≤(l.length:ℝ)*workingUpper)
    (deep : length (P (siteIx (modCenter 25)))≤5*workingUpper-1)
    (r : Form) (allowed : r.valid=true) (fitted : r.fits s.packet fs (closed fs)=true) :
    (r.row s.band).value (values P (fun i => u i-(s.band i).pin.mid))≤((r.row s.band).bound:ℝ) := by
  rw [rowValue]
  apply le_trans (b := (r.upper s.band:ℝ))
  swap
  · exact_mod_cast Int.le_ceil (r.upper s.band)
  have radii : (DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u:ℝ)=workingUpper := by norm_num [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper]
  cases r with
  | rod l d =>
    have short := rod l fitted
    have upper := (dot_le_length_mul d.point (vsub (P l.vertices.1) (P l.vertices.2))).trans
      (mul_le_mul (norm_bound d allowed) short (length_nonneg _) (Nat.cast_nonneg _))
    simp [Form.row,Form.terms,two,Form.upper,Spatial.Residual.B16Spatial.Axis.point,dot,vsub,radii] at upper ⊢
    linarith only [upper]
  | deep d =>
    have upper := (dot_le_length_mul d.point (P (siteIx (modCenter 25)))).trans
      (mul_le_mul (norm_bound d allowed) deep (length_nonneg _) (Nat.cast_nonneg _))
    simpa [Form.row,Form.terms,two,Form.upper,Spatial.Residual.B16Spatial.Axis.point,dot,radii] using upper
  | band k i =>
    have slope : 2*Real.pi≤(rate:ℝ) := by norm_num [rate]; linarith only [Real.pi_lt_d20]
    have hs := (s.band i).pin.rowsWith rate slope (band i).1 (band i).2
    dsimp only at hs
    obtain ⟨r0,r1,r2,r3⟩ := hs
    have r4 := (abs_le.mp (band i).2).2
    have r5 := (abs_le.mp (band i).2).1
    fin_cases k <;>
      simp [Form.row,Form.terms,Form.upper,two,pins,DiskCovering.N26.Lower.Candidate.unitAt,Band.pin,grid,Q,rate,B15.K10.Core.Residual.B15TenCore.PinEnvelope.eps,
        B15.K10.Core.Residual.B15TenCore.PinEnvelope.tau] at r0 r1 r2 r3 r4 r5 ⊢ <;>
      push_cast at * <;> linarith only [r0,r1,r2,r3,r4,r5]
  | pair i j t =>
    have tc : (cost fs i j:ℝ)≤(t:ℝ) := by exact_mod_cast (of_decide_eq_true fitted : cost fs i j≤t)
    have ub := pair i j
    simp [Form.row,Form.terms,Form.upper,grid]
    norm_num [D0] at ub ⊢
    linarith only [ub,tc]
  | total neg =>
    have total_value (k : ℝ) : (∑ i,k*(u i-((s.band i).pin.mid:ℝ)))=k*(15/2-(totalMid s.band:ℝ)) := by
      rw [←Finset.mul_sum,Finset.sum_sub_distrib,sum]
      simp [totalMid]
    let weight : Int := if neg then -grid else grid
    change (((List.finRange 16).map fun i => (zIndex i,weight)).map
      (fun t => (t.2:ℝ)*values P (fun i => u i-(s.band i).pin.mid) t.1)).sum≤_
    rw [List.map_map]
    change ((List.finRange 16).map fun i => (weight:ℝ)*values P
      (fun j => u j-(s.band j).pin.mid) (zIndex i)).sum≤_
    simp only [values_z,←List.ofFn_eq_map,List.sum_ofFn,total_value,Form.upper]
    cases neg
    · simp [weight,grid]
    · simp [weight,grid]
      linarith


theorem system_excludes (s : System) (T : RealizationOf D fs) (cap : R≤workingUpper)
    (deep : length (D.center (T.label (modCenter 25)))≤5*workingUpper-1)
    (w : List Nat) (good : s.check=true) (hit : s.fits w fs=true) : False := by
  obtain ⟨θ,ord,pt⟩ := ordered T cap
  let P := fun v => rotatePoint (gauge θ) (placement T s.packet v)
  let u := phase θ
  obtain ⟨constants,test⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨rows,dual⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨names,rest⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨_,present⟩ := Bool.and_eq_true_iff.mp names
  obtain ⟨bands,yes⟩ := Bool.and_eq_true_iff.mp rest
  have points (i : I) : P (pinIx i)=DiskCovering.N26.Lower.Candidate.unitAt (2*Real.pi*u i) := by
    simpa [P,at_pin,DiskCovering.N26.Lower.Candidate.unitAt,boundaryPoint,u] using rotate_pin T pt i
  have band (i : I) : (s.band i).pin.check=true ∧ |u i-((s.band i).pin.mid:ℝ)|≤((s.band i).pin.width:ℝ) := by
    obtain ⟨lo,hi⟩ := of_decide_eq_true (List.all_eq_true.mp bands i (List.mem_finRange i))
    have lower : ((s.band i).pin.mid:ℝ)-(s.band i).pin.width≤(lowerAngle (closed fs) i:ℝ) := by exact_mod_cast lo
    have upper : (upperAngle (closed fs) i:ℝ)≤((s.band i).pin.mid:ℝ)+(s.band i).pin.width := by exact_mod_cast hi
    have actual := pin_band T cap ord pt i
    exact ⟨List.all_eq_true.mp constants i (List.mem_finRange i),abs_le.mpr
      ⟨by dsimp [u]; linarith only [lower,actual.1],by dsimp [u]; linarith only [upper,actual.2]⟩⟩
  have pair (i j : I) : (D0:ℝ)*(u j-u i)≤(cost fs i j:ℝ) := by
    simpa only [u,phase,add_sub_add_right_eq_sub] using valid T cap ord pt i j
  have rods (l : Link) (fit : l.ok s.packet fs=true) :
      length (vsub (P l.vertices.1) (P l.vertices.2))≤l.length*workingUpper := by
    simpa [P,length_vsub_rotatePoint] using l.distance T s.packet present cap fit
  have hub : length (P (siteIx (modCenter 25)))≤5*workingUpper-1 := by
    simpa only [P,length,sqNorm_rotatePoint,at_site] using deep
  apply DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.sound _ (fun _ => 1) s.weights dual (values P fun i => u i-(s.band i).pin.mid)
  · intro i
    unfold values
    split_ifs with h h'
    · let v : V := ⟨i.val/2,by omega⟩
      have hv : sqNorm (P v)≤1 := by
        simpa only [P,sqNorm_rotatePoint] using placement_in_disk T s.packet v
      simpa only [Nat.cast_one] using (unit_components (P v) hv).1
    · let v : V := ⟨i.val/2,by omega⟩
      have hv : sqNorm (P v)≤1 := by
        simpa only [P,sqNorm_rotatePoint] using placement_in_disk T s.packet v
      simpa only [Nat.cast_one] using (unit_components (P v) hv).2
    · let j : I := ⟨i.val-152,by omega⟩
      have small := of_decide_eq_true (Bool.and_eq_true_iff.mp (band j).1).1
      have half : ((s.band j).pin.width:ℝ)≤1/2 := by
        simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr small.2
      exact (band j).2.trans (half.trans (by norm_num))
  · intro i
    exact row_holds s P u points band (average θ) pair rods hub _ (List.all_eq_true.mp rows _ (by simp))
      (List.all_eq_true.mp yes _ (by simp))

end
end DiskCovering.N26.Lower.B16.TrialWindows.Residual.B16TrialWindows
