module

public import DiskCovering.N26.Lower.B16.K9.Stars.Fields

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Stars.Residual.B16NineStars
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Basic (dot dot_le_length_mul length length_nonneg length_vsub_swap vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Classification Classification.ActualCentral Classification.Uniform DiskCovering.N26.Lower.Candidate Candidate.Response DiskCovering.Geometry.UnitDiskVoronoi
open Caps.Residual.B16Caps.Fans Uniform.Residual.B16Uniform Uniform.Residual.B16Uniform.Census Ring.Residual.B16Ring Ring.Residual.B16Ring.Metric DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Exact.Root.IntegerDifferenceClosure B15.K10.Core.Residual.B15TenCore.PinEnvelope DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (s : System) (T : RealizationOf D s.faces)

private theorem pin_row (θ : Anchor → ℝ) (pins : ∀i,q T i=unitAt (θ i))
    (bands : GoodBands s θ) (k : Fin 6) (i : Anchor) :
    ((Form.pin k i).row s).value (fields s T θ)≤(((Form.pin k i).row s).bound:ℝ) := by
  let b := s.band i
  have h := b.pin.rows (bands i).1 (bands i).2
  dsimp only at h
  obtain ⟨h0,h1,h2,h3⟩ := h
  have h4 := (abs_le.mp (bands i).2).2
  have h5 := (abs_le.mp (bands i).2).1
  have w := Int.le_ceil ((grid:ℚ)*b.pin.width)
  have e := Int.le_ceil ((grid:ℚ)*b.pin.tangentError)
  have wr : (grid:ℝ)*(b.pin.width:ℝ)≤(⌈(grid:ℚ)*b.pin.width⌉:ℝ) := by exact_mod_cast w
  have er : (grid:ℝ)*(b.pin.tangentError:ℝ)≤(⌈(grid:ℚ)*b.pin.tangentError⌉:ℝ) := by exact_mod_cast e
  have pp := Spatial.Residual.B16Spatial.pinned s.packet T pins i
  rw [rowEval]
  fin_cases k <;>
    simp [Form.row,terms,pp,boundaryPoint,offset,b,
      B15.K10.Core.Residual.B15TenCore.Projection.Band.pin,B15.K10.Core.Residual.B15TenCore.Projection.grid,grid,eps,tau] at h0 h1 h2 h3 h4 h5 wr er ⊢ <;>
    linarith only [h0,h1,h2,h3,h4,h5,wr,er]

private theorem pair_bound (cap : R≤workingUpper) (θ : Anchor → ℝ) (ord : PhysicalGaps θ)
    (pins : ∀i,q T i=unitAt (θ i)) (i j : Anchor) :
    phase θ j-phase θ i≤((matrixGet D0 s.mat i j:ℚ)/D0:ℚ) := by
  have v := valid T cap ord pins i j
  simp only [phase,add_sub_add_right_eq_sub]
  change (D0:ℝ)*(θ j/(2*Real.pi)-θ i/(2*Real.pi))≤(matrixGet D0 s.mat i j:ℝ) at v
  push_cast
  apply (le_div_iff₀ (show 0<(D0:ℝ) by norm_num [D0])).mpr
  simpa only [mul_comm] using v

private theorem phase_rows (cap : R≤workingUpper) (θ : Anchor → ℝ) (ord : PhysicalGaps θ)
    (pins : ∀i,q T i=unitAt (θ i)) (i j : Anchor) :
    ((Form.pair i j).row s).value (fields s T θ)≤(((Form.pair i j).row s).bound:ℝ) := by
  rw [rowEval]
  simp only [Form.row,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,field_z,offset,add_zero,
    Int.cast_neg,neg_mul]
  let budget : ℚ := (grid:ℚ)*((matrixGet D0 s.mat i j:ℚ)/D0-(s.band j).pin.mid+(s.band i).pin.mid)
  have up : (budget:ℝ)≤(⌈budget⌉:ℝ) := by exact_mod_cast Int.le_ceil budget
  apply le_trans _ up
  have bound := pair_bound s T cap θ ord pins i j
  simp only [budget,Rat.cast_mul,Rat.cast_intCast,Rat.cast_sub,Rat.cast_add]
  norm_num [grid] at bound ⊢
  linarith only [bound]

private theorem total_row (θ : Anchor → ℝ) (neg : Bool) :
    ((Form.total neg).row s).value (fields s T θ)≤(((Form.total neg).row s).bound:ℝ) := by
  rw [rowEval]
  have total (k : ℝ) : (∑ i : Anchor,k*(offset s θ i))=k*(15/2-(s.mid:ℝ)) := by
    simp only [offset,←Finset.mul_sum,Finset.sum_sub_distrib,average]
    simp [System.mid]
  let weight : ℤ := if neg then -grid else grid
  let budget : ℚ := (grid:ℚ)*(if neg then s.mid-15/2 else 15/2-s.mid)
  change (((List.finRange 16).map fun i => (zCoord i,weight)).map
    (fun z => (z.2:ℝ)*fields s T θ z.1)).sum≤(⌈budget⌉:ℝ)
  rw [List.map_map]
  change ((List.finRange 16).map fun i => (weight:ℝ)*fields s T θ (zCoord i)).sum≤_
  simp only [field_z,←List.ofFn_eq_map,List.sum_ofFn,total]
  have up : (budget:ℝ)≤(⌈budget⌉:ℝ) := by exact_mod_cast Int.le_ceil budget
  apply le_trans _ up
  cases neg
  · simp [weight,budget,grid]
  · simp [weight,budget,grid]
    linarith

private theorem edge_mem (bounds : s.edges.all (fun e => decide (e.2∈adjacentLabels s.faces e.1))=true)
    {e : EdgeIx} (h : e.val<s.edges.size) :
    (s.edge e).2∈adjacentLabels s.faces (s.edge e).1 := by
  simpa only [System.edge,Array.getElem?_eq_getElem h,Option.getD_some] using
    (of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp bounds _ (Array.getElem_mem h)) :
      s.edges[e.val].2∈adjacentLabels s.faces s.edges[e.val].1)

private theorem support_row (θ : Anchor → ℝ) (e : EdgeIx) (k : Fin 48)
    (ok : (Form.dir e k).edgesOK s=true) :
    ((Form.dir e k).row s).value (fields s T θ)≤(((Form.dir e k).row s).bound:ℝ) := by
  let a := Spatial.Residual.B16Spatial.axes k
  let A := Spatial.Residual.B16Spatial.position s.packet T θ
  let p := A (siteIx (s.edge e).1)
  let q := A (siteIx (s.edge e).2)
  have length_eq : length (vsub p q)=gap s T e := by
    let placed : RealizationOf D s.packet.faces := T
    have base := length_vsub_rotatePoint (gauge θ)
      (Uniform.Residual.B16Uniform.placement placed s.packet.packet (siteIx (s.edge e).1))
      (Uniform.Residual.B16Uniform.placement placed s.packet.packet (siteIx (s.edge e).2))
    change length (vsub p q)=_ at base
    rw [base]
    unfold gap
    rw [Uniform.Residual.B16Uniform.at_site placed s.packet.packet (s.edge e).1,
      Uniform.Residual.B16Uniform.at_site placed s.packet.packet (s.edge e).2]
    exact length_vsub_swap _ _
  have estimate := (dot_le_length_mul a.point (vsub p q)).trans
    (mul_le_mul_of_nonneg_right (Spatial.Residual.B16Spatial.norm_bound a (Bool.and_eq_true_iff.mp ok).2)
      (length_nonneg _))
  rw [length_eq] at estimate
  rw [rowEval]
  simp only [Form.row,terms,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
    List.sum_nil,field_x,field_y,field_d,Int.cast_neg,Int.cast_natCast,add_zero]
  dsimp only [a,Spatial.Residual.B16Spatial.Axis.point,p,q,A,dot,vsub] at estimate
  norm_num1
  nlinarith only [estimate]

private theorem sum_row (A : Frame D.center D.rho D.boundary) (hm : D.m=26) (hb : D.B=16)
    (full : originalBlock A.root=interiorSites D.center) (cap : R≤workingUpper)
    (inj : Function.Injective (T.label ∘ centerLabel))
    (onto : Finset.univ.image (T.label ∘ centerLabel)=originalBlock A.root)
    (shapes : ∀f∈s.faces,f.card=3) (θ : Anchor → ℝ) (v : Label)
    (ok : (Form.star v).edgesOK s=true) :
    ((Form.star v).row s).value (fields s T θ)≤(((Form.star v).row s).bound:ℝ) := by
  obtain ⟨cnt,found⟩ := Bool.and_eq_true_iff.mp ok
  have turn := all_stars D A hm hb full cap T inj onto (of_decide_eq_true cnt) shapes v
  let i := centerLabel v
  have equal (j : Center) (hj : j∈adjacentLabels s.faces i) :
      footprint s T (s.edgeFor i j)=angle T i j := by
    have p := of_decide_eq_true (List.all_eq_true.mp found j (List.mem_finRange j)) hj
    rcases p with same|rev
    · change s.edge (s.edgeFor i j)=(i,j) at same
      rw [footprint,same]
    · change s.edge (s.edgeFor i j)=(j,i) at rev
      simp only [footprint,rev,angle_swap T i j]
  let f : Center → ℝ := fun j => angle T i j
  have termsEq :
      ((((List.finRange 26).filter fun j => decide (j∈adjacentLabels s.faces i))).map
        (fun j => (-grid:ℝ)*footprint s T (s.edgeFor i j))).sum =
      (∑ j : Center,(-grid:ℝ)*f j) := by
    have convertList (l : List Center) :
        ((l.filter fun j => decide (j∈adjacentLabels s.faces i)).map
          (fun j => (-grid:ℝ)*footprint s T (s.edgeFor i j))).sum =
        (l.map (fun j => (-grid:ℝ)*f j)).sum := by
      induction l with
      | nil => rfl
      | cons j l ih =>
        by_cases hj : j∈adjacentLabels s.faces i
        · have same : footprint s T (s.edgeFor i j)=f j := equal j hj
          simp only [List.filter_cons,decide_eq_true hj,ite_true,List.map_cons,List.sum_cons,same,ih]
        · have zeroAngle : f j=0 := by simp [f,angle,hj]
          simp only [List.filter_cons,decide_eq_false hj,Bool.false_eq_true,ite_false,List.map_cons,
            List.sum_cons,zeroAngle,mul_zero,zero_add,ih]
    rw [convertList]
    simp only [←List.ofFn_eq_map,List.sum_ofFn]
  rw [rowEval]
  simp only [Form.row,List.map_map,Function.comp_def,field_a,Int.cast_neg]
  change _≤(-grid:ℝ)
  rw [termsEq,←Finset.mul_sum]
  have neg : (-grid:ℝ)≤0 := by norm_num [grid]
  have h := mul_le_mul_of_nonpos_left turn neg
  simpa only [mul_one,f,i] using h

theorem excludes (A : Frame D.center D.rho D.boundary) (hm : D.m=26) (hb : D.B=16)
    (full : originalBlock A.root=interiorSites D.center) (cap : R≤workingUpper)
    (inj : Function.Injective (T.label ∘ centerLabel))
    (onto : Finset.univ.image (T.label ∘ centerLabel)=originalBlock A.root)
    (checked : s.valid=true) : False := by
  obtain ⟨head,body⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨_,shape⟩ := Bool.and_eq_true_iff.mp head
  obtain ⟨test,body⟩ := Bool.and_eq_true_iff.mp body
  obtain ⟨edges,rest⟩ := Bool.and_eq_true_iff.mp body
  obtain ⟨each,paid⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨θ,ord,pins⟩ := ordered T cap
  have bi (i : Anchor) := List.all_eq_true.mp test i (List.mem_finRange i)
  have bands : GoodBands s θ := by
    intro i
    obtain ⟨trig,lower⟩ := Bool.and_eq_true_iff.mp (bi i)
    obtain ⟨lo,hi⟩ := of_decide_eq_true lower
    have l : ((s.band i).pin.mid:ℝ)-(s.band i).pin.width≤(lowerAngle s.mat i:ℝ) := by exact_mod_cast lo
    have h : (upperAngle s.mat i:ℝ)≤((s.band i).pin.mid:ℝ)+(s.band i).pin.width := by exact_mod_cast hi
    have bb : (lowerAngle s.mat i:ℝ)≤phase θ i ∧ phase θ i≤(upperAngle s.mat i:ℝ) :=
      pin_band T cap ord pins i
    exact ⟨trig,abs_le.mpr ⟨by dsimp [offset]; linarith only [bb.1,l],by dsimp [offset]; linarith only [bb.2,h]⟩⟩
  apply DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.sound _ (fun _ => 1) s.weights paid (fields s T θ)
  · simpa only [Nat.cast_one] using field_box s T cap θ bands edges
  intro j
  have good : s.rows[j].1.edgesOK s=true := List.all_eq_true.mp each _ (Array.getElem_mem_toList j.isLt)
  change (s.rows[j].1.row s).value (fields s T θ)≤((s.rows[j].1.row s).bound:ℝ)
  generalize s.rows[j].1 = r at good ⊢
  cases r with
  | rod rod k =>
    have existing := Spatial.Residual.B16Spatial.row_valid s.packet T cap ord pins (.rod rod (Spatial.Residual.B16Spatial.axes k)) good
    simpa only [Form.row,rowEval,List.map_map,Function.comp_def,field_lift] using existing
  | pin k i => exact pin_row s T θ pins bands k i
  | pair i j => exact phase_rows s T cap θ ord pins i j
  | total neg => exact total_row s T θ neg
  | dir e k => exact support_row s T θ e k good
  | tangent e k =>
    have active := edge_mem s edges (e:=e) (of_decide_eq_true good)
    have lin := (tariff k).holds cap T (label_injective D A full T inj onto) active (tariff_ok k)
    simpa only [Form.row,rowEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      field_d,field_a,gap,footprint] using lin
  | box e k =>
    have a := angle_box T (s.edge e).1 (s.edge e).2
    have d : 0≤gap s T e := length_nonneg _
    fin_cases k <;> simp [Form.row,rowEval,grid,footprint] <;> linarith only [a.1,a.2,d]
  | star v =>
    exact sum_row s T A hm hb full cap inj onto
      (fun f h => of_decide_eq_true (List.all_eq_true.mp shape f h)) θ v good

end
end DiskCovering.N26.Lower.B16.K9.Stars.Residual.B16NineStars
