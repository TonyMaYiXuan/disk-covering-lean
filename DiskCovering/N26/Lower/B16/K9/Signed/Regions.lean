module

public import DiskCovering.N26.Lower.B16.K9.Signed.Objective
public import DiskCovering.N26.Lower.B15.Priced.FaceMap
public import DiskCovering.N26.Lower.B15.Core.CappedStar

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Signed.Residual.B16NineSigned
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length length_sq sqNorm)
open DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Ring.Residual.B16Ring Uniform.Residual.B16Uniform
open Uniform.Residual.B16Uniform.Census DiskCovering.N26.Lower.Candidate HardPairs.Residual.B16HardPairs DiskCovering.N26.Lower.Exact.Kernels.AreaPrice Energy.Schur.Exact.HermitianSchur
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea DiskCovering.Geometry.Radial.RadialNormalization Minimality.OriginalAreaLedger
open B15.Macro.Residual.B15Macro (advanceBefore support_address)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles Minimality.FullRim
open Ring.Residual.B16Ring.Metric
open scoped BigOperators

def shellSite (i : Fin 9) := siteIx (modCenter (16+i.val))
def shellEdges : List (Vertex×Vertex) := List.ofFn fun i : Fin 9 => (shellSite i,shellSite (finRotate 9 i))
def shellUpper : ℚ := 9*(1299038106/10^9)*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u^2

noncomputable def cutIndex {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (A : Frame D.center D.rho D.boundary)
    (cut : Fin A.rim.size) (h : A.rim.size=9) : Fin 9 ≃ Fin A.rim.size :=
  (finCongr h.symm).trans (Equiv.ofBijective (rotateAt cut) (rotateAt_bijective cut))

def outsideForm (w : List Nat) : Terms 76 := (List.finRange 9).flatMap fun (i : Fin 9) =>
  let a := siteIx (modCenter (cyclicPin (advanceBefore w i.val)).val)
  let s := shellSite i
  let t := shellSite ((finRotate 9).symm i)
  [(1/2,.cross a s),(1/2,.cross s t),(1/2,.cross t a)]

def regionForm (w : List Nat) (r : Fin 6) : Terms 76 :=
  if r.val=5 then DiskCovering.N26.Lower.Exact.Kernels.Schur.scale (-1) (cycle shellEdges ++ outsideForm w)
  else if r.val=4 then cycle shellEdges
  else (cycle owners ++ (if 2≤r.val then DiskCovering.N26.Lower.Exact.Kernels.Schur.scale (-1) (cycle shellEdges) else [])) ++
    (if r.val%2=1 then DiskCovering.N26.Lower.Exact.Kernels.Schur.scale (-1) (outsideForm w) else [])

def regionUpper (r : Fin 6) : ℚ :=
  if r.val=5 then -(2059/100)*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u^2
  else if r.val=4 then shellUpper
  else (34-(if 2≤r.val then 9 else 0)-(if r.val%2=1 then 9 else 0):Nat)*(1299038106/10^9)*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u^2

private theorem eval_flat {α : Type} (z : Vertex→Point) (fn : α→Terms 76) (rs : List α) :
    eval z (rs.flatMap fn)=(rs.map (fun i => eval z (fn i))).sum := by
  induction rs with
  | nil => rfl
  | cons i rest ih => rw [List.flatMap_cons,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,ih,List.map_cons,List.sum_cons]

noncomputable section

def radialLimit (v : Fin 25) : ℚ := (1-(if v.val<16 then 1 else 3)*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u)^2
def radialAtom (r : Fin 25 × Nat) : Terms 76 := [(-(r.2:ℚ),.norm (siteIx (modCenter r.1.val)))]
def radialCost (rs : List (Fin 25 × Nat)) : ℚ := (rs.map fun r => -(r.2:ℚ)*radialLimit r.1).sum

theorem radialActual {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9) (cap : R≤workingUpper)
    {fs : Faces} (T : RealizationOf D fs) (lab : T.label=label D A hb cut) (p : Packet) (v : Fin 25) :
    (radialLimit v:ℝ)≤sqNorm (placement T p (siteIx (modCenter v.val))) := by
  rw [at_site,lab,←length_sq]
  by_cases h : v.val<16
  · let i : Anchor := ⟨v.val,h⟩
    have eq := lab_outer D A hb cut i
    change label D A hb cut (modCenter v.val)=_ at eq
    rw [eq]
    have lower := (DiskCovering.N26.Lower.Minimality.owner_bounds_at_cap D.boundary D.normalizedCover (D.rho_lt.trans_le cap).le
      (arcOf D hb (firstOwner (D:=D) A cut) i)).1
    simpa [radialLimit,h,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper,sq] using
      mul_self_le_mul_self (by norm_num [workingUpper] : (0:ℝ)≤1-workingUpper) lower
  · let j := v.val-16
    have hj : j<A.rim.size := by dsimp [j]; have := v.isLt; omega
    have address : 16+j=v.val := by dsimp [j]; omega
    rw [←address,lab_shell D A hb cut (by omega) j hj]
    have lower := DiskCovering.Geometry.CentralPatch.CentralBarrier.shell_far D.covering (Finset.mem_inter.mp (A.rim.vertex_mem (sector A cut j))).2
    have far : 1-3*workingUpper≤length (D.center (A.rim.vertex (sector A cut j))) := by linarith [D.rho_lt.trans_le cap]
    simpa [radialLimit,h,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper,sq] using
      mul_self_le_mul_self (by norm_num [workingUpper] : (0:ℝ)≤1-3*workingUpper) far

theorem radialSum {z : Vertex → Point} (rs : List (Fin 25×Nat))
    (valid : ∀ v : Fin 25,(radialLimit v:ℝ)≤sqNorm (z (siteIx (modCenter v.val)))) :
    eval z (rs.flatMap radialAtom)≤(radialCost rs:ℝ) := by
  induction rs with
  | nil => simp [radialCost,eval]
  | cons r t ih =>
    simp only [List.flatMap_cons,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,radialAtom,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,add_zero,
      radialCost,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_neg,Rat.cast_mul,Rat.cast_natCast] at ih ⊢
    exact add_le_add (mul_le_mul_of_nonpos_left (valid r.1) (neg_nonpos.mpr (Nat.cast_nonneg r.2 : (0:ℝ)≤r.2))) ih



variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9)
  (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
  (cap : R≤workingUpper) {fs : Ring.Residual.B16Ring.Metric.Faces} (T : RealizationOf D fs)
  (lab : T.label=label D A hb cut) (p : Packet)

include s9 lab in
theorem exterior_original :
    eval (placement T p) (outsideForm (word D A hb cut))=exteriorArea D A := by
  let e := cutIndex (D:=D) A cut s9
  let prev := fun i : Fin 9 => (finRotate A.rim.size).symm (e i)
  have nx (i : Fin 9) : e (finRotate 9 i)=finRotate A.rim.size (e i) := by
    change rotateAt cut (finCongr s9.symm (finRotate 9 i))=
      finRotate A.rim.size (rotateAt cut (finCongr s9.symm i))
    rw [DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate,rotateAt_next]
  have pr (i : Fin 9) : e ((finRotate 9).symm i)=prev i := by
    apply (finRotate A.rim.size).injective
    dsimp only [prev]
    rw [←nx,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have rim (i : Fin 9) : placement T p (shellSite i)=D.center (A.rim.vertex (e i)) := by
    rw [shellSite,at_site,lab,lab_shell D A hb cut (by omega) i.val (by omega)]
    rfl
  have own (i : Fin 9) :
      placement T p (siteIx (modCenter (cyclicPin (advanceBefore (word D A hb cut) i.val)).val))=
        D.center (D.boundary.owner (A.supportOwner (prev i))) := by
    rw [at_site,lab,lab_outer,arc_iter]
    congr 2
    exact (support_address D A (Ring.Residual.B16Ring.Winding.step D A hb) (transport D A hb) cut i.val (by have := i.isLt; omega)).symm
  have face (i : Fin 9) :
      let o := placement T p (siteIx (modCenter (cyclicPin (advanceBefore (word D A hb cut) i.val)).val))
      let u := placement T p (shellSite i)
      let v := placement T p (shellSite ((finRotate 9).symm i))
      (1/2:ℝ)*cross o u+(1/2)*cross u v+(1/2)*cross v o=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (A.rim.outsideFace (prev i)) := by
    dsimp only
    rw [own,rim,rim,pr]
    have h := B15.Priced.Residual.B15Priced.outside_wedges (D:=D) A (prev i)
    have nxt : finRotate A.rim.size (prev i)=e i := (finRotate _).apply_symm_apply _
    dsimp only at h
    rw [nxt] at h
    linarith only [h]
  rw [outsideForm,eval_flat]
  simp only [←List.ofFn_eq_map,List.sum_ofFn,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,Rat.cast_ofNat,Rat.cast_div,Rat.cast_one,add_zero]
  calc
    _ = ∑ i : Fin 9,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (A.rim.outsideFace (prev i)) := by
      apply Finset.sum_congr rfl
      intro i _
      simpa [add_assoc] using face i
    _ = exteriorArea D A := (e.trans (finRotate A.rim.size).symm).sum_comp (fun i => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (A.rim.outsideFace i))

include s9 lab in
theorem shell_original : DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area (placement T p) shellEdges=rimArea D A := by
  let e := cutIndex (D:=D) A cut s9
  have v (i : Fin 9) : placement T p (shellSite i)=D.center (A.rim.vertex (e i)) := by
    rw [shellSite,at_site,lab,lab_shell D A hb cut (by omega) i.val (by omega)]
    rfl
  have next (i : Fin 9) : e (finRotate 9 i)=finRotate A.rim.size (e i) := by
    change rotateAt cut (finCongr s9.symm (finRotate 9 i))=
      finRotate A.rim.size (rotateAt cut (finCongr s9.symm i))
    rw [DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate,rotateAt_next]
  simp only [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area,shellEdges,List.map_ofFn,List.sum_ofFn,Function.comp_apply,v,next]
  exact e.sum_comp (fun i => cross (D.center (A.rim.vertex i)) (D.center (A.rim.vertex (finRotate A.rim.size i)))/2)

theorem actual_shell {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (cut : Fin A.rim.size) (s9 : A.rim.size=9) (ten : (originalBlock A.root).card=10)
    (cap : R≤workingUpper) {fs : Faces} (T : RealizationOf D fs) (lab : T.label=label D A hb cut) (p : Packet) :
    area (placement T p) shellEdges≤(shellUpper:ℝ) := by
  let e := cutIndex (D:=D) A cut s9
  have v (i : Fin 9) : placement T p (shellSite i)=D.center (A.rim.vertex (e i)) := by
    rw [shellSite,at_site,lab,lab_shell D A hb cut (by omega) i.val (by omega)]
    rfl
  have next (i : Fin 9) : e (finRotate 9 i)=finRotate A.rim.size (e i) := by
    change rotateAt cut (finCongr s9.symm (finRotate 9 i))=
      finRotate A.rim.size (rotateAt cut (finCongr s9.symm i))
    rw [DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate,rotateAt_next]
  have eq : area (placement T p) shellEdges=rimArea D A := by
    simp only [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area,shellEdges,List.map_ofFn,List.sum_ofFn,Function.comp_apply,v,next]
    exact e.sum_comp (fun i => cross (D.center (A.rim.vertex i)) (D.center (A.rim.vertex (finRotate A.rim.size i)))/2)
  rw [eq]
  have euler := core_euler D A
  have k : (core D A).card=9 := by omega
  have cost := shell_area_cost D A
  rw [k] at cost
  have rt : Real.sqrt 3≤(1732050808:ℝ)/10^9 := by apply Real.sqrt_le_iff.mpr; norm_num
  have hA : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A≤(1299038106:ℝ)/10^9 := by unfold DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A; linarith only [rt]
  have rad := mul_self_le_mul_self D.radius_nonneg (D.rho_lt.le.trans cap)
  have use := mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ)≤9))
    (show D.rho^2≤workingUpper^2 by simpa only [sq] using rad) (sq_nonneg _) (by norm_num)
  exact cost.trans (by simpa [shellUpper,workingUpper,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u] using use)


include hm hb ten s9 cap in
theorem remaining_cost (rim ext : Bool) :
    ownerArea D-(if rim then rimArea D A else 0)-(if ext then exteriorArea D A else 0)≤
    ((34-(if rim then 9 else 0)-(if ext then 9 else 0):Nat):ℝ)*(1299038106/10^9)*workingUpper^2 := by
  let F := selected D A rim ext
  have H := Finset.sum_le_sum (s:=Finset.univ \ F) (fun f _ => face_area_le D f)
  have total : ownerArea D=∑ f : D.Face,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f := DiskCovering.N26.Lower.Minimality.owner_shoelace_eq_faces D.boundary D.normalizedCover D.rho_half
  have split := Finset.sum_sdiff (f:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area) (Finset.subset_univ F)
  have ct := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.face_count D.boundary D.normalizedCover D.rho_half
  change (voronoiFaces D.center).card+D.B+2=2*D.m at ct
  have card : Fintype.card D.Face=34 := by change Fintype.card {f // f∈voronoiFaces D.center}=34; rw [Fintype.card_coe]; omega
  have euler := core_euler D A
  have coreCount : (core D A).card=9 := by omega
  rw [Finset.sum_const,Finset.card_sdiff_of_subset (Finset.subset_univ F),Finset.card_univ,card] at H
  dsimp only [F] at H split
  rw [selected_card,coreCount,s9,nsmul_eq_mul] at H
  rw [selected_area] at split
  have rad : D.rho^2≤workingUpper^2 := by simpa only [sq] using mul_self_le_mul_self D.radius_nonneg (D.rho_lt.le.trans cap)
  have rt : Real.sqrt 3≤(1732050808:ℝ)/10^9 := by apply Real.sqrt_le_iff.mpr; norm_num
  have Amax : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A*D.rho^2≤(1299038106/10^9)*workingUpper^2 := by
    apply mul_le_mul _ rad (sq_nonneg _) (by norm_num)
    unfold DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A
    linarith only [rt]
  rw [total]
  cases rim <;> cases ext <;> norm_num at H split ⊢ <;> linarith only [H,split,Amax]

include hm hb ten s9 cap full lab in
theorem region_valid (i : Fin 6) :
    eval (placement T p) (regionForm (word D A hb cut) i)≤(regionUpper i:ℝ) := by
  have a := actual_owners T p
  have s := shell_original D A hb cut s9 T lab p
  have ex := exterior_original D A hb cut s9 T lab p
  have shell := actual_shell D A hb cut s9 ten cap T lab p
  have pos := sq_pos_of_pos workingUpper_pos
  have lower := DiskCovering.N26.Lower.Residual.Star.full_pool_lower D cap A (by omega) full
  rw [hb,B15.Core.Residual.B15Core.pool_area D A] at lower
  have demand : (2059/100:ℝ)*workingUpper^2≤rimArea D A+exteriorArea D A := by
    apply (le_div_iff₀ pos).mp
    simp only [Nat.cast_ofNat] at lower
    linarith only [lower,Real.pi_gt_d20]
  have c00 := remaining_cost D A hm hb s9 ten cap false false
  have c01 := remaining_cost D A hm hb s9 ten cap false true
  have c10 := remaining_cost D A hm hb s9 ten cap true false
  have c11 := remaining_cost D A hm hb s9 ten cap true true
  fin_cases i <;> norm_num [regionForm,regionUpper,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale,cycle_sound,eval,
    s,ex,a,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper] at * <;>
    first | linarith only [shell,demand] | linarith only [c00] | linarith only [c01] |
      linarith only [c10] | linarith only [c11]

end
end DiskCovering.N26.Lower.B16.K9.Signed.Residual.B16NineSigned
