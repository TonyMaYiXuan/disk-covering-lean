module

public import DiskCovering.N26.Lower.B16.Bare.Prices
public import DiskCovering.N26.Lower.B15.Priced.FaceMap
public import DiskCovering.N26.Lower.B15.Core.CappedStar

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Bare.Residual.B16Bare
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral Ring.Residual.B16Ring Uniform.Residual.B16Uniform
open Uniform.Residual.B16Uniform.Census DiskCovering.N26.Lower.Candidate HardPairs.Residual.B16HardPairs DiskCovering.N26.Lower.Exact.Kernels.AreaPrice Energy.Schur.Exact.HermitianSchur
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea DiskCovering.Geometry.Radial.RadialNormalization Minimality.OriginalAreaLedger
open B15.Macro.Residual.B15Macro (advanceBefore support_address)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles Minimality.FullRim
open scoped BigOperators

def outsideForm (w : List Nat) : Terms 76 := (List.finRange 8).flatMap fun (i : Fin 8) =>
  let a := siteIx (modCenter (cyclicPin (advanceBefore w i.val)).val)
  let s := shellSite i
  let t := shellSite ((finRotate 8).symm i)
  [(1/2,.cross a s),(1/2,.cross s t),(1/2,.cross t a)]

def regionForm (w : List Nat) (r : Fin 6) : Terms 76 :=
  if r.val=5 then DiskCovering.N26.Lower.Exact.Kernels.Schur.scale (-1) (cycle shellEdges ++ outsideForm w)
  else if r.val=4 then cycle shellEdges
  else (cycle owners ++ (if 2≤r.val then DiskCovering.N26.Lower.Exact.Kernels.Schur.scale (-1) (cycle shellEdges) else [])) ++
    (if r.val%2=1 then DiskCovering.N26.Lower.Exact.Kernels.Schur.scale (-1) (outsideForm w) else [])

def regionUpper (r : Fin 6) : ℚ :=
  if r.val=5 then -(2059/100)*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u^2
  else if r.val=4 then shellUpper
  else (34-(if 2≤r.val then 10 else 0)-(if r.val%2=1 then 8 else 0):Nat)*(1299038106/10^9)*DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u^2

private theorem eval_flat {α : Type} (z : Vertex→Point) (fn : α→Terms 76) (rs : List α) :
    eval z (rs.flatMap fn)=(rs.map (fun i => eval z (fn i))).sum := by
  induction rs with
  | nil => rfl
  | cons i rest ih => rw [List.flatMap_cons,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,ih,List.map_cons,List.sum_cons]

noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s8 : A.rim.size=8)
  (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
  (cap : R≤workingUpper) {fs : Ring.Residual.B16Ring.Metric.Faces} (T : RealizationOf D fs)
  (lab : T.label=label D A hb cut) (p : Packet)

include s8 lab in
theorem exterior_original :
    eval (placement T p) (outsideForm (word D A hb cut))=exteriorArea D A := by
  let e := cutIndex (D:=D) A cut s8
  let prev := fun i : Fin 8 => (finRotate A.rim.size).symm (e i)
  have nx (i : Fin 8) : e (finRotate 8 i)=finRotate A.rim.size (e i) := by
    change rotateAt cut (finCongr s8.symm (finRotate 8 i))=
      finRotate A.rim.size (rotateAt cut (finCongr s8.symm i))
    rw [DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate,rotateAt_next]
  have pr (i : Fin 8) : e ((finRotate 8).symm i)=prev i := by
    apply (finRotate A.rim.size).injective
    dsimp only [prev]
    rw [←nx,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have rim (i : Fin 8) : placement T p (shellSite i)=D.center (A.rim.vertex (e i)) := by
    rw [shellSite,at_site,lab,lab_shell D A hb cut (by omega) i.val (by omega)]
    rfl
  have own (i : Fin 8) :
      placement T p (siteIx (modCenter (cyclicPin (advanceBefore (word D A hb cut) i.val)).val))=
        D.center (D.boundary.owner (A.supportOwner (prev i))) := by
    rw [at_site,lab,lab_outer,arc_iter]
    congr 2
    exact (support_address D A (Ring.Residual.B16Ring.Winding.step D A hb) (transport D A hb) cut i.val (by have := i.isLt; omega)).symm
  have face (i : Fin 8) :
      let o := placement T p (siteIx (modCenter (cyclicPin (advanceBefore (word D A hb cut) i.val)).val))
      let u := placement T p (shellSite i)
      let v := placement T p (shellSite ((finRotate 8).symm i))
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
    _ = ∑ i : Fin 8,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (A.rim.outsideFace (prev i)) := by
      apply Finset.sum_congr rfl
      intro i _
      simpa [add_assoc] using face i
    _ = exteriorArea D A := (e.trans (finRotate A.rim.size).symm).sum_comp (fun i => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (A.rim.outsideFace i))

include s8 lab in
theorem shell_original : DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area (placement T p) shellEdges=rimArea D A := by
  let e := cutIndex (D:=D) A cut s8
  have v (i : Fin 8) : placement T p (shellSite i)=D.center (A.rim.vertex (e i)) := by
    rw [shellSite,at_site,lab,lab_shell D A hb cut (by omega) i.val (by omega)]
    rfl
  have next (i : Fin 8) : e (finRotate 8 i)=finRotate A.rim.size (e i) := by
    change rotateAt cut (finCongr s8.symm (finRotate 8 i))=
      finRotate A.rim.size (rotateAt cut (finCongr s8.symm i))
    rw [DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate,rotateAt_next]
  simp only [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area,shellEdges,List.map_ofFn,List.sum_ofFn,Function.comp_apply,v,next]
  exact e.sum_comp (fun i => cross (D.center (A.rim.vertex i)) (D.center (A.rim.vertex (finRotate A.rim.size i)))/2)

include hm hb ten s8 cap in
theorem remaining_cost (rim ext : Bool) :
    ownerArea D-(if rim then rimArea D A else 0)-(if ext then exteriorArea D A else 0)≤
    ((34-(if rim then 10 else 0)-(if ext then 8 else 0):Nat):ℝ)*(1299038106/10^9)*workingUpper^2 := by
  let F := selected D A rim ext
  have H := Finset.sum_le_sum (s:=Finset.univ \ F) (fun f _ => face_area_le D f)
  have total : ownerArea D=∑ f : D.Face,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f := DiskCovering.N26.Lower.Minimality.owner_shoelace_eq_faces D.boundary D.normalizedCover D.rho_half
  have split := Finset.sum_sdiff (f:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area) (Finset.subset_univ F)
  have ct := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.face_count D.boundary D.normalizedCover D.rho_half
  change (voronoiFaces D.center).card+D.B+2=2*D.m at ct
  have card : Fintype.card D.Face=34 := by change Fintype.card {f // f∈voronoiFaces D.center}=34; rw [Fintype.card_coe]; omega
  have euler := core_euler D A
  have coreCount : (core D A).card=10 := by omega
  rw [Finset.sum_const,Finset.card_sdiff_of_subset (Finset.subset_univ F),Finset.card_univ,card] at H
  dsimp only [F] at H split
  rw [selected_card,coreCount,s8,nsmul_eq_mul] at H
  rw [selected_area] at split
  have rad : D.rho^2≤workingUpper^2 := by simpa only [sq] using mul_self_le_mul_self D.radius_nonneg (D.rho_lt.le.trans cap)
  have rt : Real.sqrt 3≤(1732050808:ℝ)/10^9 := by apply Real.sqrt_le_iff.mpr; norm_num
  have Amax : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A*D.rho^2≤(1299038106/10^9)*workingUpper^2 := by
    apply mul_le_mul _ rad (sq_nonneg _) (by norm_num)
    unfold DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A
    linarith only [rt]
  rw [total]
  cases rim <;> cases ext <;> norm_num at H split ⊢ <;> linarith only [H,split,Amax]

include hm hb ten s8 cap full lab in
theorem region_valid (i : Fin 6) :
    eval (placement T p) (regionForm (word D A hb cut) i)≤(regionUpper i:ℝ) := by
  have a := actual_owners T p
  have s := shell_original D A hb cut s8 T lab p
  have ex := exterior_original D A hb cut s8 T lab p
  have shell := actual_shell D A hb cut s8 ten cap T lab p
  have pos := sq_pos_of_pos workingUpper_pos
  have lower := DiskCovering.N26.Lower.Residual.Star.full_pool_lower D cap A (by omega) full
  rw [hb,B15.Core.Residual.B15Core.pool_area D A] at lower
  have demand : (2059/100:ℝ)*workingUpper^2≤rimArea D A+exteriorArea D A := by
    apply (le_div_iff₀ pos).mp
    simp only [Nat.cast_ofNat] at lower
    linarith only [lower,Real.pi_gt_d20]
  have c00 := remaining_cost D A hm hb s8 ten cap false false
  have c01 := remaining_cost D A hm hb s8 ten cap false true
  have c10 := remaining_cost D A hm hb s8 ten cap true false
  have c11 := remaining_cost D A hm hb s8 ten cap true true
  fin_cases i <;> norm_num [regionForm,regionUpper,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_scale,cycle_sound,eval,
    s,ex,a,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.u,workingUpper] at * <;>
    first | linarith only [shell,demand] | linarith only [c00] | linarith only [c01] |
      linarith only [c10] | linarith only [c11]

end
end DiskCovering.N26.Lower.B16.Bare.Residual.B16Bare
