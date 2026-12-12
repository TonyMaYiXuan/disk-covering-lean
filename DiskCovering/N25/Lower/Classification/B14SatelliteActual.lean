module

public import DiskCovering.Geometry.Circle.CircleSampleCount
public import DiskCovering.N25.Lower.B14.SatelliteCut

@[expose] public section

namespace DiskCovering.N25.Lower.Classification.B14SatelliteActual
open Root (radius_lt_upper)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.Radial (sqDist_swap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N25.Lower.Classification.B14Satellite DiskCovering.N25.Lower.Classification.B14FaceBudget
open DiskCovering.N25.Lower.Classification.B14SatelliteForm DiskCovering.N25.Lower.Classification.B14OrientedForm
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} {C : Prepared25 ρ} {y : Fin C.m}

def point (S : Run C y) (v : V) : Point :=
  if v.val<14 then C.boundary.switch (B14FaceBudget.Actual.idx S v.val)
  else if v.val<28 then C.center (S.outer (v.val-14)) else C.center S.bridge

private theorem at_Z (S : Run C y) (i : I) :
    point S (Z i)=C.boundary.switch (B14FaceBudget.Actual.idx S i.val) := by simp [point,Z,i.isLt]
private theorem at_O (S : Run C y) (i : I) :
    point S (O i)=C.center (S.outer i.val) := by
  have h0 : ¬14+i.val<14 := by omega
  have h1 : 14+i.val<28 := by omega
  simp [point,O,h0,h1]
private theorem at_X (S : Run C y) : point S X=C.center S.bridge := by simp [point,X]

theorem rotor (S : Run C y) (hB : C.boundary.count=14) (f : Fin C.boundary.count → ℝ) :
    (∑ i:I,f (B14FaceBudget.Actual.idx S i.val))=∑ i,f i := Equiv.sum_comp (B14FaceBudget.Actual.indexing S hB) f

theorem active_anchor (S : Run C y) (hB : C.boundary.count=14) :
    eval (point S) obj = ∑ i, (cross (C.boundary.switch i) (C.boundary.switch (C.boundary.next i))/2 +
      sqDist (C.boundary.switch i) (C.boundary.switch (C.boundary.next i))/5) := by
  rw [obj_eval]
  simp only [at_Z,B14FaceBudget.Actual.next_index S hB]
  exact rotor S hB (fun i =>
    cross (C.boundary.switch i) (C.boundary.switch (C.boundary.next i))/2 +
      sqDist (C.boundary.switch i) (C.boundary.switch (C.boundary.next i))/5)

private theorem outer_total (S : Run C y) (hB : C.boundary.count=14) :
    eval (point S) (cycle O) = ∑ f:VoronoiFace C.center,faceArea C f := by
  rw [cycle_eval,sum_all]
  dsimp only [DiskCovering.Energy.Analytic.CircleAnchorArea.area]
  apply congrArg ((1/2:ℝ)*·)
  change (∑ i:I,cross (point S (O i)) (point S (O (i+1))))=_
  simp only [at_O]
  change (∑ i:I,cross (C.center (C.boundary.owner (B14FaceBudget.Actual.idx S i.val)))
    (C.center (C.boundary.owner (B14FaceBudget.Actual.idx S (i+1:I).val))))=_
  simp only [B14FaceBudget.Actual.next_index S hB]
  exact rotor S hB (fun i => cross (C.center (C.boundary.owner i))
    (C.center (C.boundary.owner (C.boundary.next i))))

private theorem cap_area (S : Run C y) (hy : y∈interiorSites C.center)
    (m : I) (hm : m=2 ∨ m=3) (hs : m.val=S.size) :
    eval (point S) (gap m)=
      (∑ i∈chargedIndices m,faceArea C (edgeFace C (B14FaceBudget.Actual.idx S i.val)))+
      faceArea C (B14FaceBudget.Actual.leftFace S)+faceArea C (B14FaceBudget.Actual.rightFace S) := by
  rw [area_gap m hm _ (C.center y),B14FaceBudget.Actual.left_area S hy,B14FaceBudget.Actual.right_area S hy]
  simp only [at_X,at_O,hs]
  apply congrArg (fun t:ℝ => t+triple (C.center S.bridge) (C.center (S.outer 0)) (C.center y)+
    triple (C.center (S.outer S.size)) (C.center S.bridge) (C.center y))
  apply Finset.sum_congr rfl
  intro i hi
  have hj := prefix_lt m hm hi
  have hlt : i.val<S.size := by rw [←hs]; exact hj
  have bound := S.window_bound
  have hi' : (i+1:I).val=i.val+1 := by change (i.val+1)%14=i.val+1; omega
  rw [hi',B14FaceBudget.Actual.short_area S hy i.val hlt]

theorem radius_budget (C : Prepared25 ρ) : ρ^2≤(R2:ℝ) := by
  have hr : ρ≤239147/1000000 := C.radius_lt.le.trans (radius_lt_upper.le.trans (by norm_num))
  have h := mul_self_le_mul_self C.cover.1 hr
  norm_num [R2,DiskCovering.N25.Lower.Classification.B14Budget.radiusSq,pow_two] at h ⊢; linarith only [h]

theorem physical {S : Run C y} (hB : C.boundary.count=14) (hy : y∈interiorSites C.center)
    (noChord : NoChord C) (hcount : (voronoiFaces C.center).card=34)
    (hface : ∀ f,faceArea C f≤(A:ℝ)) (m : I) (hm : m=2 ∨ m=3) (hs : m.val=S.size) :
    Data m (point S) := by
  classical
  let L : I → ℝ := fun i => faceArea C (edgeFace C (B14FaceBudget.Actual.idx S i.val))
  let D : I → ℝ := fun i => sqDist (point S (O i)) (point S (O (i+1)))
  let T : Finset I := Finset.univ\chargedIndices m
  have leftBound : eval (point S) (left m)≤18*(A:ℝ)+∑ i∈T,L i := by
    have hv := B14FaceBudget.Actual.after_ends S hB hy noChord hcount (A:ℝ) hface
    have hf : (∑ i∈Finset.univ\chargedIndices m,L i)=(∑ i,L i)-∑ i∈chargedIndices m,L i :=
      Finset.sum_sdiff_eq_sub (Finset.subset_univ (chargedIndices m))
    rw [left,eval_append,eval_scale,cap_area S hy m hm hs,outer_total S hB,Rat.cast_neg,Rat.cast_one]
    change _≤18*(A:ℝ)+∑ i∈Finset.univ\chargedIndices m,L i
    rw [hf]
    dsimp only [L]
    linarith only [hv]
  have tCount : T.card=14-m.val := by
    dsimp only [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),prefix_card m hm,
      Finset.card_univ,Fintype.card_fin]
  have tReal : (T.card:ℝ)=14-(m.val:ℝ) := by
    rw [tCount,Nat.cast_sub (by omega : m.val≤14),Nat.cast_ofNat]
  have every (i : I) : L i≤(A:ℝ) := hface _
  have hT := Finset.sum_le_sum (s:=T) (fun i _ => every i)
  rw [Finset.sum_const,nsmul_eq_mul,tReal] at hT
  have hR := radius_budget C
  have side (i : I) : L i-(533/10000)*D i ≤ (5731/5000)*(R2:ℝ) := by
    have hh := side_price C (B14FaceBudget.Actual.idx S i.val)
    dsimp only [D,L]
    simp only [at_O]
    change faceArea C (edgeFace C (B14FaceBudget.Actual.idx S i.val))-(533/10000)*
      sqDist (C.center (C.boundary.owner (B14FaceBudget.Actual.idx S i.val)))
        (C.center (C.boundary.owner (B14FaceBudget.Actual.idx S (i+1:I).val)))≤_
    rw [B14FaceBudget.Actual.next_index S hB]
    linarith only [hh,hR]
  have hSide := Finset.sum_le_sum (s:=T) (fun i _ => side i)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,tReal] at hSide
  have bridge {u v : Fin C.m} (e : VoronoiAdjacent C.center u v) :
      sqDist (C.center v) (C.center u)≤4*(R2:ℝ) := by
    obtain ⟨_,w,hu,hv⟩ := e
    have h := DiskCovering.Geometry.Circle.CircleSampleCount.same_disk_distance (p:=C.center v) (q:=C.center u) (c:=w)
      (r:=ρ) (by simpa only [sqDist_swap] using cell_distance_le C.cover hv)
      (by simpa only [sqDist_swap] using cell_distance_le C.cover hu)
    linarith only [h,hR]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    exact (by simpa only [at_Z,at_O,B14FaceBudget.Actual.idx,B14Satellite.Run.outer] using
      ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.boundary) C.cover (B14FaceBudget.Actual.idx S i.val)).1.trans hR)
  · intro i
    have h := ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.boundary) C.cover (B14FaceBudget.Actual.idx S i.val)).2.trans hR
    rw [←B14FaceBudget.Actual.next_index S hB] at h
    exact (by simpa only [at_Z,at_O,B14FaceBudget.Actual.idx,B14Satellite.Run.outer] using h)
  · intro i
    rw [at_Z]; exact C.boundary.switch_unit _
  · rw [at_X,at_O]
    simpa only [B14Satellite.Run.outer,show (0 : I).val = 0 by rfl,Nat.add_zero] using bridge S.bridge_first
  · rw [at_X,at_O,hs]
    exact bridge S.bridge_last
  · rw [outer_total S hB]
    have hh := Finset.sum_le_sum (s:=(Finset.univ : Finset (VoronoiFace C.center))) (fun f _ => hface f)
    have hf : (Finset.univ:Finset (VoronoiFace C.center)).card=34 := by simpa [VoronoiFace] using hcount
    simpa only [Finset.sum_const,hf,nsmul_eq_mul,Nat.cast_ofNat] using hh
  · linarith only [leftBound,hT]
  · rw [priced_eval]
    change eval (point S) (left m)-(533/10000)*∑i∈T,D i≤_
    linarith only [leftBound,hSide]

theorem exclude {S : Run C y} (hB : C.boundary.count=14) (hy : y∈interiorSites C.center)
    (noChord : NoChord C) (hcount : (voronoiFaces C.center).card=34)
    (hface : ∀ f,faceArea C f≤(A:ℝ))
    (anchor : (359/100:ℝ) < ∑ i, (cross (C.boundary.switch i) (C.boundary.switch (C.boundary.next i))/2 +
      sqDist (C.boundary.switch i) (C.boundary.switch (C.boundary.next i))/5)) : False := by
  have ha : (359/100:ℝ)<eval (point S) obj := by rw [active_anchor S hB]; exact anchor
  have cert := Bool.and_eq_true_iff.mp (B14.SatelliteCut.Block000.row_checked 0)
  rcases S.size_cases with hs | hs
  · exact DiskCovering.N25.Lower.Classification.B14SatelliteForm.exclude cert.1 _ (physical (S:=S) hB hy noChord hcount hface 2 (Or.inl rfl) hs.symm) ha
  · exact DiskCovering.N25.Lower.Classification.B14SatelliteForm.exclude cert.2 _ (physical (S:=S) hB hy noChord hcount hface 3 (Or.inr rfl) hs.symm) ha

end
end DiskCovering.N25.Lower.Classification.B14SatelliteActual
