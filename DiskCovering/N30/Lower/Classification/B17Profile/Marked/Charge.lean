module

public import DiskCovering.N30.Lower.Classification.B17Profile.Marked.Patch

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Marked.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (flux layer one_face sector sector_on shellTriangles)
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.Classification.ShortCaps
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def bill (x y : Fin D.m) (f : D.Face) :=
  area f upperRadius+((2/3)*angleAt x f-(if f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center x then 0.676 else 0))+
    ((1/3)*angleAt y f-(if f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center y then 0.328 else 0))

theorem central_totals {x y z : Fin D.m} (xy : x≠y) (K : Patch D x y z) (hU : D.rho≤upperRadius) :
    bill D x y K.t≤1.436 ∧ bill D x y K.l≤1.436 ∧ bill D x y K.m≤1.419 ∧ bill D x y K.r≤1.343 := by
  have both {f : D.Face} (a : x∈f.val) (b : y∈f.val) : bill D x y f≤1.436:=by
    have h:=two_prices D hU xy f a b
    simp only [bill,mem_star,a,b,ite_true]
    linarith only [h]
  have mid:=one_prices D hU K.m K.middle.1
  have right:=one_prices D hU K.r K.right.1
  refine ⟨both (by rw [K.central]; simp) (by rw [K.central]; simp),both K.left.1 K.left.2.1,?_,?_⟩
  · simp only [bill,mem_star,K.middle.1,K.middle.2.2,ite_true,ite_false,
      show angleAt y K.m=0 from by simp [angleAt,K.middle.2.2]]
    linarith only [mid.1]
  · simp only [bill,mem_star,K.right.1,K.right.2.2,ite_true,ite_false,
      show angleAt x K.r=0 from by simp [angleAt,K.right.2.2]]
    linarith only [right.2]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem rim {x y : Fin M.diagram.m} (xy : x≠y) (dx : x∈deepSites M.diagram.center)
    (dy : y∈deepSites M.diagram.center) (hall : originalBlock M.root=interiorSites M.diagram.center)
    (free : shellTriangles M.diagram=∅) (i : Fin P.size) :
    let D:=M.diagram
    let f:=P.insideFace i
    let g:=P.outsideFace i
    bill D x y f + (area g upperRadius-(1/2)*sector D (Finset.univ\originalBlock M.root) g)≤2.100 := by
  let D:=M.diagram
  let f:=P.insideFace i
  let g:=P.outsideFace i
  obtain ⟨u,sole⟩:=deep_in_rim M P hall free i
  have eq : sector D (deepSites D.center) f=angleAt u f:=by rw [sector_on,sole,Finset.sum_singleton]
  have h {v : Fin D.m} (hv : v∈deepSites D.center) : v∈f.val ↔ v=u := by
    constructor
    · intro vf; exact Finset.mem_singleton.mp (sole ▸ Finset.mem_inter.mpr ⟨vf,hv⟩)
    · rintro rfl
      have hm : v∈f.val∩deepSites D.center:=by dsimp only [f,D]; rw [sole]; simp
      exact (Finset.mem_inter.mp hm).1
  change bill D x y f + (area g upperRadius-(1/2)*sector D (Finset.univ\originalBlock M.root) g)≤2.100
  by_cases a : x∈f.val
  · have xu:=(h dx).mp a
    have b : y∉f.val:=fun e=>xy (xu.trans ((h dy).mp e).symm)
    have cap:=Path.SeventeenProfile.rim_price_at M P (2/3) 2.776 (fun _ a b=>(pairs a b).1) hall free i
    change area f upperRadius+(2/3)*sector D (deepSites D.center) f+_≤_ at cap
    rw [eq,←xu] at cap
    simp only [bill,mem_star,a,b,ite_true,ite_false,show angleAt y f=0 from by simp [angleAt,b]]
    linarith only [cap]
  by_cases b : y∈f.val
  · have yu:=(h dy).mp b
    have cap:=Path.SeventeenProfile.rim_price_at M P (1/3) 2.428 (fun _ a b=>(pairs a b).2.1) hall free i
    change area f upperRadius+(1/3)*sector D (deepSites D.center) f+_≤_ at cap
    rw [eq,←yu] at cap
    simp only [bill,mem_star,a,b,ite_true,ite_false,show angleAt x f=0 from by simp [angleAt,a]]
    linarith only [cap]
  · have cap:=Path.SeventeenProfile.rim_price_at M P 0 2.100 (fun _ a b=>(pairs a b).2.2) hall free i
    dsimp only at cap
    simp only [zero_mul,add_zero] at cap
    simpa only [bill,mem_star,a,b,ite_false,show angleAt x f=0 from by simp [angleAt,a],
      show angleAt y f=0 from by simp [angleAt,b],mul_zero,sub_zero,add_zero] using cap

include P in
theorem ring_core (hm : M.diagram.m=29) (hb : M.diagram.B=17)
    (hall : originalBlock M.root=interiorSites M.diagram.center) :
    let D:=M.diagram
    let Q:=interiorSites D.center
    7.79*(2*Real.pi)-17*1.6738+Real.pi ≤ (∑ f∈layer D Q 3,area f upperRadius)+
      (∑ f∈layer D Q 2,(area f upperRadius-(1/2)*sector D (Finset.univ\Q) f)) := by
  let D:=M.diagram
  let Q:=interiorSites D.center
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have turn:=flux M P hall
  dsimp only at turn; rw [hall] at turn
  have all:=Outer.SeventeenProfile.layers D (fun f=>area f upperRadius)
  rw [Outer.SeventeenProfile.total] at all
  have low:=Outer.SeventeenProfile.all_paid D (mixed_span_seventeen D hb (by dsimp only [D]; omega) hU) M.root hU
  rw [Outer.SeventeenProfile.total_reserve,hb] at low
  simp only [Outer.SeventeenProfile.earCost,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at low
  have soo:=Finset.sum_le_sum (s:=layer D Q 1) (fun f hf=>one_face D (1/2) ur hU.le hf)
  change (∑ f∈layer D Q 1,(area f upperRadius+(1/2)*sector D Q f))≤∑ f∈layer D Q 1,Outer.SeventeenProfile.H D f at soo
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at soo
  have extra : 0≤((layer D Q 0).card:ℝ)*(51/100):=by positivity
  norm_num [Switch.SeventeenProfile.slope,Switch.SeventeenProfile.offset] at low
  dsimp only
  rw [Finset.sum_sub_distrib,←Finset.mul_sum]
  linarith only [turn,all,low,soo,extra]

end
end DiskCovering.N30.Lower.Classification.B17Profile.Marked.SeventeenProfile
