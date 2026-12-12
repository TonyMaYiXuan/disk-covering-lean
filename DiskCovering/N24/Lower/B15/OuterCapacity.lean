module

public import DiskCovering.N24.Lower.B15.OuterPartition
public import DiskCovering.N24.Lower.B14.FacePrices
meta import DiskCovering.N24.Lower.B15.OuterPartition
meta import DiskCovering.N24.Lower.B14.FacePrices

@[expose] public section

namespace DiskCovering.N24.Lower.B15.OuterCapacity
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B14 B14.OwnerFan B14.M23Ledger DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open B13.OriginalTriangle DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea DiskCovering.N24.Lower.B15.OuterPartition DiskCovering.N24.Lower.B15.OuterPrices
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)
variable (H : ActualLayer D C)

private theorem allAngles {f : D.Face} (hf : f.val⊆interiorSites D.center) :
    innerAngle D f=Real.pi := by
  let a:=f.labels 0
  let b:=f.labels 1
  let c:=f.labels 2
  have ab : a≠b := f.labels.injective.ne (by decide)
  have ac : a≠c := f.labels.injective.ne (by decide)
  have bc : b≠c := f.labels.injective.ne (by decide)
  have F:=B14.M23Ledger.shape D (f.labels_mem 0) (f.labels_mem 1) (f.labels_mem 2) ab ac bc
  rw [local_angle D F ab ac bc,ite_eq_left (hf (f.labels_mem 0)),ite_eq_left (hf (f.labels_mem 1)),ite_eq_left (hf (f.labels_mem 2))]
  simpa only [add_assoc] using sum_angles D.normalizedCover F ab ac bc

include H in
private theorem mixedAngles (p : positions D C) :
    innerAngle D (face D C p)=corner (face D C p) (C.rim.vertex p.1) := by
  let u:=(ends D C H p).1
  let v:=(ends D C H p).2
  obtain ⟨F,E⟩:=labels D C H p
  have side:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners D.normalizedCover (face D C p) E
  have internal:=originalBlock_subset C.root (Finset.mem_inter.mp (C.rim.vertex_mem p.1)).1
  have out (i : Fin D.B) : D.boundary.owner i∉interiorSites D.center :=
    fun h=>mem_interiorSites.mp h (D.boundary.owner_boundary i)
  have diff (i : Fin D.B) : C.rim.vertex p.1≠D.boundary.owner i := fun eq=>out i (eq ▸ internal)
  obtain ⟨_,_,_,_,ne,_⟩:=side
  rw [local_angle D F (diff u) (diff v) ne,ite_eq_left internal,ite_eq_right (out u),ite_eq_right (out v)]
  ring

private theorem pureAngles {f : D.Face} (hf : f∈B16.FanCount.pure D) : innerAngle D f=0 := by
  apply Finset.sum_eq_zero
  intro v hv
  apply dite_eq_right
  intro m
  have hit : v∈B16.FanCount.marks D f := Finset.mem_filter.mpr ⟨m,hv⟩
  rw [(Finset.mem_filter.mp hf).2] at hit
  exact Finset.notMem_empty _ hit

include H in
theorem coreCard : (Circle.CoreLabels.original D C).card=8 := by
  have h:=H.faces
  rw [H.shells] at h
  change (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces D.center (originalBlock C.root)).card=8
  rw [DiskCovering.N24.Lower.B14.central_face_card]
  omega

include H in
theorem angle_balance (hb : D.B=15) (hm : D.m=24) :
    (∑ i,innerAngle D (C.rim.outsideFace i))+
      (∑ p : positions D C,corner (face D C p) (C.rim.vertex p.1))=10*Real.pi := by
  have sites := (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+(interiorSites D.center).card=D.m at sites
  have nine : (interiorSites D.center).card=9 := by omega
  have mass : (∑ f : D.Face,innerAngle D f)=9*(2*Real.pi) := by
    unfold innerAngle
    rw [Finset.sum_comm]
    calc
      _ = ∑ _i∈interiorSites D.center,2*Real.pi :=
        Finset.sum_congr rfl (fun i h=>sum_star D.normalizedCover (mem_interiorSites.mp h))
      _ = _ := by simp [nine,nsmul_eq_mul]
  have core (f : D.Face) (hf : f∈Circle.CoreLabels.original D C) : innerAngle D f=Real.pi :=
    allAngles D ((Finset.mem_filter.mp hf).2.trans (originalBlock_subset C.root))
  have sum:=parts D C H (innerAngle D)
  rw [mass,Finset.sum_congr rfl core,Finset.sum_const,coreCard D C H,nsmul_eq_mul,
    Finset.sum_eq_zero (fun f hf=>pureAngles D hf),add_zero] at sum
  simp_rw [mixedAngles D C H] at sum
  push_cast at sum
  linarith

private theorem tablePrice : B14.Leaf.actual.triangle 9 9 4=2680971036399 := by native_decide

private theorem rim (hu : D.rho≤comparisonRadius) (i : Fin C.rim.size) :
    area (C.rim.outsideFace i)/comparisonRadius^2+(5/8)*innerAngle D (C.rim.outsideFace i)≤2680971036399/10^12 := by
  let f:=C.rim.outsideFace i
  let s:=C.rim.vertex i
  let t:=C.rim.vertex (finRotate C.rim.size i)
  let u:=C.rim.support i
  have inside (j : Fin C.rim.size) := originalBlock_subset C.root (Finset.mem_inter.mp (C.rim.vertex_mem j)).1
  have out : u∉interiorSites D.center := fun h=>mem_interiorSites.mp h (C.rim.support_outer i)
  have dist (j : Fin C.rim.size) : C.rim.vertex j≠u := fun eq=>out (eq ▸ inside j)
  have st : s≠t:=C.rim.consecutive_ne D.normalizedCover i
  have pos:=B13.Degree.positive_radius D
  have bound:=B14.FacePrices.single 9 9 4 D.normalizedCover pos (pos.trans_le hu) hu
    (C.rim.outside_vertices i) st (dist i) (dist _)
  have angles:=local_angle D (C.rim.outside_vertices i) st (dist i) (dist _)
  simp only [ite_eq_left (inside _)] at angles
  change innerAngle D f = corner f s + (corner f t +
    if u ∈ interiorSites D.center then corner f u else 0) at angles
  rw [ite_eq_right out, add_zero] at angles
  change _ ≤ (B14.Leaf.actual.triangle 9 9 4 : ℝ) / 10^12 at bound
  rw [tablePrice] at bound
  norm_num [B14.SharedPacket.price] at bound
  change area f / comparisonRadius^2 + (5/8) * innerAngle D f ≤ _
  rw [angles]
  simp only [f, s, t, finRotate_apply] at *
  linarith only [bound]

theorem total (hr : R≤comparisonRadius) (hb : D.B=15) (hm : D.m=24) :
    (∑ p : positions D C,charge D C H p (5/8))≤
      8*(1299039/1000000)+8*(2680971036399/10^12)-(50/8)*Real.pi := by
  let U:=comparisonRadius
  let I:=Circle.CoreLabels.original D C
  have hu:=D.rho_lt.le.trans hr
  have core (f : D.Face) : area f/U^2≤1299039/1000000 := by
    have bound:=gross D hu f
    simpa only [realArea, B14.M23Edge.scale, one_div, inv_pow, div_eq_mul_inv, U, one_mul] using bound
  have ci:=Finset.sum_le_sum (s:=I) (fun f _=>core f)
  rw [Finset.sum_const,show I.card=8 from coreCard D C H,nsmul_eq_mul] at ci
  have ri:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>rim D C hu i)
  rw [Finset.sum_add_distrib, ←Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at ri
  have rimSize : (C.rim.size : ℝ) = 8 := by exact_mod_cast H.shells
  rw [rimSize] at ri
  have A:=congrArg (fun x : ℝ=>x/U^2) (area_balance D C H)
  change _/U^2=(_+_)/U^2 at A
  rw [add_div] at A
  simp only [←Finset.sum_div] at ci ri
  have B:=angle_balance D C H hb hm
  unfold charge
  rw [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum]
  change (∑ p : positions D C, (B16.CapBoundary.edgeCross D
      (D.boundary.owner (ends D C H p).1,D.boundary.owner (ends D C H p).2)/2-area (face D C p)))/U^2-_≤_
  rw [A]
  dsimp only [I,U] at *
  push_cast at ci ri
  linarith only [ci,ri,B]

end
end DiskCovering.N24.Lower.B15.OuterCapacity
