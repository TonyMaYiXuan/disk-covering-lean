module

public import DiskCovering.N24.Lower.B15.Rings.Wedges

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.OriginalLedger
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPositiveStar DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N24.Lower.B14 B14.OwnerFan B13.OriginalTriangle
open DiskCovering.N24.Lower.B15.Circle Circle.CoreLabels Circle.CoreCatalogue DiskCovering.N24.Lower.B15.Rings.OriginalPrices DiskCovering.N24.Lower.B15.Rings.Capacity
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (H : ActualLayer D C)
variable (L : Labels D C) (a : Action)
def inner (c : ℕ) := (∑ f∈original D C,amount D (central D C L a) c f)+
    ∑ i,amount D (central D C L a) c (C.rim.outsideFace i)

theorem balance (c : ℕ) :
    DiskCovering.N24.Lower.B15.Rings.Wedges.outer D C H a c +
      (∑ i : Fin 9,weight c i.val * ∑ f : IncidentFace D.center (central D C L a i),faceAngle f) =
        inner D C L a c := by
  let site:=central D C L a
  let O:=DiskCovering.N24.Lower.B15.Rings.Wedges.order D C H a
  have inn (i : Fin 9) : site i∉unitBoundaryCells D.center := mem_interiorSites.mp (inside D C L a i)
  have stars : (∑ f : D.Face,fees D site c f)=
      ∑ i : Fin 9,weight c i.val*(∑ f : IncidentFace D.center (site i),faceAngle f) := by
    unfold fees
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _=>by
      rw [←Finset.mul_sum,sum_star D.normalizedCover (inn i),angle_sum_eq_two_pi D.normalizedCover (inn i)])
  have pure {f : D.Face} (hf : f∈B16.FanCount.pure D) : fees D site c f=0 := by
    apply Finset.sum_eq_zero;intro i _
    have off : site i∉f.val := by
      intro m
      have hit : site i∈B16.FanCount.marks D f :=Finset.mem_filter.mpr ⟨m,inside D C L a i⟩
      rw [(Finset.mem_filter.mp hf).2] at hit
      exact Finset.notMem_empty _ hit
    rw [B13.OriginalTriangle.corner,dite_eq_right off,mul_zero]
  have feesSO (p : DiskCovering.N24.Lower.B15.OuterPrices.positions D C) : fees D site c (DiskCovering.N24.Lower.B15.OuterPrices.face D C p)=
      (B14.SharedPacket.price (DiskCovering.N24.Lower.B15.Rings.Wedges.atShell D C H a c p.1):ℝ)*
        B13.OriginalTriangle.corner (DiskCovering.N24.Lower.B15.OuterPrices.face D C p) (C.rim.vertex p.1) := by
    let s:=O.symm p.1
    let ix:=Fin.castAdd 1 s
    have eq : site ix=C.rim.vertex p.1 := by
      change L.site (act a (Fin.castAdd 1 s))=_
      rw [site_act, Circle.CoreLabels.shell_cast D C L H.shells]
      exact congrArg C.rim.vertex (O.apply_symm_apply p.1)
    have out (i : Fin 9) (j : Fin D.B) : site i≠D.boundary.owner j := fun h=>inn i (h ▸ D.boundary.owner_boundary _)
    obtain ⟨F,_⟩:=DiskCovering.N24.Lower.B15.OuterPrices.labels D C H p
    have support (i : Fin 9) (m : site i∈(DiskCovering.N24.Lower.B15.OuterPrices.face D C p).val) : i∈({ix}:Finset _) := by
      rw [F,←eq] at m
      simp only [Finset.mem_insert,Finset.mem_singleton,out i,or_false] at m
      exact Finset.mem_singleton.mpr ((central_inj D C L a) m)
    rw [DiskCovering.N24.Lower.B15.Rings.OriginalPrices.restrict D site c _ _ support,Finset.sum_singleton,eq]
    rfl
  have feePart:=DiskCovering.N24.Lower.B15.OuterPartition.parts D C H (fees D site c)
  rw [stars,Finset.sum_eq_zero (fun f m=>pure m),add_zero] at feePart
  simp_rw [feesSO] at feePart
  have ar:=congrArg (fun x : ℝ=>x/comparisonRadius^2) (DiskCovering.N24.Lower.B15.OuterPartition.area_balance D C H)
  change (_)/comparisonRadius^2=(_+_)/comparisonRadius^2 at ar
  rw [add_div] at ar
  unfold DiskCovering.N24.Lower.B15.Rings.Wedges.outer
  simp only [DiskCovering.N24.Lower.B15.OuterPrices.charge,Finset.sum_sub_distrib,←Finset.sum_div] 
  unfold inner amount DiskCovering.N24.Lower.B15.Rings.OriginalPrices.norm
  simp only [Finset.sum_add_distrib,←Finset.sum_div]
  dsimp only [B16.CapBoundary.edgeCross,Minimality.B13OwnerArea.p] at ar ⊢
  simp only [Finset.sum_sub_distrib,←Finset.sum_div] at ar
  linarith only [feePart,ar]

theorem excluded (hr : R≤comparisonRadius) (hb : D.B=15) (hm : D.m=24) (g : Core)
    (classified : (family D C L).image vertices=pattern g a)
    (code : ℕ) (valid : validCode code=true)
    (paid : strict g (DiskCovering.N24.Lower.B15.Rings.Wedges.profile D C H a) code) : False := by
  have bound:=capacity D C H L a g code valid (D.rho_lt.le.trans hr) classified
  apply price_excludes D g (DiskCovering.N24.Lower.B15.Rings.Wedges.profile D C H a) code valid paid (central D C L a) (inside D C L a)
    (inner D C L a code) (DiskCovering.N24.Lower.B15.Rings.Wedges.outer D C H a code)
  · change inner D C L a code≤_/10^12 at bound
    unfold scale
    linarith only [bound]
  · exact DiskCovering.N24.Lower.B15.Rings.Wedges.actual D C H a hr hb hm code valid
  · exact (balance D C H L a code).le

end
end DiskCovering.N24.Lower.B15.Rings.OriginalLedger
