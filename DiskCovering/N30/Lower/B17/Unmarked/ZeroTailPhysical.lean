module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroTailRows
public import DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenBare

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroTailPhysical
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.B17.Unmarked.ZeroBarePhysical Model.ZeroBareRows DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart DiskCovering.N30.Lower.B17.Unmarked.ZeroTailRows Model.ZeroArcPrices Leaves.K9.LeafNineTariff Leaves.K9.LeafNineMount
open B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.Outer.SeventeenProfile Rings.RingMesh DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open B16.StarFaceGeometry B16.TwoFiveStars Energy.Schur.Exact.HermitianSchur Classification.UnifiedKernels Classification.UnifiedKernels.HermitianBudget DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (three : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=3)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
variable {m : Fin 1976} {f : Whole.Ten.TenContours.Frame} {v : List Nat}
variable (K : Whole.Ten.TenLowMount.Installation M P hk three hb whole m f (DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket.digitCode v))
variable (fit : Fits 10 v (sourceFaces m) (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.ten m))
local notation "D" => M.diagram
local notation "N" => DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.ten_network M P whole hk three K
local notation "s" => Whole.Ten.TenLowMount.motion f
local notation "C" => chart M P hk hb s N fit K.mesh (by decide)
local notation "z" => point D hb C

include hm K fit in
theorem balance (S : Classification.OriginalShape.Shape M P) (none : ears D=0) (p : Quote)
    (oc : Ten.ZeroTenStarCredits.separate m p.ownerStars)
    (dc : Ten.ZeroTenStarCredits.separate m p.coreStars) (deep : ∀i∈p.coreStars,10 ≤ i.val) :
    eval z DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.ownerPolygon≤((41*maximum-max (1/3) (fee m v p).2:ℚ):ℝ)*(U:ℝ)^2 ∧
    eval z (DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.shellPolygon 10)≤((14*maximum-(fee m v p).1:ℚ):ℝ)*(U:ℝ)^2:=by
  let t:=Ten.ZeroTenMulti.fee m
  let W:=DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket.digitCode (k:=10) v
  have real:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.pay M P hk s N (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.ten_atlas m) (by decide)
  have owner : (t.2:ℝ)≤∑g : M.diagram.Face,tax M.diagram.rho g:=
    real.2.trans (DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas.increase D _ _ (Finset.subset_univ _))
  have core : (t.1:ℝ)≤∑g∈DiskCovering.N30.Lower.B17.Leaf.core M,tax M.diagram.rho g:=
    real.1.trans (DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas.increase D _ _ (fun g h=>(Finset.mem_filter.mp h).1))
  have stars0:=Ten.ZeroTenStarCredits.owner M P hk three hm hb whole K none p.ownerStars oc
  have stars1:=Ten.ZeroTenStarCredits.core M P hk three hm hb whole K none p.coreStars dc deep
  have outer:max (1/3:ℝ) ((fee m v p).2:ℝ)≤∑g : M.diagram.Face,tax M.diagram.rho g:=by
    exact max_le (Model.ZeroLowSpoke.disk M whole K.low) (by
      change ((max t.2 (Ten.ZeroTenStarCredits.amount m W p.ownerStars):ℚ):ℝ)≤_
      rw [Rat.cast_max];exact max_le owner stars0)
  have inner:((fee m v p).1:ℝ)≤∑g∈DiskCovering.N30.Lower.B17.Leaf.core M,tax M.diagram.rho g:=by
    change ((max t.1 (Ten.ZeroTenStarCredits.amount m W p.coreStars):ℚ):ℝ)≤_
    rw [Rat.cast_max];exact max_le core stars1
  have ready:=Leaves.K9.LeafNineArea.original_radius M
  have h1:=DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas.credit D Finset.univ _ outer ready
  have h2:=DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas.credit D _ _ inner ready
  have total:Fintype.card M.diagram.Face=41:=by have h:=Classification.UnifiedKernels.OriginalNetwork.face_count D;omega
  have count: (DiskCovering.N30.Lower.B17.Leaf.core M).card=14:=by rw [(DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas.sizes M P hm hb whole S).1,hk]
  rw [Finset.card_univ,total] at h1
  rw [count] at h2
  constructor
  · rw [show DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.ownerPolygon=cycle 1 ((List.range 17).map (17+·)) by unfold DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.ownerPolygon;congr 1,
      Leaves.K9.LeafNinePay.owner D hb C,Classification.OwnerAreaBudget.flux_eq]
    push_cast at h1 ⊢;linarith only [h1]
  · rw [shellArea M P hk hb s N fit K.mesh (by decide) (Or.inl rfl),DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas.shell_flux]
    push_cast at h2 ⊢;exact h2

include hm K fit in
theorem leaf (S : Classification.OriginalShape.Shape M P) (none : ears D=0) (x : Fin 17→ℝ)
    (pins : ∀i,z (node i.val)=boundaryPoint (x i)) (B : Table) (domain : Bounds B x)
    (p : Quote) (paid : checked m v B p=true) : False:=by
  obtain ⟨pre,numerical⟩:=Bool.and_eq_true_iff.mp paid
  obtain ⟨pre,arcs⟩:=Bool.and_eq_true_iff.mp pre
  obtain ⟨sizes,box⟩:=Bool.and_eq_true_iff.mp pre
  obtain ⟨_,_,dlen,_,dc,deep,oc⟩:=of_decide_eq_true sizes
  have area:=balance M P hk three hm hb whole K fit S none p oc dc deep
  have rate:=Leaves.K9.LeafNineArea.original_radius M
  have hu:=M.diagram.rho_lt.trans radius_lt_upperRadius
  have floor : ((comparison p.target).1:ℝ)≤eval z (comparison p.target).2:=by
    cases mode:p.target with
    | pure=>exact Leaves.K9.LeafNineMount.floor D hb C hu
    | corrected=>exact Model.ZeroCircleCredit.priced D hb C
    | charged=>
      have j:=Model.ZeroCircleCredit.physical D hb C
      obtain ⟨y,_,lower⟩:=j
      have non:0≤∑i : Fin 17,(2-2*Real.cos (2*Real.pi*DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.gaps y i-Model.ZeroCircleCredit.a)):=
        Finset.sum_nonneg (fun i _=>by linarith only [Real.cos_le_one (2*Real.pi*DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.gaps y i-Model.ZeroCircleCredit.a)])
      dsimp only [comparison]
      linarith only [lower,mul_nonneg (by norm_num [Model.ZeroCircleCredit.rate] : (0:ℝ)≤Model.ZeroCircleCredit.rate) non]
  apply Classification.UnifiedKernels.HermitianBudget.sound U _ _ _ numerical z _ floor
  intro atom mem
  simp only [DiskCovering.N30.Lower.B17.Unmarked.ZeroTailRows.allRows,List.mem_append,List.mem_map] at mem
  rcases mem with (((⟨⟨e,a⟩,em,rfl⟩|⟨i,im,rfl⟩)|⟨⟨t,b⟩,tm,rfl⟩)|⟨⟨d,i⟩,di,rfl⟩)|⟨r,rm,rfl⟩
  · have cap:=rods D hb C rate (List.mem_of_mem_drop (List.of_mem_zip em).1)
    simpa [rodRow,Realizes,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval] using cap
  · let j:Fin 17:=⟨i,List.mem_range.mp im⟩
    exact switch_paid z 10 v i p.role p.charges (Classification.OwnerAreaBudget.positive_radius D) rate
      (switchData M P hk hb s N fit K.mesh (by decide) j) (List.all_eq_true.mp box i im)
  · have which:= (List.of_mem_zip tm).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at which
    rcases which with rfl|rfl <;>
      simp only [Realizes,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,zero_add,Bool.false_eq_true,false_implies,and_true,Rat.cast_mul,Rat.cast_pow] <;>
      first | exact area.1 | exact area.2
  · have index:= (List.mem_zipIdx' di).1
    rw [dlen] at index
    exact pin_at_unit _ _ _ _ (pin_unit D hb C _ index)
  · exact r.sound B x z domain pins (List.all_eq_true.mp arcs r rm)

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroTailPhysical
