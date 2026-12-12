module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCapPhysical

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroShortExit
open DiskCovering.Geometry.Basic (length)
open Model.ZeroCapPhysical DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows Leaves.K9.LeafNineTariff Leaves.K9.LeafNineMount Rings.RingMesh
open Energy.Schur.Exact.HermitianSchur DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section
variable {k : ℕ} [NeZero k] {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=k) (hb : M.diagram.B=17)
variable (p : Motion k) {r : Rate} (net : Mesh M P hk hb p (code r))
variable (valid : chartOK k r) (caps : RawCaps M P hk p r)
local notation "D" => M.diagram
local notation "C" => chart M P hk hb p net valid caps
local notation "z" => point D hb C

include net valid caps in
theorem areas (sz : k=10 ∨ k=11) (hm : M.diagram.m=30) (whole : originalBlock M.root=Q D)
    (shape : Classification.OriginalShape.Shape M P)
    (low : ∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    (base : ((r.baseTax:ℝ)/10000)≤∑f∈DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.paidBase M,B16.TwoFiveStars.tax M.diagram.rho f)
    (joint : ((r.collarTax:ℝ)/10000)≤∑f∈DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.paidCollar M P,B16.TwoFiveStars.tax M.diagram.rho f) : ∀b∈blocks k r,eval z b.1≤(b.2:ℝ)*(U:ℝ)^2:=by
  let F:=chosen M P hk p caps
  let cut:=Finset.univ.image F
  have inCore:cut⊆DiskCovering.N30.Lower.B17.Leaf.core M:=by
    rintro f h;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h;exact (chosen_info M P hk p caps j).1
  have allSh:∀f∈cut,f.val⊆shellSites M.diagram.center:=by
    rintro f h;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
    rw [(chosen_info M P hk p caps j).2]
    have member (v : Fin k) : Model.ZeroFaceSign.vertex M P hk p v∈shellSites M.diagram.center:=(Finset.mem_inter.mp (P.vertex_mem _)).2
    simp [capSites,Finset.insert_subset_iff,Finset.singleton_subset_iff,member]
  have inj:=selected_inj M P hk p valid caps
  have num:cut.card=r.caps.length:=by simp [cut,F,Finset.card_image_of_injective _ inj]
  have tax:=DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas.physical M P hm hb whole shape low cut inCore allSh
    ((r.baseTax:ℚ)/10000) ((r.collarTax:ℚ)/10000) (by push_cast; exact base) (by push_cast; exact joint)
  have ct : (∑f∈cut,area f M.diagram.rho)=∑i,area (F i) M.diagram.rho:=Finset.sum_image inj.injOn
  have ce:=cap_total M P hk hb p net valid caps
  have fl:=flank_total M P hk hb p net valid caps
  have oflux:eval z ownerPolygon=Classification.OwnerAreaBudget.flux D/2:=by
    have e:ownerPolygon=cycle 1 ((List.range 17).map (17+·)):=by unfold ownerPolygon; congr 1
    rw [e];exact Leaves.K9.LeafNinePay.owner D hb C
  have sf:=frameArea M P hk hb p net valid caps sz
  have dis:Disjoint (DiskCovering.N30.Lower.B17.Leaf.core M) (Finset.univ.image P.outsideFace):=by
    apply Finset.disjoint_left.mpr
    intro f inCore out
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp out
    exact P.outside_not_subset (originalBlock_subset M.root) _ (Finset.mem_filter.mp inCore).2
  have both: (∑f∈DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.paidCollar M P,area f M.diagram.rho)=
      (∑f∈DiskCovering.N30.Lower.B17.Leaf.core M,area f M.diagram.rho)+(∑i,area (P.outsideFace i) M.diagram.rho):=by
    rw [DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.paidCollar,Finset.sum_union dis,Finset.sum_image (rim_faces_injective M P).injOn]
  have owners:=tax.owner
  have central:=tax.shell
  have trimmed:=tax.cut
  have joined:=tax.collar
  rw [ct,num] at trimmed
  rw [both,mul_add,←DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas.shell_flux] at joined
  let u:ℚ:=(r.baseTax:ℚ)/10000
  let j:ℚ:=(r.collarTax:ℚ)/10000
  have outer : eval z ownerPolygon≤((41*maximum-max (1/3) j:ℚ):ℝ)*(U:ℝ)^2:=by
    rw [oflux];push_cast;exact owners
  have shell : eval z (shellPolygon k)≤((((24-k:ℕ):ℚ)*maximum-u:ℚ):ℝ)*(U:ℝ)^2:=by
    rw [sf,←hk];push_cast;exact central
  have cutPay : eval z (shellPolygon k++(r.caps.map (capRow k)).flatMap (faceCycle (-1)))≤
      ((((24-k-r.caps.length:ℕ):ℚ)*maximum-u:ℚ):ℝ)*(U:ℝ)^2:=by
    rw [Classification.UnifiedKernels.HermitianBudget.eval_append,sf,ce,←sub_eq_add_neg]
    rw [hk] at trimmed
    push_cast
    exact trimmed
  have joinedPay : eval z (shellPolygon k++(rimRows k r).flatMap (fun t=>faceCycle 1 (t.1,t.2.2,t.2.1)))≤
      ((24*maximum-j:ℚ):ℝ)*(U:ℝ)^2:=by
    rw [Classification.UnifiedKernels.HermitianBudget.eval_append,sf,fl];push_cast;exact joined
  intro b bm
  unfold blocks at bm
  split at bm
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
    rcases bm with rfl|rfl|rfl|rfl
    exacts [outer,shell,cutPay,joinedPay]
  · split at bm
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
      rcases bm with rfl|rfl|rfl
      exacts [outer,shell,joinedPay]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
      rcases bm with rfl|rfl|rfl|rfl
      exacts [outer,shell,joinedPay,cutPay]

include net valid caps in
theorem excluded (sz : k=10 ∨ k=11) (hm : M.diagram.m=30) (whole : originalBlock M.root=Q D)
    (shape : Classification.OriginalShape.Shape M P) (none : ears D=0)
    (low : ∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    (paid : DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.check k r=true)
    (base : ((r.baseTax:ℝ)/10000)≤∑f∈DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.paidBase M,B16.TwoFiveStars.tax M.diagram.rho f)
    (joint : ((r.collarTax:ℝ)/10000)≤∑f∈DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.paidCollar M P,B16.TwoFiveStars.tax M.diagram.rho f) : False:=by
  apply DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.sound k r paid z (fun _ h=>rods D hb C (Leaves.K9.LeafNineArea.original_radius M) h)
    (pin_unit D hb C) _ (price_floor M P hk hb p net valid caps hm none)
  exact areas M P hk hb p net valid caps sz hm whole shape low base joint

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroShortExit
