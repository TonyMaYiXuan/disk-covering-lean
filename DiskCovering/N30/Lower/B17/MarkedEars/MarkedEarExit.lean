module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarTip

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarExit
open Leaves.K9.LeafNineTariff Leaves.K9.LeafNineMount DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarArea Rings.RingMesh Unmarked.ZeroTaxPhysical
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Energy.Schur.Exact.HermitianSchur
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.StarFaceGeometry B16.TwoFiveStars
open scoped Classical BigOperators
noncomputable section
variable {k : ℕ} [NeZero k] {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=k) (hb : M.diagram.B=17)
variable (p : Motion k) (r : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price) (net : Mesh M P hk hb p r.word)
variable (valid : genuine (k:=k) r) (tip : trueTip M P hk hb p r)
local notation "D" => M.diagram
local notation "C" => DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net valid tip
local notation "z" => point D hb C
local notation "outer" => List.map DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.own (List.range 17)
local notation "hull" => List.map (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.shell k) (List.range k)

theorem charges (sz : k=10 ∨ k=11) (hm : M.diagram.m=30) (whole : originalBlock M.root=Q D)
    (shape : Classification.OriginalShape.Shape M P) (_one : ears D=1)
    (low : ∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    (soft : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarSwitch.labeled r k) (tipLimit : r.tip≤k)
    (base : ((r.baseTax:ℝ)/r.taxUnit)≤∑f∈paidBase M,tax M.diagram.rho f)
    (joint : ((r.collarTax:ℝ)/r.taxUnit)≤∑f∈paidCollar M P,tax M.diagram.rho f) :
    ∀t∈r.conditions k,eval z t.atoms≤(t.budget:ℝ)*(U:ℝ)^2 ∧
      (t.tight=true → eval z t.atoms=(t.budget:ℝ)*(U:ℝ)^2):=by
  let q:ℚ:=(r.baseTax:ℚ)/r.taxUnit
  let h:ℚ:=(r.collarTax:ℚ)/r.taxUnit
  have small:(q:ℝ)≤∑f∈paidBase M,tax M.diagram.rho f:=by simpa [q] using base
  have jo:(h:ℝ)≤∑f∈paidCollar M P,tax M.diagram.rho f:=by simpa [h] using joint
  have upper:=Unmarked.ZeroAreas.physical M P hm hb whole shape low ∅ (Finset.empty_subset _) (by simp) q h small jo
  have sw:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarSwitch.conditions M P hk hb p r net valid tip soft
  have oflux:eval z (cycle 1 outer)=Classification.OwnerAreaBudget.flux D/2:=by
    rw [show outer=(List.range 17).map (17+·) by decide];exact Leaves.K9.LeafNinePay.owner D hb C
  have shell:=frameArea M P hk hb p r net valid tip sz
  change eval z (cycle 1 hull)=_ at shell
  obtain ⟨f,pure,body⟩:=pure_value M P hk hb p r net valid tip
  have ear:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarBudget.shaved M P hm hb f pure whole low (h:ℝ) jo
  have er:=owner_removal M P hk hb p r net valid tip
  rw [body] at er
  have dis:Disjoint (DiskCovering.N30.Lower.B17.Leaf.core M) (Finset.univ.image P.outsideFace):=by
    apply Finset.disjoint_left.mpr
    intro t ti tout
    obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp tout
    exact P.outside_not_subset (originalBlock_subset M.root) _ (Finset.mem_filter.mp ti).2
  have splitFee:=upper.collar
  rw [paidCollar,Finset.sum_union dis,Finset.sum_image (rim_faces_injective M P).injOn,mul_add,
    ←Unmarked.ZeroAreas.shell_flux M P,←shell,←flank_total M P hk hb p r net valid tip] at splitFee
  have owner : eval z (cycle 1 outer)≤((41*maximum-max (1/3) h:ℚ):ℝ)*(U:ℝ)^2:=by
    rw [oflux];push_cast;exact upper.owner
  have frame : eval z (cycle 1 hull)≤((((24-k:Nat):ℚ)*maximum-q:ℚ):ℝ)*(U:ℝ)^2:=by
    rw [shell,←hk];push_cast;exact upper.shell
  have shaved : eval z (cycle 1 ((((List.range 17).map DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.own).erase) 18))≤((40*maximum-max (1/3) h:ℚ):ℝ)*(U:ℝ)^2:=by
    rw [er];push_cast;exact ear
  have collar : eval z (cycle 1 hull++(r.rims k).flatMap (fun t=>faceCycle 1 (t.1,t.2.2,t.2.1)))≤
      ((24*maximum-h:ℚ):ℝ)*(U:ℝ)^2:=by rw [Classification.UnifiedKernels.HermitianBudget.eval_append];push_cast;exact splitFee
  have tipped (nz : r.tip≠0) : eval z (cycle 1 ((((List.range k).map (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.shell k)).erase) (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.shell k (r.tip-1))))≤
      ((((23-k:Nat):ℚ)*maximum-q:ℚ):ℝ)*(U:ℝ)^2:=by
    obtain ⟨f,core,sh,e⟩:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarTip.selected M P hk hb p r net valid tip sz nz tipLimit
    have cut:=(Unmarked.ZeroAreas.physical M P hm hb whole shape low {f} (Finset.singleton_subset_iff.mpr core)
      (by intro t h;rw [Finset.mem_singleton] at h;exact h ▸ sh) q h small jo).cut
    rw [hk,Finset.card_singleton,Finset.sum_singleton] at cut
    have span:24-k-1=23-k:=by omega
    rw [span] at cut
    rw [e];push_cast;exact cut
  intro t mem
  rcases List.mem_append.mp mem with ar|so
  · unfold MarkedEarRows.Price.areaRows at ar
    rcases List.mem_append.mp ar with initial|last
    · rcases List.mem_append.mp initial with first|extra
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at first
        rcases first with rfl|rfl|rfl
        exacts [⟨owner,by simp⟩,⟨frame,by simp⟩,⟨shaved,by simp⟩]
      · split at extra
        · simp at extra
        · obtain rfl:=List.mem_singleton.mp extra
          exact ⟨collar,by simp⟩
    · split at last
      · simp at last
      · obtain rfl:=List.mem_singleton.mp last
        exact ⟨tipped (by assumption),by simp⟩
  · exact sw t so

include net valid tip in
theorem excluded (sz : k=10 ∨ k=11) (hm : M.diagram.m=30) (whole : originalBlock M.root=Q D)
    (shape : Classification.OriginalShape.Shape M P) (one : ears D=1)
    (low : ∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    (soft : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarSwitch.labeled r k) (validPrice : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.check k r=true)
    (base : ((r.baseTax:ℝ)/r.taxUnit)≤∑f∈paidBase M,tax M.diagram.rho f)
    (joint : ((r.collarTax:ℝ)/r.taxUnit)≤∑f∈paidCollar M P,tax M.diagram.rho f) : False:=by
  obtain ⟨_,_,_,_,lt,_⟩:=of_decide_eq_true (Bool.and_eq_true_iff.mp validPrice).1
  exact DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.sound k r validPrice z (fun _ h=>rods D hb C (Leaves.K9.LeafNineArea.original_radius M) h)
    (pin_unit D hb C) (charges M P hk hb p r net valid tip sz hm whole shape one low soft lt base joint)
    (price_floor M P hk hb p r net valid tip hm one)

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarExit
