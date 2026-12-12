module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroTipPhysical
open DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows Leaves.K9.LeafNineMount Leaves.K9.LeafNineTariff Rings.RingMesh
open Classification.UnifiedKernels.HermitianBudget Energy.Schur.Exact.HermitianSchur DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hb in
theorem excluded (hm : M.diagram.m=30) (S : Classification.OriginalShape.Shape M P) (none : ears D=0)
    (low : ∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    (p : Motion 11) {fs : Cells} {inside : Fin 13→Fin M.diagram.m}
    (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p fs inside)
    (atlas : TrueAtlas 11 fs) {w : Code 11} (sync : Synchronized M P hk p whole w)
    (s : Motion 11) (a : Offer) (fit : DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.fits fs w s a.rate) (ok : DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.check a=true) : False:=by
  let r:=a.rate
  let m:=after p s
  have net:=reframe M P hk hb whole p s sync hm none r fit.1
  have caps:RawCaps M P hk m r:=by
    intro t tm
    obtain ⟨f,fm,eq⟩:=N.original (lift s t) (fit.2.1 t tm)
    refine ⟨f,fm,?_⟩
    rw [eq]
    simp only [lift,Finset.image_insert,Finset.image_singleton,N.shallow,capSites,Model.ZeroFaceSign.vertex,receiver,after_site,m]
  obtain ⟨shape,checks⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨valid,switches,pins⟩:=of_decide_eq_true shape
  let C:=chart M P hk hb m net valid caps
  let z:=point D hb C
  have taxes:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.pay M P hk p N atlas (by decide)
  have x : (r.baseTax:ℝ)/10000≤(DiskCovering.N30.Lower.B17.BareCollar.debit (DiskCovering.N30.Lower.B17.BareCollar.bare (find 11 fs)).val:ℝ):=by
    have hx : (((a.rate.baseTax:ℚ)/10000:ℚ):ℝ)≤(DiskCovering.N30.Lower.B17.BareCollar.debit (DiskCovering.N30.Lower.B17.BareCollar.bare (find 11 fs)).val:ℝ) := by exact_mod_cast fit.2.2.1
    simpa [r] using hx
  have y : (r.collarTax:ℝ)/10000≤(DiskCovering.N30.Lower.B17.BareCollar.joint (find 11 fs):ℝ):=by
    have hy : (((a.rate.collarTax:ℚ)/10000:ℚ):ℝ)≤(DiskCovering.N30.Lower.B17.BareCollar.joint (find 11 fs):ℝ) := by exact_mod_cast fit.2.2.2
    simpa [r] using hy
  have areas:=DiskCovering.N30.Lower.B17.Unmarked.ZeroShortExit.areas M P hk hb m net valid caps (Or.inr rfl) hm whole S low
    (x.trans taxes.1) (y.trans taxes.2)
  have price:=Model.ZeroCapPhysical.price_floor M P hk hb m net valid caps hm none
  apply Classification.UnifiedKernels.HermitianBudget.sound U _ _ _ checks z _ price
  intro t tm
  rcases List.mem_append.mp tm with head|tieRow
  · rcases List.mem_append.mp head with basic|row
    · exact cost_rows 11 r pins z (fun _ h=>rods D hb C (Leaves.K9.LeafNineArea.original_radius M) h) (pin_unit D hb C) areas t basic
    · obtain ⟨j,jr,rfl⟩:=List.mem_map.mp row
      let i:Fin 17:=⟨j,List.mem_range.mp jr⟩
      obtain ⟨aff,equal,bound⟩:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.switch M P hk hb m net valid caps switches i
      constructor
      · change eval z ((Leaves.K9.LeafNinePatterns.softBlock j (ownerFace 11 r j).1 (own j) (own (j+1))).1++
            [(1/5,left j),(1/5,right j)])≤((soft 11 a j).ceiling U:ℝ)
        have two : eval z [(1/5,left j),(1/5,right j)]=(1/5:ℝ)*(left j).eval z+
              (1/5:ℝ)*(right j).eval z:=by norm_num [eval]
        rw [eval_append,two]
        change _≤((0+6*U^2:ℚ):ℝ)
        push_cast
        linarith only [aff,equal,bound]
      · intro h;cases h
  · obtain ⟨j,jr,rfl⟩:=List.mem_map.mp tieRow
    let i:Fin 17:=⟨j,List.mem_range.mp jr⟩
    have equal:=(DiskCovering.N30.Lower.B17.Unmarked.ZeroTipRows.switch M P hk hb m net valid caps switches i).2.1
    have zero : eval z (tie a j).atoms=0:=by
      change eval z [(1,left j),(-1,right j)]=0
      simp only [eval,Rat.cast_one,Rat.cast_neg,one_mul,neg_one_mul,add_zero]
      linarith only [equal]
    rw [Realizes,zero]; simp [tie,Classification.UnifiedKernels.HermitianBudget.Row.ceiling]

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroTipPhysical
