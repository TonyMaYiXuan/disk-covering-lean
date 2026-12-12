module

public import DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedExit
public import DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusPhysical
meta import DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusPhysical
meta import DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedExit

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Nine.NineResidual
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulus NineAnnulus.Chart NineAnnulus.Prices DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusWords DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedCuts
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier

def angular : Digits:=[3,0,1,1,1,1,1,1,0]
def completeWord (d : Digits) :=
  let w:=canonical d
  if special w && DiskCovering.N30.Lower.B17.Whole.Nine.NineBareData.residual w then decide (w=balanced ∨ w=angular) else true
set_option maxRecDepth 100000 in
private theorem census : ∀h : Fin 36,(candidates h.val).all completeWord=true:=by native_decide

private theorem mounted_parts {d : Digits} (h : mounted d = true) :
    let b := canonical d
    b.length = 9 ∧ massOf b = 17 ∧ feeOf b ≤ 2 ∧ canonical b = b := by
  unfold mounted at h
  dsimp only
  generalize canonical d = b at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩

private theorem completeWord_choices {d : Digits} (h : completeWord d = true)
    (hs : special (canonical d) = true) (hr : DiskCovering.N30.Lower.B17.Whole.Nine.NineBareData.residual (canonical d) = true) :
    canonical d = balanced ∨ canonical d = angular := by
  unfold completeWord at h
  generalize canonical d = w at h hs hr ⊢
  simpa only [hs, hr, Bool.and_self, ite_true, decide_eq_true_eq] using h

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

theorem only_angular (hm : M.diagram.m=30) (hb : M.diagram.B=17) (hk : P.size=9)
    (shape : Classification.OriginalShape.Shape M P) (four : (deepSites M.diagram.center).card=4) :
    ∃ds : Digits,word ds=raw M P whole ∧ feeOf ds=ears D ∧ canonical ds=angular ∧
      ∃T : Realized (word angular) M.diagram.rho,∀a,T.center a=NineAnnulus.Prices.mirror (gauge ds).back
        (M.diagram.center (NineAnnulus.Chart.label M P ((gauge ds).mark a))) := by
  obtain ⟨ds,len,mass,fee,w,special',T,mount⟩:=DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusPhysical.remaining M P whole hm hb hk shape four
  have few:=Classification.OriginalEarPrice.seventeen_at_most_two D M.root hm.le hb (M.diagram.rho_lt.trans radius_lt_upperRadius)
  obtain ⟨bound,h⟩:=candidates_mem ds len mass (fee.trans_le few)
  have truth:=List.all_eq_true.mp (every_mount ⟨_,bound⟩) ds h
  obtain ⟨sz,amount,tax,stable⟩:=mounted_parts truth
  have res:=DiskCovering.N30.Lower.B17.Whole.Nine.NineBareData.reduces (canonical ds) sz amount tax stable
    special' T M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le
  have final:=List.all_eq_true.mp (census ⟨_,bound⟩) ds h
  have choices : canonical ds=balanced ∨ canonical ds=angular:=completeWord_choices final special' res
  rcases choices with balanced'|angular'
  · have installed : ∃V : Realized (word balanced) M.diagram.rho,∀a,V.center a=NineAnnulus.Prices.mirror (gauge ds).back
        (M.diagram.center (NineAnnulus.Chart.label M P ((gauge ds).mark a))) :=
      balanced' ▸ ⟨T,mount⟩
    obtain ⟨V,actual⟩:=installed
    exact (DiskCovering.N30.Lower.B17.Whole.Nine.NineBalancedExit.excluded M P hk four (gauge ds) hm hb whole V actual).elim
  · refine ⟨ds,w,fee,angular',angular' ▸ ⟨T,mount⟩⟩
end
end DiskCovering.N30.Lower.B17.Whole.Nine.NineResidual
