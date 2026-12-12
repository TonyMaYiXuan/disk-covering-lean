module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFluxSound
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroFluxBank
public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenOriginalSource
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroFluxBank
meta import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFluxSound
meta import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenOriginalSource

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroFlux
open Model.ZeroFlux (accepts eligible terms)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog DeepGeometry.Flux.DeepFlux
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier

def priced (m : Fin 1038) (j : Rim) (ear : Bool) := eligible profiles data lookup m j ear

def count (e : Bool) : Nat := ((List.finRange 664).map fun m=>
    ((List.finRange 11).filter fun j=>priced (Fin.castLE (by decide) m) j e).length).sum

set_option maxRecDepth 100000 in
theorem counts : count false=1714 ∧ count true=4279:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (C : Data M.diagram.center (originalBlock M.root))
variable (hk : C.size=11) (two : (deepSites M.diagram.center).card=2)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)

include hm hb in
theorem physical (p : Placement) (place : Placed (g M C hk two) p) (ear : Bool)
    (flag : ears M.diagram=if ear then 1 else 0) (j : Rim)
    (zero : B18.Planar.B18Actual.RunGeometry.steps M C whole (DeepGeometry.Flux.DeepFlux.receiver hk p j)=0)
    (paid : priced p.model j ear=true) : False:=by
  have T:=chart M C hk two p whole (Whole.Eleven.ElevenCatalog.physical M C hk two hm hb whole) place
  obtain ⟨q,_,selected⟩:=List.any_eq_true.mp (Bool.and_eq_true_iff.mp paid).2
  have pick:=(Bool.and_eq_true_iff.mp selected).2
  change (Model.ZeroFlux.candidate q lookup j p.model).any _=true at pick
  cases prepared:Model.ZeroFlux.candidate q lookup j p.model with
  | none=>simp [prepared] at pick
  | some es=>
    rw [prepared] at pick
    change accepts data (terms q j) p.model ear es=true at pick
    apply Model.ZeroFlux.impossible M C hk two p T hm hb whole ear flag (terms q j) _ data row_checked es pick
    intro s mem
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with h|h|h
    · subst s;exact deep_closed M C hk two p T 0
    · subst s;exact deep_closed M C hk two p T 1
    · subst s;exact shell_closed M C hk two p whole T j zero

include hm hb in
theorem no_zero (p : Placement) (place : Placed (g M C hk two) p) (w : Whole.Eleven.ElevenWord.Code)
    (sync : Whole.Eleven.ElevenWord.Synchronized M C hk p whole w) (ear : Bool)
    (flag : ears M.diagram=if ear then 1 else 0) (j : Rim) (zero : Whole.Eleven.ElevenWord.advance w j=0) :
    priced p.model j ear=false:=by
  cases eq:priced p.model j ear with
  | false=>rfl
  | true=>exact (physical M C hk two hm hb whole p place ear flag j ((sync.steps j).symm.trans zero) eq).elim

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroFlux
