module

public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFan
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenCachedNecklaces
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFan
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenCachedNecklaces

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenNecklaces
open DiskCovering.Geometry.Basic (length)
open Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket Three.ZeroThreeWords DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase Model.ZeroBareRows DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Fin.NatCast

def small (v : List Nat) :=
  let r:=u 11 v
  if chartOK 11 r then Model.ZeroFanClosure.possible 11 (DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.shape 11 r) v else true
def smallFast (v : List Nat) : Bool :=
  let r := u 11 v
  if chartOK 11 r then Eleven.ZeroElevenFan.possibleClosure (DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.shape 11 r) v else true
def candidates:=Three.ZeroThreeElevenFront.remaining.filter small

def unfoldWord (v : List Nat) (s : Motion 11) : Code 11:=
  ⟨fun i=>(v.getD (s.rimEquiv.symm i).val 0:Fin 4),Option.none⟩

theorem recovery (w : Code 11) (s : Motion 11) (missing:w.ear=Option.none):
    unfoldWord (movingWord w s) s=w:=by
  have step (j : Fin 11):((movingWord w s).getD (s.rimEquiv.symm j).val 0:Fin 4)=w.step j:=by
    apply Fin.ext
    have hi:=s.rimEquiv.apply_symm_apply j
    generalize s.rimEquiv.symm j=i at hi ⊢
    fin_cases i <;> simp [movingWord,advance,←Rings.RingMesh.site_equiv,←hi]
  cases w with
  | mk st e=>
    change e=Option.none at missing
    subst e
    change Rings.RingMesh.Code.mk _ Option.none=Rings.RingMesh.Code.mk st Option.none
    rw [funext step]

theorem smallFast_eq (v : List Nat) : smallFast v = small v := by
  unfold smallFast small
  dsimp only
  rw [Eleven.ZeroElevenFan.possibleClosure_eq]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem candidates_eq : candidates = ZeroElevenCachedNecklaces.cachedCandidates := by
  have h : Three.ZeroThreeElevenFront.remaining.filter smallFast = ZeroElevenCachedNecklaces.cachedCandidates := by
    native_decide
  have hfe : Three.ZeroThreeElevenFront.remaining.filter small =
      Three.ZeroThreeElevenFront.remaining.filter smallFast :=
    congrArg (fun p => Three.ZeroThreeElevenFront.remaining.filter p)
      (funext fun v => (smallFast_eq v).symm)
  rw [candidates, hfe, h]

theorem size : candidates.length=7196:=by
  rw [candidates_eq]
  exact ZeroElevenCachedNecklaces.cachedCandidates_length

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (hm:M.diagram.m=30) (hb:M.diagram.B=17) (whole:originalBlock M.root=Q M.diagram)

include hm hb in
theorem physical (S:Classification.OriginalShape.Shape M P) (zero:ears M.diagram=0) (p:Whole.Eleven.ElevenCatalog.Placement)
    (lim:p.model.val<664) (placed:Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (w:Whole.Eleven.ElevenWord.Code) (sync:Whole.Eleven.ElevenWord.Synchronized M P hk p whole w)
    (deg:Whole.Eleven.ElevenWord.DegreeRules p.model w) (low:∃i,Whole.Eleven.ElevenWord.degree p.model w i≤5):
    ∃v∈candidates,∃s∈rotations 11,unfoldWord v s=word w:=by
  let a:=firstThree (word w)
  let v:=rep (word w)
  have first:=Three.ZeroThreeElevenFront.physical M P hk two hm hb whole S zero p lim placed w sync deg low
  have axis (x : Motion 11) : x∈rotations 11:=by
    unfold rotations
    apply List.mem_flatMap.mpr
    exact ⟨x.start,List.mem_finRange _,by rcases x with ⟨i,b⟩;cases b <;> simp⟩
  refine ⟨v,List.mem_filter.mpr ⟨first,?_⟩,a,axis a,recovery _ _ ?_⟩
  · unfold small;dsimp only
    split
    next good=>
      let r:=u 11 v
      let frame:=DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.after (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.motion p) a
      have H:=DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.sync M P hk whole p w sync
      have mesh:=DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.reframe M P hk hb whole (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.motion p) a H hm zero r
        (readWord (word w) a)
      have caps:RawCaps M P hk frame r:=by intro t mt;simp [r,u] at mt
      exact Model.ZeroFanClosure.necessary M.diagram hb (DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.chart M P hk hb frame mesh good caps) v
        (Leaves.K9.LeafNineArea.original_radius M)
    next _=>rfl
  · change w.ear=Option.none
    have flag:=sync.flag
    cases e:w.ear <;> simp_all

end
end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenNecklaces
