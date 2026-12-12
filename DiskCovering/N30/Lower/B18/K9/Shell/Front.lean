module

public import DiskCovering.N30.Lower.B18.K9.Shell.Score
public import DiskCovering.N30.Lower.B18.K9.Shell.AllTwo
public import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.Mirror
meta import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.Layout
meta import DiskCovering.N30.Lower.B18.K9.Shell.Score
meta import DiskCovering.N30.Lower.B18.K9.Shell.AllTwo

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineFront
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open Unequal.B18Actual.NineUnequal Unequal.PriceBank.B18Actual.NineUnequal DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineScore DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineDual Zero.B18Actual.NineDual Dual.B18Actual.NineDual

def analytic (back : Bool) (k : Input) : Bool :=
  let q:=score (width k) k.mark
  decide (q<14340 ∧ ∀i : Fin 9,width k (finRotate 9 i)=0 →
    paint 2 (shapeB back) (finRotate 9 i)=paint 2 (shapeB back) i → q<limit back (paint 2 (shapeB back) i))

def constant (k : Input) := decide (∀i : Fin 9,width k i=2)
def allowed (back : Bool) (k : Input) := admissible (if back then Unequal.B18Actual.NineUnequal.Reverse.ring k else k)
def covered (back : Bool) (k : Input) := !analytic back k || constant k || allowed back k

set_option maxRecDepth 65536 in
theorem full (a b : Fin 5) : (rawMembers a b).all (fun k=>covered false k && covered true k)=true:=by
  revert a b; native_decide

theorem dispatch (back : Bool) (k : Input) (w : Unequal.B18Actual.NineUnequal.Reverse.WellCut k) (ok : analytic back k=true) :
    (∀i,width k i=2) ∨ allowed back k=true:=by
  obtain ⟨a,b,h⟩:=raw_member k w.size w.sum w.max w.mark w.empty w.slot
  have both:=(Bool.and_eq_true_iff.mp (List.all_eq_true.mp (full a b) k h))
  have grant : covered back k=true:=by cases back; exact both.1; exact both.2
  simpa only [covered,ok,Bool.not_true,Bool.false_or,Bool.or_eq_true_iff,constant,decide_eq_true_eq] using grant

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=9)
variable (whole : originalBlock M.root=interiorSites M.diagram.center) (hb : M.diagram.B=18)
variable (back : Bool) (T : Marking M P hk 2 (shapeB back))

include P hk whole hb back T in
/-- Every actual unequal nine-shell fan, with its measured ear offset, is
discharged by the angle and area bound, the constant-word proof, or an original
156-rod price. The raw grammar has nine bounded receiver sizes summing to 18. -/
theorem excluded (hm : M.diagram.m=30) : False:=by
  let few:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars.at_most_one M hm hb
  obtain ⟨B,_,_,bound,j,good⟩:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.physical_cut_valid T whole few
  let k : Input:=⟨List.ofFn (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole),B.mark,if B.mark=0 then 0 else B.offset⟩
  have rd : width k=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole:=by
    funext i
    dsimp only [width,k]; rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  have legal : Unequal.B18Actual.NineUnequal.Reverse.WellCut k:=by
    refine ⟨by simp [k],?_,?_,bound,?_,?_⟩
    · simp only [k,List.sum_ofFn]; exact DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.total T whole hb few
    · intro v mem
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp mem
      exact DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.cap T whole hm hb few i
    · intro none
      change B.mark=0 at none
      simp only [k,none,ite_true]
    · intro marked
      have nonzero : B.mark≠0:=marked
      let i : Fin 9:=⟨B.mark-1,by omega⟩
      have atMark : B.mark=i.val+1:=by dsimp [i];omega
      have fit:=good i B.offset (show DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.cutAt B i=some B.offset from ite_eq_left atMark)
      change (if B.mark=0 then 0 else B.offset)+2≤width k i
      rw [ite_eq_right nonzero,rd]
      exact fit
  have first : analytic back k=true:=by
    unfold analytic
    rw [rd]
    exact decide_eq_true (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineScore.bounds back T whole hm hb B j good)
  rcases dispatch back k legal first with two|paid
  · rw [rd] at two
    exact DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineAllTwo.excluded M P hk whole hb T hm (by cases back <;> simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Shape, shapeB]) two
  · cases back
    · exact Unequal.B18Actual.NineUnequal.excluded_admitted M P hk whole hb T hm few B bound j good paid
    · exact Unequal.B18Actual.NineUnequal.Reverse.excluded_admitted M P hk whole hb T hm few B bound j good paid

end
end DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineFront
