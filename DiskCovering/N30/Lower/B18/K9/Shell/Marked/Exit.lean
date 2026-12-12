module

public import DiskCovering.N30.Lower.B18.K9.Shell.Marked.Certified
meta import DiskCovering.N30.Lower.B18.K9.Shell.Marked.Certified

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Marked.B18Actual.NineMarked
open Root (radius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.EighteenFan.Dominant.Triangle Classification.B17Profile.Outer.SeventeenProfile

noncomputable section

theorem at_table {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B=18}
    (k : Input) (A : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Table V hb (physical k)) (size : k.digits.length=9)
    (sum : k.digits.sum=18) (max : ∀i∈k.digits,i≤4) (positive : 0<k.mark)
    (limit : k.mark≤9) (slot : k.offset+2≤k.digits.getD (k.mark-1) 0) (found : (mode k).isSome=true) : False := by
  obtain ⟨a,j,on⟩:=member k size sum max positive limit slot
  have ok:=List.all_eq_true.mp (complete a j) k on
  cases e : mode k with
  | none=>simp [e] at found
  | some m=>
    rw [accepts,e] at ok
    let p:=chart m k
    let i:=selected m (transformed k p)
    obtain ⟨pre,bond⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨move,num⟩:=Bool.and_eq_true_iff.mp pre
    have inside : i<bank.val.size:=of_decide_eq_true num
    obtain ⟨F⟩:=at_frame k p A move
    exact Planar.Phases.B18Actual.PhaseSites.excluded (V:=V) F sampling.val sampling.property grid _ (bank.property ⟨i,inside⟩)
      (by rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem inside,Option.getD_some] at bond; exact bond)

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size=9) (whole : originalBlock M.root=interiorSites M.diagram.center) (hb : M.diagram.B=18)

def input (T : Marking M P hk 3 3) (b : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Binding) : Input :=
  ⟨List.ofFn (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole),b.mark,b.offset⟩

include hb in
theorem excluded_original (T : Marking M P hk 3 3) (hm : M.diagram.m=30) (one : ears M.diagram=1)
    (b : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Binding) (limit : b.mark≤9) (jumps : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole b)
    (good : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.GoodCut b (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole)) (domain : (mode (input M P hk whole T b)).isSome=true) : False := by
  have few : ears M.diagram≤1:=by omega
  let k:=input M P hk whole T b
  have real (i : Fin 9) : Unequal.B18Actual.NineUnequal.width k i=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i:=by
    unfold Unequal.B18Actual.NineUnequal.width k input
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  have originalJ : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole (Unequal.B18Actual.NineUnequal.cut k):=by
    intro i j
    rw [jumps]
    rfl
  let A:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.original_table T whole hb (by simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Shape]) few (Unequal.B18Actual.NineUnequal.cut k) rfl rfl originalJ
  have positive:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.mark_positive T whole one b jumps
  let i : Fin 9:=⟨b.mark-1,by omega⟩
  have orig:=good i b.offset (by unfold DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.cutAt;exact ite_eq_left (show b.mark=i.val+1 by dsimp [i];omega))
  apply at_table (V:=M.diagram) (hb:=hb) k (by simpa only [physical,funext real] using A) (by simp [k,input])
    (by dsimp only [k,input]; rw [List.sum_ofFn]; exact DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.total T whole hb few) _ positive limit (orig.trans_eq (real i).symm) domain
  intro v mem
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp mem
  exact DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.cap T whole hm hb few j

include hb in
theorem necessary (T : Marking M P hk 3 3) (hm : M.diagram.m=30) (one : ears M.diagram=1) :
    ∃ b,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole b ∧ DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.GoodCut b (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole) ∧
      mode (input M P hk whole T b)=none := by
  obtain ⟨b,_,_,lim,raw,valid⟩:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.physical_cut_valid T whole (by omega)
  refine ⟨b,raw,valid,?_⟩
  cases h : mode (input M P hk whole T b) with
  | none=>rfl
  | some m=>exact False.elim (excluded_original M P hk whole hb T hm one b lim raw valid (by simp [h]))

end
end DiskCovering.N30.Lower.B18.K9.Shell.Marked.B18Actual.NineMarked
