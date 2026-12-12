module

public import DiskCovering.N30.Lower.B18.K9.Shell.Zero.Book
meta import DiskCovering.N30.Lower.B18.K9.Shell.Zero.Book

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineZero
open Root (radius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NinePhaseChart DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.EighteenFan.Dominant.Triangle Classification.B17Profile.Outer.SeventeenProfile

def accepts (w : List Nat) :=
  match mode w with
  | none=>true
  | some m=>
    let p:=poseFor m w
    let v:=viewed w p
    let i:=selected m v
    mounts w p && decide (i<bank.val.size) && Planar.Phases.B18Actual.PhaseSites.attaches (rows v) (bank.val.getD i default)

private theorem initial0 : (words 0).all accepts=true := by native_decide
private theorem initial1 : (words 1).all accepts=true := by native_decide
private theorem initial2 : (words 2).all accepts=true := by native_decide
private theorem initial3 : (words 3).all accepts=true := by native_decide
private theorem initial4 : (words 4).all accepts=true := by native_decide

theorem complete (a : Fin 5) (w : List Nat) (on : w∈words a) : accepts w=true := by
  have all : (words a).all accepts=true:=by
    fin_cases a
    · exact initial0
    · exact initial1
    · exact initial2
    · exact initial3
    · exact initial4
  exact List.all_eq_true.mp all w on

noncomputable section

theorem excluded_at_table {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B=18}
    (w : List Nat) (A : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Table V hb (rows w)) (size : w.length=9)
    (sum : w.sum=18) (maximum : ∀i∈w,i≤4) (found : (mode w).isSome=true) : False := by
  obtain ⟨a,on⟩:=member w size sum maximum
  have ok:=complete a w on
  cases e : mode w with
  | none=>simp [e] at found
  | some m=>
    rw [accepts,e] at ok
    let p:=poseFor m w
    let i:=selected m (viewed w p)
    obtain ⟨pre,bond⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨move,num⟩:=Bool.and_eq_true_iff.mp pre
    have inside : i<bank.val.size:=of_decide_eq_true num
    obtain ⟨F⟩:=frame w p A move
    exact Planar.Phases.B18Actual.PhaseSites.excluded (V:=V) F sampling.val sampling.property grid _ (bank.property ⟨i,inside⟩)
      (by rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem inside,Option.getD_some] at bond; exact bond)

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size=9) (whole : originalBlock M.root=interiorSites M.diagram.center) (hb : M.diagram.B=18)

include hb in
theorem excluded_original (T : Marking M P hk 3 3) (hm : M.diagram.m=30) (zero : ears M.diagram=0)
    (domain : (mode (List.ofFn (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole))).isSome=true) : False := by
  have few : ears M.diagram≤1:=by omega
  have straight : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.neutral 0 0):=by
    rcases DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.cut_word whole few with ⟨_,plain⟩|⟨one,_,_⟩
    · intro i j;simpa [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.neutral] using plain _ j
    · omega
  let w:=List.ofFn (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole)
  let A:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.original_table T whole hb (by simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Shape]) few
    (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.neutral 0 0) rfl rfl straight
  have real (i : Fin 9) : widths w i=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i:=by
    unfold widths w
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  apply excluded_at_table (V:=M.diagram) (hb:=hb) w (by simpa only [rows,funext real] using A)
    (by simp [w]) (by dsimp only [w]; rw [List.sum_ofFn]; exact DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.total T whole hb few) _ domain
  intro v mem
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp mem
  exact DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.cap T whole hm hb few i

end
end DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineZero
