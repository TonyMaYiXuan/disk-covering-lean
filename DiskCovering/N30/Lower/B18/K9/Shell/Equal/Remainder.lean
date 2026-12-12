module

public import DiskCovering.N30.Lower.B18.K9.Shell.Equal.Star
public import DiskCovering.N30.Lower.B18.K9.Shell.Front
public import DiskCovering.N30.Lower.B18.K9.Shell.Marked.Exit
public import DiskCovering.N30.Lower.B18.K9.Shell.Zero.Exit
public import DiskCovering.N30.Lower.B18.Four.Mount
meta import DiskCovering.N30.Lower.B18.K9.Shell.Equal.Chart
meta import DiskCovering.N30.Lower.B18.K9.Shell.Equal.Star
meta import DiskCovering.N30.Lower.B18.K9.Shell.Front
meta import DiskCovering.N30.Lower.B18.K9.Shell.Marked.Exit
meta import DiskCovering.N30.Lower.B18.K9.Shell.Zero.Exit
meta import DiskCovering.N30.Lower.B18.Four.Mount

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualRemainder
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open Unequal.B18Actual.NineUnequal Unequal.PriceBank.B18Actual.NineUnequal DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineScore DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualChart DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualFacePrices
open DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual
open DiskCovering.N30.Lower.B18.K9.Shell.Marked.B18Actual
open scoped BigOperators

def fits (k : Input) (p : Fin 4) (u : Pose) := decide (∀i : Fin 9,tagged p u i=true → width k i=0)
def analytic (k : Input) :=
  let s:=enhanced (width k) k.mark
  decide (∀p : Fin 4,∀u : Pose,fits k p u=true → s<threshold p)
def shortRod (k : Input) := decide (∃z : Fin 3,∃f : Fin 9,f.val≠3*z.val ∧ k.mark=f.val+1 ∧
  ∀i : Fin 9,width k i=if i.val=3*z.val then 0 else if i=f then 4 else 2)
def paid (k : Input) := if k.mark=0 then (NineZero.mode k.digits).isSome
  else (NineMarked.mode ⟨k.digits,k.mark,k.offset⟩).isSome

def portRate (k : Input) := decide (k.digits.count 3<2)
def heading (k : Input) : Pose := (Fin.ofNat 3 (k.digits.idxOf 4/3),false)
def gain (p : Bool) (u : Pose) (i : Fin 9) (n : Nat) : Nat :=
  if n=4 then (if p ∧ i=sh u 0 then 2575 else 1484) else if n=3 then 297 else 0
def paidFour (k : Input) :=
  let p:=portRate k
  let u:=heading k
  decide ((p=true → width k (sh u 0)=4) ∧
    (∀i : Fin 9,k.mark=i.val+1 → width k i=4) ∧
    (if p then 2575 else 2078)≤∑i,gain p u i (width k i))

/-- The projected three-step price rules out all zero receivers in the remainder.
Exactly one surviving receiver has four steps and its original ear offset is retained. -/
def residual (k : Input) : Bool :=
  let z:=k.digits.count 0
  let h:=k.digits.count 4
  let t:=k.digits.count 3
  let cut:=width k (Fin.ofNat 9 (k.mark-1))
  let onPort:=k.digits.idxOf 4%3=0
  paidFour k && (if h=1 ∧ z=0 then
    if k.mark=0 then decide (t=2 ∨ t=1 ∧ onPort)
    else decide (cut=4 ∧ (t=2 ∨ t≤1 ∧ onPort))
  else false)

def test (k : Input) := !analytic k || DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineFront.constant k || paid k || shortRod k || residual k

theorem certificate (a b : Fin 5) : (rawMembers a b).all test=true:=by
  revert a b; native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=9)
variable (whole : originalBlock M.root=interiorSites M.diagram.center) (hb : M.diagram.B=18) (T : Marking M P hk 3 3)
def input (B : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Binding) : Input:=⟨List.ofFn (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole),B.mark,if B.mark=0 then 0 else B.offset⟩

include hb in
theorem necessary (hm : M.diagram.m=30) : ∃B,B.mark≤9 ∧ DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole B ∧
    DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.GoodCut B (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole) ∧ residual (input M P hk whole T B)=true:=by
  let few:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars.at_most_one M hm hb
  obtain ⟨B,_,_,bound,j,g⟩:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.physical_cut_valid T whole few
  let k:=input M P hk whole T B
  have read : width k=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole:=by
    funext i
    dsimp only [width,k,input]; rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  have slot (live : k.mark≠0) : k.offset+2≤k.digits.getD (k.mark-1) 0:=by
    have nonzero : B.mark≠0:=live
    let i : Fin 9:=⟨B.mark-1,by omega⟩
    have mark : B.mark=i.val+1:=by dsimp [i];omega
    have fit:=g i B.offset (show DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.cutAt B i=some B.offset from ite_eq_left mark)
    change (if B.mark=0 then 0 else B.offset)+2≤width k i
    rw [ite_eq_right nonzero,read];exact fit
  obtain ⟨a,b,on⟩:=raw_member k (by simp [k,input]) (by simp only [k,input,List.sum_ofFn]; exact DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.total T whole hb few)
    (by intro n mem;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp mem;exact DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.cap T whole hm hb few i)
    bound (by intro no; change B.mark=0 at no;simp [k,input,no]) slot
  have A : analytic k=true:=by
    apply decide_eq_true
    intro p u zero
    have mask:=of_decide_eq_true zero
    have hit : DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualOriginal.zeros T whole p u:=by intro i hi; rw [←read]; exact mask i hi
    rw [read]
    exact DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualOriginal.constrained T whole hm hb p u hit B j g
  have rule:=List.all_eq_true.mp (certificate a b) k on
  simp only [test,A,Bool.not_true,Bool.false_or,Bool.or_eq_true_iff] at rule
  rcases rule with (((two|priced)|four)|rest)
  · have eq:=of_decide_eq_true two
    rw [read] at eq
    exact (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineAllTwo.excluded M P hk whole hb T hm (by simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Shape]) eq).elim
  · by_cases no : B.mark=0
    · have e : ears M.diagram=0:=by
        by_contra! bad
        have positive:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.mark_positive T whole (show ears M.diagram=1 by omega) B j
        omega
      have ok : (NineZero.mode (List.ofFn (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole))).isSome=true:=by simpa [paid,k,input,no] using priced
      exact (Zero.B18Actual.NineZero.excluded_original M P hk whole hb T hm e ok).elim
    · by_cases e : ears M.diagram=0
      · let i : Fin 9:=⟨B.mark-1,by omega⟩
        obtain ⟨v,cut⟩:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineScore.double_at T whole i B j g (by dsimp [i];omega)
        rcases DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.cut_word whole few with ⟨_,all⟩|⟨one,_⟩
        · rw [all] at cut;omega
        · omega
      · have one : ears M.diagram=1:=by omega
        have ok : (NineMarked.mode (Marked.B18Actual.NineMarked.input M P hk whole T B)).isSome=true:=by
          simpa only [paid,k,input,Marked.B18Actual.NineMarked.input,ite_eq_right no] using priced
        exact (Marked.B18Actual.NineMarked.excluded_original M P hk whole hb T hm one B bound j g ok).elim
  · obtain ⟨z,f,apart,mark,word⟩:=of_decide_eq_true four
    obtain ⟨port,cut⟩:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineScore.double_at T whole f B j g mark
    rw [read] at word
    rcases DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.cut_word whole few with ⟨_,all⟩|⟨one,_⟩
    · rw [all] at cut;omega
    · exact (Four.B18Actual.FourMount.original_four_excluded T whole hb one z f apart word ⟨port,cut⟩).elim
  · exact ⟨B,bound,j,g,rest⟩

end
end DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualRemainder
