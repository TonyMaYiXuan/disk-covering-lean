module

public import DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedPayment
meta import DiskCovering.N30.Lower.B17.FullStars.FullStarRates

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedCancellation
open Root (upperRadius)
open DiskCovering.Geometry.Basic (length_vsub_swap)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.StarFaceGeometry B18.K9.Shell.Ears.NinePath B18.K9.Shell.Ears.NinePath.Ring B18.TwoEars.Fan B18.K9.Shell.Ears.TwoEars.Fan
open DiskCovering.N30.Lower.B17.FullStars.FullStarRates DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger DeepGeometry.Flux.DeepFlux Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenWord Whole.Eleven.ElevenNumbering DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes
open DiskCovering.N30.Lower.B17.FullStars.FullStarPort DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRole DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedFace
open scoped Classical BigOperators

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (hb:M.diagram.B=17) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (p:Placement) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
local notation "I" => ownerIndex M P hk hb p
local notation "v" => coord M P hk two p

def defect (f:M.diagram.Face) (a b:Fin M.diagram.B) (l r:Bool):ℝ:=
  (if l then angleAt (O D a) f-eta D a b else 0)+(if r then angleAt (O D b) f-eta D b a else 0)

def legs (s:Fin M.diagram.m) (a b:Fin M.diagram.B) (l r:Bool):ℝ:=
  (if l then 0 else B18.TwoEars.Fan.Zero.sideSq D s (O D a))+(if r then 0 else B18.TwoEars.Fan.Zero.sideSq D (O D b) s)

theorem separate (s:Fin M.diagram.m) (a b:Fin M.diagram.B) (f:M.diagram.Face) (l r:Bool):
    DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedPayment.corner M s a b f l r=
      (marked.mark/100000:ℝ)*defect M f a b l r+(marked.interface/100000:ℝ)*legs M s a b l r:=by
  have sym (x y:Fin M.diagram.m):B18.TwoEars.Fan.Zero.sideSq D x y=B18.TwoEars.Fan.Zero.sideSq D y x:=congrArg
      (fun t:ℝ=>(t/upperRadius)^2) (length_vsub_swap _ _)
  cases l <;> cases r <;> simp only [DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedPayment.corner,extra,alpha,leg,defect,legs,
    Bool.false_eq_true,ite_true,ite_false] <;> simp only [sym (O D a) s,sym s (O D b)] <;> ring

def native (u:Port M P whole):ℝ:=
  (if 0<u.2.val then DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRun.mismatch M P whole u.1 u.2 false else 0)+
  (if u.2.val+1<B15.PositiveCells.ShellFan.width M P whole u.1
    then DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRun.mismatch M P whole u.1 u.2 true else 0)

theorem defect_sum {w:Code} (H:Synchronized M P hk p whole w) (one:ears D=1):
    (∑z:Outer w,defect M (DiskCovering.N30.Lower.B17.FullStars.FullStarPort.actual M P hk p whole H z).val
      (I (start w z)) (I (stop w z)) (leftFlag z) (rightFlag z))=0:=by
  have eq (z:Outer w):defect M (DiskCovering.N30.Lower.B17.FullStars.FullStarPort.actual M P hk p whole H z).val
          (I (start w z)) (I (stop w z)) (leftFlag z) (rightFlag z)=
        native M P whole (outerEquiv M P hk p whole H z):=by
    rcases z with ⟨j,t⟩
    let q:=outerPort M P hk p whole H j t
    have lr:=endpoints M P hk hb p whole H one.le (⟨j,t⟩:Outer w)
    have wide:=H.widths j
    have small:=t.isLt
    change left M P whole q.1 q.2=I (if p.back then stop w ⟨j,t⟩ else start w ⟨j,t⟩) ∧
      right M P whole q.1 q.2=I (if p.back then start w ⟨j,t⟩ else stop w ⟨j,t⟩) at lr
    have loc:q.2.val=if p.back then widthAt w j-(t.val+1) else t.val:=rfl
    change widthAt w j=B15.PositiveCells.ShellFan.width M P whole q.1 at wide
    change defect M (atom M P whole q.1 q.2) _ _ _ _=native M P whole q
    cases b:p.back <;> simp only [b,Bool.false_eq_true,ite_false,ite_true] at lr loc
    · simp only [defect,native,leftFlag,rightFlag,decide_eq_true_eq,DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRun.mismatch,
        Bool.false_eq_true,ite_false,ite_true,lr.1,lr.2,loc,←wide]
    · have lo:0<q.2.val ↔ t.val+1<widthAt w j:=by omega
      have hi:q.2.val+1<B15.PositiveCells.ShellFan.width M P whole q.1 ↔ 0<t.val:=by omega
      simp only [defect,native,leftFlag,rightFlag,decide_eq_true_eq,DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRun.mismatch,
        Bool.false_eq_true,ite_false,ite_true,lr.1,lr.2,lo,hi]
      rw [add_comm]
  simp_rw [eq]
  rw [Equiv.sum_comp (outerEquiv M P hk p whole H),Fintype.sum_sigma]
  exact Finset.sum_eq_zero (fun j _=>DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRun.angles M P whole one.le j)

theorem legs_run {w:Code} (H:Synchronized M P hk p whole w) (one:ears D=1) (j:Whole.Eleven.ElevenGraph.Rim):
    (∑t:Fin (widthAt w j),legs M (v (lift (DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.shellId j)))
      (I (start w ⟨j,t⟩)) (I (stop w ⟨j,t⟩)) (leftFlag ⟨j,t⟩) (rightFlag ⟨j,t⟩))=
      (if 0<widthAt w j then dist M P hk two p (shellIndex j) (outerIndex (j-1))+
        dist M P hk two p (shellIndex j) (outerIndex j) else 0):=by
  let s:=v (shellIndex j)
  have id:lift (DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.shellId j)=shellIndex j:=(by decide +kernel : ∀i:Whole.Eleven.ElevenGraph.Rim,
    lift (DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.shellId i)=shellIndex i) j
  rw [id]
  let A (t:ℕ):=B18.TwoEars.Fan.Zero.sideSq D s (O D (I (location w j t)))
  let B (t:ℕ):=B18.TwoEars.Fan.Zero.sideSq D (O D (I (location w j (t+1)))) s
  have generic (n:ℕ):(∑t:Fin n,((if 0<t.val then 0 else A t.val)+(if t.val+1<n then 0 else B t.val)))=
      (if 0<n then A 0+B (n-1) else 0):=by
    cases n with
    | zero=>simp
    | succ n=>simpa using DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRun.boundary_legs (l:=fun t:Fin (n+1)=>A t.val) (r:=fun t:Fin (n+1)=>B t.val)
  simp only [legs,leftFlag,rightFlag,decide_eq_true_eq,start,stop]
  change (∑t:Fin (widthAt w j),((if 0<t.val then 0 else A t.val)+(if t.val+1<widthAt w j then 0 else B t.val)))=_
  rw [generic]
  split <;> rename_i h
  · have pos:widthAt w j-1+1=widthAt w j:=by omega
    have same:=DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedEnds.squares M P hk hb two p whole w H one j
    simp only [A,B,pos,s,same.1,same.2]
  · rfl

theorem correction_sum {w:Code} (H:Synchronized M P hk p whole w) (one:ears D=1) (T:Chart M P hk two p):
    (∑z:Outer w,DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedPayment.correction M P hk hb two p whole H z)=
    ∑t∈tiles p.model,DiskCovering.N30.Lower.B17.FullStars.FullStarInterior.interfaceCost M P hk two p marked w t:=by
  simp only [DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedPayment.correction,separate,Finset.sum_add_distrib,←Finset.mul_sum,
    defect_sum M P hk hb p whole H one,mul_zero,zero_add]
  rw [Fintype.sum_sigma,DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedJoin.total M P hk two p T w,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [legs_run M P hk hb two p whole H one j]
  split <;> simp

end
end DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedCancellation
