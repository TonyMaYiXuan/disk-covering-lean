module

public import DiskCovering.N30.Lower.B18.K9.Shell.Balanced.Exit
meta import DiskCovering.N30.Lower.B18.K9.Shell.Balanced.Exit

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualMotion

open Planar.Phases.B18Actual.PhaseBounds Four.B18Actual.FourCircle Four.B18Actual.FourAngle B17.Whole.Nine.NineAnnulus.Prices
open scoped BigOperators

structure Pose where
  third : Fin 3
  back : Bool
  deriving Inhabited, DecidableEq

def poses := (List.finRange 3).flatMap (fun i=>[Pose.mk i false,Pose.mk i true])
def fs := DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.sourceFor 3 3 (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.neutral 0 0) (fun _=>2)
def shellBase (q : Pose) : Fin 9 := Fin.ofNat 9 (3*q.third.val)
def pinBase (q : Pose) : Fin 18 := Fin.ofNat 18 (6*q.third.val + if q.back then 1 else 0)
def ownerBase (q : Pose) : Fin 18 := Fin.ofNat 18 (6*q.third.val + if q.back then 2 else 0)
def vertex (q : Pose) (v : Nat) :=
  if v<18 then (shift (pinBase q) q.back (Fin.ofNat 18 v)).val
  else if v<36 then DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.own (shift (ownerBase q) q.back (Fin.ofNat 18 (v-18))).val
  else if v<45 then DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.rim (shift (shellBase q) q.back (Fin.ofNat 9 (v-36)))
  else 45+(shift (if q.back then q.third-1 else q.third) q.back (Fin.ofNat 3 (v-45))).val

def image (q : Pose) (v : Nat) := if v<48 then vertex q v else
  let row:=((fs[v-48]?).getD []).map (vertex q)
  48+(fs.map List.toFinset).idxOf row.toFinset

private def fit (q : Pose) :=
  let ws:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.wireRows fs
  let names:=Array.ofFn (fun i : Fin 88=>image q i.val)
  ws.all (fun e=>decide (e.1<88 ∧ e.2<88 ∧ (names.getD e.1 99,names.getD e.2 99)∈ws))

private theorem all_motions : ∀(i : Fin 3) (b : Bool),fit ⟨i,b⟩=true := by native_decide
theorem pay (q : Pose) (e : Nat×Nat) (mem : e∈DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.wireRows fs) :
    (image q e.1,image q e.2)∈DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.wireRows fs := by
  obtain ⟨a,b,pair⟩:=of_decide_eq_true (List.all_eq_true.mp (all_motions q.third q.back) e mem)
  simpa [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,a,b] using pair

def atPin (q : Pose) := shift (pinBase q) q.back
def atGap (q : Pose) (i : Fin 18) := if q.back then atPin q (i+1) else atPin q i
def unGap (q : Pose) (i : Fin 18) := if q.back then pinBase q-i-1 else i-pinBase q

theorem inverse : ∀(s : Fin 3) (b : Bool) (i : Fin 18),
    atGap ⟨s,b⟩ (unGap ⟨s,b⟩ i)=i ∧ unGap ⟨s,b⟩ (atGap ⟨s,b⟩ i)=i := by native_decide
def permutation (q : Pose) : Fin 18 ≃ Fin 18 :=
  ⟨atGap q,unGap q,fun i=>(inverse q.third q.back i).2,fun i=>(inverse q.third q.back i).1⟩

def action (q : Pose) (a : Chord) : Chord×Bool :=
  let i:=atPin q (if q.back then dst a.val else src a.val)
  let j:=atPin q (if q.back then src a.val else dst a.val)
  let b:=Planar.Phases.B18Actual.PhaseRods.arcOf i j
  (b,decide (src b.val≠i))

private def lookup (q : Pose) (a : Chord) (j : Fin 18) := useGap a.val (unGap q j)
private def transported (q : Pose) (a : Chord) (j : Fin 18) :=
  let (b,flip):=action q a
  if flip then 1-useGap b.val j else useGap b.val j

private theorem all_arcs : ∀(s : Fin 3) (v : Bool) (a : Chord) (j : Fin 18),
    lookup ⟨s,v⟩ a j=transported ⟨s,v⟩ a j := by native_decide

def mapped (key : Chord×Bool) (w : Window) : Window :=
  if key.2 then ⟨key.1,unit-w.hi,unit-w.lo⟩ else ⟨key.1,w.lo,w.hi⟩

/-- The ordering agrees with the arc numbering and then the complement bit.
Cuts that have the same two labels are inserted only once. -/
def keys (a : Chord) :=
  let real:=poses.map (fun q=>action q a)
  ((List.finRange 153).flatMap (fun i=>[(i,false),(i,true)])).filter (fun k=>decide (k∈real))

def orbit (w : Window) := (keys w.arc).map (fun k=>mapped k w)

noncomputable section

theorem pin_index (q : Pose) (i : Fin 18) : image q i.val=(atPin q i).val:=by
  simp [image,vertex,atPin,i.isLt,show i.val<48 by omega,Fin.ofNat,Nat.mod_eq_of_lt i.isLt]

def phase (q : Pose) (x : Fin 18→ℝ) := Planar.B18Actual.OriginalAngle.lift x (pinBase q) q.back

private theorem fromGap (x : Fin 18→ℝ) (i : Fin 18) : gaps x i=Classification.OwnerRealizations.gap x i:=by
  by_cases h : i+1 < i <;> simp [gaps,wrap,Classification.OwnerRealizations.gap,h]

theorem measured_gaps (q : Pose) (x : Fin 18→ℝ) (i : Fin 18) :
    gaps (phase q x) i=gaps x (atGap q i) := by
  rw [fromGap,fromGap,phase,Planar.B18Actual.OriginalAngle.lift_gap]
  cases q with
  | mk s b => cases b <;> rfl

theorem points (q : Pose) (x : Fin 18→ℝ) (i : Fin 18) :
    B17.Whole.Nine.NineAnnulus.Prices.mirror q.back (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (x (atPin q i)))=
      DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (phase q x i) := by
  cases q with
  | mk s b=>
    cases b <;> simp only [phase,Planar.B18Actual.OriginalAngle.lift,Planar.B18Actual.OriginalAngle.seam,
      atPin,shift,Planar.B18Actual.OriginalAngle.shift,B17.Whole.Nine.NineAnnulus.Prices.mirror,ite_true,ite_false,Bool.false_eq_true]
    all_goals
      split_ifs <;> simp [DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint,mul_add,Real.cos_add_two_pi,Real.sin_add_two_pi]

def moved {r : ℝ} (q : Pose) (F : Lenses.B18Actual.LensWindows.Frame r fs) : Lenses.B18Actual.LensWindows.Frame r fs := by
  let z:=fun i=>B17.Whole.Nine.NineAnnulus.Prices.mirror q.back (F.measure.point (image q i))
  have p (i : Fin 18) : z i.val=DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint (phase q F.phase i):=by
    dsimp only [z];rw [pin_index,F.pins];exact points q F.phase i
  refine ⟨⟨z,?_,?_,?_⟩,phase q F.phase,p,?_,?_⟩
  · intro e h;dsimp only [z];rw [B17.Whole.Nine.NineAnnulus.Prices.mirror_dist];exact F.measure.wires (image q e.1,image q e.2) (pay q e h)
  · intro i;rw [p];exact DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint_sqNorm _
  · dsimp only [z];simp_rw [pin_index];exact F.measure.area.trans_eq
      (congrArg (fun u : ℝ=>(1/2)*u) (circulation (pinBase q) q.back (fun j=>F.measure.point j.val)).symm)
  · intro i;rw [measured_gaps];exact F.positive _
  · intro i;rw [measured_gaps];exact F.maximum _

theorem arc (q : Pose) (x : Fin 18→ℝ) (a : Chord) :
    time (phase q x) a=(if (action q a).2 then 1-time x (action q a).1 else time x (action q a).1) := by
  have rename : (∑i,(useGap a.val i:ℝ)*gaps x (atGap q i))=∑j,(lookup q a j:ℝ)*gaps x j:=by
    simpa [permutation,lookup,(inverse q.third q.back _).2] using
      (permutation q).sum_comp (fun j=>(lookup q a j:ℝ)*gaps x j)
  simp only [time,angle,measured_gaps,rename,all_arcs q.third q.back]
  cases h : (action q a).2 <;> simp [transported,h,sub_mul,Finset.sum_sub_distrib,total_gaps]

theorem orbit_sound {r : ℝ} (w : Window) (all : ∀F : Lenses.B18Actual.LensWindows.Frame r fs,holds F.phase w)
    (F : Lenses.B18Actual.LensWindows.Frame r fs) (s : Window) (on : s∈orbit w) : holds F.phase s := by
  obtain ⟨k,inKeys,rfl⟩:=List.mem_map.mp on
  have yes:=of_decide_eq_true (List.mem_filter.mp inKeys).2
  obtain ⟨q,_,eq⟩:=List.mem_map.mp yes
  subst k
  obtain ⟨lower,upper⟩:=all (moved q F)
  change _≤time (phase q F.phase) w.arc*1000000 at lower
  change time (phase q F.phase) w.arc*1000000≤_ at upper
  rw [arc] at lower upper
  cases h : (action q w.arc).2
  · simp only [mapped,h,Bool.false_eq_true,ite_false,holds] at lower upper ⊢
    exact ⟨lower,upper⟩
  · simp only [mapped,h,ite_true,holds,Int.cast_sub,unit] at lower upper ⊢
    push_cast; constructor <;> linarith only [lower,upper]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualMotion
