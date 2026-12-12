module

public import DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoTable
import DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoChecks.Part00
import DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoChecks.Part01
import DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoChecks.Part02
import DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoChecks.Part03
import DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoChecks.Part04
import DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoChecks.Part05
import DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoChecks.Part06
import DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoChecks.Part07
import DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoChecks.Part08
import DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoChecks.Part09
import DiskCovering.N30.Lower.B18.K10.Bare.Ports.TwoChecks.Part10

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBareTwoPorts
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open scoped BigOperators Fin.NatCast

private theorem roots (s : Fin 10) (p : Fin 2) :
    explorePruned (4 + p.val) s (paid s (4 + p.val)) 10 18 [] = true := by
  fin_cases p
  · exact TwoChecks.Part00.checked s
  · fin_cases s
    · exact TwoChecks.Part01.checked
    · exact TwoChecks.Part02.checked
    · exact TwoChecks.Part03.checked
    · exact TwoChecks.Part04.checked
    · exact TwoChecks.Part05.checked
    · exact TwoChecks.Part06.checked
    · exact TwoChecks.Part07.checked
    · exact TwoChecks.Part08.checked
    · exact TwoChecks.Part09.checked
    · exact TwoChecks.Part10.checked

theorem steps_pos (w : Word) (i : Fin 10) (h : 0<w.width i) : 0<steps w i:=by
  have first : 0<cost w i 0:=by unfold cost;rw [dite_eq_left h];split <;> decide
  exact first.trans_le (Finset.single_le_sum (s:=Finset.range (w.width i)) (f:=cost w i)
    (fun j _=>Nat.zero_le _) (Finset.mem_range.mpr h))

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

theorem read (i : Fin 10) : ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps.getD) i.val 0=steps W i:=by
  change (List.ofFn (steps W)).getD i.val 0=_
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

theorem tag_actual : T.tag∈marks ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps):=by
  cases e:T.tag with
  | none=>simp [marks]
  | some tag=>
    obtain ⟨i,o⟩:=tag
    obtain ⟨t,k,hi,ho,assigned⟩:=T.port i o e
    have span:=Caps.B18Actual.CapRead.true_steps W t k assigned t
    have valid:o<((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps.getD) t.val 0-1:=by rw [read M T,span];simp [ho]
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨t,List.mem_finRange _,List.mem_map.mpr
      ⟨o,List.mem_range.mpr valid,by rw [hi]⟩⟩

include hb in
theorem score (hm : M.diagram.m=30) (alt : (T.a=3 ∧ T.b=5) ∨ (T.a=4 ∧ T.b=4)) :
    Degrees.B18Actual.TenDegreeScore.score W<bound (T.a+1):=by
  have h:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareBill.score_lt M T hb hm alt
  rcases alt with a|a
  · rw [a.1] at h ⊢
    norm_num [DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareBill.credit,bound] at h ⊢
    exact_mod_cast (show (Degrees.B18Actual.TenDegreeScore.score W:ℝ)<5910 by linarith)
  · rw [a.1] at h ⊢
    norm_num [DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareBill.credit,bound] at h ⊢
    exact_mod_cast (show (Degrees.B18Actual.TenDegreeScore.score W:ℝ)<10800 by linarith)

include hb in
theorem original (hm : M.diagram.m=30) (alt : (T.a=3 ∧ T.b=5) ∨ (T.a=4 ∧ T.b=4))
    (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (on : c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices T.a T.b)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (left : ((originalWord M T.P T.ten T.whole).width) c.left=0) (right : ((originalWord M T.P T.ten T.whole).width) c.right=0)
    (inside : ∀i : Fin 10,i≠c.left → i≠c.right → 0<((originalWord M T.P T.ten T.whole).width) i) : False:=by
  have layout:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare_center T.a T.b alt c on
  have port:c.right=c.left+((T.a+1:Nat):Fin 10):=congrArg DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code.right layout
  obtain ⟨len,total,cap⟩:=Planar.B18Actual.MeasuredRing.budget M T.P T.ten T.whole hb hm T.ears_max T.tag
  have income:=score M T hb hm alt
  have nonfour : ∀i:Fin 10,steps W i≠4:=by
    intro i eq
    have item:Degrees.B18Actual.TenDegreeScore.earned W i=12462:=by simp [Degrees.B18Actual.TenDegreeScore.earned,eq]
    have z:=Finset.single_le_sum (f:=Degrees.B18Actual.TenDegreeScore.earned W) (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
    change Degrees.B18Actual.TenDegreeScore.earned W i≤Degrees.B18Actual.TenDegreeScore.score W at z
    rw [item] at z
    unfold bound at income
    split at income <;> omega
  have small : ∀u∈((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps),u≤3:=by
    intro u mem
    have allowed:=cap u mem
    obtain ⟨i,eq⟩:=List.mem_ofFn.mp (show u∈List.ofFn (steps W) from mem)
    have ex:=nonfour i
    omega
  have shape:form (T.a+1) c.left ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps)=true:=by
    apply decide_eq_true
    rw [←port]
    refine ⟨?_,?_,?_⟩
    · rw [read M T,steps,left];simp [offset]
    · rw [read M T,steps,right];simp [offset]
    · intro i l r
      rw [read M T]
      exact steps_pos W i (inside i l r)
  obtain ⟨k,splitAt⟩ : ∃k:Fin 2,T.a+1=4+k.val:=
    alt.elim (fun h=>⟨0,by rw [h.1];decide⟩) (fun h=>⟨1,by rw [h.1];decide⟩)
  have final := coversPruned (T.a+1) c.left (paid c.left (T.a+1)) [] ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps)
    (by simp [len]) small shape (by rw [len,total,splitAt]; exact roots c.left k)
  have accepted : (marks ((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps)).all (fun t=>
    let r : Fans.B18Actual.FanChart.Ring:=⟨((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps),t⟩
    decide (bound (T.a+1)≤Degrees.B18Actual.TenDegreeScore.score (Fans.B18Actual.FanChart.word r)) || DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePorts.detects c.left (T.a+1) r)=true:=by
    simpa [paid,shape] using final
  have point:=List.all_eq_true.mp accepted _ (tag_actual M T)
  have low : ¬bound (T.a+1)≤Degrees.B18Actual.TenDegreeScore.score (Fans.B18Actual.FanChart.word R):=by rw [←T.read];omega
  have req : ({ steps := (Planar.B18Actual.MeasuredRing.measured W T.tag).steps, ear := T.tag } : Fans.B18Actual.FanChart.Ring) = R := rfl
  have hit:DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePorts.detects c.left (T.a+1) R=true:=by
    simpa [low, req] using point
  rw [DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePorts.original M T hm hb alt c on src] at hit
  contradiction

end
end DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBareTwoPorts
