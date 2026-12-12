module

public import DiskCovering.N30.Lower.B18.Planar.Collar.Early

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Planar.B18Actual.MeasuredRing
open DiskCovering.Geometry.Basic (length)
open K10.B18Actual.TenOuter DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile B15.PositiveCells.ShellFan Classification.EighteenFan.OuterPairs
open scoped BigOperators

def measured (w : Word) (cut : Option (Nat×Nat)) : Fans.B18Actual.FanChart.Ring :=
  ⟨List.ofFn (steps w),cut⟩

private theorem widths (W : Word) (tag : Option (Nat×Nat)) (i : Fin 10) :
    ((measured W tag).steps.getD i.val 0)=steps W i := by
  change (List.ofFn (steps W)).getD i.val 0=_
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

private theorem word_eq (a b : Word) (width : ∀i,a.width i=b.width i)
    (skip : ∀i j,a.skip i j=b.skip i (j.cast (width i))) : a=b := by
  obtain ⟨u,f⟩:=a
  obtain ⟨v,g⟩:=b
  change ∀i,u i=v i at width
  have h:=funext width
  subst v
  have e : f=g:=by funext i j;exact skip i j
  subst g;rfl

theorem read_one (W : Word) (t : Fin 10) (h : Fin (W.width t)) (cut : Caps.B18Actual.CapRead.marked W t h.val) :
    W=Fans.B18Actual.FanChart.word (measured W (some (t.val,h.val))) := by
  let tag:=some (t.val,h.val)
  have counts (i : Fin 10) : W.width i=(Fans.B18Actual.FanChart.word (measured W tag)).width i:=by
    change W.width i=(measured W tag).steps.getD i.val 0 - (if tag.map Prod.fst=some i.val then 1 else 0)
    rw [widths,Caps.B18Actual.CapRead.true_steps W t h cut]
    by_cases eq : i=t
    · subst t;simp [tag]
    · have uneq : t.val≠i.val:=fun same=>eq (Fin.ext same.symm)
      simp [tag,eq,uneq]
  apply word_eq _ _ counts
  intro i j
  rw [cut]
  change decide (i=t ∧ j.val=h.val)=decide (some (t.val,h.val)=some (i.val,j.val))
  congr 1
  apply propext
  constructor
  · rintro ⟨rfl,e⟩;rw [e]
  · intro e
    have p:=Option.some.inj e
    exact ⟨Fin.ext (congrArg Prod.fst p).symm,(congrArg Prod.snd p).symm⟩

theorem read_none (W : Word) (uncut : ∀i j,W.skip i j=false) :
    W=Fans.B18Actual.FanChart.word (measured W none) := by
  have step (i : Fin 10) : steps W i=W.width i:=by
    unfold steps offset
    rw [←Fin.sum_univ_eq_sum_range (cost W i) (W.width i)]
    have unit (j : Fin (W.width i)) : cost W i j.val=1:=by
      rw [cost,dite_eq_left j.isLt,uncut];rfl
    simp [unit]
  apply word_eq _ _ (fun i => by
    change W.width i=(measured W none).steps.getD i.val 0 - 0
    rw [widths,step,Nat.sub_zero])
  intro i j
  exact uncut i j

/-- In these measured coordinates owner zero begins at the last outside face
before shell zero. The actual ear position only suppresses incompatible
ordinary chains. The center and its orientation never enter this test. -/
def possible (r : Fans.B18Actual.FanChart.Ring) :=
  let fs:=Collar.B18Actual.CollarEarly.rows (Fans.B18Actual.FanChart.word r)
  !(Fans.Window.B18Actual.FanClosure.negative fs (Fans.B18Actual.FanChart.hintsAt fs r 0))

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18)
local notation "W" => originalWord M P hk whole

theorem original (few : ears D≤1) :
    ∃tag : Option (Nat×Nat),W=Fans.B18Actual.FanChart.word (measured W tag) ∧
      (tag=none ↔ ears D=0) ∧
      (∀i h,tag=some (i,h) → ∃t : Fin 10,∃k : Fin (((originalWord M P hk whole).width) t),
        i=t.val ∧ h=k.val ∧ Caps.B18Actual.CapRead.marked W t k.val) := by
  by_cases zero : ears D=0
  · have empty:=Finset.card_eq_zero.mp ((DiskCovering.N30.Lower.B18.Planar.B18Actual.RunGeometry.ear_count M P whole few).trans zero)
    have noCuts (i : Fin 10) (j : Fin (((originalWord M P hk whole).width) i)) : ((originalWord M P hk whole).skip) i j=false:=by
      change decide (jump M P whole (shellIdx M P hk i) j=2)=false
      apply decide_eq_false_iff_not.mpr
      intro two
      have member : (⟨shellIdx M P hk i,j⟩ : Port M P whole)∈DiskCovering.N30.Lower.B18.Planar.B18Actual.RunGeometry.marked M P whole:=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,two⟩
      rw [empty] at member
      exact Finset.notMem_empty _ member
    exact ⟨none,read_none W noCuts,by simp [zero],by simp⟩
  · have one : ears D=1:=by omega
    obtain ⟨t,h,assigned⟩:=Caps.B18Actual.CapRead.original M P hk whole one
    refine ⟨some (t.val,h.val),read_one W t h assigned,by simp [zero],?_⟩
    intro i k eq
    have same:=Option.some.inj eq
    exact ⟨t,h,(congrArg Prod.fst same).symm,(congrArg Prod.snd same).symm,assigned⟩

include hb in
theorem budget (hm : M.diagram.m=30) (few : ears D≤1) (tag : Option (Nat×Nat)) :
    (measured W tag).steps.length=10 ∧ (measured W tag).steps.sum=18 ∧ ∀d∈(measured W tag).steps,d≤4 := by
  have span:=Classification.EighteenFan.OuterPairs.mixed_span M P whole few
  have sums (i : Fin 10) : steps W i=∑j,jump M P whole (shellIdx M P hk i) j:=
    (true_offset M P hk whole span i (((originalWord M P hk whole).width) i)).trans (DiskCovering.N30.Lower.B18.Planar.B18Actual.RunGeometry.sum_steps M P whole _)
  refine ⟨by simp [measured],?_,?_⟩
  · change (List.ofFn (steps W)).sum=18
    rw [List.sum_ofFn]
    simp_rw [sums]
    exact ((finCongr hk.symm).sum_comp (fun i=>∑j,jump M P whole i j)).trans ((runs M P whole few).total.trans hb)
  · intro d mem
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp mem
    change offset W i (((originalWord M P hk whole).width) i)≤4
    rw [true_offset M P hk whole span]
    exact (DiskCovering.N30.Lower.B18.Planar.B18Actual.RunGeometry.prefix_cap M P whole ⟨by omega,by omega⟩ hm.le few (shellIdx M P hk i) _ le_rfl).1

include whole hb in
theorem original_collar (hm : M.diagram.m=30) (x y : Fin M.diagram.m) (pair : deepSites M.diagram.center={x,y})
    (edge : VoronoiAdjacent M.diagram.center x y) (few : ears D≤1) :
    ∃tag : Option (Nat×Nat),W=Fans.B18Actual.FanChart.word (measured W tag) ∧
      ((tag=none) ↔ ears D=0) ∧
      (∀i h,tag=some (i,h) → ∃t : Fin 10,∃k : Fin (((originalWord M P hk whole).width) t),
        i=t.val ∧ h=k.val ∧ Caps.B18Actual.CapRead.marked W t k.val) ∧
      (measured W tag).steps.length=10 ∧ (measured W tag).steps.sum=18 ∧
      (∀d∈(measured W tag).steps,d≤4) ∧ possible (measured W tag)=true := by
  obtain ⟨tag,read,ears,source⟩:=original M P hk whole few
  obtain ⟨length,sum,range⟩:=budget M P hk whole hb hm few tag
  refine ⟨tag,read,ears,source,length,sum,range,?_⟩
  let fc:=Collar.B18Actual.CollarEarly.rows (Fans.B18Actual.FanChart.word (measured W tag))
  have good : Fans.Window.B18Actual.FanClosure.negative fc (Fans.B18Actual.FanChart.hintsAt fc (measured W tag) 0)=false:=by
    have h:=Collar.B18Actual.CollarEarly.ordinary M P hk whole hb x y hm pair edge (Fans.B18Actual.FanChart.hintsAt fc (measured W tag) 0)
    exact (congrArg (fun fs=>Fans.Window.B18Actual.FanClosure.negative fs (Fans.B18Actual.FanChart.hintsAt fc (measured W tag) 0))
      (congrArg Collar.B18Actual.CollarEarly.rows read)).symm.trans h
  change (!Fans.Window.B18Actual.FanClosure.negative fc (Fans.B18Actual.FanChart.hintsAt fc (measured W tag) 0))=true
  rw [good];rfl

end
end DiskCovering.N30.Lower.B18.Planar.B18Actual.MeasuredRing
