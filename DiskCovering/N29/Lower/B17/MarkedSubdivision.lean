module

public import DiskCovering.N29.Lower.B17.MarkedSweep

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle Exact.Interval

def shellBand (marked : Bool) : Bounds := ⟨1209/800,if marked then 2+391/800 else 441631/100000⟩
def ownerBand : Bounds := ⟨2809/800,441631/100000⟩
def phaseBand : Bounds := ⟨-607/1000,607/1000⟩
def rootWindow (role : Fin 3) (ma mb : Bool) : Window :=
  if role=1 then ⟨ownerBand,shellBand ma,shellBand mb,phaseBand,phaseBand⟩
  else ⟨shellBand ma,ownerBand,ownerBand,phaseBand,phaseBand⟩
def receipt (w : List Int) (a b : Fin 2) (j : Slot) (box : Window) : Receipt :=
  ⟨kind j,decide ((sourceState w j).1∈markedSites a b),decide ((targetState w j).1∈markedSites a b),box⟩
def rootOf (w : List Int) (a b : Fin 2) (j : Slot) :=
  let u := receipt w a b j ⟨ownerBand,ownerBand,ownerBand,phaseBand,phaseBand⟩
  rootWindow u.role u.oldMark u.newMark

theorem rooted {w : List Int} {z : Fin 29→Point} {a b : Fin 2} {j : Slot} (C : ChartDomain w z a b j) :
    encloses (rootOf w a b j) (coordinates w z j) := by
  have bands {s : State} (t : StateDomain z a b s) :
      Contains (shellBand (decide (s.1∈markedSites a b))) (length (z s.1)) ∧
      Contains ownerBand (length (z s.2)) ∧ Contains phaseBand (δ z s) := by
    have owner : Contains ownerBand (length (z s.2)) := by
      dsimp only [Contains,ownerBand]
      push_cast
      have e : Q-1=2809/800 := by norm_num [Q]
      exact ⟨e ▸ t.owner.1,t.owner.2⟩
    have ang : Contains phaseBand (δ z s) := by
      dsimp only [Contains,phaseBand]
      push_cast
      simpa only [neg_div] using _root_.abs_le.mp t.phase
    have e : A=1209/800 := by norm_num [A,Q]
    refine ⟨?_,owner,ang⟩
    by_cases m : s.1∈markedSites a b
    · simp only [shellBand,m,decide_true,ite_true,Contains]
      push_cast
      refine ⟨e ▸ t.shell.1,?_⟩
      have eb : E=391/800 := by norm_num [E,Q]
      rw [←eb]
      exact (t.marked m).2
    · simp only [shellBand,m,decide_false,Contains]
      push_cast
      exact ⟨e ▸ t.shell.1,t.shell.2⟩
  obtain ⟨s,o,δs⟩ := bands C.start
  obtain ⟨v,p,δv⟩ := bands C.stop
  by_cases k : j.val<16
  · have tag : kind j≠1 := by unfold kind;split <;> simp
    simp only [rootOf,receipt,rootWindow,coordinates,k,ite_true,tag,ite_false,encloses]
    exact ⟨s,o,p,δs,δv⟩
  · have tag : kind j=1 := by simp [kind,k,show j.val≠0 by omega]
    simp only [rootOf,receipt,rootWindow,coordinates,k,ite_false,tag,ite_true,encloses]
    exact ⟨o,s,v,δs,δv⟩

theorem fits_of_coordinates {w : List Int} {z : Fin 29→Point} {a b : Fin 2} {j : Slot} {win : Window}
    (C : ChartDomain w z a b j) (located : encloses win (coordinates w z j)) : fits w z a b j (receipt w a b j win) := by
  by_cases k : j.val<16
  · have tag : kind j≠1 := by unfold kind;split <;> simp
    have common := (C.ownerStep k).1
    simp only [coordinates,k,ite_true,encloses] at located
    exact ⟨rfl,rfl,rfl,by simpa [receipt,startShell,startOwner,inState,tag] using And.intro located.1 ⟨located.2.1,located.2.2.2.1⟩,
      by simpa [receipt,endShell,endOwner,inState,tag,←common] using And.intro located.1 ⟨located.2.2.1,located.2.2.2.2⟩⟩
  · have tag : kind j=1 := by simp [kind,k,show j.val≠0 by omega]
    have common := C.shellStep (by omega : 16≤j.val)
    simp only [coordinates,k,ite_false,encloses] at located
    exact ⟨rfl,rfl,rfl,by simpa [receipt,startShell,startOwner,inState,tag] using And.intro located.2.1 ⟨located.1,located.2.2.2.1⟩,
      by simpa [receipt,endShell,endOwner,inState,tag,←common] using And.intro located.2.2.1 ⟨located.1,located.2.2.2.2⟩⟩

structure Index where
  h : Fin 4
  v : Fin 4
  y : Fin 4
  α : Fin 4
  β : Fin 4
  deriving DecidableEq,Inhabited
def grid (b : Bounds) (k : Nat) := b.lo+(b.hi-b.lo)*k/4
def part (b : Bounds) (k : Fin 4) : Bounds := ⟨grid b k.val,grid b (k.val+1)⟩
def cell (w : Window) (c : Index) : Window := ⟨part w.h c.h,part w.v c.v,part w.y c.y,part w.α c.α,part w.β c.β⟩

theorem cover {w : Window} {p : Coordinates} (inside : encloses w p) : ∃ j : Index,encloses (cell w j) p := by
  have tile {b : Bounds} {x : ℝ} (m : Contains b x) : ∃ k : Fin 4,Contains (part b k) x := by
    have start : grid b 0=b.lo := by simp [grid]
    have stop : grid b 4=b.hi := by dsimp [grid];ring
    exact Fan.B17Unit22.FanProduct.bin (fun k => (grid b k:ℝ)) x (n:=3) (start.symm ▸ m.1) (stop.symm ▸ m.2)
  obtain ⟨h,v,y,α,β⟩ := inside
  obtain ⟨i,m⟩ := tile h;obtain ⟨j,n⟩ := tile v;obtain ⟨k,o⟩ := tile y
  obtain ⟨a,c⟩ := tile α;obtain ⟨b,d⟩ := tile β
  exact ⟨⟨i,j,k,a,b⟩,m,n,o,c,d⟩

noncomputable section
def gridResidual {n : Nat} (w : List Int) (d : Fin n→Point) (l : Fin 29 ↪ Fin n) :=
  let z := scaledSite d l
  ∃ a b : Fin 2,a≠b ∧ length (pairAt d l a)≤E ∧ A<length (pairAt d l b) ∧
    ∃ j : Slot,ChartDomain w z a b j ∧ feasible w z j ∧ unpaid w z a b j ∧ (∀ u∈samples,¬fits w z a b j u) ∧
    ∃ i : Index, let win := cell (rootOf w a b j) i
      encloses win (coordinates w z j) ∧ infeasible win=false ∧ phaseImpossible (receipt w a b j win)=false ∧ check (receipt w a b j win)=false

theorem actual_grid {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {i : Nat} (special : Fan.B17Unit22.FanFine.isRadial T.word i=true)
    (H : feasibleResidual T.word d T.label) : gridResidual T.word d T.label := by
  obtain ⟨a,b,ne,near,far,j,C,F,debt,old⟩ := H
  obtain ⟨v,where_⟩ := cover (rooted C)
  obtain ⟨row,mem,m⟩ := List.any_eq_true.mp special
  obtain ⟨_,e,_⟩ := of_decide_eq_true m
  have rule : roles T.word=true := e ▸ List.all_eq_true.mp original_roles row mem
  refine ⟨a,b,ne,near,far,j,C,F,debt,old,v,where_,?_,?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro reject
    exact prevents reject where_ (actual_cartesian C F)
  · apply Bool.eq_false_iff.mpr
    intro reject
    exact phase_reject reject where_ (real_sweep T L cap special C)
  · apply Bool.eq_false_iff.mpr
    intro pay
    exact fund ne near rule C (fits_of_coordinates C where_) pay debt

end
end DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart
