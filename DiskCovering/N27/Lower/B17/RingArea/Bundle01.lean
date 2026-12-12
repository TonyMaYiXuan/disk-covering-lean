module

public import DiskCovering.N27.Lower.B17.RingArea.Bundle00
meta import DiskCovering.N27.Lower.B17.RingArea.Bundle00
public import DiskCovering.N27.Lower.B17.RingArea.Thin
public import DiskCovering.N27.Lower.Classification.Bundle06

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
open DiskCovering.N27.Root (upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Rod (orient)

structure Action where
  offset : Nat
  base : Nat
  reverse : Bool
  deriving DecidableEq, Repr

def Action.shell (a : Action) (k i : Nat) : Nat :=
  if a.reverse then (a.offset+2*k-i)%k else (a.offset+i)%k

def Action.owner (a : Action) (i : Nat) : Fin 17 :=
  if a.reverse then oi (a.base+17-i) else oi (a.base+i)

def Action.lookup (a : Action) (s : Shape) (i : Nat) : Port :=
  let k := s.word.length
  if i<17 then .anchor (if a.reverse then oi (a.base+33-i) else oi (a.base+i))
  else if i<34 then .owner (a.owner (i-17))
  else if i<34+k then .shell (a.shell k (i-34))
  else let j := s.selected.getD (i-(34+k)) 0
       .witness (a.shell k (if a.reverse then j+1 else j))

def Action.mount (a : Action) (s : Shape) : Mount :=
  ⟨a.reverse,((List.range (34+s.word.length+s.selected.length)).map (a.lookup s)).toArray⟩

structure Transport where
  source : Nat
  target : List Nat
  action : Action
  deriving DecidableEq, Repr

def sources : Array Shape := Thin.certified.val.toArray

def validates (t : Transport) : Bool :=
  match sources[t.source]? with
  | none => false
  | some s => decide (s.sectors=[] ∧ (t.action.mount s).Binds s t.target)

/-- Bind the mount using a single expansion of each source and target arm list. -/
private def mountCheck (m : Mount) (s : Shape) (w : List Nat) : Bool :=
  if s.sectors = [] then
    let source := s.groups
    let equalities := source.flatMap fun g => match g with
      | [] => []
      | x :: xs => xs.map (fun y => (y,x))
    let main := (source.filterMap (fun g => g.head?.map (fun a => (a,1)))) ++
      (cycle s.word.length 34).map (fun a => (a,4))
    let pairs := paired w
    let lengths := rope w
    decide (s.word.length = w.length ∧
      ∀ i ∈ List.range 17, ∃ j : Fin 17, m.atSite (site i) = .anchor j) &&
    equalities.all (fun e => decide ((m.atEdge e.1,m.atEdge e.2) ∈ pairs)) &&
    main.all (fun e => decide ((m.atEdge e.1,e.2) ∈ lengths)) &&
    (List.range (34+s.word.length)).all (fun i => decide (17 ≤ i →
      if i < 34 then ∃ j : Fin 17, m.atSite (site i) = .owner j
      else ∃ j ∈ List.range w.length, m.atSite (site i) = .shell j)) &&
    decide (((cycle s.word.length 34).map m.orient).Perm (rim w.length) ∧
      ((cycle 17 0).map m.orient).Perm switches)
  else false

private theorem mountCheck_eq (m : Mount) (s : Shape) (w : List Nat) :
    mountCheck m s w = decide (s.sectors = [] ∧ m.Binds s w) := by
  apply Bool.eq_iff_iff.mpr
  by_cases hs : s.sectors = []
  · rw [mountCheck, ite_eq_left hs, decide_eq_true_eq]
    unfold Mount.Binds
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hs, List.not_mem_nil,
      false_implies, implies_true, true_and, Shape.equalities, Shape.main, and_assoc]
    rfl
  · simp [mountCheck, hs]

@[no_expose] def validatesFast (t : Transport) : Bool :=
  match sources[t.source]? with
  | none => false
  | some s => mountCheck (t.action.mount s) s t.target

@[csimp] theorem validates_eq_fast : validates = validatesFast := by
  funext t
  simp only [validates, validatesFast, mountCheck_eq]

def ExcludedWord (w : List Nat) : Prop := ∀ (r : ℝ) (z : Port → Point),
  0≤r → r≤upperRadius → Original w r z → False

theorem validated (t : Transport) (h : validates t=true) : ExcludedWord t.target := by
  cases hs : sources[t.source]? with
  | none => simp [validates,hs] at h
  | some s =>
    have he : s.sectors=[] ∧ (t.action.mount s).Binds s t.target := of_decide_eq_true (by simpa [validates,hs] using h)
    have hin : s∈Thin.certified.val := by simpa [sources] using Array.mem_of_getElem? hs
    intro r z hr hu o
    exact Thin.certified.property s hin ((t.action.mount s).place z) r hr hu
      (placed_model s t.target _ he.2 o he.1)

abbrev WordBlock := {words : List (List Nat) // ∀ w∈words, ExcludedWord w}

def collect (xs : List Transport) (h : xs.all validates = true) : WordBlock :=
  ⟨xs.map Transport.target,by
    intro w hw
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
    exact validated t (List.all_eq_true.mp h t ht)⟩

def joinWords (groups : List WordBlock) : WordBlock :=
  ⟨groups.flatMap Subtype.val,by
    intro w hw
    obtain ⟨g,_,h⟩ := List.mem_flatMap.mp hw
    exact g.property _ h⟩

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Rod (orient)

open Residual.Area DiskCovering.N27.Lower.B17.Area

private def siteBinding (m : Mount) (w : List Nat) (i : Nat) : Bool :=
  if 17 ≤ i then
    if i < 34 then (List.finRange 17).any (fun j => decide (m.atSite (site i) = .owner j))
    else (List.range w.length).any (fun j => decide (m.atSite (site i) = .shell j))
  else true

private theorem siteBinding_eq_true (m : Mount) (w : List Nat) (i : Nat) :
    siteBinding m w i = true ↔ (17 ≤ i →
      if i < 34 then ∃ j : Fin 17, m.atSite (site i) = .owner j
      else ∃ j ∈ List.range w.length, m.atSite (site i) = .shell j) := by
  by_cases hi : 17 ≤ i <;> by_cases hj : i < 34 <;> simp [siteBinding, hi, hj, List.any_eq_true]

/-- Check the mount equations with one copy of the tied and bounded arms. -/
@[noinline, no_expose] def Mount.checkBinding (m : Mount) (s : Shape) (w : List Nat)
    (xs : List (Nat × Nat)) (ys : List (List Arm)) : Bool :=
  let ties := paired w xs ys
  let rods := rope w xs ys
  s.sectors.all (fun j => (List.range w.length).any (fun v =>
    decide (0 < w.getD v 0 ∧ s.word.getD j 0 = w.getD v 0 ∧
      ((s.sectorCycle j).map m.orient).Perm (sectorBoundary w v)))) &&
  decide (s.word.length = w.length) &&
  (List.range 17).all (fun i =>
    (List.finRange 17).any (fun j => decide (m.atSite (site i) = .anchor j))) &&
  s.equalities.all (fun e => decide ((m.atEdge e.1, m.atEdge e.2) ∈ ties)) &&
  s.main.all (fun e => decide ((m.atEdge e.1, e.2) ∈ rods)) &&
  (List.range (34 + s.word.length)).all (siteBinding m w) &&
  decide (((cycle s.word.length 34).map m.orient).Perm (rim w.length)) &&
  decide (((cycle 17 0).map m.orient).Perm switches)

theorem Mount.checkBinding_eq_true (m : Mount) (s : Shape) (w : List Nat)
    (xs : List (Nat × Nat)) (ys : List (List Arm)) : Mount.checkBinding m s w xs ys = true ↔ m.Binds s w xs ys := by
  simp [Mount.checkBinding, Mount.Binds, List.all_eq_true, List.any_eq_true, siteBinding_eq_true, and_assoc]

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Circle (mirror)

open DiskCovering.N27.Lower.Classification.SupportWordEncoding DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi
open scoped BigOperators

theorem sum_range (n : Nat) (f : Nat → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem rim_sum (n : Nat) (z : Port → Point) :
    area (rim n) z = ∑ i : Fin n, cross (z (.shell i.val)) (z (.shell ((i.val+1)%n))) := by
  simp only [area,rim,List.map_map,Function.comp_def]
  rw [sum_range]
  let f : Nat → ℝ := fun i => cross (z (.shell i)) (z (.shell ((i+1)%n)))
  exact (Fin.sum_univ_eq_sum_range f n).symm

theorem switch_sum (z : Port → Point) :
    area switches z = 2*area17 (fun i => z (.anchor i)) := by
  unfold area switches area17
  simp only [List.map_map,Function.comp_def]
  have he : (List.finRange 17).map (fun i => cross (z (.anchor i)) (z (.anchor (successor i)))) =
      List.ofFn (fun i => cross (z (.anchor i)) (z (.anchor (successor i)))) := by
    rw [List.finRange, List.map_ofFn]; rfl
  rw [he,List.sum_ofFn]
  ring

theorem shell_reframe {k : Nat} (lo : 3≤k) (hi : k≤12) (shift : Fin k) (rev r : Bool)
    (v : Fin k → Point) :
    (∑ i : Fin k, cross (mirror r (v (shellVertex shift rev i)))
      (mirror r (v (shellVertex shift rev (finRotate k i))))) =
    if rev=r then ∑ i : Fin k, cross (v i) (v (finRotate k i))
    else -(∑ i : Fin k, cross (v i) (v (finRotate k i))) := by
  let edge := shellEdge shift rev
  let f := fun i : Fin k => cross (v i) (v (finRotate k i))
  have injective : Function.Injective edge := shellEdge_injective hi shift rev
  have perm : (∑ i, f (edge i)) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.ofBijective edge ⟨injective,Finite.surjective_of_injective injective⟩) f
  have reindex (i : Fin k) :
     cross (mirror r (v (shellVertex shift rev i)))
       (mirror r (v (shellVertex shift rev (finRotate k i)))) =
     if rev=r then f (edge i) else -f (edge i) := by
    have h := (of_decide_eq_true shellFrame_checked) (⟨k,by omega⟩ : Fin 13)
      lo shift i rev
    dsimp only [f,edge]
    cases hv : rev <;> cases hr : r
    all_goals simp only [hv,Bool.false_eq_true,ite_true,ite_false] at h
    all_goals rw [h.1,h.2]
    all_goals simp [mirror,cross]
    all_goals ring
  simp only [reindex]
  by_cases h : rev=r
  · simp only [h,ite_true]
    exact perm
  · simp only [h,ite_false,Finset.sum_neg_distrib]
    exact congrArg Neg.neg perm

theorem actual_shell_budget {R : ℝ} (C : ActualCompetitor R)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block) (hB : C.owners.card=17)
    (shift : Fin D.size) (rev r : Bool) :
    (∑ i : Fin D.size, cross (mirror r (C.centers (D.vertex (shellVertex shift rev i))))
      (mirror r (C.centers (D.vertex (shellVertex shift rev (finRotate D.size i)))))) ≤
      2*((18-D.size : Nat) : ℝ)*(12990381057/10000000000 : ℝ)*C.coveringRadius^2 := by
  rw [shell_reframe D.size_ge_three (DiskCovering.N27.Lower.Classification.ShellChordFilling.shell_size_le_twelve C D)
    shift rev r (fun i => C.centers (D.vertex i))]
  have hbudget := C.actual_budget
  have hblock := Finset.card_le_card C.block_subset_nonowners
  have hf := DiskCovering.N27.Lower.Classification.Area14.shell_face_count C D
  have hc : (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces C.centers C.block).card ≤ 18-D.size := by omega
  have cap : 0≤DiskCovering.N27.Lower.Classification.Area14.faceCap*C.coveringRadius^2 := by
    apply mul_nonneg (by norm_num [DiskCovering.N27.Lower.Classification.Area14.faceCap]) (sq_nonneg _)
  have hcR : ((DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces C.centers C.block).card : ℝ) ≤
      ((18-D.size : Nat) : ℝ) := by exact_mod_cast hc
  have up := (DiskCovering.N27.Lower.Classification.Area14.shell_area_le C D).trans (mul_le_mul_of_nonneg_right hcR cap)
  have pos := DiskCovering.N27.Lower.Classification.Area14.shell_area_nonneg C D
  have he : (∑ i : Fin D.size, DiskCovering.N27.Lower.Classification.Area14.edgeArea C (D.vertex i,D.vertex (finRotate D.size i))) =
      (∑ i : Fin D.size, cross (C.centers (D.vertex i))
       (C.centers (D.vertex (finRotate D.size i))))/2 := by
    simp only [DiskCovering.N27.Lower.Classification.Area14.edgeArea,←Finset.sum_div]
  rw [he] at up pos
  unfold DiskCovering.N27.Lower.Classification.Area14.faceCap at up
  split <;> linarith only [up,pos]

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
end
