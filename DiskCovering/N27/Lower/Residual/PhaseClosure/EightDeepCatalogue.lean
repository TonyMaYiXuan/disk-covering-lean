module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
meta import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N27.Lower.Exact.Bundle00
meta import DiskCovering.N27.Lower.Exact.Bundle00
public import DiskCovering.Exact.Certificate.FinsetMembershipIndex
meta import DiskCovering.Exact.Certificate.FinsetMembershipIndex
public import DiskCovering.Exact.Certificate.TwoDeepGraph
meta import DiskCovering.Exact.Certificate.TwoDeepGraph
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.FinRange

@[expose] public section


/-! Complete eight-shell two-deep incidence domain.  All 20 possible
non-rim pairs are retained.  A proved compatible-subset recursion visits
every noncrossing shell graph without scanning the ambient 2^20 bit
cube.  The second deep mask is then recovered by the common exact
incidence theorem, with one global order of the same two deep sites. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue
open Geometry.Basic (length)

open DiskCovering.Exact.Certificate.TwoDeepGraph
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def chord : Fin 20 → Fin 8 × Fin 8 :=
  (fun | 0 => (0,2) | 1 => (0,3) | 2 => (0,4) | 3 => (0,5) | 4 => (0,6) | 5 => (1,3) | 6 => (1,4) | 7 => (1,5) | 8 => (1,6) | 9 => (1,7) | 10 => (2,4) | 11 => (2,5) | 12 => (2,6) | 13 => (2,7) | 14 => (3,5) | 15 => (3,6) | 16 => (3,7) | 17 => (4,6) | 18 => (4,7) | _ => (5,7))

theorem chord_complete : ∀ a b : Fin 8,a<b → rim a b=false →
    ∃ i : Fin 20,chord i=(a,b) := by native_decide

def compatible (i j : Fin 20) : Bool :=
  decide (¬Crossing (chord i).1 (chord i).2 (chord j).1 (chord j).2)
def shells : List (Finset (Fin 20)) :=
  DiskCovering.N27.Lower.Exact.CompatibleSubsets.enumerate compatible (List.finRange 20)
theorem shells_length : shells.length=903 := by native_decide

def shell (flags : Finset (Fin 20)) (a b : Fin 8) : Bool :=
  rim a b || decide (∃ i∈flags,chord i=(a,b) ∨ chord i=(b,a))
def skeletonGood (flags : Finset (Fin 20)) : Prop :=
  ∀ a b : Fin 8,shell flags a b=true → (thirds (shell flags) a b).card≤target a b
instance (flags : Finset (Fin 20)) : Decidable (skeletonGood flags) := by
  unfold skeletonGood
  infer_instance

def NoSplitAt (p : Fin 8 × Fin 8) (x : Fin 8 → Bool) : Prop :=
  ¬((∃ c : Fin 8,p.1<c ∧ c<p.2 ∧ x c=true) ∧
    (∃ d : Fin 8,(d<p.1 ∨ p.2<d) ∧ x d=true))
instance (p : Fin 8 × Fin 8) (x : Fin 8 → Bool) : Decidable (NoSplitAt p x) := by
  unfold NoSplitAt
  infer_instance
def coreGood (flags : Finset (Fin 20)) (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 8) : Prop :=
  IncidenceValid d ∧
  (∀ i∈flags,NoSplitAt (chord i) d.left ∧ NoSplitAt (chord i) d.right) ∧
  4≤leftDegree d ∧ 4≤rightDegree d ∧ maskValue d.left≤maskValue d.right
instance (flags : Finset (Fin 20)) (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 8) : Decidable (coreGood flags d) := by
  unfold coreGood
  infer_instance

structure Entry where
  flags : Finset (Fin 20)
  left : Fin 256
  joined : Bool
  deriving DecidableEq

def Entry.graph (e : Entry) : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 8 :=
  reconstruct (shell e.flags) (mask e.left) e.joined
def Entry.key (e : Entry) : ℕ :=
  512*maskValue (fun i : Fin 20 => decide (i∈e.flags))+2*e.left.val+bit e.joined
def family (entries : Fin 1980 → Entry) : Finset Entry := Finset.univ.image entries
def familyIndex (entries : Fin 1980 → Entry) := DiskCovering.Exact.Certificate.FinsetMembershipIndex.ofFin entries Entry.key
def familyContains (entries : Fin 1980 → Entry) (e : Entry) : Bool :=
  DiskCovering.Exact.Certificate.FinsetMembershipIndex.contains Entry.key (familyIndex entries) e

def rowCheckWith (entries : Fin 1980 → Entry)
    (index : Array {e // e ∈ family entries}) (flags : Finset (Fin 20)) : Bool :=
  if skeletonGood flags then (List.finRange 256).all (fun x => [false,true].all (fun joined =>
    if coreGood flags (reconstruct (shell flags) (mask x) joined) then
      DiskCovering.Exact.Certificate.FinsetMembershipIndex.contains Entry.key index ⟨flags,x,joined⟩ else true)) else true
/-- Materialize the shell and its right-triangle tests once per set of chords. -/
structure ShellCheck where
  adjacent : Vector (Vector Bool 8) 8
  rightWithoutLeft : Vector (Vector Bool 8) 8
  rightWithLeft : Vector (Vector Bool 8) 8

def ShellCheck.adjAt (s : ShellCheck) (a b : Fin 8) : Bool :=
  s.adjacent[a.val][b.val]

def ShellCheck.build (flags : Finset (Fin 20)) : ShellCheck :=
  let adj := Vector.ofFn fun a => Vector.ofFn (shell flags a)
  let thirdCount := Vector.ofFn fun a : Fin 8 => Vector.ofFn fun b : Fin 8 =>
    (thirds (fun i j => adj[i.val][j.val]) a b).card
  ⟨adj,
    Vector.ofFn fun a => Vector.ofFn fun b =>
      adj[a.val][b.val] && decide (thirdCount[a.val][b.val] + 1 = target a b),
    Vector.ofFn fun a => Vector.ofFn fun b =>
      adj[a.val][b.val] && decide (thirdCount[a.val][b.val] + 2 = target a b)⟩

def ShellCheck.graph (s : ShellCheck) (x : Fin 256) (joined : Bool) : Data 8 :=
  let left := Vector.ofFn (n := 8) (mask x)
  let right := Vector.ofFn fun a : Fin 8 =>
    (List.finRange 8).any fun b =>
      if left[a.val] && left[b.val] then s.rightWithLeft[a.val][b.val]
      else s.rightWithoutLeft[a.val][b.val]
  ⟨s.adjAt, fun a => left[a.val], fun a => right[a.val], joined⟩

theorem ShellCheck.graph_eq (flags : Finset (Fin 20)) (x : Fin 256) (joined : Bool) :
    (ShellCheck.build flags).graph x joined = reconstruct (shell flags) (mask x) joined := by
  have edge (a b : Fin 8) :
      (if mask x a && mask x b then (ShellCheck.build flags).rightWithLeft[a.val][b.val]
        else (ShellCheck.build flags).rightWithoutLeft[a.val][b.val]) =
      rightEdge (shell flags) (mask x) a b := by
    cases ha : (mask x a && mask x b) <;>
      simp [ShellCheck.build, rightEdge, bit, ha, Nat.add_assoc]
  apply Data.ext
  · funext a b
    simp [ShellCheck.graph, ShellCheck.adjAt, ShellCheck.build, reconstruct]
  · funext a
    simp [ShellCheck.graph, reconstruct]
  · funext a
    apply Bool.eq_iff_iff.mpr
    simp only [ShellCheck.graph, Vector.getElem_ofFn, List.any_eq_true, List.mem_finRange,
      true_and, edge, reconstruct, recoverRight, decide_eq_true_eq]
  · rfl

def Entry.graphFast (e : Entry) : Data 8 :=
  (ShellCheck.build e.flags).graph e.left e.joined

theorem Entry.graphFast_eq (e : Entry) : e.graphFast = e.graph :=
  ShellCheck.graph_eq e.flags e.left e.joined

/-- Check the cheap degree and mask conditions before exact incidence. -/
def coreCheck (flags : Finset (Fin 20)) (d : Data 8) : Bool :=
  decide (4 ≤ leftDegree d) && decide (4 ≤ rightDegree d) &&
    decide (maskValue d.left ≤ maskValue d.right) &&
    decide (∀ i ∈ flags, NoSplitAt (chord i) d.left ∧ NoSplitAt (chord i) d.right) &&
    decide (IncidenceValid d)

private theorem coreCheck_eq (flags : Finset (Fin 20)) (d : Data 8) :
    coreCheck flags d = decide (coreGood flags d) := by
  apply Bool.eq_iff_iff.mpr
  simp only [coreCheck, coreGood, Bool.and_eq_true, decide_eq_true_eq]
  tauto

def rowCheckFast (entries : Fin 1980 → Entry)
    (index : Array {e // e ∈ family entries}) (flags : Finset (Fin 20)) : Bool :=
  if skeletonGood flags then
    let s := ShellCheck.build flags
    (List.finRange 256).all fun x => [false,true].all fun joined =>
      if coreCheck flags (s.graph x joined) then
        DiskCovering.Exact.Certificate.FinsetMembershipIndex.contains Entry.key index ⟨flags,x,joined⟩ else true
  else true

@[csimp] theorem rowCheckWith_eq_fast : @rowCheckWith = @rowCheckFast := by
  funext entries index flags
  simp only [rowCheckWith, rowCheckFast, ShellCheck.graph_eq, coreCheck_eq, decide_eq_true_eq]

def rowCheck (entries : Fin 1980 → Entry) (flags : Finset (Fin 20)) : Bool :=
  rowCheckWith entries (familyIndex entries) flags
/-- The original shell at a bounded index, with a membership index shared by
all rows in the evaluated block. -/
def rowAt (entries : Fin 1980 → Entry) (index : Array {e // e ∈ family entries})
    (i : Fin shells.length) : Bool :=
  rowCheckWith entries index shells[i.val]

def blockCheck (entries : Fin 1980 → Entry) (block : Fin 15) : Bool :=
  let index := familyIndex entries
  DiskCovering.Exact.Certificate.FiniteRangeCheck.check (rowAt entries index) (block.val * 64) 64

theorem row_checked (entries : Fin 1980 → Entry)
    (checks : ∀ block,blockCheck entries block=true)
    (flags : Finset (Fin 20)) (hflags : flags∈shells) : rowCheck entries flags=true := by
  obtain ⟨i,hi⟩ := (List.exists_mem_iff_get (p:=fun S => S=flags)).mp ⟨flags,hflags,rfl⟩
  have hcover : shells.length ≤ 15 * 64 := by rw [shells_length]; decide
  have h := DiskCovering.Exact.Certificate.FiniteRangeCheck.all_of_blocks (rowAt entries (familyIndex entries)) 64 15
    (by decide) hcover checks i
  simpa only [rowAt, rowCheck, ← List.get_eq_getElem, hi] using h

theorem noSplitAt_of_unsplit {d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 8} {x : Fin 8 → Bool}
    (hu : Unsplit d.shell x) (a b : Fin 8) (hab : d.shell a b=true) : NoSplitAt (a,b) x := by
  rintro ⟨⟨c,hac,hcb,hc⟩,⟨v,hv,hx⟩⟩
  apply hu a b c v ?_ hab ⟨hc,hx⟩
  rcases hv with hva|hbv
  · exact Or.inr (Or.inr (Or.inr ⟨hva,hac,hcb⟩))
  · exact Or.inl ⟨hac,hcb,hbv⟩

def graphFlags (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 8) : Finset (Fin 20) :=
  Finset.univ.filter (fun i => d.shell (chord i).1 (chord i).2=true)
theorem mem_graphFlags (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 8) (i : Fin 20) :
    i∈graphFlags d ↔ d.shell (chord i).1 (chord i).2=true := by
  simp only [graphFlags,Finset.mem_filter,Finset.mem_univ,true_and]

theorem graphFlags_mem_shells (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 8) (hd : Structural d) :
    graphFlags d∈shells := by
  apply DiskCovering.N27.Lower.Exact.CompatibleSubsets.complete compatible (List.finRange 20) (graphFlags d)
  · intro i hi
    exact List.mem_toFinset.mpr (List.mem_finRange i)
  · intro i hi j hj hij
    apply decide_eq_true
    intro hc
    have h := hd.2.1 _ _ _ _ hc ((mem_graphFlags d i).mp hi)
    have hj' := (mem_graphFlags d j).mp hj
    rw [h] at hj'
    contradiction

theorem shell_graphFlags (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 8) (hd : IncidenceValid d) :
    shell (graphFlags d)=d.shell := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rcases Bool.or_eq_true_iff.mp h with hr|hc
    · exact hd.2.2.1 a b hr
    · obtain ⟨i,hi,hpair⟩ := of_decide_eq_true hc
      have hi' := (mem_graphFlags d i).mp hi
      rcases hpair with hpair|hpair
      · simpa only [hpair] using hi'
      · rw [hd.2.1 a b]
        simpa only [hpair] using hi'
  · intro hab
    by_cases hr : rim a b=true
    · simp only [shell,hr,Bool.true_or]
    · have hr' : rim a b=false := by cases he : rim a b <;> simp_all
      have hne : a≠b := by intro h;subst b;rw [hd.1] at hab;contradiction
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · obtain ⟨i,hi⟩ := chord_complete a b hlt hr'
        apply Bool.or_eq_true_iff.mpr
        right
        apply decide_eq_true
        refine ⟨i,?_,Or.inl hi⟩
        apply (mem_graphFlags d i).mpr
        simpa only [hi] using hab
      · have hrev : rim b a=false := by simpa only [rim,or_comm] using hr'
        obtain ⟨i,hi⟩ := chord_complete b a hlt hrev
        apply Bool.or_eq_true_iff.mpr
        right
        apply decide_eq_true
        refine ⟨i,?_,Or.inr hi⟩
        apply (mem_graphFlags d i).mpr
        simpa only [hi,hd.2.1 b a] using hab

theorem complete (entries : Fin 1980 → Entry) (checks : ∀ block,blockCheck entries block=true)
    (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 8) (hs : Structural d)
    (ho : maskValue d.left≤maskValue d.right) : ∃ i,(entries i).graph=d := by
  let f := graphFlags d
  let x : Fin 256 := encodeMask (by decide : 8≤12) d.left
  have hsk : skeletonGood f := by
    intro a b hab
    rw [shell_graphFlags d hs.1] at hab ⊢
    have h := hs.1.2.2.2.1 a b hab
    unfold shellCount at h
    omega
  have hc : coreGood f d := by
    refine ⟨hs.1,?_,hs.2.2.2.2.1,hs.2.2.2.2.2,ho⟩
    intro i hi
    have hi' := (mem_graphFlags d i).mp hi
    exact ⟨noSplitAt_of_unsplit hs.2.2.1 _ _ hi',noSplitAt_of_unsplit hs.2.2.2.1 _ _ hi'⟩
  have hd : reconstruct (shell f) (mask x) d.joined=d := by
    rw [shell_graphFlags d hs.1,show mask x=d.left from mask_encode (by decide) d.left]
    exact reconstruct_exact hs.1
  have hrow := row_checked entries checks f (graphFlags_mem_shells d hs)
  change (if skeletonGood f then (List.finRange 256).all (fun x =>
    [false, true].all (fun joined =>
      if coreGood f (reconstruct (shell f) (mask x) joined) then
        DiskCovering.Exact.Certificate.FinsetMembershipIndex.contains Entry.key (familyIndex entries) ⟨f, x, joined⟩
      else true)) else true) = true at hrow
  rw [ite_eq_left hsk] at hrow
  have hx := List.all_eq_true.mp hrow x (List.mem_finRange x)
  have hj : d.joined∈([false,true] : List Bool) := by cases d.joined <;> simp
  have h := List.all_eq_true.mp hx d.joined hj
  have hcore : coreGood f (reconstruct (shell f) (mask x) d.joined) := by simpa only [hd] using hc
  rw [ite_eq_left hcore] at h
  have hmem := DiskCovering.Exact.Certificate.FinsetMembershipIndex.contains_mem Entry.key (familyIndex entries)
    (⟨f,x,d.joined⟩ : Entry) h
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp hmem
  refine ⟨i,?_⟩
  rw [he]
  exact hd

end DiskCovering.N27.Lower.Residual.PhaseClosure.EightDeepCatalogue
