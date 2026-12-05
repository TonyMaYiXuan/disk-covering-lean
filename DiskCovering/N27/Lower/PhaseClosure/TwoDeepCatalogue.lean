module

public import DiskCovering.Exact.Certificate.FiniteRangeCheck
meta import DiskCovering.Exact.Certificate.FiniteRangeCheck
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N27.Lower.Exact.CompatibleSubsets
meta import DiskCovering.N27.Lower.Exact.CompatibleSubsets
public import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.Exact.Certificate.FiniteTable
public import DiskCovering.Exact.Certificate.FinsetMembershipIndex
meta import DiskCovering.Exact.Certificate.FinsetMembershipIndex
public import DiskCovering.Exact.Certificate.TwoDeepGraph
meta import DiskCovering.Exact.Certificate.TwoDeepGraph
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.FinRange

@[expose] public section


/-! Complete nine-shell two-deep incidence domain.  All 27 possible
non-rim pairs are retained.  A proved compatible-subset recursion visits
every noncrossing shell graph without scanning the ambient 2^27 bit
cube.  The second deep mask is then recovered by the common exact
incidence theorem, with one global order of the same two deep sites. -/
namespace DiskCovering.N27.PhaseClosure.TwoDeepCatalogue

open Exact.TwoDeepGraph
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def chord : Fin 27 → Fin 9 × Fin 9 :=
  ![(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),
    (1,3),(1,4),(1,5),(1,6),(1,7),(1,8),
    (2,4),(2,5),(2,6),(2,7),(2,8),
    (3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(5,7),(5,8),(6,8)]

theorem chord_complete : ∀ a b : Fin 9,a<b → rim a b=false →
    ∃ i : Fin 27,chord i=(a,b) := by native_decide

def compatible (i j : Fin 27) : Bool :=
  decide (¬Crossing (chord i).1 (chord i).2 (chord j).1 (chord j).2)
def shells : List (Finset (Fin 27)) :=
  Exact.CompatibleSubsets.enumerate compatible (List.finRange 27)
theorem shells_length : shells.length=4279 := by native_decide

def shell (flags : Finset (Fin 27)) (a b : Fin 9) : Bool :=
  rim a b || decide (∃ i∈flags,chord i=(a,b) ∨ chord i=(b,a))
def skeletonGood (flags : Finset (Fin 27)) : Prop :=
  ∀ a b : Fin 9,shell flags a b=true → (thirds (shell flags) a b).card≤target a b
instance (flags : Finset (Fin 27)) : Decidable (skeletonGood flags) := by
  unfold skeletonGood
  infer_instance

def NoSplitAt (p : Fin 9 × Fin 9) (x : Fin 9 → Bool) : Prop :=
  ¬((∃ c : Fin 9,p.1<c ∧ c<p.2 ∧ x c=true) ∧
    (∃ d : Fin 9,(d<p.1 ∨ p.2<d) ∧ x d=true))
instance (p : Fin 9 × Fin 9) (x : Fin 9 → Bool) : Decidable (NoSplitAt p x) := by
  unfold NoSplitAt
  infer_instance
def coreGood (flags : Finset (Fin 27)) (d : Exact.TwoDeepGraph.Data 9) : Prop :=
  IncidenceValid d ∧
  (∀ i∈flags,NoSplitAt (chord i) d.left ∧ NoSplitAt (chord i) d.right) ∧
  4≤leftDegree d ∧ 4≤rightDegree d ∧ maskValue d.left≤maskValue d.right
instance (flags : Finset (Fin 27)) (d : Exact.TwoDeepGraph.Data 9) : Decidable (coreGood flags d) := by
  unfold coreGood
  infer_instance

structure Entry where
  flags : Finset (Fin 27)
  left : Fin 512
  joined : Bool
  deriving DecidableEq

def Entry.graph (e : Entry) : Exact.TwoDeepGraph.Data 9 :=
  reconstruct (shell e.flags) (mask e.left) e.joined
def Entry.key (e : Entry) : ℕ :=
  1024*maskValue (fun i : Fin 27 => decide (i∈e.flags))+2*e.left.val+bit e.joined
def family (entries : Fin 9009 → Entry) : Finset Entry := Finset.univ.image entries
def familyIndex (entries : Fin 9009 → Entry) := Exact.FinsetMembershipIndex.ofFin entries Entry.key
def familyContains (entries : Fin 9009 → Entry) (e : Entry) : Bool :=
  Exact.FinsetMembershipIndex.contains Entry.key (familyIndex entries) e

def rowCheckWith (entries : Fin 9009 → Entry)
    (index : Array {e // e ∈ family entries}) (flags : Finset (Fin 27)) : Bool :=
  if skeletonGood flags then (List.finRange 512).all (fun x => [false,true].all (fun joined =>
    if coreGood flags (reconstruct (shell flags) (mask x) joined) then
      Exact.FinsetMembershipIndex.contains Entry.key index ⟨flags,x,joined⟩ else true)) else true
def rowCheckOn (entries : Fin 9009 → Entry)
    (index : Array {e // e ∈ family entries}) (flags : Finset (Fin 27))
    (adj : Fin 9 → Fin 9 → Bool) (right : Fin 512 → Fin 9 → Bool) : Bool :=
  if skeletonGood flags then (List.finRange 512).all (fun x =>
    [false,true].all (fun joined =>
      if coreGood flags ⟨adj, mask x, right x, joined⟩ then
        Exact.FinsetMembershipIndex.contains Entry.key index ⟨flags,x,joined⟩ else true)) else true

/-- The cached checker evaluates shell and right-mask entries at their original indices. -/
@[noinline] def rowCheckWithCached (entries : Fin 9009 → Entry)
    (index : Array {e // e ∈ family entries}) (flags : Finset (Fin 27)) : Bool :=
  let adj := FiniteTable.materialize (shell flags)
  rowCheckOn entries index flags adj.get
    (fun x => (Vector.ofFn (recoverRight adj.get (mask x))).get)

set_option maxHeartbeats 400000 in
@[csimp] theorem rowCheckWith_eq_cached : @rowCheckWith = @rowCheckWithCached := by
  funext entries index flags
  dsimp only [rowCheckWithCached]
  rw [FiniteTable.materialize_get]
  have rightGet : (fun x : Fin 512 =>
      (Vector.ofFn (recoverRight (shell flags) (mask x))).get) =
      (fun x => recoverRight (shell flags) (mask x)) :=
    funext fun x => FiniteTable.vector_get_ofFn (recoverRight (shell flags) (mask x))
  rw [rightGet]
  rfl

def rowCheck (entries : Fin 9009 → Entry) (flags : Finset (Fin 27)) : Bool :=
  rowCheckWith entries (familyIndex entries) flags
/-- The original shell at a bounded index, with a membership index shared by
all rows in the evaluated block. -/
def rowAt (entries : Fin 9009 → Entry) (index : Array {e // e ∈ family entries})
    (i : Fin shells.length) : Bool :=
  rowCheckWith entries index shells[i.val]

def blockCheck (entries : Fin 9009 → Entry) (block : Fin 67) : Bool :=
  let index := familyIndex entries
  FiniteRangeCheck.check (rowAt entries index) (block.val * 64) 64

theorem row_checked (entries : Fin 9009 → Entry)
    (checks : ∀ block,blockCheck entries block=true)
    (flags : Finset (Fin 27)) (hflags : flags∈shells) : rowCheck entries flags=true := by
  obtain ⟨i,hi⟩ := (List.exists_mem_iff_get (p:=fun S => S=flags)).mp ⟨flags,hflags,rfl⟩
  have hcover : shells.length ≤ 67 * 64 := by rw [shells_length]; decide
  have h := FiniteRangeCheck.all_of_blocks (rowAt entries (familyIndex entries)) 64 67
    (by decide) hcover checks i
  simpa only [rowAt, rowCheck, ← List.get_eq_getElem, hi] using h

theorem noSplitAt_of_unsplit {d : Exact.TwoDeepGraph.Data 9} {x : Fin 9 → Bool}
    (hu : Unsplit d.shell x) (a b : Fin 9) (hab : d.shell a b=true) : NoSplitAt (a,b) x := by
  rintro ⟨⟨c,hac,hcb,hc⟩,⟨v,hv,hx⟩⟩
  apply hu a b c v ?_ hab ⟨hc,hx⟩
  rcases hv with hva|hbv
  · exact Or.inr (Or.inr (Or.inr ⟨hva,hac,hcb⟩))
  · exact Or.inl ⟨hac,hcb,hbv⟩

def graphFlags (d : Exact.TwoDeepGraph.Data 9) : Finset (Fin 27) :=
  Finset.univ.filter (fun i => d.shell (chord i).1 (chord i).2=true)
theorem mem_graphFlags (d : Exact.TwoDeepGraph.Data 9) (i : Fin 27) :
    i∈graphFlags d ↔ d.shell (chord i).1 (chord i).2=true := by
  simp only [graphFlags,Finset.mem_filter,Finset.mem_univ,true_and]

theorem graphFlags_mem_shells (d : Exact.TwoDeepGraph.Data 9) (hd : Structural d) :
    graphFlags d∈shells := by
  apply Exact.CompatibleSubsets.complete compatible (List.finRange 27) (graphFlags d)
  · intro i hi
    exact List.mem_toFinset.mpr (List.mem_finRange i)
  · intro i hi j hj hij
    apply decide_eq_true
    intro hc
    have h := hd.2.1 _ _ _ _ hc ((mem_graphFlags d i).mp hi)
    have hj' := (mem_graphFlags d j).mp hj
    rw [h] at hj'
    contradiction

theorem shell_graphFlags (d : Exact.TwoDeepGraph.Data 9) (hd : IncidenceValid d) :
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

theorem complete (entries : Fin 9009 → Entry) (checks : ∀ block,blockCheck entries block=true)
    (d : Exact.TwoDeepGraph.Data 9) (hs : Structural d)
    (ho : maskValue d.left≤maskValue d.right) : ∃ i,(entries i).graph=d := by
  let f := graphFlags d
  let x : Fin 512 := encodeMask (by decide : 9≤12) d.left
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
  change (if skeletonGood f then (List.finRange 512).all (fun x =>
    [false, true].all (fun joined =>
      if coreGood f (reconstruct (shell f) (mask x) joined) then
        Exact.FinsetMembershipIndex.contains Entry.key (familyIndex entries) ⟨f, x, joined⟩
      else true)) else true) = true at hrow
  rw [ite_eq_left hsk] at hrow
  have hx := List.all_eq_true.mp hrow x (List.mem_finRange x)
  have hj : d.joined∈([false,true] : List Bool) := by cases d.joined <;> simp
  have h := List.all_eq_true.mp hx d.joined hj
  have hcore : coreGood f (reconstruct (shell f) (mask x) d.joined) := by simpa only [hd] using hc
  rw [ite_eq_left hcore] at h
  have hmem := Exact.FinsetMembershipIndex.contains_mem Entry.key (familyIndex entries)
    (⟨f,x,d.joined⟩ : Entry) h
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp hmem
  refine ⟨i,?_⟩
  rw [he]
  exact hd

end DiskCovering.N27.PhaseClosure.TwoDeepCatalogue
