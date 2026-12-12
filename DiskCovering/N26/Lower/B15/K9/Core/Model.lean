module

public import DiskCovering.N26.Lower.B15.K9.Dispatch.FixedFront
public import DiskCovering.N26.Lower.B15.RimLast.MarkedPrices

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K9.Core.Residual.B15NineCore
open DiskCovering.N26.Lower.Residual (index)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N26.Lower.Minimality DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N26.Lower.Classification Dispatch.Residual.B15NineDispatch DiskCovering.N26.Lower.Residual.FanTopology
open Exact.Certificate.CompactStream
open scoped Classical

def permittedAt (k : Nat) (front : Faces) (f : DiskCovering.N26.Lower.B15.Core.Residual.B15Core.Face) : Bool :=
  DiskCovering.N26.Lower.B15.Core.Residual.B15Core.fitsWindow (DiskCovering.N26.Lower.B15.Core.Residual.B15Core.nearby k front f) &&
  (DiskCovering.N26.Lower.B15.Core.Residual.B15Core.triple f).checkAll fun i => (DiskCovering.N26.Lower.B15.Core.Residual.B15Core.triple f).checkAll fun j =>
    decide (i=j) || DiskCovering.N26.Lower.B15.Core.Residual.B15Core.nextShell k i j ||
    (List.finRange 15).all fun a => !(DiskCovering.N26.Lower.B15.Core.Residual.B15Core.touches k front a i && DiskCovering.N26.Lower.B15.Core.Residual.B15Core.touches k front a j)

def forbiddenAt (k : Nat) (fronts : List Faces) : Finset DiskCovering.N26.Lower.B15.Core.Residual.B15Core.Face :=
  Finset.univ.filter fun f => fronts.all fun fr => !permittedAt k fr f

def removedAt (k : Nat) (fan : Fan) : Nat :=
  DiskCovering.N26.Lower.B15.Core.Residual.B15Core.faceCode (forbiddenAt k ((List.finRange 15).map (fixedRows k fan)))

private theorem present_permittedAt (k n : Nat) (fr : Faces)
    (ok₁ : DiskCovering.N26.Lower.B15.Core.Residual.B15Core.admissible k fr n=true) (ok₂ : DiskCovering.N26.Lower.B15.Core.Residual.B15Core.noSharedChord k fr n=true)
    (f : DiskCovering.N26.Lower.B15.Core.Residual.B15Core.Face) (bit : n.testBit f.val=true) : permittedAt k fr f=true := by
  have w := List.all_eq_true.mp ok₁ f (List.mem_finRange f)
  have c := List.all_eq_true.mp ok₂ f (List.mem_finRange f)
  apply Bool.and_eq_true_iff.mpr
  exact ⟨by simpa [bit] using w,by simpa [bit] using c⟩

theorem survivesAt (k : Nat) {fan : Fan} (n : Nat) (o : Macro.Residual.B15Macro.Pin)
    (w : DiskCovering.N26.Lower.B15.Core.Residual.B15Core.admissible k (fixedRows k fan o) n=true)
    (c : DiskCovering.N26.Lower.B15.Core.Residual.B15Core.noSharedChord k (fixedRows k fan o) n=true) : n &&& removedAt k fan=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.zero_testBit]
  by_cases hn : n.testBit i=true
  · have no : (removedAt k fan).testBit i=false := by
      by_contra yes
      have bit : (removedAt k fan).testBit i=true := by
        cases h : (removedAt k fan).testBit i
        · exact (yes h).elim
        · rfl
      have mem := (DiskCovering.Exact.Certificate.FiniteBitset.testBit_fold_lor _ _ i).mp
        (show (DiskCovering.Exact.Certificate.FiniteBitset.foldUnion (forbiddenAt k ((List.finRange 15).map (fixedRows k fan)))
          (fun f => 2^f.val)).testBit i=true from bit)
      obtain ⟨f,hf,eq⟩ := mem
      have fi : f.val=i := by simpa [Nat.testBit_two_pow] using eq
      have bad := List.all_eq_true.mp (Finset.mem_filter.mp hf).2 (fixedRows k fan o)
        (List.mem_map.mpr ⟨o,List.mem_finRange _,rfl⟩)
      have ok := present_permittedAt k n _ w c f (by simpa only [fi] using hn)
      simp [ok] at bad
    simp [no]
  · simp [Bool.eq_false_iff.mpr hn]

abbrev removed := removedAt 9

structure Locator where
  id : Nat
  p : Minimality.PhysicalChart.Placement
  flip : Bool

structure CheckedQuery where
  valid : Bool
  inner : Faces

def Locator.queryIn (pool : List Faces) (fan : Fan) (h : Locator) : CheckedQuery :=
  match pool.toArray[h.id]? with
  | none => ⟨false,[]⟩
  | some q =>
    let k := fan.length
    let surface := (Minimality.FanAddress.outside fan).filter fun t => decide (t.a<15+k ∧ t.b<15+k ∧ t.c<15+k)
    let placed := q.map (Minimality.CoreChart.placed h.p h.flip k (11-k))
    ⟨Minimality.FoldChart.checked (15+k+(11-k)) placed,placed.filter fun t => !Minimality.PhysicalFans.covered surface t⟩

def CheckedQuery.paid (q : CheckedQuery) (inner : Faces) : Bool :=
  q.valid && q.inner.all (Minimality.PhysicalFans.covered inner)

theorem paid_in (pool : List Faces) {fan : Fan} {n : Nat} {loc : Locator}
    (h : (loc.queryIn pool fan).paid (Minimality.CoreOrientation.positive fan.length (Minimality.SignedFan.decode n))=true) :
    ∃ q∈pool,
      Minimality.SignedFan.fits fan n loc.p loc.flip q=true := by
  cases hd : pool.toArray[loc.id]? with
  | none => simp [Locator.queryIn,CheckedQuery.paid,hd] at h
  | some q =>
    let k := fan.length
    let surface := (Minimality.FanAddress.outside fan).filter fun t => decide (t.a<15+k ∧ t.b<15+k ∧ t.c<15+k)
    let inner := Minimality.CoreOrientation.positive k (Minimality.SignedFan.decode n)
    let ts := q.map (Minimality.CoreChart.placed loc.p loc.flip k (11-k))
    obtain ⟨nd,seen⟩ : Minimality.FoldChart.checked (15+k+(11-k)) ts=true ∧
        (ts.filter fun t => !Minimality.PhysicalFans.covered surface t).all (Minimality.PhysicalFans.covered inner)=true := by
      simpa only [Locator.queryIn,hd,CheckedQuery.paid,Bool.and_eq_true] using h
    refine ⟨q,?_,Bool.and_eq_true_iff.mpr ⟨nd,List.all_eq_true.mpr ?_⟩⟩
    · simpa only [List.mem_toArray] using Array.mem_of_getElem? hd
    · intro t ht
      change Minimality.PhysicalFans.covered (surface++inner) t=true
      simp only [Minimality.PhysicalFans.covered,List.any_append,Bool.or_eq_true_iff]
      by_cases ext : Minimality.PhysicalFans.covered surface t=true
      · exact Or.inl ext
      · exact Or.inr (List.all_eq_true.mp seen t (List.mem_filter.mpr ⟨ht,by simp [ext]⟩))

abbrev Locator.query (fan : Fan) (h : Locator) : CheckedQuery :=
  h.queryIn (DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.physicalFaces++RimLast.Residual.B15RimLast.MarkedPrices.shapes) fan

structure Sheet where
  fan : Fan
  bad : Nat
  locators : List Locator
  choices : List Nat

def readLocator : Reader Locator := fun c => do
  let (id,c) ← readNat c
  let (o,c) ← Macro.Residual.B15Macro.index 15 c
  let (s,c) ← readNat c
  let (r,c) ← readNat c
  let (f,c) ← readNat c
  return (⟨id,⟨o,s,r==1⟩,f==1⟩,c)

def readSheet : Reader Sheet := fun c => do
  let (w,c) ← readList (readList readNat) c
  let (b,c) ← readNat c
  let (h,c) ← readList readLocator c
  let (ii,c) ← readList readNat c
  return (⟨w,b,h,ii⟩,c)

def sheetList (d : Payload) := (parse d (readList readSheet)).getD []

/-- The 18,018 original filling integers are oriented once and shared by all exterior queries. -/
def originals : List (Nat × Faces) := (DiskCovering.N26.Lower.B15.Core.Residual.B15Core.codes 9).mergeSort.map fun n =>
  (n,Minimality.CoreOrientation.positive 9 (Minimality.SignedFan.decode n))

def checkChoices (plans : Array CheckedQuery) : List (Nat × Faces) → List Nat → Bool
  | [],[] => true
  | c::cs,i::is => (plans[i]?.any fun p => p.paid c.2) && checkChoices plans cs is
  | _,_ => false

theorem found {plans : Array CheckedQuery} {cs : List (Nat × Faces)} {xs : List Nat}
    (ok : checkChoices plans cs xs=true) {c : Nat × Faces} (mem : c∈cs) :
    ∃ p∈plans,p.paid c.2=true := by
  induction cs generalizing xs with
  | nil => exact (List.not_mem_nil mem).elim
  | cons hd tail ih =>
    cases xs with
    | nil => simp [checkChoices] at ok
    | cons a as =>
      obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp mem with rfl|ht
      · cases eq : plans[a]? with
        | none => simp [eq] at one
        | some q =>
          exact ⟨q,Array.mem_of_getElem? eq,by simpa [eq] using one⟩
      · exact ih rest ht

def Sheet.verified (s : Sheet) : Bool :=
  decide (s.fan.length=9 ∧ s.bad=removed s.fan) &&
  checkChoices ((s.locators.map (fun p => p.query s.fan)).toArray)
    (originals.filter fun c => c.1 &&& s.bad == 0) s.choices

def defaultPoolArr : Array Faces :=
  (DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.physicalFaces ++ RimLast.Residual.B15RimLast.MarkedPrices.shapes).toArray

def Locator.queryFast (fan : Fan) (h : Locator) : CheckedQuery :=
  match defaultPoolArr[h.id]? with
  | none => ⟨false, []⟩
  | some q =>
    let k := fan.length
    let surface := (Minimality.FanAddress.outside fan).filter fun t => decide (t.a < 15 + k ∧ t.b < 15 + k ∧ t.c < 15 + k)
    let placed := q.map (Minimality.CoreChart.placed h.p h.flip k (11 - k))
    ⟨Minimality.FoldChart.checked (15 + k + (11 - k)) placed, placed.filter fun t => !Minimality.PhysicalFans.covered surface t⟩

def Sheet.verifiedFast (s : Sheet) : Bool :=
  decide (s.fan.length = 9 ∧ s.bad = removed s.fan) &&
  checkChoices ((s.locators.map (fun p => p.queryFast s.fan)).toArray)
    (originals.filter fun c => c.1 &&& s.bad == 0) s.choices

@[csimp] theorem Sheet.verified_eq_fast : @Sheet.verified = @Sheet.verifiedFast := rfl

def verified (d : Payload) : Bool :=
  match parse d (readList readSheet) with
  | some ss => ss.all Sheet.verified
  | none => false

theorem sheet_sound {s : Sheet} (paid : s.verified=true) (n : Nat) (o : Macro.Residual.B15Macro.Pin)
    (source : n∈DiskCovering.N26.Lower.B15.Core.Residual.B15Core.codes 9) (w : DiskCovering.N26.Lower.B15.Core.Residual.B15Core.admissible 9 (fixedRows 9 s.fan o) n=true)
    (c : DiskCovering.N26.Lower.B15.Core.Residual.B15Core.noSharedChord 9 (fixedRows 9 s.fan o) n=true) :
    ∃ pl flip q, q∈DiskCovering.N26.Lower.B15.Physical.Residual.B15Physical.physicalFaces++RimLast.Residual.B15RimLast.MarkedPrices.shapes ∧
      Minimality.SignedFan.fits s.fan n pl flip q=true := by
  obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp paid
  obtain ⟨sz,bad⟩ := of_decide_eq_true head
  let pair := (n,Minimality.CoreOrientation.positive 9 (Minimality.SignedFan.decode n))
  have listed : pair∈originals := List.mem_map.mpr ⟨n,(List.mergeSort_perm _ _).mem_iff.mpr source,rfl⟩
  have kept : pair∈originals.filter (fun c => c.1 &&& s.bad == 0) := by
    refine List.mem_filter.mpr ⟨listed,?_⟩
    simp [pair,bad,survivesAt 9 n o w c]
  obtain ⟨p,m,hp⟩ := found rest kept
  obtain ⟨loc,_,eq⟩ := List.mem_map.mp (List.mem_toArray.mp m)
  rw [←eq] at hp
  have ok : (loc.query s.fan).paid (Minimality.CoreOrientation.positive s.fan.length (Minimality.SignedFan.decode n))=true := by
    simpa only [sz] using hp
  obtain ⟨q,qq,fit⟩ := paid_in _ ok
  exact ⟨loc.p,loc.flip,q,qq,fit⟩

end DiskCovering.N26.Lower.B15.K9.Core.Residual.B15NineCore
