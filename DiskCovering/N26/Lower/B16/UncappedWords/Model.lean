module

public import DiskCovering.N26.Lower.B16.DoubleArea.Catalog
public import DiskCovering.N26.Lower.B16.Ring.Ordinary
public import DiskCovering.N26.Lower.B16.Ring.SharedChord

@[expose] public section

namespace DiskCovering.N26.Lower.B16.UncappedWords.Residual.B16UncappedWords
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (price)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral Classification.Uniform DiskCovering.N26.Lower.Candidate Exact.Certificate.CompactStream
open Ring.Residual.B16Ring Uniform.Residual.B16Uniform DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

namespace SearchFast
open Uniform.Residual.B16Uniform.Census Uniform.Residual.B16Uniform.Census.Search

private theorem fits_absent {r : Edge → Bool} {s : Finset Face} {c : Vector Nat 45}
    {f : Face} (h : fits r s c f = true) : f ∉ s :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

private theorem choices_fits {r : Edge → Bool} {s : Finset Face} {c : Vector Nat 45}
    {l : List Edge} {f : Face} (h : f ∈ choices r s c l) : fits r s c f = true := by
  cases l with
  | nil => exact (List.mem_filter.mp h).2
  | cons e es =>
    have keep (lists : List (List Face)) (init : List Face)
        (hi : ∀ f ∈ init, fits r s c f = true)
        (hl : ∀ l ∈ lists, ∀ f ∈ l, fits r s c f = true) :
        ∀ f ∈ lists.foldl smaller init, fits r s c f = true := by
      induction lists generalizing init with
      | nil => exact hi
      | cons l ls ih =>
        apply ih _ _ (fun l h => hl l (.tail _ h))
        unfold smaller
        split
        · exact hl l (.head _)
        · exact hi
    apply keep _ _ (fun _ hf => (List.mem_filter.mp hf).2) _ f h
    intro l hl _ hf
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
    exact (List.mem_filter.mp hf).2


/-- A successful decision on each terminal shape suffices for the same census. -/
theorem test_of_closed (listed : Finset Face → Bool)
    (h : ∀ s : Finset Face, s.card=10 → closed s=true → listed s=true) :
    Uniform.Residual.B16Uniform.Census.Search.test rim closed listed 10 ∅=true := by
  have go (fuel : Nat) (s : Finset Face) (size : s.card+fuel=10) :
      Uniform.Residual.B16Uniform.Census.Search.test rim closed listed fuel s=true := by
    induction fuel generalizing s with
    | zero =>
      have hs : s.card=10 := by omega
      cases hc : closed s
      · simp only [Uniform.Residual.B16Uniform.Census.Search.test, hc, Bool.not_false, Bool.true_or]
      · simpa only [Uniform.Residual.B16Uniform.Census.Search.test, hc, Bool.not_true, Bool.false_or] using h s hs hc
    | succ fuel ih =>
      rw [Uniform.Residual.B16Uniform.Census.Search.test]
      split
      · rfl
      · apply List.all_eq_true.mpr
        intro f hf
        have absent := fits_absent (choices_fits hf)
        apply ih
        rw [Finset.card_insert_of_notMem absent]
        omega
  exact go 10 ∅ (by decide)

end SearchFast

inductive Terminal where
  | path
  | price (index : Nat) (swap : Bool)
  | window (index : Nat) (swap : Bool)
  | shared (face : Uniform.Residual.B16Uniform.Census.Face) (left right : Fin 8) (anchor : Anchor)

structure Key where
  mask : Nat
  terminal : Terminal

structure Program where
  word : List Nat
  keys : List Key
  indices : List Nat

def readKey : Reader Key := fun c => do
  let (mask,c) ← readNat c
  let (tag,c) ← readNat c
  match tag with
  | 0 => return (⟨mask,.path⟩,c)
  | 1 | 2 => do
    let (i,c) ← readNat c
    let (s,c) ← Uniform.Residual.B16Uniform.index 2 c
    return (⟨mask,if tag=1 then .price i (s.val==1) else .window i (s.val==1)⟩,c)
  | 3 => do
    let (f,c) ← Uniform.Residual.B16Uniform.index 120 c
    let (i,c) ← Uniform.Residual.B16Uniform.index 8 c
    let (j,c) ← Uniform.Residual.B16Uniform.index 8 c
    let (a,c) ← Uniform.Residual.B16Uniform.index 16 c
    return (⟨mask,.shared f i j a⟩,c)
  | _ => none

def readProgram (src : Payload) := parse src (fun c => do
  let (w,c) ← readList readNat c
  let (keys,c) ← readList readKey c
  let (indices,c) ← readList readNat c
  return ((⟨w,keys,indices⟩ : Program),c))

def model (w : List Nat) (core : Nat) :=
  centralNet (wordPins w) core ++ ordinaryFaces w

def reordered (swap : Bool) (fs : List (Finset Center)) :=
  if swap then DoubleArea.Residual.B16DoubleArea.swapped fs else fs

def priceArray := DoubleArea.Residual.B16DoubleArea.certificates.toArray
def windowArray := DoubleArea.Residual.B16DoubleArea.windows.toArray

def Key.check (w : List Nat) (k : Key) : Bool :=
  let ps := wordPins w
  let fs := model w k.mask
  match k.terminal with
  | .path => !Ring.Residual.B16Ring.Metric.consistent fs
  | .price i s => match priceArray[i]? with
    | some p => present p.packet (reordered s fs)
    | none => false
  | .window i s => match windowArray[i]? with
    | some ws => DoubleArea.Residual.B16DoubleArea.windowFits ws (reordered s fs)
    | none => false
  | .shared f i j a => k.mask.testBit f.val && decide (i≠j ∧
    Uniform.Residual.B16Uniform.Census.innerIndex i∈Uniform.Residual.B16Uniform.Census.triple f ∧
    Uniform.Residual.B16Uniform.Census.innerIndex j∈Uniform.Residual.B16Uniform.Census.triple f ∧
    a∈eightGuards ps i ∧ a∈eightGuards ps j ∧ finRotate 8 i≠j ∧ finRotate 8 j≠i)

def includes (mask c : Nat) : Bool := (mask &&& c)==mask

def selected (keys : List Key) (c index : Nat) : Bool :=
  match keys[index]? with | none => false | some k => includes k.mask c

def checkIndices (keys : List Key) : List Nat → List Nat → Bool
  | [],[] => true
  | c::cs,i::is => selected keys c i && checkIndices keys cs is
  | _,_ => false

def Program.valid (codes : List Nat) (g : Program) : Bool :=
  g.keys.all (Key.check g.word) && checkIndices g.keys codes g.indices

/-- Resolve the unchanged certificate indices against a single indexed copy. -/
def checkIndicesArray (keys : Array Key) : List Nat → List Nat → Bool
  | [],[] => true
  | c::cs,i::is =>
    (match keys[i]? with | none => false | some k => includes k.mask c) &&
      checkIndicesArray keys cs is
  | _,_ => false

theorem checkIndicesArray_eq (keys : List Key) (codes ids : List Nat) :
    checkIndicesArray keys.toArray codes ids = checkIndices keys codes ids := by
  induction codes generalizing ids with
  | nil => cases ids <;> rfl
  | cons c cs ih =>
    cases ids with
    | nil => rfl
    | cons i is => simp only [checkIndicesArray, checkIndices, selected, List.getElem?_toArray, ih]

def Key.checkWith (ps : List Anchor) (ring ordinary : List (Finset Center)) (k : Key) : Bool :=
  let fs := (ring ++ coreFaces k.mask) ++ ordinary
  match k.terminal with
  | .path => !Ring.Residual.B16Ring.Metric.consistent fs
  | .price i s => match priceArray[i]? with
    | some p => present p.packet (reordered s fs)
    | none => false
  | .window i s => match windowArray[i]? with
    | some ws => DoubleArea.Residual.B16DoubleArea.windowFits ws (reordered s fs)
    | none => false
  | .shared f i j a => k.mask.testBit f.val && decide (i≠j ∧
    Uniform.Residual.B16Uniform.Census.innerIndex i∈Uniform.Residual.B16Uniform.Census.triple f ∧
    Uniform.Residual.B16Uniform.Census.innerIndex j∈Uniform.Residual.B16Uniform.Census.triple f ∧
    a∈eightGuards ps i ∧ a∈eightGuards ps j ∧ finRotate 8 i≠j ∧ finRotate 8 j≠i)

def Program.validFast (codes : List Nat) (g : Program) : Bool :=
  let ps := wordPins g.word
  let ring := ringFaces ps
  let ordinary := ordinaryFaces g.word
  g.keys.all (Key.checkWith ps ring ordinary) && checkIndicesArray g.keys.toArray codes g.indices

@[csimp] theorem Program.valid_eq_fast : Program.valid = Program.validFast := by
  funext codes g
  simp only [Program.valid, Program.validFast, checkIndicesArray_eq]
  rfl

def programCheck (codes : List Nat) (src : Payload) : Bool :=
  match readProgram src with | some g => Program.valid codes g | none => false

theorem read_valid (codes : List Nat) (src : Payload) (ok : programCheck codes src=true) {g : Program}
    (eq : readProgram src=some g) : Program.valid codes g=true := by simpa only [programCheck,eq] using ok

theorem selected_of_mem (keys : List Key) (codes ids : List Nat) (pass : checkIndices keys codes ids=true)
    (c : Nat) (mem : c∈codes) : ∃k∈keys,includes k.mask c=true := by
  induction codes generalizing ids with
  | nil => simp at mem
  | cons a cs ih =>
    cases ids with
    | nil => simp [checkIndices] at pass
    | cons i is =>
      obtain ⟨choice,rest⟩ := Bool.and_eq_true_iff.mp pass
      rcases List.mem_cons.mp mem with rfl|tail
      · cases hx : keys[i]? with
        | none => simp [selected,hx] at choice
        | some k => exact ⟨k,List.mem_of_getElem? hx,by simpa only [selected,hx] using choice⟩
      · exact ih is rest tail

theorem bit_of {a c : Nat} (hit : includes a c=true) {i : Nat}
    (ha : a.testBit i=true) : c.testBit i=true := by
  have eq : a &&& c=a := by simpa only [includes,beq_iff_eq] using hit
  have same := congrArg (fun m : Nat => m.testBit i) eq
  simpa only [Nat.testBit_and,ha,Bool.true_and] using same

theorem subcore {a c : Nat} (hit : includes a c=true) :
    ∀ f∈coreFaces a,f∈coreFaces c := by
  intro f mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange _,bit_of hit (List.mem_filter.mp hi).2⟩,rfl⟩

theorem avoid_price {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : List (Finset Center)}
    (T : RealizationOf D fs) (cap : R≤workingUpper) {i : Nat} (s : Bool)
    {p : CoreArea.Residual.B16CoreArea.Price} (found : priceArray[i]?=some p) :
    present p.packet (reordered s fs)≠true := by
  have mem : p∈DoubleArea.Residual.B16DoubleArea.certificates := List.mem_of_getElem? (by
    simpa only [priceArray,List.getElem?_toArray] using found)
  obtain ⟨b,_,entry⟩ := List.mem_flatMap.mp mem
  have pair := DoubleArea.Residual.B16DoubleArea.rejects p (CoreArea.Residual.B16CoreArea.valid_price b.code b.checked p entry) T cap
  cases s
  · exact pair.1
  · exact pair.2

theorem avoid_window {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : List (Finset Center)}
    (T : RealizationOf D fs) (cap : R≤workingUpper) {i : Nat} (s : Bool)
    {ws : List (Finset Center)} (found : windowArray[i]?=some ws) :
    DoubleArea.Residual.B16DoubleArea.windowFits ws (reordered s fs)≠true := by
  have mem : ws∈DoubleArea.Residual.B16DoubleArea.windows := List.mem_of_getElem? (by
    simpa only [windowArray,List.getElem?_toArray] using found)
  obtain ⟨b,_,entry⟩ := List.mem_flatMap.mp mem
  have pair := DoubleArea.Residual.B16DoubleArea.windowRejects T cap (DoubleArea.Residual.B16DoubleArea.badWindow b.code b.checked ws entry)
  cases s
  · exact pair.1
  · exact pair.2

theorem sound {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (cut : Fin A.rim.size) (s8 : A.rim.size=8) (_ten : (originalBlock A.root).card=10)
    (full : originalBlock A.root=interiorSites D.center) (uncap : IsEmpty (OwnerFace D.center))
    (cap : R≤workingUpper) (g : Program) (w : g.word=word D A hb cut) (codes : List Nat)
    (actual : centralCode D A hb cut∈codes) (ok : Program.valid codes g=true) : False := by
  let c := centralCode D A hb cut
  obtain ⟨localCheck,total⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨k,km,hit⟩ := selected_of_mem g.keys codes g.indices total c actual
  have pass := List.all_eq_true.mp localCheck k km
  have ps : wordPins g.word=positions D A hb cut := by rw [w,pins_eq]
  have T : Nonempty (RealizationOf D (model g.word k.mask)) := by
    apply full_face_realization D A hb full cut (by omega)
    intro f mem
    rcases List.mem_append.mp mem with inner|outer
    · apply List.mem_append_left
      change f∈ringFaces (wordPins g.word) ++ coreFaces k.mask at inner
      rw [ps] at inner
      rcases List.mem_append.mp inner with ring|core
      · exact List.mem_append_left _ ring
      · exact List.mem_append_right _ (subcore hit f core)
    · rw [w] at outer
      exact List.mem_append_right _ (ordinary_real D A hb full uncap cut f outer)
  obtain ⟨T⟩ := T
  cases term : k.terminal with
  | path =>
    have no : Ring.Residual.B16Ring.Metric.consistent (model g.word k.mask)=false := by simpa [Key.check,term] using pass
    exact Bool.noConfusion (no.symm.trans (Ring.Residual.B16Ring.Metric.actual_consistent T cap))
  | price i s =>
    cases found : priceArray[i]? with
    | none => simp [Key.check,term,found] at pass
    | some p => exact avoid_price T cap s found (by simpa only [Key.check,term,found] using pass)
  | window i s =>
    cases found : windowArray[i]? with
    | none => simp [Key.check,term,found] at pass
    | some ws => exact avoid_window T cap s found (by simpa only [Key.check,term,found] using pass)
  | shared f i j a =>
    have h : (k.mask.testBit f.val && decide (i≠j ∧
      Uniform.Residual.B16Uniform.Census.innerIndex i∈Uniform.Residual.B16Uniform.Census.triple f ∧ Uniform.Residual.B16Uniform.Census.innerIndex j∈Uniform.Residual.B16Uniform.Census.triple f ∧
      a∈eightGuards (wordPins g.word) i ∧ a∈eightGuards (wordPins g.word) j ∧ finRotate 8 i≠j ∧ finRotate 8 j≠i))=true := by
      simpa only [Key.check,term] using pass
    obtain ⟨one,guards⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ne,fi,fj,ai,aj,ni,nj⟩ := of_decide_eq_true guards
    rw [ps] at ai aj
    exact (eight_shared_chords D A hb cut s8 full f (bit_of hit one) i j ne fi fj a ai aj).elim ni nj

end DiskCovering.N26.Lower.B16.UncappedWords.Residual.B16UncappedWords
