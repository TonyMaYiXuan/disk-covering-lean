module

public import DiskCovering.N26.Lower.B16.Caps.Realization
public import DiskCovering.N26.Lower.B16.Bare.Catalog
public import DiskCovering.N26.Lower.B16.CapWords.MetricBits
import Std.Data.HashSet.Lemmas

@[expose] public section

namespace DiskCovering.N26.Lower.B16.CapWords.Residual.B16CapWords
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (checkFan price)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral Classification.Uniform DiskCovering.N26.Lower.Candidate Exact.Certificate.CompactStream
open Uniform.Residual.B16Uniform Ring.Residual.B16Ring UncappedWords.Residual.B16UncappedWords PentagonWords.Residual.B16PentagonWords DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Caps.Residual.B16Caps.Fans

abbrev Fan := List (List Nat)

def Key.checkFan (f : Fan) (k : Key) : Bool :=
  let fs := network f k.mask
  match k.terminal with
  | .path => !Ring.Residual.B16Ring.Metric.consistent fs
  | .price i s => match priceArray[i]? with
    | some p => present p.packet (reordered s fs)
    | none => false
  | .window i s => match windowArray[i]? with
    | some ws => DoubleArea.Residual.B16DoubleArea.windowFits ws (reordered s fs)
    | none => false
  | .shared .. => k.check (f.map List.sum)

/-- The 34 physical triangles comprise the actual core, the supports, the
actual intervening fan triangles and the original owner ears. -/
def capLayout (f : Fan) (c : Nat) (vs aps : List Center) : Layout :=
  ⟨fun i => vs.getD i.val 0,fun i => aps.getD i.val 0,network f c⟩

structure Mark where
  code : Nat
  vs : List Center
  aps : List Center

def Mark.ok (f : Fan) (m : Mark) : Bool := (capLayout f m.code m.vs m.aps).check (network f m.code)

structure Program where
  f : Fan
  keys : List Key
  pent : List Mark

def Program.check (g : Program) : Bool :=
  (g.keys.all (Key.checkFan g.f) && g.pent.all (Mark.ok g.f)) &&
    absoluteCodes.all (fun c => g.keys.any (fun k => includes k.mask c) || (g.pent.map Mark.code).contains c)

private def coreIndices (mask : Nat) : List Uniform.Residual.B16Uniform.Census.Face :=
  if h : mask.log2 < 120 then
    if mask == 2 ^ mask.log2 then [⟨mask.log2,h⟩] else
      (List.finRange 120).filter (fun i => mask.testBit i.val)
  else (List.finRange 120).filter (fun i => mask.testBit i.val)

private theorem singletonFilter {α : Type} [DecidableEq α] {a : α} {xs : List α}
    (nodup : xs.Nodup) (mem : a ∈ xs) :
    xs.filter (fun j => decide (a = j)) = [a] := by
  induction xs with
  | nil => simp at mem
  | cons b xs ih =>
    obtain ⟨notMem, distinct⟩ := List.nodup_cons.mp nodup
    by_cases h : a = b
    · subst b
      have empty : xs.filter (fun j => decide (a = j)) = [] :=
        List.filter_eq_nil_iff.mpr fun j hj eq => notMem ((of_decide_eq_true eq).symm ▸ hj)
      simp only [List.filter_cons, decide_true, ite_true, empty]
    · have rest := (List.mem_cons.mp mem).resolve_left h
      simp only [List.filter_cons, decide_eq_false h, Bool.false_eq_true, ite_false, ih distinct rest]

private theorem coreIndices_eq (mask : Nat) :
    coreIndices mask = (List.finRange 120).filter (fun i => mask.testBit i.val) := by
  unfold coreIndices
  split
  · rename_i bound
    split
    · rename_i h
      let i : Uniform.Residual.B16Uniform.Census.Face := ⟨mask.log2,bound⟩
      rw [List.filter_congr (fun j _ => by
        rw [beq_iff_eq.mp h, Nat.testBit_two_pow])]
      exact (singletonFilter (a := i) (List.nodup_finRange 120) (List.mem_finRange i)).symm
    · rfl
  · rfl

private def coreMasks (mask : Nat) : List Nat :=
  let encoded := Vector.ofFn (fun f : Uniform.Residual.B16Uniform.Census.Face =>
    B16Ring.Metric.encode ((Uniform.Residual.B16Uniform.Census.triple f).image Ring.Residual.B16Ring.centerLabel))
  (coreIndices mask).map encoded.get

private theorem coreMasks_eq (mask : Nat) :
    coreMasks mask = (Ring.Residual.B16Ring.coreFaces mask).map B16Ring.Metric.encode := by
  simp only [coreMasks, coreIndices_eq, Ring.Residual.B16Ring.coreFaces, List.map_map, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn,
    Function.comp_def]

private def faceIndex (fs : List (Finset Center)) : Std.HashSet Nat :=
  Std.HashSet.ofList (fs.map B16Ring.Metric.encode)

private theorem mem_faceIndex (fs : List (Finset Center)) (f : Finset Center) :
    (faceIndex fs).contains (B16Ring.Metric.encode f) = true ↔ f ∈ fs := by
  simp only [faceIndex, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨g,hg,e⟩ => B16Ring.Metric.encode_injective e ▸ hg, fun h => ⟨f,h,rfl⟩⟩

private def presentCached (fs : List (Finset Center)) (core : List (Finset Center))
    (packet : Packet) : Bool :=
  let index := faceIndex fs
  packet.faces.all (fun f => index.contains (B16Ring.Metric.encode f) || decide (f ∈ core))

private theorem presentCached_eq (ring core outer : List (Finset Center)) (swap : Bool)
    (packet : Packet) :
    presentCached (reordered swap (ring ++ outer)) (reordered swap core) packet =
      present packet (reordered swap ((ring ++ core) ++ outer)) := by
  rw [Bool.eq_iff_iff]
  cases swap <;> simp only [presentCached, present, reordered, Bool.false_eq_true, ite_false, ite_true,
    DoubleArea.Residual.B16DoubleArea.swapped, List.map_append, List.all_eq_true, Bool.or_eq_true,
    mem_faceIndex, decide_eq_true_eq, List.mem_append] <;>
    exact forall_congr' (fun _ => imp_congr_right (fun _ => by tauto))

private structure CoverMasks where
  singles : Nat
  others : List Nat

private def coverMasks : List Nat → CoverMasks
  | [] => ⟨0, []⟩
  | m::ms =>
    let tail := coverMasks ms
    if m == 2 ^ m.log2 then ⟨m ||| tail.singles, tail.others⟩
    else ⟨tail.singles, m::tail.others⟩

private def CoverMasks.hits (d : CoverMasks) (c : Nat) : Bool :=
  (d.singles &&& c != 0) || d.others.any (fun m => includes m c)

private theorem singleHit (i c : Nat) : (2^i &&& c != 0) = includes (2^i) c := by
  have hm : 2^i &&& c = if c.testBit i then 2^i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases e : i = j
    · subst j
      cases hb : c.testBit i <;> simp [Nat.testBit_and, Nat.testBit_two_pow_self, hb]
    · have zero := Nat.testBit_two_pow_of_ne e
      cases hb : c.testBit i <;> simp [Nat.testBit_and, zero]
  unfold UncappedWords.Residual.B16UncappedWords.includes
  rw [hm]
  cases c.testBit i
  · simp [Ne.symm (Nat.ne_of_gt (Nat.two_pow_pos i))]
  · simp

private theorem unionHit (a b c : Nat) :
    ((a ||| b) &&& c != 0) = ((a &&& c != 0) || (b &&& c != 0)) := by
  rw [Nat.and_or_distrib_right, Bool.eq_iff_iff]
  simp only [bne_iff_ne, Bool.or_eq_true]
  change ¬ ((a &&& c ||| b &&& c) = 0) ↔ ¬ ((a &&& c) = 0) ∨ ¬ ((b &&& c) = 0)
  rw [Nat.or_eq_zero_iff, not_and_or]

private theorem coverMasks_eq (ms : List Nat) (c : Nat) :
    (coverMasks ms).hits c = ms.any (fun m => includes m c) := by
  induction ms with
  | nil => simp [coverMasks, CoverMasks.hits]
  | cons m ms ih =>
    by_cases hm : m == 2^m.log2
    · have single : (m &&& c != 0) = includes m c := by
        generalize hv : m.log2 = i at hm
        rw [beq_iff_eq.mp hm]
        exact singleHit i c
      simp only [coverMasks, hm, ite_true, CoverMasks.hits, unionHit, single, List.any_cons]
      rw [Bool.or_assoc]
      exact congrArg (includes m c || ·) ih
    · simp only [coverMasks, hm, Bool.false_eq_true, ite_false, CoverMasks.hits, List.any_cons]
      rw [Bool.or_left_comm]
      exact congrArg (includes m c || ·) ih

private def coversCached (g : Program) : Bool :=
  let index := coverMasks (g.keys.map UncappedWords.Residual.B16UncappedWords.Key.mask)
  let marks := g.pent.map Mark.code
  absoluteCodes.all (fun c => index.hits c || marks.contains c)

private theorem coversCached_eq (g : Program) :
    coversCached g = absoluteCodes.all
      (fun c => g.keys.any (fun k => includes k.mask c) || (g.pent.map Mark.code).contains c) := by
  simp only [coversCached, coverMasks_eq, List.any_map, Function.comp_def]

@[no_expose] def Program.checkCached (g : Program) : Bool :=
  let word := g.f.map List.sum
  let ring := Ring.Residual.B16Ring.ringFaces (Ring.Residual.B16Ring.wordPins word)
  let outer := outerFaces g.f
  let faces := fun mask => (ring ++ Ring.Residual.B16Ring.coreFaces mask) ++ outer
  let ringMasks := ring.map B16Ring.Metric.encode
  let tailMasks := outer.map B16Ring.Metric.encode ++ (List.ofFn Ring.Residual.B16Ring.Metric.ends).map B16Ring.Metric.encode
  let path := fun mask => B16Ring.Metric.consistentMasks (ringMasks ++ coreMasks mask ++ tailMasks)
  let unreflected := faceIndex (ring ++ outer)
  let reflected := faceIndex (reordered true (ring ++ outer))
  let core := fun mask => (coreIndices mask).map (fun f =>
    (Uniform.Residual.B16Uniform.Census.triple f).image Ring.Residual.B16Ring.centerLabel)
  let prices := priceArray
  let windows := windowArray
  (g.keys.all (fun k =>
    match k.terminal with
    | .path => !path k.mask
    | .price i s => match prices[i]? with
      | some p =>
        let idx := if s then reflected else unreflected
        let fs := reordered s (core k.mask)
        p.packet.faces.all (fun f => idx.contains (B16Ring.Metric.encode f) || decide (f ∈ fs))
      | none => false
    | .window i s => match windows[i]? with
      | some ws => DoubleArea.Residual.B16DoubleArea.windowFits ws (reordered s (faces k.mask))
      | none => false
    | .shared .. => k.check word) &&
    g.pent.all (fun m => (capLayout g.f m.code m.vs m.aps).check (faces m.code))) &&
    coversCached g

private theorem cachedPath_eq (ring outer : List (Finset Center)) (mask : Nat) :
    B16Ring.Metric.consistentMasks (ring.map B16Ring.Metric.encode ++ coreMasks mask ++
      (outer.map B16Ring.Metric.encode ++ (List.ofFn Ring.Residual.B16Ring.Metric.ends).map B16Ring.Metric.encode)) =
      Ring.Residual.B16Ring.Metric.consistent ((ring ++ Ring.Residual.B16Ring.coreFaces mask) ++ outer) := by
  rw [← B16Ring.Metric.consistentMasks_eq]
  simp only [Ring.Residual.B16Ring.Metric.groups, List.map_append, coreMasks_eq, List.append_assoc]

theorem Program.checkCached_eq (g : Program) : g.checkCached = g.check := by
  simp only [Program.checkCached, Program.check, cachedPath_eq, coversCached_eq]
  congr 2
  apply List.all_congr rfl
  intro k
  cases hterm : k.terminal with
  | path => simp only [Key.checkFan, hterm]; rfl
  | shared f i j a => simp only [Key.checkFan, hterm]
  | window i s => simp only [Key.checkFan, hterm]; rfl
  | price i s =>
    simp only [Key.checkFan, hterm]
    cases hp : priceArray[i]? with
    | none => rfl
    | some p =>
      have h := presentCached_eq (Ring.Residual.B16Ring.ringFaces (Ring.Residual.B16Ring.wordPins (g.f.map List.sum)))
        (Ring.Residual.B16Ring.coreFaces k.mask) (outerFaces g.f) s p.packet
      cases s <;> simpa [presentCached, Ring.Residual.B16Ring.coreFaces, coreIndices_eq, Caps.Residual.B16Caps.Fans.network,
        Ring.Residual.B16Ring.centralNet, reordered] using h

def readMark : Reader Mark := fun t => do
  let (c,t) ← readNat t
  let (vs,t) ← readList (Uniform.Residual.B16Uniform.index 26) t
  let (ap,t) ← readList (Uniform.Residual.B16Uniform.index 26) t
  return (⟨c,vs,ap⟩,t)

def readOne : Reader Program := fun t => do
  let (f,t) ← readList (readList readNat) t
  let (ks,t) ← readList readKey t
  let (ps,t) ← readList readMark t
  return (⟨f,ks,ps⟩,t)

def readPlans (src : Payload) := (parse src (readList readOne)).getD []

def checked (src : Payload) : Bool :=
  match parse src (readList readOne) with | none => false | some ps => ps.all Program.check

def checkedCached (src : Payload) : Bool :=
  match parse src (readList readOne) with | none => false | some ps => ps.all Program.checkCached

theorem checked_eq_cached : checked = checkedCached := by
  funext src
  cases eq : parse src (readList readOne)
  · simp only [checked, checkedCached, eq]
  · simp only [checked, checkedCached, eq]
    exact List.all_congr rfl (fun g => (Program.checkCached_eq g).symm)

theorem checked_mem {p : Payload} (ok : checked p=true) {g : Program} (listed : g∈readPlans p) : g.check=true := by
  cases eq : parse p (readList readOne) with
  | none => simp [checked,eq] at ok
  | some ps =>
    simp only [checked,eq] at ok
    exact List.all_eq_true.mp ok g (by simpa only [readPlans,eq,Option.getD_some] using listed)

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s8 : A.rim.size=8)
    (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
    (cap : R≤workingUpper)

include hm hb s8 ten full cap
theorem program_excludes (g : Program) (eq : g.f=fan D hb A full cut) (ok : g.check=true) : False := by
  let c := centralCode D A hb cut
  have exactC : c∈absoluteCodes := UncappedWords.Residual.B16UncappedWords.in_domain (eight_shape_at D A hb cut s8 ten full)
  obtain ⟨checks,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨keys,pent⟩ := Bool.and_eq_true_iff.mp checks
  have actual : ∃ T : RealizationOf D (network g.f c),T.label=label D A hb cut := by
    rw [eq]
    exact realization D A hb full cut cap hm (by omega)
  obtain ⟨T,lab⟩ := actual
  have name : g.f.map List.sum=Ring.Residual.B16Ring.word D A hb cut := by
    simpa only [eq] using fan_sums D hb cap hm A full cut
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all c exactC) with choice|special
  · obtain ⟨k,mem,inc⟩ := List.any_eq_true.mp choice
    have pass := List.all_eq_true.mp keys k mem
    have subset (f : Finset Center) (h : f∈network g.f k.mask) : f∈network g.f c := by
      rcases List.mem_append.mp h with core|outer
      · apply List.mem_append_left
        rcases List.mem_append.mp core with rim|inside
        · exact List.mem_append_left _ rim
        · exact List.mem_append_right _ (subcore inc f inside)
      · exact List.mem_append_right _ outer
    let U : RealizationOf D (network g.f k.mask) := ⟨T.arc,T.forward,T.label,T.outer,fun f h => T.faces f (subset f h)⟩
    cases term : k.terminal with
    | path =>
      have bad : Ring.Residual.B16Ring.Metric.consistent (network g.f k.mask)=false := by simpa [Key.checkFan,term] using pass
      exact Bool.noConfusion (bad.symm.trans (Ring.Residual.B16Ring.Metric.actual_consistent U cap))
    | price i s =>
      cases found : priceArray[i]? with
      | none => simp [Key.checkFan,term,found] at pass
      | some p => exact avoid_price U cap s found (by simpa only [Key.checkFan,term,found] using pass)
    | window i s =>
      cases found : windowArray[i]? with
      | none => simp [Key.checkFan,term,found] at pass
      | some p => exact avoid_window U cap s found (by simpa only [Key.checkFan,term,found] using pass)
    | shared f i j a =>
      have checked : k.check (Ring.Residual.B16Ring.word D A hb cut)=true := by simpa only [Key.checkFan,term,name] using pass
      simp only [UncappedWords.Residual.B16UncappedWords.Key.check,term,pins_eq] at checked
      obtain ⟨one,guards⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨ij,fi,fj,gi,gj,ni,nj⟩ := of_decide_eq_true guards
      exact (eight_shared_chords D A hb cut s8 full f (bit_of inc one) i j ij fi fj a gi gj).elim ni nj
  · obtain ⟨m,mem,mc⟩ := List.mem_map.mp (List.contains_iff_mem.mp special)
    have good := List.all_eq_true.mp pent m mem
    change (capLayout g.f m.code m.vs m.aps).check (network g.f m.code)=true at good
    rw [mc] at good
    exact labelled_patch D A hb cut s8 ten full cap T lab _ good

end
end DiskCovering.N26.Lower.B16.CapWords.Residual.B16CapWords
