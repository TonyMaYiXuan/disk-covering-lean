module

public import DiskCovering.N28.Lower.B16.LowDegree.SingleEar.Payment
public import DiskCovering.N28.Lower.B16.LowDegree.PaidRings

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.SingleEar
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Exact.Certificate.CompactData DiskCovering.N28.Lower.Energy.Area.Network
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.Classification.OuterEar.ClippedAnnulus

structure Detail where
  entry : Entry
  row : Nat
structure Bundle where
  size : Nat
  index : Nat
  details : List Detail

def readDetail : Reader Detail:=fun c=>do
  let (w,c)←readList readNat c
  let (i,c)←readNat c
  let (j,c)←readNat c
  let (r,c)←readNat c
  return (⟨⟨w,i,j⟩,r⟩,c)

def readBundle : Reader Bundle:=fun c=>do
  let (k,c)←readNat c
  let (b,c)←readNat c
  let (ds,c)←readList readDetail c
  return (⟨k,b,ds⟩,c)

def bundles (p : Payload) := (Exact.Certificate.CompactData.parse p (readList readBundle)).getD []

def Bundle.tested (b : Bundle) := ((DiskCovering.N28.Lower.B16.LowDegree.PaidRings.rows b.size)[b.index]?).any fun block=>
  let rows:=block.2.rows.toArray
  b.details.all (fun d=>rows[d.row]?.any d.entry.accepts)

private theorem rawAscii_eq (s : String) :
    Lower.NativeKernel.rawAscii s = DiskCovering.N28.Lower.Energy.Area.BandWords.ascii s := rfl

private theorem all_congr {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ a ∈ l, f a = g a) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, h x List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem x ha))]

private theorem toArray_getD {α : Type*} (l : List α) (i : Nat) (d : α) :
    l.toArray.getD i d = l.getD i d := by
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.toList_toArray,
    List.getD_eq_getElem?_getD]

private theorem rawPolygon_eq (l : List Site) :
    (Lower.NativeKernel.rawPolygon l).map fromRawArc = DiskCovering.N28.Lower.B16.LowDegree.PortBalance.polygon l := by
  unfold Lower.NativeKernel.rawPolygon DiskCovering.N28.Lower.B16.LowDegree.PortBalance.polygon
  dsimp only
  rw [List.size_toArray]
  apply List.ext_getElem (by simp)
  intro i _ _
  simp only [List.getElem_map, List.getElem_range, fromRawArc, toArray_getD]
  rfl

private theorem singleEarForms_eq (s : Entry) :
    (let k := s.word.length
     let pref := Lower.NativeKernel.rawPrefixSums s.word
     let wa := s.word.toArray
     let adv (i : Nat) := wa.getD i 0 - (if i == s.mark then 1 else 0)
     let pos (i j : Nat) := j + if i == s.mark && s.offset < j then 1 else 0
     let runAt (i : Nat) := pref.getD i s.word.sum
     let own (n : Nat) := Lower.NativeKernel.rawSite (16 + n % 16)
     let sh (i : Nat) := Lower.NativeKernel.rawSite (32 + i)
     ((List.range k).flatMap fun i =>
       let ri := runAt i
       (List.range (adv i)).map fun j => (own (ri + pos i j), own (ri + pos i (j + 1)), sh i))) =
      s.listing.map (fun f => (f.a, f.b, f.c)) := by
  unfold Entry.listing
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  dsimp only
  have hpref : (Lower.NativeKernel.rawPrefixSums s.word).getD i s.word.sum = s.run i :=
    DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawPrefixSums_getD s.word i
  have hadv : s.word.toArray.getD i 0 - (if i == s.mark then 1 else 0) = s.advance i := by
    rw [toArray_getD, Entry.advance]
    by_cases h : i = s.mark <;> simp [h]
  rw [hadv, List.map_map]
  apply List.map_congr_left
  intro j _
  have hpos1 : (j + if i == s.mark && s.offset < j then 1 else 0) = s.position i j := by
    unfold Entry.position
    by_cases h1 : i = s.mark <;> by_cases h2 : s.offset < j <;> simp [h1, h2]
  have hpos2 : (j + 1 + if i == s.mark && s.offset < j + 1 then 1 else 0) = s.position i (j + 1) := by
    unfold Entry.position
    by_cases h1 : i = s.mark <;> by_cases h2 : s.offset < j + 1 <;> simp [h1, h2]
  simp only [Function.comp_def, hpref, hpos1, hpos2, DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawSite_eq,
    Entry.soo, Entry.owner, Entry.shell]

private theorem singleEarBorder_eq (s : Entry) :
    (let k := s.word.length
     let pref := Lower.NativeKernel.rawPrefixSums s.word
     let wa := s.word.toArray
     let runAt (i : Nat) := pref.getD i s.word.sum
     let own (n : Nat) := Lower.NativeKernel.rawSite (16 + n % 16)
     let sh (i : Nat) := Lower.NativeKernel.rawSite (32 + i)
     (List.range k).map fun i =>
       let endSum := runAt i + wa.getD i 0
       (sh i, own endSum, sh ((i + 1) % k))) =
      s.border.map (fun f => (f.a, f.b, f.c)) := by
  unfold Entry.border
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hlt : i < s.word.length := List.mem_range.mp hi
  have hsum : (Lower.NativeKernel.rawPrefixSums s.word).getD i s.word.sum + s.word.toArray.getD i 0 =
      (s.word.take (i + 1)).sum := by
    rw [DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawPrefixSums_getD, toArray_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Option.getD_some,
      List.take_succ_eq_append_getElem hlt, List.sum_append, List.sum_singleton]
  simp only [Function.comp_def, hsum, DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawSite_eq, Entry.sso, Entry.endOwner,
    Entry.owner, Entry.shell]

private theorem singleEarExtraMatch_eq (s : Entry) (keptRaw bandRaw : List Lower.NativeKernel.RawArc)
    (formsRaw : List (Site × Site × Site)) (ear : WideCore.Payment.Triple)
    (hkept : keptRaw.map fromRawArc = Entry.kept s)
    (hband : bandRaw.map fromRawArc = Entry.band s)
    (hforms : formsRaw = (s.listing ++ [ear]).map (fun f => (f.a, f.b, f.c)))
    (hear : ear = s.ear)
    (q : Lower.NativeKernel.RawCharge) :
    (match q with
      | .face a b c _ _ _ _ => formsRaw.contains (a, b, c)
      | .upperArea arcs _ cn cd =>
        (arcs == keptRaw &&
          Lower.NativeKernel.rawRatEq cn cd (37 * 129903810568 - 27000000000) 100000000000) ||
        (arcs == bandRaw &&
          Lower.NativeKernel.rawRatEq cn cd (22 * 129903810568) 100000000000)
      | _ => false) =
      s.extra (fromRawCharge q) := by
  cases q with
  | face a b c _ _ _ _ =>
    rw [Bool.eq_iff_iff]
    unfold Entry.extra fromRawCharge DiskCovering.N28.Lower.B16.LowDegree.WeakNine.shape
    simp only [Option.any_some, Entry.forms, hforms, Bool.or_eq_true,
      List.contains_iff_mem, List.mem_map, Prod.mk.injEq, DiskCovering.N28.Lower.B16.LowDegree.WeakNine.Shape.face.injEq,
      beq_iff_eq, reduceCtorEq, or_false, hear]
  | upperArea arcs _ cn cd =>
    rw [Bool.eq_iff_iff]
    unfold Entry.extra fromRawCharge DiskCovering.N28.Lower.B16.LowDegree.WeakNine.shape
    simp only [Option.any_some, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawArcs_beq_iff, hkept, hband,
      DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawRatEq_iff _ _ _ _ (by decide : 0 < 100000000000),
      beq_iff_eq, DiskCovering.N28.Lower.B16.LowDegree.WeakNine.Shape.area.injEq]
    have hnotin : DiskCovering.N28.Lower.B16.LowDegree.WeakNine.Shape.area (arcs.map fromRawArc) ((cn : ℚ) / cd) ∉ s.forms := by
      simp [Entry.forms]
    have hnotinb : s.forms.contains (DiskCovering.N28.Lower.B16.LowDegree.WeakNine.Shape.area (arcs.map fromRawArc) ((cn : ℚ) / cd)) = false := by
      simpa [List.contains_iff_mem] using hnotin
    rw [hnotinb]
    have h1 : (((37 * 129903810568 - 27000000000 : Int) : ℚ) / (100000000000 : Nat)) =
        37 * DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap - 27 / 100 := by
      unfold DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap; push_cast; ring
    have h2 : (((22 * 129903810568 : Int) : ℚ) / (100000000000 : Nat)) =
        22 * DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap := by
      unfold DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap; push_cast; ring
    rw [h1, h2]
    simp only [Bool.false_eq_true, false_or]
  | equalPair _ _ _ _ _ _ | diagonal _ _ | winding _ _ =>
    unfold Entry.extra fromRawCharge DiskCovering.N28.Lower.B16.LowDegree.WeakNine.shape
    simp [Entry.forms]
  | _ => rfl

private theorem checkRawSingleEarEntry_eq (s : Entry) (r : Lower.NativeKernel.RawPriceRow) :
    Lower.NativeKernel.checkRawSingleEarEntry (Lower.NativeKernel.rawCycle 0 16)
      (Lower.NativeKernel.rawCycle 16 16) s.word s.mark s.offset r =
      s.accepts (fromRawPriceRow r) := by
  unfold Lower.NativeKernel.checkRawSingleEarEntry Lower.NativeKernel.rawSingleEarKey
    Entry.accepts Entry.key
  dsimp only
  have hrk : (fromRawPriceRow r).key = r.key := rfl
  have hfirst : (Lower.NativeKernel.rawPrefixSums s.word).getD s.mark s.word.sum + s.offset = s.first := by
    rw [DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawPrefixSums_getD]; rfl
  have htip : (s.first + 1) % 16 = s.tip := rfl
  simp only [hrk, hfirst, htip]
  rw [rawAscii_eq]
  by_cases hkey : r.key = DiskCovering.N28.Lower.Energy.Area.BandWords.ascii ("ring:" ++ String.join (s.word.map toString) ++ "e" ++ toString s.tip)
  · simp only [hkey, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
    have hlist := singleEarForms_eq s
    have hbord := singleEarBorder_eq s
    dsimp only at hlist hbord
    have hear : (Lower.NativeKernel.rawSite (16 + s.first % 16),
        Lower.NativeKernel.rawSite (16 + s.tip),
        Lower.NativeKernel.rawSite (16 + (s.first + 2) % 16)) = (s.ear.a, s.ear.b, s.ear.c) := by
      dsimp only [Entry.tip]
      simp [DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawSite_eq, Entry.ear, Entry.owner]
    have hkeptRaw : (Lower.NativeKernel.rawPolygon (((List.range 16).filter (fun j => j != s.tip)).map
        fun n => Lower.NativeKernel.rawSite (16 + n % 16))).map fromRawArc = s.kept := by
      rw [rawPolygon_eq]
      congr 1
    have hbandRaw : (Lower.NativeKernel.rawPolygon (((List.range 16).filter (fun j => j != s.tip)).map
          fun n => Lower.NativeKernel.rawSite (16 + n % 16)) ++
        ((List.range s.word.length).flatMap fun i =>
          (List.range (s.word.toArray.getD i 0 - (if i == s.mark then 1 else 0))).map fun j =>
            (Lower.NativeKernel.rawSite (16 + ((Lower.NativeKernel.rawPrefixSums s.word).getD i s.word.sum +
              (j + if i == s.mark && s.offset < j then 1 else 0)) % 16),
             Lower.NativeKernel.rawSite (16 + ((Lower.NativeKernel.rawPrefixSums s.word).getD i s.word.sum +
              (j + 1 + if i == s.mark && s.offset < j + 1 then 1 else 0)) % 16),
             Lower.NativeKernel.rawSite (32 + i))).flatMap
          fun f => Lower.NativeKernel.rawMinus f.1 f.2.1 f.2.2).map fromRawArc = s.band := by
      rw [List.map_append, hkeptRaw, List.map_flatMap, hlist, List.flatMap_map]
      rfl
    have hgeom : (Lower.NativeKernel.portBalanceAgreesRaw
          (Lower.NativeKernel.rawPolygon (((List.range 16).filter (fun j => j != s.tip)).map
              fun n => Lower.NativeKernel.rawSite (16 + n % 16)) ++
            Lower.NativeKernel.rawTrace
              (Lower.NativeKernel.rawSite (16 + s.first % 16))
              (Lower.NativeKernel.rawSite (16 + s.tip))
              (Lower.NativeKernel.rawSite (16 + (s.first + 2) % 16)))
          (Lower.NativeKernel.rawCycle 16 16) &&
        Lower.NativeKernel.portBalanceAgreesRaw
          (Lower.NativeKernel.rawPolygon (((List.range 16).filter (fun j => j != s.tip)).map
              fun n => Lower.NativeKernel.rawSite (16 + n % 16)) ++
            ((List.range s.word.length).flatMap fun i =>
              (List.range (s.word.toArray.getD i 0 - (if i == s.mark then 1 else 0))).map fun j =>
                (Lower.NativeKernel.rawSite (16 + ((Lower.NativeKernel.rawPrefixSums s.word).getD i s.word.sum +
                  (j + if i == s.mark && s.offset < j then 1 else 0)) % 16),
                 Lower.NativeKernel.rawSite (16 + ((Lower.NativeKernel.rawPrefixSums s.word).getD i s.word.sum +
                  (j + 1 + if i == s.mark && s.offset < j + 1 then 1 else 0)) % 16),
                 Lower.NativeKernel.rawSite (32 + i))).flatMap
              fun f => Lower.NativeKernel.rawMinus f.1 f.2.1 f.2.2)
          (Lower.NativeKernel.rawCycle 32 s.word.length ++
            ((List.range s.word.length).map fun i =>
              (Lower.NativeKernel.rawSite (32 + i),
               Lower.NativeKernel.rawSite (16 + ((Lower.NativeKernel.rawPrefixSums s.word).getD i s.word.sum +
                s.word.toArray.getD i 0) % 16),
               Lower.NativeKernel.rawSite (32 + (i + 1) % s.word.length))).flatMap
              fun f => Lower.NativeKernel.rawTrace f.1 f.2.1 f.2.2)) = s.geometry := by
      rw [DiskCovering.N28.Lower.B16.LowDegree.PortBalance.agrees_eq_raw, DiskCovering.N28.Lower.B16.LowDegree.PortBalance.agrees_eq_raw, List.map_append, hkeptRaw,
        DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawCycle_eq, hbandRaw, List.map_append, DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawCycle_eq,
        List.map_flatMap, hbord, List.flatMap_map]
      have htr1 : (Lower.NativeKernel.rawTrace
          (Lower.NativeKernel.rawSite (16 + s.first % 16))
          (Lower.NativeKernel.rawSite (16 + s.tip))
          (Lower.NativeKernel.rawSite (16 + (s.first + 2) % 16))).map fromRawArc = Entry.trace s.ear := by
        dsimp only [Entry.tip]
        simp [Lower.NativeKernel.rawTrace, Entry.trace, WideCore.Payment.trace, Entry.ear,
          Entry.owner, DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawSite_eq, fromRawArc]
      rw [htr1]
      rfl
    have hgeom' : (Lower.NativeKernel.portBalanceAgreesRaw
          (Lower.NativeKernel.rawPolygon (((List.range 16).filter (fun j => j != s.tip)).map
              fun n => Lower.NativeKernel.rawSite (16 + n % 16)) ++
            Lower.NativeKernel.rawTrace
              (Lower.NativeKernel.rawSite (16 + s.first % 16))
              (Lower.NativeKernel.rawSite (16 + s.tip))
              (Lower.NativeKernel.rawSite (16 + (s.first + 2) % 16)))
          (Lower.NativeKernel.rawCycle 16 16) &&
        Lower.NativeKernel.portBalanceAgreesRaw
          (Lower.NativeKernel.rawPolygon (((List.range 16).filter (fun j => j != s.tip)).map
              fun n => Lower.NativeKernel.rawSite (16 + n % 16)) ++
            ((List.range s.word.length).flatMap fun i =>
              (List.range (s.word.toArray.getD i 0 - (if i == s.mark then 1 else 0))).map fun j =>
                (Lower.NativeKernel.rawSite (16 + ((Lower.NativeKernel.rawPrefixSums s.word).getD i s.word.sum +
                  (j + if i == s.mark && s.offset < j then 1 else 0)) % 16),
                 Lower.NativeKernel.rawSite (16 + ((Lower.NativeKernel.rawPrefixSums s.word).getD i s.word.sum +
                  (j + 1 + if i == s.mark && s.offset < j + 1 then 1 else 0)) % 16),
                 Lower.NativeKernel.rawSite (32 + i))).flatMap
              fun f => Lower.NativeKernel.rawMinus f.1 f.2.1 f.2.2)
          (Lower.NativeKernel.rawCycle 32 s.word.length ++
            ((List.range s.word.length).map fun i =>
              (Lower.NativeKernel.rawSite (32 + i),
               Lower.NativeKernel.rawSite (16 + ((Lower.NativeKernel.rawPrefixSums s.word).getD i s.word.sum +
                s.word.toArray.getD i 0) % 16),
               Lower.NativeKernel.rawSite (32 + (i + 1) % s.word.length))).flatMap
              fun f => Lower.NativeKernel.rawTrace f.1 f.2.1 f.2.2)) = s.geometry := hgeom
    by_cases hg : s.geometry = true
    · simp only [hgeom', hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      change _ = (r.charges.map fromRawCharge).all (fun q => s.basic q || s.extra q)
      rw [List.all_map]
      apply all_congr
      intro q _
      dsimp only [Function.comp_def]
      rw [DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawTangentAccepts_eq s.word q, DiskCovering.N28.Lower.B16.LowDegree.MarkedRing.rawWeakAccepts_eq s.word q]
      have hforms : ((List.range s.word.length).flatMap fun i =>
            (List.range (s.word.toArray.getD i 0 - (if i == s.mark then 1 else 0))).map fun j =>
              (Lower.NativeKernel.rawSite (16 + ((Lower.NativeKernel.rawPrefixSums s.word).getD i s.word.sum +
                (j + if i == s.mark && s.offset < j then 1 else 0)) % 16),
               Lower.NativeKernel.rawSite (16 + ((Lower.NativeKernel.rawPrefixSums s.word).getD i s.word.sum +
                (j + 1 + if i == s.mark && s.offset < j + 1 then 1 else 0)) % 16),
               Lower.NativeKernel.rawSite (32 + i))) ++
          [(Lower.NativeKernel.rawSite (16 + s.first % 16),
            Lower.NativeKernel.rawSite (16 + s.tip),
            Lower.NativeKernel.rawSite (16 + (s.first + 2) % 16))] =
          (s.listing ++ [s.ear]).map (fun f => (f.a, f.b, f.c)) := by
        rw [hlist, hear, List.map_append, List.map_singleton]
      have hex := singleEarExtraMatch_eq s _ _ _ s.ear hkeptRaw hbandRaw hforms rfl q
      unfold Entry.basic
      congr 1
    · simp only [hgeom', Bool.eq_false_iff.mpr hg, Bool.not_false, ↓reduceIte, Bool.false_and]
  · simp only [bne_iff_ne.mpr hkey, ↓reduceIte, beq_eq_false_iff_ne.mpr hkey, Bool.false_and]

@[no_expose] def Bundle.testedCached (b : Bundle) : Bool :=
  (DiskCovering.N28.Lower.B16.LowDegree.PaidRings.getBlock b.size b.index).any fun block =>
    match Lower.NativeKernel.checkSingleEarBundlePayload block.2.code.size block.2.code.encoded
        (b.details.map fun d => (d.entry.word, d.entry.mark, d.entry.offset, d.row)) with
    | some res => res
    | none =>
      let rows := block.2.rows.toArray
      b.details.all (fun d => rows[d.row]?.any d.entry.accepts)

@[csimp] theorem Bundle.tested_eq_cached : Bundle.tested = Bundle.testedCached := by
  funext b
  unfold Bundle.tested Bundle.testedCached
  rw [DiskCovering.N28.Lower.B16.LowDegree.PaidRings.getBlock_eq]
  congr 1
  funext block
  cases hchk : Lower.NativeKernel.checkSingleEarBundlePayload block.2.code.size block.2.code.encoded
      (b.details.map fun d => (d.entry.word, d.entry.mark, d.entry.offset, d.row)) with
  | none => rfl
  | some res =>
    dsimp only
    unfold Lower.NativeKernel.checkSingleEarBundlePayload at hchk
    cases hv : Lower.NativeKernel.decodeCompact block.2.code.size block.2.code.encoded with
    | none => simp [hv] at hchk
    | some values =>
      rw [hv] at hchk
      dsimp only [bind, Option.bind] at hchk
      by_cases hneg : values.getD 0 0 = -1
      · have hnegb : (values.getD 0 0 != -1) = false := by simp [hneg]
        rw [hnegb] at hchk
        rw [ite_eq_right (by simp)] at hchk
        cases hrows : Lower.NativeKernel.decodeRawPriceRows values with
        | none => simp [hrows] at hchk
        | some rawRows =>
          rw [hrows] at hchk
          simp only [Option.some.injEq] at hchk
          subst res
          obtain ⟨rs0, hrs0⟩ := Option.isSome_iff_exists.mp block.2.valid
          have hbrow : block.2.rows = rs0 := by rw [block.2.rows_eq, hrs0]; rfl
          have hdec : DiskCovering.N28.Lower.Energy.Area.Network.decode block.2.code = some block.2.rows := hbrow ▸ hrs0
          obtain ⟨rawRows', hraw', hmap⟩ := DiskCovering.N28.Lower.Energy.Area.Network.decode_raw_of_decoded hdec hv hneg
          rw [hrows] at hraw'
          cases hraw'
          rw [List.all_map, hmap]
          apply all_congr
          intro d _
          dsimp only [Function.comp_def]
          have hget : ((rawRows.map fromRawPriceRow).toArray)[d.row]? =
              (rawRows.toArray[d.row]?).map fromRawPriceRow := by
            rw [← Array.getElem?_toList, ← Array.getElem?_toList, List.toList_toArray,
              List.toList_toArray, List.getElem?_map]
          rw [hget]
          cases rawRows.toArray[d.row]? with
          | none => rfl
          | some r => exact (checkRawSingleEarEntry_eq d.entry r).symm
      · have hne : (values.getD 0 0 != -1) = true := bne_iff_ne.mpr hneg
        rw [hne] at hchk
        simp at hchk

def placements (w : List Nat) :=
  (List.range w.length).flatMap fun i=>(List.range (w.getD i 0-1)).map fun j=>(⟨w,i,j⟩:Entry)

def exception (e : Entry) := e.word==[1,2,1,2,1,2,1,2,2,2] && e.tip==13
def available := (([9,10,11]:List Nat).flatMap fun k=>(DiskCovering.N28.Lower.B16.LowDegree.RingResidual.banks k).flatMap placements).filter
  (fun x=> !exception x)
def order (a b : Entry) :=
  let word := a.word.compareLex compare b.word
  let placement := (compare a.mark b.mark).then (compare a.offset b.offset)
  word.then placement != Ordering.gt

noncomputable section
open Geometry.Rod.TwoLayerBoundaryCount (interiorSites mem_interiorSites)
open scoped Classical
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : DiskCovering.N28.Lower.Classification.OuterEar.Reading A Q E)
variable {k : Nat} {rev : Bool} (S : Reading k A.rim.size rev) (O : Reading 16 C.count rev) (H : DiskCovering.N28.Lower.Classification.OuterEar.ClippedAnnulus.Faces T S O)

theorem chosen_mem : chosen T S∈placements (raw T S) := by
  let t:=S.map.symm T.cut.1
  have hcut : S.map t=T.cut.1:=S.map.apply_symm_apply _
  have hread : (raw T S).getD t.val 0=A.advance T.cut.1+1:=by
    simp [raw,List.getD_eq_getElem?_getD,t.isLt,hcut,DiskCovering.N28.Lower.Classification.OuterEar.Reading.advances]
  apply List.mem_flatMap.mpr
  refine ⟨t.val,List.mem_range.mpr (by simpa only [raw,List.length_ofFn] using t.isLt),List.mem_map.mpr ⟨cutOffset T rev,?_,rfl⟩⟩
  rw [List.mem_range,hread,Nat.add_sub_cancel]
  cases rev
  · exact T.cut.2.isLt
  · exact T.cut.2.rev.isLt

theorem eligible (sz : k=9 ∨ k=10 ∨ k=11) (hw : raw T S∈DiskCovering.N28.Lower.B16.LowDegree.RingResidual.banks k)
    (h : exception (chosen T S)=false) : chosen T S∈available := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨k,?_,List.mem_flatMap.mpr ⟨raw T S,hw,chosen_mem T S⟩⟩,by simp [h]⟩
  rcases sz with rfl|rfl|rfl <;> simp

include H in
theorem Bundle.excludes {b : Bundle} (good : b.tested=true) (dt : Detail) (listed : dt∈b.details)
    (entry : dt.entry=chosen T S) (h16 : C.count=16) (hk : k≤11)
    (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius) {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hd : (neighbors d z).card=4 ∨ (neighbors d z).card=5) : False := by
  obtain ⟨blk,_,rows⟩:=(Option.any_eq_true _ _).mp good
  obtain ⟨r,hr,paid⟩:=(Option.any_eq_true _ _).mp (List.all_eq_true.mp rows dt listed)
  have mem : r∈blk.2.rows:=List.mem_of_getElem? (by simpa using hr)
  rw [entry] at paid
  exact DiskCovering.N28.Lower.Energy.Area.Network.excludes r (blk.2.checked_rows r mem) _ (physical T S O H h16 hk (fun _=>(0,0)) hn hu hz hd paid)

end
end DiskCovering.N28.Lower.B16.LowDegree.SingleEar
