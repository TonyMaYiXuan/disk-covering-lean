module

public import DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapMarket
meta import DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapMarket

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFast
open Rings.RingMesh DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapMarket DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows
open Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.BareCollar DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree

structure PreLocal (k : Nat) [NeZero k] where
  letters : List Nat
  code : Code k
  widths : Array Nat
  sym : Bool
  wordPass : Bool
  tipIds : List Nat
  endings : List Nat

structure FastLocal (k : Nat) [NeZero k] where
  code : Code k
  widths : Array Nat
  sym : Bool
  tips : List Nat
  endings : List Nat

def prePrepare {k : Nat} [NeZero k] (prices : Prices) (ds : List Nat) : PreLocal k :=
  let w := digits (k:=k) ds
  let request (rs : Array Price) (key : Index) := (key.getD ds []).filter fun i =>
    rs[i]?.any (fun r => DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.fits w r)
  let widths := Array.ofFn (fun i : Fin k => widthAt w i + 1)
  ⟨ds, w, widths, twoWays w, !(request prices.short prices.direct).isEmpty, request prices.tips prices.atTip, prices.endRows.getD ds []⟩

def instFast {k : Nat} [NeZero k] (prices : Prices) (b h : ℚ) (p : PreLocal k) : FastLocal k :=
  let tips := p.tipIds.filterMap fun i => do
    let r ← prices.tips[i]?
    if 0<r.tip ∧ (r.baseTax:ℚ)/r.taxUnit≤b ∧ (r.collarTax:ℚ)/r.taxUnit≤h then return r.tip-1 else none
  ⟨p.code, p.widths, p.sym, tips, p.endings⟩

def preDom10Active : List (PreLocal 10) := ((domain 10).map (prePrepare ten)).filter (fun p => !p.wordPass)
def preDom11Active : List (PreLocal 11) := ((domain 11).map (prePrepare eleven)).filter (fun p => !p.wordPass)

structure RotData (k : Nat) [NeZero k] where
  motion : Motion k
  invArr : Array Nat

def mkRot {k : Nat} [NeZero k] (s : Motion k) : RotData k :=
  ⟨s, Array.ofFn (fun i : Fin k => (s.rimEquiv.symm i).val)⟩

def rots10 : List (RotData 10) := (Unmarked.ZeroMarket.rotations 10).map mkRot
def rots11 : List (RotData 11) := (Unmarked.ZeroMarket.rotations 11).map mkRot

def degTable (fs : Cells) : Array Nat :=
  Array.ofFn (fun i : Fin 13 => DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.localDeg fs i)

def linkEdges (fs : Cells) : List (Fin 13 × Fin 13) :=
  (List.finRange 13).flatMap fun i =>
    (List.finRange 13).filterMap fun j =>
      if DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.link fs i j then some (i, j) else none

def feasibleFast {k : Nat} [NeZero k] (deg : Array Nat) (edges : List (Fin 13 × Fin 13))
    (invArr : Array Nat) (widths : Array Nat) : Bool :=
  let d : Array Nat := Array.ofFn (fun i : Fin 13 =>
    deg.getD i.val 0 + if i.val < k then widths.getD (invArr.getD i.val 0) 0 else 0)
  d.all (fun v => decide (4 ≤ v)) &&
  d.any (fun v => decide (v ≤ 5)) &&
  edges.all (fun p => !(decide (d.getD p.1.val 0 = 4) && decide (d.getD p.2.val 0 = 4)))

private theorem degAt_eq {k : Nat} [NeZero k] (fs : Cells) (s : Motion k) (w : Code k) (i : Fin 13) :
    (degTable fs).getD i.val 0 + (if i.val < k then (Array.ofFn (fun j : Fin k => widthAt w j + 1)).getD ((Array.ofFn (fun j : Fin k => (s.rimEquiv.symm j).val)).getD i.val 0) 0 else 0) =
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.atName fs s w i := by
  unfold degTable DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.atName
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
  congr 1
  by_cases h : i.val < k
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    have hinv : (Array.ofFn (fun j : Fin k => (s.rimEquiv.symm j).val)).getD i.val 0 = (s.rimEquiv.symm ⟨i.val, h⟩).val := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left h, Option.getD_some]
    rw [hinv, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left (s.rimEquiv.symm ⟨i.val, h⟩).isLt, Option.getD_some]
  · simp only [h, ↓reduceIte, ↓reduceDIte]

theorem feasibleFast_eq {k : Nat} [NeZero k] (fs : Cells) (s : Motion k) (w : Code k) :
    feasibleFast (k:=k) (degTable fs) (linkEdges fs)
      (Array.ofFn (fun i : Fin k => (s.rimEquiv.symm i).val))
      (Array.ofFn (fun i : Fin k => widthAt w i + 1)) =
    decide (DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.feasible fs s w) := by
  set d : Array Nat := Array.ofFn (fun i : Fin 13 =>
    (degTable fs).getD i.val 0 +
      if i.val < k then (Array.ofFn (fun j : Fin k => widthAt w j + 1)).getD
        ((Array.ofFn (fun j : Fin k => (s.rimEquiv.symm j).val)).getD i.val 0) 0 else 0)
  have hd : ∀ i : Fin 13, d.getD i.val 0 = DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.atName fs s w i := fun i => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
    exact degAt_eq fs s w i
  have hd_elem : ∀ (i : Nat) (hi : i < d.size), d[i]'hi = DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.atName fs s w ⟨i, by simpa [d] using hi⟩ := fun i hi => by
    have hlt : i < 13 := by simpa [d] using hi
    have hget : d.getD i 0 = d[i]'hi := by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    rw [← hget]
    exact hd ⟨i, hlt⟩
  have hmem_edges : ∀ p : Fin 13 × Fin 13, p ∈ linkEdges fs ↔ DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.link fs p.1 p.2 = true := fun ⟨i, j⟩ => by
    unfold linkEdges
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨i', j', hl, rfl, rfl⟩; exact hl
    · intro hl; exact ⟨i, j, hl, rfl, rfl⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  unfold feasibleFast DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.feasible
  change ((d.all (fun v => decide (4 ≤ v)) && d.any (fun v => decide (v ≤ 5))) &&
    (linkEdges fs).all (fun p => !(decide (d.getD p.1.val 0 = 4) && decide (d.getD p.2.val 0 = 4)))) = true ↔ _
  simp only [Bool.and_eq_true, Array.all_eq_true, Array.any_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨h1, ⟨idx, hidx, h2⟩⟩, h3⟩
    refine ⟨fun i => ?_, ⟨⟨idx, by simpa [d] using hidx⟩, ?_⟩, fun i j hl h4 => ?_⟩
    · have hi : i.val < d.size := by simp [d]
      have hv := h1 i.val hi
      simpa [hd_elem i.val hi] using hv
    · simpa [hd_elem idx hidx] using h2
    · have hp := h3 (i, j) ((hmem_edges (i, j)).mpr hl)
      rw [hd i, hd j] at hp
      rcases hp with hni | hnj
      · exact hni h4.1
      · exact hnj h4.2
  · rintro ⟨h1, ⟨i0, h2⟩, h3⟩
    refine ⟨⟨fun idx hidx => ?_, ⟨i0.val, by simp [d], ?_⟩⟩, fun p hp => ?_⟩
    · rw [hd_elem idx hidx]; exact h1 ⟨idx, by simpa [d] using hidx⟩
    · rw [hd_elem i0.val (by simp [d])]; exact h2
    · rw [hd p.1, hd p.2]
      have hl := (hmem_edges p).mp hp
      by_cases h4 : DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.atName fs s w p.1 = 4
      · exact Or.inr fun h4' => h3 p.1 p.2 hl ⟨h4, h4'⟩
      · exact Or.inl h4

def tipMask {k : Nat} [NeZero k] (fs : Cells) (s : Motion k) : Array Bool :=
  Array.ofFn (fun j : Fin k => decide (shellCell s j.val ∈ fs))

private theorem tipMask_eq {k : Nat} [NeZero k] (fs : Cells) (s : Motion k) (j : Nat) :
    (if j < k then (tipMask fs s).getD j false else false) = (tipPositions fs s).contains j := by
  by_cases hj : j < k
  · simp only [hj, ↓reduceIte]
    unfold tipMask
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hj, Option.getD_some]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.contains_eq_mem, tipPositions, List.mem_filterMap, List.mem_finRange, true_and,
      Option.ite_none_right_eq_some, Option.some.injEq]
    constructor
    · intro h; exact ⟨⟨j, hj⟩, h, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  · simp only [hj, ↓reduceIte]
    symm
    rw [Bool.eq_false_iff]
    intro hc
    simp only [List.contains_eq_mem, decide_eq_true_eq, tipPositions, List.mem_filterMap] at hc
    rcases hc with ⟨x, _, hx⟩
    split at hx
    · cases hx; exact hj x.isLt
    · cases hx

def checkFrameFast {k : Nat} [NeZero k] (prices : Prices) (fs : Cells) (deg : Array Nat) (edges : List (Fin 13 × Fin 13))
    (b h : ℚ) (cs : List (FastLocal k)) (rd : RotData k) : Bool :=
  let s := rd.motion
  let tMask := tipMask fs s
  let rMask := tipMask fs (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s)
  let rem := cs.filter fun c =>
    !(c.tips.any (fun j => (if j < k then tMask.getD j false else false) ||
        (c.sym && (if j < k then rMask.getD j false else false))) ||
      (!feasibleFast (k:=k) deg edges rd.invArr c.widths))
  if rem.isEmpty then true
  else
    let ts := DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFrames.faces fs s (DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFrames.best fs s)
    rem.all fun c => c.endings.any (fun i => prices.full[i]?.any (fun r =>
      DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.fits c.code r &&
      decide (r.tip=0 ∧ (r.baseTax:ℚ)/r.taxUnit≤b ∧ (r.collarTax:ℚ)/r.taxUnit≤h) &&
      (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.geometry (k:=k) r &&
       DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph.valid k r ts)))

theorem checkFrameFast_eq {k : Nat} [NeZero k] (prices : Prices) (fs : Cells) (b h : ℚ) (ds : List (List Nat)) (s : Motion k) :
    checkFrameFast (k:=k) prices fs (degTable fs) (linkEdges fs) b h
      (((ds.map (prePrepare (k:=k) prices)).filter (fun p => !p.wordPass)).map (instFast (k:=k) prices b h))
      (mkRot s) =
    checkFrame (k:=k) prices fs b h (ds.map (prepare (k:=k) prices b h)) s := by
  unfold checkFrameFast checkFrame mkRot
  dsimp only
  set tips := tipPositions fs s
  set rev := tipPositions fs (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s)
  set ts := DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFrames.faces fs s (DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFrames.best fs s)
  set tail : Code k → List Nat → Bool := fun code endings =>
    endings.any (fun i => prices.full[i]?.any (fun r =>
      DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.fits code r &&
      decide (r.tip=0 ∧ (r.baseTax:ℚ)/r.taxUnit≤b ∧ (r.collarTax:ℚ)/r.taxUnit≤h) &&
      (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.geometry (k:=k) r &&
       DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph.valid k r ts)))
  set pred : FastLocal k → Bool := fun c =>
    c.tips.any (fun j => (if j < k then (tipMask fs s).getD j false else false) ||
      (c.sym && (if j < k then (tipMask fs (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s)).getD j false else false))) ||
    (!feasibleFast (k:=k) (degTable fs) (linkEdges fs) (Array.ofFn (fun i : Fin k => (s.rimEquiv.symm i).val)) c.widths)
  set cs := ((ds.map (prePrepare (k:=k) prices)).filter (fun p => !p.wordPass)).map (instFast (k:=k) prices b h)
  have hstep : ∀ d : List Nat,
      let p := prePrepare (k:=k) prices d
      let loc := prepare (k:=k) prices b h d
      let fc := instFast (k:=k) prices b h p
      p.wordPass = loc.wordPass ∧
      (pred fc || tail fc.code fc.endings) =
        (loc.tips.any (fun j => tips.contains j || (twoWays loc.code && rev.contains j)) ||
         (!decide (DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.feasible fs s loc.code)) ||
         tail loc.code loc.endings) := fun d => by
    refine ⟨rfl, ?_⟩
    have htm : ∀ j, (if j < k then (tipMask fs s).getD j false else false) = tips.contains j := tipMask_eq fs s
    have hrm : ∀ j, (if j < k then (tipMask fs (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s)).getD j false else false) = rev.contains j :=
      tipMask_eq fs (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s)
    have htips : (instFast (k:=k) prices b h (prePrepare (k:=k) prices d)).tips = (prepare (k:=k) prices b h d).tips := rfl
    have hsym : (instFast (k:=k) prices b h (prePrepare (k:=k) prices d)).sym = twoWays (prepare (k:=k) prices b h d).code := rfl
    have hcode : (instFast (k:=k) prices b h (prePrepare (k:=k) prices d)).code = (prepare (k:=k) prices b h d).code := rfl
    have hend : (instFast (k:=k) prices b h (prePrepare (k:=k) prices d)).endings = (prepare (k:=k) prices b h d).endings := rfl
    have hfn : (fun j => (if j < k then (tipMask fs s).getD j false else false) ||
        ((instFast (k:=k) prices b h (prePrepare (k:=k) prices d)).sym &&
          (if j < k then (tipMask fs (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s)).getD j false else false))) =
        (fun j => tips.contains j || (twoWays (prepare (k:=k) prices b h d).code && rev.contains j)) := by
      funext j; rw [htm j, hrm j, hsym]
    have hfeas : feasibleFast (k:=k) (degTable fs) (linkEdges fs) (Array.ofFn (fun i : Fin k => (s.rimEquiv.symm i).val))
        (instFast (k:=k) prices b h (prePrepare (k:=k) prices d)).widths =
        decide (DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.feasible fs s (prepare (k:=k) prices b h d).code) :=
      feasibleFast_eq fs s (digits (k:=k) d)
    dsimp only [pred]
    rw [hfn, htips, hfeas, hcode, hend]
  have hrem_eq : (if (cs.filter (fun c => !pred c)).isEmpty then true
      else (cs.filter (fun c => !pred c)).all (fun c => tail c.code c.endings)) =
      cs.all (fun c => pred c || tail c.code c.endings) := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hok
      apply List.all_eq_true.mpr
      intro c hc
      cases hp : pred c with
      | true => simp
      | false =>
        have hmem : c ∈ cs.filter (fun c => !pred c) := List.mem_filter.mpr ⟨hc, by rw [hp]; rfl⟩
        have hne : (cs.filter (fun c => !pred c)).isEmpty = false := by
          cases hfil : cs.filter (fun c => !pred c) with
          | nil => simp [hfil] at hmem
          | cons _ _ => rfl
        rw [hne] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        exact Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mp hok c hmem))
    · intro hok
      have hall := List.all_eq_true.mp hok
      cases hne : (cs.filter (fun c => !pred c)).isEmpty with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply List.all_eq_true.mpr
        intro c hcm
        obtain ⟨hc, hnp⟩ := List.mem_filter.mp hcm
        have hp : pred c = false := by revert hnp; cases pred c <;> simp
        have hct := hall c hc
        rw [hp, Bool.false_or] at hct
        exact hct
  change (if (cs.filter (fun c => !pred c)).isEmpty then true
      else (cs.filter (fun c => !pred c)).all (fun c => tail c.code c.endings)) = _
  rw [hrem_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [cs, List.all_eq_true, List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro hok _ ⟨d, hd, rfl⟩
    unfold checks
    have ⟨hwp, hrest⟩ := hstep d
    cases hpass : (prepare (k:=k) prices b h d).wordPass with
    | true => simp
    | false =>
      have hp : (prePrepare (k:=k) prices d).wordPass = false := hwp.trans hpass
      have hcf := hok (instFast (k:=k) prices b h (prePrepare (k:=k) prices d))
        ⟨prePrepare (k:=k) prices d, ⟨⟨d, hd, rfl⟩, hp⟩, rfl⟩
      rw [hrest] at hcf
      simpa only [Bool.false_or, Bool.or_assoc, tail] using hcf
  · rintro hok _ ⟨p, ⟨⟨d, hd, rfl⟩, hp⟩, rfl⟩
    have hloc := hok (prepare (k:=k) prices b h d) ⟨d, hd, rfl⟩
    unfold checks at hloc
    have ⟨hwp, hrest⟩ := hstep d
    have hpass : (prepare (k:=k) prices b h d).wordPass = false := hwp.symm.trans hp
    rw [hpass, Bool.false_or] at hloc
    rw [hrest]
    simpa only [Bool.or_assoc, tail] using hloc

def checkFast {k : Nat} [NeZero k] (prices : Prices) (preDomActive : List (PreLocal k)) (rots : List (RotData k)) (fs : Cells) : Bool :=
  let rank := find k fs
  let b := debit (bare rank).val
  let h := joint rank
  if fs.card ≠ 24-k then false else
    if (shellCaps k fs).Nonempty ∧ licit k fs ∧ h < 277/100 then
      let ws := preDomActive.map (instFast prices b h)
      let deg := degTable fs
      let edges := linkEdges fs
      rots.all (checkFrameFast prices fs deg edges b h ws)
    else true

theorem checkFast_eq {k : Nat} [NeZero k] (prices : Prices) (fs : Cells) :
    checkFast (k:=k) prices (((domain k).map (prePrepare (k:=k) prices)).filter (fun p => !p.wordPass))
      ((Unmarked.ZeroMarket.rotations k).map mkRot) fs =
    MarkedCapMarket.check (k:=k) prices fs := by
  unfold checkFast MarkedCapMarket.check
  set rank := find k fs
  set b := debit (bare rank).val
  set h := joint rank
  have hrots : ((Unmarked.ZeroMarket.rotations k).map mkRot).all
      (checkFrameFast prices fs (degTable fs) (linkEdges fs) b h
        ((((domain k).map (prePrepare (k:=k) prices)).filter (fun p => !p.wordPass)).map (instFast (k:=k) prices b h))) =
      (Unmarked.ZeroMarket.rotations k).all (checkFrame prices fs b h ((domain k).map (prepare (k:=k) prices b h))) := by
    rw [List.all_map]
    congr 1
    funext s
    exact checkFrameFast_eq (k:=k) prices fs b h (domain k) s
  change (if fs.card ≠ 24 - k then false else
    if (shellCaps k fs).Nonempty ∧ licit k fs ∧ h < 277 / 100 then
      ((Unmarked.ZeroMarket.rotations k).map mkRot).all _
    else true) = _
  rw [hrots]

def rowTenFast (m : Fin 1976) := checkFast (k:=10) ten preDom10Active rots10 (Unmarked.ZeroTaxAtlas.ten m)
def rowElevenFast (m : Fin 664) := checkFast (k:=11) eleven preDom11Active rots11 (Unmarked.ZeroTaxAtlas.eleven m)

theorem rowTenFast_eq (m : Fin 1976) : rowTenFast m = rowTen m := checkFast_eq (k:=10) ten (Unmarked.ZeroTaxAtlas.ten m)
theorem rowElevenFast_eq (m : Fin 664) : rowElevenFast m = rowEleven m := checkFast_eq (k:=11) eleven (Unmarked.ZeroTaxAtlas.eleven m)

end DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFast
