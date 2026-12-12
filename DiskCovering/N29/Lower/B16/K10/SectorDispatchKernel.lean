module

public import DiskCovering.N29.Lower.B16.K10.HighData
public import DiskCovering.N29.Lower.B16.K10.RecipeBank
public import DiskCovering.N29.Lower.B16.K10.SectorChoiceData
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N29.Lower.B16.K10.RecipeBank
meta import DiskCovering.N29.Lower.B16.K10.SectorChoiceData
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (pure)
open Geometry.Basic (length)
open DiskCovering.Exact.Certificate.CompactStream Fin.NatCast DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes)
def key (ds : List Nat) := ds.foldl (fun a b=>a*1025+b) 1
def pairs {α} : List α → List (α×α)
  | x::y::zs=>(x,y)::pairs zs
  | _=>[]
def earsToIndex := ((parse earData (readList readNat)).getD [] |> pairs).foldl
  (fun (m : Std.HashMap Nat Nat) p=>m.insert p.1 p.2) ∅
def lookupSector (e : Family) : Std.HashMap Nat Nat := Id.run do
  let mut m : Std.HashMap Nat Nat := ∅
  for ds in (parse (routes e) (readList (readList readNat))).getD [] do
    m:=m.insert (key ds.dropLast) (ds.getLastD 2209)
  return m
def directories : Vector (Std.HashMap Nat Nat) 33 := Vector.ofFn lookupSector
def earChoice (e : Family) (m : Sector) : Option Nat := do
  let a:=book.getD e.val []
  let es:=pairs ((a.drop 41).take ((a.getD 40 0).toNat))
  let (_,row)←es.find? (fun (mask,_)=>let u:=mask.toNat;u &&& m.ears == u)
  earsToIndex[row.toNat]?
def pick (e : Family) (m : Sector) : Option Index := do
  let k←earChoice e m <|> (directories.get e)[key (m.signature.1 ::m.signature.2)]?
  if h:k<2209 then return ⟨k,h⟩ else none
def recolor (m : Sector) (j : Site13) := if j.val<10 then j else m.deep (j.val-10)
def vertex (m : Sector) (l : Layout) (j : Node) := recolor m (mapSite l j)
def named (m : Sector) (l : Layout) := l.faces.map (mapTri (vertex m l))
def neighbor (m : Sector) (a b : Site13) : Prop := a=b ∨ ∃ t∈m.faces,a∈nodes t ∧ b∈nodes t
instance (m a b) : Decidable (neighbor m a b) := by unfold neighbor;infer_instance
def cyclic (t u : Tri13) : Prop := t=u ∨ t=(u.2.1,u.2.2,u.1) ∨ t=(u.2.2,u.1,u.2.1)
instance (t u) : Decidable (cyclic t u) := by unfold cyclic;infer_instance
def localFaces (m : Sector) (l : Layout) (row : Row) : Prop :=
  (∀ j∈l.ears,j∈m.peaks) ∧ (row.kind=8 → m.triangle) ∧
  ((named m l).map nodes).Nodup ∧ (∀ t∈named m l,∃ u∈m.faces,cyclic t u) ∧
  ∀ s∈row.legs,shellLeg l s → ¬oldLeg l row.word s →
    let a:=vertex m l s.a;let b:=vertex m l s.b
    neighbor m a b ∨ (s.costSq=16 ∧ ∃ j : Site13,neighbor m a j ∧ neighbor m j b)
instance (m l row) : Decidable (localFaces m l row) := by
  unfold localFaces
  let _ : Decidable (∀ j∈l.ears,j∈m.peaks) := List.decidableBAll _ _
  let _ : Decidable (∀ t∈named m l,∃ u∈m.faces,cyclic t u) := List.decidableBAll _ _
  let _ : Decidable (∀ s∈row.legs,shellLeg l s → ¬oldLeg l row.word s →
      let a:=vertex m l s.a;let b:=vertex m l s.b
      neighbor m a b ∨ (s.costSq=16 ∧ ∃ j : Site13,neighbor m a j ∧ neighbor m j b)) :=
    List.decidableBAll _ _
  infer_instance
def ready (e : Family) (m : Sector) (l : Layout) (row : Row) : Prop :=
  row.word=word e ∧ localFaces m l row
instance (e m l row) : Decidable (ready e m l row) := by unfold ready;infer_instance

def priceSource (e : Family) (m : Sector) (l : Layout) (sheet : Row) : Bool :=
  match earChoice e m with
  | some _ => decide (sheet.word=word e)
  | none => DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.identified (word e) m.signature l.target

theorem source_row {e : Family} {m : Sector} {l : Layout} {sheet : Row}
    (entry : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup l.target=some sheet) (ok : priceSource e m l sheet=true) :
    DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup l.target=some sheet ∧ sheet.word=word e := by
  cases ear : earChoice e m with
  | some tip => exact ⟨entry,of_decide_eq_true (by simpa only [priceSource,ear] using ok)⟩
  | none =>
    obtain ⟨paid,read,same⟩:=DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.sourced (by simpa only [priceSource,ear] using ok :
      DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.identified (word e) m.signature l.target=true)
    obtain rfl:=Option.some.inj (read.symm.trans entry)
    exact ⟨read,same⟩
def live (e : Family) (m : Sector) : Prop := m.normalTax<band e ∧ ∀j∈m.peaks,
  0<(word e).getD j.val 0 ∧ ¬DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.forbidden (fun k : Shell=>(word e).getD k.val 0) (j-1) (j+1)
instance (e m) : Decidable (live e m) := by unfold live;infer_instance
def assign (e : Family) (m : Sector) : Bool :=
  match pick e m with
  | none=>false
  | some rid=>match fetch rid with
    | none=>false
    | some l=>match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup l.target with
      | none=>false
      | some row=>priceSource e m l row && decide (localFaces m l row)
def sourceOK (i : Shape) : Bool :=
  match atShape i with
  | none=>false
  | some code=>match description code with
    | none=>false
    | some (.cap _)=>true
    | some (.sector m)=>decide (∀(s : Shell) (b : Bool),let t:=m.spun s b
      ∀e : Family,live e t → assign e t=true)

namespace DispatchFast

@[no_expose] def bandVec : Vector ℚ 33 := Vector.ofFn band
@[no_expose] def wordVec : Vector (List Nat) 33 := Vector.ofFn word
@[no_expose] def earRulesVec : Vector (List (Nat × Option Nat)) 33 := Vector.ofFn fun e =>
  let a := book.getD e.val []
  let es := pairs ((a.drop 41).take ((a.getD 40 0).toNat))
  es.map fun p => (p.1.toNat, earsToIndex[p.2.toNat]?)
@[no_expose] def extOfFamily : Vector (Option DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.Exterior) 33 := Vector.ofFn fun e =>
  (List.finRange 40).find? (fun ext => DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.word ext == word e)
@[no_expose] def peakOKVec : Vector (Vector Bool 10) 33 := Vector.ofFn fun e =>
  let w := word e
  Vector.ofFn fun j =>
    decide (0 < w.getD j.val 0 ∧ ¬DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.forbidden (fun k : Shell => w.getD k.val 0) (j - 1) (j + 1))

@[no_expose] def siteOfNode (b : Node) : Option DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Site :=
  if h1 : 32 ≤ b.val ∧ b.val < 42 then some ⟨b.val - 32, by omega⟩
  else if h2 : 16 ≤ b.val ∧ b.val < 32 then some ⟨b.val - 6, by omega⟩
  else none

@[no_expose] def coveredLegBool (facesWord : Array (Finset DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Site)) (s : Leg) : Bool :=
  if h1 : s.a.val < 16 then
    let i : Hand := ⟨s.a.val, h1⟩
    s.costSq == 1 && (s.b == DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.owner i || s.b == DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.owner (i + 1))
  else if h2 : 32 ≤ s.a.val ∧ s.a.val < 42 then
    let j : Shell := ⟨s.a.val - 32, by omega⟩
    s.costSq == 4 && s.b == DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.shell (j + 1)
  else if h3 : 42 ≤ s.a.val ∧ s.a.val < 42 + min 26 facesWord.size then
    s.costSq == 1 && match siteOfNode s.b with
      | none => false
      | some v => decide (v ∈ facesWord.getD (s.a.val - 42) ∅)
  else false

structure RidEntry where
  rowWord : List Nat
  kind8 : Bool
  ears : List Shell
  faceSites : List (Site13 × Site13 × Site13)
  legs : Array (Site13 × Site13 × Bool)
  target : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.Choice

@[no_expose] def mkRidEntry (l : Layout) (row : Row) : RidEntry :=
  let fw := DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.faces row.word
  let legs := (row.legs.filterMap fun s =>
    if decide (shellLeg l s) &&
      !(decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.surface l.extra.length s.a) &&
        decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.surface l.extra.length s.b) &&
        coveredLegBool fw (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.moveLeg l.extra.length s))
    then
      let sa := mapSite l s.a
      let sb := mapSite l s.b
      if sa == sb then none else some (sa, sb, decide (s.costSq = 16))
    else none).toArray
  ⟨row.word, decide (row.kind = 8), l.ears, l.faces.map (mapTri (mapSite l)), legs, l.target⟩

@[no_expose] def ridCache : Vector (Option RidEntry) 2209 := Vector.ofFn fun (rid : Index) =>
  match fetch rid with
  | none => none
  | some l =>
    match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup l.target with
    | none => none
    | some row => some (mkRidEntry l row)

@[no_expose] def recSite (d0 d1 d2 : Site13) (v : Site13) : Site13 :=
  if v.val < 10 then v
  else if v.val == 10 then d0
  else if v.val == 11 then d1
  else d2

@[no_expose] def packTri (t : Tri13) : Nat := t.1.val * 256 + t.2.1.val * 16 + t.2.2.val

@[no_expose] def triMask (t : Tri13) : Nat := (1 <<< t.1.val) ||| (1 <<< t.2.1.val) ||| (1 <<< t.2.2.val)

@[no_expose] def listNodup : List Nat → Bool
  | [] => true
  | x :: xs => !xs.elem x && listNodup xs

@[no_expose] def buildPeaksMask (peaks : List Shell) : Nat :=
  peaks.foldl (fun acc j => acc ||| (1 <<< j.val)) 0

@[no_expose] def buildAdj (faces : List Tri13) : Vector Nat 13 :=
  faces.foldl (fun (acc : Vector Nat 13) u =>
    let mask := (1 <<< u.1.val) ||| (1 <<< u.2.1.val) ||| (1 <<< u.2.2.val)
    let acc := acc.set u.1.val (acc[u.1.val] ||| mask)
    let acc := acc.set u.2.1.val (acc[u.2.1.val] ||| mask)
    acc.set u.2.2.val (acc[u.2.2.val] ||| mask))
    (Vector.ofFn (fun (a : Site13) => 1 <<< a.val))

@[no_expose] def buildAdj2 (adj : Vector Nat 13) : Vector Nat 13 :=
  Vector.ofFn fun a =>
    let mask := adj[a.val]
    (List.finRange 13).foldl (fun acc (j : Site13) =>
      if mask.testBit j.val then acc ||| adj[j.val] else acc) 0

@[no_expose] def buildCyc (faces : List Tri13) : Std.HashMap Nat Unit :=
  faces.foldl (fun m u =>
    ((m.insert (packTri u) ()).insert (packTri (u.2.1, u.2.2, u.1)) ()).insert
      (packTri (u.2.2, u.1, u.2.1)) ()) (Std.HashMap.emptyWithCapacity 64)

structure SpinData where
  tax : ℚ
  tri : Bool
  deep0 : Site13
  deep1 : Site13
  deep2 : Site13
  peaksMask : Nat
  adj : Vector Nat 13
  adj2 : Vector Nat 13
  cyc : Std.HashMap Nat Unit

@[no_expose] def mkSpinData (t : Sector) : SpinData :=
  let adj := buildAdj t.faces
  ⟨t.normalTax, t.triangle, t.deep 0, t.deep 1, t.deep 2,
    buildPeaksMask t.peaks, adj, buildAdj2 adj, buildCyc t.faces⟩

@[no_expose] def earChoiceFast (e : Family) (ears : Nat) : Option Nat :=
  match (earRulesVec[e.val]).find? (fun p => p.1 &&& ears == p.1) with
  | none => none
  | some p => p.2

@[no_expose] def identifiedFast (e : Family) (k : Nat × List Nat) (target : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.Choice) : Bool :=
  match extOfFamily[e.val] with
  | none => false
  | some ext =>
    match (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.positionsByWord.get ext)[k]? with
    | none => false
    | some i =>
      match (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.rowsByWord.get ext)[i]? with
      | none => false
      | some c =>
        decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.word ext = wordVec[e.val] ∧ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.signature c = k ∧
          c.block = target.block ∧ c.slot = target.slot)

@[no_expose] def localFacesFast (sd : SpinData) (r : RidEntry) : Bool :=
  r.ears.all (fun j => sd.peaksMask.testBit j.val) &&
  (!r.kind8 || sd.tri) &&
  let recFaces := r.faceSites.map fun ft =>
    (recSite sd.deep0 sd.deep1 sd.deep2 ft.1,
     recSite sd.deep0 sd.deep1 sd.deep2 ft.2.1,
     recSite sd.deep0 sd.deep1 sd.deep2 ft.2.2)
  listNodup (recFaces.map triMask) &&
  recFaces.all (fun u => sd.cyc.contains (packTri u)) &&
  r.legs.all fun leg =>
    let a := recSite sd.deep0 sd.deep1 sd.deep2 leg.1
    let b := recSite sd.deep0 sd.deep1 sd.deep2 leg.2.1
    (sd.adj[a.val]).testBit b.val || (leg.2.2 && (sd.adj2[a.val]).testBit b.val)

@[no_expose] def assignBody (e : Family) (sig : Nat × List Nat) (sd : SpinData)
    (isEar : Bool) : Option RidEntry → Bool
  | none => false
  | some r =>
    (if isEar then r.rowWord == wordVec[e.val] else identifiedFast e sig r.target) &&
    localFacesFast sd r

@[no_expose] def assignFast (tEars : Nat) (sig : Nat × List Nat) (sigKey : Nat)
    (sd : SpinData) (e : Family) : Bool :=
  let earOpt := earChoiceFast e tEars
  match earOpt <|> (directories.get e)[sigKey]? with
  | none => false
  | some k => if h : k < 2209 then assignBody e sig sd earOpt.isSome ridCache[k] else false

@[no_expose] def sectorOKFast (m : Sector) : Bool :=
  (List.finRange 10).all fun s =>
    ([false, true] : List Bool).all fun b =>
      let t := m.spun s b
      let sd := mkSpinData t
      let sig := t.signature
      let sigKey := key (sig.1 :: sig.2)
      let tEars := t.ears
      let tPeaks := t.peaks
      (List.finRange 33).all fun e =>
        !(decide (sd.tax < bandVec[e.val]) &&
          tPeaks.all (fun j => (peakOKVec[e.val])[j.val])) ||
        assignFast tEars sig sigKey sd e

@[no_expose] def sourceOKFast (i : Shape) : Bool :=
  match atShape i with
  | none => false
  | some code =>
    match description code with
    | none => false
    | some (.cap _) => true
    | some (.sector m) => sectorOKFast m

end DispatchFast

private theorem bit1_testBit (i j : Nat) : (1 <<< i).testBit j = decide (i = j) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hji : i ≤ j
  · have hge : decide (j ≥ i) = true := decide_eq_true hji
    rw [hge, Bool.true_and]
    by_cases hij : i = j
    · subst hij; simp
    · have hpos : 0 < j - i := by omega
      have hne : decide (i = j) = false := decide_eq_false hij
      rw [hne]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      rw [hk]
      simp [Nat.testBit_succ]
  · have hge : decide (j ≥ i) = false := decide_eq_false hji
    have hij : decide (i = j) = false := decide_eq_false (by omega)
    rw [hge, hij, Bool.false_and]

private theorem siteOfNode_eq (b : Node) (v : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Site) :
    DispatchFast.siteOfNode b = some v ↔ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.node v = b := by
  unfold DispatchFast.siteOfNode DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.node DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.shell DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.owner
  constructor
  · intro h
    split_ifs at h with h1 h2
    · obtain rfl := Option.some.inj h
      have hv10 : b.val - 32 < 10 := by omega
      ext; simp [hv10]; omega
    · obtain rfl := Option.some.inj h
      have hv10 : ¬(b.val - 6 < 10) := by omega
      ext; simp [hv10]; omega
  · intro h
    subst b
    by_cases hv : v.val < 10
    · simp only [hv, ↓reduceDIte]
      have h1 : 32 ≤ (32 + v.val) ∧ (32 + v.val) < 42 := ⟨by omega, by omega⟩
      change DispatchFast.siteOfNode ⟨32 + v.val, by have := hv; omega⟩ = some v
      unfold DispatchFast.siteOfNode
      rw [dite_eq_left h1]
      congr 1; ext; dsimp; omega
    · have hv26 := v.isLt
      simp only [hv, ↓reduceDIte]
      have h1 : ¬(32 ≤ 16 + (v.val - 10) ∧ 16 + (v.val - 10) < 42) := by omega
      have h2 : 16 ≤ 16 + (v.val - 10) ∧ 16 + (v.val - 10) < 32 := by omega
      change DispatchFast.siteOfNode ⟨16 + (v.val - 10), by omega⟩ = some v
      unfold DispatchFast.siteOfNode
      rw [dite_eq_right h1, dite_eq_left h2]
      congr 1; ext; dsimp; omega

private theorem coveredLegBool_eq (word : List Nat) (s : Leg) :
    DispatchFast.coveredLegBool (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.faces word) s = decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.coveredLeg word s) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  unfold DispatchFast.coveredLegBool DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.coveredLeg
  split_ifs with h1 h2 h3
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hc, ho⟩
      left
      refine ⟨⟨s.a.val, h1⟩, ?_⟩
      have ha : anchor ⟨s.a.val, h1⟩ = s.a := Fin.ext rfl
      rcases ho with hb | hb <;> [left; right] <;> exact ⟨ha.symm, hb, hc⟩
    · rintro (⟨i, hi | hi⟩ | ⟨j, _, _, _, hu⟩ | ⟨j, ha, _, _⟩)
      · obtain ⟨ha, hb, hc⟩ := hi
        have hie : i = ⟨s.a.val, h1⟩ := Fin.ext (congrArg Fin.val ha).symm
        subst i; exact ⟨hc, Or.inl hb⟩
      · obtain ⟨ha, hb, hc⟩ := hi
        have hie : i = ⟨s.a.val, h1⟩ := Fin.ext (congrArg Fin.val ha).symm
        subst i; exact ⟨hc, Or.inr hb⟩
      · have := congrArg Fin.val hu.1
        change s.a.val = 42 + j.val at this
        omega
      · have := congrArg Fin.val ha
        change s.a.val = 32 + j.val at this
        omega
  · simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨hc, hb⟩
      right; right
      exact ⟨⟨s.a.val - 32, by omega⟩, Fin.ext (by simp [DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.shell]; omega), hb, hc⟩
    · rintro (⟨i, hi | hi⟩ | ⟨j, _, _, _, hu⟩ | ⟨j, ha, hb, hc⟩)
      · have := congrArg Fin.val hi.1
        change s.a.val = i.val at this; have := i.isLt; omega
      · have := congrArg Fin.val hi.1
        change s.a.val = i.val at this; have := i.isLt; omega
      · have := congrArg Fin.val hu.1
        change s.a.val = 42 + j.val at this; omega
      · have hje : j = ⟨s.a.val - 32, by omega⟩ := by
          ext; have := congrArg Fin.val ha; change s.a.val = 32 + j.val at this; simp; omega
        subst j; exact ⟨hc, hb⟩
  · simp only [Bool.and_eq_true, beq_iff_eq]
    have hlt26 : s.a.val - 42 < 26 := by omega
    have hltSz : s.a.val - 42 < (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.faces word).size := by omega
    constructor
    · rintro ⟨hc, hm⟩
      cases hsn : DispatchFast.siteOfNode s.b with
      | none => simp [hsn] at hm
      | some v =>
        simp only [hsn, decide_eq_true_eq] at hm
        right; left
        refine ⟨⟨s.a.val - 42, hlt26⟩, hltSz, v, ?_, Fin.ext (by simp [DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.face]; omega),
          (siteOfNode_eq s.b v).mp hsn |>.symm, hc⟩
        simpa [Array.getD, hltSz] using hm
    · rintro (⟨i, hi | hi⟩ | ⟨j, _, v, hv, hu⟩ | ⟨j, ha, _, _⟩)
      · have := congrArg Fin.val hi.1
        change s.a.val = i.val at this; have := i.isLt; omega
      · have := congrArg Fin.val hi.1
        change s.a.val = i.val at this; have := i.isLt; omega
      · have hje : j = ⟨s.a.val - 42, hlt26⟩ := by
          ext; have := congrArg Fin.val hu.1; change s.a.val = 42 + j.val at this; simp; omega
        subst j
        have hsn : DispatchFast.siteOfNode s.b = some v := (siteOfNode_eq s.b v).mpr hu.2.1.symm
        refine ⟨hu.2.2, ?_⟩
        simp only [hsn, decide_eq_true_eq]
        simpa [Array.getD, hltSz] using hv
      · have := congrArg Fin.val ha
        change s.a.val = 32 + j.val at this; omega
  · constructor
    · intro h; cases h
    · rintro (⟨i, hi | hi⟩ | ⟨j, _, _, _, hu⟩ | ⟨j, ha, _, _⟩)
      · have := congrArg Fin.val hi.1; change s.a.val = i.val at this; exact absurd (this ▸ i.isLt) h1
      · have := congrArg Fin.val hi.1; change s.a.val = i.val at this; exact absurd (this ▸ i.isLt) h1
      · have := congrArg Fin.val hu.1; change s.a.val = 42 + j.val at this
        have hj26 := j.isLt
        exact absurd ⟨by omega, by omega⟩ h3
      · have := congrArg Fin.val ha; change s.a.val = 32 + j.val at this
        have hj10 := j.isLt
        exact absurd ⟨by omega, by omega⟩ h2

private theorem recSite_eq (t : Sector) (v : Site13) :
    DispatchFast.recSite (t.deep 0) (t.deep 1) (t.deep 2) v = recolor t v := by
  unfold DispatchFast.recSite recolor
  by_cases hv : v.val < 10
  · simp [hv]
  · have := v.isLt
    fin_cases v <;> simp_all

private theorem triMask_testBit (u : Tri13) (x : Site13) :
    (DispatchFast.triMask u).testBit x.val = decide (x ∈ nodes u) := by
  unfold DispatchFast.triMask
  simp only [Nat.testBit_or, bit1_testBit, nodes, Finset.mem_insert, Finset.mem_singleton]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl (Fin.ext h.symm)
    · exact Or.inr (Or.inl (Fin.ext h.symm))
    · exact Or.inr (Or.inr (Fin.ext h.symm))
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl

private theorem triMask_eq_iff (u v : Tri13) :
    DispatchFast.triMask u = DispatchFast.triMask v ↔ nodes u = nodes v := by
  constructor
  · intro h
    apply Finset.ext
    intro x
    have hb := congrArg (fun n => n.testBit x.val) h
    simpa [triMask_testBit] using hb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 13
    · let x : Site13 := ⟨i, hi⟩
      change (DispatchFast.triMask u).testBit x.val = (DispatchFast.triMask v).testBit x.val
      simp only [triMask_testBit, h]
    · unfold DispatchFast.triMask
      simp only [Nat.testBit_or, bit1_testBit]
      have hu1 : u.1.val ≠ i := fun e => hi (e ▸ u.1.isLt)
      have hu2 : u.2.1.val ≠ i := fun e => hi (e ▸ u.2.1.isLt)
      have hu3 : u.2.2.val ≠ i := fun e => hi (e ▸ u.2.2.isLt)
      have hv1 : v.1.val ≠ i := fun e => hi (e ▸ v.1.isLt)
      have hv2 : v.2.1.val ≠ i := fun e => hi (e ▸ v.2.1.isLt)
      have hv3 : v.2.2.val ≠ i := fun e => hi (e ▸ v.2.2.isLt)
      simp [hu1, hu2, hu3, hv1, hv2, hv3]

private theorem listNodup_map_triMask (l : List Tri13) :
    DispatchFast.listNodup (l.map DispatchFast.triMask) = decide (l.map nodes).Nodup := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.map_cons, DispatchFast.listNodup, ih]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.map_cons, List.nodup_cons,
      List.elem_eq_mem, List.mem_map, decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · rintro ⟨hn, ht⟩
      refine ⟨?_, ht⟩
      rintro ⟨x, hx, hgx⟩
      exact hn ⟨x, hx, (triMask_eq_iff x hd).mpr hgx⟩
    · rintro ⟨hn, ht⟩
      refine ⟨?_, ht⟩
      rintro ⟨x, hx, hfx⟩
      exact hn ⟨x, hx, (triMask_eq_iff x hd).mp hfx⟩

private theorem packTri_inj {u v : Tri13} (h : DispatchFast.packTri u = DispatchFast.packTri v) :
    u = v := by
  unfold DispatchFast.packTri at h
  have := u.1.isLt; have := u.2.1.isLt; have := u.2.2.isLt
  have := v.1.isLt; have := v.2.1.isLt; have := v.2.2.isLt
  apply Prod.ext
  · ext; omega
  · apply Prod.ext <;> ext <;> omega

private theorem buildPeaksMask_testBit (peaks : List Shell) (j : Shell) :
    (DispatchFast.buildPeaksMask peaks).testBit j.val = true ↔ j ∈ peaks := by
  suffices h : ∀ (acc0 : Nat) (xs : List Shell),
      (xs.foldl (fun acc (x : Shell) => acc ||| (1 <<< x.val)) acc0).testBit j.val = true ↔
      acc0.testBit j.val = true ∨ j ∈ xs by
    simpa [DispatchFast.buildPeaksMask] using h 0 peaks
  intro acc0 xs
  induction xs generalizing acc0 with
  | nil => simp
  | cons hd tl ih =>
    rw [List.foldl_cons, ih]
    simp only [Nat.testBit_or, Bool.or_eq_true, bit1_testBit, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro ((ha | hh) | htl)
      · exact Or.inl ha
      · exact Or.inr (Or.inl (Fin.ext hh.symm))
      · exact Or.inr (Or.inr htl)
    · rintro (ha | rfl | htl)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr htl

private theorem buildAdj_testBit (faces : List Tri13) (a b : Site13) :
    ((DispatchFast.buildAdj faces)[a.val]).testBit b.val = true ↔
    a = b ∨ ∃ u ∈ faces, a ∈ nodes u ∧ b ∈ nodes u := by
  let step : Vector Nat 13 → Tri13 → Vector Nat 13 := fun acc u =>
    let mask := (1 <<< u.1.val) ||| (1 <<< u.2.1.val) ||| (1 <<< u.2.2.val)
    let acc := acc.set u.1.val (acc[u.1.val] ||| mask)
    let acc := acc.set u.2.1.val (acc[u.2.1.val] ||| mask)
    acc.set u.2.2.val (acc[u.2.2.val] ||| mask)
  have hset : ∀ (v : Vector Nat 13) (p : Site13) (m : Nat),
      ((v.set p.val (v[p.val] ||| m))[a.val]).testBit b.val = true ↔
      (v[a.val]).testBit b.val = true ∨ (p = a ∧ m.testBit b.val = true) := by
    intro v p m
    rw [Vector.getElem_set]
    by_cases hpa : p.val = a.val
    · rw [ite_eq_left hpa, Nat.testBit_or, Bool.or_eq_true, Fin.ext hpa]
      simp only [true_and]
    · simp only [hpa, ↓reduceIte, Fin.ext_iff, false_and, or_false]
  have hstep : ∀ (acc : Vector Nat 13) (u : Tri13),
      ((step acc u)[a.val]).testBit b.val = true ↔
      (acc[a.val]).testBit b.val = true ∨ (a ∈ nodes u ∧ b ∈ nodes u) := by
    intro acc u
    dsimp only [step]
    rw [hset, hset, hset]
    have htri : ((1 <<< u.1.val) ||| (1 <<< u.2.1.val) ||| (1 <<< u.2.2.val)).testBit b.val = true ↔
        b ∈ nodes u := by
      change (DispatchFast.triMask u).testBit b.val = true ↔ b ∈ nodes u
      rw [triMask_testBit, decide_eq_true_eq]
    have hau : a ∈ nodes u ↔ u.1 = a ∨ u.2.1 = a ∨ u.2.2 = a := by
      simp only [nodes, Finset.mem_insert, Finset.mem_singleton, eq_comm]
    rw [htri, hau]
    tauto
  suffices hfold : ∀ (xs : List Tri13) (acc0 : Vector Nat 13),
      ((xs.foldl step acc0)[a.val]).testBit b.val = true ↔
      (acc0[a.val]).testBit b.val = true ∨ ∃ u ∈ xs, a ∈ nodes u ∧ b ∈ nodes u by
    have res := hfold faces (Vector.ofFn fun (x : Site13) => 1 <<< x.val)
    rw [Vector.getElem_ofFn] at res
    dsimp only at res
    rw [bit1_testBit] at res
    unfold DispatchFast.buildAdj
    simpa only [decide_eq_true_eq, Fin.ext_iff] using res
  intro xs
  induction xs with
  | nil => intro acc0; simp
  | cons hd tl ih =>
    intro acc0
    rw [List.foldl_cons, ih, hstep]
    simp only [List.mem_cons]
    constructor
    · rintro ((ha | hu) | ⟨u, hutl, hau⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨hd, Or.inl rfl, hu⟩
      · exact Or.inr ⟨u, Or.inr hutl, hau⟩
    · rintro (ha | ⟨u, rfl | hutl, hau⟩)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr hau)
      · exact Or.inr ⟨u, hutl, hau⟩

private theorem buildAdj2_testBit (adj : Vector Nat 13) (a b : Site13) :
    ((DispatchFast.buildAdj2 adj)[a.val]).testBit b.val = true ↔
    ∃ j : Site13, (adj[a.val]).testBit j.val = true ∧ (adj[j.val]).testBit b.val = true := by
  suffices hfold : ∀ (xs : List Site13) (acc0 : Nat),
      (xs.foldl (fun acc (j : Site13) =>
        if (adj[a.val]).testBit j.val then acc ||| adj[j.val] else acc) acc0).testBit b.val = true ↔
      acc0.testBit b.val = true ∨
        ∃ j ∈ xs, (adj[a.val]).testBit j.val = true ∧ (adj[j.val]).testBit b.val = true by
    have res := hfold (List.finRange 13) 0
    simpa [DispatchFast.buildAdj2, Vector.getElem_ofFn] using res
  intro xs
  induction xs with
  | nil => intro acc0; simp
  | cons hd tl ih =>
    intro acc0
    rw [List.foldl_cons, ih]
    by_cases hbit : (adj[a.val]).testBit hd.val = true
    · simp only [hbit, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((ha | hb) | ⟨j, htl, hj⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨hd, Or.inl rfl, hbit, hb⟩
        · exact Or.inr ⟨j, Or.inr htl, hj⟩
      · rintro (ha | ⟨j, rfl | htl, hj1, hj2⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr hj2)
        · exact Or.inr ⟨j, htl, hj1, hj2⟩
    · have hbitf : (adj[a.val]).testBit hd.val = false := Bool.eq_false_iff.mpr hbit
      simp only [hbitf, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (ha | ⟨j, htl, hj⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨j, Or.inr htl, hj⟩
      · rintro (ha | ⟨j, rfl | htl, hj1, hj2⟩)
        · exact Or.inl ha
        · exact absurd hj1 hbit
        · exact Or.inr ⟨j, htl, hj1, hj2⟩

private theorem buildCyc_contains (faces : List Tri13) (t : Tri13) :
    (DispatchFast.buildCyc faces).contains (DispatchFast.packTri t) = true ↔
    ∃ u ∈ faces, cyclic t u := by
  let step : Std.HashMap Nat Unit → Tri13 → Std.HashMap Nat Unit := fun m u =>
    ((m.insert (DispatchFast.packTri u) ()).insert
      (DispatchFast.packTri (u.2.1, u.2.2, u.1)) ()).insert
      (DispatchFast.packTri (u.2.2, u.1, u.2.1)) ()
  suffices hfold : ∀ (xs : List Tri13) (m0 : Std.HashMap Nat Unit),
      (xs.foldl step m0).contains (DispatchFast.packTri t) = true ↔
      m0.contains (DispatchFast.packTri t) = true ∨ ∃ u ∈ xs, cyclic t u by
    have res := hfold faces (Std.HashMap.emptyWithCapacity 64)
    simpa [DispatchFast.buildCyc, Std.HashMap.contains_emptyWithCapacity] using res
  intro xs
  induction xs with
  | nil => intro m0; simp
  | cons hd tl ih =>
    intro m0
    rw [List.foldl_cons, ih]
    dsimp only [step]
    simp only [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    have hp1 : DispatchFast.packTri hd = DispatchFast.packTri t ↔ t = hd := by
      exact ⟨fun h => (packTri_inj h).symm, fun h => congrArg _ h.symm⟩
    have hp2 : DispatchFast.packTri (hd.2.1, hd.2.2, hd.1) = DispatchFast.packTri t ↔
        t = (hd.2.1, hd.2.2, hd.1) := by
      exact ⟨fun h => (packTri_inj h).symm, fun h => congrArg _ h.symm⟩
    have hp3 : DispatchFast.packTri (hd.2.2, hd.1, hd.2.1) = DispatchFast.packTri t ↔
        t = (hd.2.2, hd.1, hd.2.1) := by
      exact ⟨fun h => (packTri_inj h).symm, fun h => congrArg _ h.symm⟩
    rw [hp1, hp2, hp3]
    constructor
    · rintro ((h3 | h2 | h1 | hm0) | ⟨u, htl, hcyc⟩)
      · exact Or.inr ⟨hd, Or.inl rfl, Or.inr (Or.inr h3)⟩
      · exact Or.inr ⟨hd, Or.inl rfl, Or.inr (Or.inl h2)⟩
      · exact Or.inr ⟨hd, Or.inl rfl, Or.inl h1⟩
      · exact Or.inl hm0
      · exact Or.inr ⟨u, Or.inr htl, hcyc⟩
    · rintro (hm0 | ⟨u, rfl | htl, h1 | h2 | h3⟩)
      · exact Or.inl (Or.inr (Or.inr (Or.inr hm0)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inl (Or.inr (Or.inl h2))
      · exact Or.inl (Or.inl h3)
      · exact Or.inr ⟨u, htl, Or.inl h1⟩
      · exact Or.inr ⟨u, htl, Or.inr (Or.inl h2)⟩
      · exact Or.inr ⟨u, htl, Or.inr (Or.inr h3)⟩

private theorem earChoiceFast_eq (e : Family) (m : Sector) :
    DispatchFast.earChoiceFast e m.ears = earChoice e m := by
  unfold DispatchFast.earChoiceFast DispatchFast.earRulesVec earChoice
  dsimp only
  rw [Vector.getElem_ofFn, List.find?_map]
  have hfn : ((fun p : Nat × Option Nat => p.1 &&& m.ears == p.1) ∘
      fun p : Int × Int => (p.1.toNat, earsToIndex[p.2.toNat]?)) =
      (fun x : Int × Int => match x with | (mask, _) => let u := mask.toNat; u &&& m.ears == u) := rfl
  rw [hfn]
  cases (pairs (((book.getD e.val []).drop 41).take (((book.getD e.val []).getD 40 0).toNat))).find?
      (fun x => match x with | (mask, _) => let u := mask.toNat; u &&& m.ears == u) with
  | none => simp only [Bind.bind, Option.bind, Option.map]
  | some p => simp only [Bind.bind, Option.bind, Option.map]

private theorem identifiedFast_eq (e : Family) (k : Nat × List Nat) (target : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.Choice) :
    DispatchFast.identifiedFast e k target = DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.identified (word e) k target := by
  unfold DispatchFast.identifiedFast DispatchFast.extOfFamily DispatchFast.wordVec
    DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.identified DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.address
  rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
  simp only [Fin.eta]
  cases (List.finRange 40).find? (fun ext => DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.word ext == word e) with
  | none => rfl
  | some ext =>
    simp only [Bind.bind, Pure.pure, Option.bind]
    cases (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.positionsByWord.get ext)[k]? with
    | none => rfl
    | some i =>
      dsimp only
      cases (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.rowsByWord.get ext)[i]? with
      | none => rfl
      | some c => rfl

private theorem localFacesFast_eq (t : Sector) (l : Layout) (row : Row) :
    DispatchFast.localFacesFast (DispatchFast.mkSpinData t) (DispatchFast.mkRidEntry l row) =
    decide (localFaces t l row) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  unfold DispatchFast.localFacesFast DispatchFast.mkRidEntry DispatchFast.mkSpinData localFaces
  dsimp only
  have hears : (l.ears.all fun j => (DispatchFast.buildPeaksMask t.peaks).testBit j.val) = true ↔
      ∀ j ∈ l.ears, j ∈ t.peaks := by
    rw [List.all_eq_true]
    exact ⟨fun h j hj => (buildPeaksMask_testBit t.peaks j).mp (h j hj),
      fun h j hj => (buildPeaksMask_testBit t.peaks j).mpr (h j hj)⟩
  have hkind : (!decide (row.kind = 8) || t.triangle) = true ↔ (row.kind = 8 → t.triangle) := by
    by_cases hk : row.kind = 8 <;> simp [hk]
  have hrec : (l.faces.map (mapTri (mapSite l))).map (fun ft =>
      (DispatchFast.recSite (t.deep 0) (t.deep 1) (t.deep 2) ft.1,
       DispatchFast.recSite (t.deep 0) (t.deep 1) (t.deep 2) ft.2.1,
       DispatchFast.recSite (t.deep 0) (t.deep 1) (t.deep 2) ft.2.2)) = named t l := by
    unfold named
    rw [List.map_map]
    apply List.map_congr_left
    intro u _
    dsimp only [Function.comp_def]
    unfold mapTri vertex
    rw [← recSite_eq t, ← recSite_eq t, ← recSite_eq t]
  have hnd : DispatchFast.listNodup (((l.faces.map (mapTri (mapSite l))).map (fun ft =>
      (DispatchFast.recSite (t.deep 0) (t.deep 1) (t.deep 2) ft.1,
       DispatchFast.recSite (t.deep 0) (t.deep 1) (t.deep 2) ft.2.1,
       DispatchFast.recSite (t.deep 0) (t.deep 1) (t.deep 2) ft.2.2))).map DispatchFast.triMask) =
      true ↔ ((named t l).map nodes).Nodup := by
    rw [hrec, listNodup_map_triMask, decide_eq_true_eq]
  have hcyc : (((l.faces.map (mapTri (mapSite l))).map (fun ft =>
      (DispatchFast.recSite (t.deep 0) (t.deep 1) (t.deep 2) ft.1,
       DispatchFast.recSite (t.deep 0) (t.deep 1) (t.deep 2) ft.2.1,
       DispatchFast.recSite (t.deep 0) (t.deep 1) (t.deep 2) ft.2.2))).all
      fun u => (DispatchFast.buildCyc t.faces).contains (DispatchFast.packTri u)) = true ↔
      ∀ u ∈ named t l, ∃ v ∈ t.faces, cyclic u v := by
    rw [hrec, List.all_eq_true]
    exact ⟨fun h u hu => (buildCyc_contains t.faces u).mp (h u hu),
      fun h u hu => (buildCyc_contains t.faces u).mpr (h u hu)⟩
  have hlegs : ((row.legs.filterMap fun s =>
      if decide (shellLeg l s) &&
        !(decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.surface l.extra.length s.a) &&
          decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.surface l.extra.length s.b) &&
          DispatchFast.coveredLegBool (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.faces row.word) (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.moveLeg l.extra.length s))
      then
        let sa := mapSite l s.a
        let sb := mapSite l s.b
        if sa == sb then none else some (sa, sb, decide (s.costSq = 16))
      else none).toArray.all fun leg =>
      let a := DispatchFast.recSite (t.deep 0) (t.deep 1) (t.deep 2) leg.1
      let b := DispatchFast.recSite (t.deep 0) (t.deep 1) (t.deep 2) leg.2.1
      ((DispatchFast.buildAdj t.faces)[a.val]).testBit b.val ||
        (leg.2.2 && ((DispatchFast.buildAdj2 (DispatchFast.buildAdj t.faces))[a.val]).testBit b.val)) = true ↔
      ∀ s ∈ row.legs, shellLeg l s → ¬oldLeg l row.word s →
        let a := vertex t l s.a; let b := vertex t l s.b
        neighbor t a b ∨ (s.costSq = 16 ∧ ∃ j : Site13, neighbor t a j ∧ neighbor t j b) := by
    rw [List.all_toArray, List.all_eq_true]
    simp only [List.mem_filterMap]
    constructor
    · intro h s hs hsh hold
      by_cases hsame : mapSite l s.a = mapSite l s.b
      · left; left
        simp [vertex, hsame]
      · have holdB : (decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.surface l.extra.length s.a) &&
            decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.surface l.extra.length s.b) &&
            DispatchFast.coveredLegBool (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.faces row.word)
              (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.moveLeg l.extra.length s)) = false := by
          apply Bool.eq_false_iff.mpr
          intro ht
          simp only [Bool.and_eq_true, coveredLegBool_eq, decide_eq_true_eq] at ht
          exact hold ⟨ht.1.1, ht.1.2, ht.2⟩
        have hcond : (decide (shellLeg l s) &&
            !(decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.surface l.extra.length s.a) &&
              decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.surface l.extra.length s.b) &&
              DispatchFast.coveredLegBool (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.faces row.word)
                (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.moveLeg l.extra.length s))) = true := by
          simp [hsh, holdB]
        have hmem := h (mapSite l s.a, mapSite l s.b, decide (s.costSq = 16)) ⟨s, hs, by
          simp only [hcond, ↓reduceIte, beq_false_of_ne hsame, Bool.false_eq_true]⟩
        dsimp only at hmem
        simp only [recSite_eq] at hmem
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          buildAdj_testBit, buildAdj2_testBit] at hmem
        change neighbor t (vertex t l s.a) (vertex t l s.b) ∨
          (s.costSq = 16 ∧ ∃ j : Site13, neighbor t (vertex t l s.a) j ∧ neighbor t j (vertex t l s.b))
        rcases hmem with hn1 | ⟨h16, j, hj1, hj2⟩
        · exact Or.inl hn1
        · exact Or.inr ⟨h16, j, hj1, hj2⟩
    · rintro h leg ⟨s, hs, hopt⟩
      split_ifs at hopt with hcond hsame
      obtain rfl := Option.some.inj hopt
      dsimp only
      simp only [recSite_eq]
      simp only [Bool.and_eq_true, Bool.not_eq_true', coveredLegBool_eq, decide_eq_true_eq] at hcond
      have hsh : shellLeg l s := hcond.1
      have hold : ¬oldLeg l row.word s := by
        intro ho
        have : (decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.surface l.extra.length s.a) &&
            decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.surface l.extra.length s.b) &&
            decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.coveredLeg row.word (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.moveLeg l.extra.length s))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨ho.1, ho.2.1⟩, ho.2.2⟩
        rw [this] at hcond
        cases hcond.2
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        buildAdj_testBit, buildAdj2_testBit]
      exact h s hs hsh hold
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    hears, hkind, hnd, hcyc, hlegs]
  exact ⟨fun ⟨⟨he, hk⟩, ⟨⟨hn, hc⟩, hl⟩⟩ => ⟨he, hk, hn, hc, hl⟩,
         fun ⟨he, hk, hn, hc, hl⟩ => ⟨⟨he, hk⟩, ⟨⟨hn, hc⟩, hl⟩⟩⟩

private theorem pick_eq (e : Family) (t : Sector) :
    pick e t =
    match DispatchFast.earChoiceFast e t.ears <|>
        (directories.get e)[key (t.signature.1 :: t.signature.2)]? with
    | none => none
    | some k => if h : k < 2209 then some ⟨k, h⟩ else none := by
  unfold pick
  rw [earChoiceFast_eq e t]
  cases earChoice e t <|> (directories.get e)[key (t.signature.1 :: t.signature.2)]? <;> rfl

private theorem ridCache_eq_none_of_fetch {k : Nat} (hk : k < 2209) (hf : fetch ⟨k, hk⟩ = none) :
    DispatchFast.ridCache[k] = none := by
  rw [DispatchFast.ridCache, Vector.getElem_ofFn, hf]

private theorem ridCache_eq_none_of_lookup {k : Nat} (hk : k < 2209) {l : Layout}
    (hf : fetch ⟨k, hk⟩ = some l) (hl : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup l.target = none) :
    DispatchFast.ridCache[k] = none := by
  rw [DispatchFast.ridCache, Vector.getElem_ofFn, hf]; dsimp only; rw [hl]

private theorem ridCache_eq_some {k : Nat} (hk : k < 2209) {l : Layout} {row : Row}
    (hf : fetch ⟨k, hk⟩ = some l) (hl : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup l.target = some row) :
    DispatchFast.ridCache[k] = some (DispatchFast.mkRidEntry l row) := by
  rw [DispatchFast.ridCache, Vector.getElem_ofFn, hf]; dsimp only; rw [hl]

private theorem assignBody_eq (t : Sector) (e : Family) (isEar : Bool)
    (hear : isEar = (earChoice e t).isSome) (k : Nat) (hk : k < 2209) :
    DispatchFast.assignBody e t.signature (DispatchFast.mkSpinData t) isEar
      DispatchFast.ridCache[k] =
    (match fetch ⟨k, hk⟩ with
      | none => false
      | some l =>
        match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup l.target with
        | none => false
        | some row => priceSource e t l row && decide (localFaces t l row)) := by
  cases hf : fetch ⟨k, hk⟩ with
  | none =>
    rw [ridCache_eq_none_of_fetch hk hf]; rfl
  | some l =>
    dsimp only
    cases hl : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup l.target with
    | none =>
      rw [ridCache_eq_none_of_lookup hk hf hl]; rfl
    | some row =>
      rw [ridCache_eq_some hk hf hl]
      unfold DispatchFast.assignBody
      dsimp only
      rw [localFacesFast_eq t l row]
      refine congrArg (· && decide (localFaces t l row)) ?_
      have hrw : (DispatchFast.mkRidEntry l row).rowWord = row.word := rfl
      have htgt : (DispatchFast.mkRidEntry l row).target = l.target := rfl
      unfold priceSource
      rw [hear]
      cases earChoice e t with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [htgt]
        exact identifiedFast_eq e t.signature l.target
      | some _ =>
        rw [hrw, DispatchFast.wordVec, Vector.getElem_ofFn]
        apply Bool.eq_iff_iff.mpr
        simp only [Option.isSome_some, ↓reduceIte, beq_iff_eq, decide_eq_true_eq]

private theorem assignFast_eq (t : Sector) (e : Family) :
    DispatchFast.assignFast t.ears t.signature (key (t.signature.1 :: t.signature.2))
      (DispatchFast.mkSpinData t) e =
    assign e t := by
  unfold DispatchFast.assignFast assign
  rw [pick_eq e t, earChoiceFast_eq e t]
  dsimp only
  cases earChoice e t <|> (directories.get e)[key (t.signature.1 :: t.signature.2)]? with
  | none => rfl
  | some k =>
    dsimp only
    split_ifs with hk
    · dsimp only
      exact assignBody_eq t e (earChoice e t).isSome rfl k hk
    · rfl

private theorem sectorOKFast_eq (m : Sector) :
    decide (∀ (s : Shell) (b : Bool), let t := m.spun s b; ∀ e : Family, live e t → assign e t = true) =
    DispatchFast.sectorOKFast m := by
  symm
  unfold DispatchFast.sectorOKFast
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [List.all_eq_true, List.mem_finRange, true_implies, List.mem_cons,
    List.not_mem_nil, or_false, Bool.or_eq_true, Bool.not_eq_true',
    forall_eq_or_imp, forall_eq]
  have hlivespin : ∀ (s : Shell) (b : Bool) (e : Family),
      ((decide ((DispatchFast.mkSpinData (m.spun s b)).tax < DispatchFast.bandVec[e.val]) &&
        (m.spun s b).peaks.all (fun j => (DispatchFast.peakOKVec[e.val])[j.val])) = true) ↔
      live e (m.spun s b) := by
    intro s b e
    unfold DispatchFast.mkSpinData DispatchFast.bandVec DispatchFast.peakOKVec live
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Vector.getElem_ofFn]
  constructor
  · intro h s b e hlive
    rcases b with _ | _
    · rcases (h s).1 e with hfalse | hass
      · exact absurd ((hlivespin s false e).mpr hlive) (Bool.eq_false_iff.mp hfalse)
      · exact (assignFast_eq (m.spun s false) e).symm.trans hass
    · rcases (h s).2 e with hfalse | hass
      · exact absurd ((hlivespin s true e).mpr hlive) (Bool.eq_false_iff.mp hfalse)
      · exact (assignFast_eq (m.spun s true) e).symm.trans hass
  · intro h s
    constructor <;> intro e
    · by_cases hlive : live e (m.spun s false)
      · exact Or.inr ((assignFast_eq (m.spun s false) e).trans (h s false e hlive))
      · exact Or.inl (Bool.eq_false_iff.mpr (fun ht => hlive ((hlivespin s false e).mp ht)))
    · by_cases hlive : live e (m.spun s true)
      · exact Or.inr ((assignFast_eq (m.spun s true) e).trans (h s true e hlive))
      · exact Or.inl (Bool.eq_false_iff.mpr (fun ht => hlive ((hlivespin s true e).mp ht)))

@[csimp] theorem sourceOK_eq_fast : sourceOK = DispatchFast.sourceOKFast := by
  funext i
  unfold sourceOK DispatchFast.sourceOKFast
  cases atShape i with
  | none => dsimp only
  | some code =>
    dsimp only
    cases description code with
    | none => dsimp only
    | some choice =>
      cases choice with
      | cap _ => dsimp only
      | sector m =>
        dsimp only
        exact sectorOKFast_eq m

def checkRange (first count : Nat) := (List.range count).all (fun k=>sourceOK ⟨(first+k)%3213,by omega⟩)
theorem in_range {first count : Nat} (ok : checkRange first count=true) {i : Shape}
    (lo : first≤ i.val) (hi : i.val<first+count) : sourceOK i=true := by
  have addr : (⟨(first+(i.val-first))%3213,by omega⟩:Shape)=i := by ext;dsimp;omega
  simpa only [addr] using List.all_eq_true.mp ok (i.val-first) (List.mem_range.mpr (by omega))
def bandOK (i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) : Bool :=
  match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i with
  | none => true
  | some x=>match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x with
    | none=>false
    | some row=>if row.kind=3 ∧ threshold row<14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-27/100 then
      match family row with
      | none=>false | some e=>decide (14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-threshold row=band e)
      else true
set_option maxHeartbeats 2000000 in
theorem bands : ∀ i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id,bandOK i=true := by native_decide
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
