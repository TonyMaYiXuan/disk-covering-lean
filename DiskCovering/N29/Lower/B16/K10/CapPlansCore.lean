module

public import DiskCovering.N29.Lower.B16.K10.HighData
public import DiskCovering.N29.Lower.B16.K10.CapGeometry
meta import DiskCovering.N29.Lower.B16.K10.HighData
meta import DiskCovering.N29.Lower.B16.K10.CapGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
open DiskCovering.N29.Lower.Classification (arcTurnCap)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open DiskCovering.Energy.Schur.Exact.HermitianSchur Fin.NatCast

def quads (j : Shell) (mode : Fin 4) : List (Finset Site13) :=
  let a := shell13 j;let b:=shell13 (j+1);let c:=shell13 (j+2);let d:=shell13 (j+3)
  if mode=1 then [{a,b,c},{a,c,d}] else if mode=2 then [{a,b,d},{b,c,d}] else if mode=3 then
    [{10,a,b},{10,b,c},{10,c,d},{10,d,a}] else []
def corners (j : Shell) (mode : Fin 4) : List Nat :=
  let a:=j.val;let b:=(j+1).val;let c:=(j+2).val;let d:=(j+3).val
  if mode=1 then [a,b,c,a,c,d] else if mode=2 then [a,b,d,b,c,d] else if mode=3 then
    [10,a,b,10,b,c,10,c,d,10,d,a] else []
def chordLeg (j : Shell) (s : Leg) := s.a=shell j ∧ s.b=shell (j+3) ∧ s.costSq=4
instance (j s) : Decidable (chordLeg j s) := by unfold chordLeg;infer_instance
def capPatch (row : Row) (j : Shell) (mode : Fin 4) : Row := {row with
  tag:=corners j mode, legs:=row.legs.filter (fun s=> !decide (chordLeg j s))}
def capRate (mode : Fin 4) (k : Fin 4) : ℚ :=
  ![4,0,(if mode=3 then 10 else 12)*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap,14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-119/100] k
def capForm (w : List Nat) (j : Shell) (k : Fin 4) : Form :=
  ![quadForm 1 j,quadForm (-1) j,areaForm w 1++quadForm (-1) j,areaForm w 1] k
def capFee (row : Row) (j : Shell) (m : Fin 4) (G : Group) : Prop :=
  (isRadial G=true ∨ isAffine row.word G=true ∨ isArea row.word G=true) ∨
   ∃ k : Fin 4, (k=3 → m=3) ∧ capRate m k≤G.cap ∧ same G.terms (capForm row.word j k)
instance (row j m G) : Decidable (capFee row j m G) := by unfold capFee;infer_instance

def physicalCapRow (e : Family) (j : Shell) (m : Fin 4) (row : Row) : Prop :=
  row.word=word e ∧ row.kind=5 ∧ row.tag=[j.val,m.val] ∧
  rodsOK (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.annular (capPatch row j m))=true ∧ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.supports (capPatch row j m) ∧
  ∀ t∈row.groups.tail,capFee row j m t.1
instance (e j m row) : Decidable (physicalCapRow e j m row) := by unfold physicalCapRow;infer_instance

def coverage (row : Row) (e : Family) (j : Shell) (mode : Fin 4) : Bool :=
  let g:=fun i : Shell =>(word e).getD i.val 0
  if DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.forbidden g j (j+3) then true else
    let c := capRow e j 0 <|> capRow e j mode
    match c with
    | none => decide (mode=3 ∧ 14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-119/100≤threshold row)
    | some p => match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup p with
      | none => false
      | some sheet => decide (physicalCapRow e j (if (capRow e j 0).isSome then 0 else mode) sheet)
def family (row : Row) : Option Family := (List.finRange 33).find? (fun e=>decide (word e=row.word))
def testCap (i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) : Bool :=
  match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i with
  | none=>true
  | some x=>match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x with
    | none=>false
    | some row=>if row.kind=3 ∧ threshold row<14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-27/100 then
      match family row with
      | none=>false
      | some e=>decide (row.word=word e ∧ 14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-2≤threshold row ∧
          (∀ (f : Bool) (a j k : Shell),let g:=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) f a
            g (pose x f a j)=(word e).getD j.val 0 ∧ (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.forbidden (fun z : Shell=>(word e).getD z.val 0) j k →
              DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.forbidden g (pose x f a j) (pose x f a k))) ∧
          ∀ (j : Shell) (m : Fin 4),m≠0 → coverage row e j m=true)
      else true

section
open Residual.Bridge.Receiver.BridgeLeaf (steps turnLimit)

private def mkBlockThunk (p : DiskCovering.Exact.Certificate.CompactStream.Payload) : Thunk (Array Row) :=
  Thunk.mk fun _ => ((DiskCovering.Exact.Certificate.CompactStream.parse p readRows).getD []).toArray

private theorem mkBlockThunk_get (p : DiskCovering.Exact.Certificate.CompactStream.Payload) :
    (mkBlockThunk p).get = ((DiskCovering.Exact.Certificate.CompactStream.parse p readRows).getD []).toArray := rfl

@[no_expose] private def blockThunks : Array (Thunk (Array Row)) :=
  Array.ofFn fun b : Block => mkBlockThunk (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.payload b)

private theorem blockThunks_size : blockThunks.size = blockCount := by
  simp [blockThunks]

private def fastLookup (blks : Array (Thunk (Array Row))) (hsz : blks.size = blockCount)
    (b : Block) (slot : Nat) : Option Row :=
  ((blks[b.val]'(by rw [hsz]; exact b.isLt)).get)[slot]?

private theorem fastLookup_eq (b : Block) (slot : Nat) :
    fastLookup blockThunks blockThunks_size b slot = (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.directory.get b)[slot]? := by
  unfold fastLookup blockThunks DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.directory
  rw [Array.getElem_ofFn, mkBlockThunk_get]
  have hget : ∀ (v : Vector (List Row) blockCount) (c : Block), v.get c = v[c.val] := fun _ _ => rfl
  rw [hget, Vector.getElem_ofFn, List.getElem?_toArray]

private def badSpan (d ca cb : Nat) : Bool :=
  let w := ca + cb
  (7 + ca + 16 - d) % 16 ≤ w || (8 + ca + 16 - d) % 16 ≤ w || (9 + ca + 16 - d) % 16 ≤ w

private theorem pairBad_iff (a b : Hand) :
    (let s := steps a b; 7 ≤ s && s ≤ 9) = true ↔
      a ≠ b ∧ (turnLimit true < (steps a b:ℚ)*arcTurnCap ∧ (steps a b:ℚ)*arcTurnCap < 1-turnLimit true) ∧
      (turnLimit true < (steps b a:ℚ)*arcTurnCap ∧ (steps b a:ℚ)*arcTurnCap < 1-turnLimit true) := by
  revert a b; native_decide

private theorem badSpan_iff_aux (sa sb : Hand) (ca cb : Fin 6) :
    badSpan (steps sa sb) ca.val cb.val = true ↔
      ∃ u v : Fin 6, u.val ≤ ca.val ∧ v.val ≤ cb.val ∧
        let s := steps (sa + (u.val : Hand) - 1) (sb + (v.val : Hand) - 1)
        7 ≤ s && s ≤ 9 := by
  revert sa sb ca cb; native_decide

private theorem forbiddenFast_iff (g : Shell → Nat) (j k : Shell) :
    badSpan (steps (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g j) (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g k)) (min 5 (g j + 1)) (min 5 (g k + 1)) = true ↔
      DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.forbidden g j k := by
  let ca : Fin 6 := ⟨min 5 (g j + 1), by omega⟩
  let cb : Fin 6 := ⟨min 5 (g k + 1), by omega⟩
  change badSpan (steps (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g j) (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g k)) ca.val cb.val = true ↔ _
  rw [badSpan_iff_aux (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g j) (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g k) ca cb]
  unfold DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.forbidden DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.rimHand
  constructor <;> rintro ⟨u, v, hu, hv, hrest⟩
  · refine ⟨u, v, hu.trans (Nat.min_le_right _ _), hv.trans (Nat.min_le_right _ _), (pairBad_iff _ _).mp hrest⟩
  · refine ⟨u, v, Nat.le_min.mpr ⟨Nat.le_of_lt_succ u.isLt, hu⟩, Nat.le_min.mpr ⟨Nat.le_of_lt_succ v.isLt, hv⟩, (pairBad_iff _ _).mpr hrest⟩

private def eStarts : Vector (Vector Hand 10) 33 :=
  Vector.ofFn fun e : Family => Vector.ofFn fun j : Shell =>
    DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (fun z : Shell => (word e).getD z.val 0) j

private def eCaps : Vector (Vector Nat 10) 33 :=
  Vector.ofFn fun e : Family => Vector.ofFn fun j : Shell =>
    min 5 ((word e).getD j.val 0 + 1)

private def physicalCapRowFast (e : Family) (j : Shell) (m : Fin 4) (row : Row) : Bool :=
  (row.word == word e) && (row.kind == 5) && (row.tag == [j.val, m.val]) &&
  rodsOK (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.annular (capPatch row j m)) &&
  decide (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.supports (capPatch row j m)) &&
  row.groups.tail.all (fun t => decide (capFee row j m t.1))

private theorem physicalCapRow_of_fast (e : Family) (j : Shell) (m : Fin 4) (row : Row)
    (h : physicalCapRowFast e j m row = true) : physicalCapRow e j m row := by
  unfold physicalCapRowFast at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun t ht => h6 t ht⟩

private def checkCapEntry (blks : Array (Thunk (Array Row))) (hsz : blks.size = blockCount)
    (e : Family) (j : Shell) (m : Fin 4) : Bool :=
  match capRow e j m with
  | none => true
  | some p =>
    match fastLookup blks hsz p.block p.slot with
    | none => false
    | some sheet => physicalCapRowFast e j m sheet

@[no_expose] private def testAllCapSheets : Bool :=
  let blks := blockThunks
  let esAll := eStarts
  let ecAll := eCaps
  (List.finRange 33).all fun e =>
    let es := esAll[e.val]
    let ec := ecAll[e.val]
    (List.finRange 10).all fun j =>
      let j3 := j + 3
      if badSpan (steps (es[j.val]) (es[j3.val])) (ec[j.val]) (ec[j3.val]) then true
      else
        match capRow e j 0 with
        | some p =>
          match fastLookup blks blockThunks_size p.block p.slot with
          | none => false
          | some sheet => physicalCapRowFast e j 0 sheet
        | none =>
          (List.finRange 4).all fun m =>
            if m == 0 then true else checkCapEntry blks blockThunks_size e j m

private theorem cap_sheets_checked : testAllCapSheets = true := by native_decide

private theorem cap_sheet_ok (e : Family) (j : Shell) (m : Fin 4) (hm : m ≠ 0)
    (hforb : ¬ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.forbidden (fun z : Shell => (word e).getD z.val 0) j (j + 3))
    {p : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.Choice} (hcap : (capRow e j 0 <|> capRow e j m) = some p) :
    ∃ sheet, DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup p = some sheet ∧
      physicalCapRow e j (if (capRow e j 0).isSome then 0 else m) sheet := by
  have he := List.all_eq_true.mp cap_sheets_checked e (List.mem_finRange e)
  have hj := List.all_eq_true.mp he j (List.mem_finRange j)
  dsimp only [eStarts, eCaps] at hj
  simp only [Vector.getElem_ofFn, Fin.eta] at hj
  have hnb : badSpan (steps (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (fun z : Shell => (word e).getD z.val 0) j)
      (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (fun z : Shell => (word e).getD z.val 0) (j + 3)))
      (min 5 ((word e).getD j.val 0 + 1)) (min 5 ((word e).getD (j + 3).val 0 + 1)) ≠ true := by
    intro hb
    exact hforb ((forbiddenFast_iff (fun z : Shell => (word e).getD z.val 0) j (j + 3)).mp hb)
  rw [ite_eq_right hnb] at hj
  cases hc0 : capRow e j 0 with
  | some p0 =>
    rw [hc0] at hcap hj
    dsimp only at hj
    have hp : p0 = p := Option.some.inj hcap
    subst hp
    simp only [Option.isSome_some, ↓reduceIte]
    have hlkEq : fastLookup blockThunks blockThunks_size p0.block p0.slot = DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup p0 :=
      fastLookup_eq p0.block p0.slot
    rw [hlkEq] at hj
    cases hlk : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup p0 with
    | none => simp [hlk] at hj
    | some sheet =>
      simp only [hlk] at hj
      exact ⟨sheet, rfl, physicalCapRow_of_fast e j 0 sheet hj⟩
  | none =>
    rw [hc0] at hcap hj
    dsimp only at hj
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have hcm : capRow e j m = some p := hcap
    have hmAll := List.all_eq_true.mp hj m (List.mem_finRange m)
    have hm0 : (m == 0) = false := beq_false_of_ne hm
    rw [hm0] at hmAll
    simp only [Bool.false_eq_true, ↓reduceIte, checkCapEntry, hcm] at hmAll
    have hlkEq : fastLookup blockThunks blockThunks_size p.block p.slot = DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup p :=
      fastLookup_eq p.block p.slot
    rw [hlkEq] at hmAll
    cases hlk : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup p with
    | none => simp [hlk] at hmAll
    | some sheet =>
      simp only [hlk] at hmAll
      exact ⟨sheet, rfl, physicalCapRow_of_fast e j m sheet hmAll⟩

private theorem coverage_of_none_check (row : Row) (e : Family) (j : Shell) (m : Fin 4)
    (hm : m ≠ 0)
    (hcheck : (if badSpan (steps ((eStarts[e.val])[j.val]) ((eStarts[e.val])[(j + 3).val]))
          ((eCaps[e.val])[j.val]) ((eCaps[e.val])[(j + 3).val]) then true
        else match capRow e j 0 <|> capRow e j m with
          | some _ => true
          | none => decide (m = 3 ∧ 14 * DiskCovering.N29.Lower.Classification.OriginalArea.faceCap - 119 / 100 ≤ threshold row)) = true) :
    coverage row e j m = true := by
  unfold coverage
  dsimp only [eStarts, eCaps] at hcheck
  simp only [Vector.getElem_ofFn, Fin.eta] at hcheck
  by_cases hforb : badSpan (steps (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (fun z : Shell => (word e).getD z.val 0) j)
      (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (fun z : Shell => (word e).getD z.val 0) (j + 3)))
      (min 5 ((word e).getD j.val 0 + 1)) (min 5 ((word e).getD (j + 3).val 0 + 1)) = true
  · have hfg := (forbiddenFast_iff (fun z : Shell => (word e).getD z.val 0) j (j + 3)).mp hforb
    simp only [hfg, ↓reduceIte]
  · rw [ite_eq_right hforb] at hcheck
    have hfg : ¬ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.forbidden (fun z : Shell => (word e).getD z.val 0) j (j + 3) := by
      rwa [← forbiddenFast_iff]
    rw [ite_eq_right hfg]
    cases hcap : capRow e j 0 <|> capRow e j m with
    | none =>
      rw [hcap] at hcheck
      exact hcheck
    | some p =>
      obtain ⟨sheet, hlk, hphys⟩ := cap_sheet_ok e j m hm hfg hcap
      simp only [hlk, decide_eq_true hphys]

@[no_expose] private def testCapAt (blks : Array (Thunk (Array Row))) (hsz : blks.size = blockCount)
    (esAll : Vector (Vector Hand 10) 33) (ecAll : Vector (Vector Nat 10) 33)
    (i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) : Bool :=
  match DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i with
  | none => true
  | some x =>
    match fastLookup blks hsz x.block x.slot with
    | none => false
    | some row =>
      if row.kind = 3 ∧ threshold row < 14 * DiskCovering.N29.Lower.Classification.OriginalArea.faceCap - 27 / 100 then
        match family row with
        | none => false
        | some e =>
          let we := word e
          let es := esAll[e.val]
          let ec := ecAll[e.val]
          let wi := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i
          (row.word == we) &&
          (decide (14 * DiskCovering.N29.Lower.Classification.OriginalArea.faceCap - 2 ≤ threshold row)) &&
          ([false, true].all fun f => (List.finRange 10).all fun a =>
            let g := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw wi f a
            let gs := Vector.ofFn fun j : Shell => DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g j
            let gc := Vector.ofFn fun j : Shell => min 5 (g j + 1)
            (List.finRange 10).all fun j =>
              let pj := pose x f a j
              g pj == we.getD j.val 0 &&
              (List.finRange 10).all fun k =>
                if badSpan (steps (es[j.val]) (es[k.val])) (ec[j.val]) (ec[k.val]) then
                  let pk := pose x f a k
                  badSpan (steps (gs[pj.val]) (gs[pk.val])) (gc[pj.val]) (gc[pk.val])
                else true) &&
          ((List.finRange 10).all fun j => (List.finRange 4).all fun m =>
            if m == 0 then true else
              if badSpan (steps (es[j.val]) (es[(j + 3).val])) (ec[j.val]) (ec[(j + 3).val]) then true
              else match capRow e j 0 <|> capRow e j m with
                | some _ => true
                | none => decide (m = 3 ∧ 14 * DiskCovering.N29.Lower.Classification.OriginalArea.faceCap - 119 / 100 ≤ threshold row))
      else true

@[no_expose] def testCapShard (k : Fin 16) : Bool :=
  let blks := blockThunks
  let esAll := eStarts
  let ecAll := eCaps
  (List.finRange 1652).all fun i =>
    if i.val % 16 == k.val then testCapAt blks blockThunks_size esAll ecAll i else true

theorem cap_plans_of_shard (k : Fin 16) (ok : testCapShard k = true) :
    ∀ i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id, i.val % 16 = k.val → testCap i = true := by
  unfold testCapShard at ok
  intro i hik
  have hi := List.all_eq_true.mp ok i (List.mem_finRange i)
  have hikb : (i.val % 16 == k.val) = true := beq_iff_eq.mpr hik
  simp only [hikb, ↓reduceIte] at hi
  unfold testCapAt at hi
  unfold testCap
  cases hent : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i with
  | none => rfl
  | some x =>
    simp only [hent] at hi ⊢
    have hsrcEq : fastLookup blockThunks blockThunks_size x.block x.slot = DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x :=
      fastLookup_eq x.block x.slot
    rw [hsrcEq] at hi
    cases hsrc : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x with
    | none => simp [hsrc] at hi
    | some row =>
      simp only [hsrc] at hi ⊢
      split_ifs with hcond
      · simp only [hcond, and_self, ↓reduceIte] at hi
        cases hfam : family row with
        | none => simp [hfam] at hi
        | some e =>
          simp only [hfam] at hi
          cases hweq : (row.word == word e)
          · rw [hweq] at hi; simp at hi
          · cases hthr : decide (14 * DiskCovering.N29.Lower.Classification.OriginalArea.faceCap - 2 ≤ threshold row)
            · rw [hweq, hthr] at hi; simp at hi
            · cases htrans : ([false, true].all fun f => (List.finRange 10).all fun a =>
                  let g := DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) f a
                  let gs := Vector.ofFn fun j : Shell => DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start g j
                  let gc := Vector.ofFn fun j : Shell => min 5 (g j + 1)
                  (List.finRange 10).all fun j =>
                    let pj := pose x f a j
                    g pj == (word e).getD j.val 0 &&
                    (List.finRange 10).all fun k =>
                      if badSpan (steps ((eStarts[e.val])[j.val]) ((eStarts[e.val])[k.val]))
                          ((eCaps[e.val])[j.val]) ((eCaps[e.val])[k.val]) then
                        let pk := pose x f a k
                        badSpan (steps (gs[pj.val]) (gs[pk.val])) (gc[pj.val]) (gc[pk.val])
                      else true)
              · rw [hweq, hthr, htrans] at hi; simp at hi
              · rw [hweq, hthr, htrans] at hi
                simp only [Bool.true_and] at hi
                refine decide_eq_true ⟨beq_iff_eq.mp hweq, of_decide_eq_true hthr, ?_, ?_⟩
                · intro f a j k
                  have hf := List.all_eq_true.mp htrans f (by cases f <;> simp)
                  have ha := List.all_eq_true.mp hf a (List.mem_finRange a)
                  have hj := List.all_eq_true.mp ha j (List.mem_finRange j)
                  cases hj1 : (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) f a (pose x f a j) == (word e).getD j.val 0)
                  · dsimp only at hj; rw [hj1] at hj; simp at hj
                  · dsimp only at hj
                    rw [hj1] at hj
                    refine ⟨beq_iff_eq.mp hj1, fun hk => ?_⟩
                    have hkAll := List.all_eq_true.mp hj k (List.mem_finRange k)
                    have hforbE : badSpan (steps (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (fun z : Shell => (word e).getD z.val 0) j)
                          (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.start (fun z : Shell => (word e).getD z.val 0) k))
                        (min 5 ((word e).getD j.val 0 + 1)) (min 5 ((word e).getD k.val 0 + 1)) = true :=
                      (forbiddenFast_iff (fun z : Shell => (word e).getD z.val 0) j k).mpr hk
                    dsimp only [eStarts, eCaps] at hkAll
                    simp only [Vector.getElem_ofFn, Fin.eta] at hkAll
                    rw [hforbE] at hkAll
                    simp only [↓reduceIte] at hkAll
                    exact (forbiddenFast_iff _ (pose x f a j) (pose x f a k)).mp hkAll
                · intro j m hm
                  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
                  have hmAll := List.all_eq_true.mp hj m (List.mem_finRange m)
                  have hm0 : (m == 0) = false := beq_false_of_ne hm
                  rw [hm0] at hmAll
                  simp only [Bool.false_eq_true, ↓reduceIte] at hmAll
                  exact coverage_of_none_check row e j m hm hmAll
      · rfl

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
