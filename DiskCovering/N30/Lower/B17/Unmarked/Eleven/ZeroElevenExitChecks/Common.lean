module

public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSingleExitChecks.Common

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenExitChecks.Common
open DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBaseTests
open DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas
open DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalRod
open DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSingleExitChecks.Common
open Rings.RingMesh
open Leaves.K9.LeafNineTariff
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def requestAt (rates : Array ZeroCapRows.Rate) (index : Book)
    (fs : Cells) (t1 t2 : ℚ) (caps : List Cell) (w : Code 11) : Bool :=
  let axes := (rotations 11).map fun s => (s, signature (movingWord w s))
  (requests index caps axes).any (available rates fs w t1 t2)

theorem requestAt_eq (rates : Array ZeroCapRows.Rate) (index : Book)
    (m : Fin 664) (w : Code 11) :
    requestAt rates index (eleven m) (fee m).1 (fee m).2 (capsList 11 (eleven m)) w =
      Three.ZeroThreeElevenPairs.requestArr rates index m w := by
  unfold requestAt Three.ZeroThreeElevenPairs.requestArr
  have hm : Three.ZeroThreeElevenPairs.modelTable.getD m.val (∅, 0, 0, []) =
      (eleven m, (fee m).1, (fee m).2, capsList 11 (eleven m)) := by
    unfold Three.ZeroThreeElevenPairs.modelTable
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left m.isLt, Option.getD_some]
  rw [hm]

theorem coupledAt_eq (m : Fin 664) (w : Code 11) :
    requestAt Three.ZeroThreeElevenCoupled.rowsArr Three.ZeroThreeElevenCoupled.index
        (eleven m) (fee m).1 (fee m).2 (capsList 11 (eleven m)) w =
      Three.ZeroThreeElevenCoupled.attempted m w := by
  rw [Three.ZeroThreeElevenCoupled.attempted_eq_fast]
  exact requestAt_eq Three.ZeroThreeElevenCoupled.rowsArr Three.ZeroThreeElevenCoupled.index m w

theorem pairsAt_eq (m : Fin 664) (w : Code 11) :
    requestAt Three.ZeroThreeElevenPairs.rowsArr Three.ZeroThreeElevenPairs.index
        (eleven m) (fee m).1 (fee m).2 (capsList 11 (eleven m)) w =
      Three.ZeroThreeElevenPairs.attempted m w := by
  rw [Three.ZeroThreeElevenPairs.attempted_eq_fast]
  exact requestAt_eq Three.ZeroThreeElevenPairs.rowsArr Three.ZeroThreeElevenPairs.index m w

def candidateAt (cellsM : List MarkedEars.MarkedLayout.Triangle) (w : Code 11)
    (s : Motion 11) (ss : List ZeroTerminalPrices.Selector) (tab : ZeroTerminalPrices.Table) : Bool :=
  let moved := ZeroTerminalRod.copyWord w s
  let rates := ZeroTerminalPrices.field (ZeroTerminalPrices.features moved cellsM) tab
  [false, true].any fun other => ss.any (ZeroElevenTerminal.paidFast moved cellsM rates other)

def terminalAt (cellsM : List MarkedEars.MarkedLayout.Triangle)
    (actions : List (Motion 11 × Bool))
    (bank : Option (List ZeroTerminalPrices.Selector × ZeroTerminalPrices.Table))
    (w : Code 11) : Bool :=
  match bank with
  | none => false
  | some (ss, tab) =>
    (ZeroElevenTerminal.preferred actions w).any fun (s, _) => candidateAt cellsM w s ss tab

private theorem mem_preferred_iff {actions : List (Motion 11 × Bool)} {w : Code 11}
    {p : Motion 11 × Bool} : p ∈ ZeroElevenTerminal.preferred actions w ↔ p ∈ actions := by
  unfold ZeroElevenTerminal.preferred
  dsimp only
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨k, a⟩, hka, rfl⟩
    rcases List.mem_append.mp hka with h1 | h2
    · obtain ⟨b, hb, hba⟩ := List.mem_map.mp (List.mem_filter.mp h1).1
      cases hba
      exact hb
    · obtain ⟨b, hb, hba⟩ := List.mem_map.mp (List.mem_filter.mp h2).1
      cases hba
      exact hb
  · intro hp
    let tag : Nat := signature (movingWord w p.1)
    have hmem : (tag, p) ∈ actions.map fun a => (signature (movingWord w a.1), a) :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    let low := (actions.map fun a => (signature (movingWord w a.1), a)).foldl (fun n a => min n a.1) (4^11)
    cases heq : (tag == low)
    · exact ⟨(tag, p), List.mem_append_right _ (List.mem_filter.mpr ⟨hmem, by dsimp only [bne]; rw [heq]; rfl⟩), rfl⟩
    · exact ⟨(tag, p), List.mem_append_left _ (List.mem_filter.mpr ⟨hmem, heq⟩), rfl⟩

theorem terminalAt_eq (m : Fin 664) (w : Code 11) :
    terminalAt (ZeroTerminalRod.cellsOf m) (ZeroElevenTerminal.symmetries m)
        (ZeroElevenTerminal.prepared m) w = ZeroElevenTerminal.attempted m w := by
  unfold terminalAt ZeroElevenTerminal.attempted
  dsimp only
  cases hbank : ZeroElevenTerminal.prepared m with
  | none => simp
  | some pair =>
    rcases pair with ⟨ss, tab⟩
    simp only [Option.any_some]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨⟨s, flip⟩, hmem, hcand⟩
      have hsym : (s, flip) ∈ ZeroElevenTerminal.symmetries m := mem_preferred_iff.mp hmem
      have hax : ZeroElevenTerminal.axis m s flip = true := by
        unfold ZeroElevenTerminal.symmetries at hsym
        exact (List.mem_filter.mp hsym).2
      refine ⟨(s, flip), hmem, ?_⟩
      unfold ZeroElevenTerminal.candidate
      rw [ite_eq_left hax]
      exact hcand
    · rintro ⟨⟨s, flip⟩, hmem, hcand⟩
      refine ⟨(s, flip), hmem, ?_⟩
      unfold ZeroElevenTerminal.candidate at hcand
      split at hcand
      · exact hcand
      · cases hcand

def terminalFast (m : Fin 664) (cellsM : List MarkedEars.MarkedLayout.Triangle)
    (actions : List (Motion 11 × Bool))
    (bank : Option (List ZeroTerminalPrices.Selector × ZeroTerminalPrices.Table))
    (w : Code 11) : Bool :=
  match bank with
  | none => false
  | some (ss, tab) =>
    (ZeroElevenTerminal.preferred actions w).any fun (s, b) =>
      if !ZeroElevenTerminal.axis m s b then false
      else
        let moved := ZeroTerminalRod.copyWord w s
        let rates := ZeroTerminalPrices.field (ZeroTerminalPrices.features moved cellsM) tab
        (fastTerminalFind moved cellsM rates ss).isSome

noncomputable section
theorem terminalFast_sound {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
    {hk : P.size = 11} {hb : M.diagram.B = 17} {hm : M.diagram.m = 30}
    {whole : originalBlock M.root = Q M.diagram}
    (hnone : ears M.diagram = 0)
    {m : Fin 664} {p : Motion 11} {w : Code 11} {inside : Fin 13 → Fin M.diagram.m}
    (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p (eleven m) inside)
    (S : Synchronized M P hk p whole w)
    (yes : terminalFast m (ZeroTerminalRod.cellsOf m) (ZeroElevenTerminal.symmetries m)
        (ZeroElevenTerminal.prepared m) w = true) : False := by
  unfold terminalFast at yes
  cases hbank : ZeroElevenTerminal.prepared m with
  | none => simp [hbank] at yes
  | some pair =>
    rcases pair with ⟨ss, tab⟩
    rw [hbank] at yes
    dsimp only at yes
    obtain ⟨⟨s, flip⟩, _, t⟩ := List.any_eq_true.mp yes
    dsimp only at t
    split at t
    · cases t
    · rename_i haxis
      have real : ZeroElevenTerminal.axis m s flip = true := by
        cases ha : ZeroElevenTerminal.axis m s flip <;> simp_all
      have source (g : MarkedEars.MarkedLayout.Triangle) (mem : g ∈ ZeroTerminalRod.cellsOf m) :
          pulled s flip g ∈ eleven m :=
        of_decide_eq_true (List.all_eq_true.mp real g mem)
      obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.mp t
      have hpin := fastTerminalFind_sound hpr
      exact ZeroTerminalRod.actual M P hk hb hm whole N S hnone s flip (ZeroTerminalRod.cellsOf m) source _ pr.2
        (ZeroElevenTerminal.pinCheck_sound _ _ _ pr.2 hpin)
end

def middlePred (m : Fin 664) (fs : Cells) (tax : ℚ × ℚ) (caps : List Cell)
    (pos : List (Fin 11) × List (Fin 11 × Bool)) (inner : Array Nat)
    (edges : List (Fin 13 × Fin 13)) (c : List Triangle)
    (rctx : RestoredCtx)
    (cellsM : List MarkedEars.MarkedLayout.Triangle)
    (actions : List (Motion 11 × Bool))
    (bank : Option (List ZeroTerminalPrices.Selector × ZeroTerminalPrices.Table))
    (w : Code 11) : Bool :=
  !ZeroElevenFastBase.localDegreesAt pos inner edges m w ||
    ZeroShortCap.rejected pos.2 w ||
    requestAt Three.ZeroThreeElevenCoupled.rowsArr Three.ZeroThreeElevenCoupled.index fs tax.1 tax.2 caps w ||
    requestAt Three.ZeroThreeElevenPairs.rowsArr Three.ZeroThreeElevenPairs.index fs tax.1 tax.2 caps w ||
    softAt fs tax.1 tax.2 caps w ||
    FullStars.FullStarFast.failsBareFast m (originalWord w) ||
    restoredPriorFast rctx w ||
    !ZeroElevenFan.possibleWith c fs w ||
    terminalFast m cellsM actions bank w ||
    restoredAt rctx w true ||
    terminalAt cellsM actions bank w

def middleSlice (m : Fin 664) (lo hi : Nat) : Bool :=
  let fs := eleven m
  let n := (shellCaps 11 fs).card
  if n < 2 ∨ 4 < n ∨ deep m = true then true else
  let tax := fee m
  let caps := capsList 11 fs
  let pos := positions m
  let inner := innerArr m
  let edges := adjEdges m
  let c := core m
  let rctx := mkRestoredCtx m fs c tax.2
  let cellsM := ZeroTerminalRod.cellsOf m
  let actions := ZeroElevenTerminal.symmetries m
  let bank := ZeroElevenTerminal.prepared m
  let pred := middlePred m fs tax caps pos inner edges c rctx cellsM actions bank
  ((ZeroElevenSearch.cachedEntries.drop lo).take (hi - lo)).all fun (v, k, r) =>
    ZeroElevenSearch.roleAvail r tax.1 tax.2 ||
      ZeroElevenNeutral.available tax.1 tax.2 k ||
      (rotations 11).all fun s => pred (ZeroElevenNecklaces.unfoldWord v s)

def middleFor (m : Fin 664) : Bool :=
  middleSlice m 0 7196

private theorem chunk_merge_mid {α : Type*} (xs : List α) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    (xs.drop a).take (b - a) ++ (xs.drop b).take (c - b) = (xs.drop a).take (c - a) := by
  have h1 : b - a + (c - b) = c - a := by omega
  have h2 : a + (b - a) = b := by omega
  rw [← h1, List.take_add, List.drop_drop, h2]

theorem middleSlice_merge {m : Fin 664} {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : middleSlice m a b = true) (h2 : middleSlice m b c = true) :
    middleSlice m a c = true := by
  unfold middleSlice at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  by_cases hskip : (shellCaps 11 (eleven m)).card < 2 ∨ 4 < (shellCaps 11 (eleven m)).card ∨ deep m = true
  · rw [ite_eq_left hskip]
  · rw [ite_eq_right hskip] at h1 h2 ⊢
    rw [← chunk_merge_mid ZeroElevenSearch.cachedEntries hab hbc, List.all_append, h1, h2]
    rfl

private theorem cachedEntries_len : ZeroElevenSearch.cachedEntries.length = 7196 := by
  unfold ZeroElevenSearch.cachedEntries
  rw [List.length_map, List.length_zip,
    ZeroElevenCachedNecklaces.cachedCandidates_length,
    ZeroElevenCachedNecklaces.cachedRoleIdxs_length]
  rfl

noncomputable section
theorem middleFor_excluded {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size = 11) (two : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card = 2)
    (hm : M.diagram.m = 30) (hb : M.diagram.B = 17) (whole : originalBlock M.root = Q M.diagram)
    (S : Classification.OriginalShape.Shape M P) (hnone : ears M.diagram = 0)
    (p : Whole.Eleven.ElevenCatalog.Placement) (lim : p.model.val < 664)
    (placed : Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M P hk two) p)
    (w : Whole.Eleven.ElevenWord.Code) (H : Whole.Eleven.ElevenWord.Synchronized M P hk p whole w)
    (deg : Whole.Eleven.ElevenWord.DegreeRules p.model w)
    (low : ∃ i, Whole.Eleven.ElevenWord.degree p.model w i ≤ 5)
    (atLeast : 2 ≤ (shellCaps 11 (eleven ⟨p.model.val, lim⟩)).card)
    (upper : (shellCaps 11 (eleven ⟨p.model.val, lim⟩)).card ≤ 4)
    (checked : middleFor ⟨p.model.val, lim⟩ = true) : False := by
  let m : Fin 664 := ⟨p.model.val, lim⟩
  have original := ZeroElevenBaseTests.deep_real M P hk two hm hb whole hnone p lim placed
  have hnot : ¬((shellCaps 11 (eleven m)).card < 2 ∨ 4 < (shellCaps 11 (eleven m)).card ∨ deep m = true) := by
    intro hbad
    rcases hbad with hlt | hgt | hdp
    · exact absurd hlt (Nat.not_lt.mpr atLeast)
    · exact absurd hgt (Nat.not_lt.mpr upper)
    · rw [original] at hdp
      exact Bool.false_ne_true hdp
  unfold middleFor middleSlice at checked
  dsimp only at checked
  rw [ite_eq_right hnot] at checked
  have hfull : (ZeroElevenSearch.cachedEntries.drop 0).take (7196 - 0) = ZeroElevenSearch.cachedEntries := by
    simp [List.take_of_length_le, cachedEntries_len]
  rw [hfull] at checked
  change ZeroElevenSearch.scanWith m (ZeroElevenNeutral.available (fee m).1 (fee m).2) _ = true at checked
  obtain ⟨v, vm, s, sm, e⟩ := ZeroElevenNecklaces.physical M P hk two hm hb whole S hnone p lim placed w H deg low
  have outer := Three.ZeroThreeElevenRoles.physical M P hk two hm hb whole S hnone p lim placed w H low
  have neutral := ZeroElevenNeutral.physical M P hk two hm hb whole S hnone p lim placed w H low
  have hit := ZeroElevenSearch.foundWith checked vm sm e outer neutral
  have hmid := (ZeroElevenFinalTrials.physical M P hk two hm hb whole S hnone p lim placed w H deg low).2
  unfold ZeroElevenFinalTrials.middle at hmid
  simp only [Bool.or_eq_false_iff] at hmid
  rcases hmid with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  have hpriorF : restoredPriorFast (mkRestoredCtx m (eleven m) (core m) (fee m).2) (ZeroElevenBase.word w) = false := by
    cases hp : restoredPriorFast (mkRestoredCtx m (eleven m) (core m) (fee m).2) (ZeroElevenBase.word w)
    · rfl
    · have ha := restoredPriorFast_implies_restoredAt hp
      rw [restoredAt_eq, h7] at ha
      exact absurd ha Bool.false_ne_true
  dsimp only [m] at hpriorF
  rw [ZeroElevenBaseTests.position_at] at h2
  unfold middlePred at hit
  rw [ZeroElevenFastBase.localDegreesAt_eq, coupledAt_eq, pairsAt_eq, softAt_eq,
    ZeroElevenFan.possibleWith_eq, terminalAt_eq, restoredAt_eq] at hit
  rw [h1, h2, h3, h4, h5, h6, hpriorF, h8, h9, h10] at hit
  simp only [Bool.false_or, Bool.or_false] at hit
  have N := DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.eleven_network M P whole hk two hm hb p lim placed
  have sync := ZeroElevenBase.sync M P hk whole p w H
  exact terminalFast_sound (hb := hb) (hm := hm) hnone N sync hit
end

end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenExitChecks.Common
