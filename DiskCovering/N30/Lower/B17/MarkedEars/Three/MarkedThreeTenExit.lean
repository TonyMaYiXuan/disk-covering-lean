module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedSixCap
public import DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapCheck
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.TerminalBoxes.EarThreeTerminalRanges
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.TerminalBoxes.EarThreeTerminalBoxes
public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.TerminalBoxes.EarThreeTerminalExplicit
meta import DiskCovering.N30.Lower.B17.MarkedEars.MarkedSixCap
meta import DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapCheck
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.TerminalBoxes.EarThreeTerminalRanges
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.TerminalBoxes.EarThreeTerminalBoxes
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.TerminalBoxes.EarThreeTerminalExplicit

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeTenExit
open DiskCovering.Geometry.Basic (length)
open Rings.RingMesh Caps.MarkedCapMarket Bare.MarkedBarePlan DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeCentral Unmarked.ZeroTaxAtlas Unmarked.ZeroTaxPhysical
open Unmarked.Model.ZeroBoxRows Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.B17.BareCollar DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier

def rates := Certificates.Three.Taxes.EarThreeTaxes.rows.toArray
def index := Caps.MarkedCapMarket.index Certificates.Three.Taxes.EarThreeTaxes.rows
def offered (fs : Cells) (s : Motion 10) (v : List Nat) :=
  let w:=digits (k:=10) v
  ((index.getD (spelling w) []).any (fun i=>rates[i]?.any (DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeLayer.available fs s w)))
def boxTable := Certificates.Three.TerminalBoxes.EarThreeTerminalBoxes.rows.toArray
def batch (m : Fin 1976) (fs : Cells) (ts : List Triangle) : List Box :=
  let key:=locator m fs ts
  match Certificates.Three.TerminalBoxes.EarThreeTerminalRanges.rows.find? (fun a=>a.1==key) with
  | none=>[]
  | some (_,i,n,j,count) =>
    if j+count≤Certificates.Three.TerminalBoxes.EarThreeTerminalExplicit.rows.length then (boxTable.extract i (i+n)).toList else []

def needed (fs : Cells) (s : Motion 10) (v : List Nat) :=
  let w:=digits (k:=10) v
  !offered fs s v && decide (DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.feasible fs s w) && !DiskCovering.N30.Lower.B17.MarkedEars.MarkedSixCap.test fs s w

def sweep (m : Fin 1976) (fs : Cells) (s : Motion 10) :=
  let rest:=DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeFront.remainder.filter (needed fs s)
  if rest.isEmpty then true else
    let ts:=fsAt fs s
    let bs:=(batch m fs ts).filter (Bare.MarkedBareBox.check ts)
    rest.all (fun v=>bs.any (accepts ts v))

def eligible (m : Fin 1976) :=
  let fs:=Unmarked.ZeroTaxAtlas.ten m
  DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.licit 10 fs ∧ joint (find 10 fs)<277/100
instance (m : Fin 1976) : Decidable (eligible m):=by unfold eligible;infer_instance

def verified (m : Fin 1976) :=
  if eligible m then (Unmarked.ZeroMarket.rotations 10).all (sweep m (Unmarked.ZeroTaxAtlas.ten m)) else true

def remPrepared : List (List Nat × Code 10 × Array Nat × List Nat × Bool × Bool) :=
  DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeFront.remainder.map fun v =>
    let w := digits (k := 10) v
    (v, w, Array.ofFn (fun i : Fin 10 => widthAt w i + 1), index.getD (spelling w) [],
      DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeLayer.reversible w,
      decide (walked w 9 = 15 ∧ walked w 2 = 4))

def tipArr (fs : Cells) (s : Motion 10) : Array Bool :=
  Array.ofFn fun j : Fin 10 => decide (DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket.shellCell s j.val ∈ fs)

def hasTip (fs : Cells) (s : Motion 10) (ta : Array Bool) (tip : Nat) : Bool :=
  if tip = 0 then true
  else if tip - 1 < 10 then ta.getD (tip - 1) false
  else decide (DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket.shellCell s (tip - 1) ∈ fs)

private theorem hasTip_eq (fs : Cells) (s : Motion 10) (tip : Nat) :
    hasTip fs s (tipArr fs s) tip =
      decide (tip = 0 ∨ DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket.shellCell s (tip - 1) ∈ fs) := by
  unfold hasTip
  split_ifs with h0 h1
  · simp [h0]
  · unfold tipArr
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left h1, Option.getD_some]
    simp [h0]
  · simp [h0]

def fitsFast (fs : Cells) (b h : ℚ) (s : Motion 10) (ta : Array Bool) (w : Code 10)
    (r : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price) : Bool :=
  DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.fits w r &&
    hasTip fs s ta r.tip &&
    decide ((r.baseTax : ℚ) / r.taxUnit ≤ b ∧ (r.collarTax : ℚ) / r.taxUnit ≤ h)

private theorem fitsFast_eq (fs : Cells) (s : Motion 10) (w : Code 10)
    (r : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price) :
    fitsFast fs (debit (bare (find 10 fs)).val) (joint (find 10 fs)) s (tipArr fs s) w r =
      DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket.fits fs s w r := by
  unfold fitsFast DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket.fits
  rw [hasTip_eq, Bool.and_assoc]
  congr 1

def sweepFast (m : Fin 1976) (fs : Cells) (b h : ℚ) (deg : Array Nat) (edges : List (Fin 13 × Fin 13))
    (rd : Caps.MarkedCapFast.RotData 10) : Bool :=
  let taF := tipArr fs rd.motion
  let sRev := DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip rd.motion
  let taB := tipArr fs sRev
  let tip0 := taF.getD 0 false
  let rest := remPrepared.filterMap fun (v, w, widths, cands, wRev, wSix) =>
    if Caps.MarkedCapFast.feasibleFast (k := 10) deg edges rd.invArr widths &&
       !(tip0 && wSix) &&
       !(cands.any (fun i => rates[i]?.any (fun r =>
         fitsFast fs b h rd.motion taF w r || (wRev && fitsFast fs b h sRev taB w r)))) then
      some v
    else none
  if rest.isEmpty then true else
    let ts := fsAt fs rd.motion
    let bs := (batch m fs ts).filter (Bare.MarkedBareBox.check ts)
    rest.all (fun v => bs.any (accepts ts v))

private theorem sweepFast_eq (m : Fin 1976) (fs : Cells) (s : Motion 10) :
    sweepFast m fs (debit (bare (find 10 fs)).val) (joint (find 10 fs))
      (Caps.MarkedCapFast.degTable fs) (Caps.MarkedCapFast.linkEdges fs)
      (Caps.MarkedCapFast.mkRot s) = sweep m fs s := by
  have htip0 : (tipArr fs s).getD 0 false =
      decide (DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket.shellCell s 0 ∈ fs) := by
    unfold tipArr
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left (by decide : 0 < 10), Option.getD_some]
  have hcond (v : List Nat) :
      (Caps.MarkedCapFast.feasibleFast (k := 10) (Caps.MarkedCapFast.degTable fs)
          (Caps.MarkedCapFast.linkEdges fs) (Caps.MarkedCapFast.mkRot s).invArr
          (Array.ofFn (fun i : Fin 10 => widthAt (digits (k := 10) v) i + 1)) &&
        !((tipArr fs s).getD 0 false &&
          decide (walked (digits (k := 10) v) 9 = 15 ∧ walked (digits (k := 10) v) 2 = 4)) &&
        !((index.getD (spelling (digits (k := 10) v)) []).any (fun i => rates[i]?.any (fun r =>
          fitsFast fs (debit (bare (find 10 fs)).val) (joint (find 10 fs)) s (tipArr fs s) (digits (k := 10) v) r ||
          (DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeLayer.reversible (digits (k := 10) v) &&
            fitsFast fs (debit (bare (find 10 fs)).val) (joint (find 10 fs))
              (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s)
              (tipArr fs (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s)) (digits (k := 10) v) r))))) =
        needed fs s v := by
    have hfeas := Caps.MarkedCapFast.feasibleFast_eq (k := 10) fs s (digits (k := 10) v)
    have hsix : ((tipArr fs s).getD 0 false &&
        decide (walked (digits (k := 10) v) 9 = 15 ∧ walked (digits (k := 10) v) 2 = 4)) =
        DiskCovering.N30.Lower.B17.MarkedEars.MarkedSixCap.test fs s (digits (k := 10) v) := by
      rw [htip0]
      unfold DiskCovering.N30.Lower.B17.MarkedEars.MarkedSixCap.test
      apply Bool.eq_iff_iff.mpr
      simp
    have havail : (fun r => fitsFast fs (debit (bare (find 10 fs)).val) (joint (find 10 fs)) s (tipArr fs s) (digits (k := 10) v) r ||
        (DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeLayer.reversible (digits (k := 10) v) &&
          fitsFast fs (debit (bare (find 10 fs)).val) (joint (find 10 fs))
            (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s)
            (tipArr fs (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s)) (digits (k := 10) v) r)) =
        DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeLayer.available fs s (digits (k := 10) v) := by
      funext r
      rw [fitsFast_eq, fitsFast_eq]
      rfl
    unfold Caps.MarkedCapFast.mkRot needed offered
    dsimp only
    rw [hfeas, hsix, havail]
    cases decide (DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.feasible fs s (digits (k := 10) v)) <;>
      cases DiskCovering.N30.Lower.B17.MarkedEars.MarkedSixCap.test fs s (digits (k := 10) v) <;>
      cases ((index.getD (spelling (digits (k := 10) v)) []).any
        (fun i => rates[i]?.any (DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeLayer.available fs s (digits (k := 10) v)))) <;>
      rfl
  have hgen (xs : List (List Nat)) :
      (xs.map fun v =>
        let w := digits (k := 10) v
        (v, w, Array.ofFn (fun i : Fin 10 => widthAt w i + 1), index.getD (spelling w) [],
          DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeLayer.reversible w,
          decide (walked w 9 = 15 ∧ walked w 2 = 4))).filterMap
        (fun (v, w, widths, cands, wRev, wSix) =>
          if Caps.MarkedCapFast.feasibleFast (k := 10) (Caps.MarkedCapFast.degTable fs)
               (Caps.MarkedCapFast.linkEdges fs) (Caps.MarkedCapFast.mkRot s).invArr widths &&
             !((tipArr fs s).getD 0 false && wSix) &&
             !(cands.any (fun i => rates[i]?.any (fun r =>
               fitsFast fs (debit (bare (find 10 fs)).val) (joint (find 10 fs)) s (tipArr fs s) w r ||
               (wRev && fitsFast fs (debit (bare (find 10 fs)).val) (joint (find 10 fs))
                 (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s)
                 (tipArr fs (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s)) w r)))) then
            some v else none) = xs.filter (needed fs s) := by
    rw [List.filterMap_map]
    have hfg : ((fun (p : List Nat × Code 10 × Array Nat × List Nat × Bool × Bool) =>
        match p with
        | (v, w, widths, cands, wRev, wSix) =>
          if Caps.MarkedCapFast.feasibleFast (k := 10) (Caps.MarkedCapFast.degTable fs)
               (Caps.MarkedCapFast.linkEdges fs) (Caps.MarkedCapFast.mkRot s).invArr widths &&
             !((tipArr fs s).getD 0 false && wSix) &&
             !(cands.any (fun i => rates[i]?.any (fun r =>
               fitsFast fs (debit (bare (find 10 fs)).val) (joint (find 10 fs)) s (tipArr fs s) w r ||
               (wRev && fitsFast fs (debit (bare (find 10 fs)).val) (joint (find 10 fs))
                 (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s)
                 (tipArr fs (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s)) w r)))) then
            some v else none) ∘ fun v =>
        let w := digits (k := 10) v
        (v, w, Array.ofFn (fun i : Fin 10 => widthAt w i + 1), index.getD (spelling w) [],
          DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeLayer.reversible w,
          decide (walked w 9 = 15 ∧ walked w 2 = 4))) =
      fun v => if needed fs s v = true then some v else none := by
      funext v; simp only [Function.comp_apply, hcond v]
    rw [hfg]
    induction xs with
    | nil => rfl
    | cons v vs ih =>
      simp only [List.filterMap_cons, List.filter_cons, ih]
      cases needed fs s v <;> rfl
  have hrest : remPrepared.filterMap
      (fun (v, w, widths, cands, wRev, wSix) =>
        if Caps.MarkedCapFast.feasibleFast (k := 10) (Caps.MarkedCapFast.degTable fs)
             (Caps.MarkedCapFast.linkEdges fs) (Caps.MarkedCapFast.mkRot s).invArr widths &&
           !((tipArr fs s).getD 0 false && wSix) &&
           !(cands.any (fun i => rates[i]?.any (fun r =>
             fitsFast fs (debit (bare (find 10 fs)).val) (joint (find 10 fs)) s (tipArr fs s) w r ||
             (wRev && fitsFast fs (debit (bare (find 10 fs)).val) (joint (find 10 fs))
               (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s)
               (tipArr fs (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s)) w r)))) then
          some v else none) =
      DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeFront.remainder.filter (needed fs s) :=
    hgen DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeFront.remainder
  unfold sweepFast sweep
  have hmot : (Caps.MarkedCapFast.mkRot s).motion = s := rfl
  dsimp only
  rw [hmot, hrest]

def verifiedFast (m : Fin 1976) : Bool :=
  let fs := Unmarked.ZeroTaxAtlas.ten m
  let rk := find 10 fs
  let h := joint rk
  if decide (DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.licit 10 fs ∧ h < 277 / 100) then
    let b := debit (bare rk).val
    let deg := Caps.MarkedCapFast.degTable fs
    let edges := Caps.MarkedCapFast.linkEdges fs
    Caps.MarkedCapFast.rots10.all (sweepFast m fs b h deg edges)
  else true

private theorem list_all_congr {α : Type _} (l : List α) {p q : α → Bool} (h : ∀ x, p x = q x) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.all_cons, h a, ih]

private theorem verifiedFast_eq (m : Fin 1976) : verifiedFast m = verified m := by
  by_cases h : eligible m
  · have hd : decide (DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.licit 10 (Unmarked.ZeroTaxAtlas.ten m) ∧
        joint (find 10 (Unmarked.ZeroTaxAtlas.ten m)) < 277 / 100) = true := decide_eq_true h
    unfold verifiedFast verified
    dsimp only
    rw [hd]; simp only [ite_true, ite_eq_left h]
    unfold Caps.MarkedCapFast.rots10
    rw [List.all_map]
    refine list_all_congr (Unmarked.ZeroMarket.rotations 10) fun s => ?_
    rw [Function.comp_apply]
    exact sweepFast_eq m (Unmarked.ZeroTaxAtlas.ten m) s
  · have hd : decide (DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.licit 10 (Unmarked.ZeroTaxAtlas.ten m) ∧
        joint (find 10 (Unmarked.ZeroTaxAtlas.ten m)) < 277 / 100) = false := decide_eq_false h
    unfold verifiedFast verified
    dsimp only
    rw [hd]; simp only [Bool.false_eq_true, ite_false, ite_eq_right h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem exhaustiveFast : ∀ m : Fin 1976, verifiedFast m = true := by native_decide

private theorem exhaustive : ∀ m : Fin 1976, verified m = true := fun m => by
  rw [← verifiedFast_eq]; exact exhaustiveFast m

private theorem size : ∀m : Fin 1976,(Unmarked.ZeroTaxAtlas.ten m).card=14:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=10) (hm:M.diagram.m=30) (hb:M.diagram.B=17) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hk hm hb whole in
/-- The marked, low-degree ten-shell branch, including every cap count and all allowed widths. -/
theorem excluded (three:(deepSites M.diagram.center).card=3) (S:Classification.OriginalShape.Shape M P) (ear:ears D=1)
    (low:∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5) : False:=by
  obtain ⟨m,p,v,A,q,w,H,tag,inWords⟩:=DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeFront.physical M P hk hm hb whole three S ear low
  let fs:=Unmarked.ZeroTaxAtlas.ten m
  let u:=Whole.Ten.TenLowMount.motion p
  let s:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative u q
  let ws:=spelling w
  let ts:=fsAt fs s
  let N:=Unmarked.ZeroTaxOriginal.ten_network M P whole hk three A
  have sites:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relabel u q
  have outer:=Rings.RingMesh.mesh M P hk hb q whole H ear.le
  have eq:digits (k:=10) ws=w:=decode_spelling tag
  have taxes:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedJointLimit.eligible M P hk hm hb whole S ear u N (ten_atlas m) (by decide)
  have deep:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.deep_rules M P hk hm hb whole u N S (size m) (Or.inl rfl) ear q s sites w H
  have physical:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.rules M P hk hm hb whole u N S (size m) (by decide) q s sites w H low
  have missing:=DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeTenTaxes.possible M P hk hm hb whole three S ear A q w H tag
  have absent:offered fs s ws=false:=by simpa only [offered,eq,index,rates,DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeLayer.atPrice] using missing
  have cut:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedSixCap.forbidden M P hk hm hb whole ear u q s sites N w outer tag
  change DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.feasible fs s w at physical
  change DiskCovering.N30.Lower.B17.MarkedEars.MarkedSixCap.test fs s w=false at cut
  have ne:needed fs s ws=true:=by simp only [needed,absent,eq,cut,decide_eq_true physical,Bool.not_false,Bool.and_self]
  have mem:ws∈DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeFront.remainder.filter (needed fs s):=List.mem_filter.mpr ⟨inWords,ne⟩
  have active : eligible m:=⟨deep,taxes⟩
  have chk: (Unmarked.ZeroMarket.rotations 10).all (sweep m fs)=true:=by
    simpa only [verified,ite_eq_left active] using exhaustive m
  have chkS:=List.all_eq_true.mp chk s (Caps.MarkedCapMarket.frames s)
  have nonempty: (DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeFront.remainder.filter (needed fs s)).isEmpty=false:=
    by
      generalize hh:DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeFront.remainder.filter (needed fs s)=xs at mem ⊢
      cases xs with
      | nil=>simp at mem
      | cons=>rfl
  have paid:=List.all_eq_true.mp (show (DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeFront.remainder.filter (needed fs s)).all
      (fun a=>((batch m fs ts).filter (Bare.MarkedBareBox.check ts)).any (accepts ts a))=true by
        simpa only [sweep,nonempty,Bool.false_eq_true,ite_false,ts] using chkS) ws mem
  have left:=(DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeCentral.survives M P hk hm hb whole three S ear A q w H tag (batch m fs ts) []).1
  exact Bool.false_ne_true (left.symm.trans paid)
end
end DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeTenExit
