module

public import DiskCovering.N29.Lower.B17.Fan.Census
meta import DiskCovering.N29.Lower.B17.Fan.Census

@[expose] public section

section
section
/-! Every retained original unit-22 word and each of the four original
radial cases uses the same 16 directed edge prices. This result prices
their SOO paths irrespective of the identities of the adjacent shells. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
open DiskCovering.N29.Lower.B17.B17Unit22 (words)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanArcs DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary Exact.Interval

def needsFan (w : List Int) (i : Nat) := remaining w i || isRadial w i

theorem shapes_checked : words.zipIdx.all (fun p => !needsFan p.1 p.2 || outerRows p.1)=true := by native_decide

theorem outer_rows_of_original {w : List Int} {i : Nat} (hit : words[i]?=some w) (live : needsFan w i=true) : outerRows w=true := by
  have ok := List.all_eq_true.mp shapes_checked (w,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hit)
  simpa only [live,Bool.not_true,Bool.false_or] using ok

theorem word_edge {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} (good : outerRows w=true)
    (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    (order : Listed (positiveOwners d) K.2 (rimOrder label)) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) {j : Nat} (jm : j∈1::ordinary)
    (a b : Fin 32) (left : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (chord j).1)) a)
    (right : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (chord j).2)) b) :
    (value (rates j) a b:ℝ)≤(unit:ℝ)*net w (scaled d label) j := by
  obtain ⟨i,ix,ia⟩ := subbin a left
  obtain ⟨h,hx,ib⟩ := subbin b right
  have ratesOK := List.all_eq_true.mp (radii_checked (decide (j=1)) i) h (List.mem_finRange h)
  have a' : coarseOf i=a := Fin.ext ix
  have b' : coarseOf h=b := Fin.ext hx
  rw [a',b'] at ratesOK
  exact checked_word_price good L freq coarse cap order H real jm i h _ ratesOK ia ib

theorem original_path {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} {i : Nat} (hit : words[i]?=some w) (live : needsFan w i=true)
    (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    (order : Listed (positiveOwners d) K.2 (rimOrder label)) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) (s : Step) (shape : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.pathOK s=true)
    (a b : Fin 32) (left : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (owner s.first).val)) a)
    (right : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (owner s.last).val)) b) :
    (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.estimateFor rates s a b:ℝ)≤(unit:ℝ)*charge w (scaled d label) s := by
  have geometry := outer_rows_of_original hit live
  apply DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.weighted_word_path (Bool.and_eq_true_iff.mp geometry).1 L freq coarse cap order H real rates _ s shape a b left right
  intro j good x y lo hi
  exact word_edge geometry L freq coarse cap order H real good x y lo hi

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine
end

/-! The same 22 disk-8 prices attach to their current original faces.
Each of the twelve cyclic vertex stars is reconstructed from the 39 faces
of the present word, including owners shared by more than one SSO. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanWords
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCentral DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanScalar Classification.B17Unit22.FanTriangle

def retarget (w : List Int) (P : Payment) : Payment :=
  {P with c := if P.id<27 then (fs w P.id).getD 2 99 else P.c}

def currentRows (w : List Int) := rows.map (retarget w)

theorem same_walk (q : Payment) (v n : Nat) (a b : Band) :
    walk samples {q with c:=v} n a b=walk samples q n a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [walk,ih];rfl

theorem current_checks (w : List Int) {q : Payment} (h : q∈currentRows w) : checks q=true := by
  obtain ⟨s,mem,rfl⟩ := List.mem_map.mp h
  let v := if s.id<27 then (fs w s.id).getD 2 99 else s.c
  have ok := List.all_eq_true.mp caps_checked s mem
  unfold checks at ok ⊢
  change _ && walk samples {s with c:=v} 7 fullBand fullBand=true
  rw [same_walk]
  exact ok

structure StarDart where
  src : Nat
  dst : Nat
  face : Nat
  deriving Inhabited

def atStar (w : List Int) (z j : Nat) : Option StarDart := Id.run do
  let vs := fs w j
  let vs := if 17≤j ∧ j<27 ∨ j=29 ∨ j=33 then vs.reverse else vs
  match vs with
  | [a,b,c] =>
    if a=z then return some ⟨b,c,j⟩
    if b=z then return some ⟨c,a,j⟩
    if c=z then return some ⟨a,b,j⟩
    return none
  | _ => return none

def travel (edges : List StarDart) : Nat→Nat→List Nat × List Nat
  | 0,a => ([a],[])
  | n+1,a =>
    let e := (edges.find? (fun t => t.src==a)).getD default
    let (vs,fs') := travel edges n e.dst
    (a::vs,e.face::fs')

def currentStar (w : List Int) (z : Nat) : Link :=
  let es := (List.range 39).filterMap (atStar w z)
  let start := es.foldl (fun a e => min a e.src) 99
  let (vs,fs') := travel es es.length start
  ⟨z,vs,fs'⟩

def currentStars (w : List Int) := (List.range' 17 12).map (currentStar w)

def insideCheck (w : List Int) := let rs := currentRows w;let ls := currentStars w
  angleBook w rs ls && scoreBook w rs ls

theorem inside_bound {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {w : List Int} (certificate : insideCheck w=true)
    (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K) (cap : r≤(Root.cap:ℝ))
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) :
    DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.interior w (scaled d label)<(upper:ℝ)+881/10000 := by
  unfold insideCheck at certificate
  obtain ⟨angles,balance⟩ := Bool.and_eq_true_iff.mp certificate
  apply current_bound balance angles L freq cap real
  intro row mem
  exact charged_checked _ row (current_checks w mem) (row.actual_chart L freq cap real ((of_decide_eq_true angles).1 row mem))

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanWords
end

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanWords
open DiskCovering.N29.Lower.B17.B17Unit22 (words)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanFine

def flagTypes : Array (List Bool) := #[[false],[true],[false,false],[true,false],[false,true],
    [false,false,false],[true,false,false],[false,true,false],[false,false,true]]

def flag (j : Nat) := decide (j=1)
def token (s : Step) := flagTypes.toList.idxOf ((slots s).map flag)
def starts (w : List Int) (k : Nat) : Step :=
  let x : Step := ⟨k,cut w k,cut w ((k+1)%10),0⟩
  {x with table:=token x}

def runs (w : List Int) := ((List.range 10).map (starts w)).filter fun s => !(slots s).isEmpty

def flagsOf (m : Nat) := flagTypes[m]?.getD []
def costsFor : List Bool→Matrix 31
  | [] => edgeMatrix false
  | j::js => accumulate (edgeMatrix j) (js.map edgeMatrix)

def matrices : Array (Matrix 31) := flagTypes.map fun p => meetPort (costsFor p)
def costs (k : Nat) := matrices[k]?.getD (edgeMatrix false)
def headPrice (k : Nat) (a : Fin 32) := meet fun b => value (costs k) a b
def tailPrice (k : Nat) (b : Fin 32) := meet fun a => value (costs k) a b
def single (k : Nat) := meet (headPrice k)
def double (i j : Nat) := meet fun x => tailPrice i x+headPrice j x

def stepOK (w : List Int) (s : Step) :=
  ((portTrace w s && DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.pathOK s) && decide (s.table<9)) && decide (flagsOf s.table=(slots s).map flag)

theorem live_cost {s : Step} {w : List Int} (ok : stepOK w s=true) (a b : Fin 32) :
    value (costs s.table) a b=max (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.estimateFor rates s a b) (value DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanPort.sharpMatrix a b) := by
  obtain ⟨step,ids⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨path,lt⟩ := Bool.and_eq_true_iff.mp step
  have non := (of_decide_eq_true (Bool.and_eq_true_iff.mp path).2).2.2.1
  have code : s.table<flagTypes.size := by simpa [flagTypes] using (of_decide_eq_true lt : s.table<9)
  have m : costs s.table=meetPort (costsFor (flagsOf s.table)) := by simp [costs,matrices,flagsOf,code]
  rw [m,of_decide_eq_true ids]
  cases h : slots s with
  | nil => exact (non h).elim
  | cons x xs =>
    have getFn {α : Type} (f : Fin 32→α) (i : Fin 32) : (Vector.ofFn f).get i=f i := by
      change (Vector.ofFn f)[i.val]=f i
      rw [Vector.getElem_ofFn]
    simp [meetPort,value,DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.estimateFor,h,costsFor,rates,flag,List.map_map,Function.comp_def,getFn]
    rfl

theorem word_step {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} {i : Nat} (hit : words[i]?=some w) (live : needsFan w i=true)
    (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K) (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ))
    (order : Listed (positiveOwners d) K.2 (rimOrder label)) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) {s : Step} (sk : stepOK w s=true)
    (a b : Fin 32) (left : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (owner s.first).val)) a)
    (right : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (owner s.last).val)) b) :
    (value (costs s.table) a b:ℝ)≤(unit:ℝ)*charge w (scaled d label) s := by
  have check := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sk).1).1)
  rw [live_cost sk];push_cast
  exact max_le (original_path hit live L freq coarse cap order H real s check.2 a b left right)
    (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanPort.shared_word (outer_rows_of_original hit live) L freq coarse cap order H real s check.1 a b left right)

theorem single_le (k : Nat) (a b : Fin 32) : single k≤value (costs k) a b :=
  (meet_le _ a).trans (meet_le _ b)

theorem double_le (i j : Nat) (a b c : Fin 32) :
    double i j≤value (costs i) a b+value (costs j) b c :=
  (meet_le _ b).trans (add_le_add (meet_le _ a) (meet_le _ c))

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanWords
