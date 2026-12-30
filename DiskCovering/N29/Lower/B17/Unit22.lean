module

public import DiskCovering.N29.Lower.B17.Unit22Data
public import DiskCovering.N29.Lower.B17.Unit22IncidenceData
public import DiskCovering.Energy.Analytic.CircleAnchorArea
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N29.Lower.B17.Unit22Data
meta import DiskCovering.N29.Lower.B17.Unit22IncidenceData
meta import DiskCovering.Energy.Analytic.CircleAnchorArea
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

/-! Single-ear disk 8, ear 0. The full labelled-word dispatch, original
source rectangles and checked paths have separate consumers. A numerical
analytic gate tag alone does not certify geometric exclusion. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22
open Geometry.Basic (cross length length_nonneg sqNorm vsub)

open Geometry.UnitDiskVoronoi
open scoped BigOperators

def relabel (a : Fin 10) (reverse swap : Bool) (v : Nat) : Nat :=
  if v < 10 then (a.val + (if reverse then 10-v else v))%10
  else if swap then 21-v else v

def preservesFaces (a : Fin 10) (reverse swap : Bool) : Bool :=
  let label := relabel a reverse swap
  faces.all fun f =>
    faces.any fun g => (f.map label).all (fun v => g.contains v) &&
      g.all (fun v => (f.map label).contains v)

def preserves (a : Fin 10) (reverse swap : Bool) : Bool :=
  decide (relabel a reverse swap 0 = 0) && preservesFaces a reverse swap

/-- In disk 8 even the unmarked central disk has trivial automorphism group.
Consequently its ear-0 orbit is exactly the singleton in the sparse catalogue. -/
theorem central_stabilizer (a : Fin 10) (reverse swap : Bool) :
    preservesFaces a reverse swap = true ↔ a.val = 0 ∧ reverse = false ∧ swap = false := by
  have h : ∀ (a : Fin 10) (r s : Bool),
      preservesFaces a r s = true ↔ a.val = 0 ∧ r = false ∧ s = false := by decide +kernel
  exact h a reverse swap

/-- Check the actual twelve marked faces, all ten rotations, both orientations
and both deep labels. Thus word and reflected word are never identified here. -/
theorem marked_stabilizer (a : Fin 10) (reverse swap : Bool) :
    preserves a reverse swap = true ↔ a.val = 0 ∧ reverse = false ∧ swap = false := by
  rw [preserves,Bool.and_eq_true,decide_eq_true_eq,central_stabilizer]
  constructor
  · exact And.right
  · rintro ⟨ha,rfl,rfl⟩
    exact ⟨by simp [relabel,ha],ha,rfl,rfl⟩

/-- Central neighbors in the actual twenty-nine-center labelling. -/
def centralNeighbors (s : Nat) : Finset Nat :=
  (((faces.filter (fun f => f.contains s)).flatMap id).toFinset.erase s).image (17+·)

theorem central_tips :
    centralNeighbors 1 = {17,19} ∧ centralNeighbors 4 = {20,22} := by decide +kernel

/-- The closed owner interval includes the two SSO endpoints. A zero advance
has only one adjacent owner even when its lift is negative. -/
def arcOwners (start : Int) (span : Nat) : Finset Nat :=
  ((List.range (span+1)).map (fun j => ((start+(j : Int))%17).toNat)).toFinset

theorem arcOwners_zero (start : Int) : arcOwners start 0 = {(start%17).toNat} := by
  simp [arcOwners,List.range_succ]

theorem zero_tip_excludes (s : Nat) (tip : s=1 ∨ s=4) (start : Int)
    (neighbors : Finset Nat) (degree : 4 ≤ neighbors.card)
    (incidence : neighbors ⊆ centralNeighbors s ∪ arcOwners start 0) : False := by
  rw [arcOwners_zero] at incidence
  have upper := Finset.card_le_card incidence
  have u := Finset.card_union_le (centralNeighbors s) ({(start%17).toNat} : Finset Nat)
  have card : (centralNeighbors s).card = 2 := by
    rcases tip with rfl | rfl
    · rw [central_tips.1]; decide
    · rw [central_tips.2]; decide
  rw [card,Finset.card_singleton] at u
  omega

def containsWord (row : SparseRow) (w : List Int) : Bool :=
  decide (w.length = 11 ∧ row.lo.length = 10 ∧ row.hi.length = 10) &&
    (List.range 10).all fun i =>
      decide (row.lo.getD i 0 ≤ w.getD i 0 ∧ w.getD i 0 ≤ row.hi.getD i 0)

def codeAt (i : Nat) : Nat :=
  (((routeChunks[i/2048]?.getD #[])[(i/32)%64]?.getD 0) >>> (8*(i%32))) % 256

def packetHas (p : Packet) (w : List Int) (i : Nat) : Bool :=
  p.cases.any fun c => decide (c.word = w ∧ c.index = i)

def advance (w : List Int) (s : Nat) : Nat :=
  ((w.getD (s+1) 0)-(w.getD s 0)-(if s=0 then 1 else 0)).toNat

/-- Index bit k is the zero advance at shell k+1. Shell 0 is the marked,
positive jump. Starting just after it gives each physical provider multiplicity
as a run ending at the next positive advance. -/
def zeroPattern (w : List Int) : Nat :=
  (List.range 9).foldl (fun m k => if advance w (k+1)=0 then m+2^k else m) 0

def patternProfile (m : Nat) : List Nat :=
  let counts := (List.range 10).foldl (fun (state : Nat × List Nat) i =>
    if i<9 ∧ m.testBit i then (state.1+1,state.2) else (0,(state.1+1)::state.2)) (0,[])
  counts.2.mergeSort

def profileTable : Array Bool :=
  ((List.range 512).map (fun m => allowedProfiles.contains (patternProfile m))).toArray

def incidenceExit (w : List Int) : Bool :=
  !(profileTable[zeroPattern w]?.getD true) || decide (advance w 1=0 ∨ advance w 4=0 ∨
    (advance w 1=1 ∧ advance w 4=1))

def hasOrdinaryStrip (w : List Int) : Bool :=
  let ordinary := (List.range 9).map fun k => advance w (k+1)
  ordinaryStrips.any fun strip => (List.range 9).any fun start =>
    decide ((ordinary.drop start).take strip.length = strip)

theorem incidenceExit_sound {w : List Int} (hit : incidenceExit w = true)
    (profile : patternProfile (zeroPattern w) ∈ allowedProfiles)
    (one : advance w 1 ≠ 0) (four : advance w 4 ≠ 0)
    (pair : ¬ (advance w 1 = 1 ∧ advance w 4 = 1)) : False := by
  have ok : profileTable[zeroPattern w]?.getD true = true := by
    by_cases hm : zeroPattern w < 512
    · simp only [profileTable,List.getElem?_toArray,List.getElem?_map,List.getElem?_range hm]
      simpa using (List.contains_iff_mem.mpr profile)
    · have hnone : (List.range 512)[zeroPattern w]? = none :=
        List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hm)
      simp [profileTable,List.getElem?_toArray,List.getElem?_map,hnone]
  simp [incidenceExit,ok,one,four,pair] at hit

theorem ordinaryStrip_witness {w : List Int} (hit : hasOrdinaryStrip w = true) :
    ∃ strip ∈ ordinaryStrips, ∃ start < 9,
      (((List.range 9).map (fun k => advance w (k+1))).drop start).take strip.length = strip := by
  obtain ⟨strip,hstrip,hs⟩ := List.any_eq_true.mp hit
  obtain ⟨start,hstart,h⟩ := List.any_eq_true.mp hs
  exact ⟨strip,hstrip,start,List.mem_range.mp hstart,of_decide_eq_true h⟩

def analyticOK (t : Nat) (w : List Int) : Bool :=
  if t=1 then incidenceExit w else if t=2 then hasOrdinaryStrip w else true

/-- Codes 1..12 name, in order, incidence, initial strip/profile, local arc,
central chord, fan-ring, joint arc, second circle, valence, metric circle,
charge rules, adaptive fan, refit fan. The other codes resolve a source row
or one of the word-labelled replacement or donor packets. -/
def routeOK (i : Nat) (w : List Int) : Bool :=
  let t := codeAt i
  if 1 ≤ t ∧ t ≤ 12 then analyticOK t w
  else if 32 ≤ t ∧ t < 93 then
    match sourceRows[t-32]? with
    | none => false
    | some row => decide (row.key = t-32) && !(retired.contains row.key) && containsWord row w
  else if 100 ≤ t ∧ t < 102 then packetHas switchPackets[t-100]! w i
  else if 110 ≤ t ∧ t < 115 then packetHas donorPackets[t-110]! w i
  else false

def checkRetired (r : Nat × List Nat) : Bool :=
  retired.contains r.1 && !(r.2.isEmpty) && r.2.all fun i =>
    match words[i]?, sourceRows[r.1]? with
    | some w, some row => decide (100 ≤ codeAt i) && containsWord row w
    | _,_ => false

def checkDispatch : Bool :=
  decide (words.length = routeCount ∧ routeCount = 179256 ∧ routeChunks.size = (routeCount+2047)/2048 ∧
    (routeChunks.toList.map Array.size).sum = (routeCount+31)/32 ∧
    sourceRows.size = 61 ∧ ((List.range 61).filter (fun i => !(retired.contains i))).length = 52) &&
  words.zipIdx.all (fun wi => routeOK wi.2 wi.1) &&
  decide ((retiredWords.map Prod.fst) = retired) &&
  retiredWords.all checkRetired &&
  decide ((List.range routeCount).filter (fun i => decide (100 ≤ codeAt i)) =
      (retiredWords.flatMap Prod.snd).mergeSort)

theorem dispatch_checked : checkDispatch = true := by native_decide

theorem dispatch_all_words {w : List Int} (hw : w ∈ words) :
    ∃ i, words[i]? = some w ∧ routeOK i w = true := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hw
  refine ⟨i,hi,?_⟩
  have h := dispatch_checked
  simp only [checkDispatch,Bool.and_eq_true] at h
  have ha := h.1.1.1.2
  exact List.all_eq_true.mp ha (w,i) (List.mk_mem_zipIdx_iff_getElem?.mpr hi)

/-- Logical consumer for the full word universe. The twelve upstream analytic
theorems have a common index, each retained row pays its own physical rectangle,
and each alternative pays exactly its marked packet membership. -/
theorem exclude_of_exits {w : List Int} (hw : w ∈ words)
    (analytic : ∀ i, words[i]? = some w → 1 ≤ codeAt i → codeAt i ≤ 12 → analyticOK (codeAt i) w = true → False)
    (regular : ∀ j (row : SparseRow), sourceRows[j]? = some row → row.key = j →
      row.key ∉ retired → containsWord row w = true → False)
    (switched : ∀ j, j < 2 → ∀ c ∈ switchPackets[j]!.cases, c.word = w → False)
    (donor : ∀ j, j < 5 → ∀ c ∈ donorPackets[j]!.cases, c.word = w → False) : False := by
  obtain ⟨i,hi,h⟩ := dispatch_all_words hw
  simp only [routeOK] at h
  split at h
  next hcode => exact analytic i hi hcode.1 hcode.2 h
  next =>
    split at h
    next hrow =>
      split at h
      next => exact Bool.false_ne_true h
      next row getRow =>
        simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
        refine regular _ row getRow h.1.1 ?_ h.2
        intro hmem
        have hc := List.contains_iff_mem.mpr hmem
        exact Bool.false_ne_true (h.1.2.symm.trans hc)
    next =>
      split at h
      next hr =>
        obtain ⟨c,hc,hc'⟩ := List.any_eq_true.mp h
        exact switched _ (by omega) c hc (of_decide_eq_true hc').1
      next =>
        split at h
        next hr =>
          obtain ⟨c,hc,hc'⟩ := List.any_eq_true.mp h
          exact donor _ (by omega) c hc (of_decide_eq_true hc').1
        next => exact Bool.false_ne_true h

def checkCase (p : Packet) (c : PaidWord) : Bool :=
  let edges := rods faces c.word
  decide (edges.length = 151 ∧ words[c.index]? = some c.word ∧ c.paths.size = p.priced.length) &&
  edges.all (fun e => decide (e.1 < 85 ∧ e.2 < 85)) &&
  p.priced.zipIdx.all fun ei =>
    checkPath edges ei.1 (c.paths[ei.2]?.getD 0)

def checkPacket (p : Packet) : Bool := p.cases.all (checkCase p)

def checkPayments : Bool :=
  switchPackets.toList.all checkPacket && donorPackets.toList.all checkPacket

theorem payments_checked : checkPayments = true := by native_decide

def pathCharge : List Price → Nat
  | [] => 0
  | e :: es => e.weight*e.cost^2 + pathCharge es

noncomputable def energy (p : Nat → Point) : List Price → ℝ
  | [] => 0
  | e :: es => e.weight * length (vsub (p e.start) (p e.stop))^2 + energy p es

theorem priced_energy_bound {p : Nat → Point} {r : ℝ} (_hr : 0 ≤ r)
    (es : List Price) (bounds : ∀ e ∈ es, length (vsub (p e.start) (p e.stop)) ≤ (e.cost : ℝ)*r) :
    energy p es ≤ (pathCharge es : ℝ)*r^2 := by
  induction es with
  | nil => simp [pathCharge,energy]
  | cons e es ih =>
    have head := bounds e (by simp)
    have hz := length_nonneg (vsub (p e.start) (p e.stop))
    have hs := mul_self_le_mul_self hz head
    have hw := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ e.weight by positivity)
    have ht := ih (fun v hv => bounds v (by simp [hv]))
    simp only [pathCharge,energy,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    nlinarith only [ht,hw]

theorem packet_energy {p : Nat → Point} {r : ℝ} {pack : Packet} {c : PaidWord}
    (hp : pack ∈ switchPackets.toList ∨ pack ∈ donorPackets.toList)
    (hc : c ∈ pack.cases) (hr : 0 ≤ r)
    (actual : ∀ uv ∈ rods faces c.word, length (vsub (p uv.1) (p uv.2)) ≤ r) :
    energy p pack.priced ≤ (pathCharge pack.priced : ℝ)*r^2 := by
  have checked := payments_checked
  simp only [checkPayments,Bool.and_eq_true,List.all_eq_true,checkPacket] at checked
  have h : checkCase pack c = true := hp.elim
    (fun h => checked.1 pack h c hc) (fun h => checked.2 pack h c hc)
  simp only [checkCase,Bool.and_eq_true] at h
  apply priced_energy_bound hr
  intro e he
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp he
  exact checkPath_sound hr actual (List.all_eq_true.mp h.2 (e,i)
    (List.mk_mem_zipIdx_iff_getElem?.mpr hi))

/-- A slightly weaker area floor leaves all strict row budgets intact and
can use the fixed shared Taylor enclosure on the two physical angles. -/
def areaFloor : ℚ := 3038393560/1000000000

def turnCap : ℚ := 71150021/1000000000

def anchorNode (j : Int) : Nat := (j%17).toNat

def oppositeWindow (start : Int) (path : List Nat) : Geometry.Rod.RodAngleCertificate.Window :=
  ⟨start,8,8,path,7/20⟩

theorem opposite_sine_checked :
    Exact.Interval.RationalTrig.checkSinTurn (7/40) (89/100) 1 = true := by native_decide

/-- The eight forward gaps and their nine-gap complement belong to the very
same degree-one cycle. An eight-leg path cannot span that pair of anchors. -/
theorem opposite_excludes {path : List Nat} {cuts : List Int} {start : Int}
    {p : Nat → Point} {r : ℝ} {theta : Int → ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ (upperBound : ℝ))
    (edges : ∀ e ∈ rods faces cuts, length (vsub (p e.1) (p e.2)) ≤ r)
    (anchors : ∀ i, p (anchorNode i) = boundaryPoint (theta i))
    (gaps : ∀ i, 0 ≤ theta (i+1)-theta i ∧ theta (i+1)-theta i ≤ (turnCap : ℝ))
    (degree : ∀ i, theta (i+17) = theta i + 1)
    (check : (oppositeWindow start path).check (rods faces cuts) anchorNode turnCap = true) : False := by
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ opposite_sine_checked).1
  have arg : 2*Real.pi*((7/40 : ℚ) : ℝ) = Real.pi*((7/20 : ℚ) : ℝ) := by
    push_cast
    ring
  rw [arg] at hs
  have margin : ((oppositeWindow start path).steps : ℝ)*upperBound <
      2*Real.sin (Real.pi*((oppositeWindow start path).cap : ℝ)) := by
    change (8 : ℝ)*(upperBound : ℝ) < 2*Real.sin (Real.pi*((7/20 : ℚ) : ℝ))
    norm_num [upperBound] at hs ⊢; linarith
  have short := Geometry.Rod.RodAngleCertificate.window_sound check hr hrU edges anchors gaps margin
  change theta (start+8)-theta start ≤ ((7/20 : ℚ) : ℝ) at short
  have back := (Geometry.Rod.RodAngleCertificate.lift_span theta (turnCap : ℝ) gaps (start+8) 9).2
  have add : (start+8)+(9 : Nat) = start+17 := by omega
  rw [add,degree] at back
  norm_num [turnCap] at short back
  linarith

theorem opposite_word_at_source :
    words[5826]? = some oppositeWord5826 ∧ codeAt 5826 = 4 := by native_decide

theorem opposite_path_at_source :
    (oppositeWindow 2 oppositePath5826).check (rods faces oppositeWord5826)
      anchorNode turnCap = true := by decide +kernel

/-- A strict analytic exit on an actual unboxed word routed to the central
chord sieve. The path endpoints are anchors 2 and 10; the middle three
witnesses and their incident centers use the original labels of disk 8. -/
theorem exclude_word_5826 {p : Nat → Point} {r : ℝ} {theta : Int → ℝ}
    (hr : 0 ≤ r) (hrU : r ≤ (upperBound : ℝ))
    (contacts : ∀ e ∈ rods faces oppositeWord5826, length (vsub (p e.1) (p e.2)) ≤ r)
    (anchors : ∀ i, p (anchorNode i) = boundaryPoint (theta i))
    (gaps : ∀ i, 0 ≤ theta (i+1)-theta i ∧ theta (i+1)-theta i ≤ (turnCap : ℝ))
    (degree : ∀ i, theta (i+17) = theta i + 1) : False :=
  opposite_excludes hr hrU contacts anchors gaps degree opposite_path_at_source

theorem area_sines_checked :
    (Exact.Interval.RationalTrig.checkSinTurn turnCap (432306214137/1000000000000) 1 &&
      Exact.Interval.RationalTrig.checkSinTurn (1-14*turnCap) (24500123721/1000000000000) 1) = true := by
  native_decide

def donorCheck (p : Packet) : Bool :=
  let j := p.rowKeys.getD 0 61
  let row := sourceRows[j]!
  decide (j < 61 ∧ p.rowKeys = [j] ∧ j ∉ retired ∧ row.key = j ∧
    p.priceScale = row.scale ∧ 0 < p.priceScale ∧ p.diagonal = row.diagonal ∧
    (p.priced.map Price.weight) = row.weights ∧ p.multipliers = [row.ownerPrice] ∧
    (p.priced.map fun e => (e.start,e.stop)) = ((sparsePaths faces row).map fun e => (e.1,e.2.1))) &&
  decide (((pathCharge p.priced : ℚ) + (p.multipliers.getD 0 0 : ℚ) * 39*ownerFaceArea) *
    upperBound^2 + (p.diagonal.sum : ℚ) < (p.priceScale : ℚ)*areaFloor)

theorem donors_checked : donorPackets.toList.all donorCheck = true := by native_decide

def sparsePrices (row : SparseRow) : List Price :=
  (List.zip (sparsePaths faces row) row.weights).map
    fun e => ⟨e.1.1,e.1.2.1,e.2,e.1.2.2⟩

def rowBudgetOK (row : SparseRow) : Bool :=
  decide (row.weights.length = (sparsePaths faces row).length ∧
    ((pathCharge (sparsePrices row) : ℚ)+(row.ownerPrice : ℚ)*39*ownerFaceArea) *
      upperBound^2 + (row.diagonal.sum : ℚ) < (row.scale : ℚ)*areaFloor)

theorem retained_budgets_checked :
    sourceRows.toList.all (fun row => retired.contains row.key || rowBudgetOK row) = true := by
  native_decide

def deepUnitBudget : ℚ := ((3609/800-3)^2+(5-3609/800)^2)/(3609/800)^2

def switchBudgetOK (p : Packet) : Bool :=
  decide (p.multipliers.length = 6 ∧
    ((pathCharge p.priced : ℚ) + (p.multipliers.getD 1 0 : ℚ)*39*ownerFaceArea)*upperBound^2 +
      (p.multipliers.getD 5 0 : ℚ)*deepUnitBudget +
      (p.multipliers.getD 0 0 : ℚ)*(lowerArea-areaFloor) + (p.diagonal.sum : ℚ) < 0)

theorem switch_budgets_checked : switchPackets.toList.all switchBudgetOK = true := by native_decide

noncomputable def cycleArea (p : Nat → Point) (start : Nat) : ℝ :=
  Energy.Analytic.CircleAnchorArea.area (fun i : Fin 17 => ⟨(i.val+1)%17,by omega⟩) (fun i => p (start+i.val))

/-- Rational area budget for seventeen capped positive radian gaps of degree one. -/
theorem anchor_floor_of_sine_sum (gap : Fin 17 → ℝ)
    (bounded : ∀ i, 0 ≤ gap i ∧ gap i ≤ 2*Real.pi*(turnCap : ℝ))
    (winding : ∑ i, gap i = 2*Real.pi) :
    (areaFloor : ℝ) ≤ (1/2)*∑ i, Real.sin (gap i) := by
  have hpi := Real.pi_pos
  have sides := Bool.and_eq_true_iff.mp area_sines_checked
  have a := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ sides.1).1
  have b := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ sides.2).1
  have hc : (turnCap : ℝ) = 71150021/1000000000 := by norm_num [turnCap]
  have cap0 : 0 ≤ 2*Real.pi*(turnCap : ℝ) := by rw [hc]; positivity
  have capPi : 2*Real.pi*(turnCap : ℝ) ≤ Real.pi := by rw [hc]; linarith
  have left : (14 : ℝ)*(2*Real.pi*(turnCap : ℝ)) ≤ 2*Real.pi := by rw [hc]; linarith
  have right : 2*Real.pi ≤ (15 : ℝ)*(2*Real.pi*(turnCap : ℝ)) := by rw [hc]; linarith
  have h := Energy.Analytic.CircleAnchorArea.sineArea_lower_two_pi_concave gap 14 cap0 capPi bounded winding
    (by simpa using left) (by simpa using right)
  refine le_trans ?_ h
  have phase : 2*Real.pi - 14*(2*Real.pi*(turnCap : ℝ)) =
      2*Real.pi*((1-14*turnCap : ℚ) : ℝ) := by push_cast; ring
  norm_num only [Nat.cast_ofNat] at *
  rw [phase]
  norm_num [areaFloor] at a b ⊢; linarith

/-- On the same seventeen ordered unit anchors the cap and winding 1
imply the floor used by the retained and borrowed Hermitian prices. -/
theorem anchor_floor (p : Nat → Point) (theta gap : Fin 17 → ℝ)
    (onCircle : ∀ i : Fin 17, p i.val = (Real.cos (theta i),Real.sin (theta i)))
    (turns : ∀ i : Fin 17, Real.sin (theta ⟨(i.val+1)%17,by omega⟩-theta i) =
      Real.sin (gap i))
    (bounded : ∀ i, 0 ≤ gap i ∧ gap i ≤ 2*Real.pi*(turnCap : ℝ))
    (winding : ∑ i, gap i = 2*Real.pi) :
    (areaFloor : ℝ) ≤ cycleArea p 0 := by
  have areaEq : cycleArea p 0 = (1/2)*∑ i, Real.sin (gap i) := by
    apply Energy.Analytic.CircleAnchorArea.area_eq_sin _ theta gap
    · intro i
      simpa using onCircle i
    · exact turns
  rw [areaEq]
  exact anchor_floor_of_sine_sum gap bounded winding

/-- Re-use of each of the three retained original Hermitian prices on all five
actual borrowed words. The matrix inequality `matrix` is supplied downstream by
`donor_excludes` in `N29/Lower/B17/SparseSound.lean:47` via
`DiskCovering.N29.Lower.B17.B17Unit22.SparseMatrix.check (donorRow pack) = true`. -/
theorem donor_contradiction {p : Nat → Point} {r : ℝ} {pack : Packet} {c : PaidWord}
    (hp : pack ∈ donorPackets.toList) (hc : c ∈ pack.cases) (hr : 0 ≤ r)
    (hu : r ≤ (upperBound : ℝ))
    (actual : ∀ uv ∈ rods faces c.word, length (vsub (p uv.1) (p uv.2)) ≤ r)
    (anchor : (areaFloor : ℝ) ≤ cycleArea p 0)
    (owner : cycleArea p 17 ≤ 39*(ownerFaceArea : ℝ)*upperBound^2)
    (matrix : (pack.priceScale : ℝ)*cycleArea p 0 ≤ energy p pack.priced +
      (pack.multipliers.getD 0 0 : ℝ)*cycleArea p 17 + (pack.diagonal.sum : ℝ)) : False := by
  have h := List.all_eq_true.mp donors_checked pack hp
  simp only [donorCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have strict : ((pathCharge pack.priced : ℝ) + (pack.multipliers.getD 0 0 : ℝ) *
      39*(ownerFaceArea : ℝ))*(upperBound : ℝ)^2 + (pack.diagonal.sum : ℝ) <
      (pack.priceScale : ℝ)*(areaFloor : ℝ) := by
    have lifted : (_ : ℝ) < _ := Rat.cast_lt.mpr h.2
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_intCast, Rat.cast_ofNat] using lifted
  have rod := packet_energy (Or.inr hp) hc hr actual
  have rr := mul_self_le_mul_self hr hu
  have hrod := mul_le_mul_of_nonneg_left rr (show (0 : ℝ) ≤ pathCharge pack.priced by positivity)
  have ho := mul_le_mul_of_nonneg_left owner (show (0 : ℝ) ≤ pack.multipliers.getD 0 0 by positivity)
  have ha := mul_le_mul_of_nonneg_left anchor (show (0 : ℝ) ≤ pack.priceScale by positivity)
  nlinarith only [ha,matrix,rod,hrod,ho,strict]

/-- The four rounded centered-winding forms. The coefficient sign uses
the forward pair, including on the wrapped final edge. -/
structure CenteredForm where
  step : Nat
  diag : ℚ
  re : ℚ
  im : ℚ

def w2 : CenteredForm := ⟨2,-6750000001/250000000000,89200265647/500000000000,
  35131467623/200000000000⟩
def w1 : CenteredForm := ⟨1,-3437500001/250000000000,96721163123/1000000000000,
  3603664389/15625000000⟩
def w3 : CenteredForm := ⟨3,-10312500001/250000000000,116492088213/500000000000,
  92971846059/1000000000000⟩
def w4 : CenteredForm := ⟨4,-13750000001/250000000000,125735461979/500000000000,
  -4315599983/1000000000000⟩

noncomputable def centered (w : CenteredForm) (p : Nat → Point) : ℝ :=
  ∑ i : Fin 17,
    let x := p i.val
    let y := p ((i.val+w.step)%17)
    (w.diag : ℝ)*sqNorm x + 2*(w.re : ℝ)*(x.1*y.1+x.2*y.2) -
      2*(w.im : ℝ)*cross x y

/-- Diagonal unit-anchor contributions have been evaluated at norm one. The
downstream B17SwitchMatrix module proves the lower bound on exactly these 85
physical points using the unpermuted 170-dimensional real form. -/
noncomputable def jointEnergy (pack : Packet) (p : Nat → Point) : ℝ :=
  let m (i : Nat) : ℝ := pack.multipliers.getD i 0
  energy p pack.priced + (pack.priceScale : ℝ)*centered w2 p +
    m 0*((lowerArea : ℝ)-cycleArea p 0) + m 1*cycleArea p 17 +
    m 2*centered w1 p + m 3*centered w3 p + m 4*centered w4 p +
    m 5*(sqNorm (p 44)+sqNorm (p 45)) + (pack.diagonal.sum : ℝ)

theorem switch_contradiction {p : Nat → Point} {r : ℝ} {pack : Packet} {c : PaidWord}
    (hp : pack ∈ switchPackets.toList) (hc : c ∈ pack.cases) (hr : 0 ≤ r)
    (hu : r ≤ (upperBound : ℝ))
    (actual : ∀ uv ∈ rods faces c.word, length (vsub (p uv.1) (p uv.2)) ≤ r)
    (anchor : (areaFloor : ℝ) ≤ cycleArea p 0)
    (owner : cycleArea p 17 ≤ 39*(ownerFaceArea : ℝ)*upperBound^2)
    (deep : sqNorm (p 44)+sqNorm (p 45) ≤ (deepUnitBudget : ℝ))
    (a2 : centered w2 p ≤ 0) (a1 : centered w1 p ≤ 0)
    (a3 : centered w3 p ≤ 0) (a4 : centered w4 p ≤ 0)
    (matrix : 0 ≤ jointEnergy pack p) : False := by
  have h := List.all_eq_true.mp switch_budgets_checked pack hp
  have hs := (of_decide_eq_true h).2
  have strict : ((pathCharge pack.priced : ℝ) +
      (pack.multipliers.getD 1 0 : ℝ)*39*(ownerFaceArea : ℝ))*(upperBound : ℝ)^2 +
      (pack.multipliers.getD 5 0 : ℝ)*(deepUnitBudget : ℝ) +
      (pack.multipliers.getD 0 0 : ℝ)*((lowerArea : ℝ)-(areaFloor : ℝ)) +
      (pack.diagonal.sum : ℝ) < 0 := by
    have lifted : (_ : ℝ) < _ := Rat.cast_lt.mpr hs
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_zero] using lifted
  have hn (i : Nat) : (0 : ℝ) ≤ pack.multipliers.getD i 0 := by positivity
  have h0 := mul_le_mul_of_nonneg_left (sub_le_sub_left anchor (lowerArea : ℝ)) (hn 0)
  have h1 := mul_le_mul_of_nonneg_left owner (hn 1)
  have h2 := mul_nonpos_of_nonneg_of_nonpos (hn 2) a1
  have h3 := mul_nonpos_of_nonneg_of_nonpos (hn 3) a3
  have h4 := mul_nonpos_of_nonneg_of_nonpos (hn 4) a4
  have h5 := mul_le_mul_of_nonneg_left deep (hn 5)
  have hz := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ pack.priceScale by positivity) a2
  have rod := packet_energy (Or.inl hp) hc hr actual
  have r2 := mul_le_mul_of_nonneg_left (mul_self_le_mul_self hr hu)
    (show (0 : ℝ) ≤ pathCharge pack.priced by positivity)
  unfold jointEnergy at matrix
  nlinarith only [strict,h0,h1,h2,h3,h4,h5,hz,rod,r2,matrix]

end DiskCovering.N29.Lower.B17.B17Unit22
