module

public import DiskCovering.N26.Lower.Candidate.StationaryLiftWeights
import DiskCovering.N26.Lower.Candidate.TapeCoordinates
public import DiskCovering.N26.Lower.Candidate.ResponseData
meta import DiskCovering.N26.Lower.Candidate.StationaryLiftWeights
meta import DiskCovering.N26.Lower.Candidate.ResponseData
import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate.Response
open DiskCovering.N26.Root (centersAt anchorsAt)
open Geometry.Basic (cross sqNorm vsub)
open Exact.Interval DiskCovering.N26.Lower.Candidate.StationaryLift

-- Compile the incidence and multiplier vectors with FastFin.
-- The denominator and stress checks still use the original rational endpoints.
private def pairAnchorAtRows : Vector (Anchor) 16 :=
  Vector.ofFn (compiledBody% anchorOfPair)

private def pairAnchorAt (i : Fin 16) : Anchor := pairAnchorAtRows[i.val]

@[local csimp] private theorem pairAnchorAt_eq : anchorOfPair = pairAnchorAt := by
  funext i
  simp only [pairAnchorAt, pairAnchorAtRows, Vector.getElem_ofFn]
  rfl

private def pairOwnerRows : Vector (Vector Center 2) 16 :=
  Vector.ofFn (fun j => Vector.ofFn ((compiledBody% ownersOfPair) j))

private def pairOwnerAt (j : Fin 16) (k : Fin 2) : Center := pairOwnerRows[j.val][k.val]

@[local csimp] private theorem pairOwnerAt_eq : ownersOfPair = pairOwnerAt := by
  funext j k
  simp only [pairOwnerAt, pairOwnerRows, Vector.getElem_ofFn]
  rfl

private def tripleOwnerRows : Vector (Vector Center 3) 20 :=
  Vector.ofFn (fun j => Vector.ofFn ((compiledBody% ownersOfTriple) j))

private def tripleOwnerAt (j : Interior) (k : Fin 3) : Center := tripleOwnerRows[j.val][k.val]

@[local csimp] private theorem tripleOwnerAt_eq : ownersOfTriple = tripleOwnerAt := by
  funext j k
  simp only [tripleOwnerAt, tripleOwnerRows, Vector.getElem_ofFn]
  rfl

private def multiplierAtRows : Vector (ℚ) 36 :=
  Vector.ofFn (compiledBody% referenceMultiplier)

private def multiplierAt (i : Fin 36) : ℚ := multiplierAtRows[i.val]

@[local csimp] private theorem multiplierAt_eq : referenceMultiplier = multiplierAt := by
  funext i
  simp only [multiplierAt, multiplierAtRows, Vector.getElem_ofFn]
  rfl

abbrev PtBounds := Bounds × Bounds
def Encloses (B : PtBounds) (v : Point) : Prop := Contains B.1 v.1 ∧ Contains B.2 v.2

def cy (B : PtBounds) : PtBounds := (negBounds B.1,B.2)
def cx (B : PtBounds) : PtBounds := (B.1,negBounds B.2)
def cp (B : PtBounds) : PtBounds := (negBounds B.1,negBounds B.2)

def cbImpl : Center → PtBounds := (fun k => match k.val with
  | 0 => (sb6,sb25)
  | 1 => (sb9,sb16)
  | 2 => (sb48,sb49)
  | 3 => (sb83,sb84)
  | 4 => (sb25,sb100)
  | 5 => cy (sb83,sb84)
  | 6 => cy (sb48,sb49)
  | 7 => cy (sb9,sb16)
  | 8 => cy (sb6,sb25)
  | 9 => cp (sb9,sb16)
  | 10 => cp (sb48,sb49)
  | 11 => cp (sb83,sb84)
  | 12 => cx (sb25,sb100)
  | 13 => cx (sb83,sb84)
  | 14 => cx (sb48,sb49)
  | 15 => cx (sb9,sb16)
  | 16 => (sb0,sb25)
  | 17 => (sb18,sb24)
  | 18 => (sb25,sb29)
  | 19 => cy (sb18,sb24)
  | 20 => cy (sb0,sb25)
  | 21 => cp (sb18,sb24)
  | 22 => cx (sb25,sb29)
  | 23 => cx (sb18,sb24)
  | 24 => (sb1,sb25)
  | _ => cy (sb1,sb25))
@[simp] theorem cbImpl_0 : cbImpl 0 = (sb6,sb25) := rfl
@[simp] theorem cbImpl_1 : cbImpl 1 = (sb9,sb16) := rfl
@[simp] theorem cbImpl_2 : cbImpl 2 = (sb48,sb49) := rfl
@[simp] theorem cbImpl_3 : cbImpl 3 = (sb83,sb84) := rfl
@[simp] theorem cbImpl_4 : cbImpl 4 = (sb25,sb100) := rfl
@[simp] theorem cbImpl_5 : cbImpl 5 = cy (sb83,sb84) := rfl
@[simp] theorem cbImpl_6 : cbImpl 6 = cy (sb48,sb49) := rfl
@[simp] theorem cbImpl_7 : cbImpl 7 = cy (sb9,sb16) := rfl
@[simp] theorem cbImpl_8 : cbImpl 8 = cy (sb6,sb25) := rfl
@[simp] theorem cbImpl_9 : cbImpl 9 = cp (sb9,sb16) := rfl
@[simp] theorem cbImpl_10 : cbImpl 10 = cp (sb48,sb49) := rfl
@[simp] theorem cbImpl_11 : cbImpl 11 = cp (sb83,sb84) := rfl
@[simp] theorem cbImpl_12 : cbImpl 12 = cx (sb25,sb100) := rfl
@[simp] theorem cbImpl_13 : cbImpl 13 = cx (sb83,sb84) := rfl
@[simp] theorem cbImpl_14 : cbImpl 14 = cx (sb48,sb49) := rfl
@[simp] theorem cbImpl_15 : cbImpl 15 = cx (sb9,sb16) := rfl
@[simp] theorem cbImpl_16 : cbImpl 16 = (sb0,sb25) := rfl
@[simp] theorem cbImpl_17 : cbImpl 17 = (sb18,sb24) := rfl
@[simp] theorem cbImpl_18 : cbImpl 18 = (sb25,sb29) := rfl
@[simp] theorem cbImpl_19 : cbImpl 19 = cy (sb18,sb24) := rfl
@[simp] theorem cbImpl_20 : cbImpl 20 = cy (sb0,sb25) := rfl
@[simp] theorem cbImpl_21 : cbImpl 21 = cp (sb18,sb24) := rfl
@[simp] theorem cbImpl_22 : cbImpl 22 = cx (sb25,sb29) := rfl
@[simp] theorem cbImpl_23 : cbImpl 23 = cx (sb18,sb24) := rfl
@[simp] theorem cbImpl_24 : cbImpl 24 = (sb1,sb25) := rfl
@[simp] theorem cbImpl_25 : cbImpl 25 = cy (sb1,sb25) := rfl
def cb : Center → PtBounds := cbImpl

theorem cb_contains (i : Center) : Encloses (cb i) (centersAt Root.coordinates i) := by
  rw [centersAt_tape]
  fin_cases i <;> simp [cb,cy,cx,cp]
  · exact ⟨se6,se25⟩
  · exact ⟨se9,se16⟩
  · exact ⟨se48,se49⟩
  · exact ⟨se83,se84⟩
  · exact ⟨se25,se100⟩
  · exact ⟨negBounds_contains se83,se84⟩
  · exact ⟨negBounds_contains se48,se49⟩
  · exact ⟨negBounds_contains se9,se16⟩
  · exact ⟨negBounds_contains se6,se25⟩
  · exact ⟨negBounds_contains se9,negBounds_contains se16⟩
  · exact ⟨negBounds_contains se48,negBounds_contains se49⟩
  · exact ⟨negBounds_contains se83,negBounds_contains se84⟩
  · exact ⟨se25,negBounds_contains se100⟩
  · exact ⟨se83,negBounds_contains se84⟩
  · exact ⟨se48,negBounds_contains se49⟩
  · exact ⟨se9,negBounds_contains se16⟩
  · exact ⟨se0,se25⟩
  · exact ⟨se18,se24⟩
  · exact ⟨se25,se29⟩
  · exact ⟨negBounds_contains se18,se24⟩
  · exact ⟨negBounds_contains se0,se25⟩
  · exact ⟨negBounds_contains se18,negBounds_contains se24⟩
  · exact ⟨se25,negBounds_contains se29⟩
  · exact ⟨se18,negBounds_contains se24⟩
  · exact ⟨se1,se25⟩
  · exact ⟨negBounds_contains se1,se25⟩

def abImpl : Anchor → PtBounds := (fun k => match k.val with
  | 0 => (sb6,sb3)
  | 1 => (sb40,sb41)
  | 2 => (sb60,sb61)
  | 3 => (sb95,sb96)
  | 4 => cy (sb95,sb96)
  | 5 => cy (sb60,sb61)
  | 6 => cy (sb40,sb41)
  | 7 => cy (sb6,sb3)
  | 8 => cp (sb6,sb3)
  | 9 => cp (sb40,sb41)
  | 10 => cp (sb60,sb61)
  | 11 => cp (sb95,sb96)
  | 12 => cx (sb95,sb96)
  | 13 => cx (sb60,sb61)
  | 14 => cx (sb40,sb41)
  | _ => cx (sb6,sb3))
@[simp] theorem abImpl_0 : abImpl 0 = (sb6,sb3) := rfl
@[simp] theorem abImpl_1 : abImpl 1 = (sb40,sb41) := rfl
@[simp] theorem abImpl_2 : abImpl 2 = (sb60,sb61) := rfl
@[simp] theorem abImpl_3 : abImpl 3 = (sb95,sb96) := rfl
@[simp] theorem abImpl_4 : abImpl 4 = cy (sb95,sb96) := rfl
@[simp] theorem abImpl_5 : abImpl 5 = cy (sb60,sb61) := rfl
@[simp] theorem abImpl_6 : abImpl 6 = cy (sb40,sb41) := rfl
@[simp] theorem abImpl_7 : abImpl 7 = cy (sb6,sb3) := rfl
@[simp] theorem abImpl_8 : abImpl 8 = cp (sb6,sb3) := rfl
@[simp] theorem abImpl_9 : abImpl 9 = cp (sb40,sb41) := rfl
@[simp] theorem abImpl_10 : abImpl 10 = cp (sb60,sb61) := rfl
@[simp] theorem abImpl_11 : abImpl 11 = cp (sb95,sb96) := rfl
@[simp] theorem abImpl_12 : abImpl 12 = cx (sb95,sb96) := rfl
@[simp] theorem abImpl_13 : abImpl 13 = cx (sb60,sb61) := rfl
@[simp] theorem abImpl_14 : abImpl 14 = cx (sb40,sb41) := rfl
@[simp] theorem abImpl_15 : abImpl 15 = cx (sb6,sb3) := rfl
def ab : Anchor → PtBounds := abImpl

theorem ab_contains (i : Anchor) : Encloses (ab i) (anchorsAt Root.coordinates i) := by
  rw [anchorsAt_tape]
  fin_cases i <;> simp [ab,cy,cx,cp]
  · exact ⟨se6,se3⟩
  · exact ⟨se40,se41⟩
  · exact ⟨se60,se61⟩
  · exact ⟨se95,se96⟩
  · exact ⟨negBounds_contains se95,se96⟩
  · exact ⟨negBounds_contains se60,se61⟩
  · exact ⟨negBounds_contains se40,se41⟩
  · exact ⟨negBounds_contains se6,se3⟩
  · exact ⟨negBounds_contains se6,negBounds_contains se3⟩
  · exact ⟨negBounds_contains se40,negBounds_contains se41⟩
  · exact ⟨negBounds_contains se60,negBounds_contains se61⟩
  · exact ⟨negBounds_contains se95,negBounds_contains se96⟩
  · exact ⟨se95,negBounds_contains se96⟩
  · exact ⟨se60,negBounds_contains se61⟩
  · exact ⟨se40,negBounds_contains se41⟩
  · exact ⟨se6,negBounds_contains se3⟩

def diffB (a b : PtBounds) : PtBounds := (subBounds a.1 b.1,subBounds a.2 b.2)
def crossB (a b : PtBounds) : Bounds := subBounds (mulBounds a.1 b.2) (mulBounds a.2 b.1)
def normB (a : PtBounds) : Bounds := addBounds (mulBounds a.1 a.1) (mulBounds a.2 a.2)
def divB (a b : Bounds) : Bounds := mulBounds a ⟨b.hi⁻¹,b.lo⁻¹⟩
def DenOk (b : Bounds) : Prop := 0<b.lo ∨ b.hi<0
instance (b : Bounds) : Decidable (DenOk b) := by unfold DenOk; infer_instance

theorem diffB_sound {a b u v} (ha : Encloses a u) (hb : Encloses b v) :
    Encloses (diffB a b) (vsub u v) := ⟨subBounds_contains ha.1 hb.1,subBounds_contains ha.2 hb.2⟩
theorem crossB_sound {a b u v} (ha : Encloses a u) (hb : Encloses b v) :
    Contains (crossB a b) (cross u v) :=
  subBounds_contains (mulBounds_contains ha.1 hb.2) (mulBounds_contains ha.2 hb.1)
theorem normB_sound {a u} (ha : Encloses a u) : Contains (normB a) (sqNorm u) := by
  simpa [normB,sqNorm,pow_two] using addBounds_contains (mulBounds_contains ha.1 ha.1) (mulBounds_contains ha.2 ha.2)
theorem divB_sound {a b u v} (ha : Contains a u) (hb : Contains b v) (hd : DenOk b) :
    Contains (divB a b) (u/v) := by
  rw [div_eq_mul_inv]
  exact mulBounds_contains ha (Exact.Interval.inv ⟨hd,le_rfl,le_rfl⟩ hb)

def pairA (j : Fin 16) (k : Fin 2) := crossB (ab (anchorOfPair j)) (cb (ownersOfPair j k))
def pden (j : Fin 16) := subBounds (pairA j 0) (pairA j 1)
def pairB (j : Fin 16) : Fin 2 → Bounds :=
  let f := divB (negBounds (pairA j 1)) (pden j)
  ![f,subBounds (pointBounds 1) f]

def tri (j : Interior) (k : Fin 3) := cb (ownersOfTriple j k)
def uB (j : Interior) := diffB (tri j 1) (tri j 0)
def vB (j : Interior) := diffB (tri j 2) (tri j 0)
def tden (j : Interior) := crossB (uB j) (vB j)
def cden (j : Interior) := mulBounds (pointBounds 2) (tden j)
def circumB (j : Interior) : PtBounds :=
  let a := tri j 0
  let u := uB j
  let v := vB j
  (addBounds a.1 (divB (subBounds (mulBounds (normB u) v.2) (mulBounds u.2 (normB v))) (cden j)),
   addBounds a.2 (divB (subBounds (mulBounds u.1 (normB v)) (mulBounds (normB u) v.1)) (cden j)))
def tripleB (j : Interior) : Fin 3 → Bounds :=
  let z := diffB (circumB j) (tri j 0)
  let b := divB (crossB z (vB j)) (tden j)
  let c := divB (crossB (uB j) z) (tden j)
  ![subBounds (subBounds (pointBounds 1) b) c,b,c]

private theorem pairDenominators :
    (List.finRange 16).all (fun j => decide (DenOk (pden j))) = true := by native_decide

private theorem tripleDenominators :
    (List.finRange 20).all (fun j => decide (DenOk (cden j) ∧ DenOk (tden j))) = true := by native_decide

private theorem dens : (∀ j, DenOk (pden j)) ∧ (∀ j, DenOk (cden j) ∧ DenOk (tden j)) :=
  ⟨fun j => of_decide_eq_true (List.all_eq_true.mp pairDenominators j (List.mem_finRange j)),
    fun j => of_decide_eq_true (List.all_eq_true.mp tripleDenominators j (List.mem_finRange j))⟩
private theorem one_in_point_bounds : Contains (pointBounds 1) (1 : ℝ) := by
  simpa only [Rat.cast_one] using pointBounds_contains 1

theorem pairB_sound (j : Fin 16) (k : Fin 2) : Contains (pairB j k) (pairShares Root.coordinates j k) := by
  have h (i : Fin 2) := crossB_sound (ab_contains (anchorOfPair j)) (cb_contains (ownersOfPair j i))
  have r := divB_sound (negBounds_contains (h 1)) (subBounds_contains (h 0) (h 1)) (dens.1 j)
  fin_cases k
  · exact r
  · exact subBounds_contains one_in_point_bounds r

theorem tripleB_sound (j : Interior) (k : Fin 3) : Contains (tripleB j k) (tripleShares Root.coordinates j k) := by
  have h (i : Fin 3) := cb_contains (ownersOfTriple j i)
  have u := diffB_sound (h 1) (h 0)
  have v := diffB_sound (h 2) (h 0)
  have ju := normB_sound u
  have jv := normB_sound v
  have t := crossB_sound u v
  have d := mulBounds_contains (pointBounds_contains 2) t
  have zx := divB_sound (subBounds_contains (mulBounds_contains ju v.2) (mulBounds_contains u.2 jv)) d (dens.2 j).1
  have zy := divB_sound (subBounds_contains (mulBounds_contains u.1 jv) (mulBounds_contains ju v.1)) d (dens.2 j).1
  have q : Encloses (circumB j) (innerAt Root.coordinates j) :=
    ⟨addBounds_contains (h 0).1 zx,addBounds_contains (h 0).2 zy⟩
  have z := diffB_sound q (h 0)
  have b := divB_sound (crossB_sound z v) t (dens.2 j).2
  have c := divB_sound (crossB_sound u z) t (dens.2 j).2
  fin_cases k
  · exact subBounds_contains (subBounds_contains one_in_point_bounds b) c
  · exact b
  · exact c

def lamBox (j : Fin 36) : Bounds := ⟨referenceMultiplier j-1/10^29,referenceMultiplier j+1/10^29⟩
theorem lamBox_sound (i : Fin 36) : Contains (lamBox i) (multipliers i) := by
  have h := _root_.abs_lt.mp (original_multiplier_box i)
  unfold lamBox Contains
  push_cast
  constructor <;> linarith [h.1,h.2]

def rodBox (e : Rod) : Bounds :=
  if h : e.val<32 then
    mulBounds (lamBox (Fin.castAdd 20 (pairRow e h))) (pairB (pairRow e h) (pairSlot e))
  else mulBounds (lamBox (Fin.natAdd 16 (tripleRow e))) (tripleB (tripleRow e) (tripleSlot e))

theorem rodBox_sound (e : Rod) : Contains (rodBox e) (rodWeight Root.coordinates multipliers e) := by
  by_cases he : e.val<32
  · simpa only [rodBox,rodWeight,dite_eq_left he] using
      mulBounds_contains (lamBox_sound (Fin.castAdd 20 (pairRow e he))) (pairB_sound (pairRow e he) (pairSlot e))
  · simpa only [rodBox,rodWeight,dite_eq_right he] using
      mulBounds_contains (lamBox_sound (Fin.natAdd 16 (tripleRow e))) (tripleB_sound (tripleRow e) (tripleSlot e))

@[noinline] private def checkWeight (p : Packet) (e : Rod) : Bool :=
  let bound := rodBox e
  let w := weight p e
  decide (w - 1/2^59 ≤ bound.lo ∧ bound.hi ≤ w + 1/2^59)

@[noinline] private def checkWeights (p : Packet) : Bool :=
  (List.finRange 92).all (checkWeight p)

private theorem stressChecked : checkWeights proposal = true := by native_decide

private theorem stressCheck (e : Rod) : weight proposal e-1/2^59 ≤ (rodBox e).lo ∧
      (rodBox e).hi ≤ weight proposal e+1/2^59 :=
  of_decide_eq_true (List.all_eq_true.mp stressChecked e (List.mem_finRange e))

theorem weights_near (e : Rod) :
    |rodWeight Root.coordinates multipliers e - (weight proposal e:ℝ)| ≤ 1/2^59 := by
  obtain ⟨hl,hu⟩ := rodBox_sound e
  have a : (weight proposal e:ℝ)-1/2^59 ≤ (rodBox e).lo := by
    have bound := (Rat.cast_le (K := ℝ)).mpr (stressCheck e).1
    push_cast at bound
    exact bound
  have b : ((rodBox e).hi:ℝ) ≤ (weight proposal e:ℝ)+1/2^59 := by
    have bound := (Rat.cast_le (K := ℝ)).mpr (stressCheck e).2
    push_cast at bound
    exact bound
  exact _root_.abs_le.mpr ⟨by linarith,by linarith⟩

end DiskCovering.N26.Lower.Candidate.Response
