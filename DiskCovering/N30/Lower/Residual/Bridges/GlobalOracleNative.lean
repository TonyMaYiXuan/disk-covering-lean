module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Energy.Schur.HermitianSchurNative
public import DiskCovering.Energy.Schur.HermitianSchurBridge
public import DiskCovering.N30.Lower.Energy.HermitianObstruction
public import DiskCovering.N30.Lower.Energy.SchurRLT
public import DiskCovering.N30.Lower.Residual.CyclicDP.GlobalOracleRealization
import Mathlib.Tactic

@[expose] public section

/-!
Kernel-proved soundness and decoder bridge for the pure-`Init` K5 Hermitian
obstruction and Schur-RLT certificate checkers operating directly on decoded
`CompactStream` integer arrays.

Key architectural properties:
1. **Interval-Evaluator Abstraction (`IvOps`)**: All interval primitives
   (`mul`, `sq`, `div`, `sin`, `cos`, `asin`) are parameterized over an
   arbitrary `IvOps` record with a `Sound` enclosure certificate. This proves
   soundness simultaneously for standard `FixedInterval.FixedIv` (`IvOps.std`)
   and any certified fast interval backend (such as table-accelerated trig and
   bit-shift multiplication) without duplicating geometric proofs.
2. **Trigonometric Table & Concavity Shortcut (`buildTrigTable`, `lowerArcTermTbl`)**:
   Proves exact containment of the incremental angle-addition trigonometric
   table, linear secant interpolation on grid cells, and endpoint minimization
   when `a cos t + b sin t > 0` on an interval of width `< 3 < π`, using exact
   downward floor rounding for linear angle terms across all signs of `m`.
3. **Schur Callbacks (`HermitianSchurNative`)**: Connects `buildLeafTerms`,
   `checkSchurBlock`, and `checkRLTLeaf` directly to
   `HermitianSchurNative.checkTerms` and `HermitianSchurNative.checkSymmetricTable`
   via `HermitianSchurBridge.checkTerms_eq` and `checkSymmetricInt_eq`.
4. **Payload-Parameterized Exclusions**: All top-level exclusion theorems
   (`hermitian_payload_excluded`, `schur_payload_excluded`, and their variants)
   quantify over abstract `payload: CompactStream.Payload`, keeping concrete
   encoded streams out of theorem goal types.
-/

namespace DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative

open DiskCovering.Exact.Certificate.CompactStream (Payload)
open DiskCovering.Energy.Schur
open DiskCovering.Energy.Schur.HermitianSchurBridge
  (encodeAtom encodeTerms checkTerms_eq checkSymmetricInt_eq)
open DiskCovering.Energy.Schur.Exact.HermitianSchur (Atom Terms)
open DiskCovering.Energy.Schur.SharedSchurKernel
  (Block relabel scale diagonal eval_append eval_relabel eval_scale)
open DiskCovering.Exact.Root.IntegerDifferenceClosure
  (Edge edgeFold baseWeight matrixGet matrixOfFn matrixOfFn_get relax closeFrom)
open DiskCovering.N30.Root (radius upperRadius)
open DiskCovering.N30.Lower.Residual.Interface (rho_lt_upperRadius)
open DiskCovering.N30.Lower.Exact.FixedInterval
open DiskCovering.N30.Lower.Exact.FixedInterval.FixedIv
open DiskCovering.N30.Lower.Geometry.StarAreaReduction (A0)
open DiskCovering.N30.Lower.Residual.Frontend.RealizationBridge
  (K5PhysicalState ofComplex ofComplex_toComplex complex_norm_sq_eq)
open DiskCovering.N30.Lower.Energy.HermitianObstruction
  (angleScale arcStep tauLo tauHi a0HiQ TriFace
   DelCut AvorCut FootprintTangent ArcRow ArcFlow
   HermitianLeaf HermitianTree HermitianCert
   canonFace edgeCountIn unitRods relaxHopStep computeHopDists
   mkFin? leafChordTerms leafTangentTerms leafCapCTerms leafDelTerms leafAvorTerms
   HermitianRealization liftedAngle scaledAngle
   a0_le_a0HiQ tauLo_le le_tauHi
   anchor_equal_rod_le face_equal_rod_le del_cut_nonpos avor_cut_nonpos
   anchor_footprint_tangent_sound secant_trig_lower convex_winding_jensen
   computeHopDists_sound)
open DiskCovering.N30.Lower.Energy.SchurRLT
  (DihedralElem RLTTriple CurvatureMode RLTLeaf HyperplaneTree SchurRLTCert
   triIndex kEntryInt kEntryQ anchorPermFn stepPermFn schurBlock
   qCos cos_eq_tangent_plus_qCos eq20_qCos_monotone
   rlt_form_nonneg gershgorin_strict_pos boundaryFormF eval_buildKTerms_eq_boundaryFormF
   SchurRLTRealization)
open DiskCovering.N30.Lower.Residual.CyclicDP.GlobalOracleRealization
  (sqNorm_reflect orient_eq_sum_cross orient_reflect face_orient_half_le_A0
   cover_rho_pos gapRad_le_two_arcsin_rho
   dihedralOwnerIdx dihedralTransportData dihedralTransportData_valid
   dihedralTransportData_reverse dihedral_anchor_incidence_false dihedral_anchor_incidence_true
   audit_area_O_le audit_area_S_le
   PhysicalOrientedTriangulationMatch PhysicalK1TriangulationMatch
   PhysicalSchurTriangulationMatch)
open DiskCovering.N30.Lower.Residual.CyclicDP.Verifier
  (PartitionTree SkelMeta DomainSpec LeafObligation wordInObligation
   validatePartitionTree checkAllEmptyLeaves)
open DiskCovering.N30.Lower.Residual.Frontend.SkeletonRealization
  (extractedShellWord PhysicalSkeletonEmbedding PhysicalCandEdgeMatchShifted
   ActiveLeafPhysicalDischarge partition_tree_unified_physical_excluded)
open DiskCovering.Energy.Analytic.CircleAnchorArea (sineArea_lower_two_pi_concave)
open DiskCovering.Energy.Graph.Exact.ClosedTurnGaps (prefixSum prefix_angle)
open DiskCovering.Energy.Graph.Exact.CyclicAngleTransport
  (anglePrefix Data reflect sqDist_reflect)
open DiskCovering.N30.Lower.Geometry.ShortTurnPath (prefix_eq_turn_of_edge_bound)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross dot length length_nonneg length_sq sqDist_eq sqNorm vsub)
open scoped BigOperators Classical

/-! ## Section 1: Pure `IntStream` Primitives & `IvOps` Interval Abstraction -/

/-- Tail-recursive index universal quantifier matching `(List.range n).all f`. -/
def allIdxAux (n i : Nat) (f : Nat → Bool) : Bool :=
  if i < n then
    if f i then allIdxAux n (i + 1) f else false
  else true
termination_by n - i

@[inline] def allIdx (n : Nat) (f : Nat → Bool) : Bool :=
  allIdxAux n 0 f

/-- Tail-recursive index existential quantifier matching `(List.range n).any f`. -/
def anyIdxAux (n i : Nat) (f : Nat → Bool) : Bool :=
  if i < n then
    if f i then true else anyIdxAux n (i + 1) f
  else false
termination_by n - i

@[inline] def anyIdx (n : Nat) (f : Nat → Bool) : Bool :=
  anyIdxAux n 0 f

/-- Tail-recursive array universal quantifier matching `a.toList.all f`. -/
def allArrayAux {α : Type} (a : Array α) (i : Nat) (f : α → Bool) : Bool :=
  if h : i < a.size then
    if f a[i] then allArrayAux a (i + 1) f else false
  else true
termination_by a.size - i

@[inline] def allArray {α : Type} (a : Array α) (f : α → Bool) : Bool :=
  allArrayAux a 0 f

/-- Tail-recursive array existential quantifier matching `a.toList.any f`. -/
def anyArrayAux {α : Type} (a : Array α) (i : Nat) (f : α → Bool) : Bool :=
  if h : i < a.size then
    if f a[i] then true else anyArrayAux a (i + 1) f
  else false
termination_by a.size - i

@[inline] def anyArray {α : Type} (a : Array α) (f : α → Bool) : Bool :=
  anyArrayAux a 0 f

@[inline] def readInt (data : Array Int) (pos : Nat) : Option (Int × Nat) :=
  if h : pos < data.size then some (data[pos], pos + 1) else none

@[inline] def readNat (data : Array Int) (pos : Nat) : Option (Nat × Nat) :=
  match readInt data pos with
  | none => none
  | some (x, p1) => if x < 0 then none else some (x.toNat, p1)

@[inline] def readBool (data : Array Int) (pos : Nat) : Option (Bool × Nat) :=
  match readInt data pos with
  | none => none
  | some (x, p1) =>
    if x == 0 then some (false, p1)
    else if x == 1 then some (true, p1)
    else none

@[inline] def readRat (data : Array Int) (pos : Nat) : Option (Rat × Nat) :=
  match readInt data pos with
  | none => none
  | some (num, p1) =>
    match readInt data p1 with
    | none => none
    | some (den, p2) =>
      if den ≤ 0 then none
      else some (mkRat num den.toNat, p2)

@[inline] def readNatTriple (data : Array Int) (pos : Nat) : Option ((Nat × Nat × Nat) × Nat) :=
  match readNat data pos with
  | none => none
  | some (a, p1) =>
    match readNat data p1 with
    | none => none
    | some (b, p2) =>
      match readNat data p2 with
      | none => none
      | some (c, p3) => some ((a, b, c), p3)

def readArrayAux {α : Type} (readElem : Array Int → Nat → Option (α × Nat))
    (data : Array Int) : Nat → Nat → Array α → Option (Array α × Nat)
  | 0, pos, acc => some (acc, pos)
  | rem + 1, pos, acc =>
    match readElem data pos with
    | none => none
    | some (x, pos') => readArrayAux readElem data rem pos' (acc.push x)

def readArray {α : Type} (readElem : Array Int → Nat → Option (α × Nat))
    (data : Array Int) (pos : Nat) : Option (Array α × Nat) :=
  match readNat data pos with
  | none => none
  | some (n, p1) => readArrayAux readElem data n p1 (Array.emptyWithCapacity n)

def readList {α : Type} (readElem : Array Int → Nat → Option (α × Nat))
    (data : Array Int) (pos : Nat) : Option (List α × Nat) :=
  match readArray readElem data pos with
  | none => none
  | some (arr, p1) => some (arr.toList, p1)

def readIntArray (data : Array Int) (pos : Nat) : Option (Array Int × Nat) :=
  readArray readInt data pos

def readNatArray (data : Array Int) (pos : Nat) : Option (Array Nat × Nat) :=
  readArray readNat data pos

private theorem allIdxAux_eq (n i : Nat) (f : Nat → Bool) :
    allIdxAux n i f = (List.range' i (n - i)).all f := by
  unfold allIdxAux
  split
  · next hlt =>
    have hsub : n - i = (n - (i + 1)) + 1 := by omega
    rw [hsub, List.range'_succ, List.all_cons]
    cases hf : f i
    · simp
    · simp only [Bool.true_and, ↓reduceIte]
      exact allIdxAux_eq n (i + 1) f
  · next hge =>
    have hsub : n - i = 0 := by omega
    simp [hsub]
termination_by n - i

theorem allIdx_eq_range_all (n : Nat) (f : Nat → Bool) :
    allIdx n f = (List.range n).all f := by
  unfold allIdx
  rw [allIdxAux_eq, Nat.sub_zero, List.range_eq_range']

private theorem anyIdxAux_eq (n i : Nat) (f : Nat → Bool) :
    anyIdxAux n i f = (List.range' i (n - i)).any f := by
  unfold anyIdxAux
  split
  · next hlt =>
    have hsub : n - i = (n - (i + 1)) + 1 := by omega
    rw [hsub, List.range'_succ, List.any_cons]
    cases hf : f i
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      exact anyIdxAux_eq n (i + 1) f
    · simp
  · next hge =>
    have hsub : n - i = 0 := by omega
    simp [hsub]
termination_by n - i

theorem anyIdx_eq_range_any (n : Nat) (f : Nat → Bool) :
    anyIdx n f = (List.range n).any f := by
  unfold anyIdx
  rw [anyIdxAux_eq, Nat.sub_zero, List.range_eq_range']

private theorem allArrayAux_eq {α : Type} (a : Array α) (i : Nat) (f : α → Bool) :
    allArrayAux a i f = (a.toList.drop i).all f := by
  unfold allArrayAux
  split
  · next hlt =>
    have hdrop : a.toList.drop i = a[i] :: a.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]
      simp
    rw [hdrop, List.all_cons]
    cases hf : f a[i]
    · simp
    · simp only [Bool.true_and, ↓reduceIte]
      exact allArrayAux_eq a (i + 1) f
  · next hge =>
    have hdrop : a.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hge)
    simp [hdrop]
termination_by a.size - i

theorem allArray_eq_toList_all {α : Type} (a : Array α) (f : α → Bool) :
    allArray a f = a.toList.all f := by
  unfold allArray
  simpa using allArrayAux_eq a 0 f

private theorem anyArrayAux_eq {α : Type} (a : Array α) (i : Nat) (f : α → Bool) :
    anyArrayAux a i f = (a.toList.drop i).any f := by
  unfold anyArrayAux
  split
  · next hlt =>
    have hdrop : a.toList.drop i = a[i] :: a.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]
      simp
    rw [hdrop, List.any_cons]
    cases hf : f a[i]
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      exact anyArrayAux_eq a (i + 1) f
    · simp
  · next hge =>
    have hdrop : a.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hge)
    simp [hdrop]
termination_by a.size - i

theorem anyArray_eq_toList_any {α : Type} (a : Array α) (f : α → Bool) :
    anyArray a f = a.toList.any f := by
  unfold anyArray
  simpa using anyArrayAux_eq a 0 f

/-- Certified fixed-point interval evaluator interface at scale `S = 2^64`.
Parameterizing the native checkers over `IvOps` covers both `FixedInterval.FixedIv`
and table-accelerated / bit-shift native interval backends uniformly. -/
structure IvOps where
  mul : FixedIv → FixedIv → FixedIv
  sq : FixedIv → FixedIv
  div : FixedIv → FixedIv → Option FixedIv
  sin : FixedIv → FixedIv
  cos : FixedIv → FixedIv
  asin : FixedIv → Option FixedIv

/-- Soundness contract for an `IvOps` interval backend. -/
structure IvOps.Sound (ops : IvOps) : Prop where
  mul_contains : ∀ {a b : FixedIv} {x y : ℝ},
    a.Contains x → b.Contains y → (ops.mul a b).Contains (x * y)
  sq_contains : ∀ {a : FixedIv} {x : ℝ},
    a.Contains x → (ops.sq a).Contains (x ^ 2)
  div_contains : ∀ {a b r : FixedIv} {x y : ℝ},
    ops.div a b = some r → a.Contains x → b.Contains y → r.Contains (x / y)
  sin_contains : ∀ {a : FixedIv} {x : ℝ},
    a.Contains x → (ops.sin a).Contains (Real.sin x)
  cos_contains : ∀ {a : FixedIv} {x : ℝ},
    a.Contains x → (ops.cos a).Contains (Real.cos x)
  asin_contains : ∀ {a r : FixedIv} {x : ℝ},
    a.Contains x → ops.asin a = some r → r.Contains (Real.arcsin x)

/-- Standard `FixedInterval.FixedIv` backend. -/
def IvOps.std : IvOps where
  mul := FixedIv.mul
  sq := FixedIv.sq
  div := FixedIv.div
  sin := FixedIv.sin
  cos := FixedIv.cos
  asin := FixedIv.asin

theorem IvOps.std_sound : IvOps.std.Sound where
  mul_contains := fun hx hy => FixedIv.mul_contains hx hy
  sq_contains := fun hx => FixedIv.sq_contains hx
  div_contains := fun h hx hy => (FixedIv.div_contains h hx hy).1
  sin_contains := fun hx => FixedIv.sin_contains hx
  cos_contains := fun hx => FixedIv.cos_contains hx
  asin_contains := fun hx h => (FixedIv.asin_contains h hx).1

/-! ### Pure Rational & Flattened Hermitian Term Helpers -/

@[inline] def fixedLoQ (iv : FixedIv) : Rat := mkRat iv.lo S.toNat
@[inline] def fixedHiQ (iv : FixedIv) : Rat := mkRat iv.hi S.toNat
@[inline] def ratAbs (q : Rat) : Rat := if q < 0 then -q else q
@[inline] def ratOfInt (z : Int) : Rat := mkRat z 1
@[inline] def ratOfNat (n : Nat) : Rat := mkRat (Int.ofNat n) 1
@[inline] def ratDiv (a b : Rat) : Rat := a * b.inv
@[inline] def ratSq (q : Rat) : Rat := q * q

/-- Pure-`Init` representation of Hermitian quadratic atoms (`tag`: 0=norm, 1=rod, 2=cross). -/
abbrev HTerm := Int × Nat × Nat × Nat × Nat
abbrev HTerms := List HTerm

@[inline] def mkHTerm (q : Rat) (tag a b : Nat) : HTerm :=
  (q.num, q.den, tag, a, b)

def scaleHTerms (c : Rat) (ts : HTerms) : HTerms :=
  ts.map fun (num, den, tag, a, b) =>
    let q := c * mkRat num den
    (q.num, q.den, tag, a, b)

theorem S_toNat_cast : ((S.toNat : Nat) : ℚ) = (S : ℚ) := by decide
theorem angleScale_toNat_cast : ((angleScale.toNat : Nat) : ℚ) = (angleScale : ℚ) := by decide

theorem fixedLoQ_eq (iv : FixedIv) : fixedLoQ iv = (iv.lo : ℚ) / (S : ℚ) := by
  unfold fixedLoQ
  rw [Rat.mkRat_eq_div, S_toNat_cast]

theorem fixedHiQ_eq (iv : FixedIv) : fixedHiQ iv = (iv.hi : ℚ) / (S : ℚ) := by
  unfold fixedHiQ
  rw [Rat.mkRat_eq_div, S_toNat_cast]

theorem ratOfInt_eq (z : Int) : ratOfInt z = (z : ℚ) := by
  unfold ratOfInt
  rw [Rat.mkRat_eq_div]
  simp

theorem ratOfNat_eq (n : Nat) : ratOfNat n = (n : ℚ) := by
  unfold ratOfNat
  rw [Rat.mkRat_eq_div]
  simp

theorem ratAbs_eq (q : ℚ) : ratAbs q = |q| := by
  unfold ratAbs
  by_cases h : q < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.mp h)]

theorem ratDiv_eq (a b : ℚ) : ratDiv a b = a / b := by
  unfold ratDiv
  rfl

theorem mkRat_zero_one : mkRat 0 1 = (0 : ℚ) := by decide
theorem mkRat_one_one : mkRat 1 1 = (1 : ℚ) := by decide
theorem mkRat_neg_one_one : mkRat (-1) 1 = (-1 : ℚ) := by decide
theorem mkRat_one_two : mkRat 1 2 = (1 / 2 : ℚ) := by rw [Rat.mkRat_eq_div]; norm_num
theorem mkRat_one_three : mkRat 1 3 = (1 / 3 : ℚ) := by rw [Rat.mkRat_eq_div]; norm_num
theorem mkRat_one_four : mkRat 1 4 = (1 / 4 : ℚ) := by rw [Rat.mkRat_eq_div]; norm_num
theorem mkRat_one_eight : mkRat 1 8 = (1 / 8 : ℚ) := by rw [Rat.mkRat_eq_div]; norm_num
theorem mkRat_one_thousand : mkRat 1 1000 = (1 / 1000 : ℚ) := by rw [Rat.mkRat_eq_div]; norm_num
theorem mkRat_four_40320 : mkRat 4 40320 = (4 / 40320 : ℚ) := by rw [Rat.mkRat_eq_div]; norm_num

theorem a0HiQ_native_eq : mkRat 12990381056766579702 (10 ^ 19) = a0HiQ := by
  rw [Rat.mkRat_eq_div]; norm_num [a0HiQ]

/-! ## Section 2: Native DBM Closure & Combinatorial Triangulation Audits -/

def dbmEdgeFold (i j : Nat) : List Edge → Int → Int
  | [], acc => acc
  | e :: es, acc =>
    dbmEdgeFold i j es (if e.source == i && e.target == j then min acc e.weight else acc)

@[inline] def dbmGet (top : Int) (M : Array (Array Int)) (i j : Nat) : Int :=
  (M.getD i #[]).getD j top

def dbmRelaxK (B : Nat) (top : Int) (M : Array (Array Int)) (k : Nat) : Array (Array Int) :=
  Array.ofFn fun i : Fin B =>
    let mik := dbmGet top M i.val k
    Array.ofFn fun j : Fin B =>
      min (dbmGet top M i.val j.val) (mik + dbmGet top M k j.val)

def dbmCloseAux (B : Nat) (top : Int) (k : Nat) (M : Array (Array Int)) : Array (Array Int) :=
  if k < B then dbmCloseAux B top (k + 1) (dbmRelaxK B top M k) else M
termination_by B - k

def closeDBM (B : Nat) (edges : List Edge) : Array (Array Int) :=
  let top := 10 * angleScale
  let m0 := Array.ofFn fun i : Fin B =>
    Array.ofFn fun j : Fin B =>
      dbmEdgeFold i.val j.val edges (if i.val == j.val then 0 else top)
  dbmCloseAux B top 0 m0

def dbmInfeasible (B : Nat) (dbm : Array (Array Int)) : Bool :=
  let top := 10 * angleScale
  anyIdx B fun j => dbmGet top dbm j j < 0

theorem dbmEdgeFold_eq (i j : Nat) (edges : List Edge) (acc : Int) :
    dbmEdgeFold i j edges acc = edgeFold i j edges acc := by
  induction edges generalizing acc with
  | nil => rfl
  | cons e es ih => exact ih _

theorem dbmGet_eq_matrixGet {B : Nat} (top : Int) (M : Array (Array Int)) (i j : Fin B) :
    dbmGet top M i.val j.val = matrixGet top M i j := by
  unfold dbmGet matrixGet
  by_cases hi : i.val < M.size
  · simp only [Array.getD, hi, ↓reduceDIte, Array.getElem?_eq_getElem, Option.getD_some]
    by_cases hj : j.val < M[i.val].size
    · simp [hj]
    · simp [hj]
  · simp [Array.getD, hi]

theorem dbmRelaxK_eq {B : Nat} (top : Int) (M : Array (Array Int)) (k : Fin B) :
    dbmRelaxK B top M k.val = relax top M k := by
  unfold dbmRelaxK relax matrixOfFn
  congr 1; funext i; dsimp only; congr 1; funext j
  simp [dbmGet_eq_matrixGet]

private theorem dbmCloseAux_eq (B : Nat) (top : Int) (k : Nat) (M : Array (Array Int)) :
    dbmCloseAux B top k M = ((List.finRange B).drop k).foldl (relax top) M := by
  unfold dbmCloseAux
  split
  · next hlt =>
    have hdrop : (List.finRange B).drop k = ⟨k, hlt⟩ :: (List.finRange B).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]
      simp
    rw [hdrop, List.foldl_cons, dbmRelaxK_eq top M ⟨k, hlt⟩]
    exact dbmCloseAux_eq B top (k + 1) (relax top M ⟨k, hlt⟩)
  · next hge =>
    have hdrop : (List.finRange B).drop k = [] :=
      List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hge)
    simp [hdrop]
termination_by B - k

theorem closeDBM_eq (B : Nat) (edges : List Edge) :
    closeDBM B edges = DiskCovering.N30.Lower.Energy.HermitianObstruction.closeDBM B edges := by
  unfold closeDBM DiskCovering.N30.Lower.Energy.HermitianObstruction.closeDBM
    DiskCovering.Exact.Root.IntegerDifferenceClosure.run closeFrom
  rw [dbmCloseAux_eq]
  simp only [List.drop_zero]
  congr 1
  unfold matrixOfFn baseWeight
  congr 1; funext i; congr 1; funext j
  rw [dbmEdgeFold_eq]
  by_cases h : i.val = j.val <;> simp [h]

theorem dbmInfeasible_eq (B : Nat) (dbm : Array (Array Int)) :
    dbmInfeasible B dbm = DiskCovering.N30.Lower.Energy.HermitianObstruction.dbmInfeasible B dbm := by
  unfold dbmInfeasible DiskCovering.N30.Lower.Energy.HermitianObstruction.dbmInfeasible
  rw [anyIdx_eq_range_any]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hneg⟩
    refine ⟨⟨j, hj⟩, ?_⟩
    rw [← dbmGet_eq_matrixGet]; exact hneg
  · rintro ⟨j, hneg⟩
    refine ⟨j.val, j.isLt, ?_⟩
    rw [dbmGet_eq_matrixGet]; exact hneg

def auditPlanarTriangulation (n B K : Nat) (faces : Array TriFace) : Bool :=
  let fl := faces.toList
  let iii := fl.filter fun (u, v, w) => B ≤ u && B ≤ v && B ≤ w
  3 ≤ B && B < n && 3 ≤ K && K < n - B &&
  faces.size == 2 * n - B - 2 &&
  fl.all (fun (u, v, w) => u < n && v < n && w < n && u != v && v != w && u != w) &&
  allIdx B (fun j =>
    let jn := (j + 1) % B
    edgeCountIn fl j jn == 1 && edgeCountIn fl jn j == 0) &&
  fl.all (fun (u, v, w) =>
    [(u, v), (v, w), (w, u)].all fun (a, b) =>
      let isBnd := a < B && b == (a + 1) % B
      if isBnd then edgeCountIn fl a b == 1 && edgeCountIn fl b a == 0
      else edgeCountIn fl a b == 1 && edgeCountIn fl b a == 1) &&
  allIdx K (fun i =>
    let u := B + i
    let v := B + (i + 1) % K
    edgeCountIn iii u v == 1 && edgeCountIn iii v u == 0) &&
  iii.all (fun (u, v, w) =>
    [(u, v), (v, w), (w, u)].all fun (a, b) =>
      let isSh := B ≤ a && a < B + K && b == B + (a - B + 1) % K
      if isSh then edgeCountIn iii a b == 1 && edgeCountIn iii b a == 0
      else edgeCountIn iii a b == 1 && edgeCountIn iii b a == 1)

def checkWordMatchesFaces (B K : Nat) (word : Array Nat) (faces : Array TriFace) : Bool :=
  word.size == K &&
  word.toList.sum == B &&
  allIdx K fun k =>
    let cnt := faces.toList.foldl (fun acc (u, v, w) =>
      let oCnt := (if u < B then 1 else 0) + (if v < B then 1 else 0) + (if w < B then 1 else 0)
      if oCnt == 2 && (u == B + k || v == B + k || w == B + k) then acc + 1 else acc) 0
    cnt == word.getD k 0

def checkK1FaceIso (n B : Nat) (k1Faces entryFaces : Array TriFace)
    (shift : Nat) (mirror : Bool) (isoMap isoInv : Array Nat) : Bool :=
  0 < B && B ≤ n &&
  isoMap.size == n && isoInv.size == n &&
  k1Faces.size == entryFaces.size &&
  allIdx n (fun i =>
    let y := isoMap.getD i n
    let x := isoInv.getD i n
    y < n && x < n && isoInv.getD y n == i && isoMap.getD x n == i) &&
  allIdx B (fun j =>
    let target := if mirror then (shift % B + B - j % B) % B else (shift + j) % B
    isoMap.getD j n == target) &&
  (let c2 := entryFaces.toList.map fun f => canonFace f mirror
   let c1m := k1Faces.toList.map fun (a, b, c) =>
     canonFace (isoMap.getD a n, isoMap.getD b n, isoMap.getD c n) false
   c1m.all (fun f => c2.contains f) && c2.all (fun f => c1m.contains f))

theorem auditPlanarTriangulation_eq (n B K : Nat) (faces : Array TriFace) :
    auditPlanarTriangulation n B K faces =
      DiskCovering.N30.Lower.Energy.HermitianObstruction.auditPlanarTriangulation n B K faces := by
  unfold auditPlanarTriangulation DiskCovering.N30.Lower.Energy.HermitianObstruction.auditPlanarTriangulation
  simp only [allIdx_eq_range_all]

theorem checkWordMatchesFaces_eq (B K : Nat) (word : Array Nat) (faces : Array TriFace) :
    checkWordMatchesFaces B K word faces =
      DiskCovering.N30.Lower.Energy.HermitianObstruction.checkWordMatchesFaces B K word faces := by
  unfold checkWordMatchesFaces DiskCovering.N30.Lower.Energy.HermitianObstruction.checkWordMatchesFaces
  simp only [allIdx_eq_range_all]

theorem checkK1FaceIso_eq (n B : Nat) (k1Faces entryFaces : Array TriFace)
    (shift : Nat) (mirror : Bool) (isoMap isoInv : Array Nat) :
    checkK1FaceIso n B k1Faces entryFaces shift mirror isoMap isoInv =
      DiskCovering.N30.Lower.Energy.HermitianObstruction.checkK1FaceIso n B k1Faces entryFaces shift mirror isoMap isoInv := by
  unfold checkK1FaceIso DiskCovering.N30.Lower.Energy.HermitianObstruction.checkK1FaceIso
  simp only [allIdx_eq_range_all]

/-! ## Section 3: Trigonometric Table (`buildTrigTable`) & `lowerArcTermTbl` Soundness -/

def buildTrigTableAux (ops : IvOps) (stepRad : FixedIv) (rem : Nat) (curC curS : FixedIv)
    (acc : Array (Int × Int × Int × Int)) : Array (Int × Int × Int × Int) :=
  match rem with
  | 0 => acc
  | r + 1 =>
    let co := ops.cos stepRad
    let sn := ops.sin stepRad
    let nextC := FixedIv.sub (ops.mul curC co) (ops.mul curS sn)
    let nextS := FixedIv.add (ops.mul curC sn) (ops.mul curS co)
    buildTrigTableAux ops stepRad r nextC nextS (acc.push (curC.lo, curC.hi, curS.lo, curS.hi))

def buildTrigTable (ops : IvOps) (hiMax : Int) : Array (Int × Int × Int × Int) :=
  let stepRad := FixedIv.ofFrac arcStep angleScale
  let nPts := (hiMax / arcStep).toNat + 3
  buildTrigTableAux ops stepRad nPts FixedIv.one FixedIv.zero (Array.emptyWithCapacity nPts)

/-- Sound table-based lower bound on `min_{t ∈ [lo/angleScale, hi/angleScale]} (a cos t + b sin t - m t)`.
Uses exact downward floor division `fdivPos` for linear `m * t` terms across all signs of `m`. -/
def lowerArcTermTbl (tbl : Array (Int × Int × Int × Int)) (a b m lo hi : Int) : Rat :=
  let trigScale : Int := S
  let atPt (j : Nat) : Int :=
    let (clo, chi, slo, shi) := tbl.getD j (-S, S, -S, S)
    let cv := if 0 ≤ a then clo else chi
    let sv := if 0 ≤ b then slo else shi
    a * cv + b * sv + fdivPos (-(m * Int.ofNat j * arcStep * trigScale)) angleScale
  let interp (x : Int) : Int :=
    let k := (x / arcStep).toNat
    let t := x - Int.ofNat k * arcStep
    fdivPos ((arcStep - t) * atPt k + t * atPt (k + 1)) arcStep
  let err : Int := cdivPos ((Int.ofNat (a.natAbs + b.natAbs)) * arcStep * arcStep * trigScale) (8 * angleScale * angleScale)
  let lv := interp lo - err
  let rv := interp hi - err
  let j0 := ((lo + arcStep - 1) / arcStep).toNat
  let j1 := (hi / arcStep).toNat
  let res :=
    if hi - lo < 3 * angleScale &&
       0 < min (lv + fdivPos (m * lo * trigScale) angleScale) (rv + fdivPos (m * hi * trigScale) angleScale) then
      min lv rv
    else
      (List.range (if j0 ≤ j1 then j1 - j0 + 1 else 0)).foldl
        (fun acc dj => min acc (atPt (j0 + dj) - err)) (min lv rv)
  mkRat res trigScale.toNat

def evalArcPoint (ops : IvOps) (a b m xInt : Int) : FixedIv :=
  let t := FixedIv.ofFrac xInt angleScale
  let c := ops.cos t
  let s := ops.sin t
  FixedIv.sub (FixedIv.add (FixedIv.scaleInt a c) (FixedIv.scaleInt b s)) (FixedIv.scaleInt m t)

def minArcGridAux (ops : IvOps) (a b m hi : Int) : Nat → Int → Int → Int
  | 0, _, acc => min acc (evalArcPoint ops a b m hi).lo
  | fuel + 1, cur, acc =>
    let acc' := min acc (evalArcPoint ops a b m cur).lo
    if hi ≤ cur then acc'
    else minArcGridAux ops a b m hi fuel (min hi (cur + arcStep)) acc'

def lowerArcTermQ (ops : IvOps) (a b m lo hi : Int) : Rat :=
  let steps := if hi ≤ lo then 1 else ((hi - lo) / arcStep).toNat + 2
  let minLo := minArcGridAux ops a b m hi steps lo (evalArcPoint ops a b m lo).lo
  let M : Rat := ratOfNat (a.natAbs + b.natAbs)
  let h : Rat := mkRat arcStep angleScale.toNat
  mkRat minLo S.toNat - M * h * h * mkRat 1 8

def angularFormCredit (ops : IvOps) (B : Nat) (dbm : Array (Array Int))
    (rows : List ArcRow) (flows : List ArcFlow) : Option Rat :=
  if dbmInfeasible B dbm then none
  else
    let top := 10 * angleScale
    let okRows := rows.all fun r => r.i < r.j && r.j < B
    let okFlows := flows.all fun fl => fl.i < B && fl.j < B && 0 ≤ fl.weight
    if !(okRows && okFlows) then none
    else
      let tbl := if rows.isEmpty then #[] else buildTrigTable ops tauHi
      let rowCred := rows.foldl (fun acc r =>
        let lo := -dbmGet top dbm r.j r.i
        let hiB := dbmGet top dbm r.i r.j
        let term :=
          if 0 ≤ lo && lo ≤ hiB && hiB ≤ tauHi then lowerArcTermTbl tbl r.a r.b r.m lo hiB
          else lowerArcTermQ ops r.a r.b r.m lo hiB
        acc + term) (mkRat 0 1)
      let flowCred := flows.foldl (fun acc fl =>
        let u := dbmGet top dbm fl.i fl.j
        acc - mkRat (fl.weight * u) angleScale.toNat) (mkRat 0 1)
      let gradSum := (List.range B).foldl (fun acc k =>
        if k == 0 then acc
        else
          let gk :=
            rows.foldl (fun g r => g + (if r.j == k then r.m else 0) - (if r.i == k then r.m else 0)) 0 +
            flows.foldl (fun g fl => g + (if fl.j == k then fl.weight else 0) - (if fl.i == k then fl.weight else 0)) 0
          acc + min 0 gk) (0 : Int)
      some (rowCred + flowCred + mkRat (tauHi * gradSum) angleScale.toNat)

noncomputable section

/-- Soundness invariant for an angle-step trigonometric enclosure table. -/
def TrigTableValid (tbl : Array (Int × Int × Int × Int)) : Prop :=
  ∀ (j : Nat) (hj : j < tbl.size),
    let (clo, chi, slo, shi) := tbl[j]
    (FixedIv.mk clo chi).Contains (Real.cos ((j : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ)))) ∧
    (FixedIv.mk slo shi).Contains (Real.sin ((j : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ))))

private theorem buildTrigTableAux_sound (ops : IvOps) (hops : ops.Sound)
    {stepRad : FixedIv} (hstep : stepRad.Contains ((arcStep : ℝ) / (angleScale : ℝ))) :
    ∀ (rem : Nat) (curC curS : FixedIv) (acc : Array (Int × Int × Int × Int)),
      TrigTableValid acc →
      curC.Contains (Real.cos ((acc.size : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ)))) →
      curS.Contains (Real.sin ((acc.size : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ)))) →
      TrigTableValid (buildTrigTableAux ops stepRad rem curC curS acc)
  | 0, _, _, acc, hacc, _, _ => hacc
  | r + 1, curC, curS, acc, hacc, hC, hS => by
      unfold buildTrigTableAux
      dsimp only
      have hco := hops.cos_contains hstep
      have hsn := hops.sin_contains hstep
      have hnextC : (FixedIv.sub (ops.mul curC (ops.cos stepRad))
          (ops.mul curS (ops.sin stepRad))).Contains
          (Real.cos (((acc.push (curC.lo, curC.hi, curS.lo, curS.hi)).size : ℝ) *
            ((arcStep : ℝ) / (angleScale : ℝ)))) := by
        have h1 := FixedIv.sub_contains (hops.mul_contains hC hco) (hops.mul_contains hS hsn)
        have harg : (((acc.push (curC.lo, curC.hi, curS.lo, curS.hi)).size : ℝ) *
            ((arcStep : ℝ) / (angleScale : ℝ))) =
            (acc.size : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ)) +
              ((arcStep : ℝ) / (angleScale : ℝ)) := by
          simp only [Array.size_push, Nat.cast_add, Nat.cast_one]; ring
        rw [harg, Real.cos_add]
        exact h1
      have hnextS : (FixedIv.add (ops.mul curC (ops.sin stepRad))
          (ops.mul curS (ops.cos stepRad))).Contains
          (Real.sin (((acc.push (curC.lo, curC.hi, curS.lo, curS.hi)).size : ℝ) *
            ((arcStep : ℝ) / (angleScale : ℝ)))) := by
        have h1 := FixedIv.add_contains (hops.mul_contains hC hsn) (hops.mul_contains hS hco)
        have harg : (((acc.push (curC.lo, curC.hi, curS.lo, curS.hi)).size : ℝ) *
            ((arcStep : ℝ) / (angleScale : ℝ))) =
            (acc.size : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ)) +
              ((arcStep : ℝ) / (angleScale : ℝ)) := by
          simp only [Array.size_push, Nat.cast_add, Nat.cast_one]; ring
        rw [harg, Real.sin_add]
        have hcomm : Real.cos ((acc.size : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ))) *
            Real.sin ((arcStep : ℝ) / (angleScale : ℝ)) +
            Real.sin ((acc.size : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ))) *
            Real.cos ((arcStep : ℝ) / (angleScale : ℝ)) =
            Real.sin ((acc.size : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ))) *
            Real.cos ((arcStep : ℝ) / (angleScale : ℝ)) +
            Real.cos ((acc.size : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ))) *
            Real.sin ((arcStep : ℝ) / (angleScale : ℝ)) := by ring
        rwa [hcomm] at h1
      have hacc' : TrigTableValid (acc.push (curC.lo, curC.hi, curS.lo, curS.hi)) := by
        intro j hj
        by_cases hlt : j < acc.size
        · rw [Array.getElem_push_lt hlt]
          exact hacc j hlt
        · have heq : j = acc.size := by simp only [Array.size_push] at hj; omega
          subst heq
          rw [Array.getElem_push_eq]
          exact ⟨hC, hS⟩
      exact buildTrigTableAux_sound ops hops hstep r _ _ _ hacc' hnextC hnextS

theorem buildTrigTable_valid (ops : IvOps) (hops : ops.Sound) (hiMax : Int) :
    TrigTableValid (buildTrigTable ops hiMax) := by
  unfold buildTrigTable
  have hstep : (FixedIv.ofFrac arcStep angleScale).Contains ((arcStep : ℝ) / (angleScale : ℝ)) :=
    FixedIv.ofFrac_contains (by decide)
  refine buildTrigTableAux_sound ops hops hstep _ FixedIv.one FixedIv.zero _ ?_ ?_ ?_
  · intro j hj; simp at hj
  · simpa using FixedIv.one_contains
  · simpa using FixedIv.zero_contains

theorem trigTable_getD_contains {tbl : Array (Int × Int × Int × Int)}
    (htbl : TrigTableValid tbl) (j : Nat) :
    let (clo, chi, slo, shi) := tbl.getD j (-S, S, -S, S)
    (FixedIv.mk clo chi).Contains (Real.cos ((j : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ)))) ∧
    (FixedIv.mk slo shi).Contains (Real.sin ((j : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ)))) := by
  by_cases hj : j < tbl.size
  · simp only [hj, ↓reduceDIte]
    exact htbl j hj
  · simp only [hj, ↓reduceDIte]
    have hunit : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → (FixedIv.mk (-S) S).Contains y := fun y h1 h2 => by
      refine ⟨?_, ?_⟩
      · have : ((-S : Int) : ℝ) / (S : ℝ) = -1 := by
          rw [Int.cast_neg, neg_div, div_self S_ne_zero_real]
        linarith
      · have : (S : ℝ) / (S : ℝ) = 1 := div_self S_ne_zero_real
        linarith
    exact ⟨hunit _ (Real.neg_one_le_cos _) (Real.cos_le_one _),
           hunit _ (Real.neg_one_le_sin _) (Real.sin_le_one _)⟩

/-- Exact linear-secant lower bound for `g(t) = a cos t + b sin t - m t` on `[u, v]`. -/
theorem secant_linear_trig_lower {a b m u v t : ℝ} (hlt : u < v) (hut : u ≤ t) (htv : t ≤ v) :
    ((v - t) / (v - u)) * (a * Real.cos u + b * Real.sin u - m * u) +
    ((t - u) / (v - u)) * (a * Real.cos v + b * Real.sin v - m * v) -
      (|a| + |b|) * (v - u) ^ 2 / 8 ≤
    a * Real.cos t + b * Real.sin t - m * t := by
  set M : ℝ := |a| + |b|
  let g : ℝ → ℝ := fun x => a * Real.cos x + b * Real.sin x - m * x
  let L : ℝ → ℝ := fun x => g u + ((g v - g u) / (v - u)) * (x - u)
  let phi : ℝ → ℝ := fun x => L x - g x - (M / 2) * (v - x) * (x - u)
  let phi' : ℝ → ℝ := fun x =>
    (g v - g u) / (v - u) - (-a * Real.sin x + b * Real.cos x - m) -
      (M / 2) * (v + u - 2 * x)
  have hderiv1 : ∀ x : ℝ, HasDerivAt phi (phi' x) x := by
    intro x
    have hL : HasDerivAt L ((g v - g u) / (v - u)) x := by
      have h1 : HasDerivAt (fun y : ℝ => y - u) 1 x := (hasDerivAt_id' x).sub_const u
      exact ((h1.const_mul ((g v - g u) / (v - u))).const_add (g u)).congr_deriv (by ring)
    have hg : HasDerivAt g (-a * Real.sin x + b * Real.cos x - m) x :=
      ((((Real.hasDerivAt_cos x).const_mul a).add ((Real.hasDerivAt_sin x).const_mul b)).sub
        ((hasDerivAt_id' x).const_mul m)).congr_deriv (by ring)
    have hq : HasDerivAt (fun y => (M / 2) * (v - y) * (y - u)) ((M / 2) * (v + u - 2 * x)) x := by
      have h1 : HasDerivAt (fun y : ℝ => v - y) (-1) x :=
        ((hasDerivAt_const x v).sub (hasDerivAt_id' x)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun y : ℝ => y - u) 1 x := (hasDerivAt_id' x).sub_const u
      exact ((h1.const_mul (M / 2)).mul h2).congr_deriv (by ring)
    exact (hL.sub hg).sub hq
  have hderiv2 : ∀ x : ℝ, HasDerivAt phi' (a * Real.cos x + b * Real.sin x + M) x := by
    intro x
    have h1 : HasDerivAt (fun y => -a * Real.sin y + b * Real.cos y - m)
        (-a * Real.cos x - b * Real.sin x) x :=
      ((((Real.hasDerivAt_sin x).const_mul (-a)).add
        ((Real.hasDerivAt_cos x).const_mul b)).sub_const m).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y => (M / 2) * (v + u - 2 * y)) (-M) x := by
      have hlin : HasDerivAt (fun y => v + u - 2 * y) (-2) x :=
        ((hasDerivAt_const x (v + u)).sub ((hasDerivAt_id' x).const_mul 2)).congr_deriv (by ring)
      exact (hlin.const_mul (M / 2)).congr_deriv (by ring)
    exact (((hasDerivAt_const x ((g v - g u) / (v - u))).sub h1).sub h2).congr_deriv (by ring)
  have hdd_nn : ∀ x : ℝ, 0 ≤ a * Real.cos x + b * Real.sin x + M := by
    intro x
    have hca : -|a| ≤ a * Real.cos x := (abs_le.mp (by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one x))).1
    have hsb : -|b| ≤ b * Real.sin x := (abs_le.mp (by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_sin_le_one x))).1
    dsimp [M]; linarith
  have hconv : ConvexOn ℝ (Set.Icc u v) phi :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc u v)
      (show Differentiable ℝ phi from fun x => (hderiv1 x).differentiableAt).continuous.continuousOn
      (fun x _ => (hderiv1 x).hasDerivWithinAt)
      (fun x _ => (hderiv2 x).hasDerivWithinAt)
      (fun x _ => hdd_nn x)
  have hpu : phi u = 0 := by simp [phi, L]
  have hpv : phi v = 0 := by
    simp only [phi, L, sub_self, mul_zero, zero_mul, sub_zero]
    have hne : v - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
    field_simp [hne]; ring
  set α : ℝ := (v - t) / (v - u)
  set β : ℝ := (t - u) / (v - u)
  have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr htv) (sub_pos.mpr hlt).le
  have hβ0 : 0 ≤ β := div_nonneg (sub_nonneg.mpr hut) (sub_pos.mpr hlt).le
  have hαβ : α + β = 1 := by
    dsimp [α, β]; field_simp [(sub_pos.mpr hlt).ne']; ring
  have ht_comb : α * u + β * v = t := by
    dsimp [α, β]; field_simp [(sub_pos.mpr hlt).ne']; ring
  have hphi_le : phi t ≤ 0 := by
    have hc := hconv.2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hα0 hβ0 hαβ
    simp only [smul_eq_mul, ht_comb, hpu, hpv, mul_zero, add_zero] at hc
    exact hc
  have hLeq : L t = α * g u + β * g v := by
    dsimp [L, α, β]; field_simp [(sub_pos.mpr hlt).ne']; ring
  have hquad : (v - t) * (t - u) ≤ (v - u) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((v - t) - (t - u))]
  have hM0 : 0 ≤ M := add_nonneg (abs_nonneg a) (abs_nonneg b)
  have hq_mul : (M / 2) * ((v - t) * (t - u)) ≤ M * (v - u) ^ 2 / 8 := by
    have := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ M / 2)
    linarith
  have hphi_eq : phi t = L t - g t - (M / 2) * ((v - t) * (t - u)) := by dsimp [phi]; ring
  dsimp [g, M, α, β] at hphi_eq hLeq hq_mul
  linarith [hphi_le, hphi_eq, hLeq, hq_mul]

/-- Concavity endpoint-minimum theorem: if `a cos + b sin > 0` at both endpoints of `[u, v]`
and `v - u < 3 < π`, then `a cos t + b sin t - m t` is concave on `[u, v]` and attains
its minimum at `{u, v}`. -/
theorem concave_trig_min_endpoints {a b m u v t : ℝ}
    (hut : u ≤ t) (htv : t ≤ v) (hspan : v - u < 3)
    (huPos : 0 < a * Real.cos u + b * Real.sin u)
    (hvPos : 0 < a * Real.cos v + b * Real.sin v) :
    min (a * Real.cos u + b * Real.sin u - m * u) (a * Real.cos v + b * Real.sin v - m * v) ≤
    a * Real.cos t + b * Real.sin t - m * t := by
  by_cases huv : u = v
  · subst huv
    have ht : t = u := le_antisymm htv hut
    subst ht; simp
  · have hlt : u < v := lt_of_le_of_ne (hut.trans htv) huv
    have hltPi : v - u < Real.pi := hspan.trans Real.pi_gt_three
    have hsinPos : 0 < Real.sin (v - u) := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) hltPi
    have hf_nn : ∀ x ∈ Set.Icc u v, 0 ≤ a * Real.cos x + b * Real.sin x := by
      intro x hx
      have hid : Real.sin (v - u) * (a * Real.cos x + b * Real.sin x) =
          (a * Real.cos u + b * Real.sin u) * Real.sin (v - x) +
          (a * Real.cos v + b * Real.sin v) * Real.sin (x - u) := by
        rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
      have hs1 : 0 ≤ Real.sin (v - x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hx.2) (by linarith [hx.1, hltPi])
      have hs2 : 0 ≤ Real.sin (x - u) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hx.1) (by linarith [hx.2, hltPi])
      have hrhs : 0 ≤ (a * Real.cos u + b * Real.sin u) * Real.sin (v - x) +
          (a * Real.cos v + b * Real.sin v) * Real.sin (x - u) :=
        add_nonneg (mul_nonneg huPos.le hs1) (mul_nonneg hvPos.le hs2)
      nlinarith
    let psi : ℝ → ℝ := fun x => -(a * Real.cos x + b * Real.sin x - m * x)
    let psi' : ℝ → ℝ := fun x => a * Real.sin x - b * Real.cos x + m
    have hd1 : ∀ x : ℝ, HasDerivAt psi (psi' x) x := fun x =>
      (((((Real.hasDerivAt_cos x).const_mul a).add ((Real.hasDerivAt_sin x).const_mul b)).sub
        ((hasDerivAt_id' x).const_mul m)).neg).congr_deriv (by dsimp [psi']; ring)
    have hd2 : ∀ x : ℝ, HasDerivAt psi' (a * Real.cos x + b * Real.sin x) x := fun x =>
      ((((Real.hasDerivAt_sin x).const_mul a).sub ((Real.hasDerivAt_cos x).const_mul b)).add_const m).congr_deriv
        (by ring)
    have hconv : ConvexOn ℝ (Set.Icc u v) psi :=
      convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc u v)
        (show Differentiable ℝ psi from fun x => (hd1 x).differentiableAt).continuous.continuousOn
        (fun x _ => (hd1 x).hasDerivWithinAt)
        (fun x _ => (hd2 x).hasDerivWithinAt)
        (fun x hx => hf_nn x (interior_subset hx))
    set α : ℝ := (v - t) / (v - u)
    set β : ℝ := (t - u) / (v - u)
    have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr htv) (sub_pos.mpr hlt).le
    have hβ0 : 0 ≤ β := div_nonneg (sub_nonneg.mpr hut) (sub_pos.mpr hlt).le
    have hαβ : α + β = 1 := by
      dsimp [α, β]; field_simp [(sub_pos.mpr hlt).ne']; ring
    have ht_comb : α * u + β * v = t := by
      dsimp [α, β]; field_simp [(sub_pos.mpr hlt).ne']; ring
    have hc := hconv.2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hα0 hβ0 hαβ
    simp only [smul_eq_mul, ht_comb] at hc
    have h1 : α * (-min (a * Real.cos u + b * Real.sin u - m * u) (a * Real.cos v + b * Real.sin v - m * v)) ≥
        α * psi u :=
      mul_le_mul_of_nonneg_left (neg_le_neg (min_le_left _ _)) hα0
    have h2 : β * (-min (a * Real.cos u + b * Real.sin u - m * u) (a * Real.cos v + b * Real.sin v - m * v)) ≥
        β * psi v :=
      mul_le_mul_of_nonneg_left (neg_le_neg (min_le_right _ _)) hβ0
    have hcomb : α * (-min (a * Real.cos u + b * Real.sin u - m * u) (a * Real.cos v + b * Real.sin v - m * v)) +
        β * (-min (a * Real.cos u + b * Real.sin u - m * u) (a * Real.cos v + b * Real.sin v - m * v)) =
        -min (a * Real.cos u + b * Real.sin u - m * u) (a * Real.cos v + b * Real.sin v - m * v) := by
      rw [← add_mul, hαβ, one_mul]
    dsimp [psi] at hc h1 h2
    linarith

private theorem foldl_min_le_init {α : Type*} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => min acc (f x)) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih => exact (ih _).trans (min_le_left _ _)

private theorem foldl_min_le_mem {α : Type*} (l : List α) (f : α → Int) (init : Int)
    {x : α} (hx : x ∈ l) :
    l.foldl (fun acc y => min acc (f y)) init ≤ f x := by
  induction l generalizing init with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact (foldl_min_le_init tl f _).trans (min_le_right _ _)
    · exact ih _ htl

private def tblAtPt (tbl : Array (Int × Int × Int × Int)) (a b m : Int) (j : Nat) : Int :=
  let (clo, chi, slo, shi) := tbl.getD j (-S, S, -S, S)
  let cv := if 0 ≤ a then clo else chi
  let sv := if 0 ≤ b then slo else shi
  a * cv + b * sv + fdivPos (-(m * Int.ofNat j * arcStep * S)) angleScale

private def tblInterp (tbl : Array (Int × Int × Int × Int)) (a b m x : Int) : Int :=
  let k := (x / arcStep).toNat
  let rem := x - Int.ofNat k * arcStep
  fdivPos ((arcStep - rem) * tblAtPt tbl a b m k + rem * tblAtPt tbl a b m (k + 1)) arcStep

private def tblErr (a b : Int) : Int :=
  cdivPos ((Int.ofNat (a.natAbs + b.natAbs)) * arcStep * arcStep * S) (8 * angleScale * angleScale)

private theorem tblAtPt_le {tbl : Array (Int × Int × Int × Int)}
    (htbl : TrigTableValid tbl) (a b m : Int) (j : Nat) :
    (tblAtPt tbl a b m j : ℝ) / (S : ℝ) ≤
      (a : ℝ) * Real.cos ((j : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ))) +
      (b : ℝ) * Real.sin ((j : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ))) -
      (m : ℝ) * ((j : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ))) := by
  have haScalePos : (0 : Int) < angleScale := by decide
  have haScaleR : (0 : ℝ) < (angleScale : ℝ) := by exact_mod_cast haScalePos
  set hR : ℝ := (arcStep : ℝ) / (angleScale : ℝ)
  have htc := trigTable_getD_contains htbl j
  rcases hget : tbl.getD j (-S, S, -S, S) with ⟨clo, chi, slo, shi⟩
  rw [hget] at htc
  dsimp only at htc
  have ha_term : ((a * (if 0 ≤ a then clo else chi) : Int) : ℝ) / (S : ℝ) ≤
      (a : ℝ) * Real.cos ((j : ℝ) * hR) := by
    split_ifs with ha0
    · have ha0R : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha0
      rw [Int.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left htc.1.1 ha0R
    · have ha0R : (a : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge ha0)
      rw [Int.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonpos_left htc.1.2 ha0R
  have hb_term : ((b * (if 0 ≤ b then slo else shi) : Int) : ℝ) / (S : ℝ) ≤
      (b : ℝ) * Real.sin ((j : ℝ) * hR) := by
    split_ifs with hb0
    · have hb0R : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb0
      rw [Int.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left htc.2.1 hb0R
    · have hb0R : (b : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hb0)
      rw [Int.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonpos_left htc.2.2 hb0R
  have hm_term : ((fdivPos (-(m * Int.ofNat j * arcStep * S)) angleScale : Int) : ℝ) / (S : ℝ) ≤
      -(m : ℝ) * ((j : ℝ) * hR) := by
    have hf := FixedIv.fdivPos_le_real (-(m * Int.ofNat j * arcStep * S)) angleScale haScalePos
    have hdiv := div_le_div_of_nonneg_right hf S_pos_real.le
    have heq : ((-(m * Int.ofNat j * arcStep * S) : Int) : ℝ) / (angleScale : ℝ) / (S : ℝ) =
        -(m : ℝ) * ((j : ℝ) * hR) := by
      dsimp [hR]; push_cast
      rw [div_div, mul_comm (angleScale : ℝ) (S : ℝ), ← div_div, neg_div,
        mul_div_cancel_right₀ _ S_ne_zero_real]
      ring
    linarith
  have hsplit : (tblAtPt tbl a b m j : ℝ) / (S : ℝ) =
      ((a * (if 0 ≤ a then clo else chi) : Int) : ℝ) / (S : ℝ) +
      ((b * (if 0 ≤ b then slo else shi) : Int) : ℝ) / (S : ℝ) +
      ((fdivPos (-(m * Int.ofNat j * arcStep * S)) angleScale : Int) : ℝ) / (S : ℝ) := by
    unfold tblAtPt; rw [hget]; dsimp only; push_cast; ring
  linarith

private theorem tblErr_ge (a b : Int) :
    (|(a : ℝ)| + |(b : ℝ)|) * ((arcStep : ℝ) / (angleScale : ℝ)) ^ 2 / 8 ≤
      (tblErr a b : ℝ) / (S : ℝ) := by
  have haScaleR : (0 : ℝ) < (angleScale : ℝ) := by norm_num [angleScale]
  have habs_ab : |(a : ℝ)| + |(b : ℝ)| = ((a.natAbs + b.natAbs : Nat) : ℝ) := by
    have hna : ∀ z : Int, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by
      rcases Int.natAbs_eq z with h | h
      · have h' : (z : ℝ) = ((z.natAbs : Int) : ℝ) := congrArg (Int.cast (R := ℝ)) h
        rw [h', Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      · have h' : (z : ℝ) = ((-(z.natAbs : Int) : Int) : ℝ) := congrArg (Int.cast (R := ℝ)) h
        rw [h', Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast; rw [hna a, hna b]
  have hdenPos : (0 : Int) < 8 * angleScale * angleScale := by decide
  have hc := FixedIv.real_le_cdivPos ((Int.ofNat (a.natAbs + b.natAbs)) * arcStep * arcStep * S)
    (8 * angleScale * angleScale) hdenPos
  have hdiv := div_le_div_of_nonneg_right hc S_pos_real.le
  have heq : ((((Int.ofNat (a.natAbs + b.natAbs)) * arcStep * arcStep * S : Int) : ℝ) /
      ((8 * angleScale * angleScale : Int) : ℝ)) / (S : ℝ) =
      ((a.natAbs + b.natAbs : Nat) : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ)) ^ 2 / 8 := by
    have hnat : ((Int.ofNat (a.natAbs + b.natAbs) : Int) : ℝ) = ((a.natAbs + b.natAbs : Nat) : ℝ) := by
      exact Int.cast_natCast (a.natAbs + b.natAbs)
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, hnat,
      Int.cast_mul, Int.cast_mul, Int.cast_ofNat]
    rw [div_div, mul_comm (8 * (angleScale : ℝ) * (angleScale : ℝ)) (S : ℝ),
      ← div_div, mul_div_cancel_right₀ _ S_ne_zero_real]
    ring
  rw [habs_ab]
  unfold tblErr; linarith

private theorem tblInterp_le {tbl : Array (Int × Int × Int × Int)}
    (htbl : TrigTableValid tbl) (a b m x : Int) (hx0 : 0 ≤ x) :
    let hR : ℝ := (arcStep : ℝ) / (angleScale : ℝ)
    let g : ℝ → ℝ := fun u => (a : ℝ) * Real.cos u + (b : ℝ) * Real.sin u - (m : ℝ) * u
    let k := (x / arcStep).toNat
    (k : ℝ) * hR ≤ (x : ℝ) / (angleScale : ℝ) ∧
    (x : ℝ) / (angleScale : ℝ) ≤ ((k + 1 : Nat) : ℝ) * hR ∧
    (tblInterp tbl a b m x : ℝ) / (S : ℝ) ≤
      ((((k + 1 : Nat) : ℝ) * hR - (x : ℝ) / (angleScale : ℝ)) / hR) * g ((k : ℝ) * hR) +
      (((x : ℝ) / (angleScale : ℝ) - (k : ℝ) * hR) / hR) * g (((k + 1 : Nat) : ℝ) * hR) := by
  have haScaleR : (0 : ℝ) < (angleScale : ℝ) := by norm_num [angleScale]
  have hstepPos : (0 : Int) < arcStep := by decide
  have hstepR : (0 : ℝ) < (arcStep : ℝ) := by exact_mod_cast hstepPos
  set hR : ℝ := (arcStep : ℝ) / (angleScale : ℝ)
  set k := (x / arcStep).toNat
  set rem := x - Int.ofNat k * arcStep
  have hdiv0 : 0 ≤ x / arcStep := Int.ediv_nonneg hx0 hstepPos.le
  have hk_eq : (k : Int) = x / arcStep := Int.toNat_of_nonneg hdiv0
  have hrem_eq : rem = x % arcStep := by
    have hm := Int.mul_ediv_add_emod x arcStep
    dsimp [rem]; rw [hk_eq]; linarith
  have hrem0 : 0 ≤ rem := hrem_eq ▸ Int.emod_nonneg x hstepPos.ne'
  have hremlt : rem < arcStep := hrem_eq ▸ Int.emod_lt_of_pos x hstepPos
  have hx_decomp : (x : ℝ) = (k : ℝ) * (arcStep : ℝ) + (rem : ℝ) := by
    have : x = (k : Int) * arcStep + rem := by dsimp [rem]; omega
    exact_mod_cast this
  have hx_lo : (k : ℝ) * hR ≤ (x : ℝ) / (angleScale : ℝ) := by
    dsimp [hR]; rw [hx_decomp, ← mul_div_assoc]; apply div_le_div_of_nonneg_right _ haScaleR.le
    have : (0 : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hrem0
    linarith
  have hx_hi : (x : ℝ) / (angleScale : ℝ) ≤ ((k + 1 : Nat) : ℝ) * hR := by
    dsimp [hR]; rw [hx_decomp, ← mul_div_assoc]; apply div_le_div_of_nonneg_right _ haScaleR.le
    have : (rem : ℝ) ≤ (arcStep : ℝ) := by exact_mod_cast hremlt.le
    push_cast; linarith
  refine ⟨hx_lo, hx_hi, ?_⟩
  have hf := FixedIv.fdivPos_le_real ((arcStep - rem) * tblAtPt tbl a b m k + rem * tblAtPt tbl a b m (k + 1)) arcStep hstepPos
  have hdiv := div_le_div_of_nonneg_right hf S_pos_real.le
  have hw1 : (0 : ℝ) ≤ ((arcStep - rem : Int) : ℝ) / (arcStep : ℝ) :=
    div_nonneg (by exact_mod_cast (show 0 ≤ arcStep - rem by omega)) hstepR.le
  have hw2 : (0 : ℝ) ≤ (rem : ℝ) / (arcStep : ℝ) :=
    div_nonneg (by exact_mod_cast hrem0) hstepR.le
  have h1 := mul_le_mul_of_nonneg_left (tblAtPt_le htbl a b m k) hw1
  have h2 := mul_le_mul_of_nonneg_left (tblAtPt_le htbl a b m (k + 1)) hw2
  have hcoef1 : ((arcStep - rem : Int) : ℝ) / (arcStep : ℝ) =
      (((k + 1 : Nat) : ℝ) * hR - (x : ℝ) / (angleScale : ℝ)) / hR := by
    dsimp [hR]; rw [hx_decomp]; push_cast; field_simp [hstepR.ne', haScaleR.ne']; ring
  have hcoef2 : (rem : ℝ) / (arcStep : ℝ) =
      ((x : ℝ) / (angleScale : ℝ) - (k : ℝ) * hR) / hR := by
    dsimp [hR]; rw [hx_decomp]; field_simp [hstepR.ne', haScaleR.ne']; ring
  have hlin : ((((arcStep - rem) * tblAtPt tbl a b m k + rem * tblAtPt tbl a b m (k + 1) : Int) : ℝ) / (arcStep : ℝ)) / (S : ℝ) =
      (((arcStep - rem : Int) : ℝ) / (arcStep : ℝ)) * ((tblAtPt tbl a b m k : ℝ) / (S : ℝ)) +
      ((rem : ℝ) / (arcStep : ℝ)) * ((tblAtPt tbl a b m (k + 1) : ℝ) / (S : ℝ)) := by
    push_cast; ring
  unfold tblInterp
  dsimp only
  rw [← hcoef1, ← hcoef2]
  linarith

/-- Soundness of `lowerArcTermTbl` on `[lo / angleScale, hi / angleScale]` whenever `0 ≤ lo ≤ hi`. -/
theorem lowerArcTermTbl_sound {tbl : Array (Int × Int × Int × Int)}
    (htbl : TrigTableValid tbl) {a b m lo hi : Int} {t : ℝ}
    (hlo0 : 0 ≤ lo) (hlohi : lo ≤ hi)
    (hlo : (lo : ℝ) ≤ t * (angleScale : ℝ)) (hhi : t * (angleScale : ℝ) ≤ (hi : ℝ)) :
    (lowerArcTermTbl tbl a b m lo hi : ℝ) ≤
      (a : ℝ) * Real.cos t + (b : ℝ) * Real.sin t - (m : ℝ) * t := by
  have haScalePos : (0 : Int) < angleScale := by decide
  have haScaleR : (0 : ℝ) < (angleScale : ℝ) := by exact_mod_cast haScalePos
  have hstepPos : (0 : Int) < arcStep := by decide
  have hstepR : (0 : ℝ) < (arcStep : ℝ) := by exact_mod_cast hstepPos
  set hR : ℝ := (arcStep : ℝ) / (angleScale : ℝ)
  have hhR : 0 < hR := div_pos hstepR haScaleR
  let g : ℝ → ℝ := fun x => (a : ℝ) * Real.cos x + (b : ℝ) * Real.sin x - (m : ℝ) * x
  let secL (k : Nat) (x : ℝ) : ℝ :=
    ((((k + 1 : Nat) : ℝ) * hR - x) / hR) * g ((k : ℝ) * hR) +
    ((x - (k : ℝ) * hR) / hR) * g (((k + 1 : Nat) : ℝ) * hR)
  have herr_ge := tblErr_ge a b
  have hsecL_le : ∀ (k : Nat) (x : ℝ),
      (k : ℝ) * hR ≤ x → x ≤ ((k + 1 : Nat) : ℝ) * hR →
      secL k x - (tblErr a b : ℝ) / (S : ℝ) ≤ g x := by
    intro k x hx0 hx1
    have hdiff : ((k + 1 : Nat) : ℝ) * hR - (k : ℝ) * hR = hR := by push_cast; ring
    have hsec := secant_linear_trig_lower (a := (a : ℝ)) (b := (b : ℝ)) (m := (m : ℝ))
      (u := (k : ℝ) * hR) (v := ((k + 1 : Nat) : ℝ) * hR) (by linarith) hx0 hx1
    rw [hdiff] at hsec
    dsimp only [secL, g] at hsec ⊢
    linarith
  have hsecL_mono_comb : ∀ (k : Nat) (x1 x2 x : ℝ),
      x1 ≤ x → x ≤ x2 → min (secL k x1) (secL k x2) ≤ secL k x := by
    intro k x1 x2 x hx1 hx2
    by_cases heq : x1 = x2
    · subst heq; have : x = x1 := le_antisymm hx2 hx1; subst this; simp
    · have hlt : x1 < x2 := lt_of_le_of_ne (hx1.trans hx2) heq
      set α : ℝ := (x2 - x) / (x2 - x1)
      set β : ℝ := (x - x1) / (x2 - x1)
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hx2) (sub_pos.mpr hlt).le
      have hβ0 : 0 ≤ β := div_nonneg (sub_nonneg.mpr hx1) (sub_pos.mpr hlt).le
      have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [(sub_pos.mpr hlt).ne']; ring
      have haff : secL k x = α * secL k x1 + β * secL k x2 := by
        dsimp [secL, α, β]; field_simp [hhR.ne', (sub_pos.mpr hlt).ne']; ring
      rw [haff]
      have h1 := mul_le_mul_of_nonneg_left (min_le_left (secL k x1) (secL k x2)) hα0
      have h2 := mul_le_mul_of_nonneg_left (min_le_right (secL k x1) (secL k x2)) hβ0
      have hs : α * min (secL k x1) (secL k x2) + β * min (secL k x1) (secL k x2) =
          min (secL k x1) (secL k x2) := by rw [← add_mul, hαβ, one_mul]
      linarith
  have hsecL_at_left : ∀ k : Nat, secL k ((k : ℝ) * hR) = g ((k : ℝ) * hR) := by
    intro k; dsimp [secL]; push_cast; field_simp [hhR.ne']; ring
  have hsecL_at_right : ∀ k : Nat, secL k (((k + 1 : Nat) : ℝ) * hR) = g (((k + 1 : Nat) : ℝ) * hR) := by
    intro k; dsimp [secL]; push_cast; field_simp [hhR.ne']; ring
  have hlv_le_g : ((tblInterp tbl a b m lo - tblErr a b : Int) : ℝ) / (S : ℝ) ≤ g ((lo : ℝ) / (angleScale : ℝ)) := by
    have hiL := tblInterp_le htbl a b m lo hlo0
    dsimp only at hiL
    have hsec := hsecL_le (lo / arcStep).toNat ((lo : ℝ) / (angleScale : ℝ)) hiL.1 hiL.2.1
    dsimp only [secL, g, hR] at hsec ⊢
    push_cast; rw [sub_div]; linarith [hiL.2.2, hsec]
  have hrv_le_g : ((tblInterp tbl a b m hi - tblErr a b : Int) : ℝ) / (S : ℝ) ≤ g ((hi : ℝ) / (angleScale : ℝ)) := by
    have hiR := tblInterp_le htbl a b m hi (hlo0.trans hlohi)
    dsimp only at hiR
    have hsec := hsecL_le (hi / arcStep).toNat ((hi : ℝ) / (angleScale : ℝ)) hiR.1 hiR.2.1
    dsimp only [secL, g, hR] at hsec ⊢
    push_cast; rw [sub_div]; linarith [hiR.2.2, hsec]
  have hdef : lowerArcTermTbl tbl a b m lo hi =
      let lv := tblInterp tbl a b m lo - tblErr a b
      let rv := tblInterp tbl a b m hi - tblErr a b
      let res :=
        if hi - lo < 3 * angleScale &&
            0 < min (lv + fdivPos (m * lo * S) angleScale) (rv + fdivPos (m * hi * S) angleScale) then
          min lv rv
        else
          let j0 := ((lo + arcStep - 1) / arcStep).toNat
          let j1 := (hi / arcStep).toNat
          (List.range (if j0 ≤ j1 then j1 - j0 + 1 else 0)).foldl
            (fun acc dj => min acc (tblAtPt tbl a b m (j0 + dj) - tblErr a b)) (min lv rv)
      mkRat res S.toNat := rfl
  rw [hdef]
  dsimp only
  have hu_le_t : (lo : ℝ) / (angleScale : ℝ) ≤ t := (div_le_iff₀ haScaleR).mpr hlo
  have ht_le_v : t ≤ (hi : ℝ) / (angleScale : ℝ) := (le_div_iff₀ haScaleR).mpr hhi
  by_cases hconc : (hi - lo < 3 * angleScale &&
      0 < min ((tblInterp tbl a b m lo - tblErr a b) + fdivPos (m * lo * S) angleScale)
              ((tblInterp tbl a b m hi - tblErr a b) + fdivPos (m * hi * S) angleScale)) = true
  · -- Branch 1: concavity shortcut
    simp only [hconc, ↓reduceIte]
    rw [Rat.mkRat_eq_div, S_toNat_cast, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hconc
    rcases hconc with ⟨hspanI, hposMin⟩
    have hspanR : (hi : ℝ) / (angleScale : ℝ) - (lo : ℝ) / (angleScale : ℝ) < 3 := by
      rw [← sub_div, div_lt_iff₀ haScaleR]
      have h' : ((hi - lo : Int) : ℝ) < ((3 * angleScale : Int) : ℝ) := by exact_mod_cast hspanI
      push_cast at h'; linarith
    have hlv_pos : 0 < (tblInterp tbl a b m lo - tblErr a b) + fdivPos (m * lo * S) angleScale :=
      lt_of_lt_of_le hposMin (min_le_left _ _)
    have hrv_pos : 0 < (tblInterp tbl a b m hi - tblErr a b) + fdivPos (m * hi * S) angleScale :=
      lt_of_lt_of_le hposMin (min_le_right _ _)
    have hf_u_pos : 0 < (a : ℝ) * Real.cos ((lo : ℝ) / (angleScale : ℝ)) +
        (b : ℝ) * Real.sin ((lo : ℝ) / (angleScale : ℝ)) := by
      have h1 : (0 : ℝ) < (((tblInterp tbl a b m lo - tblErr a b) + fdivPos (m * lo * S) angleScale : Int) : ℝ) / (S : ℝ) :=
        div_pos (by exact_mod_cast hlv_pos) S_pos_real
      have h2 := div_le_div_of_nonneg_right (FixedIv.fdivPos_le_real (m * lo * S) angleScale haScalePos) S_pos_real.le
      have heq : ((m * lo * S : Int) : ℝ) / (angleScale : ℝ) / (S : ℝ) =
          (m : ℝ) * ((lo : ℝ) / (angleScale : ℝ)) := by
        push_cast; rw [div_div, mul_comm (angleScale : ℝ) (S : ℝ), ← div_div,
          mul_div_cancel_right₀ _ S_ne_zero_real]; ring
      rw [Int.cast_add, add_div] at h1
      dsimp [g] at hlv_le_g
      linarith
    have hf_v_pos : 0 < (a : ℝ) * Real.cos ((hi : ℝ) / (angleScale : ℝ)) +
        (b : ℝ) * Real.sin ((hi : ℝ) / (angleScale : ℝ)) := by
      have h1 : (0 : ℝ) < (((tblInterp tbl a b m hi - tblErr a b) + fdivPos (m * hi * S) angleScale : Int) : ℝ) / (S : ℝ) :=
        div_pos (by exact_mod_cast hrv_pos) S_pos_real
      have h2 := div_le_div_of_nonneg_right (FixedIv.fdivPos_le_real (m * hi * S) angleScale haScalePos) S_pos_real.le
      have heq : ((m * hi * S : Int) : ℝ) / (angleScale : ℝ) / (S : ℝ) =
          (m : ℝ) * ((hi : ℝ) / (angleScale : ℝ)) := by
        push_cast; rw [div_div, mul_comm (angleScale : ℝ) (S : ℝ), ← div_div,
          mul_div_cancel_right₀ _ S_ne_zero_real]; ring
      rw [Int.cast_add, add_div] at h1
      dsimp [g] at hrv_le_g
      linarith
    have hmin_le := concave_trig_min_endpoints (m := (m : ℝ)) hu_le_t ht_le_v hspanR hf_u_pos hf_v_pos
    have hmin_cast : ((min (tblInterp tbl a b m lo - tblErr a b) (tblInterp tbl a b m hi - tblErr a b) : Int) : ℝ) / (S : ℝ) =
        min (((tblInterp tbl a b m lo - tblErr a b : Int) : ℝ) / (S : ℝ))
            (((tblInterp tbl a b m hi - tblErr a b : Int) : ℝ) / (S : ℝ)) := by
      rw [Int.cast_min]
      rcases le_total ((tblInterp tbl a b m lo - tblErr a b : Int) : ℝ) ((tblInterp tbl a b m hi - tblErr a b : Int) : ℝ) with h | h
      · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h S_pos_real.le)]
      · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h S_pos_real.le)]
    rw [hmin_cast]
    exact (min_le_min hlv_le_g hrv_le_g).trans hmin_le
  · -- Branch 2: grid scan over `[j0, j1]` plus endpoint secants
    simp only [hconc, Bool.false_eq_true, ↓reduceIte]
    rw [Rat.mkRat_eq_div, S_toNat_cast, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    set lv := tblInterp tbl a b m lo - tblErr a b
    set rv := tblInterp tbl a b m hi - tblErr a b
    set j0 := ((lo + arcStep - 1) / arcStep).toNat
    set j1 := (hi / arcStep).toNat
    set res := (List.range (if j0 ≤ j1 then j1 - j0 + 1 else 0)).foldl
      (fun acc dj => min acc (tblAtPt tbl a b m (j0 + dj) - tblErr a b)) (min lv rv)
    have hres_lv : (res : ℝ) / (S : ℝ) ≤ (lv : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (foldl_min_le_init _ _ _).trans (min_le_left _ _)) S_pos_real.le
    have hres_rv : (res : ℝ) / (S : ℝ) ≤ (rv : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (foldl_min_le_init _ _ _).trans (min_le_right _ _)) S_pos_real.le
    have hres_grid : ∀ j : Nat, j0 ≤ j → j ≤ j1 →
        (res : ℝ) / (S : ℝ) ≤ ((tblAtPt tbl a b m j - tblErr a b : Int) : ℝ) / (S : ℝ) := by
      intro j hj0 hj1
      have hle01 : j0 ≤ j1 := hj0.trans hj1
      have hmem : j - j0 ∈ List.range (if j0 ≤ j1 then j1 - j0 + 1 else 0) := by
        simp [hle01]; omega
      have hle := foldl_min_le_mem (List.range (if j0 ≤ j1 then j1 - j0 + 1 else 0))
        (fun dj => tblAtPt tbl a b m (j0 + dj) - tblErr a b) (min lv rv) hmem
      have hj_eq : j0 + (j - j0) = j := by omega
      rw [hj_eq] at hle
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle) S_pos_real.le
    have hstep_val : arcStep = 100000 := rfl
    have hj0_bounds : lo ≤ (j0 : Int) * arcStep ∧ (j0 : Int) * arcStep < lo + arcStep := by
      have hnum0 : 0 ≤ lo + arcStep - 1 := by omega
      have hdiv0 : 0 ≤ (lo + arcStep - 1) / arcStep := Int.ediv_nonneg hnum0 hstepPos.le
      have hj0_eq : (j0 : Int) = (lo + arcStep - 1) / arcStep := Int.toNat_of_nonneg hdiv0
      have hm := Int.mul_ediv_add_emod (lo + arcStep - 1) arcStep
      have hr0 := Int.emod_nonneg (lo + arcStep - 1) hstepPos.ne'
      have hrlt := Int.emod_lt_of_pos (lo + arcStep - 1) hstepPos
      rw [hj0_eq, mul_comm]; omega
    have hj1_bounds : (j1 : Int) * arcStep ≤ hi ∧ hi < ((j1 + 1 : Nat) : Int) * arcStep := by
      have hdiv0 : 0 ≤ hi / arcStep := Int.ediv_nonneg (hlo0.trans hlohi) hstepPos.le
      have hj1_eq : (j1 : Int) = hi / arcStep := Int.toNat_of_nonneg hdiv0
      have hm := Int.mul_ediv_add_emod hi arcStep
      have hr0 := Int.emod_nonneg hi hstepPos.ne'
      have hrlt := Int.emod_lt_of_pos hi hstepPos
      push_cast; rw [hj1_eq, hstep_val] at *; omega
    have hk0_eq : (lo / arcStep).toNat = if (j0 : Int) * arcStep = lo then j0 else j0 - 1 := by
      have hdiv0 : 0 ≤ lo / arcStep := Int.ediv_nonneg hlo0 hstepPos.le
      have hk0_int : ((lo / arcStep).toNat : Int) = lo / arcStep := Int.toNat_of_nonneg hdiv0
      have hm := Int.mul_ediv_add_emod lo arcStep
      have hr0 := Int.emod_nonneg lo hstepPos.ne'
      have hrlt := Int.emod_lt_of_pos lo hstepPos
      rw [hstep_val] at hk0_int hm hr0 hrlt hj0_bounds ⊢
      split_ifs with heq
      · omega
      · have hj0_pos : 1 ≤ j0 := by omega
        omega
    by_cases h01 : j0 ≤ j1
    · by_cases ht_left : t ≤ (j0 : ℝ) * hR
      · by_cases hlo_on : (j0 : Int) * arcStep = lo
        · have ht_eq : t = (lo : ℝ) / (angleScale : ℝ) := by
            have h1 : (j0 : ℝ) * hR = (lo : ℝ) / (angleScale : ℝ) := by
              dsimp [hR]; rw [← hlo_on]; push_cast; ring
            linarith
          rw [ht_eq]; exact hres_lv.trans hlv_le_g
        · have hj0_pos : 1 ≤ j0 := by rw [hstep_val] at hj0_bounds hlo_on; omega
          have hk0 : (lo / arcStep).toNat = j0 - 1 := by simp [hk0_eq, hlo_on]
          have hhiL := tblInterp_le htbl a b m lo hlo0
          dsimp only at hhiL
          rw [hk0] at hhiL
          have hsucc : j0 - 1 + 1 = j0 := by omega
          have ht_in1 : ((j0 - 1 : Nat) : ℝ) * hR ≤ t := hhiL.1.trans hu_le_t
          have ht_in2 : t ≤ ((j0 - 1 + 1 : Nat) : ℝ) * hR := by rwa [hsucc]
          have hlv_sec : (lv : ℝ) / (S : ℝ) ≤ secL (j0 - 1) ((lo : ℝ) / (angleScale : ℝ)) - (tblErr a b : ℝ) / (S : ℝ) := by
            dsimp only [lv, secL, g, hR]; rw [Int.cast_sub, sub_div]; linarith [hhiL.2.2]
          have hj0_sec : ((tblAtPt tbl a b m j0 - tblErr a b : Int) : ℝ) / (S : ℝ) ≤
              secL (j0 - 1) ((j0 : ℝ) * hR) - (tblErr a b : ℝ) / (S : ℝ) := by
            have hsr := hsecL_at_right (j0 - 1)
            rw [hsucc] at hsr
            rw [Int.cast_sub, sub_div, hsr]; dsimp only [g, hR]; linarith [tblAtPt_le htbl a b m j0]
          have hmin_sec : (res : ℝ) / (S : ℝ) ≤
              min (secL (j0 - 1) ((lo : ℝ) / (angleScale : ℝ))) (secL (j0 - 1) ((j0 : ℝ) * hR)) - (tblErr a b : ℝ) / (S : ℝ) := by
            have hm := le_min (hres_lv.trans hlv_sec) ((hres_grid j0 le_rfl h01).trans hj0_sec)
            rw [min_sub_sub_right] at hm; exact hm
          have hcomb := hsecL_mono_comb (j0 - 1) ((lo : ℝ) / (angleScale : ℝ)) ((j0 : ℝ) * hR) t hu_le_t ht_left
          have hsec := hsecL_le (j0 - 1) t ht_in1 ht_in2
          linarith
      · by_cases ht_right : (j1 : ℝ) * hR ≤ t
        · have hhiR := tblInterp_le htbl a b m hi (hlo0.trans hlohi)
          dsimp only at hhiR
          have hrv_sec : (rv : ℝ) / (S : ℝ) ≤ secL j1 ((hi : ℝ) / (angleScale : ℝ)) - (tblErr a b : ℝ) / (S : ℝ) := by
            dsimp only [rv, secL, g, hR]; rw [Int.cast_sub, sub_div]; linarith [hhiR.2.2]
          have hj1_sec : ((tblAtPt tbl a b m j1 - tblErr a b : Int) : ℝ) / (S : ℝ) ≤
              secL j1 ((j1 : ℝ) * hR) - (tblErr a b : ℝ) / (S : ℝ) := by
            rw [Int.cast_sub, sub_div, hsecL_at_left j1]; dsimp only [g, hR]; linarith [tblAtPt_le htbl a b m j1]
          have hmin_sec : (res : ℝ) / (S : ℝ) ≤
              min (secL j1 ((j1 : ℝ) * hR)) (secL j1 ((hi : ℝ) / (angleScale : ℝ))) - (tblErr a b : ℝ) / (S : ℝ) := by
            have hm := le_min ((hres_grid j1 h01 le_rfl).trans hj1_sec) (hres_rv.trans hrv_sec)
            rw [min_sub_sub_right] at hm; exact hm
          have hcomb := hsecL_mono_comb j1 ((j1 : ℝ) * hR) ((hi : ℝ) / (angleScale : ℝ)) t ht_right ht_le_v
          have hsec := hsecL_le j1 t ht_right (ht_le_v.trans hhiR.2.1)
          linarith
        · have ht_gt : (j0 : ℝ) * hR < t := lt_of_not_ge ht_left
          have ht_lt : t < (j1 : ℝ) * hR := lt_of_not_ge ht_right
          set j : Nat := ⌊t / hR⌋₊
          have ht_div_nn : 0 ≤ t / hR := div_nonneg ((mul_nonneg (Nat.cast_nonneg j0) hhR.le).trans ht_gt.le) hhR.le
          have hj_le : (j : ℝ) ≤ t / hR := Nat.floor_le ht_div_nn
          have hj_lt : t / hR < ((j + 1 : Nat) : ℝ) := by simpa using Nat.lt_floor_add_one (t / hR)
          have hj_ge_j0 : j0 ≤ j := Nat.le_floor ((le_div_iff₀ hhR).mpr ht_gt.le)
          have hj_lt_j1 : j < j1 := by
            by_contra hge
            have : (j1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (not_lt.mp hge)
            have : (j1 : ℝ) * hR ≤ t := (le_div_iff₀ hhR).mp (this.trans hj_le)
            linarith
          have hu_j : (j : ℝ) * hR ≤ t := (le_div_iff₀ hhR).mp hj_le
          have hv_j : t ≤ ((j + 1 : Nat) : ℝ) * hR := (div_le_iff₀ hhR).mp hj_lt.le
          have h1 : (res : ℝ) / (S : ℝ) ≤ g ((j : ℝ) * hR) - (tblErr a b : ℝ) / (S : ℝ) := by
            have hr := hres_grid j hj_ge_j0 hj_lt_j1.le
            have hp := tblAtPt_le htbl a b m j
            dsimp only [g, hR] at hr ⊢
            rw [Int.cast_sub, sub_div] at hr; linarith
          have h2 : (res : ℝ) / (S : ℝ) ≤ g (((j + 1 : Nat) : ℝ) * hR) - (tblErr a b : ℝ) / (S : ℝ) := by
            have hr := hres_grid (j + 1) (by omega) hj_lt_j1
            have hp := tblAtPt_le htbl a b m (j + 1)
            dsimp only [g, hR] at hr ⊢
            rw [Int.cast_sub, sub_div] at hr; linarith
          have hsec := secant_trig_lower (a := (a : ℝ)) (b := (b : ℝ)) (m := (m : ℝ)) hu_j hv_j
          have hdiff : ((j + 1 : Nat) : ℝ) * hR - (j : ℝ) * hR = hR := by push_cast; ring
          rw [hdiff] at hsec
          dsimp [g] at h1 h2
          have hmin12 : (res : ℝ) / (S : ℝ) + (tblErr a b : ℝ) / (S : ℝ) ≤
              min ((a : ℝ) * Real.cos ((j : ℝ) * hR) + (b : ℝ) * Real.sin ((j : ℝ) * hR) - (m : ℝ) * ((j : ℝ) * hR))
                  ((a : ℝ) * Real.cos (((j + 1 : Nat) : ℝ) * hR) + (b : ℝ) * Real.sin (((j + 1 : Nat) : ℝ) * hR) -
                    (m : ℝ) * (((j + 1 : Nat) : ℝ) * hR)) :=
            le_min (by linarith) (by linarith)
          linarith
    · have hk0_eq_j1 : (lo / arcStep).toNat = j1 := by
        have hlo_lt_j0 : (j0 : Int) * arcStep ≠ lo := by
          rw [hstep_val] at hj0_bounds hj1_bounds ⊢; omega
        have hk0 : (lo / arcStep).toNat = j0 - 1 := by simp [hk0_eq, hlo_lt_j0]
        have hdiv_le : lo / arcStep ≤ hi / arcStep := Int.ediv_le_ediv hstepPos hlohi
        have hdiv0 : 0 ≤ lo / arcStep := Int.ediv_nonneg hlo0 hstepPos.le
        have hdiv1 : 0 ≤ hi / arcStep := Int.ediv_nonneg (hlo0.trans hlohi) hstepPos.le
        have hk0_le_j1 : (lo / arcStep).toNat ≤ j1 := by dsimp [j1]; omega
        omega
      have hiL := tblInterp_le htbl a b m lo hlo0
      have hiR := tblInterp_le htbl a b m hi (hlo0.trans hlohi)
      dsimp only at hiL hiR
      rw [hk0_eq_j1] at hiL
      have hlv_sec : (lv : ℝ) / (S : ℝ) ≤ secL j1 ((lo : ℝ) / (angleScale : ℝ)) - (tblErr a b : ℝ) / (S : ℝ) := by
        dsimp only [lv, secL, g, hR]; rw [Int.cast_sub, sub_div]; linarith [hiL.2.2]
      have hrv_sec : (rv : ℝ) / (S : ℝ) ≤ secL j1 ((hi : ℝ) / (angleScale : ℝ)) - (tblErr a b : ℝ) / (S : ℝ) := by
        dsimp only [rv, secL, g, hR]; rw [Int.cast_sub, sub_div]; linarith [hiR.2.2]
      have hmin_sec : (res : ℝ) / (S : ℝ) ≤
          min (secL j1 ((lo : ℝ) / (angleScale : ℝ))) (secL j1 ((hi : ℝ) / (angleScale : ℝ))) - (tblErr a b : ℝ) / (S : ℝ) := by
        have hm := le_min (hres_lv.trans hlv_sec) (hres_rv.trans hrv_sec)
        rw [min_sub_sub_right] at hm; exact hm
      have hcomb := hsecL_mono_comb j1 ((lo : ℝ) / (angleScale : ℝ)) ((hi : ℝ) / (angleScale : ℝ)) t hu_le_t ht_le_v
      have hsec := hsecL_le j1 t (hiL.1.trans hu_le_t) (ht_le_v.trans hiR.2.1)
      linarith

theorem evalArcPoint_lo_le (ops : IvOps) (hops : ops.Sound) (a b m xInt : Int) :
    ((evalArcPoint ops a b m xInt).lo : ℝ) / (S : ℝ) ≤
      (a : ℝ) * Real.cos ((xInt : ℝ) / (angleScale : ℝ)) +
      (b : ℝ) * Real.sin ((xInt : ℝ) / (angleScale : ℝ)) -
      (m : ℝ) * ((xInt : ℝ) / (angleScale : ℝ)) := by
  have ht : (FixedIv.ofFrac xInt angleScale).Contains ((xInt : ℝ) / (angleScale : ℝ)) :=
    FixedIv.ofFrac_contains (by decide)
  exact (FixedIv.sub_contains
    (FixedIv.add_contains (FixedIv.scaleInt_contains a (hops.cos_contains ht))
      (FixedIv.scaleInt_contains b (hops.sin_contains ht)))
    (FixedIv.scaleInt_contains m ht)).1

theorem minArcGridAux_sound (ops : IvOps) (hops : ops.Sound) (a b m hi : Int) :
    ∀ (fuel : Nat) (cur acc : Int) {t : ℝ},
      (cur : ℝ) ≤ t * (angleScale : ℝ) → t * (angleScale : ℝ) ≤ (hi : ℝ) →
      hi - cur ≤ (fuel : Int) * arcStep →
      ((minArcGridAux ops a b m hi fuel cur acc : ℝ) / (S : ℝ)) -
        ((a.natAbs + b.natAbs : Nat) : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ)) ^ 2 / 8 ≤
      (a : ℝ) * Real.cos t + (b : ℝ) * Real.sin t - (m : ℝ) * t
  | 0, cur, acc, t, hlo, hhi, hcov => by
      have hle : hi ≤ cur := by omega
      have hcur_eq : (cur : ℝ) = (hi : ℝ) := le_antisymm (hlo.trans hhi) (by exact_mod_cast hle)
      have ht_eq : t = (hi : ℝ) / (angleScale : ℝ) := by
        have hpos : (angleScale : ℝ) ≠ 0 := by norm_num [angleScale]
        have : t * (angleScale : ℝ) = (hi : ℝ) := le_antisymm hhi (hcur_eq ▸ hlo)
        field_simp [hpos]; linarith
      rw [ht_eq]
      simp only [minArcGridAux]
      have hmin : ((min acc (evalArcPoint ops a b m hi).lo : Int) : ℝ) / (S : ℝ) ≤
          ((evalArcPoint ops a b m hi).lo : ℝ) / (S : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) S_pos_real.le
      have hev := evalArcPoint_lo_le ops hops a b m hi
      have hnn : 0 ≤ ((a.natAbs + b.natAbs : Nat) : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ)) ^ 2 / 8 := by
        positivity
      linarith
  | fuel + 1, cur, acc, t, hlo, hhi, hcov => by
      unfold minArcGridAux
      by_cases hdone : hi ≤ cur
      · simp only [hdone, ↓reduceIte]
        have hcur_eq : (cur : ℝ) = (hi : ℝ) := le_antisymm (hlo.trans hhi) (by exact_mod_cast hdone)
        have ht_eq : t = (cur : ℝ) / (angleScale : ℝ) := by
          have hpos : (angleScale : ℝ) ≠ 0 := by norm_num [angleScale]
          have : t * (angleScale : ℝ) = (cur : ℝ) := le_antisymm (hcur_eq.symm ▸ hhi) hlo
          field_simp [hpos]; linarith
        rw [ht_eq]
        have hmin : ((min acc (evalArcPoint ops a b m cur).lo : Int) : ℝ) / (S : ℝ) ≤
            ((evalArcPoint ops a b m cur).lo : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) S_pos_real.le
        have hev := evalArcPoint_lo_le ops hops a b m cur
        have hnn : 0 ≤ ((a.natAbs + b.natAbs : Nat) : ℝ) * ((arcStep : ℝ) / (angleScale : ℝ)) ^ 2 / 8 := by
          positivity
        linarith
      · simp only [hdone, ↓reduceIte]
        set nxt := min hi (cur + arcStep)
        have hmono : ∀ (f : Nat) (c x : Int), minArcGridAux ops a b m hi f c x ≤ x := by
          intro f
          induction f with
          | zero => intro c x; exact min_le_left _ _
          | succ f ih =>
            intro c x; unfold minArcGridAux; split_ifs
            · exact min_le_left _ _
            · exact (ih _ _).trans (min_le_left _ _)
        by_cases hseg : t * (angleScale : ℝ) ≤ (nxt : ℝ)
        · have hpos : (0 : ℝ) < (angleScale : ℝ) := by norm_num [angleScale]
          have hu : (cur : ℝ) / (angleScale : ℝ) ≤ t := (div_le_iff₀ hpos).mpr hlo
          have hv : t ≤ (nxt : ℝ) / (angleScale : ℝ) := (le_div_iff₀ hpos).mpr hseg
          have hsec := secant_trig_lower (a := (a : ℝ)) (b := (b : ℝ)) (m := (m : ℝ)) hu hv
          have hres_le_cur : minArcGridAux ops a b m hi fuel nxt (min acc (evalArcPoint ops a b m cur).lo) ≤
              (evalArcPoint ops a b m cur).lo :=
            (hmono fuel nxt _).trans (min_le_right _ _)
          have hres_le_nxt : minArcGridAux ops a b m hi fuel nxt (min acc (evalArcPoint ops a b m cur).lo) ≤
              (evalArcPoint ops a b m nxt).lo := by
            cases fuel with
            | zero =>
              have hnxt_eq : nxt = hi := by
                have : hi - cur ≤ arcStep := by simpa using hcov
                dsimp [nxt]; omega
              rw [hnxt_eq]; exact min_le_right _ _
            | succ f' =>
              unfold minArcGridAux; split_ifs
              · exact min_le_right _ _
              · exact (hmono f' _ _).trans (min_le_right _ _)
          have h1 := (div_le_div_of_nonneg_right (Int.cast_le.mpr hres_le_cur) S_pos_real.le).trans
            (evalArcPoint_lo_le ops hops a b m cur)
          have h2 := (div_le_div_of_nonneg_right (Int.cast_le.mpr hres_le_nxt) S_pos_real.le).trans
            (evalArcPoint_lo_le ops hops a b m nxt)
          have hmin12 := le_min h1 h2
          have hwidth : (nxt : ℝ) / (angleScale : ℝ) - (cur : ℝ) / (angleScale : ℝ) ≤
              (arcStep : ℝ) / (angleScale : ℝ) := by
            rw [← sub_div]; apply div_le_div_of_nonneg_right _ hpos.le
            have : nxt - cur ≤ arcStep := by dsimp [nxt]; omega
            exact_mod_cast this
          have hwidth_nn : 0 ≤ (nxt : ℝ) / (angleScale : ℝ) - (cur : ℝ) / (angleScale : ℝ) := by linarith
          have hsqw : ((nxt : ℝ) / (angleScale : ℝ) - (cur : ℝ) / (angleScale : ℝ)) ^ 2 ≤
              ((arcStep : ℝ) / (angleScale : ℝ)) ^ 2 := by
            rw [pow_two, pow_two]; exact mul_self_le_mul_self hwidth_nn hwidth
          have habs : |(a : ℝ)| + |(b : ℝ)| = ((a.natAbs + b.natAbs : Nat) : ℝ) := by
            have hna : ∀ z : Int, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by
              rcases Int.natAbs_eq z with h | h
              · have h' : (z : ℝ) = ((z.natAbs : Int) : ℝ) := congrArg (Int.cast (R := ℝ)) h
                rw [h', Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
              · have h' : (z : ℝ) = ((-(z.natAbs : Int) : Int) : ℝ) := congrArg (Int.cast (R := ℝ)) h
                rw [h', Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
            push_cast; rw [hna a, hna b]
          rw [habs] at hsec
          have herr := mul_le_mul_of_nonneg_left hsqw (Nat.cast_nonneg (a.natAbs + b.natAbs) : (0 : ℝ) ≤ _)
          linarith
        · have hcov' : hi - nxt ≤ (fuel : Int) * arcStep := by
            have hs : (0 : Int) < arcStep := by decide
            dsimp [nxt]; push_cast at hcov
            by_cases hlt : hi ≤ cur + arcStep
            · rw [min_eq_left hlt]; nlinarith
            · rw [min_eq_right (le_of_not_ge hlt)]; linarith
          exact minArcGridAux_sound ops hops a b m hi fuel nxt (min acc (evalArcPoint ops a b m cur).lo)
            (le_of_not_ge hseg) hhi hcov'

theorem lowerArcTermQ_sound (ops : IvOps) (hops : ops.Sound) {a b m lo hi : Int} {t : ℝ}
    (hlo : (lo : ℝ) ≤ t * (angleScale : ℝ)) (hhi : t * (angleScale : ℝ) ≤ (hi : ℝ)) :
    (lowerArcTermQ ops a b m lo hi : ℝ) ≤
      (a : ℝ) * Real.cos t + (b : ℝ) * Real.sin t - (m : ℝ) * t := by
  have hcov : hi - lo ≤ ((if hi ≤ lo then 1 else ((hi - lo) / arcStep).toNat + 2 : Nat) : Int) * arcStep := by
    split_ifs with h
    · have : (0 : Int) < arcStep := by decide
      omega
    · have hpos : 0 < hi - lo := by omega
      have hs : (0 : Int) < arcStep := by decide
      have hdiv : 0 ≤ (hi - lo) / arcStep := Int.ediv_nonneg hpos.le hs.le
      have hto : (((hi - lo) / arcStep).toNat : Int) = (hi - lo) / arcStep :=
        Int.toNat_of_nonneg hdiv
      have hrem := Int.mul_ediv_add_emod (hi - lo) arcStep
      have hlt := Int.emod_lt_of_pos (hi - lo) hs
      push_cast; rw [hto]; nlinarith
  have h := minArcGridAux_sound ops hops a b m hi
    (if hi ≤ lo then 1 else ((hi - lo) / arcStep).toNat + 2) lo (evalArcPoint ops a b m lo).lo hlo hhi hcov
  unfold lowerArcTermQ
  dsimp only
  simp only [Rat.mkRat_eq_div, S_toNat_cast, ratOfNat_eq, angleScale_toNat_cast]
  push_cast at h ⊢
  linarith

private theorem angularFormCredit_rows_ok (ops : IvOps) {B : Nat} {dbm : Array (Array Int)}
    {rows : List ArcRow} {flows : List ArcFlow} {cred : ℚ}
    (hchk : angularFormCredit ops B dbm rows flows = some cred) :
    ∀ r ∈ rows, r.i < r.j ∧ r.j < B := by
  unfold angularFormCredit at hchk
  dsimp only at hchk
  have hinf : dbmInfeasible B dbm = false := by
    cases h : dbmInfeasible B dbm
    · rfl
    · simp [h] at hchk
  simp only [hinf, Bool.false_eq_true, ↓reduceIte] at hchk
  have hok : ((rows.all fun r => r.i < r.j && r.j < B) &&
      (flows.all fun fl => fl.i < B && fl.j < B && 0 ≤ fl.weight)) = true := by
    cases h : ((rows.all fun r => r.i < r.j && r.j < B) &&
        (flows.all fun fl => fl.i < B && fl.j < B && 0 ≤ fl.weight))
    · simp [h] at hchk
    · rfl
  simp only [Bool.and_eq_true] at hok
  intro r hr
  simpa [Bool.and_eq_true] using List.all_eq_true.mp hok.1 r hr

private theorem liftedAngle_bounds {cert : HermitianCert} (R : HermitianRealization cert) (k : Nat) :
    0 ≤ liftedAngle R k ∧ liftedAngle R k ≤ 2 * Real.pi := by
  unfold liftedAngle DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefixSum
  constructor
  · exact Finset.sum_nonneg fun i _ => by split_ifs; exact R.gap_nonneg i; exact le_rfl
  · calc
      (∑ i : Fin cert.B, if i.val < k then R.g i else 0) ≤ ∑ i : Fin cert.B, R.g i :=
        Finset.sum_le_sum fun i _ => by split_ifs; exact le_rfl; exact R.gap_nonneg i
      _ = 2 * Real.pi := R.gap_sum

private theorem trigTable_if_valid (ops : IvOps) (hops : ops.Sound) (b : Bool) (hiMax : Int) :
    TrigTableValid (if b then #[] else buildTrigTable ops hiMax) := by
  cases b
  · exact buildTrigTable_valid ops hops hiMax
  · intro j hj; simp at hj

/-- Soundness of native `angularFormCredit` (with both the trigonometric table shortcut
and the fallback grid scan). -/
theorem angularFormCredit_sound (ops : IvOps) (hops : ops.Sound)
    {cert : HermitianCert} (R : HermitianRealization cert)
    {dbm : Array (Array Int)} {rows : List ArcRow} {flows : List ArcFlow} {cred : ℚ}
    (hdbm : ∀ i j : Fin cert.B,
      scaledAngle R j.val - scaledAngle R i.val ≤ (matrixGet (10 * angleScale) dbm i j : ℝ))
    (hchk : angularFormCredit ops cert.B dbm rows flows = some cred) :
    (cred : ℝ) ≤
      (rows.map fun r =>
        (r.a : ℝ) * Real.cos (liftedAngle R r.j - liftedAngle R r.i) +
        (r.b : ℝ) * Real.sin (liftedAngle R r.j - liftedAngle R r.i)).sum := by
  unfold angularFormCredit at hchk
  dsimp only at hchk
  have hinf : dbmInfeasible cert.B dbm = false := by
    cases h : dbmInfeasible cert.B dbm
    · rfl
    · simp [h] at hchk
  simp only [hinf, Bool.false_eq_true, ↓reduceIte] at hchk
  have hbad : ((rows.all fun r => r.i < r.j && r.j < cert.B) &&
      (flows.all fun fl => fl.i < cert.B && fl.j < cert.B && 0 ≤ fl.weight)) = true := by
    cases h : ((rows.all fun r => r.i < r.j && r.j < cert.B) &&
        (flows.all fun fl => fl.i < cert.B && fl.j < cert.B && 0 ≤ fl.weight))
    · simp [h] at hchk
    · rfl
  simp only [hbad, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk
  subst hchk
  simp only [Bool.and_eq_true] at hbad
  have hokRows : ∀ r ∈ rows, r.i < r.j ∧ r.j < cert.B := fun r hr => by
    simpa [Bool.and_eq_true] using List.all_eq_true.mp hbad.1 r hr
  have hokFlows : ∀ fl ∈ flows, fl.i < cert.B ∧ fl.j < cert.B ∧ 0 ≤ fl.weight := fun fl hfl => by
    simpa [Bool.and_eq_true, and_assoc] using List.all_eq_true.mp hbad.2 fl hfl
  have haScale : (0 : ℝ) < (angleScale : ℝ) := by norm_num [angleScale]
  let tbl := if rows.isEmpty then #[] else buildTrigTable ops tauHi
  have htbl : TrigTableValid tbl := trigTable_if_valid ops hops rows.isEmpty tauHi
  have hrowFold : ∀ (rs : List ArcRow) (acc : ℚ),
      (∀ r ∈ rs, r.i < r.j ∧ r.j < cert.B) →
      ((rs.foldl (fun a r =>
        let lo := -dbmGet (10 * angleScale) dbm r.j r.i
        let hiB := dbmGet (10 * angleScale) dbm r.i r.j
        let term :=
          if 0 ≤ lo && lo ≤ hiB && hiB ≤ tauHi then lowerArcTermTbl tbl r.a r.b r.m lo hiB
          else lowerArcTermQ ops r.a r.b r.m lo hiB
        a + term) acc : ℚ) : ℝ) ≤
      (acc : ℝ) + (rs.map fun r =>
        (r.a : ℝ) * Real.cos (liftedAngle R r.j - liftedAngle R r.i) +
        (r.b : ℝ) * Real.sin (liftedAngle R r.j - liftedAngle R r.i) -
        (r.m : ℝ) * (liftedAngle R r.j - liftedAngle R r.i)).sum := by
    intro rs
    induction rs with
    | nil => intro acc _; simp
    | cons r rest ih =>
      intro acc hrs
      have hr := hrs r (by simp)
      have hrest : ∀ x ∈ rest, x.i < x.j ∧ x.j < cert.B := fun x hx => hrs x (List.mem_cons_of_mem _ hx)
      have hi : r.i < cert.B := hr.1.trans hr.2
      have hj : r.j < cert.B := hr.2
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hhi := hdbm ⟨r.i, hi⟩ ⟨r.j, hj⟩
      have hlo := hdbm ⟨r.j, hj⟩ ⟨r.i, hi⟩
      rw [← dbmGet_eq_matrixGet] at hhi hlo
      unfold scaledAngle at hhi hlo
      set lo := -dbmGet (10 * angleScale) dbm r.j r.i
      set hiB := dbmGet (10 * angleScale) dbm r.i r.j
      have hlo' : (lo : ℝ) ≤ (liftedAngle R r.j - liftedAngle R r.i) * (angleScale : ℝ) := by
        dsimp [lo]; push_cast; linarith
      have hhi' : (liftedAngle R r.j - liftedAngle R r.i) * (angleScale : ℝ) ≤ (hiB : ℝ) := by
        dsimp [hiB]; linarith
      have hterm : ((if 0 ≤ lo && lo ≤ hiB && hiB ≤ tauHi then lowerArcTermTbl tbl r.a r.b r.m lo hiB
          else lowerArcTermQ ops r.a r.b r.m lo hiB : ℚ) : ℝ) ≤
          (r.a : ℝ) * Real.cos (liftedAngle R r.j - liftedAngle R r.i) +
          (r.b : ℝ) * Real.sin (liftedAngle R r.j - liftedAngle R r.i) -
          (r.m : ℝ) * (liftedAngle R r.j - liftedAngle R r.i) := by
        split_ifs with hcond
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          exact lowerArcTermTbl_sound htbl hcond.1.1 hcond.1.2 hlo' hhi'
        · exact lowerArcTermQ_sound ops hops hlo' hhi'
      have hnext := ih (acc + if 0 ≤ lo && lo ≤ hiB && hiB ≤ tauHi then lowerArcTermTbl tbl r.a r.b r.m lo hiB
          else lowerArcTermQ ops r.a r.b r.m lo hiB) hrest
      push_cast at hnext
      linarith
  have hflowFold : ∀ (fls : List ArcFlow) (acc : ℚ),
      (∀ fl ∈ fls, fl.i < cert.B ∧ fl.j < cert.B ∧ 0 ≤ fl.weight) →
      ((fls.foldl (fun a fl =>
        let u := dbmGet (10 * angleScale) dbm fl.i fl.j
        a - mkRat (fl.weight * u) angleScale.toNat) acc : ℚ) : ℝ) ≤
      (acc : ℝ) + (fls.map fun fl =>
        -(fl.weight : ℝ) * (liftedAngle R fl.j - liftedAngle R fl.i)).sum := by
    intro fls
    induction fls with
    | nil => intro acc _; simp
    | cons fl rest ih =>
      intro acc hfls
      have hfl := hfls fl (by simp)
      have hrest : ∀ x ∈ rest, x.i < cert.B ∧ x.j < cert.B ∧ 0 ≤ x.weight :=
        fun x hx => hfls x (List.mem_cons_of_mem _ hx)
      have hi : fl.i < cert.B := hfl.1
      have hj : fl.j < cert.B := hfl.2.1
      have hw : (0 : ℝ) ≤ (fl.weight : ℝ) := by exact_mod_cast hfl.2.2
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hbd := hdbm ⟨fl.i, hi⟩ ⟨fl.j, hj⟩
      rw [← dbmGet_eq_matrixGet] at hbd
      unfold scaledAngle at hbd
      have hdiv : liftedAngle R fl.j - liftedAngle R fl.i ≤
          (dbmGet (10 * angleScale) dbm fl.i fl.j : ℝ) / (angleScale : ℝ) := by
        rw [le_div_iff₀ haScale]; linarith
      have hmul := mul_le_mul_of_nonneg_left hdiv hw
      have hnext := ih (acc - mkRat (fl.weight * dbmGet (10 * angleScale) dbm fl.i fl.j) angleScale.toNat) hrest
      have hmk : mkRat (fl.weight * dbmGet (10 * angleScale) dbm fl.i fl.j) angleScale.toNat =
          ((fl.weight * dbmGet (10 * angleScale) dbm fl.i fl.j : Int) : ℚ) / (angleScale : ℚ) := by
        rw [Rat.mkRat_eq_div, angleScale_toNat_cast]
      rw [hmk] at hnext ⊢
      push_cast at hnext ⊢
      have hfrac : (fl.weight : ℝ) * (dbmGet (10 * angleScale) dbm fl.i fl.j : ℝ) / (angleScale : ℝ) =
          (fl.weight : ℝ) * ((dbmGet (10 * angleScale) dbm fl.i fl.j : ℝ) / (angleScale : ℝ)) := by ring
      linarith
  let gradAt (k : Nat) : Int :=
    rows.foldl (fun g r => g + (if r.j == k then r.m else 0) - (if r.i == k then r.m else 0)) 0 +
    flows.foldl (fun g fl => g + (if fl.j == k then fl.weight else 0) - (if fl.i == k then fl.weight else 0)) 0
  have hrowGrad : ∀ (rs : List ArcRow) (k : Nat) (acc : Int),
      rs.foldl (fun g r => g + (if r.j == k then r.m else 0) - (if r.i == k then r.m else 0)) acc =
        acc + (rs.map fun r => (if r.j == k then r.m else 0) - (if r.i == k then r.m else 0)).sum := by
    intro rs k; induction rs with
    | nil => intro acc; simp
    | cons r rest ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; ring
  have hflowGrad : ∀ (fls : List ArcFlow) (k : Nat) (acc : Int),
      fls.foldl (fun g fl => g + (if fl.j == k then fl.weight else 0) - (if fl.i == k then fl.weight else 0)) acc =
        acc + (fls.map fun fl => (if fl.j == k then fl.weight else 0) - (if fl.i == k then fl.weight else 0)).sum := by
    intro fls k; induction fls with
    | nil => intro acc; simp
    | cons fl rest ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; rw [ih]; ring
  have hgrad_id : (∑ k ∈ Finset.range cert.B, (gradAt k : ℝ) * liftedAngle R k) =
      (rows.map fun r => (r.m : ℝ) * (liftedAngle R r.j - liftedAngle R r.i)).sum +
      (flows.map fun fl => (fl.weight : ℝ) * (liftedAngle R fl.j - liftedAngle R fl.i)).sum := by
    have hrowSum : ∀ (rs : List ArcRow), (∀ r ∈ rs, r.i < cert.B ∧ r.j < cert.B) →
        (∑ k ∈ Finset.range cert.B,
          (((rs.map fun r => (if r.j == k then r.m else (0 : Int)) - (if r.i == k then r.m else (0 : Int))).sum : Int) : ℝ) *
            liftedAngle R k) =
        (rs.map fun r => (r.m : ℝ) * (liftedAngle R r.j - liftedAngle R r.i)).sum := by
      intro rs; induction rs with
      | nil => intro _; simp
      | cons r rest ih =>
        intro hrs; have hr := hrs r (by simp)
        have hstep : (∑ k ∈ Finset.range cert.B,
            ((((r :: rest).map fun x => (if x.j == k then x.m else (0 : Int)) - (if x.i == k then x.m else (0 : Int))).sum : Int) : ℝ) *
              liftedAngle R k) =
            (∑ k ∈ Finset.range cert.B,
              ((((if r.j == k then r.m else (0 : Int)) - (if r.i == k then r.m else (0 : Int)) : Int) : ℝ) * liftedAngle R k)) +
            (∑ k ∈ Finset.range cert.B,
              (((rest.map fun x => (if x.j == k then x.m else (0 : Int)) - (if x.i == k then x.m else (0 : Int))).sum : Int) : ℝ) *
                liftedAngle R k) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k _
          simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul]
        rw [hstep, ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx)), List.map_cons, List.sum_cons]
        congr 1
        have h1 : (∑ k ∈ Finset.range cert.B,
            (((if r.j == k then r.m else (0 : Int)) - (if r.i == k then r.m else (0 : Int)) : Int) : ℝ) * liftedAngle R k) =
            (∑ k ∈ Finset.range cert.B, if r.j = k then (r.m : ℝ) * liftedAngle R k else 0) -
            (∑ k ∈ Finset.range cert.B, if r.i = k then (r.m : ℝ) * liftedAngle R k else 0) := by
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _
          by_cases hj : r.j = k <;> by_cases hi : r.i = k <;> simp [hj, hi]
        rw [h1, Finset.sum_ite_eq, Finset.sum_ite_eq]
        simp [Finset.mem_range.mpr hr.1, Finset.mem_range.mpr hr.2]; ring
    have hflowSum : ∀ (fls : List ArcFlow), (∀ fl ∈ fls, fl.i < cert.B ∧ fl.j < cert.B) →
        (∑ k ∈ Finset.range cert.B,
          (((fls.map fun fl => (if fl.j == k then fl.weight else (0 : Int)) - (if fl.i == k then fl.weight else (0 : Int))).sum : Int) : ℝ) *
            liftedAngle R k) =
        (fls.map fun fl => (fl.weight : ℝ) * (liftedAngle R fl.j - liftedAngle R fl.i)).sum := by
      intro fls; induction fls with
      | nil => intro _; simp
      | cons fl rest ih =>
        intro hfls; have hfl := hfls fl (by simp)
        have hstep : (∑ k ∈ Finset.range cert.B,
            ((((fl :: rest).map fun x => (if x.j == k then x.weight else (0 : Int)) - (if x.i == k then x.weight else (0 : Int))).sum : Int) : ℝ) *
              liftedAngle R k) =
            (∑ k ∈ Finset.range cert.B,
              ((((if fl.j == k then fl.weight else (0 : Int)) - (if fl.i == k then fl.weight else (0 : Int)) : Int) : ℝ) * liftedAngle R k)) +
            (∑ k ∈ Finset.range cert.B,
              (((rest.map fun x => (if x.j == k then x.weight else (0 : Int)) - (if x.i == k then x.weight else (0 : Int))).sum : Int) : ℝ) *
                liftedAngle R k) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k _
          simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul]
        rw [hstep, ih (fun x hx => hfls x (List.mem_cons_of_mem _ hx)), List.map_cons, List.sum_cons]
        congr 1
        have h1 : (∑ k ∈ Finset.range cert.B,
            (((if fl.j == k then fl.weight else (0 : Int)) - (if fl.i == k then fl.weight else (0 : Int)) : Int) : ℝ) * liftedAngle R k) =
            (∑ k ∈ Finset.range cert.B, if fl.j = k then (fl.weight : ℝ) * liftedAngle R k else 0) -
            (∑ k ∈ Finset.range cert.B, if fl.i = k then (fl.weight : ℝ) * liftedAngle R k else 0) := by
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _
          by_cases hj : fl.j = k <;> by_cases hi : fl.i = k <;> simp [hj, hi]
        rw [h1, Finset.sum_ite_eq, Finset.sum_ite_eq]
        simp [Finset.mem_range.mpr hfl.1, Finset.mem_range.mpr hfl.2]; ring
    have hsplit : (∑ k ∈ Finset.range cert.B, (gradAt k : ℝ) * liftedAngle R k) =
        (∑ k ∈ Finset.range cert.B,
          (((rows.map fun r => (if r.j == k then r.m else (0 : Int)) - (if r.i == k then r.m else (0 : Int))).sum : Int) : ℝ) * liftedAngle R k) +
        (∑ k ∈ Finset.range cert.B,
          (((flows.map fun fl => (if fl.j == k then fl.weight else (0 : Int)) - (if fl.i == k then fl.weight else (0 : Int))).sum : Int) : ℝ) * liftedAngle R k) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k _
      dsimp [gradAt]; rw [hrowGrad rows k 0, hflowGrad flows k 0, zero_add, zero_add]; push_cast; ring
    rw [hsplit, hrowSum rows (fun r hr => ⟨(hokRows r hr).1.trans (hokRows r hr).2, (hokRows r hr).2⟩),
      hflowSum flows (fun fl hfl => ⟨(hokFlows fl hfl).1, (hokFlows fl hfl).2.1⟩)]
  have hgradFold : ∀ (ks : List Nat) (acc : Int),
      ks.foldl (fun a k => if k == 0 then a else a + min 0 (gradAt k)) acc =
        acc + (ks.map fun k => if k == 0 then 0 else min 0 (gradAt k)).sum := by
    intro ks; induction ks with
    | nil => intro acc; simp
    | cons k rest ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons]; split_ifs <;> rw [ih] <;> ring
  have hgrad_le : ((tauHi * ((List.range cert.B).foldl (fun acc k =>
      if k == 0 then acc else acc + min 0 (gradAt k)) 0) : Int) : ℝ) / (angleScale : ℝ) ≤
      ∑ k ∈ Finset.range cert.B, (gradAt k : ℝ) * liftedAngle R k := by
    rw [hgradFold, zero_add]
    have hsum_eq : (((List.range cert.B).map fun k => if k == 0 then 0 else min 0 (gradAt k)).sum : ℝ) =
        ∑ k ∈ Finset.range cert.B, (if k = 0 then (0 : ℝ) else ((min 0 (gradAt k) : Int) : ℝ)) := by
      have hl : ∀ m : Nat, (((List.range m).map fun k => if k == 0 then 0 else min 0 (gradAt k)).sum : ℝ) =
          ∑ k ∈ Finset.range m, (if k = 0 then (0 : ℝ) else ((min 0 (gradAt k) : Int) : ℝ)) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            Finset.sum_range_succ, Int.cast_add, ih]
          congr 1; by_cases hm0 : m = 0 <;> simp [hm0]
      exact hl cert.B
    rw [Int.cast_mul, hsum_eq, mul_div_right_comm, Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    by_cases hk0 : k = 0
    · subst hk0; simp [liftedAngle]
    · simp only [hk0, ↓reduceIte]
      have hth := le_tauHi
      have hbd := liftedAngle_bounds R k
      by_cases hg0 : 0 ≤ gradAt k
      · have hg0R : (0 : ℝ) ≤ (gradAt k : ℝ) := by exact_mod_cast hg0
        rw [Int.cast_min, Int.cast_zero, min_eq_left hg0R, mul_zero]
        exact mul_nonneg hg0R hbd.1
      · have hgneg : gradAt k ≤ 0 := by omega
        have hgnegR : (gradAt k : ℝ) ≤ 0 := by exact_mod_cast hgneg
        rw [Int.cast_min, Int.cast_zero, min_eq_right hgnegR]
        have hle_tau : liftedAngle R k ≤ (tauHi : ℝ) / (angleScale : ℝ) := by
          rw [le_div_iff₀ haScale]; nlinarith [hbd.2, hth, haScale]
        have hm := mul_le_mul_of_nonpos_left hle_tau hgnegR
        linarith [hm, mul_comm ((tauHi : ℝ) / (angleScale : ℝ)) (gradAt k : ℝ)]
  have hr1 := hrowFold rows (mkRat 0 1) hokRows
  have hf1 := hflowFold flows (mkRat 0 1) hokFlows
  have hrowSplitAux : ∀ (rs : List ArcRow), (rs.map fun r =>
      (r.a : ℝ) * Real.cos (liftedAngle R r.j - liftedAngle R r.i) +
      (r.b : ℝ) * Real.sin (liftedAngle R r.j - liftedAngle R r.i) -
      (r.m : ℝ) * (liftedAngle R r.j - liftedAngle R r.i)).sum =
      (rs.map fun r =>
        (r.a : ℝ) * Real.cos (liftedAngle R r.j - liftedAngle R r.i) +
        (r.b : ℝ) * Real.sin (liftedAngle R r.j - liftedAngle R r.i)).sum -
      (rs.map fun r => (r.m : ℝ) * (liftedAngle R r.j - liftedAngle R r.i)).sum := by
    intro rs; induction rs with
    | nil => simp
    | cons r rest ih => simp only [List.map_cons, List.sum_cons]; linarith
  have hflowNegAux : ∀ (fls : List ArcFlow), (fls.map fun fl => -(fl.weight : ℝ) * (liftedAngle R fl.j - liftedAngle R fl.i)).sum =
      -(fls.map fun fl => (fl.weight : ℝ) * (liftedAngle R fl.j - liftedAngle R fl.i)).sum := by
    intro fls; induction fls with
    | nil => simp
    | cons fl rest ih => simp only [List.map_cons, List.sum_cons]; linarith
  have hrowSplit := hrowSplitAux rows
  have hflowNeg := hflowNegAux flows
  rw [Rat.mkRat_eq_div (tauHi * _), angleScale_toNat_cast]
  simp only [mkRat_zero_one] at hr1 hf1 ⊢
  rw [Int.cast_mul] at hgrad_le
  dsimp only [tbl] at hr1
  dsimp only [gradAt] at hgrad_le hgrad_id
  push_cast at hr1 hf1 ⊢
  linarith only [hgrad_id, hgrad_le, hrowSplit, hflowNeg, hr1, hf1]

end

/-! ## Section 4: Native Hermitian Obstruction Checker, Decoders & Soundness -/

def chordCapInt (ops : IvOps) (U : Rat) (m : Nat) : Option Int :=
  match ops.asin (FixedIv.ofRat (ratOfNat m * U * mkRat 1 2)) with
  | none => none
  | some iv => some (cdivPos (2 * iv.hi * angleScale) S)

def anchorPathEdges (ops : IvOps) (nNodes B : Nat) (U : Rat) (capRadInt : Int)
    (rods : List (Nat × Nat)) : List Edge :=
  (List.range B).flatMap fun j =>
    let dist := computeHopDists nNodes j 8 rods
    (List.range B).flatMap fun k =>
      if j < k then
        let m := dist.getD k 99
        if 1 ≤ m && m ≤ 8 then
          match chordCapInt ops U m with
          | none => []
          | some bnd =>
            let fwd := if Int.ofNat (k - j) * capRadInt + bnd < tauLo then [⟨j, k, bnd⟩] else []
            let bwd := if Int.ofNat (B - (k - j)) * capRadInt + bnd < tauLo then [⟨k, j, bnd - tauLo⟩] else []
            fwd ++ bwd
        else []
      else []

def baseDBMEdges (ops : IvOps) (nNodes B : Nat) (U : Rat) (capRadInt : Int)
    (rods : List (Nat × Nat)) : List Edge :=
  let adj := (List.range (B - 1)).flatMap fun j => [⟨j, j + 1, capRadInt⟩, ⟨j + 1, j, 0⟩]
  let wrap : List Edge := if 0 < B then [⟨B - 1, 0, capRadInt - tauLo⟩, ⟨0, B - 1, tauHi⟩] else []
  adj ++ wrap ++ anchorPathEdges ops nNodes B U capRadInt rods

def areaLowerQ (ops : IvOps) (capTurn : Rat) : Option Rat :=
  if mkRat 0 1 < capTurn && capTurn < mkRat 1 2 then
    let k : Nat := capTurn.den / capTurn.num.toNat
    let rem : Rat := mkRat 1 1 - ratOfNat k * capTurn
    if mkRat 0 1 ≤ rem && rem ≤ capTurn then
      let sCap := ops.sin (ops.mul FixedIv.twoPi (FixedIv.ofRat capTurn))
      let sRem := ops.sin (ops.mul FixedIv.twoPi (FixedIv.ofRat rem))
      some ((ratOfNat k * fixedLoQ sCap + fixedLoQ sRem) * mkRat 1 2)
    else none
  else none

def convexWindingLowerQ (ops : IvOps) (B : Nat) (capTurn chordPrice : Rat) : Option Rat :=
  if 3 ≤ B && mkRat 1 B ≤ capTurn && capTurn < mkRat 1 4 && mkRat 0 1 < chordPrice then
    let capRad := ops.mul FixedIv.twoPi (FixedIv.ofRat capTurn)
    let cCap := ops.cos capRad
    let sCap := ops.sin capRad
    if 0 < cCap.lo && fixedHiQ sCap ≤ chordPrice * fixedLoQ cCap then
      let avgRad := ops.mul FixedIv.twoPi (FixedIv.ofFrac 1 (Int.ofNat B))
      let sAvg := ops.sin avgRad
      let cAvg := ops.cos avgRad
      some (ratOfNat B * mkRat 1 2 * (fixedLoQ sAvg + chordPrice * (mkRat 1 1 - fixedHiQ cAvg)))
    else none
  else none

def targetLowerQ (ops : IvOps) (B : Nat) (capTurn chordPrice : Rat) : Option Rat :=
  if chordPrice == mkRat 0 1 then areaLowerQ ops capTurn
  else if mkRat 0 1 < chordPrice then convexWindingLowerQ ops B capTurn chordPrice
  else none

def cycleAreaTerms (N : Nat) (q : Rat) (cyc : List Nat) : HTerms :=
  if q == mkRat 0 1 || cyc.length < 2 then []
  else
    let m := cyc.length
    (List.range m).filterMap fun idx =>
      match cyc[idx]?, cyc[(idx + 1) % m]? with
      | some u, some v =>
        if u < N && v < N then some (mkHTerm (q * mkRat 1 2) 2 u v) else none
      | _, _ => none

def tangentParams (U : Rat) (tg : FootprintTangent) : Rat × Rat :=
  let Q := U.inv
  let aT := Q * Q + mkRat 1 1 - Q * (tg.t + tg.t.inv)
  let bT := Q * (tg.t + Q * Q * tg.t.inv - ratOfInt 2 * Q)
  let h : Rat := ratOfNat tg.hops
  let kFac := mkRat 1 1 - ratDiv h tg.R
  (kFac * aT + h * h - h * tg.R, U * U * kFac * bT * mkRat 1 4)

def buildLeafTerms (n B K : Nat) (faces : Array TriFace) (leaf : HermitianLeaf) : HTerms :=
  let N := B + n + faces.size
  let dQ : Rat := ratOfNat leaf.den
  let sQ : Rat := ratOfNat leaf.arcScale
  let ancRods : HTerms := (List.range B).flatMap fun j =>
    let w0 := ratDiv (ratOfInt (leaf.ancRodW.getD (2 * j) 0)) dQ
    let w1 := ratDiv (ratOfInt (leaf.ancRodW.getD (2 * j + 1) 0)) dQ
    let t0 := if j < N && B + j < N && w0 != mkRat 0 1 then [mkHTerm w0 1 j (B + j)] else []
    let t1 := if j < N && B + (j + 1) % B < N && w1 != mkRat 0 1 then [mkHTerm w1 1 j (B + (j + 1) % B)] else []
    t0 ++ t1
  let faceRods : HTerms := (List.range faces.size).flatMap fun fi =>
    let (u, v, w) := faces.getD fi (0, 0, 0)
    let wf := B + n + fi
    let mkR (wtInt : Int) (c : Nat) : HTerms :=
      let wt := ratDiv (ratOfInt wtInt) dQ
      if wf < N && B + c < N && wt != mkRat 0 1 then [mkHTerm wt 1 wf (B + c)] else []
    mkR (leaf.faceRodW.getD (3 * fi) 0) u ++
    mkR (leaf.faceRodW.getD (3 * fi + 1) 0) v ++
    mkR (leaf.faceRodW.getD (3 * fi + 2) 0) w
  let ancDiags : HTerms := (List.range B).filterMap fun j =>
    let wd := ratDiv (ratOfInt (leaf.ancDiag.getD j 0)) dQ
    if j < N && wd != mkRat 0 1 then some (mkHTerm wd 0 j 0) else none
  let areaA := cycleAreaTerms N (mkRat (-1) 1) (List.range B)
  let areaO := cycleAreaTerms N (ratDiv (ratOfInt leaf.muO) dQ) ((List.range B).map (B + ·))
  let areaS := cycleAreaTerms N (ratDiv (ratOfInt leaf.nuS) dQ) ((List.range K).map (B + B + ·))
  let orientT : HTerms :=
    if leaf.orientW.isEmpty then []
    else (List.range faces.size).flatMap fun fi =>
      let wo := ratDiv (ratOfInt (leaf.orientW.getD fi 0)) dQ
      let (u, v, w) := faces.getD fi (0, 0, 0)
      cycleAreaTerms N (-wo) [B + u, B + v, B + w]
  let chordT : HTerms :=
    if leaf.chordPrice == mkRat 0 1 then []
    else (List.range B).filterMap fun j =>
      let jn := (j + 1) % B
      if j < N && jn < N then some (mkHTerm (-(leaf.chordPrice * mkRat 1 4)) 1 j jn) else none
  let arcT : HTerms := leaf.arcRows.flatMap fun r =>
    let aq := ratDiv (ratOfInt r.a) sQ
    let bq := ratDiv (ratOfInt r.b) sQ
    if r.i < N && r.j < N then
      [mkHTerm (-(aq * mkRat 1 2)) 0 r.i 0,
       mkHTerm (-(aq * mkRat 1 2)) 0 r.j 0,
       mkHTerm (aq * mkRat 1 2) 1 r.i r.j,
       mkHTerm (-bq) 2 r.i r.j]
    else []
  let capWT : HTerms :=
    if leaf.capWW.isEmpty then []
    else (List.range faces.size).filterMap fun fi =>
      let wv := ratDiv (ratOfInt (leaf.capWW.getD fi 0)) dQ
      if B + n + fi < N && wv != mkRat 0 1 then some (mkHTerm wv 0 (B + n + fi) 0) else none
  let capCT : HTerms :=
    if leaf.capCW.isEmpty then []
    else (List.range n).filterMap fun vi =>
      let wv := ratDiv (ratOfInt (leaf.capCW.getD vi 0)) dQ
      if B + vi < N && wv != mkRat 0 1 then some (mkHTerm wv 0 (B + vi) 0) else none
  let tangT : HTerms := leaf.tangents.flatMap fun tg =>
    if tg.weight == (0 : Int) then []
    else
      let wq := ratDiv (ratOfInt tg.weight) dQ
      let aPrev := (tg.owner + B - 1) % B
      let tN := if tg.node < N then [mkHTerm (-wq) 0 tg.node 0] else []
      let tC := if aPrev < N && tg.owner < N then [mkHTerm (wq * tg.cFloor) 1 aPrev tg.owner] else []
      tN ++ tC
  let delT : HTerms := leaf.delCuts.flatMap fun dc =>
    if dc.weight == (0 : Int) then []
    else
      let wq := ratDiv (ratOfInt dc.weight) dQ
      let (u, v, w) := faces.getD dc.faceIdx (0, 0, 0)
      let wf := B + n + dc.faceIdx
      let mkR (wt : Rat) (c : Nat) : HTerms :=
        if wf < N && B + c < N then [mkHTerm wt 1 wf (B + c)] else []
      mkR (wq * mkRat 1 3) u ++ mkR (wq * mkRat 1 3) v ++ mkR (wq * mkRat 1 3) w ++ mkR (-wq) dc.center
  let avorT : HTerms := leaf.avorCuts.flatMap fun ac =>
    if ac.weight == (0 : Int) then []
    else
      let wq := ratDiv (ratOfInt ac.weight) dQ
      let o0 := ac.anchor
      let o1 := (ac.anchor + 1) % B
      let mkR (wt : Rat) (c : Nat) : HTerms :=
        if ac.anchor < N && B + c < N then [mkHTerm wt 1 ac.anchor (B + c)] else []
      mkR (wq * mkRat 1 2) o0 ++ mkR (wq * mkRat 1 2) o1 ++ mkR (-wq) ac.center
  ancRods ++ faceRods ++ ancDiags ++ areaA ++ areaO ++ areaS ++
    orientT ++ chordT ++ arcT ++ capWT ++ capCT ++ tangT ++ delT ++ avorT

def checkLeafGuard (n B : Nat) (U : Rat) (faces : Array TriFace)
    (rods : List (Nat × Nat)) (leaf : HermitianLeaf) : Bool :=
  let Fcnt := faces.size
  let N := B + n + Fcnt
  let okSizes :=
    0 < leaf.den && 0 < leaf.arcScale && mkRat 0 1 ≤ leaf.chordPrice &&
    leaf.ancRodW.size == 2 * B && leaf.faceRodW.size == 3 * Fcnt &&
    leaf.ancDiag.size == B && 0 ≤ leaf.muO && 0 ≤ leaf.nuS &&
    (leaf.orientW.isEmpty || (leaf.orientW.size == Fcnt && allArray leaf.orientW (0 ≤ ·))) &&
    (leaf.capWW.isEmpty || (leaf.capWW.size == Fcnt && allArray leaf.capWW (0 ≤ ·))) &&
    (leaf.capCW.isEmpty || (leaf.capCW.size == n && allArray leaf.capCW (0 ≤ ·)))
  let okAncSums := allIdx B fun j =>
    0 ≤ leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0
  let okFaceSums := allIdx Fcnt fun fi =>
    0 ≤ leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
      leaf.faceRodW.getD (3 * fi + 2) 0
  let okDel := leaf.delCuts.all fun dc =>
    dc.faceIdx < Fcnt && dc.center < n && 0 ≤ dc.weight &&
    (let (u, v, w) := faces.getD dc.faceIdx (0, 0, 0)
     dc.center != u && dc.center != v && dc.center != w)
  let okAvor := leaf.avorCuts.all fun ac =>
    ac.anchor < B && ac.center < n && 0 ≤ ac.weight &&
    ac.center != ac.anchor && ac.center != (ac.anchor + 1) % B
  let okTang := leaf.tangents.all fun tg =>
    B ≤ tg.node && tg.node < N && tg.owner < B && tg.hops ≤ 3 && 0 ≤ tg.weight &&
    mkRat 0 1 < tg.t && ratOfNat tg.hops < tg.R &&
    (let (_, cH) := tangentParams U tg
     mkRat 0 1 ≤ tg.cFloor && tg.cFloor ≤ cH &&
     (computeHopDists N (B + tg.owner) tg.hops rods).getD tg.node 99 ≤ tg.hops)
  okSizes && okAncSums && okFaceSums && okDel && okAvor && okTang

def checkHermitianLeaf (ops : IvOps) (checkTermsFn : Nat → List HTerm → Bool)
    (n B K : Nat) (U capTurn : Rat) (faces : Array TriFace)
    (rods : List (Nat × Nat)) (dbm : Array (Array Int)) (leaf : HermitianLeaf) : Bool :=
  let Fcnt := faces.size
  let N := B + n + Fcnt
  if !checkLeafGuard n B U faces rods leaf then false
  else
    match targetLowerQ ops B capTurn leaf.chordPrice,
          angularFormCredit ops B dbm leaf.arcRows leaf.arcFlows with
    | some targetLo, some arcCred =>
      let dQ : Rat := ratOfNat leaf.den
      let sQ : Rat := ratOfNat leaf.arcScale
      let rodSum : Int :=
        (List.range B).foldl (fun acc j =>
          acc + leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0) 0 +
        (List.range Fcnt).foldl (fun acc fi =>
          acc + leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
            leaf.faceRodW.getD (3 * fi + 2) 0) 0
      let FT : Nat := 2 * n - B - 2
      let FH : Nat := 2 * (n - B) - K - 2
      let areaBudget : Rat :=
        ratOfInt leaf.muO * (ratOfNat FT * mkRat 12990381056766579702 (10 ^ 19)) +
        ratOfInt leaf.nuS * (ratOfNat FH * mkRat 12990381056766579702 (10 ^ 19))
      let capWSum : Int := leaf.capWW.toList.sum
      let capCSum : Int := leaf.capCW.toList.sum
      let ancDiagSum : Int := leaf.ancDiag.toList.sum
      let tangDebit : Rat := leaf.tangents.foldl (fun acc tg =>
        let (aH, _) := tangentParams U tg
        acc + ratOfInt tg.weight * aH) (mkRat 0 1)
      let r2Coeff : Rat := ratOfInt rodSum + areaBudget - ratOfInt capCSum
      let upper : Rat :=
        ratDiv (U * U * (r2Coeff - tangDebit) + ratOfInt (capWSum + capCSum + ancDiagSum)) dQ -
          ratDiv arcCred sQ
      mkRat 0 1 ≤ r2Coeff && upper < targetLo &&
        checkTermsFn N (buildLeafTerms n B K faces leaf)
    | _, _ => false

def checkHermitianTree (ops : IvOps) (checkTermsFn : Nat → List HTerm → Bool)
    (n B K : Nat) (U capTurn : Rat) (faces : Array TriFace)
    (rods : List (Nat × Nat)) (edges : List Edge) : HermitianTree → Bool
  | .empty => dbmInfeasible B (closeDBM B edges)
  | .leaf data =>
    let dbm := closeDBM B edges
    if dbmInfeasible B dbm then true
    else checkHermitianLeaf ops checkTermsFn n B K U capTurn faces rods dbm data
  | .split a b cut left right =>
    let dbm := closeDBM B edges
    if dbmInfeasible B dbm then true
    else
      a < B && b < B && a != b &&
      checkHermitianTree ops checkTermsFn n B K U capTurn faces rods (⟨a, b, cut⟩ :: edges) left &&
      checkHermitianTree ops checkTermsFn n B K U capTurn faces rods (⟨b, a, -cut⟩ :: edges) right

def checkHermitianHeaderGuard (ops : IvOps) (cert : HermitianCert) : Bool :=
  let capSinLo := (ops.sin (ops.mul FixedIv.pi (FixedIv.ofRat cert.capTurn))).lo
  let uIv := FixedIv.ofRat cert.U
  cert.n == cert.B + cert.K + cert.d &&
  mkRat 0 1 < cert.U && cert.U < mkRat 1 2 &&
  mkRat 0 1 < cert.capTurn && cert.capTurn < mkRat 1 2 &&
  uIv.hi < capSinLo &&
  auditPlanarTriangulation cert.n cert.B cert.K cert.faces &&
  checkWordMatchesFaces cert.B cert.K cert.word cert.faces &&
  checkK1FaceIso cert.n cert.B cert.k1Faces cert.faces
    cert.isoShift cert.isoMirror cert.isoMap cert.isoInv

def checkHermitianCert (ops : IvOps) (checkTermsFn : Nat → List HTerm → Bool)
    (cert : HermitianCert) : Bool :=
  let N := cert.B + cert.n + cert.faces.size
  if !checkHermitianHeaderGuard ops cert then false
  else
    match ops.asin (FixedIv.ofRat cert.U) with
    | none => false
    | some aIv =>
      let capRadInt := cdivPos (2 * aIv.hi * angleScale) S
      let rods := unitRods cert.n cert.B cert.faces
      let baseEdges := baseDBMEdges ops N cert.B cert.U capRadInt rods
      checkHermitianTree ops checkTermsFn cert.n cert.B cert.K cert.U cert.capTurn cert.faces rods baseEdges cert.tree

/-! ### Typed `Array Int` Decoders for `HermitianCert` Bundles -/

def decodeDelCut (data : Array Int) (pos : Nat) : Option (DelCut × Nat) := do
  let (faceIdx, p) ← readNat data pos
  let (center, p) ← readNat data p
  let (weight, p) ← readInt data p
  some ({ faceIdx, center, weight }, p)

def decodeAvorCut (data : Array Int) (pos : Nat) : Option (AvorCut × Nat) := do
  let (anchor, p) ← readNat data pos
  let (center, p) ← readNat data p
  let (weight, p) ← readInt data p
  some ({ anchor, center, weight }, p)

def decodeFootprintTangent (data : Array Int) (pos : Nat) : Option (FootprintTangent × Nat) := do
  let (node, p) ← readNat data pos
  let (owner, p) ← readNat data p
  let (hops, p) ← readNat data p
  let (t, p) ← readRat data p
  let (R, p) ← readRat data p
  let (weight, p) ← readInt data p
  let (cFloor, p) ← readRat data p
  some ({ node, owner, hops, t, R, weight, cFloor }, p)

def decodeArcRow (data : Array Int) (pos : Nat) : Option (ArcRow × Nat) := do
  let (i, p) ← readNat data pos
  let (j, p) ← readNat data p
  let (a, p) ← readInt data p
  let (b, p) ← readInt data p
  let (m, p) ← readInt data p
  some ({ i, j, a, b, m }, p)

def decodeArcFlow (data : Array Int) (pos : Nat) : Option (ArcFlow × Nat) := do
  let (i, p) ← readNat data pos
  let (j, p) ← readNat data p
  let (weight, p) ← readInt data p
  some ({ i, j, weight }, p)

def decodeHermitianLeaf (data : Array Int) (pos : Nat) : Option (HermitianLeaf × Nat) := do
  let (den, p) ← readNat data pos
  let (chordPrice, p) ← readRat data p
  let (ancRodW, p) ← readIntArray data p
  let (faceRodW, p) ← readIntArray data p
  let (ancDiag, p) ← readIntArray data p
  let (muO, p) ← readInt data p
  let (nuS, p) ← readInt data p
  let (orientW, p) ← readIntArray data p
  let (capWW, p) ← readIntArray data p
  let (capCW, p) ← readIntArray data p
  let (tangents, p) ← readList decodeFootprintTangent data p
  let (delCuts, p) ← readList decodeDelCut data p
  let (avorCuts, p) ← readList decodeAvorCut data p
  let (arcScale, p) ← readNat data p
  let (arcRows, p) ← readList decodeArcRow data p
  let (arcFlows, p) ← readList decodeArcFlow data p
  some ({
    den, chordPrice, ancRodW, faceRodW, ancDiag, muO, nuS,
    orientW, capWW, capCW, tangents, delCuts, avorCuts,
    arcScale, arcRows, arcFlows
  }, p)

def decodeHermitianTreeFuel (data : Array Int) : Nat → Nat → Option (HermitianTree × Nat)
  | 0, _ => none
  | fuel + 1, pos => do
    let (tag, p) ← readNat data pos
    match tag with
    | 0 => some (.empty, p)
    | 1 =>
      let (lf, p1) ← decodeHermitianLeaf data p
      some (.leaf lf, p1)
    | 2 =>
      let (a, p1) ← readNat data p
      let (b, p2) ← readNat data p1
      let (cut, p3) ← readInt data p2
      let (left, p4) ← decodeHermitianTreeFuel data fuel p3
      let (right, p5) ← decodeHermitianTreeFuel data fuel p4
      some (.split a b cut left right, p5)
    | _ => none

def decodeHermitianCert (data : Array Int) (pos : Nat) : Option (HermitianCert × Nat) := do
  let (n, p) ← readNat data pos
  let (B, p) ← readNat data p
  let (K, p) ← readNat data p
  let (d, p) ← readNat data p
  let (U, p) ← readRat data p
  let (capTurn, p) ← readRat data p
  let (faces, p) ← readArray readNatTriple data p
  let (word, p) ← readNatArray data p
  let (isoIsId, p) ← readBool data p
  let (k1Faces, isoShift, isoMirror, isoMap, isoInv, p) ←
    if isoIsId then
      let idMap := Array.ofFn fun i : Fin n => i.val
      some (faces, 0, false, idMap, idMap, p)
    else do
      let (kf, p) ← readArray readNatTriple data p
      let (sh, p) ← readNat data p
      let (mir, p) ← readBool data p
      let (mp, p) ← readNatArray data p
      let (iv, p) ← readNatArray data p
      some (kf, sh, mir, mp, iv, p)
  let (tree, p) ← decodeHermitianTreeFuel data (data.size + 1) p
  some ({
    n, B, K, d, U, capTurn, faces, word, k1Faces,
    isoShift, isoMirror, isoMap, isoInv, tree
  }, p)

def decodeHermitianBundle (data : Array Int) : Option (Array HermitianCert) :=
  match readArray decodeHermitianCert data 0 with
  | none => none
  | some (certs, pos) => if pos == data.size then some certs else none

def checkHermitianBundleFromArray (ops : IvOps) (checkTermsFn : Nat → List HTerm → Bool)
    (data : Array Int) : Option Nat :=
  match decodeHermitianBundle data with
  | none => none
  | some certs =>
    if !certs.isEmpty && allArray certs (checkHermitianCert ops checkTermsFn) then some certs.size else none

def decodeHermitianPayload (p : Payload) : Option (Array HermitianCert) :=
  match p.decode with
  | none => none
  | some data => decodeHermitianBundle data

def checkHermitianPayload (ops : IvOps) (p : Payload) : Option Nat :=
  match p.decode with
  | none => none
  | some data => checkHermitianBundleFromArray ops HermitianSchurNative.checkTerms data

/-! ### Exact Term-Encoding & Guard Equivalences for Hermitian Leaves -/

private theorem encodeTerms_append {N : Nat} (a b : Terms N) :
    encodeTerms (a ++ b) = encodeTerms a ++ encodeTerms b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨q, k⟩
    simp only [List.cons_append, encodeTerms, ih]

private theorem encodeTerms_flatMap {N : Nat} {α : Type} (l : List α) (f : α → Terms N) :
    encodeTerms (l.flatMap f) = l.flatMap (fun x => encodeTerms (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, encodeTerms_append, ih]

private theorem encodeTerms_filterMap {N : Nat} {α : Type} (l : List α)
    (f : α → Option (ℚ × Atom N)) :
    encodeTerms (l.filterMap f) = l.filterMap (fun x =>
      match f x with
      | none => none
      | some (q, k) =>
        let (tag, a, b) := encodeAtom k
        some (q.num, q.den, tag, a, b)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons]
    cases f x with
    | none => exact ih
    | some qk =>
      rcases qk with ⟨q, k⟩
      simp only [encodeTerms, ih]

theorem tangentParams_eq (U : ℚ) (tg : FootprintTangent) :
    tangentParams U tg = DiskCovering.N30.Lower.Energy.HermitianObstruction.tangentParams U tg := by
  unfold tangentParams DiskCovering.N30.Lower.Energy.HermitianObstruction.tangentParams
  dsimp only
  rw [mkRat_one_one, mkRat_one_four, ratOfInt_eq, ratOfNat_eq, ratDiv_eq]
  have hinv : ∀ q : ℚ, q.inv = q⁻¹ := fun _ => rfl
  simp only [hinv]
  ext <;> ring

theorem cycleAreaTerms_eq_encode (N : Nat) (q : ℚ) (cyc : List Nat) :
    cycleAreaTerms N q cyc = encodeTerms (DiskCovering.N30.Lower.Energy.HermitianObstruction.cycleAreaTerms (N := N) q cyc) := by
  unfold cycleAreaTerms DiskCovering.N30.Lower.Energy.HermitianObstruction.cycleAreaTerms
  rw [mkRat_zero_one]
  split_ifs
  · rfl
  · rw [encodeTerms_filterMap]
    dsimp only
    congr 1; funext idx
    cases cyc[idx]? with
    | none => rfl
    | some u =>
      cases cyc[(idx + 1) % cyc.length]? with
      | none => rfl
      | some v =>
        unfold mkFin?
        by_cases hu : u < N <;> by_cases hv : v < N <;>
          simp [hu, hv, encodeAtom, mkHTerm, mkRat_one_two, div_eq_mul_inv]

theorem buildLeafTerms_eq_encode (n B K : Nat) (faces : Array TriFace) (leaf : HermitianLeaf) :
    buildLeafTerms n B K faces leaf =
      encodeTerms (DiskCovering.N30.Lower.Energy.HermitianObstruction.buildLeafTerms n B K faces leaf) := by
  unfold buildLeafTerms DiskCovering.N30.Lower.Energy.HermitianObstruction.buildLeafTerms
  dsimp only
  simp only [encodeTerms_append, ratOfNat_eq, ratOfInt_eq, ratDiv_eq, mkRat_zero_one,
    mkRat_neg_one_one, mkRat_one_two, mkRat_one_three, mkRat_one_four]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
    (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
    (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·)
    (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · -- 1. ancRods
    rw [encodeTerms_flatMap]; congr 1; funext j
    rw [encodeTerms_append]; congr 1
    · generalize ((leaf.ancRodW.getD (2 * j) 0 : ℚ) / (leaf.den : ℚ)) = w
      unfold mkFin?
      by_cases ha : j < B + n + faces.size <;> by_cases hb : B + j < B + n + faces.size <;>
        by_cases hw : w = 0 <;> simp [ha, hb, hw, encodeTerms, encodeAtom, mkHTerm]
    · generalize ((leaf.ancRodW.getD (2 * j + 1) 0 : ℚ) / (leaf.den : ℚ)) = w
      unfold mkFin?
      by_cases ha : j < B + n + faces.size <;> by_cases hb : B + (j + 1) % B < B + n + faces.size <;>
        by_cases hw : w = 0 <;> simp [ha, hb, hw, encodeTerms, encodeAtom, mkHTerm]
  · -- 2. faceRods
    rw [encodeTerms_flatMap]; congr 1; funext fi
    rw [encodeTerms_append, encodeTerms_append]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
    · generalize ((leaf.faceRodW.getD (3 * fi) 0 : ℚ) / (leaf.den : ℚ)) = wt
      have hfg : (if h : fi < faces.size then faces.getInternal fi h else (0, 0, 0)) =
          faces.getD fi (0, 0, 0) := rfl
      unfold mkFin?
      by_cases ha : B + n + fi < B + n + faces.size <;>
        by_cases hb : B + (faces.getD fi (0, 0, 0)).1 < B + n + faces.size <;>
        by_cases hw : wt = 0 <;>
        simp only [hfg, ha, hb, hw, decide_true, decide_false, beq_self_eq_true, bne_self_eq_false,
          Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
          encodeTerms, mkHTerm] <;> simp [hw, encodeTerms, encodeAtom]
    · generalize ((leaf.faceRodW.getD (3 * fi + 1) 0 : ℚ) / (leaf.den : ℚ)) = wt
      have hfg : (if h : fi < faces.size then faces.getInternal fi h else (0, 0, 0)) =
          faces.getD fi (0, 0, 0) := rfl
      unfold mkFin?
      by_cases ha : B + n + fi < B + n + faces.size <;>
        by_cases hb : B + (faces.getD fi (0, 0, 0)).2.1 < B + n + faces.size <;>
        by_cases hw : wt = 0 <;>
        simp only [hfg, ha, hb, hw, decide_true, decide_false, beq_self_eq_true, bne_self_eq_false,
          Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
          encodeTerms, mkHTerm] <;> simp [hw, encodeTerms, encodeAtom]
    · generalize ((leaf.faceRodW.getD (3 * fi + 2) 0 : ℚ) / (leaf.den : ℚ)) = wt
      have hfg : (if h : fi < faces.size then faces.getInternal fi h else (0, 0, 0)) =
          faces.getD fi (0, 0, 0) := rfl
      unfold mkFin?
      by_cases ha : B + n + fi < B + n + faces.size <;>
        by_cases hb : B + (faces.getD fi (0, 0, 0)).2.2 < B + n + faces.size <;>
        by_cases hw : wt = 0 <;>
        simp only [hfg, ha, hb, hw, decide_true, decide_false, beq_self_eq_true, bne_self_eq_false,
          Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
          encodeTerms, mkHTerm] <;> simp [hw, encodeTerms, encodeAtom]
  · -- 3. ancDiag
    rw [encodeTerms_filterMap]; congr 1; funext j; dsimp only
    generalize ((leaf.ancDiag.getD j 0 : ℚ) / (leaf.den : ℚ)) = wd
    unfold mkFin?
    by_cases ha : j < B + n + faces.size <;> by_cases hw : wd = 0 <;>
      simp [ha, hw, encodeAtom, mkHTerm]
  · -- 4. areaA
    exact cycleAreaTerms_eq_encode _ _ _
  · -- 5. areaO
    exact cycleAreaTerms_eq_encode _ _ _
  · -- 6. areaS
    exact cycleAreaTerms_eq_encode _ _ _
  · -- 7. orient
    cases hemp : leaf.orientW.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [encodeTerms_flatMap]; congr 1; funext fi
      exact cycleAreaTerms_eq_encode _ _ _
    · simp [encodeTerms]
  · -- 8. chord
    unfold leafChordTerms
    cases hcp : (leaf.chordPrice == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [encodeTerms_filterMap]; congr 1; funext j; dsimp only
      unfold mkFin?
      by_cases h1 : j < B + n + faces.size <;> by_cases h2 : (j + 1) % B < B + n + faces.size <;>
        simp [h1, h2, encodeAtom, mkHTerm, div_eq_mul_inv]
    · simp [encodeTerms]
  · -- 9. arc
    rw [encodeTerms_flatMap]; congr 1; funext r
    unfold mkFin?
    by_cases h1 : r.i < B + n + faces.size <;> by_cases h2 : r.j < B + n + faces.size <;>
      simp [h1, h2, encodeTerms, encodeAtom, mkHTerm, div_eq_mul_inv]
  · -- 10. capW
    cases hemp : leaf.capWW.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [encodeTerms_filterMap]; congr 1; funext fi; dsimp only
      generalize ((leaf.capWW.getD fi 0 : ℚ) / (leaf.den : ℚ)) = wv
      unfold mkFin?
      by_cases ha : B + n + fi < B + n + faces.size <;> by_cases hw : wv = 0 <;>
        simp [ha, hw, encodeAtom, mkHTerm]
    · simp [encodeTerms]
  · -- 11. capC
    unfold leafCapCTerms
    cases hemp : leaf.capCW.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [encodeTerms_filterMap]; congr 1; funext vi; dsimp only
      generalize ((leaf.capCW.getD vi 0 : ℚ) / (leaf.den : ℚ)) = wv
      unfold mkFin?
      by_cases ha : B + vi < B + n + faces.size <;> by_cases hw : wv = 0 <;>
        simp [ha, hw, encodeAtom, mkHTerm]
    · simp [encodeTerms]
  · -- 12. tangents
    unfold leafTangentTerms
    rw [encodeTerms_flatMap]; congr 1; funext tg; dsimp only
    cases hw : (tg.weight == (0 : Int))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [encodeTerms_append]; congr 1
      · unfold mkFin?
        by_cases h1 : tg.node < B + n + faces.size <;> simp [h1, encodeTerms, encodeAtom, mkHTerm]
      · unfold mkFin?
        by_cases h1 : (tg.owner + B - 1) % B < B + n + faces.size <;>
          by_cases h2 : tg.owner < B + n + faces.size <;>
          simp [h1, h2, encodeTerms, encodeAtom, mkHTerm]
    · simp [encodeTerms]
  · -- 13. delCuts
    unfold leafDelTerms
    rw [encodeTerms_flatMap]; congr 1; funext dc; dsimp only
    cases hw : (dc.weight == (0 : Int))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [encodeTerms_append, encodeTerms_append, encodeTerms_append]
      have h3q : ((dc.weight : ℚ) / (leaf.den : ℚ)) * (1 / 3) = ((dc.weight : ℚ) / (leaf.den : ℚ)) / 3 := by ring
      have hfg : (if h : dc.faceIdx < faces.size then faces.getInternal dc.faceIdx h else (0, 0, 0)) =
          faces.getD dc.faceIdx (0, 0, 0) := rfl
      simp only [h3q, hfg]
      refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_
      · unfold mkFin?
        by_cases h1 : B + n + dc.faceIdx < B + n + faces.size <;>
          by_cases h2 : B + (faces.getD dc.faceIdx (0, 0, 0)).1 < B + n + faces.size <;>
          simp only [h1, h2, decide_true, decide_false, Bool.and_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, encodeTerms, encodeAtom, mkHTerm]
      · unfold mkFin?
        by_cases h1 : B + n + dc.faceIdx < B + n + faces.size <;>
          by_cases h2 : B + (faces.getD dc.faceIdx (0, 0, 0)).2.1 < B + n + faces.size <;>
          simp only [h1, h2, decide_true, decide_false, Bool.and_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, encodeTerms, encodeAtom, mkHTerm]
      · unfold mkFin?
        by_cases h1 : B + n + dc.faceIdx < B + n + faces.size <;>
          by_cases h2 : B + (faces.getD dc.faceIdx (0, 0, 0)).2.2 < B + n + faces.size <;>
          simp only [h1, h2, decide_true, decide_false, Bool.and_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, encodeTerms, encodeAtom, mkHTerm]
      · unfold mkFin?
        by_cases h1 : B + n + dc.faceIdx < B + n + faces.size <;>
          by_cases h2 : B + dc.center < B + n + faces.size <;>
          simp only [h1, h2, decide_true, decide_false, Bool.and_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, encodeTerms, encodeAtom, mkHTerm]
    · simp [encodeTerms]
  · -- 14. avorCuts
    unfold leafAvorTerms
    rw [encodeTerms_flatMap]; congr 1; funext ac; dsimp only
    cases hw : (ac.weight == (0 : Int))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [encodeTerms_append, encodeTerms_append]
      have h2q : ((ac.weight : ℚ) / (leaf.den : ℚ)) * (1 / 2) = ((ac.weight : ℚ) / (leaf.den : ℚ)) / 2 := by ring
      rw [h2q]
      refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
      · unfold mkFin?
        by_cases h1 : ac.anchor < B + n + faces.size <;>
          by_cases h2 : B + ac.anchor < B + n + faces.size <;>
          simp [h1, h2, encodeTerms, encodeAtom, mkHTerm]
      · unfold mkFin?
        by_cases h1 : ac.anchor < B + n + faces.size <;>
          by_cases h2 : B + (ac.anchor + 1) % B < B + n + faces.size <;>
          simp [h1, h2, encodeTerms, encodeAtom, mkHTerm]
      · unfold mkFin?
        by_cases h1 : ac.anchor < B + n + faces.size <;>
          by_cases h2 : B + ac.center < B + n + faces.size <;>
          simp [h1, h2, encodeTerms, encodeAtom, mkHTerm]
    · simp [encodeTerms]

theorem checkLeafGuard_eq (n B : Nat) (U : ℚ) (faces : Array TriFace)
    (rods : List (Nat × Nat)) (leaf : HermitianLeaf) :
    checkLeafGuard n B U faces rods leaf =
      DiskCovering.N30.Lower.Energy.HermitianObstruction.checkLeafGuard n B U faces rods leaf := by
  unfold checkLeafGuard DiskCovering.N30.Lower.Energy.HermitianObstruction.checkLeafGuard
  simp only [allIdx_eq_range_all, allArray_eq_toList_all, mkRat_zero_one, ratOfNat_eq,
    tangentParams_eq]

/-! ### Complete Kernel Soundness of Native Hermitian Obstruction Checker -/

noncomputable section

theorem targetLowerQ_sound (ops : IvOps) (hops : ops.Sound)
    {B : Nat} {capTurn chordPrice target : ℚ}
    (hchk : targetLowerQ ops B capTurn chordPrice = some target)
    (g : Fin B → ℝ) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ 2 * Real.pi * (capTurn : ℝ))
    (hsum : ∑ j, g j = 2 * Real.pi) :
    (target : ℝ) ≤
      (1 / 2) * ∑ j, (Real.sin (g j) + (chordPrice : ℝ) * (1 - Real.cos (g j))) := by
  unfold targetLowerQ at hchk
  rw [mkRat_zero_one] at hchk
  split_ifs at hchk with hcp0 hcpPos
  · have hcp : chordPrice = 0 := beq_iff_eq.mp hcp0
    subst hcp
    unfold areaLowerQ at hchk
    rw [mkRat_zero_one, mkRat_one_two, mkRat_one_one] at hchk
    dsimp only at hchk
    split_ifs at hchk with hcap hrem
    · simp only [Option.some.injEq] at hchk
      subst hchk
      set k : Nat := capTurn.den / capTurn.num.toNat
      have hcap' : 0 < capTurn ∧ capTurn < 1 / 2 := by simpa [Bool.and_eq_true] using hcap
      have hrem' : 0 ≤ 1 - (k : ℚ) * capTurn ∧ 1 - (k : ℚ) * capTurn ≤ capTurn := by
        simpa [Bool.and_eq_true, ratOfNat_eq] using hrem
      have hc0 : 0 ≤ 2 * Real.pi * (capTurn : ℝ) := by
        have : (0 : ℝ) < (capTurn : ℝ) := by exact_mod_cast hcap'.1
        positivity
      have hcPi : 2 * Real.pi * (capTurn : ℝ) ≤ Real.pi := by
        have hlt : (capTurn : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hcap'.2
        norm_num at hlt; nlinarith [Real.pi_pos]
      have hl : (k : ℝ) * (2 * Real.pi * (capTurn : ℝ)) ≤ 2 * Real.pi := by
        have h1 : (0 : ℝ) ≤ ((1 - (k : ℚ) * capTurn : ℚ) : ℝ) := Rat.cast_nonneg.mpr hrem'.1
        push_cast at h1; nlinarith [Real.pi_pos]
      have hu : 2 * Real.pi ≤ ((k + 1 : Nat) : ℝ) * (2 * Real.pi * (capTurn : ℝ)) := by
        have h1 : ((1 - (k : ℚ) * capTurn : ℚ) : ℝ) ≤ (capTurn : ℝ) := Rat.cast_le.mpr hrem'.2
        push_cast at h1 ⊢; nlinarith [Real.pi_pos]
      have hconc := sineArea_lower_two_pi_concave g k hc0 hcPi hg hsum hl hu
      have hsCap := (hops.sin_contains
        (hops.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains capTurn))).1
      have hsRem := (hops.sin_contains
        (hops.mul_contains FixedIv.twoPi_contains
          (FixedIv.ofRat_contains (1 - ratOfNat k * capTurn)))).1
      have harg : 2 * Real.pi * ((1 - ratOfNat k * capTurn : ℚ) : ℝ) =
          2 * Real.pi - (k : ℝ) * (2 * Real.pi * (capTurn : ℝ)) := by
        rw [ratOfNat_eq]; push_cast; ring
      rw [harg] at hsRem
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have htarget : (((ratOfNat k * fixedLoQ (ops.sin (ops.mul FixedIv.twoPi (FixedIv.ofRat capTurn))) +
          fixedLoQ (ops.sin (ops.mul FixedIv.twoPi (FixedIv.ofRat (1 - ratOfNat k * capTurn))))) * (1 / 2) : ℚ) : ℝ) ≤
          ((k : ℝ) * Real.sin (2 * Real.pi * (capTurn : ℝ)) +
            Real.sin (2 * Real.pi - (k : ℝ) * (2 * Real.pi * (capTurn : ℝ)))) / 2 := by
        rw [fixedLoQ_eq, fixedLoQ_eq, ratOfNat_eq]; push_cast
        rw [ratOfNat_eq] at hsRem
        have hkm := mul_le_mul_of_nonneg_left hsCap hk0
        linarith
      simpa only [Rat.cast_zero, zero_mul, add_zero] using htarget.trans hconc
  · unfold convexWindingLowerQ at hchk
    rw [mkRat_zero_one, mkRat_one_four, mkRat_one_two, mkRat_one_one] at hchk
    dsimp only at hchk
    split_ifs at hchk with hdom hcurv
    · simp only [Option.some.injEq] at hchk
      subst hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom hcurv
      rcases hdom with ⟨⟨⟨hB3, hBcap⟩, hcapQ⟩, hcp⟩
      have hBpos : 0 < B := by omega
      have hc0 : (0 : ℝ) < (chordPrice : ℝ) := by exact_mod_cast hcp
      have hcap0 : 0 < 2 * Real.pi * (capTurn : ℝ) := by
        have h1 : (0 : ℚ) < mkRat 1 B := by rw [Rat.mkRat_eq_div]; positivity
        have h2 : (0 : ℝ) < (capTurn : ℝ) := by exact_mod_cast (h1.trans_le hBcap)
        positivity
      have hcapPi : 2 * Real.pi * (capTurn : ℝ) < Real.pi / 2 := by
        have hlt : (capTurn : ℝ) < ((1 / 4 : ℚ) : ℝ) := Rat.cast_lt.mpr hcapQ
        norm_num at hlt; nlinarith [Real.pi_pos]
      have hcCap := hops.cos_contains
        (hops.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains capTurn))
      have hsCap := hops.sin_contains
        (hops.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains capTurn))
      have hcurvR : Real.sin (2 * Real.pi * (capTurn : ℝ)) ≤
          (chordPrice : ℝ) * Real.cos (2 * Real.pi * (capTurn : ℝ)) := by
        have hle : (fixedHiQ (ops.sin (ops.mul FixedIv.twoPi (FixedIv.ofRat capTurn))) : ℝ) ≤
            (chordPrice : ℝ) * (fixedLoQ (ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat capTurn))) : ℝ) := by
          exact_mod_cast hcurv.2
        rw [fixedHiQ_eq, fixedLoQ_eq] at hle; push_cast at hle
        nlinarith [hsCap.2, hcCap.1]
      have hj := convex_winding_jensen hBpos g hc0 hcap0 hcapPi hcurvR hg hsum
      have havg : FixedIv.Contains (ops.mul FixedIv.twoPi (FixedIv.ofFrac 1 (Int.ofNat B))) (2 * Real.pi / (B : ℝ)) := by
        have h1 := FixedIv.ofFrac_contains (num := (1 : Int)) (den := (B : Int))
          (show (B : Int) ≠ 0 by exact_mod_cast hBpos.ne')
        push_cast at h1
        simpa [div_eq_mul_inv] using hops.mul_contains FixedIv.twoPi_contains h1
      have hsAvg := (hops.sin_contains havg).1
      have hcAvg := (hops.cos_contains havg).2
      have hBnn : (0 : ℝ) ≤ (B : ℝ) / 2 := by positivity
      have hlb : ((ratOfNat B * (1 / 2) *
          (fixedLoQ (ops.sin (ops.mul FixedIv.twoPi (FixedIv.ofFrac 1 (Int.ofNat B)))) +
           chordPrice * (1 - fixedHiQ (ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofFrac 1 (Int.ofNat B)))))) : ℚ) : ℝ) ≤
          ((B : ℝ) / 2) * (Real.sin (2 * Real.pi / (B : ℝ)) +
            (chordPrice : ℝ) * (1 - Real.cos (2 * Real.pi / (B : ℝ)))) := by
        rw [ratOfNat_eq, fixedLoQ_eq, fixedHiQ_eq]; push_cast
        have hinner : ((ops.sin (ops.mul FixedIv.twoPi (FixedIv.ofFrac 1 (Int.ofNat B)))).lo : ℝ) / (S : ℝ) +
            (chordPrice : ℝ) * (1 - ((ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofFrac 1 (Int.ofNat B)))).hi : ℝ) / (S : ℝ)) ≤
            Real.sin (2 * Real.pi / (B : ℝ)) + (chordPrice : ℝ) * (1 - Real.cos (2 * Real.pi / (B : ℝ))) := by
          nlinarith [hsAvg, hcAvg]
        have hm := mul_le_mul_of_nonneg_left hinner hBnn
        linarith
      exact hlb.trans hj

theorem chordCapInt_sound (ops : IvOps) (hops : ops.Sound) {U : ℚ} {m : Nat} {bnd : Int}
    (hcap : chordCapInt ops U m = some bnd) {p q : Point}
    (hp : sqNorm p = 1) (hq : sqNorm q = 1)
    (hchord : length (vsub q p) ≤ (m : ℝ) * (U : ℝ)) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn p q| ≤
      (bnd : ℝ) / (2 * Real.pi * (angleScale : ℝ)) := by
  unfold chordCapInt at hcap
  cases has : ops.asin (FixedIv.ofRat (ratOfNat m * U * mkRat 1 2)) with
  | none => simp [has] at hcap
  | some iv =>
    simp only [has, Option.some.injEq] at hcap
    subst hcap
    have hcont := hops.asin_contains (FixedIv.ofRat_contains (ratOfNat m * U * mkRat 1 2)) has
    have hsin_eq : 2 * Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p q / 2) =
        length (vsub q p) := by
      have ha := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p q
      have hsin_nn : 0 ≤ Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p q / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ha.1]) (by linarith [ha.2, Real.pi_pos])
      have hlp : length p = 1 := by simp [length, hp]
      have hlq : length q = 1 := by simp [length, hq]
      have hgram := DiskCovering.Geometry.Basic.VectorAngle.gram p q
      have hdist := sqDist_eq q p
      have hcos_half : Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle p q) =
          1 - 2 * Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p q / 2) ^ 2 := by
        have h := Real.cos_two_mul (DiskCovering.Geometry.Basic.VectorAngle.angle p q / 2)
        have h2 : 2 * (DiskCovering.Geometry.Basic.VectorAngle.angle p q / 2) =
            DiskCovering.Geometry.Basic.VectorAngle.angle p q := by ring
        rw [h2] at h
        nlinarith [Real.sin_sq_add_cos_sq (DiskCovering.Geometry.Basic.VectorAngle.angle p q / 2)]
      have hsq : (2 * Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p q / 2)) ^ 2 =
          length (vsub q p) ^ 2 := by
        rw [length_sq]
        have hdot_sym : dot q p = dot p q := by dsimp [dot]; ring
        change _ = sqDist q p
        rw [hdist, hp, hq, hdot_sym, hgram, hlp, hlq, hcos_half]; ring
      have hnn1 : 0 ≤ 2 * Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p q / 2) := by linarith
      have hnn2 : 0 ≤ length (vsub q p) := length_nonneg _
      nlinarith
    have ha := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc p q
    have hsin_le : Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle p q / 2) ≤
        ((ratOfNat m * U * mkRat 1 2 : ℚ) : ℝ) := by
      rw [ratOfNat_eq, mkRat_one_two]; push_cast; linarith
    have harcsin := Real.arcsin_le_arcsin hsin_le
    rw [Real.arcsin_sin (by linarith [ha.1, Real.pi_pos]) (by linarith [ha.2])] at harcsin
    have hhi : Real.arcsin ((ratOfNat m * U * mkRat 1 2 : ℚ) : ℝ) ≤ (iv.hi : ℝ) / (S : ℝ) := hcont.2
    have hangle_le : DiskCovering.Geometry.Basic.VectorAngle.angle p q ≤
        2 * ((iv.hi : ℝ) / (S : ℝ)) := by linarith
    have hcdiv := FixedIv.real_le_cdivPos (2 * iv.hi * angleScale) S S_pos
    have hmul_eq : ((2 * iv.hi * angleScale : Int) : ℝ) / (S : ℝ) =
        2 * ((iv.hi : ℝ) / (S : ℝ)) * (angleScale : ℝ) := by push_cast; ring
    have haScale : (0 : ℝ) < (angleScale : ℝ) := by norm_num [angleScale]
    have hangle_bnd : DiskCovering.Geometry.Basic.VectorAngle.angle p q ≤
        (cdivPos (2 * iv.hi * angleScale) S : ℝ) / (angleScale : ℝ) := by
      rw [le_div_iff₀ haScale]
      have h1 := mul_le_mul_of_nonneg_right hangle_le haScale.le
      linarith [hcdiv, hmul_eq]
    have hturn : |DiskCovering.Geometry.Basic.SignedAngle.turn p q| =
        DiskCovering.Geometry.Basic.VectorAngle.angle p q / (2 * Real.pi) :=
      DiskCovering.Geometry.Basic.SignedAngle.abs_turn p q
    rw [hturn]
    have hdiv := div_le_div_of_nonneg_right hangle_bnd (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
    have hrew : (cdivPos (2 * iv.hi * angleScale) S : ℝ) / (angleScale : ℝ) / (2 * Real.pi) =
        (cdivPos (2 * iv.hi * angleScale) S : ℝ) / (2 * Real.pi * (angleScale : ℝ)) := by ring
    linarith

private theorem anchor_sqNorm {cert : HermitianCert} (R : HermitianRealization cert)
    (j : Fin cert.B) (hj : j.val < cert.B + cert.n + cert.faces.size) :
    sqNorm (R.z ⟨j.val, hj⟩) = 1 := by
  have hp := R.anchor_polar j
  have heq : (⟨j.val, hj⟩ : Fin (cert.B + cert.n + cert.faces.size)) = ⟨j.val, by omega⟩ := rfl
  rw [heq, hp]
  unfold sqNorm
  have := Real.cos_sq_add_sin_sq (R.phase + prefixSum R.g j.val)
  linarith

private theorem turn_polar_step {a b : ℝ} (hab0 : 0 ≤ b - a) (habPi : b - a < Real.pi) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (Real.cos a, Real.sin a) (Real.cos b, Real.sin b) =
      (b - a) / (2 * Real.pi) := by
  have hp1 : sqNorm (Real.cos a, Real.sin a) = 1 := by
    unfold sqNorm; linarith [Real.sin_sq_add_cos_sq a]
  have hp2 : sqNorm (Real.cos b, Real.sin b) = 1 := by
    unfold sqNorm; linarith [Real.sin_sq_add_cos_sq b]
  have hl1 : length (Real.cos a, Real.sin a) = 1 := by simp [length, hp1]
  have hl2 : length (Real.cos b, Real.sin b) = 1 := by simp [length, hp2]
  have hcos : dot (Real.cos a, Real.sin a) (Real.cos b, Real.sin b) = Real.cos (b - a) := by
    unfold dot; rw [Real.cos_sub]; ring
  have hsin : cross (Real.cos a, Real.sin a) (Real.cos b, Real.sin b) = Real.sin (b - a) := by
    unfold cross; rw [Real.sin_sub]; ring
  have hsin_nn : 0 ≤ Real.sin (b - a) := Real.sin_nonneg_of_nonneg_of_le_pi hab0 habPi.le
  have hang : DiskCovering.Geometry.Basic.VectorAngle.angle (Real.cos a, Real.sin a)
      (Real.cos b, Real.sin b) = b - a := by
    unfold DiskCovering.Geometry.Basic.VectorAngle.angle
    rw [hcos, hl1, hl2, mul_one, div_one, Real.arccos_cos hab0 habPi.le]
  unfold DiskCovering.Geometry.Basic.SignedAngle.turn DiskCovering.Geometry.Basic.SignedAngle.value
  simp only [hsin, hang, hsin_nn, ↓reduceIte]

private theorem unitRods_bound {cert : HermitianCert} (R : HermitianRealization cert)
    (_hB : 0 < cert.B) (hBn : cert.B < cert.n)
    (hfaces : ∀ f ∈ cert.faces.toList, f.1 < cert.n ∧ f.2.1 < cert.n ∧ f.2.2 < cert.n) :
    ∀ e ∈ unitRods cert.n cert.B cert.faces,
      ∀ (hu : e.1 < cert.B + cert.n + cert.faces.size) (hv : e.2 < cert.B + cert.n + cert.faces.size),
        length (vsub (R.z ⟨e.1, hu⟩) (R.z ⟨e.2, hv⟩)) ≤ R.r := by
  have hsq_le : ∀ (p q : Point), sqDist p q ≤ R.r ^ 2 → length (vsub p q) ≤ R.r := fun p q hsq => by
    have hl : length (vsub p q) ^ 2 = sqDist p q := by rw [length_sq]; rfl
    nlinarith [length_nonneg (vsub p q), R.r_pos]
  intro e he hu hv
  unfold unitRods at he
  rcases List.mem_append.mp he with hanc | hfac
  · rcases List.mem_flatMap.mp hanc with ⟨j, hj, hmem⟩
    have hjB : j < cert.B := List.mem_range.mp hj
    rcases List.mem_cons.mp hmem with rfl | hmem2
    · exact hsq_le _ _ (R.anchor_rod_le ⟨j, hjB⟩ hv)
    · rcases List.mem_singleton.mp hmem2 with rfl
      have heq := R.anchor_rod_eq ⟨j, hjB⟩ (by dsimp; omega) hv
      exact hsq_le _ _ (heq ▸ R.anchor_rod_le ⟨j, hjB⟩ (by dsimp; omega))
  · rcases List.mem_flatMap.mp hfac with ⟨fi, hfi, hmem⟩
    have hfiF : fi < cert.faces.size := List.mem_range.mp hfi
    have hfget : cert.faces.getD fi (0, 0, 0) = cert.faces[fi] := by simp [Array.getD, hfiF]
    have hvb := hfaces _ (Array.getElem_mem_toList hfiF)
    rw [hfget] at hmem
    rcases htri : cert.faces[fi] with ⟨u, v, w⟩
    rw [htri] at hmem hvb
    dsimp only at hmem hvb
    have hfeq := R.face_rod_eq ⟨fi, hfiF⟩
    have hfle := R.face_rod_le ⟨fi, hfiF⟩
    simp only [Fin.getElem_fin, htri] at hfeq hfle
    rcases List.mem_cons.mp hmem with rfl | hmem2
    · exact hsq_le _ _ (hfle hv)
    · rcases List.mem_cons.mp hmem2 with rfl | hmem3
      · have heq := (hfeq (by omega) hv (by omega)).1
        exact hsq_le _ _ (heq ▸ hfle (by omega))
      · rcases List.mem_singleton.mp hmem3 with rfl
        have heq := (hfeq (by omega) (by omega) hv).2
        exact hsq_le _ _ (heq ▸ hfle (by omega))

theorem baseDBMEdges_sound (ops : IvOps) (hops : ops.Sound)
    {cert : HermitianCert} (R : HermitianRealization cert)
    (hB : 0 < cert.B) (hBn : cert.B < cert.n)
    (hUpos : 0 < (cert.U : ℝ)) (hUhalf : (cert.U : ℝ) < 1 / 2)
    (hfaces : ∀ f ∈ cert.faces.toList, f.1 < cert.n ∧ f.2.1 < cert.n ∧ f.2.2 < cert.n)
    {capRadInt : Int} (hcapRad : 2 * Real.arcsin (cert.U : ℝ) * (angleScale : ℝ) ≤ (capRadInt : ℝ)) :
    ∀ e ∈ baseDBMEdges ops (cert.B + cert.n + cert.faces.size) cert.B cert.U capRadInt
        (unitRods cert.n cert.B cert.faces),
      scaledAngle R e.target - scaledAngle R e.source ≤ (e.weight : ℝ) := by
  have haScale : (0 : ℝ) < (angleScale : ℝ) := by norm_num [angleScale]
  have hgapCap : ∀ j : Fin cert.B, (angleScale : ℝ) * R.g j ≤ (capRadInt : ℝ) := fun j => by
    have h1 := R.gap_le_arcsin j
    have h2 : Real.arcsin R.r ≤ Real.arcsin (cert.U : ℝ) := Real.arcsin_le_arcsin R.r_le_U
    have h3 : R.g j * (angleScale : ℝ) ≤ 2 * Real.arcsin (cert.U : ℝ) * (angleScale : ℝ) := by nlinarith
    linarith
  have hgapPi : ∀ j : Fin cert.B, R.g j < Real.pi := fun j => by
    have h1 := R.gap_le_arcsin j
    have h2 : Real.arcsin R.r ≤ Real.arcsin (1 / 2 : ℝ) :=
      Real.arcsin_le_arcsin (R.r_le_U.trans hUhalf.le)
    have hhalf : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [hhalf] at h2
    linarith [Real.pi_pos]
  intro e he
  unfold baseDBMEdges at he
  rcases List.mem_append.mp he with h12 | hpath
  · rcases List.mem_append.mp h12 with hadj | hwrap
    · rcases List.mem_flatMap.mp hadj with ⟨j, hj, hm⟩
      have hjB : j < cert.B - 1 := List.mem_range.mp hj
      have hjLt : j < cert.B := by omega
      have hstep := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g ⟨j, hjLt⟩
      rcases List.mem_cons.mp hm with rfl | hm2
      · unfold scaledAngle liftedAngle; rw [← mul_sub, hstep]; exact hgapCap ⟨j, hjLt⟩
      · rcases List.mem_singleton.mp hm2 with rfl
        unfold scaledAngle liftedAngle
        rw [← mul_sub, show prefixSum R.g j - prefixSum R.g (j + 1) = -R.g ⟨j, hjLt⟩ by linarith]
        have hnn := R.gap_nonneg ⟨j, hjLt⟩
        push_cast; nlinarith
    · simp only [hB, ↓reduceIte] at hwrap
      have hlast : cert.B - 1 < cert.B := by omega
      have hstep := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g ⟨cert.B - 1, hlast⟩
      have hB_eq : (cert.B - 1) + 1 = cert.B := by omega
      rw [hB_eq, DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_all, R.gap_sum] at hstep
      rcases List.mem_cons.mp hwrap with rfl | hm2
      · unfold scaledAngle liftedAngle
        simp only [DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_zero, mul_zero,
          zero_sub, Int.cast_sub]
        have hg := hgapCap ⟨cert.B - 1, hlast⟩
        have htl := tauLo_le
        nlinarith
      · rcases List.mem_singleton.mp hm2 with rfl
        unfold scaledAngle liftedAngle
        simp only [DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_zero, mul_zero, sub_zero]
        have hbd := (liftedAngle_bounds R (cert.B - 1)).2
        have hth := le_tauHi
        unfold liftedAngle at hbd
        nlinarith
  · unfold anchorPathEdges at hpath
    rcases List.mem_flatMap.mp hpath with ⟨j, hj, hkmem⟩
    have hjB : j < cert.B := List.mem_range.mp hj
    rcases List.mem_flatMap.mp hkmem with ⟨k, hk, hrest⟩
    have hkB : k < cert.B := List.mem_range.mp hk
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte] at hrest
      set m := (computeHopDists (cert.B + cert.n + cert.faces.size) j 8
        (unitRods cert.n cert.B cert.faces)).getD k 99
      by_cases hm : (decide (1 ≤ m) && decide (m ≤ 8)) = true
      · simp only [hm, ↓reduceIte] at hrest
        have hm' : 1 ≤ m ∧ m ≤ 8 := by simpa [Bool.and_eq_true] using hm
        cases hcap : chordCapInt ops cert.U m with
        | none => simp [hcap] at hrest
        | some bnd =>
          simp only [hcap] at hrest
          have hdist_r := computeHopDists_sound R.z R.r_pos.le
            (unitRods cert.n cert.B cert.faces) (unitRods_bound R hB hBn hfaces)
            ⟨j, by omega⟩ 8 (by decide) ⟨k, by omega⟩ hm'.2
          have hchord : length (vsub (R.z ⟨k, by omega⟩) (R.z ⟨j, by omega⟩)) ≤ (m : ℝ) * (cert.U : ℝ) :=
            hdist_r.trans (mul_le_mul_of_nonneg_left R.r_le_U (Nat.cast_nonneg m))
          have hturn := chordCapInt_sound ops hops hcap
            (anchor_sqNorm R ⟨j, hjB⟩ (by omega)) (anchor_sqNorm R ⟨k, hkB⟩ (by omega)) hchord
          have h2piA : 0 < 2 * Real.pi * (angleScale : ℝ) := by positivity
          have hcapTurnLe : (capRadInt : ℝ) / (2 * Real.pi * (angleScale : ℝ)) ≥ 0 := by
            have h1 : 0 ≤ Real.arcsin (cert.U : ℝ) := by
              simpa [Real.arcsin_zero] using Real.arcsin_le_arcsin hUpos.le
            exact div_nonneg (by nlinarith) h2piA.le
          rcases List.mem_append.mp hrest with hfwd | hbwd
          · by_cases hsmall : ((k - j : Nat) : Int) * capRadInt + bnd < tauLo
            · simp only [show (Int.ofNat (k - j) * capRadInt + bnd < tauLo) from hsmall,
                ↓reduceIte, List.mem_singleton] at hfwd
              subst hfwd
              let pts : Nat → Point := fun t =>
                if ht : t < cert.B then R.z ⟨t, by omega⟩ else (1, 0)
              have hstep_turn : ∀ (t : Nat) (ht : t < k - j),
                  DiskCovering.Geometry.Basic.SignedAngle.turn (pts (j + t)) (pts (j + t + 1)) =
                    R.g ⟨j + t, by omega⟩ / (2 * Real.pi) := by
                intro t ht
                have h1 : j + t < cert.B := by omega
                have h2 : j + t + 1 < cert.B := by omega
                simp only [pts, h1, h2, ↓reduceDIte, R.anchor_polar ⟨j + t, h1⟩, R.anchor_polar ⟨j + t + 1, h2⟩]
                have hst := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g ⟨j + t, h1⟩
                have hd : (R.phase + prefixSum R.g (j + t + 1)) - (R.phase + prefixSum R.g (j + t)) =
                    R.g ⟨j + t, h1⟩ := by linarith
                rw [turn_polar_step (by linarith [R.gap_nonneg ⟨j + t, h1⟩]) (by linarith [hgapPi ⟨j + t, h1⟩]), hd]
              have hpts_pos : ∀ t, t ≤ k - j → 0 < length (pts (j + t)) := by
                intro t ht
                have hlt : j + t < cert.B := by omega
                have hsq := anchor_sqNorm R ⟨j + t, hlt⟩ (by omega)
                simp only [pts, hlt, ↓reduceDIte, length, hsq, Real.sqrt_one, zero_lt_one]
              have hbound_step : ∀ t, t < k - j →
                  |DiskCovering.Geometry.Basic.SignedAngle.turn (pts (j + t)) (pts (j + (t + 1)))| ≤
                    (capRadInt : ℝ) / (2 * Real.pi * (angleScale : ℝ)) := by
                intro t ht
                rw [show j + (t + 1) = j + t + 1 by omega, hstep_turn t ht,
                  abs_of_nonneg (div_nonneg (R.gap_nonneg _) (by positivity))]
                have hg := hgapCap ⟨j + t, by omega⟩
                rw [div_le_div_iff₀ (by positivity) h2piA]
                nlinarith [Real.pi_pos]
              have hsum_lt : ((k - j : Nat) : ℝ) * ((capRadInt : ℝ) / (2 * Real.pi * (angleScale : ℝ))) +
                  (bnd : ℝ) / (2 * Real.pi * (angleScale : ℝ)) < 1 := by
                have hltR : (((k - j : Nat) : ℝ) * (capRadInt : ℝ) + (bnd : ℝ)) < (tauLo : ℝ) := by
                  exact_mod_cast hsmall
                have htl := tauLo_le
                rw [← mul_div_assoc, ← add_div, div_lt_one h2piA]
                linarith
              have hturn_jk : |DiskCovering.Geometry.Basic.SignedAngle.turn (pts (j + 0)) (pts (j + (k - j)))| ≤
                  (bnd : ℝ) / (2 * Real.pi * (angleScale : ℝ)) := by
                have hjk_eq : j + (k - j) = k := by omega
                simp only [add_zero, pts, hjB, hjk_eq, hkB, ↓reduceDIte]
                exact hturn
              have hlift := prefix_eq_turn_of_edge_bound hpts_pos hbound_step hturn_jk hsum_lt
              have hsum_eq : DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» (fun t => pts (j + t)) (k - j) =
                  (liftedAngle R k - liftedAngle R j) / (2 * Real.pi) := by
                unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix»
                have hstep' : ∀ t ∈ Finset.range (k - j),
                    DiskCovering.Geometry.Basic.SignedAngle.turn (pts (j + t)) (pts (j + (t + 1))) =
                      (prefixSum R.g (j + t + 1) - prefixSum R.g (j + t)) / (2 * Real.pi) := by
                  intro t ht
                  have htlt : t < k - j := Finset.mem_range.mp ht
                  rw [show j + (t + 1) = j + t + 1 by omega, hstep_turn t htlt]
                  have hst := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g ⟨j + t, by omega⟩
                  congr 1; linarith
                rw [Finset.sum_congr rfl hstep', ← Finset.sum_div]
                have htel : ∀ d : Nat, (∑ t ∈ Finset.range d, (prefixSum R.g (j + t + 1) - prefixSum R.g (j + t))) =
                    prefixSum R.g (j + d) - prefixSum R.g j := by
                  intro d; induction d with
                  | zero => simp
                  | succ d ih =>
                    rw [Finset.sum_range_succ, ih, show j + d + 1 = j + (d + 1) by omega]; ring
                rw [htel (k - j), show j + (k - j) = k by omega]; rfl
              have hturn_eq : DiskCovering.Geometry.Basic.SignedAngle.turn (pts (j + 0)) (pts (j + (k - j))) =
                  DiskCovering.Geometry.Basic.SignedAngle.turn (R.z ⟨j, by omega⟩) (R.z ⟨k, by omega⟩) := by
                simp only [add_zero, show j + (k - j) = k by omega, pts, hjB, hkB, ↓reduceDIte]
              rw [hsum_eq, hturn_eq] at hlift
              have habs_le := (abs_le.mp (hlift ▸ hturn)).2
              unfold scaledAngle
              have h1 := mul_le_mul_of_nonneg_right habs_le h2piA.le
              have h2 : (liftedAngle R k - liftedAngle R j) / (2 * Real.pi) * (2 * Real.pi * (angleScale : ℝ)) =
                  (angleScale : ℝ) * liftedAngle R k - (angleScale : ℝ) * liftedAngle R j := by
                field_simp [Real.pi_ne_zero]
              have h3 : (bnd : ℝ) / (2 * Real.pi * (angleScale : ℝ)) * (2 * Real.pi * (angleScale : ℝ)) =
                  (bnd : ℝ) := by field_simp [h2piA.ne']
              linarith
            · split_ifs at hfwd with hcond
              · exact absurd hcond hsmall
              · simp at hfwd
          · by_cases hsmall : ((cert.B - (k - j) : Nat) : Int) * capRadInt + bnd < tauLo
            · simp only [show (Int.ofNat (cert.B - (k - j)) * capRadInt + bnd < tauLo) from hsmall,
                ↓reduceIte, List.mem_singleton] at hbwd
              subst hbwd
              let pts : Nat → Point := fun t =>
                R.z ⟨(k + t) % cert.B, Nat.lt_of_lt_of_le (Nat.mod_lt _ hB) (by omega)⟩
              have hpts_pos : ∀ t, t ≤ cert.B - (k - j) → 0 < length (pts t) := by
                intro t _
                have hsq := anchor_sqNorm R ⟨(k + t) % cert.B, Nat.mod_lt _ hB⟩ (by omega)
                dsimp [pts]; simp [length, hsq]
              have hstep_turn : ∀ t, t < cert.B - (k - j) →
                  DiskCovering.Geometry.Basic.SignedAngle.turn (pts t) (pts (t + 1)) =
                    R.g ⟨(k + t) % cert.B, Nat.mod_lt _ hB⟩ / (2 * Real.pi) := by
                intro t _
                set idx : Fin cert.B := ⟨(k + t) % cert.B, Nat.mod_lt _ hB⟩
                have hpts1 : pts t = R.z ⟨idx.val, by omega⟩ := rfl
                rw [hpts1, R.anchor_polar idx]
                by_cases hwrap_idx : idx.val + 1 < cert.B
                · have hmod_nxt : (k + (t + 1)) % cert.B = idx.val + 1 := by
                    dsimp [idx]
                    rw [show k + (t + 1) = (k + t) + 1 by omega, Nat.add_mod,
                      show 1 % cert.B = 1 from Nat.mod_eq_of_lt (by omega)]
                    exact Nat.mod_eq_of_lt hwrap_idx
                  have hpts2 : pts (t + 1) = R.z ⟨idx.val + 1, by omega⟩ := by
                    dsimp [pts]; congr 1; exact Fin.ext hmod_nxt
                  rw [hpts2, R.anchor_polar ⟨idx.val + 1, hwrap_idx⟩]
                  have hst := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g idx
                  have hd : (R.phase + prefixSum R.g (idx.val + 1)) - (R.phase + prefixSum R.g idx.val) =
                      R.g idx := by linarith
                  rw [turn_polar_step (by linarith [R.gap_nonneg idx]) (by linarith [hgapPi idx]), hd]
                · have hidx_eq : idx.val + 1 = cert.B := by omega
                  have hmod_nxt : (k + (t + 1)) % cert.B = 0 := by
                    dsimp [idx] at hidx_eq ⊢
                    rw [show k + (t + 1) = (k + t) + 1 by omega, Nat.add_mod,
                      show 1 % cert.B = 1 from Nat.mod_eq_of_lt (by omega), hidx_eq, Nat.mod_self]
                  have hpts2 : pts (t + 1) = R.z ⟨0, by omega⟩ := by
                    dsimp [pts]; congr 1; exact Fin.ext hmod_nxt
                  rw [hpts2, R.anchor_polar ⟨0, hB⟩]
                  simp only [DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_zero, add_zero]
                  have hper : (Real.cos R.phase, Real.sin R.phase) =
                      (Real.cos (R.phase + 2 * Real.pi), Real.sin (R.phase + 2 * Real.pi)) := by
                    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
                  rw [hper]
                  have hst := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g idx
                  rw [hidx_eq, DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_all, R.gap_sum] at hst
                  have hd : (R.phase + 2 * Real.pi) - (R.phase + prefixSum R.g idx.val) = R.g idx := by linarith
                  rw [turn_polar_step (by linarith [R.gap_nonneg idx]) (by linarith [hgapPi idx]), hd]
              have hbound_step : ∀ t, t < cert.B - (k - j) →
                  |DiskCovering.Geometry.Basic.SignedAngle.turn (pts t) (pts (t + 1))| ≤
                    (capRadInt : ℝ) / (2 * Real.pi * (angleScale : ℝ)) := by
                intro t ht
                rw [hstep_turn t ht, abs_of_nonneg (div_nonneg (R.gap_nonneg _) (by positivity))]
                have hg := hgapCap ⟨(k + t) % cert.B, Nat.mod_lt _ hB⟩
                rw [div_le_div_iff₀ (by positivity) h2piA]
                nlinarith [Real.pi_pos]
              have hsum_lt : ((cert.B - (k - j) : Nat) : ℝ) * ((capRadInt : ℝ) / (2 * Real.pi * (angleScale : ℝ))) +
                  (bnd : ℝ) / (2 * Real.pi * (angleScale : ℝ)) < 1 := by
                have hltR : (((cert.B - (k - j) : Nat) : ℝ) * (capRadInt : ℝ) + (bnd : ℝ)) < (tauLo : ℝ) := by
                  exact_mod_cast hsmall
                have htl := tauLo_le
                rw [← mul_div_assoc, ← add_div, div_lt_one h2piA]; linarith
              have hpts0 : pts 0 = R.z ⟨k, by omega⟩ := by
                dsimp [pts]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt hkB])
              have hptsEnd : pts (cert.B - (k - j)) = R.z ⟨j, by omega⟩ := by
                dsimp [pts]; congr 1; apply Fin.ext; dsimp only
                rw [show k + (cert.B - (k - j)) = j + cert.B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjB]
              have hturn_kj : |DiskCovering.Geometry.Basic.SignedAngle.turn (pts 0) (pts (cert.B - (k - j)))| ≤
                  (bnd : ℝ) / (2 * Real.pi * (angleScale : ℝ)) := by
                rw [hpts0, hptsEnd, DiskCovering.Geometry.Basic.SignedAngle.abs_turn,
                  DiskCovering.Geometry.Basic.VectorAngle.angle_symm]
                rwa [DiskCovering.Geometry.Basic.SignedAngle.abs_turn] at hturn
              have hlift := prefix_eq_turn_of_edge_bound hpts_pos hbound_step hturn_kj hsum_lt
              have hsum_eq : DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» pts (cert.B - (k - j)) =
                  (2 * Real.pi + liftedAngle R j - liftedAngle R k) / (2 * Real.pi) := by
                unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix»
                have hstep' : ∀ t ∈ Finset.range (cert.B - (k - j)),
                    DiskCovering.Geometry.Basic.SignedAngle.turn (pts t) (pts (t + 1)) =
                      R.g ⟨(k + t) % cert.B, Nat.mod_lt _ hB⟩ / (2 * Real.pi) := fun t ht =>
                  hstep_turn t (Finset.mem_range.mp ht)
                rw [Finset.sum_congr rfl hstep', ← Finset.sum_div]
                congr 1
                have hsplit_len : cert.B - (k - j) = (cert.B - k) + j := by omega
                rw [hsplit_len, Finset.sum_range_add]
                have hpart1 : (∑ t ∈ Finset.range (cert.B - k), R.g ⟨(k + t) % cert.B, Nat.mod_lt _ hB⟩) =
                    2 * Real.pi - liftedAngle R k := by
                  have h1 : ∀ t ∈ Finset.range (cert.B - k),
                      R.g ⟨(k + t) % cert.B, Nat.mod_lt _ hB⟩ = prefixSum R.g (k + t + 1) - prefixSum R.g (k + t) := by
                    intro t ht
                    have htlt : t < cert.B - k := Finset.mem_range.mp ht
                    have hmod : (k + t) % cert.B = k + t := Nat.mod_eq_of_lt (by omega)
                    have hfe : (⟨(k + t) % cert.B, Nat.mod_lt _ hB⟩ : Fin cert.B) = ⟨k + t, by omega⟩ := Fin.ext hmod
                    rw [hfe]
                    linarith [DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g ⟨k + t, by omega⟩]
                  rw [Finset.sum_congr rfl h1]
                  have htel : ∀ d : Nat, (∑ t ∈ Finset.range d, (prefixSum R.g (k + t + 1) - prefixSum R.g (k + t))) =
                      prefixSum R.g (k + d) - prefixSum R.g k := by
                    intro d; induction d with
                    | zero => simp
                    | succ d ih => rw [Finset.sum_range_succ, ih, show k + d + 1 = k + (d + 1) by omega]; ring
                  rw [htel (cert.B - k), show k + (cert.B - k) = cert.B by omega,
                    DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_all, R.gap_sum]
                  rfl
                have hpart2 : (∑ t ∈ Finset.range j, R.g ⟨(k + (cert.B - k + t)) % cert.B, Nat.mod_lt _ hB⟩) =
                    liftedAngle R j := by
                  have h1 : ∀ t ∈ Finset.range j,
                      R.g ⟨(k + (cert.B - k + t)) % cert.B, Nat.mod_lt _ hB⟩ = prefixSum R.g (t + 1) - prefixSum R.g t := by
                    intro t ht
                    have htlt : t < j := Finset.mem_range.mp ht
                    have hmod : (k + (cert.B - k + t)) % cert.B = t := by
                      rw [show k + (cert.B - k + t) = t + cert.B by omega, Nat.add_mod_right,
                        Nat.mod_eq_of_lt (by omega)]
                    have hfe : (⟨(k + (cert.B - k + t)) % cert.B, Nat.mod_lt _ hB⟩ : Fin cert.B) = ⟨t, by omega⟩ := Fin.ext hmod
                    rw [hfe]
                    linarith [DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g ⟨t, by omega⟩]
                  rw [Finset.sum_congr rfl h1]
                  have htel : ∀ d : Nat, (∑ t ∈ Finset.range d, (prefixSum R.g (t + 1) - prefixSum R.g t)) =
                      prefixSum R.g d - prefixSum R.g 0 := by
                    intro d; induction d with
                    | zero => simp
                    | succ d ih => rw [Finset.sum_range_succ, ih]; ring
                  rw [htel j, DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_zero, sub_zero]; rfl
                rw [hpart1, hpart2]; ring
              rw [hsum_eq] at hlift
              have habs_le := (abs_le.mp (hlift ▸ hturn_kj)).2
              unfold scaledAngle
              have h1 := mul_le_mul_of_nonneg_right habs_le h2piA.le
              have h2 : (2 * Real.pi + liftedAngle R j - liftedAngle R k) / (2 * Real.pi) *
                  (2 * Real.pi * (angleScale : ℝ)) =
                  2 * Real.pi * (angleScale : ℝ) + (angleScale : ℝ) * liftedAngle R j -
                  (angleScale : ℝ) * liftedAngle R k := by
                field_simp [Real.pi_ne_zero]
              have h3 : (bnd : ℝ) / (2 * Real.pi * (angleScale : ℝ)) * (2 * Real.pi * (angleScale : ℝ)) =
                  (bnd : ℝ) := by field_simp [h2piA.ne']
              have htl := tauLo_le
              push_cast; linarith
            · split_ifs at hbwd with hcond
              · exact absurd hcond hsmall
              · simp at hbwd
      · simp [hm] at hrest
    · simp [hjk] at hrest

private theorem list_map_sum_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem list_sum_nonpos (l : List ℝ) (h : ∀ x ∈ l, x ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons]
    linarith [h x (by simp), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem list_range_map_sum (m : Nat) (f : Nat → ℝ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private theorem array_toList_sum_eq (arr : Array Int) (m : Nat) (hsz : arr.size = m) :
    (arr.toList.sum : ℝ) = ((List.range m).map fun i => (arr.getD i 0 : ℝ)).sum := by
  have hl : arr.toList = (List.range m).map (fun i => arr.getD i 0) := by
    apply List.ext_getElem (by simp [hsz])
    intro i h1 h2
    have hi : i < arr.size := by simpa using h1
    simp [Array.getD, hi]
  rw [hl]
  have hcast : ∀ (l : List Nat), ((l.map fun i => arr.getD i 0).sum : ℝ) =
      (l.map fun i => (arr.getD i 0 : ℝ)).sum := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
  exact hcast (List.range m)

private theorem hschur_eval_flatMap {N : Nat} {α : Type*} (z : Fin N → Point)
    (l : List α) (f : α → Terms N) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (l.flatMap f) =
      (l.map fun x => DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (f x)).sum := by
  induction l with
  | nil => simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
  | cons x xs ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, eval_append, ih]

private theorem hschur_eval_filterMap {N : Nat} {α : Type*} (z : Fin N → Point)
    (l : List α) (f : α → Option (ℚ × Atom N)) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (l.filterMap f) =
      (l.map fun x => match f x with | none => 0 | some (q, a) => (q : ℝ) * a.eval z).sum := by
  induction l with
  | nil => simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases f x with
    | none => simpa using ih
    | some qa =>
      rcases qa with ⟨q, a⟩
      simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, ih]

private theorem cycleAreaTerms_eval_range {N : Nat} (z : Fin N → Point) (q : ℚ)
    (m off : Nat) (hm : 2 ≤ m) (hbound : off + m ≤ N) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z
      (DiskCovering.N30.Lower.Energy.HermitianObstruction.cycleAreaTerms (N := N) q ((List.range m).map (off + ·))) =
      ((q : ℝ) / 2) * ∑ j : Fin m, cross (z ⟨off + j.val, by omega⟩)
        (z ⟨off + (j.val + 1) % m, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ (by omega)) off) hbound⟩) := by
  unfold DiskCovering.N30.Lower.Energy.HermitianObstruction.cycleAreaTerms
  have hlen : ((List.range m).map (off + ·)).length = m := by simp
  have hnotlt : ¬ m < 2 := by omega
  by_cases hq0 : q = 0
  · subst hq0; simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
  · have hcond : (q == 0 || ((List.range m).map (off + ·)).length < 2) = false := by
      simp [hq0, hlen, hnotlt]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [hlen, hschur_eval_filterMap]
    have hfin : ((q : ℝ) / 2) * ∑ j : Fin m, cross (z ⟨off + j.val, by omega⟩)
        (z ⟨off + (j.val + 1) % m, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ (by omega)) off) hbound⟩) =
        ∑ idx ∈ Finset.range m, (if hidx : idx < m then
          ((q : ℝ) / 2) * cross (z ⟨off + idx, by omega⟩)
            (z ⟨off + (idx + 1) % m, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt _ (by omega)) off) hbound⟩)
          else 0) := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro j _; simp [j.isLt]
    rw [hfin, ← list_range_map_sum]
    congr 1; apply List.map_congr_left; intro idx hidx
    have hi : idx < m := List.mem_range.mp hidx
    have hmod : (idx + 1) % m < m := Nat.mod_lt _ (by omega)
    have hg1 : ((List.range m).map (off + ·))[idx]? = some (off + idx) := by
      rw [List.getElem?_eq_getElem (by simp [hi])]; simp
    have hg2 : ((List.range m).map (off + ·))[(idx + 1) % m]? = some (off + (idx + 1) % m) := by
      rw [List.getElem?_eq_getElem (by simp [hmod])]; simp
    rw [hg1, hg2]
    simp only [mkFin?, show off + idx < N by omega, show off + (idx + 1) % m < N by omega,
      ↓reduceDIte, hi, Atom.eval, Rat.cast_div, Rat.cast_ofNat]

private theorem sqDist_polar (a b : ℝ) :
    sqDist (Real.cos a, Real.sin a) (Real.cos b, Real.sin b) = 2 * (1 - Real.cos (b - a)) := by
  unfold sqDist
  have h1 := Real.cos_sq_add_sin_sq a
  have h2 := Real.cos_sq_add_sin_sq b
  have hc := Real.cos_sub b a
  nlinarith

private theorem cycleAreaTerms_eval_tri {N : Nat} (z : Fin N → Point) (q : ℚ)
    {u v w : Nat} (hu : u < N) (hv : v < N) (hw : w < N) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z
      (DiskCovering.N30.Lower.Energy.HermitianObstruction.cycleAreaTerms (N := N) q [u, v, w]) =
      ((q : ℝ) / 2) * (cross (z ⟨u, hu⟩) (z ⟨v, hv⟩) + cross (z ⟨v, hv⟩) (z ⟨w, hw⟩) +
        cross (z ⟨w, hw⟩) (z ⟨u, hu⟩)) := by
  unfold DiskCovering.N30.Lower.Energy.HermitianObstruction.cycleAreaTerms
  by_cases hq0 : q = 0
  · subst hq0; simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
  · have hcond : (q == 0 || ([u, v, w] : List Nat).length < 2) = false := by simp [hq0]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hr3 : List.range ([u, v, w] : List Nat).length = [0, 1, 2] := rfl
    rw [hr3]
    simp [mkFin?, hu, hv, hw, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, Atom.eval]
    ring

private theorem leaf_area_chord_bound {cert : HermitianCert} (R : HermitianRealization cert)
    (hBpos : 0 < cert.B) (hB3 : 3 ≤ cert.B)
    {chordPrice targetLo : ℚ}
    (htarget : (targetLo : ℝ) ≤
      (1 / 2 : ℝ) * ∑ j : Fin cert.B, (Real.sin (R.g j) + (chordPrice : ℝ) * (1 - Real.cos (R.g j)))) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
        (DiskCovering.N30.Lower.Energy.HermitianObstruction.cycleAreaTerms (N := cert.B + cert.n + cert.faces.size) (-1) (List.range cert.B)) +
      DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
        (leafChordTerms cert.B (cert.B + cert.n + cert.faces.size) chordPrice) ≤
      -(targetLo : ℝ) := by
  set N := cert.B + cert.n + cert.faces.size
  have hrange_eq : List.range cert.B = (List.range cert.B).map (0 + ·) := by simp
  have hareaA : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
      (DiskCovering.N30.Lower.Energy.HermitianObstruction.cycleAreaTerms (N := N) (-1) (List.range cert.B)) =
      -((1 / 2 : ℝ) * ∑ j : Fin cert.B, Real.sin (R.g j)) := by
    rw [hrange_eq, cycleAreaTerms_eval_range R.z (-1) cert.B 0 (by omega) (by omega)]
    push_cast
    have hcross : ∀ j : Fin cert.B,
        cross (R.z ⟨0 + j.val, by omega⟩)
          (R.z ⟨0 + (j.val + 1) % cert.B,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt (j.val + 1) hBpos) 0) (by omega)⟩) =
        Real.sin (R.g j) := by
      intro j
      have h1 : R.z ⟨0 + j.val, by omega⟩ = R.z ⟨j.val, by omega⟩ := by
        congr 1; exact Fin.ext (Nat.zero_add j.val)
      rw [h1, R.anchor_polar j]
      by_cases hlast : j.val + 1 < cert.B
      · have h2 : R.z ⟨0 + (j.val + 1) % cert.B,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt (j.val + 1) hBpos) 0) (by omega)⟩ =
            R.z ⟨j.val + 1, by omega⟩ := by congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt hlast])
        rw [h2, R.anchor_polar ⟨j.val + 1, hlast⟩]
        have hst := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g j
        have hsin : cross (Real.cos (R.phase + prefixSum R.g j.val), Real.sin (R.phase + prefixSum R.g j.val))
            (Real.cos (R.phase + prefixSum R.g (j.val + 1)), Real.sin (R.phase + prefixSum R.g (j.val + 1))) =
            Real.sin ((R.phase + prefixSum R.g (j.val + 1)) - (R.phase + prefixSum R.g j.val)) := by
          unfold cross; rw [Real.sin_sub]; ring
        rw [hsin, show (R.phase + prefixSum R.g (j.val + 1)) - (R.phase + prefixSum R.g j.val) = R.g j by linarith]
      · have hj_eq : j.val + 1 = cert.B := by omega
        have h2 : R.z ⟨0 + (j.val + 1) % cert.B,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt (j.val + 1) hBpos) 0) (by omega)⟩ =
            R.z ⟨0, by omega⟩ := by congr 1; exact Fin.ext (by simp [hj_eq])
        rw [h2, R.anchor_polar ⟨0, hBpos⟩]
        simp only [DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_zero, add_zero]
        have hst := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g j
        rw [hj_eq, DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_all, R.gap_sum] at hst
        have hsin : cross (Real.cos (R.phase + prefixSum R.g j.val), Real.sin (R.phase + prefixSum R.g j.val))
            (Real.cos R.phase, Real.sin R.phase) =
            Real.sin ((R.phase + 2 * Real.pi) - (R.phase + prefixSum R.g j.val)) := by
          unfold cross; rw [Real.sin_sub, Real.cos_add_two_pi, Real.sin_add_two_pi]; ring
        rw [hsin, show (R.phase + 2 * Real.pi) - (R.phase + prefixSum R.g j.val) = R.g j by linarith]
    simp_rw [hcross]; ring
  have hchord : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z (leafChordTerms cert.B N chordPrice) =
      -((1 / 2 : ℝ) * ∑ j : Fin cert.B, (chordPrice : ℝ) * (1 - Real.cos (R.g j))) := by
    unfold leafChordTerms
    split_ifs with hcp0
    · have h0 : chordPrice = 0 := beq_iff_eq.mp hcp0
      rw [h0]; simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
    · rw [hschur_eval_filterMap]
      have hterm : ∀ j : Fin cert.B,
          sqDist (R.z ⟨j.val, by omega⟩)
            (R.z ⟨(j.val + 1) % cert.B, Nat.lt_of_lt_of_le (Nat.mod_lt (j.val + 1) hBpos) (by omega)⟩) =
          2 * (1 - Real.cos (R.g j)) := by
        intro j
        rw [R.anchor_polar j]
        by_cases hlast : j.val + 1 < cert.B
        · have h2 : R.z ⟨(j.val + 1) % cert.B, Nat.lt_of_lt_of_le (Nat.mod_lt (j.val + 1) hBpos) (by omega)⟩ =
              R.z ⟨j.val + 1, by omega⟩ := by congr 1; exact Fin.ext (Nat.mod_eq_of_lt hlast)
          rw [h2, R.anchor_polar ⟨j.val + 1, hlast⟩, sqDist_polar]
          have hst := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g j
          rw [show (R.phase + prefixSum R.g (j.val + 1)) - (R.phase + prefixSum R.g j.val) = R.g j by linarith]
        · have hj_eq : j.val + 1 = cert.B := by omega
          have h2 : R.z ⟨(j.val + 1) % cert.B, Nat.lt_of_lt_of_le (Nat.mod_lt (j.val + 1) hBpos) (by omega)⟩ =
              R.z ⟨0, by omega⟩ := by congr 1; exact Fin.ext (by simp [hj_eq])
          rw [h2, R.anchor_polar ⟨0, hBpos⟩]
          simp only [DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_zero, add_zero]
          have hper : (Real.cos R.phase, Real.sin R.phase) =
              (Real.cos (R.phase + 2 * Real.pi), Real.sin (R.phase + 2 * Real.pi)) := by
            rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
          rw [hper, sqDist_polar]
          have hst := DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_step R.g j
          rw [hj_eq, DiskCovering.Energy.Graph.Exact.ClosedTurnGaps.prefix_all, R.gap_sum] at hst
          rw [show (R.phase + 2 * Real.pi) - (R.phase + prefixSum R.g j.val) = R.g j by linarith]
      have hfin : -((1 / 2 : ℝ) * ∑ j : Fin cert.B, (chordPrice : ℝ) * (1 - Real.cos (R.g j))) =
          ∑ j ∈ Finset.range cert.B, (if hj : j < cert.B then
            -((1 / 2 : ℝ) * ((chordPrice : ℝ) * (1 - Real.cos (R.g ⟨j, hj⟩)))) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro j _; simp [j.isLt]
      rw [hfin, ← list_range_map_sum]
      congr 1; apply List.map_congr_left; intro j hj
      have hjB : j < cert.B := List.mem_range.mp hj
      have hmod : (j + 1) % cert.B < cert.B := Nat.mod_lt _ hBpos
      simp only [mkFin?, show j < N by omega, show (j + 1) % cert.B < N by omega,
        ↓reduceDIte, hjB, Atom.eval, hterm ⟨j, hjB⟩, Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat]
      ring
  dsimp only [N] at hareaA hchord
  rw [hareaA, hchord]
  rw [Finset.sum_add_distrib] at htarget
  linarith only [htarget]

private theorem leaf_tangents_bound {cert : HermitianCert} (R : HermitianRealization cert)
    (hBpos : 0 < cert.B) (hBn : cert.B < cert.n)
    (hfaces : ∀ f ∈ cert.faces.toList, f.1 < cert.n ∧ f.2.1 < cert.n ∧ f.2.2 < cert.n)
    (hUpos : 0 < (cert.U : ℝ)) (hU1 : (cert.U : ℝ) < 1)
    {den : Nat} (hdQpos : (0 : ℝ) < (den : ℝ)) {tangents : List FootprintTangent}
    (hTangOk : ∀ x ∈ tangents,
      ((((((cert.B ≤ x.node ∧ x.node < cert.B + cert.n + cert.faces.size) ∧ x.owner < cert.B) ∧
        x.hops ≤ 3) ∧ 0 ≤ x.weight) ∧ 0 < x.t) ∧ (x.hops : ℚ) < x.R) ∧
      (0 ≤ x.cFloor ∧ x.cFloor ≤ (DiskCovering.N30.Lower.Energy.HermitianObstruction.tangentParams cert.U x).2) ∧
      (computeHopDists (cert.B + cert.n + cert.faces.size) (cert.B + x.owner) x.hops
        (unitRods cert.n cert.B cert.faces)).getD x.node 99 ≤ x.hops) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
        (leafTangentTerms cert.B (cert.B + cert.n + cert.faces.size) (den : ℚ) tangents) ≤
      -((cert.U : ℝ) ^ 2 * ((tangents.foldl (fun acc tg =>
        let (a_h, _) := DiskCovering.N30.Lower.Energy.HermitianObstruction.tangentParams cert.U tg
        acc + (tg.weight : ℚ) * a_h) 0 : ℚ) : ℝ)) / (den : ℝ) := by
  unfold leafTangentTerms
  rw [hschur_eval_flatMap]
  have hfoldT : ∀ (tgs : List FootprintTangent) (acc : ℚ),
      tgs.foldl (fun a tg => let (a_h, _) := DiskCovering.N30.Lower.Energy.HermitianObstruction.tangentParams cert.U tg; a + (tg.weight : ℚ) * a_h) acc =
      acc + (tgs.map fun tg => (tg.weight : ℚ) * (DiskCovering.N30.Lower.Energy.HermitianObstruction.tangentParams cert.U tg).1).sum := by
    intro tgs; induction tgs with
    | nil => intro acc; simp
    | cons tg rest ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  rw [hfoldT, zero_add]
  have hsumT : ∀ (tgs : List FootprintTangent),
      -((cert.U : ℝ) ^ 2 * (((tgs.map fun tg =>
        (tg.weight : ℚ) * (DiskCovering.N30.Lower.Energy.HermitianObstruction.tangentParams cert.U tg).1).sum : ℚ) : ℝ)) / (den : ℝ) =
      (tgs.map fun tg =>
        ((tg.weight : ℝ) / (den : ℝ)) *
          (-((cert.U : ℝ) ^ 2 * ((DiskCovering.N30.Lower.Energy.HermitianObstruction.tangentParams cert.U tg).1 : ℝ)))).sum := by
    intro tgs; induction tgs with
    | nil => simp
    | cons tg rest ih =>
      simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul, Rat.cast_intCast]
      rw [← ih]; ring
  rw [hsumT tangents]
  refine list_map_sum_le tangents _ _ fun tg htg => ?_
  rcases hTangOk tg htg with ⟨⟨⟨⟨⟨⟨⟨_, hnodeLt⟩, hownB⟩, _⟩, hwNN⟩, htPos⟩, hRh⟩, ⟨hc0, hcLe⟩, hdistOk⟩
  dsimp only
  split_ifs with hw0
  · have h0 : tg.weight = 0 := beq_iff_eq.mp hw0
    simp [h0, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
  · rw [eval_append]
    set aPrev := (tg.owner + cert.B - 1) % cert.B
    have haPrevB : aPrev < cert.B := Nat.mod_lt _ hBpos
    have haPrevN : aPrev < cert.B + cert.n + cert.faces.size := by omega
    have hownN : tg.owner < cert.B + cert.n + cert.faces.size := by omega
    simp only [mkFin?, hnodeLt, haPrevN, hownN,
      ↓reduceDIte, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, Atom.eval, add_zero]
    have hdist_r := computeHopDists_sound R.z R.r_pos.le
      (unitRods cert.n cert.B cert.faces) (unitRods_bound R hBpos hBn hfaces)
      ⟨cert.B + tg.owner, by omega⟩ tg.hops (by omega) ⟨tg.node, hnodeLt⟩ hdistOk
    have hXhop : length (vsub (R.z ⟨tg.node, hnodeLt⟩) (R.z ⟨cert.B + tg.owner, by omega⟩)) ≤
        (tg.hops : ℝ) * R.r :=
      hdist_r.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdistOk) R.r_pos.le)
    have hsqSwap : ∀ p q : Point, sqDist p q = sqDist q p := fun p q => by unfold sqDist; ring
    have hOcur : sqDist (R.z ⟨cert.B + tg.owner, by omega⟩) (R.z ⟨tg.owner, hownN⟩) ≤ R.r ^ 2 := by
      rw [hsqSwap]; exact R.anchor_rod_le ⟨tg.owner, hownB⟩ (by omega)
    have hOprev : sqDist (R.z ⟨cert.B + tg.owner, by omega⟩) (R.z ⟨aPrev, haPrevN⟩) ≤ R.r ^ 2 := by
      rw [hsqSwap]
      have hmod1 : (aPrev + 1) % cert.B = tg.owner := by
        dsimp [aPrev]
        have : (tg.owner + cert.B - 1) % cert.B + 1 =
            if tg.owner = 0 then cert.B else tg.owner := by
          by_cases h0 : tg.owner = 0
          · rw [h0]; simp [Nat.mod_eq_of_lt (show cert.B - 1 < cert.B by omega)]; omega
          · have : tg.owner + cert.B - 1 = (tg.owner - 1) + cert.B := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; simp [h0]; omega
        rw [this]
        split_ifs with h0
        · rw [h0]; simp
        · exact Nat.mod_eq_of_lt hownB
      have heq := R.anchor_rod_eq ⟨aPrev, haPrevB⟩ (by dsimp; omega) (by dsimp; omega)
      have hnodeEq : R.z ⟨cert.B + (aPrev + 1) % cert.B, by omega⟩ =
          R.z ⟨cert.B + tg.owner, by omega⟩ := by congr 1; exact Fin.ext (by dsimp; omega)
      rw [hnodeEq] at heq
      exact heq ▸ R.anchor_rod_le ⟨aPrev, haPrevB⟩ (by dsimp; omega)
    have hcLeR : (tg.cFloor : ℝ) ≤
        (cert.U : ℝ) ^ 2 * (1 - (tg.hops : ℝ) / (tg.R : ℝ)) *
          ((1 / (cert.U : ℝ)) * ((tg.t : ℝ) + (1 / (cert.U : ℝ)) ^ 2 / (tg.t : ℝ) - 2 * (1 / (cert.U : ℝ)))) / 4 := by
      have h' := Rat.cast_le (K := ℝ).mpr hcLe
      unfold DiskCovering.N30.Lower.Energy.HermitianObstruction.tangentParams at h'
      simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_pow,
        Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] using h'
    have htg_sound := anchor_footprint_tangent_sound
      (t := (tg.t : ℝ)) (R := (tg.R : ℝ)) (cLo := (tg.cFloor : ℝ))
      R.r_pos.le R.r_le_U hUpos hU1
      (Rat.cast_pos.mpr htPos) (by simpa only [Rat.cast_natCast] using Rat.cast_lt (K := ℝ).mpr hRh)
      (anchor_sqNorm R ⟨aPrev, haPrevB⟩ (by omega)) (anchor_sqNorm R ⟨tg.owner, hownB⟩ (by omega))
      hOprev hOcur hXhop (Rat.cast_nonneg.mpr hc0) hcLeR
    have hwR : (0 : ℝ) ≤ (tg.weight : ℝ) / (den : ℝ) :=
      div_nonneg (by exact_mod_cast hwNN) hdQpos.le
    have hmul := mul_le_mul_of_nonneg_left htg_sound hwR
    unfold DiskCovering.N30.Lower.Energy.HermitianObstruction.tangentParams; push_cast at hmul ⊢
    linarith only [hmul]

theorem checkHermitianLeaf_sound (ops : IvOps) (hops : ops.Sound)
    {cert : HermitianCert} (R : HermitianRealization cert)
    (hB3 : 3 ≤ cert.B) (hBn : cert.B < cert.n) (hK3 : 3 ≤ cert.K) (hKn : cert.K < cert.n - cert.B)
    (hFcnt : cert.faces.size = 2 * cert.n - cert.B - 2)
    (hfaces : ∀ f ∈ cert.faces.toList, f.1 < cert.n ∧ f.2.1 < cert.n ∧ f.2.2 < cert.n)
    (hUpos : 0 < (cert.U : ℝ)) (hUhalf : (cert.U : ℝ) < 1 / 2)
    (hcapSin : (cert.U : ℝ) < Real.sin (Real.pi * (cert.capTurn : ℝ)))
    (hcapTurn : 0 < (cert.capTurn : ℝ) ∧ (cert.capTurn : ℝ) < 1 / 2)
    {dbm : Array (Array Int)} {leaf : HermitianLeaf}
    (hdbm : ∀ i j : Fin cert.B,
      scaledAngle R j.val - scaledAngle R i.val ≤ (matrixGet (10 * angleScale) dbm i j : ℝ))
    (hchk : checkHermitianLeaf ops HermitianSchurNative.checkTerms cert.n cert.B cert.K cert.U cert.capTurn cert.faces
        (unitRods cert.n cert.B cert.faces) dbm leaf = true) :
    False := by
  have hBpos : 0 < cert.B := by omega
  have hU1 : (cert.U : ℝ) < 1 := by linarith
  have hgapCapTurn : ∀ j : Fin cert.B, 0 ≤ R.g j ∧ R.g j ≤ 2 * Real.pi * (cert.capTurn : ℝ) := by
    intro j
    refine ⟨R.gap_nonneg j, ?_⟩
    have h1 := R.gap_le_arcsin j
    have h2 : Real.arcsin R.r ≤ Real.arcsin (Real.sin (Real.pi * (cert.capTurn : ℝ))) :=
      Real.arcsin_le_arcsin (R.r_le_U.trans hcapSin.le)
    rw [Real.arcsin_sin (by nlinarith [Real.pi_pos, hcapTurn.1])
      (by nlinarith [Real.pi_pos, hcapTurn.2])] at h2
    linarith
  unfold checkHermitianLeaf at hchk
  dsimp only at hchk
  split_ifs at hchk with hbad
  have hok : DiskCovering.N30.Lower.Energy.HermitianObstruction.checkLeafGuard cert.n cert.B cert.U cert.faces
      (unitRods cert.n cert.B cert.faces) leaf = true := by
    rw [← checkLeafGuard_eq]; simpa [Bool.not_eq_true'] using hbad
  unfold DiskCovering.N30.Lower.Energy.HermitianObstruction.checkLeafGuard at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  rcases hok with ⟨⟨⟨⟨⟨hsz, hAncOk⟩, hFaceOk⟩, hDelOk⟩, hAvorOk⟩, hTangOk⟩
  rcases hsz with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdenPos, hsArcPos⟩, hcpNN⟩, _⟩, _⟩, hDiagSz⟩, hmuO⟩, hnuS⟩, hOriOk⟩, hCapWOk⟩, hCapCOk⟩
  cases hTgt : targetLowerQ ops cert.B cert.capTurn leaf.chordPrice with
  | none => simp [hTgt] at hchk
  | some targetLo =>
    cases hArc : angularFormCredit ops cert.B dbm leaf.arcRows leaf.arcFlows with
    | none => simp [hTgt, hArc] at hchk
    | some arcCred =>
      simp only [hTgt, hArc, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hr2NN, hmargin⟩, hschurNat⟩
      have hschur : DiskCovering.Energy.Schur.Exact.HermitianSchur.check
          (DiskCovering.N30.Lower.Energy.HermitianObstruction.buildLeafTerms cert.n cert.B cert.K cert.faces leaf) = true := by
        rw [buildLeafTerms_eq_encode, checkTerms_eq] at hschurNat
        exact hschurNat
      have heval_nn : 0 ≤ DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (DiskCovering.N30.Lower.Energy.HermitianObstruction.buildLeafTerms cert.n cert.B cert.K cert.faces leaf) :=
        DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ hschur R.z
      have hdQpos : (0 : ℝ) < (leaf.den : ℝ) := Nat.cast_pos.mpr hdenPos
      have hsQpos : (0 : ℝ) < (leaf.arcScale : ℝ) := Nat.cast_pos.mpr hsArcPos
      have htarget := targetLowerQ_sound ops hops hTgt R.g hgapCapTurn R.gap_sum
      have harc := angularFormCredit_sound ops hops R hdbm hArc
      set N := cert.B + cert.n + cert.faces.size
      set dQ : ℚ := (leaf.den : ℚ)
      set sQ : ℚ := (leaf.arcScale : ℚ)
      have hfoldInt : ∀ (l : List Nat) (f : Nat → Int) (acc : Int),
          l.foldl (fun a i => a + f i) acc = acc + (l.map f).sum := by
        intro l f; induction l with
        | nil => intro acc; simp
        | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
      -- 1. Anchor rods
      have h1 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          ((List.range cert.B).flatMap fun j =>
            let w0 : ℚ := (leaf.ancRodW.getD (2 * j) 0 : ℚ) / dQ
            let w1 : ℚ := (leaf.ancRodW.getD (2 * j + 1) 0 : ℚ) / dQ
            (match mkFin? N j, mkFin? N (cert.B + j) with
              | some a, some b => if w0 == 0 then [] else [(w0, .rod a b)] | _, _ => []) ++
            (match mkFin? N j, mkFin? N (cert.B + (j + 1) % cert.B) with
              | some a, some b => if w1 == 0 then [] else [(w1, .rod a b)] | _, _ => [])) ≤
          (((List.range cert.B).foldl (fun acc j =>
            acc + leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0) 0 : Int) : ℝ) /
            (leaf.den : ℝ) * R.r ^ 2 := by
        rw [hschur_eval_flatMap]
        have hfold_eq : (List.range cert.B).foldl (fun acc j =>
            acc + leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0) 0 =
            ((List.range cert.B).map fun j => leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0).sum := by
          simpa only [add_assoc, zero_add] using
            hfoldInt (List.range cert.B) (fun j => leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0) 0
        rw [hfold_eq]
        have hsum_cast : ((((List.range cert.B).map fun j =>
            leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0).sum : Int) : ℝ) /
              (leaf.den : ℝ) * R.r ^ 2 =
            ((List.range cert.B).map fun j =>
              ((leaf.ancRodW.getD (2 * j) 0 : ℝ) / (leaf.den : ℝ) +
               (leaf.ancRodW.getD (2 * j + 1) 0 : ℝ) / (leaf.den : ℝ)) * R.r ^ 2).sum := by
          have hl : ∀ (l : List Nat), (((l.map fun j => leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0).sum : Int) : ℝ) /
              (leaf.den : ℝ) * R.r ^ 2 =
              (l.map fun j => ((leaf.ancRodW.getD (2 * j) 0 : ℝ) / (leaf.den : ℝ) +
                (leaf.ancRodW.getD (2 * j + 1) 0 : ℝ) / (leaf.den : ℝ)) * R.r ^ 2).sum := by
            intro l; induction l with
            | nil => simp
            | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add]; rw [← ih]; ring
          exact hl _
        rw [hsum_cast]
        refine list_map_sum_le (List.range cert.B) _ _ fun j hj => ?_
        have hjB : j < cert.B := List.mem_range.mp hj
        have hmod : (j + 1) % cert.B < cert.B := Nat.mod_lt _ hBpos
        have hBj : cert.B + j < N := by omega
        have hBmod : cert.B + (j + 1) % cert.B < N := by omega
        rw [eval_append]
        simp only [mkFin?, show j < N by omega, hBj, hBmod, ↓reduceDIte]
        have hev0 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
            (if ((leaf.ancRodW.getD (2 * j) 0 : ℚ) / dQ == 0) = true then []
             else [((leaf.ancRodW.getD (2 * j) 0 : ℚ) / dQ,
               Atom.rod ⟨j, by omega⟩ ⟨cert.B + j, hBj⟩)]) =
            ((leaf.ancRodW.getD (2 * j) 0 : ℝ) / (leaf.den : ℝ)) *
              sqDist (R.z ⟨j, by omega⟩) (R.z ⟨cert.B + j, hBj⟩) := by
          split_ifs with h0
          · have hq0 : ((leaf.ancRodW.getD (2 * j) 0 : ℚ) / dQ : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
            simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]; push_cast [dQ] at hq0; rw [hq0, zero_mul]
          · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, Atom.eval, dQ]
        have hev1 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
            (if ((leaf.ancRodW.getD (2 * j + 1) 0 : ℚ) / dQ == 0) = true then []
             else [((leaf.ancRodW.getD (2 * j + 1) 0 : ℚ) / dQ,
               Atom.rod ⟨j, by omega⟩ ⟨cert.B + (j + 1) % cert.B, hBmod⟩)]) =
            ((leaf.ancRodW.getD (2 * j + 1) 0 : ℝ) / (leaf.den : ℝ)) *
              sqDist (R.z ⟨j, by omega⟩) (R.z ⟨cert.B + (j + 1) % cert.B, hBmod⟩) := by
          split_ifs with h0
          · have hq0 : ((leaf.ancRodW.getD (2 * j + 1) 0 : ℚ) / dQ : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
            simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]; push_cast [dQ] at hq0; rw [hq0, zero_mul]
          · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, Atom.eval, dQ]
        rw [hev0, hev1]
        have hsumNN : 0 ≤ (leaf.ancRodW.getD (2 * j) 0 : ℝ) / (leaf.den : ℝ) +
            (leaf.ancRodW.getD (2 * j + 1) 0 : ℝ) / (leaf.den : ℝ) := by
          rw [← add_div]; exact div_nonneg (by exact_mod_cast hAncOk j hjB) hdQpos.le
        exact anchor_equal_rod_le (R.anchor_rod_eq ⟨j, hjB⟩ hBj hBmod) (R.anchor_rod_le ⟨j, hjB⟩ hBj) hsumNN
      -- 2. Face rods
      have h2 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          ((List.range cert.faces.size).flatMap fun fi =>
            let (u, v, w) := cert.faces.getD fi (0, 0, 0)
            let w0 : ℚ := (leaf.faceRodW.getD (3 * fi) 0 : ℚ) / dQ
            let w1 : ℚ := (leaf.faceRodW.getD (3 * fi + 1) 0 : ℚ) / dQ
            let w2 : ℚ := (leaf.faceRodW.getD (3 * fi + 2) 0 : ℚ) / dQ
            let wf := cert.B + cert.n + fi
            let mkR (wt : ℚ) (c : Nat) : Terms N :=
              match mkFin? N wf, mkFin? N (cert.B + c) with
              | some a, some b => if wt == 0 then [] else [(wt, .rod a b)]
              | _, _ => []
            mkR w0 u ++ mkR w1 v ++ mkR w2 w) ≤
          (((List.range cert.faces.size).foldl (fun acc fi =>
            acc + leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
              leaf.faceRodW.getD (3 * fi + 2) 0) 0 : Int) : ℝ) /
            (leaf.den : ℝ) * R.r ^ 2 := by
        rw [hschur_eval_flatMap]
        have hfold_eq : (List.range cert.faces.size).foldl (fun acc fi =>
            acc + leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
              leaf.faceRodW.getD (3 * fi + 2) 0) 0 =
            ((List.range cert.faces.size).map fun fi =>
              leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
                leaf.faceRodW.getD (3 * fi + 2) 0).sum := by
          simpa only [add_assoc, zero_add] using
            hfoldInt (List.range cert.faces.size) (fun fi =>
              leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
                leaf.faceRodW.getD (3 * fi + 2) 0) 0
        rw [hfold_eq]
        have hsum_cast : ((((List.range cert.faces.size).map fun fi =>
            leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
              leaf.faceRodW.getD (3 * fi + 2) 0).sum : Int) : ℝ) / (leaf.den : ℝ) * R.r ^ 2 =
            ((List.range cert.faces.size).map fun fi =>
              ((leaf.faceRodW.getD (3 * fi) 0 : ℝ) / (leaf.den : ℝ) +
               (leaf.faceRodW.getD (3 * fi + 1) 0 : ℝ) / (leaf.den : ℝ) +
               (leaf.faceRodW.getD (3 * fi + 2) 0 : ℝ) / (leaf.den : ℝ)) * R.r ^ 2).sum := by
          have hl : ∀ (l : List Nat), (((l.map fun fi => leaf.faceRodW.getD (3 * fi) 0 +
              leaf.faceRodW.getD (3 * fi + 1) 0 + leaf.faceRodW.getD (3 * fi + 2) 0).sum : Int) : ℝ) /
              (leaf.den : ℝ) * R.r ^ 2 =
              (l.map fun fi => ((leaf.faceRodW.getD (3 * fi) 0 : ℝ) / (leaf.den : ℝ) +
                (leaf.faceRodW.getD (3 * fi + 1) 0 : ℝ) / (leaf.den : ℝ) +
                (leaf.faceRodW.getD (3 * fi + 2) 0 : ℝ) / (leaf.den : ℝ)) * R.r ^ 2).sum := by
            intro l; induction l with
            | nil => simp
            | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add]; rw [← ih]; ring
          exact hl _
        rw [hsum_cast]
        refine list_map_sum_le (List.range cert.faces.size) _ _ fun fi hfi => ?_
        have hfiF : fi < cert.faces.size := List.mem_range.mp hfi
        have hfget : cert.faces.getD fi (0, 0, 0) = cert.faces[fi] := by simp [Array.getD, hfiF]
        have hvb := hfaces _ (Array.getElem_mem_toList hfiF)
        rw [hfget]; dsimp only
        rcases htri : cert.faces[fi] with ⟨u, v, w⟩
        rw [htri] at hvb; dsimp only at hvb
        rw [eval_append, eval_append]
        have hevR : ∀ (wt : Int) (c : Nat) (hc : cert.B + c < N),
            DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
              (match mkFin? N (cert.B + cert.n + fi), mkFin? N (cert.B + c) with
               | some a, some b => if ((wt : ℚ) / dQ == 0) = true then [] else [((wt : ℚ) / dQ, Atom.rod a b)]
               | _, _ => []) =
            ((wt : ℝ) / (leaf.den : ℝ)) * sqDist (R.z ⟨cert.B + cert.n + fi, by omega⟩) (R.z ⟨cert.B + c, hc⟩) := by
          intro wt c hc
          simp only [mkFin?, show cert.B + cert.n + fi < N by omega, hc, ↓reduceDIte]
          split_ifs with h0
          · have hq0 : ((wt : ℚ) / dQ : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
            simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]; push_cast [dQ] at hq0; rw [hq0, zero_mul]
          · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, Atom.eval, dQ]
        rw [hevR _ u (by omega), hevR _ v (by omega), hevR _ w (by omega)]
        have hfeq := R.face_rod_eq ⟨fi, hfiF⟩
        have hfle := R.face_rod_le ⟨fi, hfiF⟩
        simp only [Fin.getElem_fin, htri] at hfeq hfle
        have hsumNN : 0 ≤ (leaf.faceRodW.getD (3 * fi) 0 : ℝ) / (leaf.den : ℝ) +
            (leaf.faceRodW.getD (3 * fi + 1) 0 : ℝ) / (leaf.den : ℝ) +
            (leaf.faceRodW.getD (3 * fi + 2) 0 : ℝ) / (leaf.den : ℝ) := by
          have : (leaf.faceRodW.getD (3 * fi) 0 : ℝ) / (leaf.den : ℝ) +
              (leaf.faceRodW.getD (3 * fi + 1) 0 : ℝ) / (leaf.den : ℝ) +
              (leaf.faceRodW.getD (3 * fi + 2) 0 : ℝ) / (leaf.den : ℝ) =
              ((leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
                leaf.faceRodW.getD (3 * fi + 2) 0 : Int) : ℝ) / (leaf.den : ℝ) := by push_cast; ring
          rw [this]; exact div_nonneg (by exact_mod_cast hFaceOk fi hfiF) hdQpos.le
        exact face_equal_rod_le (hfeq (by omega) (by omega) (by omega)).1
          (hfeq (by omega) (by omega) (by omega)).2 (hfle (by omega)) hsumNN
      -- 3. Anchor diagonals
      have h3 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          ((List.range cert.B).filterMap fun j =>
            let wd : ℚ := (leaf.ancDiag.getD j 0 : ℚ) / dQ
            if wd == 0 then none
            else match mkFin? N j with | some a => some (wd, .norm a) | none => none) =
          (leaf.ancDiag.toList.sum : ℝ) / (leaf.den : ℝ) := by
        rw [hschur_eval_filterMap, array_toList_sum_eq leaf.ancDiag cert.B hDiagSz]
        have hdiv_list : ∀ (l : List Nat),
            ((l.map fun j => (leaf.ancDiag.getD j 0 : ℝ)).sum) / (leaf.den : ℝ) =
            (l.map fun j => (leaf.ancDiag.getD j 0 : ℝ) / (leaf.den : ℝ)).sum := by
          intro l; induction l with
          | nil => simp
          | cons x xs ih => simp only [List.map_cons, List.sum_cons, add_div, ih]
        rw [hdiv_list]; congr 1; apply List.map_congr_left; intro j hj
        have hjB : j < cert.B := List.mem_range.mp hj
        dsimp only; split_ifs with h0
        · have hq0 : ((leaf.ancDiag.getD j 0 : ℚ) / dQ : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
          push_cast [dQ] at hq0; linarith
        · simp only [mkFin?, show j < N by omega, ↓reduceDIte, Atom.eval,
            anchor_sqNorm R ⟨j, hjB⟩ (by omega), mul_one, dQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
      -- 4. Area(a) + chordPrice/4 * L(a)
      have h4 := leaf_area_chord_bound R hBpos hB3 htarget
      -- 5. Area(O) and Area(S)
      have h5O : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (DiskCovering.N30.Lower.Energy.HermitianObstruction.cycleAreaTerms (N := N) ((leaf.muO : ℚ) / dQ) ((List.range cert.B).map (cert.B + ·))) ≤
          ((leaf.muO : ℝ) / (leaf.den : ℝ)) * (((2 * cert.n - cert.B - 2 : Nat) : ℝ) * (a0HiQ : ℝ)) * R.r ^ 2 := by
        rw [cycleAreaTerms_eval_range R.z ((leaf.muO : ℚ) / dQ) cert.B cert.B (by omega) (by omega)]
        push_cast [dQ]
        have hmuNN : (0 : ℝ) ≤ (leaf.muO : ℝ) / (leaf.den : ℝ) := div_nonneg (by exact_mod_cast hmuO) hdQpos.le
        have hAO : ((2 * cert.n - cert.B - 2 : Nat) : ℝ) * A0 * R.r ^ 2 ≤
            ((2 * cert.n - cert.B - 2 : Nat) : ℝ) * (a0HiQ : ℝ) * R.r ^ 2 := by
          have ha0 := a0_le_a0HiQ; have hnn : (0 : ℝ) ≤ ((2 * cert.n - cert.B - 2 : Nat) : ℝ) * R.r ^ 2 := by positivity
          nlinarith only [ha0, hnn]
        linarith only [mul_le_mul_of_nonneg_left ((R.area_O_le (by omega)).trans hAO) hmuNN]
      have h5S : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (DiskCovering.N30.Lower.Energy.HermitianObstruction.cycleAreaTerms (N := N) ((leaf.nuS : ℚ) / dQ) ((List.range cert.K).map (cert.B + cert.B + ·))) ≤
          ((leaf.nuS : ℝ) / (leaf.den : ℝ)) * (((2 * (cert.n - cert.B) - cert.K - 2 : Nat) : ℝ) * (a0HiQ : ℝ)) * R.r ^ 2 := by
        rw [cycleAreaTerms_eval_range R.z ((leaf.nuS : ℚ) / dQ) cert.K (cert.B + cert.B) (by omega) (by omega)]
        push_cast [dQ]
        have hnuNN : (0 : ℝ) ≤ (leaf.nuS : ℝ) / (leaf.den : ℝ) := div_nonneg (by exact_mod_cast hnuS) hdQpos.le
        have hAS : ((2 * (cert.n - cert.B) - cert.K - 2 : Nat) : ℝ) * A0 * R.r ^ 2 ≤
            ((2 * (cert.n - cert.B) - cert.K - 2 : Nat) : ℝ) * (a0HiQ : ℝ) * R.r ^ 2 := by
          have ha0 := a0_le_a0HiQ; have hnn : (0 : ℝ) ≤ ((2 * (cert.n - cert.B) - cert.K - 2 : Nat) : ℝ) * R.r ^ 2 := by positivity
          nlinarith only [ha0, hnn]
        linarith only [mul_le_mul_of_nonneg_left ((R.area_S_le (by omega)).trans hAS) hnuNN]
      -- 6. Face orientation
      have h6 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (if leaf.orientW.isEmpty then []
           else (List.range cert.faces.size).flatMap fun fi =>
             DiskCovering.N30.Lower.Energy.HermitianObstruction.cycleAreaTerms (N := N) (-((leaf.orientW.getD fi 0 : ℚ) / (leaf.den : ℚ)))
               [cert.B + (cert.faces.getD fi (0, 0, 0)).1,
                cert.B + (cert.faces.getD fi (0, 0, 0)).2.1,
                cert.B + (cert.faces.getD fi (0, 0, 0)).2.2]) ≤ 0 := by
        split_ifs with hemp
        · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
        · rw [hschur_eval_flatMap]
          have hokO : leaf.orientW.size = cert.faces.size ∧
              ∀ (i : Nat) (_hi : i < leaf.orientW.size), 0 ≤ leaf.orientW[i] := by
            rcases Bool.or_eq_true_iff.mp hOriOk with h | h
            · exact absurd h hemp
            · simpa [Bool.and_eq_true, List.all_eq_true] using h
          refine list_sum_nonpos _ fun x hx => ?_
          rcases List.mem_map.mp hx with ⟨fi, hfi, rfl⟩
          have hfiF : fi < cert.faces.size := List.mem_range.mp hfi
          have hfget : cert.faces.getD fi (0, 0, 0) = cert.faces[fi] := by simp [Array.getD, hfiF]
          have hvb := hfaces _ (Array.getElem_mem_toList hfiF)
          rw [hfget]; rcases htri : cert.faces[fi] with ⟨u, v, w⟩
          rw [htri] at hvb; dsimp only at hvb ⊢
          rw [cycleAreaTerms_eval_tri R.z _ (by omega) (by omega) (by omega)]
          have hwoNN : 0 ≤ leaf.orientW.getD fi 0 := by
            have hfiO : fi < leaf.orientW.size := hokO.1.symm ▸ hfiF
            have hget : leaf.orientW.getD fi 0 = leaf.orientW[fi] := by simp [Array.getD, hfiO]
            rw [hget]; exact hokO.2 fi hfiO
          have hor := R.face_orient_nonneg ⟨fi, hfiF⟩
          simp only [Fin.getElem_fin, htri] at hor
          have hor0 := hor (by omega) (by omega) (by omega)
          push_cast
          have hneg : -((leaf.orientW.getD fi 0 : ℝ) / (leaf.den : ℝ)) ≤ 0 :=
            neg_nonpos.mpr (div_nonneg (by exact_mod_cast hwoNN) hdQpos.le)
          nlinarith only [hneg, hor0]
      -- 7. Ordered-anchor phase terms
      have h7 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (leaf.arcRows.flatMap fun r =>
            let aq : ℚ := (r.a : ℚ) / sQ
            let bq : ℚ := (r.b : ℚ) / sQ
            match mkFin? N r.i, mkFin? N r.j with
            | some fi, some fj =>
              [(-(aq / 2), .norm fi), (-(aq / 2), .norm fj), (aq / 2, .rod fi fj), (-bq, .cross fi fj)]
            | _, _ => []) ≤ -(arcCred : ℝ) / (leaf.arcScale : ℝ) := by
        have hokRows := angularFormCredit_rows_ok ops hArc
        rw [hschur_eval_flatMap]
        have heq_rows : ∀ (rs : List ArcRow), (∀ r ∈ rs, r.i < r.j ∧ r.j < cert.B) →
            (rs.map fun r => DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
              (let aq : ℚ := (r.a : ℚ) / sQ
               let bq : ℚ := (r.b : ℚ) / sQ
               match mkFin? N r.i, mkFin? N r.j with
               | some fi, some fj =>
                 [(-(aq / 2), .norm fi), (-(aq / 2), .norm fj), (aq / 2, .rod fi fj), (-bq, .cross fi fj)]
               | _, _ => [])).sum =
            -((rs.map fun r =>
              (r.a : ℝ) * Real.cos (liftedAngle R r.j - liftedAngle R r.i) +
              (r.b : ℝ) * Real.sin (liftedAngle R r.j - liftedAngle R r.i)).sum) / (leaf.arcScale : ℝ) := by
          intro rs; induction rs with
          | nil => intro _; simp
          | cons r rest ih =>
            intro hrs; have hr := hrs r (by simp)
            have hi : r.i < cert.B := hr.1.trans hr.2
            have hj : r.j < cert.B := hr.2
            simp only [List.map_cons, List.sum_cons, ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))]
            simp only [mkFin?, show r.i < N by omega, show r.j < N by omega, ↓reduceDIte,
              DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, Atom.eval]
            have hpi := R.anchor_polar ⟨r.i, hi⟩
            have hpj := R.anchor_polar ⟨r.j, hj⟩
            have hident :
                (-(((r.a : ℝ) / (leaf.arcScale : ℝ)) / 2)) * sqNorm (R.z ⟨r.i, by omega⟩) +
                (-(((r.a : ℝ) / (leaf.arcScale : ℝ)) / 2)) * sqNorm (R.z ⟨r.j, by omega⟩) +
                (((r.a : ℝ) / (leaf.arcScale : ℝ)) / 2) * sqDist (R.z ⟨r.i, by omega⟩) (R.z ⟨r.j, by omega⟩) +
                (-((r.b : ℝ) / (leaf.arcScale : ℝ))) * cross (R.z ⟨r.i, by omega⟩) (R.z ⟨r.j, by omega⟩) =
                -((r.a : ℝ) * Real.cos (liftedAngle R r.j - liftedAngle R r.i) +
                  (r.b : ℝ) * Real.sin (liftedAngle R r.j - liftedAngle R r.i)) / (leaf.arcScale : ℝ) := by
              rw [hpi, hpj]; unfold sqNorm sqDist cross liftedAngle
              have hcos := Real.cos_sub (R.phase + prefixSum R.g r.j) (R.phase + prefixSum R.g r.i)
              have hsin := Real.sin_sub (R.phase + prefixSum R.g r.j) (R.phase + prefixSum R.g r.i)
              have harg : (R.phase + prefixSum R.g r.j) - (R.phase + prefixSum R.g r.i) =
                  prefixSum R.g r.j - prefixSum R.g r.i := by ring
              rw [harg] at hcos hsin; rw [hcos, hsin]; ring
            push_cast [sQ]; simp only [add_zero]; rw [neg_add, add_div]; linarith only [hident]
        rw [heq_rows leaf.arcRows hokRows]
        simpa [neg_div] using div_le_div_of_nonneg_right (neg_le_neg harc) hsQpos.le
      -- 8. Radial caps
      have h8W : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (if leaf.capWW.isEmpty then []
           else (List.range cert.faces.size).filterMap fun fi =>
             let wv : ℚ := (leaf.capWW.getD fi 0 : ℚ) / dQ
             if wv == 0 then none
             else match mkFin? N (cert.B + cert.n + fi) with | some a => some (wv, .norm a) | none => none) ≤
          (leaf.capWW.toList.sum : ℝ) / (leaf.den : ℝ) := by
        split_ifs with hemp
        · have hnil : leaf.capWW.toList = [] :=
            List.eq_nil_of_length_eq_zero (by simpa using Array.isEmpty_iff_size_eq_zero.mp hemp)
          simp [hnil, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
        · rw [hschur_eval_filterMap]
          have hokW : leaf.capWW.size = cert.faces.size ∧
              ∀ (i : Nat) (_hi : i < leaf.capWW.size), 0 ≤ leaf.capWW[i] := by
            rcases Bool.or_eq_true_iff.mp hCapWOk with h | h
            · exact absurd h hemp
            · simpa [Bool.and_eq_true, List.all_eq_true] using h
          have hsumW : (leaf.capWW.toList.sum : ℝ) / (leaf.den : ℝ) =
              ((List.range cert.faces.size).map fun fi => (leaf.capWW.getD fi 0 : ℝ) / (leaf.den : ℝ)).sum := by
            rw [array_toList_sum_eq leaf.capWW cert.faces.size hokW.1]
            have hdiv : ∀ l : List Nat, ((l.map fun fi => (leaf.capWW.getD fi 0 : ℝ)).sum) / (leaf.den : ℝ) =
                (l.map fun fi => (leaf.capWW.getD fi 0 : ℝ) / (leaf.den : ℝ)).sum := fun l => by
              induction l with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons, add_div, ih]
            exact hdiv _
          rw [hsumW]
          refine list_map_sum_le (List.range cert.faces.size) _ _ fun fi hfi => ?_
          have hfiF : fi < cert.faces.size := List.mem_range.mp hfi
          have hwNN : 0 ≤ leaf.capWW.getD fi 0 := by
            have hfiW : fi < leaf.capWW.size := hokW.1.symm ▸ hfiF
            have hget : leaf.capWW.getD fi 0 = leaf.capWW[fi] := by simp [Array.getD, hfiW]
            rw [hget]; exact hokW.2 fi hfiW
          dsimp only; split_ifs with h0
          · exact div_nonneg (by exact_mod_cast hwNN) hdQpos.le
          · simp only [mkFin?, show cert.B + cert.n + fi < N by omega, ↓reduceDIte, Atom.eval,
              dQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
            have hwR : (0 : ℝ) ≤ (leaf.capWW.getD fi 0 : ℝ) / (leaf.den : ℝ) :=
              div_nonneg (by exact_mod_cast hwNN) hdQpos.le
            simpa only [mul_one] using mul_le_mul_of_nonneg_left (R.witness_norm_le ⟨fi, hfiF⟩) hwR
      have h8C : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (leafCapCTerms cert.n cert.B N dQ leaf.capCW) ≤
          ((leaf.capCW.toList.sum : ℝ) / (leaf.den : ℝ)) * (1 - R.r ^ 2) := by
        unfold leafCapCTerms
        split_ifs with hemp
        · have hnil : leaf.capCW.toList = [] :=
            List.eq_nil_of_length_eq_zero (by simpa using Array.isEmpty_iff_size_eq_zero.mp hemp)
          simp [hnil, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
        · rw [hschur_eval_filterMap]
          have hokC : leaf.capCW.size = cert.n ∧
              ∀ (i : Nat) (_hi : i < leaf.capCW.size), 0 ≤ leaf.capCW[i] := by
            rcases Bool.or_eq_true_iff.mp hCapCOk with h | h
            · exact absurd h hemp
            · simpa [Bool.and_eq_true, List.all_eq_true] using h
          have hsumC : ((leaf.capCW.toList.sum : ℝ) / (leaf.den : ℝ)) * (1 - R.r ^ 2) =
              ((List.range cert.n).map fun vi =>
                ((leaf.capCW.getD vi 0 : ℝ) / (leaf.den : ℝ)) * (1 - R.r ^ 2)).sum := by
            rw [array_toList_sum_eq leaf.capCW cert.n hokC.1]
            have hdiv : ∀ l : List Nat, (((l.map fun vi => (leaf.capCW.getD vi 0 : ℝ)).sum) / (leaf.den : ℝ)) * (1 - R.r ^ 2) =
                (l.map fun vi => ((leaf.capCW.getD vi 0 : ℝ) / (leaf.den : ℝ)) * (1 - R.r ^ 2)).sum := fun l => by
              induction l with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons, add_div, add_mul, ih]
            exact hdiv _
          rw [hsumC]
          refine list_map_sum_le (List.range cert.n) _ _ fun vi hvi => ?_
          have hviN : vi < cert.n := List.mem_range.mp hvi
          have hwNN : 0 ≤ leaf.capCW.getD vi 0 := by
            have hviC : vi < leaf.capCW.size := hokC.1.symm ▸ hviN
            have hget : leaf.capCW.getD vi 0 = leaf.capCW[vi] := by simp [Array.getD, hviC]
            rw [hget]; exact hokC.2 vi hviC
          dsimp only; split_ifs with h0
          · exact mul_nonneg (div_nonneg (by exact_mod_cast hwNN) hdQpos.le) (by nlinarith only [R.r_le_U, R.r_pos, hU1])
          · simp only [mkFin?, show cert.B + vi < N by omega, ↓reduceDIte, Atom.eval,
              dQ, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
            exact mul_le_mul_of_nonneg_left (R.center_radial_wall ⟨vi, hviN⟩)
              (div_nonneg (by exact_mod_cast hwNN) hdQpos.le)
      -- 9. Tangents
      have h9 := leaf_tangents_bound R hBpos hBn hfaces hUpos hU1 hdQpos hTangOk
      -- 10. Delaunay cuts
      have h10 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (leafDelTerms cert.n cert.B N dQ cert.faces leaf.delCuts) ≤ 0 := by
        unfold leafDelTerms; rw [hschur_eval_flatMap]
        refine list_sum_nonpos _ fun x hx => ?_
        rcases List.mem_map.mp hx with ⟨dc, hdc, rfl⟩
        rcases hDelOk dc hdc with ⟨⟨⟨hfiF, hcxN⟩, hwNN⟩, _⟩
        split_ifs with hw0
        · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
        · have hvb := hfaces _ (Array.getElem_mem_toList hfiF)
          rcases htri : cert.faces[dc.faceIdx] with ⟨u, v, w⟩
          rw [htri] at hvb; dsimp only at hvb ⊢
          rw [show cert.faces.getInternal dc.faceIdx hfiF = (u, v, w) from htri]
          dsimp only; rw [eval_append, eval_append, eval_append]
          simp only [mkFin?, show cert.B + cert.n + dc.faceIdx < N by omega,
            show cert.B + u < N by omega, show cert.B + v < N by omega,
            show cert.B + w < N by omega, show cert.B + dc.center < N by omega,
            ↓reduceDIte, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, Atom.eval, add_zero]
          have hfeq := R.face_rod_eq ⟨dc.faceIdx, hfiF⟩
          have hfemp := R.face_empty_circle ⟨dc.faceIdx, hfiF⟩ ⟨dc.center, hcxN⟩
          simp only [Fin.getElem_fin, htri] at hfeq hfemp
          have hcut := del_cut_nonpos (w := (dc.weight : ℝ) / (leaf.den : ℝ))
            (div_nonneg (by exact_mod_cast hwNN) hdQpos.le)
            (hfeq (by omega) (by omega) (by omega)).1
            (hfeq (by omega) (by omega) (by omega)).2
            (hfemp (by omega) (by omega))
          push_cast [dQ]; linarith
      -- 11. Anchor Voronoi cuts
      have h11 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (leafAvorTerms cert.B N dQ leaf.avorCuts) ≤ 0 := by
        unfold leafAvorTerms; rw [hschur_eval_flatMap]
        refine list_sum_nonpos _ fun x hx => ?_
        rcases List.mem_map.mp hx with ⟨ac, hac, rfl⟩
        rcases hAvorOk ac hac with ⟨⟨⟨⟨haB, hcxN⟩, hwNN⟩, _⟩, _⟩
        split_ifs with hw0
        · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]
        · have hmod : (ac.anchor + 1) % cert.B < cert.B := Nat.mod_lt _ hBpos
          rw [eval_append, eval_append]
          simp only [mkFin?, show ac.anchor < N by omega,
            show cert.B + ac.anchor < N by omega, show cert.B + (ac.anchor + 1) % cert.B < N by omega,
            show cert.B + ac.center < N by omega,
            ↓reduceDIte, DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, Atom.eval, add_zero]
          have hcut := avor_cut_nonpos (w := (ac.weight : ℝ) / (leaf.den : ℝ))
            (div_nonneg (by exact_mod_cast hwNN) hdQpos.le)
            (R.anchor_rod_eq ⟨ac.anchor, haB⟩ (by dsimp; omega) (by dsimp; omega))
            (R.anchor_voronoi ⟨ac.anchor, haB⟩ ⟨ac.center, hcxN⟩ (by dsimp; omega) (by dsimp; omega))
          push_cast [dQ]; linarith
      have htotal : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          (DiskCovering.N30.Lower.Energy.HermitianObstruction.buildLeafTerms cert.n cert.B cert.K cert.faces leaf) ≤
          (((List.range cert.B).foldl (fun acc j =>
            acc + leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0) 0 : Int) : ℝ) / (leaf.den : ℝ) * R.r ^ 2 +
          (((List.range cert.faces.size).foldl (fun acc fi =>
            acc + leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
              leaf.faceRodW.getD (3 * fi + 2) 0) 0 : Int) : ℝ) / (leaf.den : ℝ) * R.r ^ 2 +
          (leaf.ancDiag.toList.sum : ℝ) / (leaf.den : ℝ) +
          (-(targetLo : ℝ)) +
          ((leaf.muO : ℝ) / (leaf.den : ℝ)) * (((2 * cert.n - cert.B - 2 : Nat) : ℝ) * (a0HiQ : ℝ)) * R.r ^ 2 +
          ((leaf.nuS : ℝ) / (leaf.den : ℝ)) * (((2 * (cert.n - cert.B) - cert.K - 2 : Nat) : ℝ) * (a0HiQ : ℝ)) * R.r ^ 2 +
          (0 : ℝ) +
          (-(arcCred : ℝ) / (leaf.arcScale : ℝ)) +
          (leaf.capWW.toList.sum : ℝ) / (leaf.den : ℝ) +
          ((leaf.capCW.toList.sum : ℝ) / (leaf.den : ℝ)) * (1 - R.r ^ 2) +
          (-((cert.U : ℝ) ^ 2 * ((leaf.tangents.foldl (fun acc tg =>
            let (a_h, _) := DiskCovering.N30.Lower.Energy.HermitianObstruction.tangentParams cert.U tg
            acc + (tg.weight : ℚ) * a_h) 0 : ℚ) : ℝ)) / (leaf.den : ℝ)) +
          (0 : ℝ) + (0 : ℝ) := by
        unfold DiskCovering.N30.Lower.Energy.HermitianObstruction.buildLeafTerms
        simp only [eval_append]
        have hreord : ∀ a1 a2 a3 a4A a5O a5S a6 a4C a7 a8W a8C a9 a10 a11 : ℝ,
            a1 + a2 + a3 + a4A + a5O + a5S + a6 + a4C + a7 + a8W + a8C + a9 + a10 + a11 =
            a1 + a2 + a3 + (a4A + a4C) + a5O + a5S + a6 + a7 + a8W + a8C + a9 + a10 + a11 := by
          intros; ring
        rw [hreord]
        refine add_le_add ?_ h11
        refine add_le_add ?_ h10
        refine add_le_add ?_ h9
        refine add_le_add ?_ (h8C.trans (by linarith only))
        refine add_le_add ?_ h8W
        refine add_le_add ?_ h7
        refine add_le_add ?_ h6
        refine add_le_add ?_ h5S
        refine add_le_add ?_ h5O
        refine add_le_add ?_ h4
        refine add_le_add ?_ h3.le
        exact add_le_add h1 h2
      have hr2_le : R.r ^ 2 ≤ (cert.U : ℝ) ^ 2 := by
        rw [pow_two, pow_two]; exact mul_self_le_mul_self R.r_pos.le R.r_le_U
      simp only [mkRat_zero_one, ratOfInt_eq, ratOfNat_eq, a0HiQ_native_eq, ratDiv_eq,
        tangentParams_eq] at hr2NN hmargin
      have htp_eq : (fun acc (tg : FootprintTangent) =>
            let (a_h, _) := DiskCovering.N30.Lower.Energy.HermitianObstruction.tangentParams cert.U tg
            acc + (tg.weight : ℚ) * a_h) =
          (fun acc (tg : FootprintTangent) =>
            acc + (tg.weight : ℚ) * (DiskCovering.N30.Lower.Energy.HermitianObstruction.tangentParams cert.U tg).1) := rfl
      rw [htp_eq] at htotal
      have hr2CoeffR := Rat.cast_nonneg (K := ℝ).mpr hr2NN
      have hmarginR := Rat.cast_lt (K := ℝ).mpr hmargin
      simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_div,
        Rat.cast_intCast, Rat.cast_natCast, Int.cast_add] at hr2CoeffR hmarginR
      have hr2_mono := mul_le_mul_of_nonneg_left hr2_le (div_nonneg hr2CoeffR hdQpos.le)
      have halg : ∀ (a b c d e f g h i j k l m cw u2 td : ℝ),
          a / d * e + b / d * e + c / d + (-f) + g / d * h * e + i / d * j * e + 0 + (-k / l) +
            m / d + cw / d * (1 - e) + (-(u2 * td) / d) + 0 + 0 =
          ((a + b + (g * h + i * j) - cw) / d) * e - ((a + b + (g * h + i * j) - cw) / d) * u2 +
          (((u2 * (a + b + (g * h + i * j) - cw - td) + (m + cw + c)) / d - k / l) - f) := by
        intros; ring
      have hcomb_eq := halg
        (((List.range cert.B).foldl (fun acc j =>
          acc + leaf.ancRodW.getD (2 * j) 0 + leaf.ancRodW.getD (2 * j + 1) 0) 0 : Int) : ℝ)
        (((List.range cert.faces.size).foldl (fun acc fi =>
          acc + leaf.faceRodW.getD (3 * fi) 0 + leaf.faceRodW.getD (3 * fi + 1) 0 +
            leaf.faceRodW.getD (3 * fi + 2) 0) 0 : Int) : ℝ)
        (leaf.ancDiag.toList.sum : ℝ) (leaf.den : ℝ) (R.r ^ 2) (targetLo : ℝ)
        (leaf.muO : ℝ) (((2 * cert.n - cert.B - 2 : Nat) : ℝ) * (a0HiQ : ℝ))
        (leaf.nuS : ℝ) (((2 * (cert.n - cert.B) - cert.K - 2 : Nat) : ℝ) * (a0HiQ : ℝ))
        (arcCred : ℝ) (leaf.arcScale : ℝ) (leaf.capWW.toList.sum : ℝ)
        (leaf.capCW.toList.sum : ℝ) ((cert.U : ℝ) ^ 2)
        ((leaf.tangents.foldl (fun acc tg =>
          acc + (tg.weight : ℚ) * (DiskCovering.N30.Lower.Energy.HermitianObstruction.tangentParams cert.U tg).1) 0 : ℚ) : ℝ)
      have hu_sq : (cert.U : ℝ) * (cert.U : ℝ) = (cert.U : ℝ) ^ 2 := (pow_two _).symm
      rw [hu_sq] at hmarginR
      linarith only [heval_nn, htotal, hr2_mono, hmarginR, hcomb_eq]

theorem checkHermitianTree_sound (ops : IvOps) (hops : ops.Sound)
    {cert : HermitianCert} (R : HermitianRealization cert)
    (hB3 : 3 ≤ cert.B) (hBn : cert.B < cert.n) (hK3 : 3 ≤ cert.K) (hKn : cert.K < cert.n - cert.B)
    (hFcnt : cert.faces.size = 2 * cert.n - cert.B - 2)
    (hfaces : ∀ f ∈ cert.faces.toList, f.1 < cert.n ∧ f.2.1 < cert.n ∧ f.2.2 < cert.n)
    (hUpos : 0 < (cert.U : ℝ)) (hUhalf : (cert.U : ℝ) < 1 / 2)
    (hcapSin : (cert.U : ℝ) < Real.sin (Real.pi * (cert.capTurn : ℝ)))
    (hcapTurn : 0 < (cert.capTurn : ℝ) ∧ (cert.capTurn : ℝ) < 1 / 2) :
    ∀ (tree : HermitianTree) (edges : List Edge),
      (∀ e ∈ edges, scaledAngle R e.target - scaledAngle R e.source ≤ (e.weight : ℝ)) →
      checkHermitianTree ops HermitianSchurNative.checkTerms cert.n cert.B cert.K cert.U cert.capTurn cert.faces
        (unitRods cert.n cert.B cert.faces) edges tree = true → False
  | .empty, edges, hedges, hchk => by
      have hbox : ∀ i j : Fin cert.B, scaledAngle R j.val - scaledAngle R i.val ≤ ((10 * angleScale : Int) : ℝ) := by
        intro i j
        have hi := liftedAngle_bounds R i.val; have hj := liftedAngle_bounds R j.val
        have hpi := Real.pi_lt_four; have ha : (0 : ℝ) < (angleScale : ℝ) := by norm_num [angleScale]
        unfold scaledAngle; push_cast; nlinarith
      have hdbm := DiskCovering.Exact.Root.IntegerDifferenceClosure.sound (B := cert.B) (10 * angleScale) edges
        (scaledAngle R) hbox hedges
      unfold checkHermitianTree at hchk
      rw [closeDBM_eq, dbmInfeasible_eq] at hchk
      rcases List.any_eq_true.mp hchk with ⟨j, _, hjneg⟩
      have hneg : (matrixGet (10 * angleScale) (DiskCovering.N30.Lower.Energy.HermitianObstruction.closeDBM cert.B edges) j j : ℝ) < 0 := by
        exact_mod_cast of_decide_eq_true hjneg
      have h0 := hdbm j j
      unfold DiskCovering.N30.Lower.Energy.HermitianObstruction.closeDBM at hneg
      linarith
  | .leaf data, edges, hedges, hchk => by
      have hbox : ∀ i j : Fin cert.B, scaledAngle R j.val - scaledAngle R i.val ≤ ((10 * angleScale : Int) : ℝ) := by
        intro i j
        have hi := liftedAngle_bounds R i.val; have hj := liftedAngle_bounds R j.val
        have hpi := Real.pi_lt_four; have ha : (0 : ℝ) < (angleScale : ℝ) := by norm_num [angleScale]
        unfold scaledAngle; push_cast; nlinarith
      have hdbm := DiskCovering.Exact.Root.IntegerDifferenceClosure.sound (B := cert.B) (10 * angleScale) edges
        (scaledAngle R) hbox hedges
      unfold checkHermitianTree at hchk
      dsimp only at hchk
      rw [closeDBM_eq, dbmInfeasible_eq] at hchk
      split_ifs at hchk with hinf
      · rcases List.any_eq_true.mp hinf with ⟨j, _, hjneg⟩
        have hneg : (matrixGet (10 * angleScale) (DiskCovering.N30.Lower.Energy.HermitianObstruction.closeDBM cert.B edges) j j : ℝ) < 0 := by
          exact_mod_cast of_decide_eq_true hjneg
        have h0 := hdbm j j
        unfold DiskCovering.N30.Lower.Energy.HermitianObstruction.closeDBM at hneg
        linarith
      · exact checkHermitianLeaf_sound ops hops R hB3 hBn hK3 hKn hFcnt hfaces hUpos hUhalf hcapSin hcapTurn hdbm hchk
  | .split a b cut left right, edges, hedges, hchk => by
      have hbox : ∀ i j : Fin cert.B, scaledAngle R j.val - scaledAngle R i.val ≤ ((10 * angleScale : Int) : ℝ) := by
        intro i j
        have hi := liftedAngle_bounds R i.val; have hj := liftedAngle_bounds R j.val
        have hpi := Real.pi_lt_four; have ha : (0 : ℝ) < (angleScale : ℝ) := by norm_num [angleScale]
        unfold scaledAngle; push_cast; nlinarith
      have hdbm := DiskCovering.Exact.Root.IntegerDifferenceClosure.sound (B := cert.B) (10 * angleScale) edges
        (scaledAngle R) hbox hedges
      unfold checkHermitianTree at hchk
      dsimp only at hchk
      rw [closeDBM_eq, dbmInfeasible_eq] at hchk
      split_ifs at hchk with hinf
      · rcases List.any_eq_true.mp hinf with ⟨j, _, hjneg⟩
        have hneg : (matrixGet (10 * angleScale) (DiskCovering.N30.Lower.Energy.HermitianObstruction.closeDBM cert.B edges) j j : ℝ) < 0 := by
          exact_mod_cast of_decide_eq_true hjneg
        have h0 := hdbm j j
        unfold DiskCovering.N30.Lower.Energy.HermitianObstruction.closeDBM at hneg
        linarith
      · simp only [Bool.and_eq_true] at hchk
        by_cases hcut : scaledAngle R b - scaledAngle R a ≤ (cut : ℝ)
        · refine checkHermitianTree_sound ops hops R hB3 hBn hK3 hKn hFcnt hfaces hUpos hUhalf hcapSin hcapTurn
            left (⟨a, b, cut⟩ :: edges) ?_ hchk.1.2
          intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact hcut
          · exact hedges e he'
        · refine checkHermitianTree_sound ops hops R hB3 hBn hK3 hKn hFcnt hfaces hUpos hUhalf hcapSin hcapTurn
            right (⟨b, a, -cut⟩ :: edges) ?_ hchk.2
          intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · push_cast; linarith
          · exact hedges e he'

/-- **Main Native Hermitian Obstruction Exclusion Theorem**: for ANY certified interval
backend `ops` (`ops.Sound`), `checkHermitianCert ops HermitianSchurNative.checkTerms cert = true`
excludes every geometric `HermitianRealization cert`. -/
theorem checkHermitianCert_excluded (ops : IvOps) (hops : ops.Sound) (cert : HermitianCert)
    (hchk : checkHermitianCert ops HermitianSchurNative.checkTerms cert = true)
    (R : HermitianRealization cert) :
    False := by
  unfold checkHermitianCert at hchk
  dsimp only at hchk
  split_ifs at hchk with hbad
  have hok : checkHermitianHeaderGuard ops cert = true := by
    simpa [Bool.not_eq_true'] using hbad
  unfold checkHermitianHeaderGuard at hok
  rw [mkRat_zero_one, mkRat_one_two, auditPlanarTriangulation_eq] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨_, hUposQ⟩, hUhalfQ⟩, hcapPosQ⟩, hcapHalfQ⟩, hcapSinInt⟩, haudit⟩, _⟩, _⟩
  unfold DiskCovering.N30.Lower.Energy.HermitianObstruction.auditPlanarTriangulation at haudit
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at haudit
  rcases haudit with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hB3, hBn⟩, hK3⟩, hKn⟩, hFcnt⟩, hfacesOk⟩, _⟩, _⟩, _⟩, _⟩
  have hfaces : ∀ f ∈ cert.faces.toList, f.1 < cert.n ∧ f.2.1 < cert.n ∧ f.2.2 < cert.n := by
    intro f hf; have h := hfacesOk f hf; exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2⟩
  have hUpos : (0 : ℝ) < (cert.U : ℝ) := by exact_mod_cast hUposQ
  have hUhalf : (cert.U : ℝ) < 1 / 2 := by
    have h : (cert.U : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hUhalfQ
    norm_num at h; exact h
  have hcapTurn : (0 : ℝ) < (cert.capTurn : ℝ) ∧ (cert.capTurn : ℝ) < 1 / 2 := by
    refine ⟨by exact_mod_cast hcapPosQ, ?_⟩
    have h : (cert.capTurn : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hcapHalfQ
    norm_num at h; exact h
  have hcapSin : (cert.U : ℝ) < Real.sin (Real.pi * (cert.capTurn : ℝ)) := by
    have hu := (FixedIv.ofRat_contains cert.U).2
    have hs := (hops.sin_contains (hops.mul_contains FixedIv.pi_contains
      (FixedIv.ofRat_contains cert.capTurn))).1
    have hlt : ((FixedIv.ofRat cert.U).hi : ℝ) / (S : ℝ) <
        ((ops.sin (ops.mul FixedIv.pi (FixedIv.ofRat cert.capTurn))).lo : ℝ) / (S : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hcapSinInt) S_pos_real
    linarith
  cases has : ops.asin (FixedIv.ofRat cert.U) with
  | none => simp [has] at hchk
  | some aIv =>
    simp only [has] at hchk
    have haCont := (hops.asin_contains (FixedIv.ofRat_contains cert.U) has).2
    have hcdiv := FixedIv.real_le_cdivPos (2 * aIv.hi * angleScale) S S_pos
    have hmul_eq : ((2 * aIv.hi * angleScale : Int) : ℝ) / (S : ℝ) =
        2 * ((aIv.hi : ℝ) / (S : ℝ)) * (angleScale : ℝ) := by push_cast; ring
    have haScale : (0 : ℝ) < (angleScale : ℝ) := by norm_num [angleScale]
    have hcapRad : 2 * Real.arcsin (cert.U : ℝ) * (angleScale : ℝ) ≤
        (cdivPos (2 * aIv.hi * angleScale) S : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haCont (by norm_num : (0 : ℝ) ≤ 2)) haScale.le
      linarith
    have hbase := baseDBMEdges_sound ops hops R (by omega) hBn hUpos hUhalf hfaces hcapRad
    exact checkHermitianTree_sound ops hops R hB3 hBn hK3 hKn hFcnt hfaces hUpos hUhalf hcapSin hcapTurn
      cert.tree _ hbase hchk

/-- Construct a `HermitianRealization cert` directly from `D: RadialStrictVoronoiCover 30 radius`
given only the combinatorial header guards (`auditPlanarTriangulation` and `checkWordMatchesFaces`). -/
def hermitianRealizationOfCoverOfGuard
    (D : RadialStrictVoronoiCover 30 radius)
    (cert : HermitianCert)
    (haudit : DiskCovering.N30.Lower.Energy.HermitianObstruction.auditPlanarTriangulation cert.n cert.B cert.K cert.faces = true)
    (hword : DiskCovering.N30.Lower.Energy.HermitianObstruction.checkWordMatchesFaces cert.B cert.K cert.word cert.faces = true)
    (hU : D.rho ≤ (cert.U : ℝ))
    (m : PhysicalOrientedTriangulationMatch D cert.n cert.B cert.faces) :
    HermitianRealization cert := by
  have haudit' := haudit
  unfold DiskCovering.N30.Lower.Energy.HermitianObstruction.auditPlanarTriangulation at haudit'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at haudit'
  rcases haudit' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hB3, hBn⟩, _⟩, _⟩, _⟩, hfacesOk⟩, _⟩, _⟩, _⟩, _⟩
  have hfacesVert : ∀ fi : Fin cert.faces.size,
      (cert.faces[fi]).1 < cert.n ∧ (cert.faces[fi]).2.1 < cert.n ∧ (cert.faces[fi]).2.2 < cert.n ∧
      (cert.faces[fi]).1 ≠ (cert.faces[fi]).2.1 ∧
      (cert.faces[fi]).2.1 ≠ (cert.faces[fi]).2.2 ∧
      (cert.faces[fi]).1 ≠ (cert.faces[fi]).2.2 := by
    intro fi
    have hf := hfacesOk _ (Array.getElem_mem_toList fi.isLt)
    simp only [bne_iff_ne] at hf
    exact ⟨hf.1.1.1.1.1, hf.1.1.1.1.2, hf.1.1.1.2, hf.1.1.2, hf.1.2, hf.2⟩
  let st : K5PhysicalState D := K5PhysicalState.ofCover D
  let d : Data D.B := dihedralTransportData D.B D.boundary.count_pos m.shift m.mirror
  have hd : d.Valid := dihedralTransportData_valid D.B D.boundary.count_pos m.shift m.mirror
  have hdRev : d.reverse = m.mirror := dihedralTransportData_reverse D.B D.boundary.count_pos m.shift m.mirror
  let fOf : Fin cert.faces.size → D.Face := fun fi =>
    let hv := hfacesVert fi
    Classical.choose (m.hFaceExists fi hv.1 hv.2.1 hv.2.2.1)
  have hfSpec : ∀ fi : Fin cert.faces.size,
      m.vMap ⟨(cert.faces[fi]).1, (hfacesVert fi).1⟩ ∈ (fOf fi).val ∧
      m.vMap ⟨(cert.faces[fi]).2.1, (hfacesVert fi).2.1⟩ ∈ (fOf fi).val ∧
      m.vMap ⟨(cert.faces[fi]).2.2, (hfacesVert fi).2.2.1⟩ ∈ (fOf fi).val ∧
      0 ≤ DiskCovering.Geometry.Rod.orient (reflect m.mirror (D.center (m.vMap ⟨(cert.faces[fi]).1, (hfacesVert fi).1⟩)))
                 (reflect m.mirror (D.center (m.vMap ⟨(cert.faces[fi]).2.1, (hfacesVert fi).2.1⟩)))
                 (reflect m.mirror (D.center (m.vMap ⟨(cert.faces[fi]).2.2, (hfacesVert fi).2.2.1⟩))) :=
    fun fi => Classical.choose_spec (m.hFaceExists fi (hfacesVert fi).1 (hfacesVert fi).2.1 (hfacesVert fi).2.2.1)
  let zPts : Fin (cert.B + cert.n + cert.faces.size) → Point := fun idx =>
    if h1 : idx.val < cert.B then
      reflect m.mirror (ofComplex (st.anchor (d.anchor ⟨idx.val, m.hB.symm ▸ h1⟩)))
    else if h2 : idx.val < cert.B + cert.n then
      reflect m.mirror (ofComplex (st.z (m.vMap ⟨idx.val - cert.B, by omega⟩)))
    else
      reflect m.mirror (ofComplex (st.wFace (fOf ⟨idx.val - cert.B - cert.n, by omega⟩)))
  have hzAnc : ∀ (j : Fin cert.B) (hj : j.val < cert.B + cert.n + cert.faces.size),
      zPts ⟨j.val, hj⟩ = reflect m.mirror (D.boundary.switch (d.anchor ⟨j.val, m.hB.symm ▸ j.isLt⟩)) := by
    intro j hj; dsimp [zPts]; simp only [j.isLt, ↓reduceDIte, st.anchor_eq, ofComplex_toComplex]
  have hzSite : ∀ (u : Fin cert.n) (hu : cert.B + u.val < cert.B + cert.n + cert.faces.size),
      zPts ⟨cert.B + u.val, hu⟩ = reflect m.mirror (D.center (m.vMap u)) := by
    intro u hu; dsimp [zPts]
    have hnot1 : ¬ cert.B + u.val < cert.B := by omega
    have h2 : cert.B + u.val < cert.B + cert.n := by omega
    simp only [hnot1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, st.z_eq, ofComplex_toComplex]
  have hzFace : ∀ (fi : Fin cert.faces.size) (hf : cert.B + cert.n + fi.val < cert.B + cert.n + cert.faces.size),
      zPts ⟨cert.B + cert.n + fi.val, hf⟩ = reflect m.mirror (D.witness (fOf fi)) := by
    intro fi hf; dsimp [zPts]
    have hnot1 : ¬ cert.B + cert.n + fi.val < cert.B := by omega
    have hnot2 : ¬ cert.B + cert.n + fi.val < cert.B + cert.n := by omega
    simp only [hnot1, hnot2, ↓reduceDIte, show cert.B + cert.n + fi.val - cert.B - cert.n = fi.val by omega,
      st.wFace_eq, ofComplex_toComplex]
  let gCert : Fin cert.B → ℝ := fun j => st.gapRad (d.gap ⟨j.val, m.hB.symm ▸ j.isLt⟩)
  let ph : ℝ := (d.sign : ℝ) * st.φ d.base
  let sitePt : Nat → Point := fun u =>
    if hu : u < cert.n then reflect m.mirror (D.center (m.vMap ⟨u, hu⟩)) else (0, 0)
  have hSiteArea : ∀ f ∈ cert.faces.toList,
      (cross (sitePt f.1) (sitePt f.2.1) + cross (sitePt f.2.1) (sitePt f.2.2) +
        cross (sitePt f.2.2) (sitePt f.1)) / 2 ≤ A0 * D.rho ^ 2 := by
    intro f hf
    rcases List.mem_iff_getElem.mp hf with ⟨idx, hidx, rfl⟩
    have hfi : idx < cert.faces.size := by simpa using hidx
    let fi : Fin cert.faces.size := ⟨idx, hfi⟩
    have hv := hfacesVert fi; have hsp := hfSpec fi
    have hget : cert.faces.toList[idx]'hidx = cert.faces[fi] := by simp [fi]
    rw [hget]; simp only [sitePt, hv.1, hv.2.1, hv.2.2.1, ↓reduceDIte]; rw [← orient_eq_sum_cross]
    have habs : DiskCovering.Geometry.Rod.orient (reflect m.mirror (D.center (m.vMap ⟨(cert.faces[fi]).1, hv.1⟩)))
        (reflect m.mirror (D.center (m.vMap ⟨(cert.faces[fi]).2.1, hv.2.1⟩)))
        (reflect m.mirror (D.center (m.vMap ⟨(cert.faces[fi]).2.2, hv.2.2.1⟩))) =
        |DiskCovering.Geometry.Rod.orient (D.center (m.vMap ⟨(cert.faces[fi]).1, hv.1⟩))
                (D.center (m.vMap ⟨(cert.faces[fi]).2.1, hv.2.1⟩))
                (D.center (m.vMap ⟨(cert.faces[fi]).2.2, hv.2.2.1⟩))| := by
      rw [← abs_of_nonneg hsp.2.2.2, orient_reflect]; cases m.mirror <;> simp
    rw [habs]
    exact face_orient_half_le_A0 D (fOf fi)
      (m.vMap.injective.ne (fun h => hv.2.2.2.1 (congrArg Fin.val h)))
      (m.vMap.injective.ne (fun h => hv.2.2.2.2.1 (congrArg Fin.val h)))
      (m.vMap.injective.ne (fun h => hv.2.2.2.2.2 (congrArg Fin.val h)))
      hsp.1 hsp.2.1 hsp.2.2.1
  have hAncOwnerRods : ∀ (j : Fin cert.B),
      let a := d.anchor ⟨j.val, m.hB.symm ▸ j.isLt⟩
      let o0 := m.vMap ⟨j.val, by omega⟩
      let o1 := m.vMap ⟨(j.val + 1) % cert.B, Nat.lt_trans (Nat.mod_lt _ (by omega)) hBn⟩
      sqDist (D.boundary.switch a) (D.center o0) = sqDist (D.boundary.switch a) (D.center o1) ∧
      sqDist (D.boundary.switch a) (D.center o0) ≤ D.rho ^ 2 ∧
      ∀ x : Fin D.m, sqDist (D.boundary.switch a) (D.center o0) ≤ sqDist (D.boundary.switch a) (D.center x) := by
    intro j
    let jD : Fin D.B := ⟨j.val, m.hB.symm ▸ j.isLt⟩
    have ho0 : m.vMap ⟨j.val, by omega⟩ =
        D.boundary.owner (dihedralOwnerIdx D.B D.boundary.count_pos m.shift m.mirror jD) := m.hBound j (by omega)
    have ho1 : m.vMap ⟨(j.val + 1) % cert.B, Nat.lt_trans (Nat.mod_lt _ (by omega)) hBn⟩ =
        D.boundary.owner (dihedralOwnerIdx D.B D.boundary.count_pos m.shift m.mirror
          ⟨(jD.val + 1) % D.B, Nat.mod_lt _ D.boundary.count_pos⟩) := by
      have h := m.hBound ⟨(j.val + 1) % cert.B, Nat.mod_lt _ (by omega)⟩
        (Nat.lt_trans (Nat.mod_lt _ (by omega)) hBn)
      convert h using 2; apply Fin.ext; simp [jD, m.hB]
    rw [ho0, ho1]
    cases hmir : m.mirror
    · have hinc := dihedral_anchor_incidence_false D m.shift jD
      dsimp only [d]; rw [hmir, ← hinc.1, ← hinc.2]
      exact ⟨D.boundary.switch_equidistant _, (D.anchor_rods _).2, fun x => (D.boundary.switch_cells _).1.2 x⟩
    · have hinc := dihedral_anchor_incidence_true D m.shift jD
      dsimp only [d]; rw [hmir, ← hinc.2, ← hinc.1]
      have heq := D.boundary.switch_equidistant ((dihedralTransportData D.B D.boundary.count_pos m.shift true).anchor jD)
      exact ⟨heq.symm, heq ▸ (D.anchor_rods _).2, fun x => heq ▸ (D.boundary.switch_cells _).1.2 x⟩
  refine
    { r := D.rho, r_pos := cover_rho_pos D, r_le_U := hU, z := zPts, g := gCert, phase := ph
      gap_nonneg := fun j => (st.gapRad_pos _).le
      gap_le_arcsin := fun j => gapRad_le_two_arcsin_rho D _
      gap_sum := ?_, anchor_polar := fun j => ?_, anchor_rod_eq := fun j hj1 hj2 => ?_
      anchor_rod_le := fun j hj1 => ?_, anchor_voronoi := fun j x hj1 hx => ?_
      face_rod_eq := fun fi => ?_, face_rod_le := fun fi => ?_, face_empty_circle := fun fi x => ?_
      face_orient_nonneg := fun fi => ?_, witness_norm_le := fun fi => ?_
      center_radial_wall := fun i => ?_, area_O_le := fun _ => ?_, area_S_le := fun hBKn => ?_ }
  · have hreidx : (∑ j : Fin cert.B, gCert j) = ∑ j : Fin D.B, st.gapRad (d.gap j) := by
      rw [← Equiv.sum_comp (finCongr m.hB)]; exact Finset.sum_congr rfl fun _ _ => rfl
    rw [hreidx, d.sum_gap hd, st.gapRad_sum]
  · rw [hzAnc j (by omega), ← hdRev]
    have htr := (st.anchor_cyclic_transport d hd).1 ⟨j.val, m.hB.symm ▸ j.isLt⟩
    rw [htr]
    have hpref : anglePrefix (fun k : Fin D.B => st.gapRad (d.gap k)) ⟨j.val, m.hB.symm ▸ j.isLt⟩ =
        prefixSum gCert j.val := by
      rw [← prefix_angle]; unfold prefixSum
      rw [← Equiv.sum_comp (finCongr m.hB)]; exact Finset.sum_congr rfl fun _ _ => rfl
    rw [hpref]; rfl
  · rw [hzAnc j (by omega), hzSite ⟨j.val, by omega⟩ hj1,
      hzSite ⟨(j.val + 1) % cert.B, Nat.lt_trans (Nat.mod_lt _ (by omega)) hBn⟩ hj2,
      sqDist_reflect, sqDist_reflect]
    exact (hAncOwnerRods j).1
  · rw [hzAnc j (by omega), hzSite ⟨j.val, by omega⟩ hj1, sqDist_reflect]
    exact (hAncOwnerRods j).2.1
  · rw [hzAnc j (by omega), hzSite ⟨j.val, by omega⟩ hj1, hzSite x hx, sqDist_reflect, sqDist_reflect]
    exact (hAncOwnerRods j).2.2 (m.vMap x)
  · have hv := hfacesVert fi; have hsp := hfSpec fi
    rcases htri : cert.faces[fi] with ⟨u, v, w⟩; simp only [htri] at hv hsp
    intro hu hv' hw'
    rw [hzFace fi (by omega), hzSite ⟨u, hv.1⟩ hu, hzSite ⟨v, hv.2.1⟩ hv',
      hzSite ⟨w, hv.2.2.1⟩ hw', sqDist_reflect, sqDist_reflect, sqDist_reflect]
    exact ⟨D.witness_equal_distance (fOf fi) hsp.1 hsp.2.1, D.witness_equal_distance (fOf fi) hsp.1 hsp.2.2.1⟩
  · have hv := hfacesVert fi; have hsp := hfSpec fi
    rcases htri : cert.faces[fi] with ⟨u, v, w⟩; simp only [htri] at hv hsp
    intro hu; rw [hzFace fi (by omega), hzSite ⟨u, hv.1⟩ hu, sqDist_reflect]
    exact D.witness_rods (fOf fi) hsp.1
  · have hv := hfacesVert fi; have hsp := hfSpec fi
    rcases htri : cert.faces[fi] with ⟨u, v, w⟩; simp only [htri] at hv hsp
    intro hu hx; rw [hzFace fi (by omega), hzSite ⟨u, hv.1⟩ hu, hzSite x hx, sqDist_reflect, sqDist_reflect]
    exact D.witness_empty_circle (fOf fi) hsp.1 (m.vMap x)
  · have hv := hfacesVert fi; have hsp := hfSpec fi
    rcases htri : cert.faces[fi] with ⟨u, v, w⟩; simp only [htri] at hv hsp
    intro hu hv' hw'
    rw [hzSite ⟨u, hv.1⟩ hu, hzSite ⟨v, hv.2.1⟩ hv', hzSite ⟨w, hv.2.2.1⟩ hw', ← orient_eq_sum_cross]
    linarith [hsp.2.2.2]
  · rw [hzFace fi (by omega), sqNorm_reflect]
    have hcap := st.cap_W_bound (fOf fi); rw [st.wFace_eq, complex_norm_sq_eq] at hcap; exact hcap.le
  · rw [hzSite i (by omega), sqNorm_reflect]
    have hcap := st.cap_c_bound (m.vMap i); rw [st.z_eq, complex_norm_sq_eq] at hcap; linarith
  · have hsum : (∑ j : Fin cert.B,
        cross (zPts ⟨cert.B + j.val, by omega⟩)
          (zPts ⟨cert.B + (j.val + 1) % cert.B,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt (j.val + 1)
              (Nat.pos_of_ne_zero (by intro h; have := j.isLt; omega))) cert.B) (by omega)⟩)) =
        ∑ j : Fin cert.B, cross (sitePt j.val) (sitePt ((j.val + 1) % cert.B)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj1 : j.val < cert.n := by omega
      have hj2 : (j.val + 1) % cert.B < cert.n := Nat.lt_trans (Nat.mod_lt _ (by omega)) hBn
      rw [hzSite ⟨j.val, hj1⟩ (by omega), hzSite ⟨(j.val + 1) % cert.B, hj2⟩ (by omega)]
      simp [sitePt, hj1, hj2]
    rw [hsum]; exact audit_area_O_le haudit sitePt hSiteArea
  · have hsum : (∑ i : Fin cert.K,
        cross (zPts ⟨cert.B + cert.B + i.val, by omega⟩)
          (zPts ⟨cert.B + cert.B + (i.val + 1) % cert.K,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt (i.val + 1)
              (Nat.pos_of_ne_zero (by intro h; have := i.isLt; omega))) (cert.B + cert.B)) (by omega)⟩)) =
        ∑ i : Fin cert.K, cross (sitePt (cert.B + i.val)) (sitePt (cert.B + (i.val + 1) % cert.K)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi1 : cert.B + i.val < cert.n := by omega
      have hKpos : 0 < cert.K := Nat.pos_of_ne_zero (fun h => by have := i.isLt; omega)
      have hi2 : cert.B + (i.val + 1) % cert.K < cert.n := by have := Nat.mod_lt (i.val + 1) hKpos; omega
      have h1 : zPts ⟨cert.B + cert.B + i.val, by omega⟩ = zPts ⟨cert.B + (cert.B + i.val), by omega⟩ := by
        congr 1; apply Fin.ext; dsimp; omega
      have h2 : zPts ⟨cert.B + cert.B + (i.val + 1) % cert.K,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt (i.val + 1)
              (Nat.pos_of_ne_zero (by intro h; have := i.isLt; omega))) (cert.B + cert.B)) (by omega)⟩ =
          zPts ⟨cert.B + (cert.B + (i.val + 1) % cert.K), by omega⟩ := by
        congr 1; apply Fin.ext; dsimp; omega
      rw [h1, h2, hzSite ⟨cert.B + i.val, hi1⟩ (by omega), hzSite ⟨cert.B + (i.val + 1) % cert.K, hi2⟩ (by omega)]
      simp [sitePt, hi1, hi2]
    rw [hsum]; exact audit_area_S_le haudit hword sitePt hSiteArea

theorem k5_native_hermitian_direct_excluded (ops : IvOps) (hops : ops.Sound)
    (D : RadialStrictVoronoiCover 30 radius) (cert : HermitianCert)
    (hchk : checkHermitianCert ops HermitianSchurNative.checkTerms cert = true)
    (hU : D.rho ≤ (cert.U : ℝ))
    (m : PhysicalOrientedTriangulationMatch D cert.n cert.B cert.faces) :
    False := by
  have hHdr : checkHermitianHeaderGuard ops cert = true := by
    unfold checkHermitianCert at hchk; dsimp only at hchk
    split_ifs at hchk with hbad; simpa [Bool.not_eq_true'] using hbad
  unfold checkHermitianHeaderGuard at hHdr
  rw [auditPlanarTriangulation_eq, checkWordMatchesFaces_eq] at hHdr
  simp only [Bool.and_eq_true] at hHdr
  exact checkHermitianCert_excluded ops hops cert hchk
    (hermitianRealizationOfCoverOfGuard D cert hHdr.1.1.2 hHdr.1.2 hU m)

theorem k5_native_hermitian_excluded (ops : IvOps) (hops : ops.Sound)
    (D : RadialStrictVoronoiCover 30 radius) (cert : HermitianCert)
    (hchk : checkHermitianCert ops HermitianSchurNative.checkTerms cert = true)
    (hU : D.rho ≤ (cert.U : ℝ))
    (m : PhysicalK1TriangulationMatch D cert.n cert.B cert.k1Faces) :
    False := by
  have hIso : DiskCovering.N30.Lower.Energy.HermitianObstruction.checkK1FaceIso cert.n cert.B cert.k1Faces cert.faces
      cert.isoShift cert.isoMirror cert.isoMap cert.isoInv = true := by
    unfold checkHermitianCert at hchk; dsimp only at hchk
    split_ifs at hchk with hbad
    have hHdr : checkHermitianHeaderGuard ops cert = true := by simpa [Bool.not_eq_true'] using hbad
    unfold checkHermitianHeaderGuard at hHdr
    rw [checkK1FaceIso_eq] at hHdr
    simp only [Bool.and_eq_true] at hHdr
    exact hHdr.2
  exact k5_native_hermitian_direct_excluded ops hops D cert hchk hU (m.transportViaK1Iso hIso)

theorem checkHermitianBundleFromArray_sound (ops : IvOps) (data : Array Int)
    (certs : Array HermitianCert) (cnt : Nat)
    (hdec : decodeHermitianBundle data = some certs)
    (hchk : checkHermitianBundleFromArray ops HermitianSchurNative.checkTerms data = some cnt) :
    certs.size = cnt ∧ 0 < cnt ∧
      ∀ cert ∈ certs.toList, checkHermitianCert ops HermitianSchurNative.checkTerms cert = true := by
  unfold checkHermitianBundleFromArray at hchk
  rw [hdec] at hchk
  dsimp only at hchk
  split_ifs at hchk with hok
  simp only [Option.some.injEq] at hchk
  subst hchk
  rw [allArray_eq_toList_all] at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hok
  have hpos : 0 < certs.size := by
    by_contra h0
    have hz : certs.size = 0 := by omega
    have hemp : certs.isEmpty = true := Array.isEmpty_iff_size_eq_zero.mpr hz
    rw [hemp] at hok; cases hok.1
  exact ⟨rfl, hpos, hok.2⟩

theorem checkHermitianBundleFromArray_exists (ops : IvOps) (data : Array Int) (cnt : Nat)
    (hchk : checkHermitianBundleFromArray ops HermitianSchurNative.checkTerms data = some cnt) :
    ∃ certs : Array HermitianCert,
      decodeHermitianBundle data = some certs ∧ certs.size = cnt ∧ 0 < cnt ∧
        ∀ cert ∈ certs.toList, checkHermitianCert ops HermitianSchurNative.checkTerms cert = true := by
  unfold checkHermitianBundleFromArray at hchk
  cases hdec : decodeHermitianBundle data with
  | none => simp [hdec] at hchk
  | some certs =>
    have hs := checkHermitianBundleFromArray_sound ops data certs cnt hdec (by
      unfold checkHermitianBundleFromArray; rw [hdec]; simpa [hdec] using hchk)
    exact ⟨certs, rfl, hs⟩

/-- **Payload-Parameterized K5 Hermitian Exclusion (`K1` Face-Isomorphism Bridge)**:
quantifies over an abstract `payload: CompactStream.Payload` so certificate shards
never inline large stream literals into theorem goal types. -/
theorem hermitian_payload_excluded (ops : IvOps) (hops : ops.Sound)
    (payload : Payload) (certs : Array HermitianCert) (cnt : Nat)
    (hdec : decodeHermitianPayload payload = some certs)
    (hchk : checkHermitianPayload ops payload = some cnt)
    (D : RadialStrictVoronoiCover 30 radius)
    (hMatch : ∃ cert ∈ certs.toList,
      D.rho ≤ (cert.U : ℝ) ∧ Nonempty (PhysicalK1TriangulationMatch D cert.n cert.B cert.k1Faces)) :
    False := by
  unfold decodeHermitianPayload at hdec
  unfold checkHermitianPayload at hchk
  cases hp : payload.decode with
  | none => simp [hp] at hdec
  | some data =>
    simp only [hp] at hdec hchk
    have hs := checkHermitianBundleFromArray_sound ops data certs cnt hdec hchk
    rcases hMatch with ⟨cert, hmem, hU, ⟨m⟩⟩
    exact k5_native_hermitian_excluded ops hops D cert (hs.2.2 cert hmem) hU m

theorem hermitian_payload_excluded_of_upperRadius (ops : IvOps) (hops : ops.Sound)
    (payload : Payload) (certs : Array HermitianCert) (cnt : Nat)
    (hdec : decodeHermitianPayload payload = some certs)
    (hchk : checkHermitianPayload ops payload = some cnt)
    (D : RadialStrictVoronoiCover 30 radius)
    (hMatch : ∃ cert ∈ certs.toList,
      upperRadius ≤ (cert.U : ℝ) ∧ Nonempty (PhysicalK1TriangulationMatch D cert.n cert.B cert.k1Faces)) :
    False := by
  rcases hMatch with ⟨cert, hmem, hU, hm⟩
  exact hermitian_payload_excluded ops hops payload certs cnt hdec hchk D
    ⟨cert, hmem, (rho_lt_upperRadius D).le.trans hU, hm⟩

theorem hermitian_payload_direct_excluded (ops : IvOps) (hops : ops.Sound)
    (payload : Payload) (certs : Array HermitianCert) (cnt : Nat)
    (hdec : decodeHermitianPayload payload = some certs)
    (hchk : checkHermitianPayload ops payload = some cnt)
    (D : RadialStrictVoronoiCover 30 radius)
    (hMatch : ∃ cert ∈ certs.toList,
      D.rho ≤ (cert.U : ℝ) ∧ Nonempty (PhysicalOrientedTriangulationMatch D cert.n cert.B cert.faces)) :
    False := by
  unfold decodeHermitianPayload at hdec
  unfold checkHermitianPayload at hchk
  cases hp : payload.decode with
  | none => simp [hp] at hdec
  | some data =>
    simp only [hp] at hdec hchk
    have hs := checkHermitianBundleFromArray_sound ops data certs cnt hdec hchk
    rcases hMatch with ⟨cert, hmem, hU, ⟨m⟩⟩
    exact k5_native_hermitian_direct_excluded ops hops D cert (hs.2.2 cert hmem) hU m

end

/-! ## Section 5: Native Schur-RLT Checker, Decoders & Soundness -/

@[inline] def kEntryQNative (B denK : Nat) (kTri : Array Int) (j k : Nat) : Rat :=
  mkRat (kEntryInt B kTri j k) denK

def anchorPermNat (B : Nat) (g : DihedralElem) (j : Nat) : Nat :=
  if g.reverse then (g.param % B + B - j) % B else (j + g.param) % B

def stepPermNat (B : Nat) (g : DihedralElem) (j : Nat) : Nat :=
  if g.reverse then (g.param % B + 2 * B - j - 1) % B else (j + g.param) % B

def buildQTerms (cert : SchurRLTCert) : HTerms :=
  let N := cert.B + (cert.n + cert.faces.size)
  let dY : Rat := ratOfNat cert.denY
  let ancRods : HTerms := (List.range cert.B).flatMap fun j =>
    let w0 := ratDiv (ratOfInt (cert.ancRodW.getD (2 * j) 0)) dY
    let w1 := ratDiv (ratOfInt (cert.ancRodW.getD (2 * j + 1) 0)) dY
    let t0 := if j < N && cert.B + j < N && w0 != mkRat 0 1 then [mkHTerm w0 1 j (cert.B + j)] else []
    let t1 := if j < N && cert.B + (j + 1) % cert.B < N && w1 != mkRat 0 1 then
      [mkHTerm w1 1 j (cert.B + (j + 1) % cert.B)] else []
    t0 ++ t1
  let faceRods : HTerms := (List.range cert.faces.size).flatMap fun fi =>
    let (u, v, w) := cert.faces.getD fi (0, 0, 0)
    let wf := cert.B + cert.n + fi
    let mkR (wtInt : Int) (c : Nat) : HTerms :=
      let wt := ratDiv (ratOfInt wtInt) dY
      if wf < N && cert.B + c < N && wt != mkRat 0 1 then [mkHTerm wt 1 wf (cert.B + c)] else []
    mkR (cert.faceRodW.getD (3 * fi) 0) u ++
    mkR (cert.faceRodW.getD (3 * fi + 1) 0) v ++
    mkR (cert.faceRodW.getD (3 * fi + 2) 0) w
  ancRods ++ faceRods

def buildKTerms (B denK : Nat) (kTri : Array Int) : HTerms :=
  let diagT : HTerms := (List.range B).filterMap fun j =>
    let rowSum : Rat := (List.range B).foldl (fun acc k => acc + kEntryQNative B denK kTri j k) (mkRat 0 1)
    if rowSum == mkRat 0 1 then none else some (mkHTerm rowSum 0 j 0)
  let offT : HTerms := (List.range B).flatMap fun j =>
    (List.range B).filterMap fun k =>
      if j < k then
        let kij := kEntryQNative B denK kTri j k
        if kij == mkRat 0 1 then none else some (mkHTerm (-kij) 1 j k)
      else none
  diagT ++ offT

def checkSchurBlock (checkTermsFn : Nat → List HTerm → Bool) (cert : SchurRLTCert) : Bool :=
  let N := cert.B + (cert.n + cert.faces.size)
  let priv : HTerms := (List.range (cert.n + cert.faces.size)).map fun i =>
    mkHTerm cert.privMargin 0 (cert.B + i) 0
  mkRat 0 1 < cert.privMargin &&
    checkTermsFn N (buildQTerms cert ++ scaleHTerms (mkRat (-1) 1) (buildKTerms cert.B cert.denK cert.kTri ++ priv))

def checkDihedralGroup (B : Nat) (kTri : Array Int) (symGroup : List DihedralElem)
    (symC0 : Array Int) : Option (List (Array Rat)) :=
  if B == 0 then none
  else if symGroup.isEmpty then
    if symC0.isEmpty then some [] else none
  else if symC0.size != B then none
  else
    let okParams := symGroup.all fun g => g.param < B
    let okKInv := symGroup.all fun g =>
      allIdx B fun j =>
        allIdx B fun k =>
          kEntryInt B kTri (anchorPermNat B g j) (anchorPermNat B g k) == kEntryInt B kTri j k
    let vecs := symGroup.map fun g => (List.range B).map (stepPermNat B g)
    let idVec := List.range B
    let okClosed := symGroup.all fun g1 =>
      symGroup.all fun g2 =>
        vecs.contains ((List.range B).map fun j => stepPermNat B g1 (stepPermNat B g2 j))
    if okParams && okKInv && vecs.contains idVec && okClosed then
      some <| symGroup.map fun g =>
        Array.ofFn fun i : Fin B =>
          let c0i := ratOfInt (symC0.getD i.val 0)
          match (List.range B).find? fun j => stepPermNat B g j == i.val with
          | some j => c0i - ratOfInt (symC0.getD j 0)
          | none => c0i
    else none

def qCosQuotientIv (ops : IvOps) (alpha xi : Rat) : Option FixedIv :=
  let diff := xi - alpha
  let aIv := ops.mul FixedIv.twoPi (FixedIv.ofRat alpha)
  if ratAbs diff ≤ mkRat 1 1000 then
    let h := ops.mul FixedIv.twoPi (FixedIv.ofRat diff)
    let h2 := ops.mul h h
    let h3 := ops.mul h2 h
    let h4 := ops.mul h3 h
    let h5 := ops.mul h4 h
    let ca := ops.cos aIv
    let sa := ops.sin aIv
    let val :=
      FixedIv.add (FixedIv.neg ca)
        (FixedIv.add (ops.mul (FixedIv.divPosInt sa 3) h)
          (FixedIv.add (ops.mul (FixedIv.divPosInt ca 12) h2)
            (FixedIv.add (ops.mul (FixedIv.divPosInt (FixedIv.neg sa) 60) h3)
              (FixedIv.add (ops.mul (FixedIv.divPosInt (FixedIv.neg ca) 360) h4)
                (ops.mul (FixedIv.divPosInt sa 2520) h5)))))
    let hAbsUb : Rat := ratOfInt 7 * ratAbs diff
    let h2u := hAbsUb * hAbsUb
    let remUb : Rat := mkRat 4 40320 * (h2u * h2u * h2u)
    let remIv := FixedIv.ofRat remUb
    some (FixedIv.add val ⟨-remIv.hi, remIv.hi⟩)
  else
    let xIv := ops.mul FixedIv.twoPi (FixedIv.ofRat xi)
    let h := ops.mul FixedIv.twoPi (FixedIv.ofRat diff)
    let num := FixedIv.scaleInt 2
      (FixedIv.add (FixedIv.sub (ops.cos xIv) (ops.cos aIv))
        (ops.mul h (ops.sin aIv)))
    ops.div num (ops.sq h)

def pairCurvatureLowerQ (ops : IvOps) (mode : CurvatureMode) (w alpha xiLo xiHi : Rat) : Option Rat :=
  if !(mkRat 0 1 ≤ xiLo && xiLo ≤ alpha && alpha ≤ xiHi && xiHi ≤ mkRat 1 1) then none
  else if w == mkRat 0 1 then some (mkRat 0 1)
  else
    match mode with
    | .signedTangent =>
      let cLo :=
        if xiHi ≤ mkRat 1 2 then fixedLoQ (ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat xiHi)))
        else if mkRat 1 2 ≤ xiLo then fixedLoQ (ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat xiLo)))
        else mkRat (-1) 1
      let cHi := max
        (fixedHiQ (ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat xiLo))))
        (fixedHiQ (ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat xiHi))))
      let k := -(w * mkRat 1 2)
      let m := if mkRat 0 1 ≤ k then k * cLo else k * cHi
      some (ratOfInt 2 * m)
    | .eq20 =>
      if w < mkRat 0 1 then
        let xiStar := min (max (mkRat 1 1 - alpha) xiLo) xiHi
        match qCosQuotientIv ops alpha xiStar with
        | none => none
        | some qIv => some (w * fixedHiQ qIv)
      else
        match qCosQuotientIv ops alpha xiLo, qCosQuotientIv ops alpha xiHi with
        | some qLo, some qHi => some (w * fixedLoQ ⟨min qLo.lo qHi.lo, max qLo.hi qHi.hi⟩)
        | _, _ => none

def leafLinVecs (B : Nat) (H : Rat) (extraCuts : List (Array Rat)) : Array (Array Rat) :=
  let v1 : List (Array Rat) := (List.range B).map fun i =>
    Array.ofFn fun j : Fin B => if j.val == i then mkRat 1 1 else mkRat 0 1
  let v2 : List (Array Rat) := (List.range B).map fun i =>
    Array.ofFn fun j : Fin B => if j.val == i then H - mkRat 1 1 else H
  (v1 ++ v2 ++ extraCuts).toArray

def buildRLTMat (B : Nat) (linVecs : Array (Array Rat)) (rltDen : Int)
    (triples : List RLTTriple) : Array (Array Rat) :=
  let dQ := ratOfInt rltDen
  let init := Array.replicate B (Array.replicate B (mkRat 0 1))
  triples.foldl (fun mat tr =>
    if tr.weight == 0 then mat
    else
      let wf := ratDiv (ratOfInt tr.weight) dQ
      let halfW := wf * mkRat 1 2
      let la := linVecs.getD tr.a #[]
      let lb := linVecs.getD tr.b #[]
      Array.ofFn fun i : Fin B =>
        let row := mat.getD i.val #[]
        let lai := la.getD i.val (mkRat 0 1)
        let lbi := lb.getD i.val (mkRat 0 1)
        Array.ofFn fun j : Fin B =>
          row.getD j.val (mkRat 0 1) +
            halfW * (lai * lb.getD j.val (mkRat 0 1) + lbi * la.getD j.val (mkRat 0 1))) init

def buildGRawMat (B : Nat) (pList : List (Nat × Nat × Rat × Rat × Rat)) : Array (Array Rat) :=
  let init := Array.replicate B (Array.replicate B (mkRat 0 1))
  pList.foldl (fun mat (ja, ka, _, _, cLo) =>
    Array.ofFn fun i : Fin B =>
      let row := mat.getD i.val #[]
      if ja ≤ i.val && i.val < ka then
        Array.ofFn fun j : Fin B =>
          if ja ≤ j.val && j.val < ka then row.getD j.val (mkRat 0 1) + cLo
          else row.getD j.val (mkRat 0 1)
      else row) init

def checkRLTLeaf (ops : IvOps) (checkSymFn : Nat → Array (Array Int) → Bool)
    (B denK : Nat) (kTri : Array Int) (H rhsTarget : Rat)
    (extraCuts : List (Array Rat)) (leaf : RLTLeaf B) : Bool :=
  if !(0 < leaf.u0Den && 0 < leaf.rltDen && 0 < leaf.qScale && leaf.u0Nums.size == B) then false
  else
    let okU0 := allArray leaf.u0Nums (0 ≤ ·) && leaf.u0Nums.toList.sum == leaf.u0Den
    let u0 : Array Rat := leaf.u0Nums.map fun x => mkRat x leaf.u0Den.toNat
    let okU0H := allArray u0 (· ≤ H)
    let linVecs := leafLinVecs B H extraCuts
    let mL := linVecs.size
    let okRLT := leaf.rltTriples.all fun tr => tr.a ≤ tr.b && tr.b < mL && 0 ≤ tr.weight
    if !(okU0 && okU0H && okRLT) then false
    else
      let pref := Array.ofFn fun k : Fin (B + 1) =>
        (List.range k.val).foldl (fun acc i => acc + u0.getD i (mkRat 0 1)) (mkRat 0 1)
      let pairs : List (Nat × Nat) :=
        (List.range B).flatMap fun j =>
          (List.range B).filterMap fun k => if j < k then some (j, k) else none
      let curvOpt := pairs.foldlM (fun acc (j, k) =>
        let w := ratOfInt 2 * kEntryQNative B denK kTri j k
        if w == mkRat 0 1 then some acc
        else
          let m := k - j
          let xiLo := max (mkRat 0 1) (mkRat 1 1 - ratOfNat (B - m) * H)
          let xiHi := min (ratOfNat m * H) (mkRat 1 1)
          let alpha := pref.getD k (mkRat 0 1) - pref.getD j (mkRat 0 1)
          match pairCurvatureLowerQ ops leaf.mode w alpha xiLo xiHi with
          | none => none
          | some cLo => some ((j, k, w, alpha, cLo) :: acc)) []
      match curvOpt with
      | none => false
      | some pList =>
        let twoPiSq := ops.mul FixedIv.twoPi FixedIv.twoPi
        let diagSum : Rat := (List.range B).foldl (fun acc jj => acc + kEntryQNative B denK kTri jj jj) (mkRat 0 1)
        let f0Iv := pList.foldl (fun acc (_, _, w, alpha, _) =>
          FixedIv.add acc (ops.mul (FixedIv.ofRat w)
            (ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha))))) (FixedIv.ofRat diagSum)
        let gIvArr := Array.ofFn fun t : Fin B =>
          pList.foldl (fun acc (ja, ka, w, alpha, _) =>
            if ja ≤ t.val && t.val < ka then
              let dphi := ops.mul (FixedIv.ofRat (-w))
                (ops.sin (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha)))
              FixedIv.add acc (ops.mul FixedIv.twoPi dphi)
            else acc) FixedIv.zero
        let gRaw := buildGRawMat B pList
        let gu0 := Array.ofFn fun i : Fin B =>
          let row := gRaw.getD i.val #[]
          (List.range B).foldl (fun acc j => acc + row.getD j (mkRat 0 1) * u0.getD j (mkRat 0 1)) (mkRat 0 1)
        let u0Gu0 : Rat := (List.range B).foldl (fun acc i =>
          acc + u0.getD i (mkRat 0 1) * gu0.getD i (mkRat 0 1)) (mkRat 0 1)
        let gDotU0 := (List.range B).foldl (fun acc i =>
          FixedIv.add acc (ops.mul (gIvArr.getD i FixedIv.zero)
            (FixedIv.ofRat (u0.getD i (mkRat 0 1))))) FixedIv.zero
        let cConstIv := FixedIv.add (FixedIv.sub f0Iv gDotU0)
          (ops.mul (FixedIv.ofRat (u0Gu0 * mkRat 1 2)) twoPiSq)
        let gLinArr := Array.ofFn fun i : Fin B =>
          FixedIv.sub (gIvArr.getD i FixedIv.zero)
            (ops.mul (FixedIv.ofRat (gu0.getD i (mkRat 0 1))) twoPiSq)
        let rMat := buildRLTMat B linVecs leaf.rltDen leaf.rltTriples
        let qS := ratOfInt leaf.qScale
        let tIv (i j : Nat) : FixedIv :=
          let rIJ := (rMat.getD i #[]).getD j (mkRat 0 1)
          let halfG := FixedIv.divPosInt (FixedIv.add (gLinArr.getD i FixedIv.zero) (gLinArr.getD j FixedIv.zero)) 2
          let halfQ := ops.mul (FixedIv.ofRat ((gRaw.getD i #[]).getD j (mkRat 0 1) * mkRat 1 2)) twoPiSq
          FixedIv.sub (FixedIv.add (FixedIv.add cConstIv halfG) halfQ) (FixedIv.ofRat (rhsTarget + rIJ))
        let s0Sym (i j : Nat) : Int :=
          let iv := if i ≤ j then tIv i j else tIv j i
          fdivPos ((iv.lo + iv.hi) / 2 * leaf.qScale + S / 2) S
        let mat := Array.ofFn fun i : Fin B =>
          let rowErr : Rat := (List.range B).foldl (fun acc j =>
            let iv := tIv i.val j
            let sF := ratOfInt (fdivPos ((iv.lo + iv.hi) / 2 * leaf.qScale + S / 2) S)
            acc + max (ratAbs (sF - fixedLoQ iv * qS)) (ratAbs (fixedHiQ iv * qS - sF))) (mkRat 0 1)
          let deb : Int := cdivPos rowErr.num (Int.ofNat rowErr.den) + 1
          Array.ofFn fun j : Fin B =>
            let base := s0Sym i.val j.val
            if i.val == j.val then base - deb else base
        checkSymFn B mat

def checkHyperplaneTree (ops : IvOps) (checkSymFn : Nat → Array (Array Int) → Bool)
    (B denK : Nat) (kTri : Array Int) (H rhsTarget : Rat)
    (cuts : List (Array Rat)) : HyperplaneTree B → Bool
  | .leaf data => checkRLTLeaf ops checkSymFn B denK kTri H rhsTarget cuts data
  | .split v tNum tDen left right =>
    v.size == B && 0 < tDen &&
    (let tQ := mkRat tNum tDen.toNat
     let cLeft := Array.ofFn fun i : Fin B => tQ - ratOfInt (v.getD i.val 0)
     let cRight := Array.ofFn fun i : Fin B => ratOfInt (v.getD i.val 0) - tQ
     checkHyperplaneTree ops checkSymFn B denK kTri H rhsTarget (cuts ++ [cLeft]) left &&
     checkHyperplaneTree ops checkSymFn B denK kTri H rhsTarget (cuts ++ [cRight]) right)

def checkSchurHeaderGuard (ops : IvOps) (cert : SchurRLTCert) : Bool :=
  let Fcnt := cert.faces.size
  let okHeader :=
    3 ≤ cert.B && cert.B < cert.n && 3 ≤ cert.K && cert.K < cert.n - cert.B &&
    Fcnt == 2 * cert.n - cert.B - 2 &&
    allArray cert.faces (fun (u, v, w) => u < cert.n && v < cert.n && w < cert.n) &&
    mkRat 0 1 < cert.U && cert.U < mkRat 1 2 &&
    mkRat 0 1 < cert.H && cert.H < mkRat 1 2 &&
    (FixedIv.ofRat cert.U).hi < (ops.sin (ops.mul FixedIv.pi (FixedIv.ofRat cert.H))).lo &&
    0 < cert.denY && 0 < cert.denK &&
    cert.ancRodW.size == 2 * cert.B && cert.faceRodW.size == 3 * Fcnt &&
    cert.kTri.size == cert.B * (cert.B + 1) / 2
  let okAncSums := allIdx cert.B fun j =>
    0 ≤ cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0
  let okFaceSums := allIdx Fcnt fun fi =>
    0 ≤ cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
      cert.faceRodW.getD (3 * fi + 2) 0
  let rodSum : Int :=
    (List.range cert.B).foldl (fun acc j =>
      acc + cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0) 0 +
    (List.range Fcnt).foldl (fun acc fi =>
      acc + cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
        cert.faceRodW.getD (3 * fi + 2) 0) 0
  okHeader && okAncSums && okFaceSums && 0 < rodSum

def checkSchurRLTCert (ops : IvOps) (checkTermsFn : Nat → List HTerm → Bool)
    (checkSymFn : Nat → Array (Array Int) → Bool) (cert : SchurRLTCert) : Bool :=
  let Fcnt := cert.faces.size
  let rodSum : Int :=
    (List.range cert.B).foldl (fun acc j =>
      acc + cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0) 0 +
    (List.range Fcnt).foldl (fun acc fi =>
      acc + cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
        cert.faceRodW.getD (3 * fi + 2) 0) 0
  if !checkSchurHeaderGuard ops cert then false
  else
    let rhsTarget := ratDiv (ratOfInt rodSum) (ratOfNat cert.denY) * (cert.U * cert.U)
    match checkDihedralGroup cert.B cert.kTri cert.symGroup cert.symC0 with
    | none => false
    | some symCuts =>
      checkSchurBlock checkTermsFn cert &&
      checkHyperplaneTree ops checkSymFn cert.B cert.denK cert.kTri cert.H rhsTarget symCuts cert.tree

/-! ### Pure `Array Int` Decoders for `SchurRLTCert` Bundles -/

def decodeDihedralElem (data : Array Int) (pos : Nat) : Option (DihedralElem × Nat) := do
  let (rev, p) ← readBool data pos
  let (param, p) ← readNat data p
  some ({ reverse := rev, param }, p)

def decodeRLTTriple (data : Array Int) (pos : Nat) : Option (RLTTriple × Nat) := do
  let (a, p) ← readNat data pos
  let (b, p) ← readNat data p
  let (weight, p) ← readInt data p
  some ({ a, b, weight }, p)

def decodeRLTLeaf (B : Nat) (data : Array Int) (pos : Nat) : Option (RLTLeaf B × Nat) := do
  let (mTag, p) ← readNat data pos
  let mode ←
    if mTag == 0 then some CurvatureMode.signedTangent
    else if mTag == 1 then some CurvatureMode.eq20
    else none
  let (u0Nums, p) ← readIntArray data p
  let (u0Den, p) ← readInt data p
  let (rltDen, p) ← readInt data p
  let (rltTriples, p) ← readList decodeRLTTriple data p
  let (qScale, p) ← readInt data p
  some ({ mode, u0Nums, u0Den, rltDen, rltTriples, qScale }, p)

def decodeHyperplaneTreeFuel (B : Nat) (data : Array Int) : Nat → Nat → Option (HyperplaneTree B × Nat)
  | 0, _ => none
  | fuel + 1, pos => do
    let (tag, p) ← readNat data pos
    match tag with
    | 0 =>
      let (lf, p1) ← decodeRLTLeaf B data p
      some (.leaf lf, p1)
    | 1 =>
      let (v, p1) ← readIntArray data p
      let (tNum, p2) ← readInt data p1
      let (tDen, p3) ← readInt data p2
      let (left, p4) ← decodeHyperplaneTreeFuel B data fuel p3
      let (right, p5) ← decodeHyperplaneTreeFuel B data fuel p4
      some (.split v tNum tDen left right, p5)
    | _ => none

def decodeSchurRLTCert (data : Array Int) (pos : Nat) : Option (SchurRLTCert × Nat) := do
  let (n, p) ← readNat data pos
  let (B, p) ← readNat data p
  let (K, p) ← readNat data p
  let (U, p) ← readRat data p
  let (H, p) ← readRat data p
  let (faces, p) ← readArray readNatTriple data p
  let (denY, p) ← readNat data p
  let (denK, p) ← readNat data p
  let (privMargin, p) ← readRat data p
  let (ancRodW, p) ← readIntArray data p
  let (faceRodW, p) ← readIntArray data p
  let (kTri, p) ← readIntArray data p
  let (symGroup, p) ← readList decodeDihedralElem data p
  let (symC0, p) ← readIntArray data p
  let (tree, p) ← decodeHyperplaneTreeFuel B data (data.size + 1) p
  some ({
    n, B, K, U, H, faces, denY, denK, privMargin,
    ancRodW, faceRodW, kTri, symGroup, symC0, tree
  }, p)

def decodeSchurBundle (data : Array Int) : Option (Array SchurRLTCert) :=
  match readArray decodeSchurRLTCert data 0 with
  | none => none
  | some (certs, pos) => if pos == data.size then some certs else none

def checkSchurBundleFromArray (ops : IvOps)
    (checkTermsFn : Nat → List HTerm → Bool)
    (checkSymFn : Nat → Array (Array Int) → Bool)
    (data : Array Int) : Option Nat :=
  match decodeSchurBundle data with
  | none => none
  | some certs =>
    if !certs.isEmpty && allArray certs (checkSchurRLTCert ops checkTermsFn checkSymFn) then
      some certs.size
    else none

def decodeSchurPayload (p : Payload) : Option (Array SchurRLTCert) :=
  match p.decode with
  | none => none
  | some data => decodeSchurBundle data

def checkSchurPayload (ops : IvOps) (p : Payload) : Option Nat :=
  match p.decode with
  | none => none
  | some data =>
    checkSchurBundleFromArray ops HermitianSchurNative.checkTerms
      HermitianSchurNative.checkSymmetricTable data

/-! ### Exact Term-Encoding, Matrix & `IvOps.std` Equivalences for Schur-RLT -/

theorem kEntryQNative_eq (B denK : Nat) (kTri : Array Int) (j k : Nat) :
    kEntryQNative B denK kTri j k = kEntryQ B denK kTri j k := by
  unfold kEntryQNative kEntryQ
  rw [Rat.mkRat_eq_div]

theorem mkRat_num_den_eq (q : ℚ) : mkRat q.num q.den = q := by
  rw [Rat.mkRat_eq_div]
  exact Rat.num_div_den q

theorem scaleHTerms_encodeTerms {N : Nat} (c : ℚ) (ts : Terms N) :
    scaleHTerms c (encodeTerms ts) = encodeTerms (scale c ts) := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨q, k⟩
    simp only [encodeTerms, scaleHTerms, scale, List.map_cons, mkRat_num_den_eq]
    exact congrArg (List.cons _) ih

theorem encodeTerms_relabel_castAdd {p k : Nat} (ts : Terms p) :
    encodeTerms (relabel (Fin.castAdd k) ts) = encodeTerms ts := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨q, a⟩
    cases a <;> exact congrArg (List.cons _) ih

private theorem list_map_val_finRange (n : Nat) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2; simp

private theorem list_range_foldl_add_rat (B : Nat) (f : Nat → ℚ) :
    (List.range B).foldl (fun acc k => acc + f k) 0 =
      ((List.finRange B).map fun k : Fin B => f k.val).sum := by
  have hfold : ∀ (l : List Nat) (acc : ℚ),
      l.foldl (fun a k => a + f k) acc = acc + (l.map f).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  rw [hfold, zero_add]
  have hr : (List.finRange B).map Fin.val = List.range B := list_map_val_finRange B
  rw [← hr, List.map_map]; rfl

theorem buildQTerms_eq_encode (cert : SchurRLTCert) :
    buildQTerms cert = encodeTerms (DiskCovering.N30.Lower.Energy.SchurRLT.buildQTerms cert) := by
  unfold buildQTerms DiskCovering.N30.Lower.Energy.SchurRLT.buildQTerms
  dsimp only
  simp only [encodeTerms_append, ratOfNat_eq, ratOfInt_eq, ratDiv_eq, mkRat_zero_one]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · rw [encodeTerms_flatMap]; congr 1; funext j
    rw [encodeTerms_append]; congr 1
    · generalize ((cert.ancRodW.getD (2 * j) 0 : ℚ) / (cert.denY : ℚ)) = w
      unfold DiskCovering.N30.Lower.Energy.SchurRLT.mkFin?
      by_cases ha : j < cert.B + (cert.n + cert.faces.size) <;>
        by_cases hb : cert.B + j < cert.B + (cert.n + cert.faces.size) <;>
        by_cases hw : w = 0 <;> simp [ha, hb, hw, encodeTerms, encodeAtom, mkHTerm]
    · generalize ((cert.ancRodW.getD (2 * j + 1) 0 : ℚ) / (cert.denY : ℚ)) = w
      unfold DiskCovering.N30.Lower.Energy.SchurRLT.mkFin?
      by_cases ha : j < cert.B + (cert.n + cert.faces.size) <;>
        by_cases hb : cert.B + (j + 1) % cert.B < cert.B + (cert.n + cert.faces.size) <;>
        by_cases hw : w = 0 <;> simp [ha, hb, hw, encodeTerms, encodeAtom, mkHTerm]
  · rw [encodeTerms_flatMap]; congr 1; funext fi
    rw [encodeTerms_append, encodeTerms_append]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
    · generalize ((cert.faceRodW.getD (3 * fi) 0 : ℚ) / (cert.denY : ℚ)) = wt
      have hfg : (if h : fi < cert.faces.size then cert.faces.getInternal fi h else (0, 0, 0)) =
          cert.faces.getD fi (0, 0, 0) := rfl
      unfold DiskCovering.N30.Lower.Energy.SchurRLT.mkFin?
      by_cases ha : cert.B + cert.n + fi < cert.B + (cert.n + cert.faces.size) <;>
        by_cases hb : cert.B + (cert.faces.getD fi (0, 0, 0)).1 < cert.B + (cert.n + cert.faces.size) <;>
        by_cases hw : wt = 0 <;>
        simp only [hfg, ha, hb, hw, decide_true, decide_false, beq_self_eq_true, bne_self_eq_false,
          Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
          encodeTerms, mkHTerm] <;> simp [hw, encodeTerms, encodeAtom]
    · generalize ((cert.faceRodW.getD (3 * fi + 1) 0 : ℚ) / (cert.denY : ℚ)) = wt
      have hfg : (if h : fi < cert.faces.size then cert.faces.getInternal fi h else (0, 0, 0)) =
          cert.faces.getD fi (0, 0, 0) := rfl
      unfold DiskCovering.N30.Lower.Energy.SchurRLT.mkFin?
      by_cases ha : cert.B + cert.n + fi < cert.B + (cert.n + cert.faces.size) <;>
        by_cases hb : cert.B + (cert.faces.getD fi (0, 0, 0)).2.1 < cert.B + (cert.n + cert.faces.size) <;>
        by_cases hw : wt = 0 <;>
        simp only [hfg, ha, hb, hw, decide_true, decide_false, beq_self_eq_true, bne_self_eq_false,
          Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
          encodeTerms, mkHTerm] <;> simp [hw, encodeTerms, encodeAtom]
    · generalize ((cert.faceRodW.getD (3 * fi + 2) 0 : ℚ) / (cert.denY : ℚ)) = wt
      have hfg : (if h : fi < cert.faces.size then cert.faces.getInternal fi h else (0, 0, 0)) =
          cert.faces.getD fi (0, 0, 0) := rfl
      unfold DiskCovering.N30.Lower.Energy.SchurRLT.mkFin?
      by_cases ha : cert.B + cert.n + fi < cert.B + (cert.n + cert.faces.size) <;>
        by_cases hb : cert.B + (cert.faces.getD fi (0, 0, 0)).2.2 < cert.B + (cert.n + cert.faces.size) <;>
        by_cases hw : wt = 0 <;>
        simp only [hfg, ha, hb, hw, decide_true, decide_false, beq_self_eq_true, bne_self_eq_false,
          Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
          encodeTerms, mkHTerm] <;> simp [hw, encodeTerms, encodeAtom]

theorem buildKTerms_eq_encode (B denK : Nat) (kTri : Array Int) :
    buildKTerms B denK kTri = encodeTerms (DiskCovering.N30.Lower.Energy.SchurRLT.buildKTerms B denK kTri) := by
  unfold buildKTerms DiskCovering.N30.Lower.Energy.SchurRLT.buildKTerms
  dsimp only
  simp only [encodeTerms_append, mkRat_zero_one, kEntryQNative_eq]
  have hfin : List.range B = (List.finRange B).map Fin.val := (list_map_val_finRange B).symm
  refine congrArg₂ (· ++ ·) ?_ ?_
  · rw [hfin, List.filterMap_map, encodeTerms_filterMap]
    congr 1; funext j; dsimp only [Function.comp_apply]
    rw [← hfin, list_range_foldl_add_rat]
    generalize ((List.finRange B).map fun k : Fin B => kEntryQ B denK kTri j.val k.val).sum = rs
    by_cases h0 : rs = 0 <;> simp [h0, encodeAtom, mkHTerm]
  · rw [hfin, List.flatMap_map, encodeTerms_flatMap]
    congr 1; funext j
    rw [List.filterMap_map, encodeTerms_filterMap]
    congr 1; funext k; dsimp only [Function.comp_apply]
    by_cases hlt : j.val < k.val
    · simp only [hlt, ↓reduceIte]
      generalize kEntryQ B denK kTri j.val k.val = kij
      by_cases h0 : kij = 0 <;> simp [h0, encodeAtom, mkHTerm]
    · simp [hlt]

theorem checkSchurBlock_eq (cert : SchurRLTCert) :
    checkSchurBlock HermitianSchurNative.checkTerms cert = (schurBlock cert).check := by
  unfold checkSchurBlock SharedSchurKernel.Block.check schurBlock
    SharedSchurKernel.Block.privateDiagonal diagonal
  dsimp only
  rw [mkRat_zero_one]
  congr 1
  rw [← checkTerms_eq]
  congr 1
  rw [encodeTerms_append, ← scaleHTerms_encodeTerms, encodeTerms_append,
    encodeTerms_relabel_castAdd, ← buildQTerms_eq_encode, ← buildKTerms_eq_encode,
    mkRat_neg_one_one]
  congr 2; congr 1
  have hfin : List.range (cert.n + cert.faces.size) =
      (List.finRange (cert.n + cert.faces.size)).map Fin.val := (list_map_val_finRange _).symm
  rw [hfin, List.map_map]
  have hl : ∀ (l : List (Fin (cert.n + cert.faces.size))),
      (l.map fun i => mkHTerm cert.privMargin 0 (cert.B + i.val) 0) =
      encodeTerms ((l.map fun i => (cert.privMargin, Fin.natAdd cert.B i)).map
        fun (w, i) => (w, Atom.norm i)) := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      change mkHTerm cert.privMargin 0 (cert.B + x.val) 0 ::
          (xs.map fun i => mkHTerm cert.privMargin 0 (cert.B + i.val) 0) =
        mkHTerm cert.privMargin 0 (Fin.natAdd cert.B x).val 0 ::
          encodeTerms ((xs.map fun i => (cert.privMargin, Fin.natAdd cert.B i)).map
            fun (w, i) => (w, Atom.norm i))
      rw [Fin.val_natAdd, ih]
  exact hl _

theorem checkDihedralGroup_eq (B : Nat) (kTri : Array Int) (symGroup : List DihedralElem)
    (symC0 : Array Int) :
    checkDihedralGroup B kTri symGroup symC0 =
      (DiskCovering.N30.Lower.Energy.SchurRLT.checkDihedralGroup B kTri symGroup symC0).map (List.map Array.ofFn) := by
  unfold checkDihedralGroup DiskCovering.N30.Lower.Energy.SchurRLT.checkDihedralGroup
  by_cases hB : 0 < B
  · have hB0 : (B == 0) = false := beq_false_of_ne (by omega)
    simp only [hB0, Bool.false_eq_true, ↓reduceIte, hB, ↓reduceDIte]
    cases hemp : symGroup.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hsz : (symC0.size != B)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hfin : List.range B = (List.finRange B).map Fin.val := (list_map_val_finRange B).symm
        have hanc_eq : ∀ (g : DihedralElem) (j : Fin B),
            anchorPermNat B g j.val = (anchorPermFn B hB g j).val := fun g j => by
          unfold anchorPermNat anchorPermFn; cases g.reverse <;> rfl
        have hstep_eq : ∀ (g : DihedralElem) (j : Fin B),
            stepPermNat B g j.val = (stepPermFn B hB g j).val := fun g j => by
          unfold stepPermNat stepPermFn; cases g.reverse <;> rfl
        have hk_eq : (symGroup.all fun g => allIdx B fun j => allIdx B fun k =>
            kEntryInt B kTri (anchorPermNat B g j) (anchorPermNat B g k) == kEntryInt B kTri j k) =
            (symGroup.all fun g => (List.finRange B).all fun j => (List.finRange B).all fun k =>
              kEntryInt B kTri (anchorPermFn B hB g j).val (anchorPermFn B hB g k).val ==
                kEntryInt B kTri j.val k.val) := by
          congr 1; funext g
          simp only [allIdx_eq_range_all, hfin, List.all_map]
          congr 1; funext j; dsimp only [Function.comp_apply]
          congr 1; funext k; dsimp only [Function.comp_apply]
          rw [hanc_eq, hanc_eq]
        have hvec_eq : (symGroup.map fun g => (List.range B).map (stepPermNat B g)) =
            (symGroup.map fun g => (List.finRange B).map fun j => (stepPermFn B hB g j).val) := by
          congr 1; funext g; rw [hfin, List.map_map]; congr 1; funext j; exact hstep_eq g j
        have hid_eq : List.range B = (List.finRange B).map Fin.val := hfin
        have hcl_eq : (symGroup.all fun g1 => symGroup.all fun g2 =>
            (symGroup.map fun g => (List.range B).map (stepPermNat B g)).contains
              ((List.range B).map fun j => stepPermNat B g1 (stepPermNat B g2 j))) =
            (symGroup.all fun g1 => symGroup.all fun g2 =>
              (symGroup.map fun g => (List.finRange B).map fun j => (stepPermFn B hB g j).val).contains
                ((List.finRange B).map fun j => (stepPermFn B hB g1 (stepPermFn B hB g2 j)).val)) := by
          rw [hvec_eq]; congr 1; funext g1; congr 1; funext g2
          congr 1; rw [hfin, List.map_map]; congr 1; funext j
          simp only [Function.comp_apply, hstep_eq]
        rw [hk_eq, hcl_eq, hvec_eq, hid_eq]
        split_ifs
        · simp only [Option.map_some, Option.some.injEq, List.map_map]
          congr 1; funext g; dsimp only [Function.comp_apply]
          congr 1; funext i; simp only [ratOfInt_eq]
          have hfind : (((List.finRange B).map Fin.val).find? fun j => stepPermNat B g j == i.val) =
              ((List.finRange B).find? fun j => stepPermFn B hB g j == i).map Fin.val := by
            have hf : ∀ (l : List (Fin B)),
                ((l.map Fin.val).find? fun j => stepPermNat B g j == i.val) =
                (l.find? fun j => stepPermFn B hB g j == i).map Fin.val := by
              intro l; induction l with
              | nil => rfl
              | cons x xs ih =>
                simp only [List.map_cons, List.find?_cons]
                have hbeq : (stepPermNat B g x.val == i.val) = (stepPermFn B hB g x == i) := by
                  rw [hstep_eq g x]
                  apply Bool.eq_iff_iff.mpr
                  simp [beq_iff_eq, Fin.ext_iff]
                rw [hbeq]
                cases (stepPermFn B hB g x == i)
                · exact ih
                · rfl
            exact hf (List.finRange B)
          rw [hfind]
          cases ((List.finRange B).find? fun j => stepPermFn B hB g j == i) <;> simp
        · rfl
      · simp
    · cases symC0.isEmpty <;> simp
  · have hB0 : B = 0 := by omega
    subst hB0; simp

theorem leafLinVecs_eq (B : Nat) (H : ℚ) (extraCuts : List (Fin B → ℚ)) :
    leafLinVecs B H (extraCuts.map Array.ofFn) =
      (DiskCovering.N30.Lower.Energy.SchurRLT.leafLinVecs B H extraCuts).map Array.ofFn := by
  unfold leafLinVecs DiskCovering.N30.Lower.Energy.SchurRLT.leafLinVecs
  dsimp only
  have hto : ∀ {α β : Type} (f : α → β) (l : List α), (l.map f).toArray = l.toArray.map f := by
    intro α β f l; exact Array.toList_inj.mp (by simp)
  rw [← hto, List.map_append, List.map_append]
  congr 1
  have hfin : List.range B = (List.finRange B).map Fin.val := (list_map_val_finRange B).symm
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) rfl
  · rw [hfin, List.map_map, List.map_map]
    apply List.map_congr_left; intro i _; dsimp only [Function.comp_apply]
    apply congrArg Array.ofFn; funext j
    have hbeq : (j.val == i.val) = (j == i) := by
      apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, Fin.ext_iff]
    rw [hbeq, mkRat_one_one, mkRat_zero_one]
  · rw [hfin, List.map_map, List.map_map]
    apply List.map_congr_left; intro i _; dsimp only [Function.comp_apply]
    apply congrArg Array.ofFn; funext j
    have hbeq : (j.val == i.val) = (j == i) := by
      apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, Fin.ext_iff]
    rw [hbeq, mkRat_one_one]

private theorem array_getD_ofFn {α : Type} {B : Nat} (f : Fin B → α) (i : Fin B) (d : α) :
    (Array.ofFn f).getD i.val d = f i := by
  simp [Array.getD, i.isLt]

private theorem array_getD_replicate {α : Type} {B : Nat} (a : α) (i : Fin B) (d : α) :
    (Array.replicate B a).getD i.val d = a := by
  simp [Array.getD, i.isLt]

theorem buildRLTMat_get (B : Nat) (linVecs : Array (Fin B → ℚ)) (rltDen : Int)
    (triples : List RLTTriple) (i j : Fin B) :
    ((buildRLTMat B (linVecs.map Array.ofFn) rltDen triples).getD i.val #[]).getD j.val (mkRat 0 1) =
      DiskCovering.N30.Lower.Energy.SchurRLT.evalRLTEntry B linVecs rltDen triples i j := by
  unfold buildRLTMat DiskCovering.N30.Lower.Energy.SchurRLT.evalRLTEntry
  dsimp only
  have hfold : ∀ (ts : List RLTTriple) (mat : Array (Array ℚ)) (acc : ℚ),
      ((mat.getD i.val #[]).getD j.val (mkRat 0 1) = acc) →
      ((ts.foldl (fun mat tr =>
        if tr.weight == 0 then mat
        else
          let wf := ratDiv (ratOfInt tr.weight) (ratOfInt rltDen)
          let halfW := wf * mkRat 1 2
          let la := (linVecs.map Array.ofFn).getD tr.a #[]
          let lb := (linVecs.map Array.ofFn).getD tr.b #[]
          Array.ofFn fun i : Fin B =>
            let row := mat.getD i.val #[]
            let lai := la.getD i.val (mkRat 0 1)
            let lbi := lb.getD i.val (mkRat 0 1)
            Array.ofFn fun j : Fin B =>
              row.getD j.val (mkRat 0 1) +
                halfW * (lai * lb.getD j.val (mkRat 0 1) + lbi * la.getD j.val (mkRat 0 1))) mat).getD i.val #[]).getD j.val (mkRat 0 1) =
      ts.foldl (fun acc tr =>
        if tr.weight == 0 then acc
        else
          let wf : ℚ := (tr.weight : ℚ) / (rltDen : ℚ)
          let la := linVecs.getD tr.a (fun _ => 0)
          let lb := linVecs.getD tr.b (fun _ => 0)
          acc + (wf / 2) * (la i * lb j + lb i * la j)) acc := by
    intro ts; induction ts with
    | nil => intro mat acc h; exact h
    | cons tr rest ih =>
      intro mat acc h
      simp only [List.foldl_cons]
      cases hw : (tr.weight == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply ih
        rw [array_getD_ofFn, array_getD_ofFn, h]
        have hvec : ∀ (idx : Nat) (t : Fin B),
            ((linVecs.map Array.ofFn).getD idx #[]).getD t.val (mkRat 0 1) =
              linVecs.getD idx (fun _ => 0) t := by
          intro idx t
          by_cases hlt : idx < linVecs.size
          · simp [Array.getD, hlt, t.isLt]
          · simp [Array.getD, hlt]
        simp only [hvec, ratDiv_eq, ratOfInt_eq, mkRat_one_two]
        ring
      · simp only [↓reduceIte]
        exact ih mat acc h
  apply hfold
  rw [array_getD_replicate, array_getD_replicate, mkRat_zero_one]

theorem buildGRawMat_get (B : Nat) (pList : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (i j : Fin B) :
    ((buildGRawMat B (pList.map fun (ja, ka, w, al, cLo) => (ja.val, ka.val, w, al, cLo))).getD i.val #[]).getD j.val (mkRat 0 1) =
      pList.foldl (fun acc (ja, ka, _, _, cLo) =>
        if ja.val ≤ i.val && i.val < ka.val && ja.val ≤ j.val && j.val < ka.val then acc + cLo else acc) 0 := by
  unfold buildGRawMat
  have hfold : ∀ (ps : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (mat : Array (Array ℚ)) (acc : ℚ),
      ((mat.getD i.val #[]).getD j.val (mkRat 0 1) = acc) →
      (((ps.map fun (ja, ka, w, al, cLo) => (ja.val, ka.val, w, al, cLo)).foldl (fun mat (ja, ka, _, _, cLo) =>
        Array.ofFn fun i : Fin B =>
          let row := mat.getD i.val #[]
          if ja ≤ i.val && i.val < ka then
            Array.ofFn fun j : Fin B =>
              if ja ≤ j.val && j.val < ka then row.getD j.val (mkRat 0 1) + cLo
              else row.getD j.val (mkRat 0 1)
          else row) mat).getD i.val #[]).getD j.val (mkRat 0 1) =
      ps.foldl (fun acc (ja, ka, _, _, cLo) =>
        if ja.val ≤ i.val && i.val < ka.val && ja.val ≤ j.val && j.val < ka.val then acc + cLo else acc) acc := by
    intro ps; induction ps with
    | nil => intro mat acc h; exact h
    | cons x rest ih =>
      intro mat acc h
      rcases x with ⟨ja, ka, w, al, cLo⟩
      simp only [List.map_cons, List.foldl_cons]
      apply ih
      rw [array_getD_ofFn]
      by_cases hi : (decide (ja.val ≤ i.val) && decide (i.val < ka.val)) = true
      · simp only [hi, ↓reduceIte, Bool.true_and, array_getD_ofFn]
        by_cases hj : (decide (ja.val ≤ j.val) && decide (j.val < ka.val)) = true
        · have hj' : decide (ja.val ≤ j.val) = true ∧ decide (j.val < ka.val) = true :=
            Bool.and_eq_true_iff.mp hj
          simp only [hj'.1, hj'.2, Bool.and_true, ↓reduceIte, h]
        · have hjf : (decide (ja.val ≤ j.val) && decide (j.val < ka.val)) = false :=
            Bool.eq_false_iff.mpr hj
          have hsplit : decide (ja.val ≤ j.val) = false ∨ decide (j.val < ka.val) = false := by
            cases h1 : decide (ja.val ≤ j.val)
            · exact Or.inl rfl
            · cases h2 : decide (j.val < ka.val)
              · exact Or.inr rfl
              · rw [h1, h2] at hjf; simp at hjf
          rcases hsplit with h1 | h2
          · simp only [h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h]
          · simp only [h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte, h]
      · have hif : (decide (ja.val ≤ i.val) && decide (i.val < ka.val)) = false :=
          Bool.eq_false_iff.mpr hi
        simp only [hif, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h]
  apply hfold
  rw [array_getD_replicate, array_getD_replicate, mkRat_zero_one]

theorem qCosQuotientIv_std_eq (alpha xi : ℚ) :
    qCosQuotientIv IvOps.std alpha xi = DiskCovering.N30.Lower.Energy.SchurRLT.qCosQuotientIv alpha xi := by
  unfold qCosQuotientIv DiskCovering.N30.Lower.Energy.SchurRLT.qCosQuotientIv IvOps.std
  dsimp only
  rw [ratAbs_eq, mkRat_one_thousand]
  split_ifs
  · have hrem : mkRat 4 40320 *
        (ratOfInt 7 * |xi - alpha| * (ratOfInt 7 * |xi - alpha|) *
          (ratOfInt 7 * |xi - alpha| * (ratOfInt 7 * |xi - alpha|)) *
          (ratOfInt 7 * |xi - alpha| * (ratOfInt 7 * |xi - alpha|))) =
        (4 : ℚ) / 40320 * (7 * |xi - alpha|) ^ 6 := by
      rw [ratOfInt_eq, mkRat_four_40320]; ring
    rw [hrem]
  · rfl

theorem pairCurvatureLowerQ_std_eq (mode : CurvatureMode) (w alpha xiLo xiHi : ℚ) :
    pairCurvatureLowerQ IvOps.std mode w alpha xiLo xiHi =
      DiskCovering.N30.Lower.Energy.SchurRLT.pairCurvatureLowerQ mode w alpha xiLo xiHi := by
  unfold pairCurvatureLowerQ DiskCovering.N30.Lower.Energy.SchurRLT.pairCurvatureLowerQ
  simp only [mkRat_zero_one, mkRat_one_one, mkRat_neg_one_one, mkRat_one_two, ratOfInt_eq,
    fixedLoQ_eq, fixedHiQ_eq, qCosQuotientIv_std_eq]
  cases mode
  · unfold IvOps.std
    dsimp only [DiskCovering.N30.Lower.Energy.SchurRLT.fixedLoQ, DiskCovering.N30.Lower.Energy.SchurRLT.fixedHiQ]
    have hhalf : -(w * (1 / 2)) = -(w / 2) := by ring
    simp only [hhalf]
    split_ifs <;> rfl
  · dsimp only [DiskCovering.N30.Lower.Energy.SchurRLT.fixedLoQ, DiskCovering.N30.Lower.Energy.SchurRLT.fixedHiQ]
    split_ifs <;> rfl

theorem checkSchurHeaderGuard_std_eq (cert : SchurRLTCert) :
    checkSchurHeaderGuard IvOps.std cert = DiskCovering.N30.Lower.Energy.SchurRLT.checkSchurHeaderGuard cert := by
  unfold checkSchurHeaderGuard DiskCovering.N30.Lower.Energy.SchurRLT.checkSchurHeaderGuard IvOps.std
  dsimp only
  simp only [allIdx_eq_range_all, allArray_eq_toList_all, mkRat_zero_one, mkRat_one_two]

/-! ### Complete Kernel Soundness of Native Schur-RLT Checker (Arbitrary `ops: IvOps`) -/

noncomputable section

/-- 8th-order Taylor remainder bound for `qCos a (a + d)` around `d = 0`. -/
private theorem qCos_taylor_rem {a d : ℝ} {delta : ℚ}
    (hsmall : |delta| ≤ 1 / 1000) (hd : d = 2 * Real.pi * (delta : ℝ)) :
    |qCos a (a + d) - (-Real.cos a + (Real.sin a / 3) * d + (Real.cos a / 12) * d ^ 2 +
      (-Real.sin a / 60) * d ^ 3 + (-Real.cos a / 360) * d ^ 4 + (Real.sin a / 2520) * d ^ 5)| ≤
    (((4 : ℚ) / 40320 * (7 * |delta|) ^ 6 : ℚ) : ℝ) := by
  by_cases hd0 : d = 0
  · rw [hd0]
    simp only [add_zero, qCos, ↓reduceIte, mul_zero, zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0),
      zero_pow (by decide : 5 ≠ 0), sub_self, abs_zero]
    have : (0 : ℚ) ≤ (4 : ℚ) / 40320 * (7 * |delta|) ^ 6 := by positivity
    exact_mod_cast this
  · have hdabs : |d| ≤ 7 * |(delta : ℝ)| := by
      rw [hd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have h2pi : 2 * Real.pi ≤ 7 := by linarith only [Real.pi_lt_d2]
      exact mul_le_mul_of_nonneg_right h2pi (abs_nonneg _)
    have hdSmall : |d| ≤ 1 / 100 := by
      have hs : ((|delta| : ℚ) : ℝ) ≤ ((1 / 1000 : ℚ) : ℝ) := Rat.cast_le.mpr hsmall
      rw [Rat.cast_abs] at hs; norm_num at hs; linarith only [hdabs, hs]
    have hstep : ‖(d : ℂ) * Complex.I‖ / (Nat.succ 8 : ℝ) ≤ (1 : ℝ) / 2 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      norm_num; linarith only [hdSmall]
    have hexp := Complex.exp_bound' (x := (d : ℂ) * Complex.I) (n := 8) hstep
    have hre := Complex.abs_re_le_norm (Complex.exp ((d : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range 8, ((d : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ))
    have him := Complex.abs_im_le_norm (Complex.exp ((d : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range 8, ((d : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ))
    have hre_eval : (Complex.exp ((d : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range 8, ((d : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)).re =
        Real.cos d - (1 - d ^ 2 / 2 + d ^ 4 / 24 - d ^ 6 / 720) := by
      simp [Finset.sum_range_succ, Nat.factorial, pow_succ]; ring
    have him_eval : (Complex.exp ((d : ℂ) * Complex.I) -
        ∑ m ∈ Finset.range 8, ((d : ℂ) * Complex.I) ^ m / (Nat.factorial m : ℂ)).im =
        Real.sin d - (d - d ^ 3 / 6 + d ^ 5 / 120 - d ^ 7 / 5040) := by
      simp [Finset.sum_range_succ, Nat.factorial, pow_succ]; ring
    have hnorm_d : ‖(d : ℂ) * Complex.I‖ = |d| := by simp
    rw [hnorm_d] at hexp; rw [hre_eval] at hre; rw [him_eval] at him
    have hcos_err := hre.trans hexp
    have hsin_err := him.trans hexp
    have hdiff_eq : qCos a (a + d) - (-Real.cos a + (Real.sin a / 3) * d + (Real.cos a / 12) * d ^ 2 +
        (-Real.sin a / 60) * d ^ 3 + (-Real.cos a / 360) * d ^ 4 + (Real.sin a / 2520) * d ^ 5) =
        2 / d ^ 2 * (Real.cos a * (Real.cos d - (1 - d ^ 2 / 2 + d ^ 4 / 24 - d ^ 6 / 720)) -
          Real.sin a * (Real.sin d - (d - d ^ 3 / 6 + d ^ 5 / 120 - d ^ 7 / 5040))) := by
      unfold qCos
      have hne : a + d ≠ a := fun h => hd0 (by linarith only [h])
      simp only [hne, ↓reduceIte, add_sub_cancel_left, Real.cos_add]
      field_simp [hd0]; ring
    rw [hdiff_eq, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_pow, sq_abs]
    have hpos_d2 : 0 < d ^ 2 := sq_pos_of_ne_zero hd0
    have hcs : |Real.cos a| + |Real.sin a| ≤ 3 / 2 := by
      have hsq : (|Real.cos a| + |Real.sin a|) ^ 2 ≤ 2 := by
        nlinarith only [sq_nonneg (|Real.cos a| - |Real.sin a|), sq_abs (Real.cos a),
          sq_abs (Real.sin a), Real.sin_sq_add_cos_sq a]
      nlinarith only [hsq, abs_nonneg (Real.cos a), abs_nonneg (Real.sin a)]
    have htri2 : |Real.cos a * (Real.cos d - (1 - d ^ 2 / 2 + d ^ 4 / 24 - d ^ 6 / 720)) -
        Real.sin a * (Real.sin d - (d - d ^ 3 / 6 + d ^ 5 / 120 - d ^ 7 / 5040))| ≤
        (3 / 2) * (|d| ^ 8 / (Nat.factorial 8 : ℝ) * 2) := by
      have h1 : |Real.cos a * (Real.cos d - (1 - d ^ 2 / 2 + d ^ 4 / 24 - d ^ 6 / 720))| ≤
          |Real.cos a| * (|d| ^ 8 / (Nat.factorial 8 : ℝ) * 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcos_err (abs_nonneg _)
      have h2 : |Real.sin a * (Real.sin d - (d - d ^ 3 / 6 + d ^ 5 / 120 - d ^ 7 / 5040))| ≤
          |Real.sin a| * (|d| ^ 8 / (Nat.factorial 8 : ℝ) * 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsin_err (abs_nonneg _)
      have ht := abs_sub
        (Real.cos a * (Real.cos d - (1 - d ^ 2 / 2 + d ^ 4 / 24 - d ^ 6 / 720)))
        (Real.sin a * (Real.sin d - (d - d ^ 3 / 6 + d ^ 5 / 120 - d ^ 7 / 5040)))
      have hnn : 0 ≤ |d| ^ 8 / (Nat.factorial 8 : ℝ) * 2 := by positivity
      nlinarith only [h1, h2, ht, hcs, hnn]
    have hmul2 := mul_le_mul_of_nonneg_left htri2 (div_nonneg (by positivity : (0 : ℝ) ≤ 2) hpos_d2.le)
    have hsimp2 : 2 / d ^ 2 * ((3 / 2) * (|d| ^ 8 / (Nat.factorial 8 : ℝ) * 2)) =
        6 / 40320 * |d| ^ 6 := by
      have hd2 : d ^ 2 = |d| ^ 2 := (sq_abs d).symm
      have hne_abs : |d| ≠ 0 := abs_ne_zero.mpr hd0
      have hfac8 : (Nat.factorial 8 : ℝ) = 40320 := by norm_num [Nat.factorial]
      rw [hd2, hfac8]; field_simp [hne_abs]; ring
    have h63 : |d| ≤ (63 / 10 : ℝ) * |(delta : ℝ)| := by
      rw [hd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      have : 2 * Real.pi ≤ 63 / 10 := by linarith only [Real.pi_lt_d2]
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    have hpow6 : |d| ^ 6 ≤ ((63 / 10 : ℝ) * |(delta : ℝ)|) ^ 6 :=
      pow_le_pow_left₀ (abs_nonneg _) h63 6
    have h6_4 : 6 / 40320 * ((63 / 10 : ℝ) * |(delta : ℝ)|) ^ 6 ≤
        4 / 40320 * (7 * |(delta : ℝ)|) ^ 6 := by
      have hA : ((63 / 10 : ℝ) * |(delta : ℝ)|) ^ 6 = (63 / 10 : ℝ) ^ 6 * |(delta : ℝ)| ^ 6 := by ring
      have hB : (7 * |(delta : ℝ)|) ^ 6 = 7 ^ 6 * |(delta : ℝ)| ^ 6 := by ring
      have hnum : (6 : ℝ) * (63 / 10) ^ 6 ≤ 4 * 7 ^ 6 := by norm_num
      nlinarith only [hA, hB, hnum, pow_nonneg (abs_nonneg (delta : ℝ)) 6]
    push_cast
    linarith only [hmul2, hsimp2, hpow6, h6_4]

theorem qCosQuotientIv_sound (ops : IvOps) (hops : ops.Sound) {alpha xi : ℚ} {iv : FixedIv}
    (h : qCosQuotientIv ops alpha xi = some iv) :
    iv.Contains (qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * (xi : ℝ))) := by
  unfold qCosQuotientIv at h
  dsimp only at h
  rw [ratAbs_eq, mkRat_one_thousand] at h
  set diff : ℚ := xi - alpha
  set a : ℝ := 2 * Real.pi * (alpha : ℝ)
  set x : ℝ := 2 * Real.pi * (xi : ℝ)
  set d : ℝ := 2 * Real.pi * (diff : ℝ)
  have hax : a + d = x := by dsimp [a, x, d, diff]; push_cast; ring
  have haIv : (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha)).Contains a :=
    hops.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains alpha)
  have hdIv : (ops.mul FixedIv.twoPi (FixedIv.ofRat diff)).Contains d :=
    hops.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains diff)
  split_ifs at h with hsmall
  · simp only [Option.some.injEq] at h
    subst h
    have hca := hops.cos_contains haIv
    have hsa := hops.sin_contains haIv
    have hd2 := hops.mul_contains hdIv hdIv
    have hd3 := hops.mul_contains hd2 hdIv
    have hd4 := hops.mul_contains hd3 hdIv
    have hd5 := hops.mul_contains hd4 hdIv
    have hval := FixedIv.add_contains (FixedIv.neg_contains hca)
      (FixedIv.add_contains (hops.mul_contains (FixedIv.divPosInt_contains (by decide : (0 : Int) < 3) hsa) hdIv)
        (FixedIv.add_contains (hops.mul_contains (FixedIv.divPosInt_contains (by decide : (0 : Int) < 12) hca) hd2)
          (FixedIv.add_contains (hops.mul_contains (FixedIv.divPosInt_contains (by decide : (0 : Int) < 60) (FixedIv.neg_contains hsa)) hd3)
            (FixedIv.add_contains (hops.mul_contains (FixedIv.divPosInt_contains (by decide : (0 : Int) < 360) (FixedIv.neg_contains hca)) hd4)
              (hops.mul_contains (FixedIv.divPosInt_contains (by decide : (0 : Int) < 2520) hsa) hd5)))))
    have hrem := qCos_taylor_rem (a := a) (d := d) hsmall rfl
    rw [hax] at hrem
    have hremUb_eq : mkRat 4 40320 * ((ratOfInt 7 * |diff|) * (ratOfInt 7 * |diff|) *
        ((ratOfInt 7 * |diff|) * (ratOfInt 7 * |diff|)) * ((ratOfInt 7 * |diff|) * (ratOfInt 7 * |diff|))) =
        (4 : ℚ) / 40320 * (7 * |diff|) ^ 6 := by
      rw [mkRat_four_40320, ratOfInt_eq]; ring
    set remUbQ : ℚ := mkRat 4 40320 *
      ((ratOfInt 7 * |diff|) * (ratOfInt 7 * |diff|) *
       ((ratOfInt 7 * |diff|) * (ratOfInt 7 * |diff|)) *
       ((ratOfInt 7 * |diff|) * (ratOfInt 7 * |diff|)))
    have hremCont : (FixedIv.ofRat remUbQ).Contains (((4 : ℚ) / 40320 * (7 * |diff|) ^ 6 : ℚ) : ℝ) := by
      rw [← hremUb_eq]; exact FixedIv.ofRat_contains remUbQ
    have herrIv : (FixedIv.mk (-(FixedIv.ofRat remUbQ).hi) (FixedIv.ofRat remUbQ).hi).Contains
        (qCos a x - (-Real.cos a + (Real.sin a / 3) * d + (Real.cos a / 12) * d ^ 2 +
          (-Real.sin a / 60) * d ^ 3 + (-Real.cos a / 360) * d ^ 4 + (Real.sin a / 2520) * d ^ 5)) := by
      have habs := abs_le.mp hrem
      constructor
      · rw [Int.cast_neg, neg_div]; linarith [hremCont.2, habs.1]
      · linarith [hremCont.2, habs.2]
    have hsum := FixedIv.add_contains hval herrIv
    have hEqVal : (-Real.cos a + (Real.sin a / (3 : Int) * d + (Real.cos a / (12 : Int) * (d * d) +
        (-Real.sin a / (60 : Int) * (d * d * d) + (-Real.cos a / (360 : Int) * (d * d * d * d) +
          Real.sin a / (2520 : Int) * (d * d * d * d * d)))))) +
        (qCos a x - (-Real.cos a + Real.sin a / 3 * d + Real.cos a / 12 * d ^ 2 +
          -Real.sin a / 60 * d ^ 3 + -Real.cos a / 360 * d ^ 4 + Real.sin a / 2520 * d ^ 5)) = qCos a x := by
      push_cast; ring
    rwa [hEqVal] at hsum
  · have hne : x ≠ a := by
      intro heq
      have hdiff0 : diff = 0 := by
        have h1 : 2 * Real.pi * ((xi : ℝ) - (alpha : ℝ)) = 0 := by dsimp [x, a] at heq; linarith
        have h2 : (xi : ℝ) = (alpha : ℝ) := by
          rcases mul_eq_zero.mp h1 with h2pi | hsub
          · exact absurd h2pi (by positivity)
          · linarith
        have : xi = alpha := Rat.cast_injective h2
        dsimp [diff]; linarith
      apply hsmall; rw [hdiff0, abs_zero]; norm_num
    have hxIv : (ops.mul FixedIv.twoPi (FixedIv.ofRat xi)).Contains x :=
      hops.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains xi)
    have hnum := FixedIv.scaleInt_contains 2 (FixedIv.add_contains
      (FixedIv.sub_contains (hops.cos_contains hxIv) (hops.cos_contains haIv))
      (hops.mul_contains hdIv (hops.sin_contains haIv)))
    have hden := hops.sq_contains hdIv
    have hdiv := hops.div_contains h hnum hden
    have hq_eq : qCos a x = ((2 : Int) : ℝ) * ((Real.cos x - Real.cos a) + d * Real.sin a) / d ^ 2 := by
      unfold qCos; simp only [hne, ↓reduceIte]
      have hd_eq : x - a = d := by linarith only [hax]
      rw [hd_eq]; push_cast; ring
    rwa [hq_eq]

private theorem qCos_eq_neg_cos_between {a y lo hi : ℝ}
    (haI : a ∈ Set.Icc lo hi) (hyI : y ∈ Set.Icc lo hi) :
    ∃ c ∈ Set.Icc lo hi, qCos a y = -Real.cos c := by
  by_cases hya : y = a
  · refine ⟨a, haI, ?_⟩; rw [hya]; simp [qCos]
  · let F : ℝ → ℝ := fun t => Real.cos t - Real.cos a + (t - a) * Real.sin a
    let G : ℝ → ℝ := fun t => (t - a) ^ 2 / 2
    have hF' : ∀ t, HasDerivAt F (-Real.sin t + Real.sin a) t := fun t =>
      (((Real.hasDerivAt_cos t).sub_const _).add (((hasDerivAt_id' t).sub_const a).mul_const _)).congr_deriv (by ring)
    have hG' : ∀ t, HasDerivAt G (t - a) t := fun t =>
      ((((hasDerivAt_id' t).sub_const a).pow 2).div_const 2).congr_deriv (by ring)
    have hF0 : F a = 0 := by simp [F]
    have hG0 : G a = 0 := by simp [G]
    rcases lt_or_gt_of_ne hya with hlt | hgt
    · obtain ⟨c1, hc1, heq1⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F _ hlt
        (fun t _ => (hF' t).continuousAt.continuousWithinAt) (fun t _ => hF' t)
        G _ (fun t _ => (hG' t).continuousAt.continuousWithinAt) (fun t _ => hG' t)
      have hc1_ne : c1 - a ≠ 0 := by linarith [hc1.2]
      obtain ⟨c2, hc2, heq2⟩ := exists_hasDerivAt_eq_slope (fun t => -Real.sin t + Real.sin a)
        (fun t => -Real.cos t) hc1.2
        (fun t _ => ((((Real.hasDerivAt_sin t).neg).add_const _).continuousAt.continuousWithinAt))
        (fun t _ => ((Real.hasDerivAt_sin t).neg).add_const _)
      refine ⟨c2, ⟨by linarith [hyI.1, hc1.1, hc2.1], by linarith [haI.2, hc2.2]⟩, ?_⟩
      unfold qCos; simp only [hya, ↓reduceIte]
      have h1 : F y = ((y - a) ^ 2 / 2) * ((-Real.sin c1 + Real.sin a) / (c1 - a)) := by
        rw [hF0, hG0] at heq1; field_simp [hc1_ne]; dsimp [G] at heq1; linarith
      have h2 : (-Real.sin c1 + Real.sin a) / (c1 - a) = -Real.cos c2 := by
        have hne : a - c1 ≠ 0 := by linarith [hc1.2]
        have heq2' : (-Real.sin a + Real.sin a) - (-Real.sin c1 + Real.sin a) = -Real.cos c2 * (a - c1) := by
          rw [heq2]; field_simp [hne]
        rw [show -Real.sin c1 + Real.sin a = -((-Real.sin a + Real.sin a) - (-Real.sin c1 + Real.sin a)) by ring, heq2']
        field_simp [hc1_ne]; ring
      dsimp [F] at h1; rw [h1, h2]; have hya2 : (y - a) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hya)
      field_simp [hya2]
    · obtain ⟨c1, hc1, heq1⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F _ hgt
        (fun t _ => (hF' t).continuousAt.continuousWithinAt) (fun t _ => hF' t)
        G _ (fun t _ => (hG' t).continuousAt.continuousWithinAt) (fun t _ => hG' t)
      have hc1_ne : c1 - a ≠ 0 := by linarith [hc1.1]
      obtain ⟨c2, hc2, heq2⟩ := exists_hasDerivAt_eq_slope (fun t => -Real.sin t + Real.sin a)
        (fun t => -Real.cos t) hc1.1
        (fun t _ => ((((Real.hasDerivAt_sin t).neg).add_const _).continuousAt.continuousWithinAt))
        (fun t _ => ((Real.hasDerivAt_sin t).neg).add_const _)
      refine ⟨c2, ⟨by linarith [haI.1, hc2.1], by linarith [hyI.2, hc1.2, hc2.2]⟩, ?_⟩
      unfold qCos; simp only [hya, ↓reduceIte]
      have h1 : F y = ((y - a) ^ 2 / 2) * ((-Real.sin c1 + Real.sin a) / (c1 - a)) := by
        rw [hF0, hG0] at heq1; field_simp [hc1_ne]; dsimp [G] at heq1; linarith
      have h2 : (-Real.sin c1 + Real.sin a) / (c1 - a) = -Real.cos c2 := by
        rw [show -Real.sin c1 + Real.sin a = (-Real.sin c1 + Real.sin a) - (-Real.sin a + Real.sin a) by ring,
          heq2]
      dsimp [F] at h1; rw [h1, h2]; have hya2 : (y - a) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hya)
      field_simp [hya2]

private theorem cos_bounds_on_unit_subinterval (ops : IvOps) (hops : ops.Sound)
    {xiLo xiHi : ℚ} (h0Lo : 0 ≤ xiLo) (hHi1 : xiHi ≤ 1)
    {xc : ℝ} (hxcLo : (xiLo : ℝ) ≤ xc) (hxcHi : xc ≤ (xiHi : ℝ)) :
    (((if xiHi ≤ 1 / 2 then ((ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat xiHi))).lo : ℚ) / (S : ℚ)
       else if 1 / 2 ≤ xiLo then ((ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat xiLo))).lo : ℚ) / (S : ℚ)
       else (-1 : ℚ)) : ℚ) : ℝ) ≤ Real.cos (2 * Real.pi * xc) ∧
    Real.cos (2 * Real.pi * xc) ≤
      ((max (((ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat xiLo))).hi : ℚ) / (S : ℚ))
            (((ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat xiHi))).hi : ℚ) / (S : ℚ)) : ℚ) : ℝ) := by
  have hcLoIv := hops.cos_contains (hops.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains xiLo))
  have hcHiIv := hops.cos_contains (hops.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains xiHi))
  have hxc0 : 0 ≤ xc := (Rat.cast_nonneg.mpr h0Lo).trans hxcLo
  have hxiHi1 : (xiHi : ℝ) ≤ 1 := by exact_mod_cast hHi1
  have hxc1 : xc ≤ 1 := hxcHi.trans hxiHi1
  constructor
  · split_ifs with h1 h2
    · have h1R : (xiHi : ℝ) ≤ 1 / 2 := by
        have := Rat.cast_le (K := ℝ).mpr h1; push_cast at this; exact this
      have hhiPi : 2 * Real.pi * (xiHi : ℝ) ≤ Real.pi := by nlinarith [Real.pi_pos]
      have hanti : Real.cos (2 * Real.pi * (xiHi : ℝ)) ≤ Real.cos (2 * Real.pi * xc) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨by nlinarith [Real.pi_pos, hxc0], by nlinarith [Real.pi_pos, hxcHi, hhiPi]⟩
          ⟨by nlinarith [Real.pi_pos, hxc0, hxcHi], hhiPi⟩
          (by nlinarith [Real.pi_pos, hxcHi])
      push_cast; exact hcHiIv.1.trans hanti
    · have h2R : (1 / 2 : ℝ) ≤ (xiLo : ℝ) := by
        have := Rat.cast_le (K := ℝ).mpr h2; push_cast at this; exact this
      have hloPi : Real.pi ≤ 2 * Real.pi * (xiLo : ℝ) := by nlinarith [Real.pi_pos]
      have hmono : Real.cos (2 * Real.pi * (xiLo : ℝ)) ≤ Real.cos (2 * Real.pi * xc) := by
        rw [← Real.cos_two_pi_sub (2 * Real.pi * (xiLo : ℝ)), ← Real.cos_two_pi_sub (2 * Real.pi * xc)]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by nlinarith [Real.pi_pos, hxc1], by nlinarith [Real.pi_pos, hxcLo, hloPi]⟩
          ⟨by nlinarith [Real.pi_pos, hxcLo, hxc1], by nlinarith [Real.pi_pos, hloPi]⟩
          (by nlinarith [Real.pi_pos, hxcLo])
      push_cast; exact hcLoIv.1.trans hmono
    · push_cast; exact Real.neg_one_le_cos _
  · have hmax_cos : Real.cos (2 * Real.pi * xc) ≤
        max (Real.cos (2 * Real.pi * (xiLo : ℝ))) (Real.cos (2 * Real.pi * (xiHi : ℝ))) := by
      by_cases hxHalf : xc ≤ 1 / 2
      · refine le_trans ?_ (le_max_left _ _)
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by have := Rat.cast_nonneg (K := ℝ).mpr h0Lo; positivity, by nlinarith [Real.pi_pos, hxcLo, hxHalf]⟩
          ⟨by positivity, by nlinarith [Real.pi_pos, hxHalf]⟩
          (by nlinarith [Real.pi_pos, hxcLo])
      · refine le_trans ?_ (le_max_right _ _)
        rw [← Real.cos_two_pi_sub (2 * Real.pi * xc), ← Real.cos_two_pi_sub (2 * Real.pi * (xiHi : ℝ))]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by nlinarith [Real.pi_pos, hxiHi1], by nlinarith [Real.pi_pos, hxcHi, hxHalf]⟩
          ⟨by nlinarith [Real.pi_pos, hxc1], by nlinarith [Real.pi_pos, hxHalf]⟩
          (by nlinarith [Real.pi_pos, hxcHi])
    rw [Rat.cast_max]; push_cast
    exact hmax_cos.trans (max_le_max hcLoIv.2 hcHiIv.2)

theorem pairCurvatureLowerQ_sound (ops : IvOps) (hops : ops.Sound)
    {mode : CurvatureMode} {w alpha xiLo xiHi cLo : ℚ}
    (h : pairCurvatureLowerQ ops mode w alpha xiLo xiHi = some cLo)
    {x : ℝ} (hlo : (xiLo : ℝ) ≤ x) (hhi : x ≤ (xiHi : ℝ)) :
    (cLo : ℝ) ≤ (w : ℝ) * qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * x) := by
  unfold pairCurvatureLowerQ at h
  dsimp only at h
  simp only [mkRat_zero_one, mkRat_one_one, mkRat_neg_one_one, mkRat_one_two, ratOfInt_eq,
    fixedLoQ_eq, fixedHiQ_eq] at h
  have hdom : (0 ≤ xiLo && xiLo ≤ alpha && alpha ≤ xiHi && xiHi ≤ 1) = true := by
    cases hd : (0 ≤ xiLo && xiLo ≤ alpha && alpha ≤ xiHi && xiHi ≤ 1)
    · simp [hd] at h
    · rfl
  simp only [hdom, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdom
  rcases hdom with ⟨⟨⟨h0Lo, hLoA⟩, hAHi⟩, hHi1⟩
  by_cases hw0 : w = 0
  · subst hw0; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h; simp
  · have hwb : (w == 0) = false := beq_false_of_ne hw0
    simp only [hwb, Bool.false_eq_true, ↓reduceIte] at h
    have hx0 : 0 ≤ x := (Rat.cast_nonneg.mpr h0Lo).trans hlo
    have hx1 : x ≤ 1 := hhi.trans (by exact_mod_cast hHi1)
    have ha0 : 0 ≤ 2 * Real.pi * (alpha : ℝ) := by
      have : (0 : ℝ) ≤ (alpha : ℝ) := Rat.cast_nonneg.mpr (h0Lo.trans hLoA)
      positivity
    have ha2pi : 2 * Real.pi * (alpha : ℝ) ≤ 2 * Real.pi := by
      have : (alpha : ℝ) ≤ 1 := by exact_mod_cast (hAHi.trans hHi1)
      nlinarith [Real.pi_pos]
    cases mode with
    | signedTangent =>
      simp only [Option.some.injEq] at h
      subst h
      have haI : 2 * Real.pi * (alpha : ℝ) ∈ Set.Icc (2 * Real.pi * (xiLo : ℝ)) (2 * Real.pi * (xiHi : ℝ)) :=
        ⟨by nlinarith [Real.pi_pos, Rat.cast_le (K := ℝ).mpr hLoA],
         by nlinarith [Real.pi_pos, Rat.cast_le (K := ℝ).mpr hAHi]⟩
      have hyI : 2 * Real.pi * x ∈ Set.Icc (2 * Real.pi * (xiLo : ℝ)) (2 * Real.pi * (xiHi : ℝ)) :=
        ⟨by nlinarith [Real.pi_pos, hlo], by nlinarith [Real.pi_pos, hhi]⟩
      obtain ⟨c, hcI, hqEq⟩ := qCos_eq_neg_cos_between haI hyI
      set xc : ℝ := c / (2 * Real.pi)
      have hxc : 2 * Real.pi * xc = c := by dsimp [xc]; field_simp [Real.pi_ne_zero]
      have hxcLo : (xiLo : ℝ) ≤ xc := (le_div_iff₀ (by positivity)).mpr (by linarith [hcI.1])
      have hxcHi : xc ≤ (xiHi : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith [hcI.2])
      have hcLo_le := cos_bounds_on_unit_subinterval ops hops h0Lo hHi1 hxcLo hxcHi
      rw [hxc] at hcLo_le
      set cosLoQ : ℚ := if xiHi ≤ 1 / 2 then ((ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat xiHi))).lo : ℚ) / (S : ℚ)
        else if 1 / 2 ≤ xiLo then ((ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat xiLo))).lo : ℚ) / (S : ℚ)
        else (-1 : ℚ)
      set cosHiQ : ℚ := max (((ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat xiLo))).hi : ℚ) / (S : ℚ))
        (((ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat xiHi))).hi : ℚ) / (S : ℚ))
      rw [hqEq]
      by_cases hk : 0 ≤ -(w * (1 / 2))
      · simp only [hk, ↓reduceIte]
        have hwNeg : (0 : ℝ) ≤ -(w : ℝ) := by
          have := Rat.cast_nonneg (K := ℝ).mpr hk; push_cast at this; linarith
        have hm := mul_le_mul_of_nonneg_left hcLo_le.1 hwNeg
        have hlhs : ((((2 : Int) : ℚ) * (-(w * (1 / 2)) * cosLoQ) : ℚ) : ℝ) = -(w : ℝ) * (cosLoQ : ℝ) := by
          push_cast; ring
        rw [hlhs]; linarith
      · simp only [hk, ↓reduceIte]
        have hwPos : -(w : ℝ) ≤ 0 := by
          have := Rat.cast_nonpos (K := ℝ).mpr (le_of_not_ge hk); push_cast at this; linarith
        have hm := mul_le_mul_of_nonpos_left hcLo_le.2 hwPos
        have hlhs : ((((2 : Int) : ℚ) * (-(w * (1 / 2)) * cosHiQ) : ℚ) : ℝ) = -(w : ℝ) * (cosHiQ : ℝ) := by
          push_cast; ring
        rw [hlhs]; linarith
    | eq20 =>
      have hmon := eq20_qCos_monotone ha0 ha2pi
      have hxiHi1 : (xiHi : ℝ) ≤ 1 := by exact_mod_cast hHi1
      by_cases hwNeg : w < 0
      · simp only [hwNeg, ↓reduceIte] at h
        cases hq : qCosQuotientIv ops alpha (min (max (1 - alpha) xiLo) xiHi) with
        | none => simp [hq] at h
        | some qIv =>
          simp only [hq, Option.some.injEq] at h; subst h
          have hqCont := qCosQuotientIv_sound ops hops hq
          set xs : ℚ := min (max (1 - alpha) xiLo) xiHi
          have hxs_le : qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * x) ≤
              qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * (xs : ℝ)) := by
            have hxs_cast : (xs : ℝ) = min (max (1 - (alpha : ℝ)) (xiLo : ℝ)) (xiHi : ℝ) := by
              dsimp [xs]; push_cast; rfl
            by_cases h1 : 1 - (alpha : ℝ) < (xiLo : ℝ)
            · have hxs_eq : (xs : ℝ) = (xiLo : ℝ) := by
                rw [hxs_cast, max_eq_right h1.le, min_eq_left (Rat.cast_le.mpr (hLoA.trans hAHi))]
              rw [hxs_eq]
              exact hmon.2 ⟨by nlinarith [Real.pi_pos, h1], by nlinarith [Real.pi_pos, hlo, hx1]⟩
                ⟨by nlinarith [Real.pi_pos, h1, hlo], by nlinarith [Real.pi_pos, hx1]⟩
                (by nlinarith [Real.pi_pos, hlo])
            · by_cases h2 : (xiHi : ℝ) < 1 - (alpha : ℝ)
              · have hxs_eq : (xs : ℝ) = (xiHi : ℝ) := by
                  rw [hxs_cast, max_eq_left (not_lt.mp h1), min_eq_right h2.le]
                rw [hxs_eq]
                exact hmon.1 ⟨by positivity, by nlinarith [Real.pi_pos, hhi, h2]⟩
                  ⟨by nlinarith [Real.pi_pos, hx0, hhi], by nlinarith [Real.pi_pos, h2]⟩
                  (by nlinarith [Real.pi_pos, hhi])
              · have hxs_eq : (xs : ℝ) = 1 - (alpha : ℝ) := by
                  rw [hxs_cast, max_eq_left (not_lt.mp h1), min_eq_left (not_lt.mp h2)]
                rw [hxs_eq, show 2 * Real.pi * (1 - (alpha : ℝ)) = 2 * Real.pi - 2 * Real.pi * (alpha : ℝ) by ring]
                by_cases hle : x ≤ 1 - (alpha : ℝ)
                · exact hmon.1 ⟨by positivity, by nlinarith [Real.pi_pos, hle]⟩
                    ⟨by nlinarith [Real.pi_pos, ha2pi], le_rfl⟩ (by nlinarith [Real.pi_pos, hle])
                · exact hmon.2 ⟨le_rfl, by nlinarith [Real.pi_pos, ha0]⟩
                    ⟨by nlinarith [Real.pi_pos, hle], by nlinarith [Real.pi_pos, hx1]⟩
                    (by nlinarith [Real.pi_pos, hle])
          have hwR : (w : ℝ) ≤ 0 := Rat.cast_nonpos.mpr hwNeg.le
          push_cast
          exact mul_le_mul_of_nonpos_left (hxs_le.trans hqCont.2) hwR
      · simp only [hwNeg, ↓reduceIte] at h
        cases hqLo : qCosQuotientIv ops alpha xiLo with
        | none => simp [hqLo] at h
        | some qLo =>
          cases hqHi : qCosQuotientIv ops alpha xiHi with
          | none => simp [hqLo, hqHi] at h
          | some qHi =>
            simp only [hqLo, hqHi, Option.some.injEq] at h; subst h
            have hLoC := qCosQuotientIv_sound ops hops hqLo
            have hHiC := qCosQuotientIv_sound ops hops hqHi
            have hmin_le : min (qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * (xiLo : ℝ)))
                (qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * (xiHi : ℝ))) ≤
                qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * x) := by
              by_cases hle : x ≤ 1 - (alpha : ℝ)
              · refine (min_le_left _ _).trans ?_
                exact hmon.1 ⟨by have := Rat.cast_nonneg (K := ℝ).mpr h0Lo; positivity,
                  by nlinarith [Real.pi_pos, hlo, hle]⟩
                  ⟨by positivity, by nlinarith [Real.pi_pos, hle]⟩ (by nlinarith [Real.pi_pos, hlo])
              · refine (min_le_right _ _).trans ?_
                exact hmon.2 ⟨by nlinarith [Real.pi_pos, hle], by nlinarith [Real.pi_pos, hx1]⟩
                  ⟨by nlinarith [Real.pi_pos, hle, hhi], by nlinarith [Real.pi_pos, hxiHi1]⟩
                  (by nlinarith [Real.pi_pos, hhi])
            have hlo_min : min (qLo.lo : ℝ) (qHi.lo : ℝ) / (S : ℝ) ≤
                min (qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * (xiLo : ℝ)))
                    (qCos (2 * Real.pi * (alpha : ℝ)) (2 * Real.pi * (xiHi : ℝ))) :=
              le_min ((div_le_div_of_nonneg_right (min_le_left _ _) S_pos_real.le).trans hLoC.1)
                     ((div_le_div_of_nonneg_right (min_le_right _ _) S_pos_real.le).trans hHiC.1)
            have hwR : (0 : ℝ) ≤ (w : ℝ) := Rat.cast_nonneg.mpr (le_of_not_gt hwNeg)
            push_cast
            exact mul_le_mul_of_nonneg_left (hlo_min.trans hmin_le) hwR

/-- Native interval enclosure of homogenized tangent-quadratic matrix `T_{ij}` parameterized by `ops`. -/
def rltLeafTIvNat (ops : IvOps) (B denK : Nat) (kTri : Array Int) (rhsTarget : ℚ)
    (u0 : Fin B → ℚ) (linVecs : Array (Fin B → ℚ)) (rltDen : Int) (rltTriples : List RLTTriple)
    (pList : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (i j : Fin B) : FixedIv :=
  let twoPiSq := ops.mul FixedIv.twoPi FixedIv.twoPi
  let diagSum : ℚ := ((List.finRange B).map fun jj => kEntryQ B denK kTri jj.val jj.val).sum
  let f0Iv : FixedIv := pList.foldl (fun acc (_, _, w, alpha, _) =>
    FixedIv.add acc (ops.mul (FixedIv.ofRat w)
      (ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
    (FixedIv.ofRat diagSum)
  let gIv (t : Fin B) : FixedIv := pList.foldl (fun acc (ja, ka, w, alpha, _) =>
    if ja.val ≤ t.val && t.val < ka.val then
      let dphi := ops.mul (FixedIv.ofRat (-w))
        (ops.sin (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha)))
      FixedIv.add acc (ops.mul FixedIv.twoPi dphi)
    else acc) FixedIv.zero
  let gRaw (t1 t2 : Fin B) : ℚ := pList.foldl (fun acc (ja, ka, _, _, cLo) =>
    if ja.val ≤ t1.val && t1.val < ka.val && ja.val ≤ t2.val && t2.val < ka.val then
      acc + cLo
    else acc) 0
  let gu0 (ii : Fin B) : ℚ := ((List.finRange B).map fun jj => gRaw ii jj * u0 jj).sum
  let u0Gu0 : ℚ := ((List.finRange B).map fun ii => u0 ii * gu0 ii).sum
  let gDotU0 : FixedIv := (List.finRange B).foldl (fun acc ii =>
    FixedIv.add acc (ops.mul (gIv ii) (FixedIv.ofRat (u0 ii)))) FixedIv.zero
  let cConstIv : FixedIv := FixedIv.add (FixedIv.sub f0Iv gDotU0)
    (ops.mul (FixedIv.ofRat (u0Gu0 / 2)) twoPiSq)
  let gLinIv (ii : Fin B) : FixedIv :=
    FixedIv.sub (gIv ii) (ops.mul (FixedIv.ofRat (gu0 ii)) twoPiSq)
  let rIJ := DiskCovering.N30.Lower.Energy.SchurRLT.evalRLTEntry B linVecs rltDen rltTriples i j
  let halfG := FixedIv.divPosInt (FixedIv.add (gLinIv i) (gLinIv j)) 2
  let halfQ := ops.mul (FixedIv.ofRat (gRaw i j / 2)) twoPiSq
  FixedIv.sub (FixedIv.add (FixedIv.add cConstIv halfG) halfQ)
    (FixedIv.ofRat (rhsTarget + rIJ))

def rltLeafS0SymNat (ops : IvOps) (B denK : Nat) (kTri : Array Int) (rhsTarget : ℚ)
    (u0 : Fin B → ℚ) (linVecs : Array (Fin B → ℚ)) (rltDen : Int) (rltTriples : List RLTTriple)
    (qScale : Int) (pList : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (i j : Fin B) : Int :=
  let p := if i.val ≤ j.val then i else j
  let q := if i.val ≤ j.val then j else i
  let iv := rltLeafTIvNat ops B denK kTri rhsTarget u0 linVecs rltDen rltTriples pList p q
  fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S

def rltLeafErrQNat (ops : IvOps) (B denK : Nat) (kTri : Array Int) (rhsTarget : ℚ)
    (u0 : Fin B → ℚ) (linVecs : Array (Fin B → ℚ)) (rltDen : Int) (rltTriples : List RLTTriple)
    (qScale : Int) (pList : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (i j : Fin B) : ℚ :=
  let iv := rltLeafTIvNat ops B denK kTri rhsTarget u0 linVecs rltDen rltTriples pList i j
  let sF : ℚ := (fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S : ℚ)
  max (|sF - fixedLoQ iv * (qScale : ℚ)|) (|fixedHiQ iv * (qScale : ℚ) - sF|)

def rltLeafDebNat (ops : IvOps) (B denK : Nat) (kTri : Array Int) (rhsTarget : ℚ)
    (u0 : Fin B → ℚ) (linVecs : Array (Fin B → ℚ)) (rltDen : Int) (rltTriples : List RLTTriple)
    (qScale : Int) (pList : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (i : Fin B) : Int :=
  let rowErr : ℚ := ((List.finRange B).map fun j =>
    rltLeafErrQNat ops B denK kTri rhsTarget u0 linVecs rltDen rltTriples qScale pList i j).sum
  cdivPos rowErr.num (rowErr.den : Int) + 1

def rltLeafIntMatNat (ops : IvOps) (B denK : Nat) (kTri : Array Int) (rhsTarget : ℚ)
    (u0 : Fin B → ℚ) (linVecs : Array (Fin B → ℚ)) (rltDen : Int) (rltTriples : List RLTTriple)
    (qScale : Int) (pList : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (i j : Fin B) : Int :=
  let base := rltLeafS0SymNat ops B denK kTri rhsTarget u0 linVecs rltDen rltTriples qScale pList i j
  if i == j then base - rltLeafDebNat ops B denK kTri rhsTarget u0 linVecs rltDen rltTriples qScale pList i
  else base

private theorem rltLeafTIvNat_symm (ops : IvOps) (B denK : Nat) (kTri : Array Int) (rhsTarget : ℚ)
    (u0 : Fin B → ℚ) (linVecs : Array (Fin B → ℚ)) (rltDen : Int) (rltTriples : List RLTTriple)
    (pList : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (i j : Fin B) :
    rltLeafTIvNat ops B denK kTri rhsTarget u0 linVecs rltDen rltTriples pList i j =
      rltLeafTIvNat ops B denK kTri rhsTarget u0 linVecs rltDen rltTriples pList j i := by
  unfold rltLeafTIvNat
  dsimp only
  have hadd_comm : ∀ a b : FixedIv, FixedIv.add a b = FixedIv.add b a := fun a b => by
    unfold FixedIv.add; congr 1 <;> omega
  have hgRaw_sym : ∀ (ps : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (acc : ℚ),
      ps.foldl (fun acc (ja, ka, _, _, cLo) =>
        if ja.val ≤ i.val && i.val < ka.val && ja.val ≤ j.val && j.val < ka.val then acc + cLo else acc) acc =
      ps.foldl (fun acc (ja, ka, _, _, cLo) =>
        if ja.val ≤ j.val && j.val < ka.val && ja.val ≤ i.val && i.val < ka.val then acc + cLo else acc) acc := by
    intro ps; induction ps with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc; rcases x with ⟨ja, ka, w, al, cLo⟩
      simp only [List.foldl_cons]
      have hb : (decide (ja.val ≤ i.val) && decide (i.val < ka.val) &&
          decide (ja.val ≤ j.val) && decide (j.val < ka.val)) =
          (decide (ja.val ≤ j.val) && decide (j.val < ka.val) &&
          decide (ja.val ≤ i.val) && decide (i.val < ka.val)) := by
        apply Bool.eq_iff_iff.mpr; simp [Bool.and_eq_true]; tauto
      rw [hb]; exact ih _
  have hrlt_sym : DiskCovering.N30.Lower.Energy.SchurRLT.evalRLTEntry B linVecs rltDen rltTriples i j =
      DiskCovering.N30.Lower.Energy.SchurRLT.evalRLTEntry B linVecs rltDen rltTriples j i := by
    unfold DiskCovering.N30.Lower.Energy.SchurRLT.evalRLTEntry
    have hf : ∀ (ts : List RLTTriple) (acc : ℚ),
        ts.foldl (fun acc tr =>
          if tr.weight == 0 then acc
          else
            let wf : ℚ := (tr.weight : ℚ) / (rltDen : ℚ)
            let la := linVecs.getD tr.a (fun _ => 0)
            let lb := linVecs.getD tr.b (fun _ => 0)
            acc + (wf / 2) * (la i * lb j + lb i * la j)) acc =
        ts.foldl (fun acc tr =>
          if tr.weight == 0 then acc
          else
            let wf : ℚ := (tr.weight : ℚ) / (rltDen : ℚ)
            let la := linVecs.getD tr.a (fun _ => 0)
            let lb := linVecs.getD tr.b (fun _ => 0)
            acc + (wf / 2) * (la j * lb i + lb j * la i)) acc := by
      intro ts; induction ts with
      | nil => intro acc; rfl
      | cons tr xs ih =>
        intro acc; simp only [List.foldl_cons]
        cases (tr.weight == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hring : ∀ x y z w : ℚ, x * y + z * w = w * z + y * x := fun _ _ _ _ => by ring
          rw [hring]; exact ih _
        · exact ih _
    exact hf rltTriples 0
  congr 1
  · congr 1
    · congr 1; congr 1; exact hadd_comm _ _
    · congr 1; congr 1; rw [hgRaw_sym pList 0]
  · exact congrArg (fun x => FixedIv.ofRat (rhsTarget + x)) hrlt_sym

/-- Helper equating the native `Array (Array Int)` matrix built by `checkRLTLeaf` to
`Array.ofFn (fun i => Array.ofFn (fun j => rltLeafIntMatNat ... i j))`. -/
private theorem rltLeaf_mat_eq (ops : IvOps) (B denK : Nat) (kTri : Array Int)
    (H rhsTarget : ℚ) (extraCuts : List (Fin B → ℚ)) (leaf : RLTLeaf B)
    (hu0_get : ∀ i : Fin B,
      (leaf.u0Nums.map fun x => mkRat x leaf.u0Den.toNat).getD i.val (mkRat 0 1) =
        (leaf.u0Nums.getD i.val 0 : ℚ) / (leaf.u0Den : ℚ))
    (pList : List (Fin B × Fin B × ℚ × ℚ × ℚ)) :
    (let u0Arr := leaf.u0Nums.map fun x => mkRat x leaf.u0Den.toNat
     let linVecs := leafLinVecs B H (extraCuts.map Array.ofFn)
     let pListN := pList.map fun t => (t.1.val, t.2.1.val, t.2.2.1, t.2.2.2.1, t.2.2.2.2)
     let twoPiSq := ops.mul FixedIv.twoPi FixedIv.twoPi
     let diagSum : Rat := (List.range B).foldl (fun acc j => acc + kEntryQNative B denK kTri j j) (mkRat 0 1)
     let f0Iv : FixedIv := pListN.foldl (fun acc (_, _, w, alpha, _) =>
       FixedIv.add acc (ops.mul (FixedIv.ofRat w) (ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
       (FixedIv.ofRat diagSum)
     let gIvArr : Array FixedIv := Array.ofFn fun t : Fin B =>
       pListN.foldl (fun acc (ja, ka, w, alpha, _) =>
         if ja ≤ t.val && t.val < ka then
           let dphi := ops.mul (FixedIv.ofRat (-w)) (ops.sin (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha)))
           FixedIv.add acc (ops.mul FixedIv.twoPi dphi)
         else acc) FixedIv.zero
     let gRaw := buildGRawMat B pListN
     let gu0 : Array Rat := Array.ofFn fun i : Fin B =>
       let row := gRaw.getD i.val #[]
       (List.range B).foldl (fun acc j => acc + row.getD j (mkRat 0 1) * u0Arr.getD j (mkRat 0 1)) (mkRat 0 1)
     let u0Gu0 : Rat := (List.range B).foldl (fun acc i => acc + u0Arr.getD i (mkRat 0 1) * gu0.getD i (mkRat 0 1)) (mkRat 0 1)
     let gDotU0 : FixedIv := (List.range B).foldl (fun acc i =>
       FixedIv.add acc (ops.mul (gIvArr.getD i FixedIv.zero) (FixedIv.ofRat (u0Arr.getD i (mkRat 0 1))))) FixedIv.zero
     let cConstIv : FixedIv := FixedIv.add (FixedIv.sub f0Iv gDotU0) (ops.mul (FixedIv.ofRat (u0Gu0 * mkRat 1 2)) twoPiSq)
     let gLinArr : Array FixedIv := Array.ofFn fun i : Fin B =>
       FixedIv.sub (gIvArr.getD i FixedIv.zero) (ops.mul (FixedIv.ofRat (gu0.getD i (mkRat 0 1))) twoPiSq)
     let rMat := buildRLTMat B linVecs leaf.rltDen leaf.rltTriples
     let qS := ratOfInt leaf.qScale
     let tIv (i j : Nat) : FixedIv :=
       let rIJ := (rMat.getD i #[]).getD j (mkRat 0 1)
       let halfG := FixedIv.divPosInt (FixedIv.add (gLinArr.getD i FixedIv.zero) (gLinArr.getD j FixedIv.zero)) 2
       let halfQ := ops.mul (FixedIv.ofRat ((gRaw.getD i #[]).getD j (mkRat 0 1) * mkRat 1 2)) twoPiSq
       FixedIv.sub (FixedIv.add (FixedIv.add cConstIv halfG) halfQ) (FixedIv.ofRat (rhsTarget + rIJ))
     let s0Sym (i j : Nat) : Int :=
       let iv := if i ≤ j then tIv i j else tIv j i
       fdivPos ((iv.lo + iv.hi) / 2 * leaf.qScale + S / 2) S
     Array.ofFn fun i : Fin B =>
       let rowErr : Rat := (List.range B).foldl (fun acc j =>
         let iv := tIv i.val j
         let sF := ratOfInt (fdivPos ((iv.lo + iv.hi) / 2 * leaf.qScale + S / 2) S)
         acc + max (ratAbs (sF - fixedLoQ iv * qS)) (ratAbs (fixedHiQ iv * qS - sF))) (mkRat 0 1)
       let deb : Int := cdivPos rowErr.num (Int.ofNat rowErr.den) + 1
       Array.ofFn fun j : Fin B =>
         let base := s0Sym i.val j.val
         if i.val == j.val then base - deb else base) =
    Array.ofFn fun i : Fin B =>
      Array.ofFn fun j : Fin B =>
        rltLeafIntMatNat ops B denK kTri rhsTarget
          (fun t => (leaf.u0Nums.getD t.val 0 : ℚ) / (leaf.u0Den : ℚ))
          (DiskCovering.N30.Lower.Energy.SchurRLT.leafLinVecs B H extraCuts) leaf.rltDen leaf.rltTriples leaf.qScale pList i j := by
  set u0Fn : Fin B → ℚ := fun t => (leaf.u0Nums.getD t.val 0 : ℚ) / (leaf.u0Den : ℚ)
  set u0Arr := leaf.u0Nums.map fun x => mkRat x leaf.u0Den.toNat
  set pListN := pList.map fun t => (t.1.val, t.2.1.val, t.2.2.1, t.2.2.2.1, t.2.2.2.2)
  have hfin : List.range B = (List.finRange B).map Fin.val := (list_map_val_finRange B).symm
  have hlinEq : leafLinVecs B H (extraCuts.map Array.ofFn) =
      (DiskCovering.N30.Lower.Energy.SchurRLT.leafLinVecs B H extraCuts).map Array.ofFn := leafLinVecs_eq B H extraCuts
  have hdiag_eq : (List.range B).foldl (fun acc jj => acc + kEntryQNative B denK kTri jj jj) (mkRat 0 1) =
      ((List.finRange B).map fun jj => kEntryQ B denK kTri jj.val jj.val).sum := by
    simp only [mkRat_zero_one, kEntryQNative_eq]
    exact list_range_foldl_add_rat B (fun jj => kEntryQ B denK kTri jj jj)
  have hf0_eq : pListN.foldl
        (fun acc (_, _, w, alpha, _) =>
          FixedIv.add acc (ops.mul (FixedIv.ofRat w) (ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
        (FixedIv.ofRat ((List.range B).foldl (fun acc jj => acc + kEntryQNative B denK kTri jj jj) (mkRat 0 1))) =
      pList.foldl (fun acc (_, _, w, alpha, _) =>
        FixedIv.add acc (ops.mul (FixedIv.ofRat w) (ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
        (FixedIv.ofRat (((List.finRange B).map fun jj => kEntryQ B denK kTri jj.val jj.val).sum)) := by
    dsimp only [pListN]; rw [hdiag_eq, List.foldl_map]
  set gIvArr : Array FixedIv := Array.ofFn fun t : Fin B =>
    pListN.foldl (fun acc (ja, ka, w, alpha, _) =>
      if ja ≤ t.val && t.val < ka then
        FixedIv.add acc (ops.mul FixedIv.twoPi (ops.mul (FixedIv.ofRat (-w))
          (ops.sin (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
      else acc) FixedIv.zero
  have hgIv_eq : ∀ t : Fin B, gIvArr.getD t.val FixedIv.zero =
      pList.foldl (fun acc (ja, ka, w, alpha, _) =>
        if ja.val ≤ t.val && t.val < ka.val then
          FixedIv.add acc (ops.mul FixedIv.twoPi (ops.mul (FixedIv.ofRat (-w))
            (ops.sin (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
        else acc) FixedIv.zero := by
    intro t; dsimp only [gIvArr, pListN]; rw [array_getD_ofFn, List.foldl_map]
  set gRaw := buildGRawMat B pListN
  have hgRaw_eq : ∀ i j : Fin B, (gRaw.getD i.val #[]).getD j.val (mkRat 0 1) =
      pList.foldl (fun acc (ja, ka, _, _, cLo) =>
        if ja.val ≤ i.val && i.val < ka.val && ja.val ≤ j.val && j.val < ka.val then acc + cLo else acc) 0 :=
    fun i j => buildGRawMat_get B pList i j
  have hu0_get0 : ∀ i : Fin B, u0Arr.getD i.val 0 = u0Fn i := fun i => by
    rw [← mkRat_zero_one]; exact hu0_get i
  have hgRaw_eq0 : ∀ i j : Fin B, (gRaw.getD i.val #[]).getD j.val 0 =
      pList.foldl (fun acc (ja, ka, _, _, cLo) =>
        if ja.val ≤ i.val && i.val < ka.val && ja.val ≤ j.val && j.val < ka.val then acc + cLo else acc) 0 :=
    fun i j => by rw [← mkRat_zero_one]; exact hgRaw_eq i j
  set gu0 : Array Rat := Array.ofFn fun ii : Fin B =>
    let row := gRaw.getD ii.val #[]
    (List.range B).foldl (fun acc jj => acc + row.getD jj (mkRat 0 1) * u0Arr.getD jj (mkRat 0 1)) (mkRat 0 1)
  have hgu0_eq : ∀ ii : Fin B, gu0.getD ii.val (mkRat 0 1) =
      ((List.finRange B).map fun jj =>
        (pList.foldl (fun acc (ja, ka, _, _, cLo) =>
          if ja.val ≤ ii.val && ii.val < ka.val && ja.val ≤ jj.val && jj.val < ka.val then acc + cLo else acc) 0) *
          u0Fn jj).sum := by
    intro ii; dsimp only [gu0]; rw [array_getD_ofFn, mkRat_zero_one, list_range_foldl_add_rat]
    congr 1; apply List.map_congr_left; intro jj _
    rw [hgRaw_eq0 ii jj, hu0_get0 jj]
  have hgu0_eq0 : ∀ ii : Fin B, gu0.getD ii.val 0 =
      ((List.finRange B).map fun jj =>
        (pList.foldl (fun acc (ja, ka, _, _, cLo) =>
          if ja.val ≤ ii.val && ii.val < ka.val && ja.val ≤ jj.val && jj.val < ka.val then acc + cLo else acc) 0) *
          u0Fn jj).sum := fun ii => by rw [← mkRat_zero_one]; exact hgu0_eq ii
  have hu0Gu0_eq : (List.range B).foldl (fun acc ii =>
        acc + u0Arr.getD ii (mkRat 0 1) * gu0.getD ii (mkRat 0 1)) (mkRat 0 1) =
      ((List.finRange B).map fun ii => u0Fn ii *
        ((List.finRange B).map fun jj =>
          (pList.foldl (fun acc (ja, ka, _, _, cLo) =>
            if ja.val ≤ ii.val && ii.val < ka.val && ja.val ≤ jj.val && jj.val < ka.val then acc + cLo else acc) 0) *
            u0Fn jj).sum).sum := by
    rw [mkRat_zero_one, list_range_foldl_add_rat]
    congr 1; apply List.map_congr_left; intro ii _
    rw [hu0_get0 ii, hgu0_eq0 ii]
  have hgDot_eq : (List.range B).foldl (fun acc ii =>
        FixedIv.add acc (ops.mul (gIvArr.getD ii FixedIv.zero) (FixedIv.ofRat (u0Arr.getD ii (mkRat 0 1)))))
        FixedIv.zero =
      (List.finRange B).foldl (fun acc ii =>
        FixedIv.add acc (ops.mul
          (pList.foldl (fun acc (ja, ka, w, alpha, _) =>
            if ja.val ≤ ii.val && ii.val < ka.val then
              FixedIv.add acc (ops.mul FixedIv.twoPi (ops.mul (FixedIv.ofRat (-w))
                (ops.sin (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
            else acc) FixedIv.zero)
          (FixedIv.ofRat (u0Fn ii)))) FixedIv.zero := by
    rw [hfin, List.foldl_map]
    have hfl : ∀ (l : List (Fin B)) (a : FixedIv),
        l.foldl (fun acc ii => FixedIv.add acc (ops.mul (gIvArr.getD ii.val FixedIv.zero)
          (FixedIv.ofRat (u0Arr.getD ii.val (mkRat 0 1))))) a =
        l.foldl (fun acc ii => FixedIv.add acc (ops.mul
          (pList.foldl (fun acc (ja, ka, w, alpha, _) =>
            if ja.val ≤ ii.val && ii.val < ka.val then
              FixedIv.add acc (ops.mul FixedIv.twoPi (ops.mul (FixedIv.ofRat (-w))
                (ops.sin (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
            else acc) FixedIv.zero)
          (FixedIv.ofRat (u0Fn ii)))) a := by
      intro l; induction l with
      | nil => intro a; rfl
      | cons x xs ih => intro a; simp only [List.foldl_cons, hgIv_eq x, hu0_get x]; exact ih _
    exact hfl _ _
  set twoPiSq := ops.mul FixedIv.twoPi FixedIv.twoPi
  set cConstIv := FixedIv.add (FixedIv.sub (pListN.foldl (fun acc (_, _, w, alpha, _) =>
    FixedIv.add acc (ops.mul (FixedIv.ofRat w) (ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
    (FixedIv.ofRat ((List.range B).foldl (fun acc j => acc + kEntryQNative B denK kTri j j) (mkRat 0 1))))
    ((List.range B).foldl (fun acc ii =>
      FixedIv.add acc (ops.mul (gIvArr.getD ii FixedIv.zero) (FixedIv.ofRat (u0Arr.getD ii (mkRat 0 1))))) FixedIv.zero))
    (ops.mul (FixedIv.ofRat (((List.range B).foldl (fun acc ii =>
      acc + u0Arr.getD ii (mkRat 0 1) * gu0.getD ii (mkRat 0 1)) (mkRat 0 1)) * mkRat 1 2)) twoPiSq)
  set gLinArr : Array FixedIv := Array.ofFn fun ii : Fin B =>
    FixedIv.sub (gIvArr.getD ii.val FixedIv.zero) (ops.mul (FixedIv.ofRat (gu0.getD ii.val (mkRat 0 1))) twoPiSq)
  set rMat := buildRLTMat B (leafLinVecs B H (extraCuts.map Array.ofFn)) leaf.rltDen leaf.rltTriples
  let tIv (i j : Nat) : FixedIv :=
    let rIJ := (rMat.getD i #[]).getD j (mkRat 0 1)
    let halfG := FixedIv.divPosInt (FixedIv.add (gLinArr.getD i FixedIv.zero) (gLinArr.getD j FixedIv.zero)) 2
    let halfQ := ops.mul (FixedIv.ofRat ((gRaw.getD i #[]).getD j (mkRat 0 1) * mkRat 1 2)) twoPiSq
    FixedIv.sub (FixedIv.add (FixedIv.add cConstIv halfG) halfQ) (FixedIv.ofRat (rhsTarget + rIJ))
  have hgLin_get : ∀ t : Fin B,
      gLinArr.getD t.val FixedIv.zero =
        FixedIv.sub (gIvArr.getD t.val FixedIv.zero) (ops.mul (FixedIv.ofRat (gu0.getD t.val (mkRat 0 1))) twoPiSq) :=
    fun t => array_getD_ofFn (fun ii : Fin B =>
      FixedIv.sub (gIvArr.getD ii.val FixedIv.zero) (ops.mul (FixedIv.ofRat (gu0.getD ii.val (mkRat 0 1))) twoPiSq)) t FixedIv.zero
  have htIv_eq : ∀ a b : Fin B,
      tIv a.val b.val = rltLeafTIvNat ops B denK kTri rhsTarget u0Fn
        (DiskCovering.N30.Lower.Energy.SchurRLT.leafLinVecs B H extraCuts) leaf.rltDen leaf.rltTriples pList a b := by
    intro a b
    dsimp only [tIv, cConstIv, rMat, rltLeafTIvNat]
    rw [hf0_eq, hgDot_eq, hu0Gu0_eq, hlinEq, buildRLTMat_get B _ leaf.rltDen leaf.rltTriples a b,
      hgRaw_eq a b, hgLin_get a, hgLin_get b, hgIv_eq a, hgIv_eq b, hgu0_eq a, hgu0_eq b, mkRat_one_two]
    have hhalf : ∀ q : ℚ, q * (1 / 2) = q / 2 := fun q => by ring
    rw [hhalf, hhalf]
  apply congrArg Array.ofFn; funext i
  apply congrArg Array.ofFn; funext j
  dsimp only
  have hs0_eq : (let iv := if i.val ≤ j.val then tIv i.val j.val else tIv j.val i.val
      fdivPos ((iv.lo + iv.hi) / 2 * leaf.qScale + S / 2) S) =
      rltLeafS0SymNat ops B denK kTri rhsTarget u0Fn (DiskCovering.N30.Lower.Energy.SchurRLT.leafLinVecs B H extraCuts)
        leaf.rltDen leaf.rltTriples leaf.qScale pList i j := by
    unfold rltLeafS0SymNat; dsimp only
    by_cases hij : i.val ≤ j.val
    · simp only [hij, ↓reduceIte, htIv_eq i j]
    · simp only [hij, ↓reduceIte, htIv_eq j i]
  have hrow_eq : (List.range B).foldl (fun acc jj =>
      let iv := tIv i.val jj
      let sF := ratOfInt (fdivPos ((iv.lo + iv.hi) / 2 * leaf.qScale + S / 2) S)
      acc + max (ratAbs (sF - fixedLoQ iv * ratOfInt leaf.qScale))
                (ratAbs (fixedHiQ iv * ratOfInt leaf.qScale - sF))) (mkRat 0 1) =
      ((List.finRange B).map fun jj =>
        rltLeafErrQNat ops B denK kTri rhsTarget u0Fn (DiskCovering.N30.Lower.Energy.SchurRLT.leafLinVecs B H extraCuts)
          leaf.rltDen leaf.rltTriples leaf.qScale pList i jj).sum := by
    rw [mkRat_zero_one, list_range_foldl_add_rat]
    congr 1; apply List.map_congr_left; intro jj _
    unfold rltLeafErrQNat
    simp only [htIv_eq i jj, ratOfInt_eq, ratAbs_eq]
  have hdeb_eq :
      cdivPos ((List.range B).foldl (fun acc jj =>
        let iv := tIv i.val jj
        let sF := ratOfInt (fdivPos ((iv.lo + iv.hi) / 2 * leaf.qScale + S / 2) S)
        acc + max (ratAbs (sF - fixedLoQ iv * ratOfInt leaf.qScale))
                  (ratAbs (fixedHiQ iv * ratOfInt leaf.qScale - sF))) (mkRat 0 1)).num
        (Int.ofNat ((List.range B).foldl (fun acc jj =>
        let iv := tIv i.val jj
        let sF := ratOfInt (fdivPos ((iv.lo + iv.hi) / 2 * leaf.qScale + S / 2) S)
        acc + max (ratAbs (sF - fixedLoQ iv * ratOfInt leaf.qScale))
                  (ratAbs (fixedHiQ iv * ratOfInt leaf.qScale - sF))) (mkRat 0 1)).den) + 1 =
      rltLeafDebNat ops B denK kTri rhsTarget u0Fn (DiskCovering.N30.Lower.Energy.SchurRLT.leafLinVecs B H extraCuts)
        leaf.rltDen leaf.rltTriples leaf.qScale pList i := by
    unfold rltLeafDebNat; dsimp only; rw [hrow_eq]; rfl
  unfold rltLeafIntMatNat; dsimp only
  have hbeq : (i.val == j.val) = (i == j) := by
    apply Bool.eq_iff_iff.mpr; simp [beq_iff_eq, Fin.ext_iff]
  change (if (i.val == j.val) = true then
      (let iv := if i.val ≤ j.val then tIv i.val j.val else tIv j.val i.val
       fdivPos ((iv.lo + iv.hi) / 2 * leaf.qScale + S / 2) S) -
      (cdivPos ((List.range B).foldl (fun acc jj =>
        let iv := tIv i.val jj
        let sF := ratOfInt (fdivPos ((iv.lo + iv.hi) / 2 * leaf.qScale + S / 2) S)
        acc + max (ratAbs (sF - fixedLoQ iv * ratOfInt leaf.qScale))
                  (ratAbs (fixedHiQ iv * ratOfInt leaf.qScale - sF))) (mkRat 0 1)).num
        (Int.ofNat ((List.range B).foldl (fun acc jj =>
        let iv := tIv i.val jj
        let sF := ratOfInt (fdivPos ((iv.lo + iv.hi) / 2 * leaf.qScale + S / 2) S)
        acc + max (ratAbs (sF - fixedLoQ iv * ratOfInt leaf.qScale))
                  (ratAbs (fixedHiQ iv * ratOfInt leaf.qScale - sF))) (mkRat 0 1)).den) + 1)
    else
      (let iv := if i.val ≤ j.val then tIv i.val j.val else tIv j.val i.val
       fdivPos ((iv.lo + iv.hi) / 2 * leaf.qScale + S / 2) S)) = _
  rw [hbeq, hs0_eq, hdeb_eq]

/-- Exact bridge equating native `checkRLTLeaf` (using `Array` matrices and
`HermitianSchurNative.checkSymmetricTable`) to `Exact.HermitianSchur.checkSymmetricInt`
on `rltLeafIntMatNat`. -/
private theorem checkRLTLeaf_eq_checkSymInt (ops : IvOps)
    (B denK : Nat) (kTri : Array Int) (H rhsTarget : ℚ)
    (extraCuts : List (Fin B → ℚ)) (leaf : RLTLeaf B) :
    checkRLTLeaf ops HermitianSchurNative.checkSymmetricTable B denK kTri H rhsTarget
        (extraCuts.map Array.ofFn) leaf =
      if !(0 < leaf.u0Den && 0 < leaf.rltDen && 0 < leaf.qScale && leaf.u0Nums.size == B) then false
      else
        let okU0 := leaf.u0Nums.toList.all (0 ≤ ·) && leaf.u0Nums.toList.sum == leaf.u0Den
        let u0 : Fin B → ℚ := fun i => (leaf.u0Nums.getD i.val 0 : ℚ) / (leaf.u0Den : ℚ)
        let okU0H := (List.finRange B).all fun i => u0 i ≤ H
        let linVecs := DiskCovering.N30.Lower.Energy.SchurRLT.leafLinVecs B H extraCuts
        let mL := linVecs.size
        let okRLT := leaf.rltTriples.all fun tr => tr.a ≤ tr.b && tr.b < mL && 0 ≤ tr.weight
        if !(okU0 && okU0H && okRLT) then false
        else
          let pref (k : Nat) : ℚ :=
            ((List.finRange B).filter (fun i => i.val < k)).foldl (fun acc i => acc + u0 i) 0
          let pairs : List (Fin B × Fin B) :=
            (List.finRange B).flatMap fun j =>
              (List.finRange B).filterMap fun k => if j.val < k.val then some (j, k) else none
          let curvOpt : Option (List (Fin B × Fin B × ℚ × ℚ × ℚ)) :=
            pairs.foldlM (fun acc (j, k) =>
              let w := 2 * kEntryQ B denK kTri j.val k.val
              if w == 0 then some acc
              else
                let m := k.val - j.val
                let xiLo := max (0 : ℚ) (1 - ((B - m : Nat) : ℚ) * H)
                let xiHi := min ((m : ℚ) * H) 1
                let alpha := pref k.val - pref j.val
                match pairCurvatureLowerQ ops leaf.mode w alpha xiLo xiHi with
                | none => none
                | some cLo => some ((j, k, w, alpha, cLo) :: acc)) []
          match curvOpt with
          | none => false
          | some pList =>
            DiskCovering.Energy.Schur.Exact.HermitianSchur.checkSymmetricInt
              (rltLeafIntMatNat ops B denK kTri rhsTarget u0 linVecs leaf.rltDen leaf.rltTriples leaf.qScale pList) := by
  unfold checkRLTLeaf
  dsimp only
  by_cases hhdr : (0 < leaf.u0Den && 0 < leaf.rltDen && 0 < leaf.qScale && leaf.u0Nums.size == B) = true
  · simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hhdr' := hhdr
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hhdr'
    rcases hhdr' with ⟨⟨⟨hu0DenPos, hrltDenPos⟩, hqScalePos⟩, hu0Sz⟩
    have hu0DenToNat : ((leaf.u0Den.toNat : Nat) : ℚ) = (leaf.u0Den : ℚ) := by
      have : (leaf.u0Den.toNat : Int) = leaf.u0Den := Int.toNat_of_nonneg hu0DenPos.le
      exact_mod_cast this
    have hu0_get : ∀ i : Fin B,
        (leaf.u0Nums.map fun x => mkRat x leaf.u0Den.toNat).getD i.val (mkRat 0 1) =
        (leaf.u0Nums.getD i.val 0 : ℚ) / (leaf.u0Den : ℚ) := by
      intro i
      have hi : i.val < leaf.u0Nums.size := by omega
      simp [Array.getD, hi, Rat.mkRat_eq_div, hu0DenToNat]
    have hokU0 : (allArray leaf.u0Nums (0 ≤ ·) && leaf.u0Nums.toList.sum == leaf.u0Den) =
        (leaf.u0Nums.toList.all (0 ≤ ·) && leaf.u0Nums.toList.sum == leaf.u0Den) := by
      rw [allArray_eq_toList_all]
    have hokU0H : allArray (leaf.u0Nums.map fun x => mkRat x leaf.u0Den.toNat) (· ≤ H) =
        (List.finRange B).all fun i => (leaf.u0Nums.getD i.val 0 : ℚ) / (leaf.u0Den : ℚ) ≤ H := by
      rw [allArray_eq_toList_all]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, decide_eq_true_eq, List.mem_finRange]
      constructor
      · intro h i
        have hi : i.val < leaf.u0Nums.size := by omega
        have hmem : mkRat (leaf.u0Nums[i.val]) leaf.u0Den.toNat ∈
            (leaf.u0Nums.map fun x => mkRat x leaf.u0Den.toNat).toList := by
          rw [Array.toList_map]; exact List.mem_map_of_mem (Array.getElem_mem_toList hi)
        have hle := h _ hmem
        simpa [Array.getD, hi, Rat.mkRat_eq_div, hu0DenToNat] using hle
      · intro h q hq
        rw [Array.toList_map] at hq
        rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩
        rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
        have hidxS : idx < leaf.u0Nums.size := by simpa using hidx
        have hidxB : idx < B := by omega
        have hle := h ⟨idx, hidxB⟩
        simpa [Array.getD, hidxS, Rat.mkRat_eq_div, hu0DenToNat] using hle
    have hlinEq : leafLinVecs B H (extraCuts.map Array.ofFn) =
        (DiskCovering.N30.Lower.Energy.SchurRLT.leafLinVecs B H extraCuts).map Array.ofFn := leafLinVecs_eq B H extraCuts
    have hszLin : (leafLinVecs B H (extraCuts.map Array.ofFn)).size =
        (DiskCovering.N30.Lower.Energy.SchurRLT.leafLinVecs B H extraCuts).size := by rw [hlinEq, Array.size_map]
    rw [hokU0, hokU0H, hszLin]
    by_cases hok2 : ((leaf.u0Nums.toList.all (0 ≤ ·) && leaf.u0Nums.toList.sum == leaf.u0Den) &&
        ((List.finRange B).all fun i => (leaf.u0Nums.getD i.val 0 : ℚ) / (leaf.u0Den : ℚ) ≤ H) &&
        leaf.rltTriples.all fun tr => tr.a ≤ tr.b && tr.b < (DiskCovering.N30.Lower.Energy.SchurRLT.leafLinVecs B H extraCuts).size && 0 ≤ tr.weight) = true
    · simp only [hok2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hfin : List.range B = (List.finRange B).map Fin.val := (list_map_val_finRange B).symm
      have hpref_eq : ∀ k : Fin B,
          (Array.ofFn fun k : Fin (B + 1) =>
            (List.range k.val).foldl (fun acc i => acc + (leaf.u0Nums.map fun x => mkRat x leaf.u0Den.toNat).getD i (mkRat 0 1))
              (mkRat 0 1)).getD k.val (mkRat 0 1) =
          ((List.finRange B).filter (fun i => i.val < k.val)).foldl
            (fun acc i => acc + (leaf.u0Nums.getD i.val 0 : ℚ) / (leaf.u0Den : ℚ)) 0 := by
        intro k
        have hkLt : k.val < B + 1 := by omega
        have hget : (Array.ofFn fun k : Fin (B + 1) =>
            (List.range k.val).foldl (fun acc i => acc + (leaf.u0Nums.map fun x => mkRat x leaf.u0Den.toNat).getD i (mkRat 0 1))
              (mkRat 0 1)).getD k.val (mkRat 0 1) =
            (List.range k.val).foldl (fun acc i => acc + (leaf.u0Nums.map fun x => mkRat x leaf.u0Den.toNat).getD i (mkRat 0 1))
              (mkRat 0 1) :=
          array_getD_ofFn (B := B + 1) (fun k : Fin (B + 1) =>
            (List.range k.val).foldl (fun acc i => acc + (leaf.u0Nums.map fun x => mkRat x leaf.u0Den.toNat).getD i (mkRat 0 1))
              (mkRat 0 1)) ⟨k.val, hkLt⟩ (mkRat 0 1)
        rw [hget]
        have hflt : ((List.finRange B).filter (fun i => i.val < k.val)).map Fin.val = List.range k.val := by
          have h1 : ∀ l : List (Fin B),
              (l.filter (fun i => i.val < k.val)).map Fin.val = (l.map Fin.val).filter (· < k.val) := by
            intro l; induction l with
            | nil => rfl
            | cons x xs ih =>
              simp only [List.filter_cons, List.map_cons]
              by_cases hx : x.val < k.val
              · simp only [hx, decide_true, ↓reduceIte, List.map_cons, ih]
              · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
          rw [h1, list_map_val_finRange]
          have h2 : ∀ n m : Nat, m ≤ n → (List.range n).filter (· < m) = List.range m := by
            intro n; induction n with
            | zero =>
              intro m hm
              have hm0 : m = 0 := by omega
              subst hm0; rfl
            | succ n ih =>
              intro m hm
              rw [List.range_succ, List.filter_append]
              by_cases hmn : m ≤ n
              · rw [ih m hmn]; simp [show ¬ n < m by omega]
              · have hmeq : m = n + 1 := by omega
                subst hmeq
                rw [List.range_succ]
                have hfl : (List.range n).filter (· < n + 1) = List.range n := by
                  rw [List.filter_eq_self]; intro x hx; simp [Nat.lt_trans (List.mem_range.mp hx) (Nat.lt_succ_self n)]
                rw [hfl]; simp
          exact h2 B k.val k.isLt.le
        have hfold_congr : ∀ (l : List (Fin B)) (acc : ℚ),
            (l.map Fin.val).foldl (fun a i => a + (leaf.u0Nums.map fun x => mkRat x leaf.u0Den.toNat).getD i (mkRat 0 1)) acc =
            l.foldl (fun a i => a + (leaf.u0Nums.getD i.val 0 : ℚ) / (leaf.u0Den : ℚ)) acc := by
          intro l; induction l with
          | nil => intro acc; rfl
          | cons x xs ih => intro acc; simp only [List.map_cons, List.foldl_cons, hu0_get x]; exact ih _
        rw [← hflt, hfold_congr, mkRat_zero_one]
      have hpairs_eq : ((List.range B).flatMap fun j => (List.range B).filterMap fun k =>
            if j < k then some (j, k) else none) =
          (((List.finRange B).flatMap fun j => (List.finRange B).filterMap fun k =>
            if j.val < k.val then some (j, k) else none).map fun jk : Fin B × Fin B => (jk.1.val, jk.2.val)) := by
        rw [hfin, List.flatMap_map, List.map_flatMap]
        congr 1; funext j
        rw [List.filterMap_map, List.map_filterMap]
        congr 1; funext k; dsimp only [Function.comp_apply]
        split_ifs <;> rfl
      have hcurv_eq : ∀ (ps : List (Fin B × Fin B)) (acc : List (Fin B × Fin B × ℚ × ℚ × ℚ)),
          (ps.map fun jk : Fin B × Fin B => (jk.1.val, jk.2.val)).foldlM (m := Option)
            (fun (accN : List (Nat × Nat × ℚ × ℚ × ℚ)) (jk : Nat × Nat) =>
              let (j, k) := jk
              let w := ratOfInt 2 * kEntryQNative B denK kTri j k
              if w == mkRat 0 1 then some accN
              else
                let m := k - j
                let xiLo := max (mkRat 0 1) (mkRat 1 1 - ratOfNat (B - m) * H)
                let xiHi := min (ratOfNat m * H) (mkRat 1 1)
                let alpha :=
                  (Array.ofFn fun kk : Fin (B + 1) =>
                    (List.range kk.val).foldl (fun acc i => acc + (leaf.u0Nums.map fun x => mkRat x leaf.u0Den.toNat).getD i (mkRat 0 1)) (mkRat 0 1)).getD k (mkRat 0 1) -
                  (Array.ofFn fun kk : Fin (B + 1) =>
                    (List.range kk.val).foldl (fun acc i => acc + (leaf.u0Nums.map fun x => mkRat x leaf.u0Den.toNat).getD i (mkRat 0 1)) (mkRat 0 1)).getD j (mkRat 0 1)
                match pairCurvatureLowerQ ops leaf.mode w alpha xiLo xiHi with
                | none => none
                | some cLo => some ((j, k, w, alpha, cLo) :: accN))
            (acc.map fun t => (t.1.val, t.2.1.val, t.2.2.1, t.2.2.2.1, t.2.2.2.2)) =
          (ps.foldlM (m := Option) (fun (acc : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (jk : Fin B × Fin B) =>
            let (j, k) := jk
            let w := 2 * kEntryQ B denK kTri j.val k.val
            if w == 0 then some acc
            else
              let m := k.val - j.val
              let xiLo := max (0 : ℚ) (1 - ((B - m : Nat) : ℚ) * H)
              let xiHi := min ((m : ℚ) * H) 1
              let alpha :=
                ((List.finRange B).filter (fun i => i.val < k.val)).foldl (fun acc i => acc + (leaf.u0Nums.getD i.val 0 : ℚ) / (leaf.u0Den : ℚ)) 0 -
                ((List.finRange B).filter (fun i => i.val < j.val)).foldl (fun acc i => acc + (leaf.u0Nums.getD i.val 0 : ℚ) / (leaf.u0Den : ℚ)) 0
              match pairCurvatureLowerQ ops leaf.mode w alpha xiLo xiHi with
              | none => none
              | some cLo => some ((j, k, w, alpha, cLo) :: acc)) acc).map
            (List.map fun t => (t.1.val, t.2.1.val, t.2.2.1, t.2.2.2.1, t.2.2.2.2)) := by
        intro ps; induction ps with
        | nil => intro acc; rfl
        | cons jk rest ih =>
          intro acc; rcases jk with ⟨j, k⟩
          simp only [List.map_cons, List.foldlM_cons]
          have hw_eq : ratOfInt 2 * kEntryQNative B denK kTri j.val k.val =
              2 * kEntryQ B denK kTri j.val k.val := by
            simp only [ratOfInt_eq, kEntryQNative_eq]; rfl
          have hstep :
              (let w := ratOfInt 2 * kEntryQNative B denK kTri j.val k.val
               if w == mkRat 0 1 then some (acc.map fun t => (t.1.val, t.2.1.val, t.2.2.1, t.2.2.2.1, t.2.2.2.2))
               else
                 let m := k.val - j.val
                 let xiLo := max (mkRat 0 1) (mkRat 1 1 - ratOfNat (B - m) * H)
                 let xiHi := min (ratOfNat m * H) (mkRat 1 1)
                 let alpha :=
                   (Array.ofFn fun kk : Fin (B + 1) =>
                     (List.range kk.val).foldl (fun acc i => acc + (leaf.u0Nums.map fun x => mkRat x leaf.u0Den.toNat).getD i (mkRat 0 1)) (mkRat 0 1)).getD k.val (mkRat 0 1) -
                   (Array.ofFn fun kk : Fin (B + 1) =>
                     (List.range kk.val).foldl (fun acc i => acc + (leaf.u0Nums.map fun x => mkRat x leaf.u0Den.toNat).getD i (mkRat 0 1)) (mkRat 0 1)).getD j.val (mkRat 0 1)
                 match pairCurvatureLowerQ ops leaf.mode w alpha xiLo xiHi with
                 | none => none
                 | some cLo => some ((j.val, k.val, w, alpha, cLo) :: acc.map fun t => (t.1.val, t.2.1.val, t.2.2.1, t.2.2.2.1, t.2.2.2.2))) =
              (let w := 2 * kEntryQ B denK kTri j.val k.val
               if w == 0 then some acc
               else
                 let m := k.val - j.val
                 let xiLo := max (0 : ℚ) (1 - ((B - m : Nat) : ℚ) * H)
                 let xiHi := min ((m : ℚ) * H) 1
                 let alpha :=
                   ((List.finRange B).filter (fun i => i.val < k.val)).foldl (fun acc i => acc + (leaf.u0Nums.getD i.val 0 : ℚ) / (leaf.u0Den : ℚ)) 0 -
                   ((List.finRange B).filter (fun i => i.val < j.val)).foldl (fun acc i => acc + (leaf.u0Nums.getD i.val 0 : ℚ) / (leaf.u0Den : ℚ)) 0
                 match pairCurvatureLowerQ ops leaf.mode w alpha xiLo xiHi with
                 | none => none
                 | some cLo => some ((j, k, w, alpha, cLo) :: acc)).map
                (List.map fun t => (t.1.val, t.2.1.val, t.2.2.1, t.2.2.2.1, t.2.2.2.2)) := by
            dsimp only
            rw [hpref_eq j, hpref_eq k, hw_eq, mkRat_zero_one, mkRat_one_one, ratOfNat_eq, ratOfNat_eq]
            split_ifs
            · rfl
            · cases pairCurvatureLowerQ ops leaf.mode _ _ _ _ <;> rfl
          rw [hstep]
          cases hopt : (let w := 2 * kEntryQ B denK kTri j.val k.val
            if w == 0 then some acc
            else
              let m := k.val - j.val
              let xiLo := max (0 : ℚ) (1 - ((B - m : Nat) : ℚ) * H)
              let xiHi := min ((m : ℚ) * H) 1
              let alpha :=
                ((List.finRange B).filter (fun i => i.val < k.val)).foldl (fun acc i => acc + (leaf.u0Nums.getD i.val 0 : ℚ) / (leaf.u0Den : ℚ)) 0 -
                ((List.finRange B).filter (fun i => i.val < j.val)).foldl (fun acc i => acc + (leaf.u0Nums.getD i.val 0 : ℚ) / (leaf.u0Den : ℚ)) 0
              match pairCurvatureLowerQ ops leaf.mode w alpha xiLo xiHi with
              | none => none
              | some cLo => some ((j, k, w, alpha, cLo) :: acc))
          · rfl
          · exact ih _
      have hcurv := hcurv_eq ((List.finRange B).flatMap fun j =>
          (List.finRange B).filterMap fun k => if j.val < k.val then some (j, k) else none) []
      dsimp only at hcurv
      simp only [List.map_nil] at hcurv
      rw [hpairs_eq, hcurv]
      cases hco : List.foldlM (m := Option) _ [] ((List.finRange B).flatMap fun j =>
          (List.finRange B).filterMap fun k => if j.val < k.val then some (j, k) else none) with
      | none => rfl
      | some pList =>
        simp only [Option.map_some]
        rw [← checkSymmetricInt_eq]
        exact congrArg (HermitianSchurNative.checkSymmetricTable B)
          (rltLeaf_mat_eq ops B denK kTri H rhsTarget extraCuts leaf hu0_get pList)
    · simp only [hok2, Bool.not_false, ↓reduceIte]
  · simp only [hhdr, Bool.not_false, ↓reduceIte]

theorem checkRLTLeaf_std_eq (B denK : Nat) (kTri : Array Int) (H rhsTarget : ℚ)
    (extraCuts : List (Fin B → ℚ)) (leaf : RLTLeaf B) :
    checkRLTLeaf IvOps.std HermitianSchurNative.checkSymmetricTable B denK kTri H rhsTarget
        (extraCuts.map Array.ofFn) leaf =
      DiskCovering.N30.Lower.Energy.SchurRLT.checkRLTLeaf B denK kTri H rhsTarget extraCuts leaf := by
  rw [checkRLTLeaf_eq_checkSymInt]
  unfold DiskCovering.N30.Lower.Energy.SchurRLT.checkRLTLeaf
  dsimp only
  have hcurv : ∀ (mode : CurvatureMode) (w alpha xiLo xiHi : ℚ),
      pairCurvatureLowerQ IvOps.std mode w alpha xiLo xiHi =
        DiskCovering.N30.Lower.Energy.SchurRLT.pairCurvatureLowerQ mode w alpha xiLo xiHi := pairCurvatureLowerQ_std_eq
  have hmat : ∀ u0 linVecs pList,
      rltLeafIntMatNat IvOps.std B denK kTri rhsTarget u0 linVecs leaf.rltDen leaf.rltTriples leaf.qScale pList =
        DiskCovering.N30.Lower.Energy.SchurRLT.rltLeafIntMat B denK kTri rhsTarget u0 linVecs leaf.rltDen leaf.rltTriples leaf.qScale pList := by
    intro u0 linVecs pList
    funext i j
    unfold rltLeafIntMatNat DiskCovering.N30.Lower.Energy.SchurRLT.rltLeafIntMat rltLeafS0SymNat DiskCovering.N30.Lower.Energy.SchurRLT.rltLeafS0Sym
      rltLeafDebNat DiskCovering.N30.Lower.Energy.SchurRLT.rltLeafDeb rltLeafErrQNat DiskCovering.N30.Lower.Energy.SchurRLT.rltLeafErrQ
      rltLeafTIvNat DiskCovering.N30.Lower.Energy.SchurRLT.rltLeafTIv IvOps.std
    simp only [fixedLoQ_eq, fixedHiQ_eq, DiskCovering.N30.Lower.Energy.SchurRLT.fixedLoQ, DiskCovering.N30.Lower.Energy.SchurRLT.fixedHiQ]
  simp only [hcurv, hmat]; rfl

theorem checkHyperplaneTree_std_eq (B denK : Nat) (kTri : Array Int) (H rhsTarget : ℚ) :
    ∀ (cuts : List (Fin B → ℚ)) (tree : HyperplaneTree B),
      checkHyperplaneTree IvOps.std HermitianSchurNative.checkSymmetricTable B denK kTri H rhsTarget
          (cuts.map Array.ofFn) tree =
        DiskCovering.N30.Lower.Energy.SchurRLT.checkHyperplaneTree B denK kTri H rhsTarget cuts tree
  | cuts, .leaf data => checkRLTLeaf_std_eq B denK kTri H rhsTarget cuts data
  | cuts, .split v tNum tDen left right => by
      unfold checkHyperplaneTree DiskCovering.N30.Lower.Energy.SchurRLT.checkHyperplaneTree
      by_cases hcond : (v.size == B && 0 < tDen) = true
      · simp only [hcond, Bool.true_and]
        have hpos : 0 < tDen := (Bool.and_eq_true_iff.mp hcond).2 |> of_decide_eq_true
        have htoNat : ((tDen.toNat : Nat) : ℚ) = (tDen : ℚ) := by
          have : (tDen.toNat : Int) = tDen := Int.toNat_of_nonneg hpos.le
          exact_mod_cast this
        have htQ : mkRat tNum tDen.toNat = (tNum : ℚ) / (tDen : ℚ) := by
          rw [Rat.mkRat_eq_div, htoNat]
        have hL : cuts.map Array.ofFn ++ [Array.ofFn fun i : Fin B => mkRat tNum tDen.toNat - ratOfInt (v.getD i.val 0)] =
            (cuts ++ [fun i : Fin B => (tNum : ℚ) / (tDen : ℚ) - (v.getD i.val 0 : ℚ)]).map Array.ofFn := by
          rw [List.map_append, List.map_singleton]; simp only [htQ, ratOfInt_eq]
        have hR : cuts.map Array.ofFn ++ [Array.ofFn fun i : Fin B => ratOfInt (v.getD i.val 0) - mkRat tNum tDen.toNat] =
            (cuts ++ [fun i : Fin B => (v.getD i.val 0 : ℚ) - (tNum : ℚ) / (tDen : ℚ)]).map Array.ofFn := by
          rw [List.map_append, List.map_singleton]; simp only [htQ, ratOfInt_eq]
        rw [hL, hR, checkHyperplaneTree_std_eq B denK kTri H rhsTarget _ left,
          checkHyperplaneTree_std_eq B denK kTri H rhsTarget _ right]
      · simp [hcond]

/-- **Exact `IvOps.std` Equivalence for Schur-RLT Certificates**:
when instantiated with `IvOps.std`, `HermitianSchurNative.checkTerms`, and
`HermitianSchurNative.checkSymmetricTable`, the native checker equals
`SchurRLT.checkSchurRLTCert` identically on every certificate. -/
theorem checkSchurRLTCert_std_eq (cert : SchurRLTCert) :
    checkSchurRLTCert IvOps.std HermitianSchurNative.checkTerms
        HermitianSchurNative.checkSymmetricTable cert =
      DiskCovering.N30.Lower.Energy.SchurRLT.checkSchurRLTCert cert := by
  unfold checkSchurRLTCert DiskCovering.N30.Lower.Energy.SchurRLT.checkSchurRLTCert
  dsimp only
  rw [checkSchurHeaderGuard_std_eq, checkDihedralGroup_eq, checkSchurBlock_eq,
    ratDiv_eq, ratOfInt_eq, ratOfNat_eq, ← pow_two]
  cases DiskCovering.N30.Lower.Energy.SchurRLT.checkSchurHeaderGuard cert
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases DiskCovering.N30.Lower.Energy.SchurRLT.checkDihedralGroup cert.B cert.kTri cert.symGroup cert.symC0 with
    | none => rfl
    | some symCuts =>
      simp only [Option.map_some]
      rw [checkHyperplaneTree_std_eq]

/-- Bundle soundness for `IvOps.std`: every decoded certificate in a checked Schur-RLT
bundle satisfies `SchurRLT.checkSchurRLTCert cert = true`. -/
theorem checkSchurBundleFromArray_std_sound (data : Array Int)
    (certs : Array SchurRLTCert) (cnt : Nat)
    (hdec : decodeSchurBundle data = some certs)
    (hchk : checkSchurBundleFromArray IvOps.std HermitianSchurNative.checkTerms
      HermitianSchurNative.checkSymmetricTable data = some cnt) :
    certs.size = cnt ∧ 0 < cnt ∧
      ∀ cert ∈ certs.toList, DiskCovering.N30.Lower.Energy.SchurRLT.checkSchurRLTCert cert = true := by
  unfold checkSchurBundleFromArray at hchk
  rw [hdec] at hchk; dsimp only at hchk
  split_ifs at hchk with hok
  simp only [Option.some.injEq] at hchk; subst hchk
  rw [allArray_eq_toList_all] at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hok
  have hpos : 0 < certs.size := by
    by_contra h0
    have hemp : certs.isEmpty = true := Array.isEmpty_iff_size_eq_zero.mpr (by omega)
    rw [hemp] at hok; cases hok.1
  refine ⟨rfl, hpos, fun cert hmem => ?_⟩
  rw [← checkSchurRLTCert_std_eq]
  exact hok.2 cert hmem

/-! ### Direct Arbitrary-`IvOps` Soundness for Native Schur-RLT -/

private theorem rlt_leaf_psd_strict_pos_nat (ops : IvOps) (hops : ops.Sound)
    {B denK : Nat} (kTri : Array Int) (rhsTarget : ℚ)
    (u0 : Fin B → ℚ) (linVecs : Array (Fin B → ℚ)) (rltDen : Int) (rltTriples : List RLTTriple)
    (qScale : Int) (hqPos : 0 < qScale)
    (pList : List (Fin B × Fin B × ℚ × ℚ × ℚ))
    (u : Fin B → ℝ) (hsum : ∑ i : Fin B, u i = 1)
    (hchk : DiskCovering.Energy.Schur.Exact.HermitianSchur.checkSymmetricInt
      (rltLeafIntMatNat ops B denK kTri rhsTarget u0 linVecs rltDen rltTriples qScale pList) = true) :
    let F0 : ℝ := (∑ j : Fin B, (kEntryQ B denK kTri j.val j.val : ℝ)) +
      (pList.map fun (_, _, w, alpha, _) => (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ))).sum
    let gVec (t : Fin B) : ℝ :=
      (pList.map fun (j, k, w, alpha, _) =>
        if j.val ≤ t.val ∧ t.val < k.val then -2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) else 0).sum
    let gRaw (t1 t2 : Fin B) : ℚ := pList.foldl (fun acc (j, k, _, _, cLo) =>
      if j.val ≤ t1.val && t1.val < k.val && j.val ≤ t2.val && t2.val < k.val then acc + cLo else acc) 0
    let gu0 (i : Fin B) : ℚ := ((List.finRange B).map fun j => gRaw i j * u0 j).sum
    let u0Gu0 : ℚ := ((List.finRange B).map fun i => u0 i * gu0 i).sum
    let cConst : ℝ := F0 - (∑ i : Fin B, gVec i * (u0 i : ℝ)) + ((u0Gu0 / 2 : ℚ) : ℝ) * (2 * Real.pi) ^ 2
    let gLin (i : Fin B) : ℝ := gVec i - (gu0 i : ℝ) * (2 * Real.pi) ^ 2
    let Tmat (i j : Fin B) : ℝ :=
      cConst + (gLin i + gLin j) / 2 + ((gRaw i j / 2 : ℚ) : ℝ) * (2 * Real.pi) ^ 2 -
        ((rhsTarget : ℝ) + (DiskCovering.N30.Lower.Energy.SchurRLT.evalRLTEntry B linVecs rltDen rltTriples i j : ℝ))
    0 < ∑ i : Fin B, ∑ j : Fin B, Tmat i j * u i * u j := by
  intro F0 gVec gRaw gu0 u0Gu0 cConst gLin Tmat
  have hPSD := DiskCovering.Energy.Schur.Exact.HermitianSchur.checkSymmetricInt_sound _ hchk u
  let twoPiSq := ops.mul FixedIv.twoPi FixedIv.twoPi
  have h2piSq : twoPiSq.Contains ((2 * Real.pi) ^ 2) := by
    rw [pow_two]; exact hops.mul_contains FixedIv.twoPi_contains FixedIv.twoPi_contains
  have hlist_rat_sum2 : ∀ (l : List (Fin B)) (f : Fin B → ℚ),
      ((l.map f).sum : ℝ) = (l.map fun x => (f x : ℝ)).sum := by
    intro l f; induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]
  have hdiagSum : (((List.finRange B).map fun j => kEntryQ B denK kTri j.val j.val).sum : ℝ) =
      ∑ j : Fin B, (kEntryQ B denK kTri j.val j.val : ℝ) := by
    rw [hlist_rat_sum2, ← Fin.sum_univ_def]
  have hF0_iv : (pList.foldl (fun acc (_, _, w, alpha, _) =>
      FixedIv.add acc (ops.mul (FixedIv.ofRat w)
        (ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
      (FixedIv.ofRat (((List.finRange B).map fun j => kEntryQ B denK kTri j.val j.val).sum))).Contains F0 := by
    have hl : ∀ (l : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (accIv : FixedIv) (accR : ℝ),
        accIv.Contains accR →
        (l.foldl (fun acc (_, _, w, alpha, _) =>
          FixedIv.add acc (ops.mul (FixedIv.ofRat w)
            (ops.cos (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha))))) accIv).Contains
          (accR + (l.map fun (_, _, w, alpha, _) => (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ))).sum) := by
      intro l; induction l with
      | nil => intro aI aR h; simpa using h
      | cons x xs ih =>
        intro aI aR h; rcases x with ⟨j, k, w, alpha, cLo⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have ht := hops.mul_contains (FixedIv.ofRat_contains w)
          (hops.cos_contains (hops.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains alpha)))
        have h1 := ih _ (aR + (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ))) (FixedIv.add_contains h ht)
        simpa [add_assoc] using h1
    have hdiag_cont : (FixedIv.ofRat (((List.finRange B).map fun j => kEntryQ B denK kTri j.val j.val).sum)).Contains
        (∑ j : Fin B, (kEntryQ B denK kTri j.val j.val : ℝ)) := by
      rw [← hdiagSum]; exact FixedIv.ofRat_contains _
    exact hl pList _ _ hdiag_cont
  have hg_iv : ∀ t : Fin B, (pList.foldl (fun acc (j, k, w, alpha, _) =>
      if j.val ≤ t.val && t.val < k.val then
        FixedIv.add acc (ops.mul FixedIv.twoPi
          (ops.mul (FixedIv.ofRat (-w)) (ops.sin (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
      else acc) FixedIv.zero).Contains (gVec t) := by
    intro t
    have hl : ∀ (l : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (accIv : FixedIv) (accR : ℝ),
        accIv.Contains accR →
        (l.foldl (fun acc (j, k, w, alpha, _) =>
          if j.val ≤ t.val && t.val < k.val then
            FixedIv.add acc (ops.mul FixedIv.twoPi
              (ops.mul (FixedIv.ofRat (-w)) (ops.sin (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
          else acc) accIv).Contains
          (accR + (l.map fun (j, k, w, alpha, _) =>
            if j.val ≤ t.val ∧ t.val < k.val then -2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) else 0).sum) := by
      intro l; induction l with
      | nil => intro aI accR h; simpa using h
      | cons x xs ih =>
        intro aI accR h; rcases x with ⟨j, k, w, alpha, cLo⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, Bool.and_eq_true, decide_eq_true_eq]
        split_ifs with hjt
        · have hs := hops.sin_contains (hops.mul_contains FixedIv.twoPi_contains (FixedIv.ofRat_contains alpha))
          have hm1 := hops.mul_contains (FixedIv.ofRat_contains (-w)) hs
          have hm2 := hops.mul_contains FixedIv.twoPi_contains hm1
          have hadd := FixedIv.add_contains h hm2
          have heq : accR + 2 * Real.pi * (((-w : ℚ) : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ))) =
              accR + -2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) := by push_cast; ring
          rw [heq] at hadd
          simpa [add_assoc] using ih _ _ hadd
        · simpa [add_assoc] using ih aI accR h
    simpa [gVec] using hl pList FixedIv.zero 0 FixedIv.zero_contains
  have hgDot_iv : ((List.finRange B).foldl (fun acc ii =>
      FixedIv.add acc (ops.mul (pList.foldl (fun acc (ja, ka, w, alpha, _) =>
        if ja.val ≤ ii.val && ii.val < ka.val then
          FixedIv.add acc (ops.mul FixedIv.twoPi
            (ops.mul (FixedIv.ofRat (-w)) (ops.sin (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
        else acc) FixedIv.zero) (FixedIv.ofRat (u0 ii)))) FixedIv.zero).Contains
      (∑ ii : Fin B, gVec ii * (u0 ii : ℝ)) := by
    have hl : ∀ (l : List (Fin B)) (accIv : FixedIv) (accR : ℝ),
        accIv.Contains accR →
        (l.foldl (fun acc ii =>
          FixedIv.add acc (ops.mul (pList.foldl (fun acc (ja, ka, w, alpha, _) =>
            if ja.val ≤ ii.val && ii.val < ka.val then
              FixedIv.add acc (ops.mul FixedIv.twoPi
                (ops.mul (FixedIv.ofRat (-w)) (ops.sin (ops.mul FixedIv.twoPi (FixedIv.ofRat alpha)))))
            else acc) FixedIv.zero) (FixedIv.ofRat (u0 ii)))) accIv).Contains
          (accR + (l.map fun ii => gVec ii * (u0 ii : ℝ)).sum) := by
      intro l; induction l with
      | nil => intro aI aR h; simpa using h
      | cons x xs ih =>
        intro aI aR h; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have h1 := FixedIv.add_contains h (hops.mul_contains (hg_iv x) (FixedIv.ofRat_contains (u0 x)))
        simpa [add_assoc] using ih _ _ h1
    simpa [← Fin.sum_univ_def] using hl (List.finRange B) FixedIv.zero 0 FixedIv.zero_contains
  have htIv_cont : ∀ i j : Fin B,
      (rltLeafTIvNat ops B denK kTri rhsTarget u0 linVecs rltDen rltTriples pList i j).Contains (Tmat i j) := by
    intro i j
    unfold rltLeafTIvNat
    have hcIv := FixedIv.add_contains (FixedIv.sub_contains hF0_iv hgDot_iv)
      (hops.mul_contains (FixedIv.ofRat_contains (u0Gu0 / 2)) h2piSq)
    have hgLinI := FixedIv.sub_contains (hg_iv i) (hops.mul_contains (FixedIv.ofRat_contains (gu0 i)) h2piSq)
    have hgLinJ := FixedIv.sub_contains (hg_iv j) (hops.mul_contains (FixedIv.ofRat_contains (gu0 j)) h2piSq)
    have hhalfG := FixedIv.divPosInt_contains (by decide : (0 : Int) < 2) (FixedIv.add_contains hgLinI hgLinJ)
    have hhalfQ := hops.mul_contains (FixedIv.ofRat_contains (gRaw i j / 2)) h2piSq
    have hsub := FixedIv.sub_contains (FixedIv.add_contains (FixedIv.add_contains hcIv hhalfG) hhalfQ)
      (FixedIv.ofRat_contains (rhsTarget + DiskCovering.N30.Lower.Energy.SchurRLT.evalRLTEntry B linVecs rltDen rltTriples i j))
    have hEq : (((F0 - ∑ ii : Fin B, gVec ii * (u0 ii : ℝ)) + ((u0Gu0 / 2 : ℚ) : ℝ) * (2 * Real.pi) ^ 2) +
        ((gVec i - (gu0 i : ℝ) * (2 * Real.pi) ^ 2) +
         (gVec j - (gu0 j : ℝ) * (2 * Real.pi) ^ 2)) / ((2 : Int) : ℝ) +
        ((gRaw i j / 2 : ℚ) : ℝ) * (2 * Real.pi) ^ 2 -
        ((rhsTarget + DiskCovering.N30.Lower.Energy.SchurRLT.evalRLTEntry B linVecs rltDen rltTriples i j : ℚ) : ℝ)) = Tmat i j := by
      dsimp [Tmat, cConst, gLin]; push_cast; ring
    rwa [hEq] at hsub
  have hqR : (0 : ℝ) < (qScale : ℝ) := by exact_mod_cast hqPos
  let S0 : Fin B → Fin B → Int :=
    rltLeafS0SymNat ops B denK kTri rhsTarget u0 linVecs rltDen rltTriples qScale pList
  let E : Fin B → Fin B → ℝ := fun i j =>
    (rltLeafErrQNat ops B denK kTri rhsTarget u0 linVecs rltDen rltTriples qScale pList i j : ℝ) / (qScale : ℝ)
  let deb : Fin B → Int :=
    rltLeafDebNat ops B denK kTri rhsTarget u0 linVecs rltDen rltTriples qScale pList
  have hE_sym : ∀ i j : Fin B, E i j = E j i := by
    intro i j; dsimp [E, rltLeafErrQNat]; rw [rltLeafTIvNat_symm]
  have hErr : ∀ i j : Fin B, |Tmat i j - (S0 i j : ℝ) / (qScale : ℝ)| ≤ E i j := by
    intro i j
    set iv := rltLeafTIvNat ops B denK kTri rhsTarget u0 linVecs rltDen rltTriples pList i j
    have hS0_eq : S0 i j = fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S := by
      dsimp [S0, rltLeafS0SymNat]
      by_cases hij : i.val ≤ j.val
      · simp only [hij, ↓reduceIte]; rfl
      · simp only [hij, ↓reduceIte]
        rw [rltLeafTIvNat_symm ops B denK kTri rhsTarget u0 linVecs rltDen rltTriples pList j i]
    have hcont := htIv_cont i j
    dsimp [E, rltLeafErrQNat]; rw [hS0_eq]
    rw [le_div_iff₀ hqR]
    have hmul : |Tmat i j - (fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S : ℝ) / (qScale : ℝ)| * (qScale : ℝ) =
        |Tmat i j * (qScale : ℝ) - (fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S : ℝ)| := by
      calc |Tmat i j - (fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S : ℝ) / (qScale : ℝ)| * (qScale : ℝ)
          = |Tmat i j - (fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S : ℝ) / (qScale : ℝ)| * |(qScale : ℝ)| := by
              rw [abs_of_pos hqR]
        _ = |(Tmat i j - (fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S : ℝ) / (qScale : ℝ)) * (qScale : ℝ)| :=
              (abs_mul _ _).symm
        _ = |Tmat i j * (qScale : ℝ) - (fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S : ℝ)| := by
              congr 1; field_simp [hqR.ne']
    rw [hmul, Rat.cast_max, Rat.cast_abs, Rat.cast_abs]
    simp only [fixedLoQ_eq, fixedHiQ_eq, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast]
    have h1 : ((iv.lo : ℝ) / (S : ℝ)) * (qScale : ℝ) ≤ Tmat i j * (qScale : ℝ) :=
      mul_le_mul_of_nonneg_right hcont.1 hqR.le
    have h2 : Tmat i j * (qScale : ℝ) ≤ ((iv.hi : ℝ) / (S : ℝ)) * (qScale : ℝ) :=
      mul_le_mul_of_nonneg_right hcont.2 hqR.le
    rw [abs_le]; constructor
    · have := le_max_left (|(fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S : ℝ) - (iv.lo : ℝ) / (S : ℝ) * (qScale : ℝ)|)
        (|(iv.hi : ℝ) / (S : ℝ) * (qScale : ℝ) - (fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S : ℝ)|)
      have := le_abs_self ((fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S : ℝ) - (iv.lo : ℝ) / (S : ℝ) * (qScale : ℝ))
      linarith
    · have := le_max_right (|(fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S : ℝ) - (iv.lo : ℝ) / (S : ℝ) * (qScale : ℝ)|)
        (|(iv.hi : ℝ) / (S : ℝ) * (qScale : ℝ) - (fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S : ℝ)|)
      have := le_abs_self ((iv.hi : ℝ) / (S : ℝ) * (qScale : ℝ) - (fdivPos ((iv.lo + iv.hi) / 2 * qScale + S / 2) S : ℝ))
      linarith
  have hDeb : ∀ i : Fin B, (∑ j : Fin B, E i j) * (qScale : ℝ) < (deb i : ℝ) := by
    intro i
    set rowErr : ℚ := ((List.finRange B).map fun j =>
      rltLeafErrQNat ops B denK kTri rhsTarget u0 linVecs rltDen rltTriples qScale pList i j).sum
    have hsumE : (∑ j : Fin B, E i j) * (qScale : ℝ) = (rowErr : ℝ) := by
      dsimp [E]; rw [← Finset.sum_div, div_mul_cancel₀ _ hqR.ne', Fin.sum_univ_def, ← hlist_rat_sum2]
    rw [hsumE]
    have hdenPos : (0 : Int) < (rowErr.den : Int) := Int.natCast_pos.mpr rowErr.pos
    have hc := FixedIv.real_le_cdivPos rowErr.num (rowErr.den : Int) hdenPos
    have hq_eq : (rowErr : ℝ) = (rowErr.num : ℝ) / ((rowErr.den : Int) : ℝ) := by
      rw [Rat.cast_def]; push_cast; rfl
    dsimp [deb, rltLeafDebNat]; push_cast; linarith
  have hPSD' : 0 ≤ ∑ i : Fin B, ∑ j : Fin B,
      ((S0 i j - if i = j then deb i else 0 : Int) : ℝ) * u i * u j := by
    refine hPSD.trans_eq ?_
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    unfold rltLeafIntMatNat
    by_cases hij : i = j <;> simp [hij, S0, deb]
  exact gershgorin_strict_pos Tmat E S0 deb qScale hqPos hE_sym hErr hDeb u hsum hPSD'

theorem checkRLTLeaf_sound (ops : IvOps) (hops : ops.Sound)
    {B denK : Nat} {kTri : Array Int} {H rhsTarget : ℚ}
    {extraCuts : List (Fin B → ℚ)} {leaf : RLTLeaf B}
    (hchk : checkRLTLeaf ops HermitianSchurNative.checkSymmetricTable B denK kTri H rhsTarget
      (extraCuts.map Array.ofFn) leaf = true)
    (u : Fin B → ℝ) (hu0 : ∀ i, 0 ≤ u i) (huH : ∀ i, u i ≤ (H : ℝ))
    (hsum : ∑ i : Fin B, u i = 1)
    (hcuts : ∀ c ∈ extraCuts, 0 ≤ ∑ i : Fin B, (c i : ℝ) * u i) :
    (rhsTarget : ℝ) < boundaryFormF (fun j k => (kEntryQ B denK kTri j.val k.val : ℝ)) u := by
  rw [checkRLTLeaf_eq_checkSymInt] at hchk
  dsimp only at hchk
  have hhdr : (0 < leaf.u0Den && 0 < leaf.rltDen && 0 < leaf.qScale && leaf.u0Nums.size == B) = true := by
    cases h : (0 < leaf.u0Den && 0 < leaf.rltDen && 0 < leaf.qScale && leaf.u0Nums.size == B)
    · simp [h] at hchk
    · rfl
  simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hhdr
  rcases hhdr with ⟨⟨⟨hu0DenPos, hrltDenPos⟩, hqScalePos⟩, hu0Sz⟩
  set u0 : Fin B → ℚ := fun i => (leaf.u0Nums.getD i.val 0 : ℚ) / (leaf.u0Den : ℚ)
  set linVecs := DiskCovering.N30.Lower.Energy.SchurRLT.leafLinVecs B H extraCuts
  have hok2 : ((leaf.u0Nums.toList.all (0 ≤ ·) && leaf.u0Nums.toList.sum == leaf.u0Den) &&
      ((List.finRange B).all fun i => u0 i ≤ H) &&
      leaf.rltTriples.all fun tr => tr.a ≤ tr.b && tr.b < linVecs.size && 0 ≤ tr.weight) = true := by
    cases h : ((leaf.u0Nums.toList.all (0 ≤ ·) && leaf.u0Nums.toList.sum == leaf.u0Den) &&
      ((List.finRange B).all fun i => u0 i ≤ H) &&
      leaf.rltTriples.all fun tr => tr.a ≤ tr.b && tr.b < linVecs.size && 0 ≤ tr.weight)
    · dsimp only [u0, linVecs] at h; rw [h] at hchk; simp at hchk
    · rfl
  have hok2' : ((leaf.u0Nums.toList.all (0 ≤ ·) && leaf.u0Nums.toList.sum == leaf.u0Den) &&
      ((List.finRange B).all fun i => (leaf.u0Nums.getD i.val 0 : ℚ) / (leaf.u0Den : ℚ) ≤ H) &&
      leaf.rltTriples.all fun tr => tr.a ≤ tr.b && tr.b < (DiskCovering.N30.Lower.Energy.SchurRLT.leafLinVecs B H extraCuts).size && 0 ≤ tr.weight) = true := hok2
  rw [hok2'] at hchk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_finRange] at hok2
  rcases hok2 with ⟨⟨⟨hu0NN, hu0Sum⟩, _⟩, hRLTOk⟩
  let pref (k : Nat) : ℚ :=
    ((List.finRange B).filter (fun i => i.val < k)).foldl (fun acc i => acc + u0 i) 0
  let pairs : List (Fin B × Fin B) :=
    (List.finRange B).flatMap fun j =>
      (List.finRange B).filterMap fun k => if j.val < k.val then some (j, k) else none
  cases hcurv : pairs.foldlM (fun acc (j, k) =>
      let w := 2 * kEntryQ B denK kTri j.val k.val
      if w == 0 then some acc
      else
        let m := k.val - j.val
        let xiLo := max (0 : ℚ) (1 - ((B - m : Nat) : ℚ) * H)
        let xiHi := min ((m : ℚ) * H) 1
        let alpha := pref k.val - pref j.val
        match pairCurvatureLowerQ ops leaf.mode w alpha xiLo xiHi with
        | none => none
        | some cLo => some ((j, k, w, alpha, cLo) :: acc)) [] with
  | none =>
    have hcurv' := hcurv
    dsimp only [pairs, pref, u0] at hcurv'
    rw [hcurv'] at hchk
    simp at hchk
  | some pList =>
    have hcurv' := hcurv
    dsimp only [pairs, pref, u0] at hcurv'
    rw [hcurv'] at hchk
    dsimp only at hchk
    have hpsd := rlt_leaf_psd_strict_pos_nat ops hops kTri rhsTarget u0 linVecs leaf.rltDen
      leaf.rltTriples leaf.qScale hqScalePos pList u hsum hchk
    dsimp only at hpsd
    -- 1. All linear cuts in `linVecs` are nonnegative on `u`
    have hlin_nn : ∀ idx < linVecs.size,
        0 ≤ ∑ i : Fin B, (linVecs.getD idx (fun _ => 0) i : ℝ) * u i := by
      intro idx hidx
      have hmem : linVecs.getD idx (fun _ => 0) ∈ linVecs.toList := by
        simp [Array.getD, hidx]
      generalize hv : linVecs.getD idx (fun _ => 0) = v at hmem ⊢
      have hmem' : v ∈ ((List.finRange B).map fun i => fun j => if j == i then (1 : ℚ) else 0) ++
          ((List.finRange B).map fun i => fun j => if j == i then H - 1 else H) ++ extraCuts := by
        simpa [linVecs, DiskCovering.N30.Lower.Energy.SchurRLT.leafLinVecs] using hmem
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hmem'
      rcases hmem' with (⟨k, rfl⟩ | ⟨k, rfl⟩) | hc
      · have heq : (∑ i : Fin B, ((if i == k then (1 : ℚ) else 0 : ℚ) : ℝ) * u i) = u k := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hbk; simp [beq_false_of_ne hbk]
          · simp
        rw [heq]; exact hu0 k
      · have heq : (∑ i : Fin B, ((if i == k then H - 1 else H : ℚ) : ℝ) * u i) = (H : ℝ) - u k := by
          have h1 : ∀ i : Fin B, ((if i == k then H - 1 else H : ℚ) : ℝ) * u i =
              (H : ℝ) * u i - if i = k then u i else 0 := by
            intro i; by_cases hik : i = k <;> simp [hik]; ring
          simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one, Finset.sum_ite_eq']
          simp
        rw [heq]; linarith [huH k]
      · exact hcuts _ hc
    have hrlt_nn : 0 ≤ ∑ i : Fin B, ∑ j : Fin B,
        (DiskCovering.N30.Lower.Energy.SchurRLT.evalRLTEntry B linVecs leaf.rltDen leaf.rltTriples i j : ℝ) * u i * u j :=
      rlt_form_nonneg linVecs leaf.rltDen hrltDenPos leaf.rltTriples
        (fun tr htr => by
          have h := hRLTOk tr htr
          exact ⟨h.1.1.trans_lt h.1.2, h.1.2, h.2⟩) u hlin_nn
    -- 2. Relate `pList` entries to pairs `(j < k)` and `pairCurvatureLowerQ` lower bounds
    have hpref_sum : ∀ k : Nat, pref k = ∑ i : Fin B, if i.val < k then u0 i else 0 := by
      intro k; unfold pref
      have hf : ∀ (l : List (Fin B)) (acc : ℚ),
          (l.filter fun i => i.val < k).foldl (fun a i => a + u0 i) acc =
            acc + (l.map fun i => if i.val < k then u0 i else 0).sum := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons x xs ih =>
          intro acc; simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases hx : x.val < k <;> simp [hx, ih]; ring
      rw [hf, zero_add, Fin.sum_univ_def]
    have halpha_eq : ∀ j k : Fin B, j.val < k.val →
        pref k.val - pref j.val = ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u0 t else 0 := by
      intro j k hjk
      rw [hpref_sum k.val, hpref_sum j.val, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro t _
      by_cases h1 : t.val < j.val
      · simp [h1, show t.val < k.val by omega, show ¬ j.val ≤ t.val by omega]
      · by_cases h2 : t.val < k.val
        · simp [h1, h2, show j.val ≤ t.val by omega]
        · simp [h1, h2]
    have hcurv_inv : ∀ (ps : List (Fin B × Fin B)) (acc res : List (Fin B × Fin B × ℚ × ℚ × ℚ)),
        (∀ x ∈ ps, x.1.val < x.2.val) →
        ps.foldlM (fun a (j, k) =>
          let w := 2 * kEntryQ B denK kTri j.val k.val
          if w == 0 then some a
          else
            let m := k.val - j.val
            let xiLo := max (0 : ℚ) (1 - ((B - m : Nat) : ℚ) * H)
            let xiHi := min ((m : ℚ) * H) 1
            let alpha := pref k.val - pref j.val
            match pairCurvatureLowerQ ops leaf.mode w alpha xiLo xiHi with
            | none => none
            | some cLo => some ((j, k, w, alpha, cLo) :: a)) acc = some res →
        (∀ e ∈ acc, e.1.val < e.2.1.val ∧ e.2.2.2.1 = pref e.2.1.val - pref e.1.val ∧
          (e.2.2.2.2 : ℝ) ≤ (e.2.2.1 : ℝ) * qCos (2 * Real.pi * (e.2.2.2.1 : ℝ))
            (2 * Real.pi * ∑ t : Fin B, if e.1.val ≤ t.val ∧ t.val < e.2.1.val then u t else 0)) →
        (∀ e ∈ res, e.1.val < e.2.1.val ∧ e.2.2.2.1 = pref e.2.1.val - pref e.1.val ∧
          (e.2.2.2.2 : ℝ) ≤ (e.2.2.1 : ℝ) * qCos (2 * Real.pi * (e.2.2.2.1 : ℝ))
            (2 * Real.pi * ∑ t : Fin B, if e.1.val ≤ t.val ∧ t.val < e.2.1.val then u t else 0)) ∧
        (res.map fun (j, k, w, _, _) =>
          (w : ℝ) * Real.cos (2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0)).sum =
        (acc.map fun (j, k, w, _, _) =>
          (w : ℝ) * Real.cos (2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0)).sum +
        (ps.map fun (j, k) =>
          2 * (kEntryQ B denK kTri j.val k.val : ℝ) *
            Real.cos (2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0)).sum := by
      intro ps; induction ps with
      | nil =>
        intro acc res _ h hacc
        simp only [List.foldlM_nil] at h
        change some acc = some res at h
        injection h with h; subst h
        exact ⟨hacc, by simp⟩
      | cons jk rest ih =>
        intro acc res hps h hacc
        rcases jk with ⟨j, k⟩
        have hjk : j.val < k.val := hps (j, k) (by simp)
        have hrest : ∀ x ∈ rest, x.1.val < x.2.val := fun x hx => hps x (List.mem_cons_of_mem _ hx)
        simp only [List.foldlM_cons] at h
        by_cases hw0 : 2 * kEntryQ B denK kTri j.val k.val = 0
        · have hwb : (2 * kEntryQ B denK kTri j.val k.val == 0) = true := beq_iff_eq.mpr hw0
          simp only [hwb, ↓reduceIte] at h
          have ⟨h1, h2⟩ := ih acc res hrest h hacc
          refine ⟨h1, ?_⟩
          have hwR : (2 : ℝ) * (kEntryQ B denK kTri j.val k.val : ℝ) = 0 := by exact_mod_cast hw0
          simp only [List.map_cons, List.sum_cons, hwR, zero_mul, zero_add]; exact h2
        · have hwb : (2 * kEntryQ B denK kTri j.val k.val == 0) = false := beq_false_of_ne hw0
          simp only [hwb, Bool.false_eq_true, ↓reduceIte] at h
          cases hpc : pairCurvatureLowerQ ops leaf.mode (2 * kEntryQ B denK kTri j.val k.val)
              (pref k.val - pref j.val)
              (max 0 (1 - ((B - (k.val - j.val) : Nat) : ℚ) * H))
              (min (((k.val - j.val : Nat) : ℚ) * H) 1) with
          | none => simp [hpc] at h
          | some cLo =>
            simp only [hpc] at h
            set seg : ℝ := ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0
            have hseg_bounds : ((max (0 : ℚ) (1 - ((B - (k.val - j.val) : Nat) : ℚ) * H) : ℚ) : ℝ) ≤ seg ∧
                seg ≤ ((min (((k.val - j.val : Nat) : ℚ) * H) 1 : ℚ) : ℝ) := by
              have hcard : (Finset.univ.filter fun t : Fin B => j.val ≤ t.val ∧ t.val < k.val).card = k.val - j.val := by
                have hbij : (Finset.univ.filter fun t : Fin B => j.val ≤ t.val ∧ t.val < k.val).card =
                    (Finset.Ico j.val k.val).card := by
                  refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
                  · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                    exact Finset.mem_Ico.mpr ht
                  · intro a _ b _ hab; exact Fin.ext hab
                  · intro m hm; rcases Finset.mem_Ico.mp hm with ⟨hm1, hm2⟩
                    exact ⟨⟨m, hm2.trans k.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1, hm2⟩, rfl⟩
                rw [hbij, Nat.card_Ico]
              have hseg_nn : 0 ≤ seg := Finset.sum_nonneg fun t _ => by split_ifs; exact hu0 t; exact le_rfl
              have hseg_le1 : seg ≤ 1 := by
                calc seg ≤ ∑ t : Fin B, u t := Finset.sum_le_sum fun t _ => by split_ifs; exact le_rfl; exact hu0 t
                  _ = 1 := hsum
              have hseg_le_mH : seg ≤ ((k.val - j.val : Nat) : ℝ) * (H : ℝ) := by
                have hs : seg = ∑ t ∈ Finset.univ.filter (fun t : Fin B => j.val ≤ t.val ∧ t.val < k.val), u t := by
                  dsimp [seg]; rw [Finset.sum_filter]
                rw [hs]
                calc (∑ t ∈ Finset.univ.filter (fun t : Fin B => j.val ≤ t.val ∧ t.val < k.val), u t)
                    ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin B => j.val ≤ t.val ∧ t.val < k.val), (H : ℝ) :=
                      Finset.sum_le_sum fun t _ => huH t
                  _ = ((k.val - j.val : Nat) : ℝ) * (H : ℝ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
              have hcomp_le : 1 - seg ≤ ((B - (k.val - j.val) : Nat) : ℝ) * (H : ℝ) := by
                have hpart : seg + (∑ t ∈ Finset.univ.filter (fun t : Fin B => ¬ (j.val ≤ t.val ∧ t.val < k.val)), u t) = 1 := by
                  have hs : seg = ∑ t ∈ Finset.univ.filter (fun t : Fin B => j.val ≤ t.val ∧ t.val < k.val), u t := by
                    dsimp [seg]; rw [Finset.sum_filter]
                  rw [hs, Finset.sum_filter_add_sum_filter_not, hsum]
                have hcardC : (Finset.univ.filter fun t : Fin B => ¬ (j.val ≤ t.val ∧ t.val < k.val)).card = B - (k.val - j.val) := by
                  have htot : (Finset.univ.filter fun t : Fin B => j.val ≤ t.val ∧ t.val < k.val).card +
                      (Finset.univ.filter fun t : Fin B => ¬ (j.val ≤ t.val ∧ t.val < k.val)).card = B := by
                    simpa [Finset.sum_const, Finset.card_univ] using
                      Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin B)))
                        (p := fun t : Fin B => j.val ≤ t.val ∧ t.val < k.val) (f := fun _ => (1 : Nat))
                  rw [hcard] at htot; omega
                have hc_le : (∑ t ∈ Finset.univ.filter (fun t : Fin B => ¬ (j.val ≤ t.val ∧ t.val < k.val)), u t) ≤
                    ((B - (k.val - j.val) : Nat) : ℝ) * (H : ℝ) := by
                  calc (∑ t ∈ Finset.univ.filter (fun t : Fin B => ¬ (j.val ≤ t.val ∧ t.val < k.val)), u t)
                      ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin B => ¬ (j.val ≤ t.val ∧ t.val < k.val)), (H : ℝ) :=
                        Finset.sum_le_sum fun t _ => huH t
                    _ = ((B - (k.val - j.val) : Nat) : ℝ) * (H : ℝ) := by rw [Finset.sum_const, hcardC, nsmul_eq_mul]
                linarith
              rw [Rat.cast_max, Rat.cast_min]; push_cast
              exact ⟨max_le hseg_nn (by linarith), le_min hseg_le_mH hseg_le1⟩
            have hcs := pairCurvatureLowerQ_sound ops hops hpc hseg_bounds.1 hseg_bounds.2
            have ⟨h1, h2⟩ := ih ((j, k, 2 * kEntryQ B denK kTri j.val k.val, pref k.val - pref j.val, cLo) :: acc)
              res hrest h (fun e he => by
                rcases List.mem_cons.mp he with rfl | he'
                · exact ⟨hjk, rfl, hcs⟩
                · exact hacc e he')
            refine ⟨h1, ?_⟩
            simp only [List.map_cons, List.sum_cons, Rat.cast_mul, Rat.cast_ofNat] at h2 ⊢
            linarith
    have hpairs_lt : ∀ x ∈ pairs, x.1.val < x.2.val := by
      intro x hx; unfold pairs at hx
      rcases List.mem_flatMap.mp hx with ⟨j, _, hmem⟩
      rcases List.mem_filterMap.mp hmem with ⟨k, _, hopt⟩
      by_cases hlt : j.val < k.val
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hopt; subst hopt; exact hlt
      · simp only [hlt, ↓reduceIte, reduceCtorEq] at hopt
    have ⟨hpList_ok, hF_sum⟩ := hcurv_inv pairs [] pList hpairs_lt hcurv (by simp)
    -- 3. Combine tangent-quadratic lower bound with `u^T Tmat u > 0`
    have hF_eq : boundaryFormF (fun j k => (kEntryQ B denK kTri j.val k.val : ℝ)) u =
        (∑ j : Fin B, (kEntryQ B denK kTri j.val j.val : ℝ)) +
        (pList.map fun (j, k, w, _, _) =>
          (w : ℝ) * Real.cos (2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0)).sum := by
      unfold boundaryFormF
      rw [hF_sum, List.map_nil, List.sum_nil, zero_add]
      congr 1
      unfold pairs
      have hfm : ∀ (l : List (Fin B)) (f : Fin B → List (Fin B × Fin B)) (g : Fin B × Fin B → ℝ),
          ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
        intro l f g; induction l with
        | nil => simp
        | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
      rw [hfm, ← Fin.sum_univ_def]
      apply Finset.sum_congr rfl; intro j _
      rw [Fin.sum_univ_def]
      have hfilt : ∀ (l : List (Fin B)),
          (((l.filterMap fun k => if j.val < k.val then some (j, k) else none).map fun (a, b) =>
            2 * (kEntryQ B denK kTri a.val b.val : ℝ) *
              Real.cos (2 * Real.pi * ∑ t : Fin B, if a.val ≤ t.val ∧ t.val < b.val then u t else 0)).sum) =
          (l.map fun k =>
            if j.val < k.val then
              2 * (kEntryQ B denK kTri j.val k.val : ℝ) *
                Real.cos (2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0)
            else 0).sum := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih =>
          by_cases hlt : j.val < x.val
          · simp only [List.filterMap_cons, hlt, ↓reduceIte, List.map_cons, List.sum_cons, ih]
          · simp only [List.filterMap_cons, hlt, ↓reduceIte, List.map_cons, List.sum_cons, zero_add, ih]
      exact (hfilt (List.finRange B)).symm
    -- Tangent-quadratic algebra: `u^T Tmat u ≤ boundaryFormF K u - rhsTarget - u^T R u`
    let gRaw : Fin B → Fin B → ℚ := fun t1 t2 => pList.foldl (fun acc (j, k, _, _, cLo) =>
      if j.val ≤ t1.val && t1.val < k.val && j.val ≤ t2.val && t2.val < k.val then acc + cLo else acc) 0
    let gu0 : Fin B → ℚ := fun i => ((List.finRange B).map fun j => gRaw i j * u0 j).sum
    let u0Gu0 : ℚ := ((List.finRange B).map fun i => u0 i * gu0 i).sum
    let gVec : Fin B → ℝ := fun t => (pList.map fun (j, k, w, alpha, _) =>
      if j.val ≤ t.val ∧ t.val < k.val then -2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) else 0).sum
    have hqform_id :
        (∑ i : Fin B, ∑ j : Fin B,
          (((∑ jj : Fin B, (kEntryQ B denK kTri jj.val jj.val : ℝ)) +
            (pList.map fun (_, _, w, alpha, _) => (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ))).sum -
            (∑ ii : Fin B, gVec ii * (u0 ii : ℝ)) + ((u0Gu0 / 2 : ℚ) : ℝ) * (2 * Real.pi) ^ 2) +
            ((gVec i - (gu0 i : ℝ) * (2 * Real.pi) ^ 2) + (gVec j - (gu0 j : ℝ) * (2 * Real.pi) ^ 2)) / 2 +
            ((gRaw i j / 2 : ℚ) : ℝ) * (2 * Real.pi) ^ 2 -
            ((rhsTarget : ℝ) + (DiskCovering.N30.Lower.Energy.SchurRLT.evalRLTEntry B linVecs leaf.rltDen leaf.rltTriples i j : ℝ))) * u i * u j) =
        ((∑ jj : Fin B, (kEntryQ B denK kTri jj.val jj.val : ℝ)) +
          (pList.map fun (ja, ka, w, alpha, cLo) =>
            (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ)) -
            2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) *
              ((∑ t : Fin B, if ja.val ≤ t.val ∧ t.val < ka.val then u t else 0) - (alpha : ℝ)) +
            (1 / 2 : ℝ) * (cLo : ℝ) * (2 * Real.pi) ^ 2 *
              ((∑ t : Fin B, if ja.val ≤ t.val ∧ t.val < ka.val then u t else 0) - (alpha : ℝ)) ^ 2).sum) -
        (rhsTarget : ℝ) -
        (∑ i : Fin B, ∑ j : Fin B, (DiskCovering.N30.Lower.Energy.SchurRLT.evalRLTEntry B linVecs leaf.rltDen leaf.rltTriples i j : ℝ) * u i * u j) := by
      have hconst_sum : ∀ c : ℝ, (∑ i : Fin B, ∑ j : Fin B, c * u i * u j) = c := fun c => by
        have h1 : ∀ i : Fin B, (∑ j : Fin B, c * u i * u j) = c * u i := fun i => by
          rw [← Finset.mul_sum, hsum, mul_one]
        simp_rw [h1, ← Finset.mul_sum, hsum, mul_one]
      have hlin_sum : ∀ v : Fin B → ℝ, (∑ i : Fin B, ∑ j : Fin B, ((v i + v j) / 2) * u i * u j) =
          ∑ i : Fin B, v i * u i := fun v => by
        have h1 : (∑ i : Fin B, ∑ j : Fin B, ((v i + v j) / 2) * u i * u j) =
            (1 / 2 : ℝ) * (∑ i : Fin B, ∑ j : Fin B, v i * u i * u j) +
            (1 / 2 : ℝ) * (∑ i : Fin B, ∑ j : Fin B, v j * u i * u j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _; ring
        have h2 : (∑ i : Fin B, ∑ j : Fin B, v i * u i * u j) = ∑ i : Fin B, v i * u i := by
          apply Finset.sum_congr rfl; intro i _; rw [← Finset.mul_sum, hsum, mul_one]
        have h3 : (∑ i : Fin B, ∑ j : Fin B, v j * u i * u j) = ∑ j : Fin B, v j * u j := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
          have : (∑ i : Fin B, v j * u i * u j) = (v j * u j) * ∑ i : Fin B, u i := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
          rw [this, hsum, mul_one]
        rw [h1, h2, h3]; ring
      have hgRaw_eval : ∀ (x y : Fin B → ℝ),
          (∑ i : Fin B, ∑ j : Fin B, (gRaw i j : ℝ) * x i * y j) =
          (pList.map fun (ja, ka, _, _, cLo) =>
            (cLo : ℝ) * (∑ i : Fin B, if ja.val ≤ i.val ∧ i.val < ka.val then x i else 0) *
              (∑ j : Fin B, if ja.val ≤ j.val ∧ j.val < ka.val then y j else 0)).sum := by
        intro x y
        have hfold : ∀ (ps : List (Fin B × Fin B × ℚ × ℚ × ℚ)) (acc : Fin B → Fin B → ℚ),
            (∑ i : Fin B, ∑ j : Fin B,
              ((ps.foldl (fun a (ja, ka, _, _, cLo) =>
                if ja.val ≤ i.val && i.val < ka.val && ja.val ≤ j.val && j.val < ka.val then a + cLo else a) (acc i j) : ℚ) : ℝ) *
                x i * y j) =
            (∑ i : Fin B, ∑ j : Fin B, (acc i j : ℝ) * x i * y j) +
            (ps.map fun (ja, ka, _, _, cLo) =>
              (cLo : ℝ) * (∑ i : Fin B, if ja.val ≤ i.val ∧ i.val < ka.val then x i else 0) *
                (∑ j : Fin B, if ja.val ≤ j.val ∧ j.val < ka.val then y j else 0)).sum := by
          intro ps; induction ps with
          | nil => intro acc; simp
          | cons e rest ih =>
            intro acc; rcases e with ⟨ja, ka, w, al, cLo⟩
            simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            let acc' : Fin B → Fin B → ℚ := fun i j =>
              if ja.val ≤ i.val && i.val < ka.val && ja.val ≤ j.val && j.val < ka.val then acc i j + cLo else acc i j
            rw [ih acc']
            have hstep : (∑ i : Fin B, ∑ j : Fin B, (acc' i j : ℝ) * x i * y j) =
                (∑ i : Fin B, ∑ j : Fin B, (acc i j : ℝ) * x i * y j) +
                (cLo : ℝ) * (∑ i : Fin B, if ja.val ≤ i.val ∧ i.val < ka.val then x i else 0) *
                  (∑ j : Fin B, if ja.val ≤ j.val ∧ j.val < ka.val then y j else 0) := by
              have hprod : (cLo : ℝ) * (∑ i : Fin B, if ja.val ≤ i.val ∧ i.val < ka.val then x i else 0) *
                  (∑ j : Fin B, if ja.val ≤ j.val ∧ j.val < ka.val then y j else 0) =
                  ∑ i : Fin B, ∑ j : Fin B,
                    (if ja.val ≤ i.val ∧ i.val < ka.val ∧ ja.val ≤ j.val ∧ j.val < ka.val then (cLo : ℝ) else 0) *
                      x i * y j := by
                rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro i _
                rw [Finset.mul_sum, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j _
                have hiff : (ja.val ≤ i.val ∧ i.val < ka.val ∧ ja.val ≤ j.val ∧ j.val < ka.val) ↔
                    ((ja.val ≤ i.val ∧ i.val < ka.val) ∧ (ja.val ≤ j.val ∧ j.val < ka.val)) := by tauto
                rw [if_congr hiff rfl rfl]
                by_cases hi : ja.val ≤ i.val ∧ i.val < ka.val
                · by_cases hj : ja.val ≤ j.val ∧ j.val < ka.val
                  · simp only [hi.1, hi.2, hj.1, hj.2, and_self, ↓reduceIte]; ring
                  · simp only [hj, and_false, ↓reduceIte, mul_zero, zero_mul]
                · simp only [hi, false_and, ↓reduceIte, mul_zero, zero_mul]
              rw [hprod, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro i _
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro j _
              dsimp [acc']
              have hiff : (ja.val ≤ i.val ∧ i.val < ka.val ∧ ja.val ≤ j.val ∧ j.val < ka.val) ↔
                  ((ja.val ≤ i.val ∧ i.val < ka.val) ∧ (ja.val ≤ j.val ∧ j.val < ka.val)) := by tauto
              have hiffB : (decide (ja.val ≤ i.val) && decide (i.val < ka.val) && decide (ja.val ≤ j.val) && decide (j.val < ka.val)) = true ↔
                  ((ja.val ≤ i.val ∧ i.val < ka.val) ∧ (ja.val ≤ j.val ∧ j.val < ka.val)) := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]; tauto
              rw [if_congr hiffB rfl rfl, if_congr hiff rfl rfl]
              by_cases hcond : (ja.val ≤ i.val ∧ i.val < ka.val) ∧ (ja.val ≤ j.val ∧ j.val < ka.val)
              · simp only [hcond.1.1, hcond.1.2, hcond.2.1, hcond.2.2, and_self, ↓reduceIte, Rat.cast_add]; ring
              · simp only [hcond, ↓reduceIte, zero_mul, add_zero]
            rw [hstep]; ring
        simpa [gRaw] using hfold pList (fun _ _ => 0)
      have hgu0_cast : ∀ i : Fin B, (gu0 i : ℝ) = ∑ j : Fin B, (gRaw i j : ℝ) * (u0 j : ℝ) := fun i => by
        dsimp [gu0]; rw [← Fin.sum_univ_def]
        have h1 : ∀ l : List (Fin B), ((l.map fun j => gRaw i j * u0 j).sum : ℝ) =
            (l.map fun j => (gRaw i j : ℝ) * (u0 j : ℝ)).sum := by
          intro l; induction l with | nil => simp | cons a as ih => simp [ih]
        exact h1 (List.finRange B)
      have hu0Gu0_cast : (u0Gu0 : ℝ) = ∑ i : Fin B, ∑ j : Fin B, (gRaw i j : ℝ) * (u0 i : ℝ) * (u0 j : ℝ) := by
        dsimp [u0Gu0]
        have h1 : ∀ l : List (Fin B), ((l.map fun i => u0 i * gu0 i).sum : ℝ) =
            (l.map fun i => (u0 i : ℝ) * (gu0 i : ℝ)).sum := by
          intro l; induction l with | nil => simp | cons a as ih => simp [ih]
        rw [h1, ← Fin.sum_univ_def]
        apply Finset.sum_congr rfl; intro i _
        rw [hgu0_cast i, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      have hgDot_eval : ∀ x : Fin B → ℝ, (∑ i : Fin B, gVec i * x i) =
          (pList.map fun (ja, ka, w, alpha, _) =>
            -2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) *
              (∑ t : Fin B, if ja.val ≤ t.val ∧ t.val < ka.val then x t else 0)).sum := by
        intro x
        have hl : ∀ ps : List (Fin B × Fin B × ℚ × ℚ × ℚ),
            (∑ i : Fin B, (ps.map fun (ja, ka, w, alpha, _) =>
              if ja.val ≤ i.val ∧ i.val < ka.val then -2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) else 0).sum * x i) =
            (ps.map fun (ja, ka, w, alpha, _) =>
              -2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) *
                (∑ t : Fin B, if ja.val ≤ t.val ∧ t.val < ka.val then x t else 0)).sum := by
          intro ps; induction ps with
          | nil => simp
          | cons e rest ih =>
            rcases e with ⟨ja, ka, w, al, cLo⟩
            simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
            congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
            split_ifs <;> ring
        exact hl pList
      have hsplit_main :
          (∑ i : Fin B, ∑ j : Fin B,
            (((∑ jj : Fin B, (kEntryQ B denK kTri jj.val jj.val : ℝ)) +
              (pList.map fun (_, _, w, alpha, _) => (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ))).sum -
              (∑ ii : Fin B, gVec ii * (u0 ii : ℝ)) + ((u0Gu0 / 2 : ℚ) : ℝ) * (2 * Real.pi) ^ 2) +
              ((gVec i - (gu0 i : ℝ) * (2 * Real.pi) ^ 2) + (gVec j - (gu0 j : ℝ) * (2 * Real.pi) ^ 2)) / 2 +
              ((gRaw i j / 2 : ℚ) : ℝ) * (2 * Real.pi) ^ 2 -
              ((rhsTarget : ℝ) + (DiskCovering.N30.Lower.Energy.SchurRLT.evalRLTEntry B linVecs leaf.rltDen leaf.rltTriples i j : ℝ))) * u i * u j) =
          ((∑ jj : Fin B, (kEntryQ B denK kTri jj.val jj.val : ℝ)) +
            (pList.map fun (_, _, w, alpha, _) => (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ))).sum -
            (∑ ii : Fin B, gVec ii * (u0 ii : ℝ)) + (u0Gu0 : ℝ) / 2 * (2 * Real.pi) ^ 2) +
          (∑ i : Fin B, (gVec i - (gu0 i : ℝ) * (2 * Real.pi) ^ 2) * u i) +
          (1 / 2 : ℝ) * (2 * Real.pi) ^ 2 * (∑ i : Fin B, ∑ j : Fin B, (gRaw i j : ℝ) * u i * u j) -
          (rhsTarget : ℝ) -
          (∑ i : Fin B, ∑ j : Fin B, (DiskCovering.N30.Lower.Energy.SchurRLT.evalRLTEntry B linVecs leaf.rltDen leaf.rltTriples i j : ℝ) * u i * u j) := by
        have h1 := hconst_sum ((∑ jj : Fin B, (kEntryQ B denK kTri jj.val jj.val : ℝ)) +
            (pList.map fun (_, _, w, alpha, _) => (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ))).sum -
            (∑ ii : Fin B, gVec ii * (u0 ii : ℝ)) + (u0Gu0 : ℝ) / 2 * (2 * Real.pi) ^ 2)
        have h2 := hlin_sum (fun i => gVec i - (gu0 i : ℝ) * (2 * Real.pi) ^ 2)
        have h3 := hconst_sum (rhsTarget : ℝ)
        have hq : (∑ i : Fin B, ∑ j : Fin B, ((gRaw i j / 2 : ℚ) : ℝ) * (2 * Real.pi) ^ 2 * u i * u j) =
            (1 / 2 : ℝ) * (2 * Real.pi) ^ 2 * (∑ i : Fin B, ∑ j : Fin B, (gRaw i j : ℝ) * u i * u j) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
          push_cast; ring
        have hall : (∑ i : Fin B, ∑ j : Fin B,
            (((∑ jj : Fin B, (kEntryQ B denK kTri jj.val jj.val : ℝ)) +
              (pList.map fun (_, _, w, alpha, _) => (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ))).sum -
              (∑ ii : Fin B, gVec ii * (u0 ii : ℝ)) + ((u0Gu0 / 2 : ℚ) : ℝ) * (2 * Real.pi) ^ 2) +
              ((gVec i - (gu0 i : ℝ) * (2 * Real.pi) ^ 2) + (gVec j - (gu0 j : ℝ) * (2 * Real.pi) ^ 2)) / 2 +
              ((gRaw i j / 2 : ℚ) : ℝ) * (2 * Real.pi) ^ 2 -
              ((rhsTarget : ℝ) + (DiskCovering.N30.Lower.Energy.SchurRLT.evalRLTEntry B linVecs leaf.rltDen leaf.rltTriples i j : ℝ))) * u i * u j) =
            (∑ i : Fin B, ∑ j : Fin B,
              ((∑ jj : Fin B, (kEntryQ B denK kTri jj.val jj.val : ℝ)) +
                (pList.map fun (_, _, w, alpha, _) => (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ))).sum -
                (∑ ii : Fin B, gVec ii * (u0 ii : ℝ)) + (u0Gu0 : ℝ) / 2 * (2 * Real.pi) ^ 2) * u i * u j) +
            (∑ i : Fin B, ∑ j : Fin B,
              (((gVec i - (gu0 i : ℝ) * (2 * Real.pi) ^ 2) + (gVec j - (gu0 j : ℝ) * (2 * Real.pi) ^ 2)) / 2) * u i * u j) +
            (∑ i : Fin B, ∑ j : Fin B, ((gRaw i j / 2 : ℚ) : ℝ) * (2 * Real.pi) ^ 2 * u i * u j) -
            (∑ i : Fin B, ∑ j : Fin B, (rhsTarget : ℝ) * u i * u j) -
            (∑ i : Fin B, ∑ j : Fin B, (DiskCovering.N30.Lower.Energy.SchurRLT.evalRLTEntry B linVecs leaf.rltDen leaf.rltTriples i j : ℝ) * u i * u j) := by
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
          push_cast; ring
        rw [hall, h1, h2, hq, h3]
      rw [hsplit_main]
      have hgu0_dot : (∑ i : Fin B, (gu0 i : ℝ) * u i) =
          ∑ i : Fin B, ∑ j : Fin B, (gRaw i j : ℝ) * u i * (u0 j : ℝ) := by
        apply Finset.sum_congr rfl; intro i _
        rw [hgu0_cast i, Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
      have hlin_split : (∑ i : Fin B, (gVec i - (gu0 i : ℝ) * (2 * Real.pi) ^ 2) * u i) =
          (∑ i : Fin B, gVec i * u i) - (2 * Real.pi) ^ 2 * (∑ i : Fin B, (gu0 i : ℝ) * u i) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hlin_split, hgu0_dot, hu0Gu0_cast, hgRaw_eval u u, hgRaw_eval u (fun j => (u0 j : ℝ)),
        hgRaw_eval (fun i => (u0 i : ℝ)) (fun j => (u0 j : ℝ)), hgDot_eval u, hgDot_eval (fun i => (u0 i : ℝ))]
      have hlist_comb : ∀ (l : List (Fin B × Fin B × ℚ × ℚ × ℚ)),
          (∀ e ∈ l, e.1.val < e.2.1.val ∧ e.2.2.2.1 = pref e.2.1.val - pref e.1.val) →
          (l.map fun (_, _, w, alpha, _) => (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ))).sum -
          (l.map fun (ja, ka, w, alpha, _) => -2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) *
            (∑ t : Fin B, if ja.val ≤ t.val ∧ t.val < ka.val then (u0 t : ℝ) else 0)).sum +
          (l.map fun (ja, ka, _, _, cLo) => (cLo : ℝ) * (∑ i : Fin B, if ja.val ≤ i.val ∧ i.val < ka.val then (u0 i : ℝ) else 0) *
            (∑ j : Fin B, if ja.val ≤ j.val ∧ j.val < ka.val then (u0 j : ℝ) else 0)).sum / 2 * (2 * Real.pi) ^ 2 +
          ((l.map fun (ja, ka, w, alpha, _) => -2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) *
            (∑ t : Fin B, if ja.val ≤ t.val ∧ t.val < ka.val then u t else 0)).sum -
            (2 * Real.pi) ^ 2 * (l.map fun (ja, ka, _, _, cLo) => (cLo : ℝ) *
              (∑ i : Fin B, if ja.val ≤ i.val ∧ i.val < ka.val then u i else 0) *
              (∑ j : Fin B, if ja.val ≤ j.val ∧ j.val < ka.val then (u0 j : ℝ) else 0)).sum) +
          (1 / 2 : ℝ) * (2 * Real.pi) ^ 2 * (l.map fun (ja, ka, _, _, cLo) => (cLo : ℝ) *
            (∑ i : Fin B, if ja.val ≤ i.val ∧ i.val < ka.val then u i else 0) *
            (∑ j : Fin B, if ja.val ≤ j.val ∧ j.val < ka.val then u j else 0)).sum =
          (l.map fun (ja, ka, w, alpha, cLo) =>
            (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ)) -
            2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) *
              ((∑ t : Fin B, if ja.val ≤ t.val ∧ t.val < ka.val then u t else 0) - (alpha : ℝ)) +
            (1 / 2 : ℝ) * (cLo : ℝ) * (2 * Real.pi) ^ 2 *
              ((∑ t : Fin B, if ja.val ≤ t.val ∧ t.val < ka.val then u t else 0) - (alpha : ℝ)) ^ 2).sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons e rest ih =>
          intro hl; rcases e with ⟨ja, ka, w, al, cLo⟩
          have he := hl (ja, ka, w, al, cLo) (by simp)
          have hα : (al : ℝ) = ∑ t : Fin B, if ja.val ≤ t.val ∧ t.val < ka.val then (u0 t : ℝ) else 0 := by
            have hq := he.2.trans (halpha_eq ja ka he.1)
            have hcast := congrArg (Rat.cast (K := ℝ)) hq
            simpa [Rat.cast_sum, apply_ite] using hcast
          simp only [List.map_cons, List.sum_cons]
          have hih := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          rw [← hα] at *
          linarith
      have hc := hlist_comb pList (fun e he => ⟨(hpList_ok e he).1, (hpList_ok e he).2.1⟩)
      linarith
    have htan_le :
        (pList.map fun (ja, ka, w, alpha, cLo) =>
          (w : ℝ) * Real.cos (2 * Real.pi * (alpha : ℝ)) -
          2 * Real.pi * (w : ℝ) * Real.sin (2 * Real.pi * (alpha : ℝ)) *
            ((∑ t : Fin B, if ja.val ≤ t.val ∧ t.val < ka.val then u t else 0) - (alpha : ℝ)) +
          (1 / 2 : ℝ) * (cLo : ℝ) * (2 * Real.pi) ^ 2 *
            ((∑ t : Fin B, if ja.val ≤ t.val ∧ t.val < ka.val then u t else 0) - (alpha : ℝ)) ^ 2).sum ≤
        (pList.map fun (ja, ka, w, _, _) =>
          (w : ℝ) * Real.cos (2 * Real.pi * ∑ t : Fin B, if ja.val ≤ t.val ∧ t.val < ka.val then u t else 0)).sum := by
      refine list_map_sum_le pList _ _ fun e he => ?_
      rcases e with ⟨ja, ka, w, al, cLo⟩
      have hc := (hpList_ok _ he).2.2
      set seg : ℝ := ∑ t : Fin B, if ja.val ≤ t.val ∧ t.val < ka.val then u t else 0
      have hcos := cos_eq_tangent_plus_qCos (2 * Real.pi * (al : ℝ)) (2 * Real.pi * seg)
      have hdiff : 2 * Real.pi * seg - 2 * Real.pi * (al : ℝ) = 2 * Real.pi * (seg - (al : ℝ)) := by ring
      rw [hdiff] at hcos
      have hmul := congrArg ((w : ℝ) * ·) hcos
      have hsq_nn : 0 ≤ (1 / 2 : ℝ) * (2 * Real.pi) ^ 2 * (seg - (al : ℝ)) ^ 2 := by positivity
      have hq_le := mul_le_mul_of_nonneg_right hc hsq_nn
      linarith
    rw [hqform_id] at hpsd
    rw [hF_eq]
    linarith

theorem checkHyperplaneTree_sound (ops : IvOps) (hops : ops.Sound)
    {B denK : Nat} {kTri : Array Int} {H rhsTarget : ℚ}
    (cuts : List (Fin B → ℚ)) (tree : HyperplaneTree B)
    (hchk : checkHyperplaneTree ops HermitianSchurNative.checkSymmetricTable B denK kTri H rhsTarget
      (cuts.map Array.ofFn) tree = true)
    (u : Fin B → ℝ) (hu0 : ∀ i, 0 ≤ u i) (huH : ∀ i, u i ≤ (H : ℝ)) (hsum : ∑ i : Fin B, u i = 1)
    (hcuts : ∀ c ∈ cuts, 0 ≤ ∑ i : Fin B, (c i : ℝ) * u i) :
    (rhsTarget : ℝ) < boundaryFormF (fun j k => (kEntryQ B denK kTri j.val k.val : ℝ)) u := by
  induction tree generalizing cuts with
  | leaf data =>
    exact checkRLTLeaf_sound ops hops hchk u hu0 huH hsum hcuts
  | split v tNum tDen left right ihL ihR =>
    unfold checkHyperplaneTree at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨_, htPos⟩, ⟨hL, hR⟩⟩
    have htoNat : ((tDen.toNat : Nat) : ℚ) = (tDen : ℚ) := by
      have : (tDen.toNat : Int) = tDen := Int.toNat_of_nonneg htPos.le
      exact_mod_cast this
    have htQ : mkRat tNum tDen.toNat = (tNum : ℚ) / (tDen : ℚ) := by
      rw [Rat.mkRat_eq_div, htoNat]
    set tQ : ℚ := (tNum : ℚ) / (tDen : ℚ)
    by_cases hside : (∑ i : Fin B, (v.getD i.val 0 : ℝ) * u i) ≤ (tQ : ℝ)
    · have hL' : cuts.map Array.ofFn ++ [Array.ofFn fun i : Fin B => mkRat tNum tDen.toNat - ratOfInt (v.getD i.val 0)] =
          (cuts ++ [fun i : Fin B => tQ - (v.getD i.val 0 : ℚ)]).map Array.ofFn := by
        rw [List.map_append, List.map_singleton]; simp only [htQ, ratOfInt_eq, tQ]
      rw [hL'] at hL
      refine ihL _ hL fun c hc => ?_
      rcases List.mem_append.mp hc with hc0 | hc1
      · exact hcuts c hc0
      · rcases List.mem_singleton.mp hc1 with rfl
        have heq : (∑ i : Fin B, ((tQ - (v.getD i.val 0 : ℚ) : ℚ) : ℝ) * u i) =
            (tQ : ℝ) - ∑ i : Fin B, (v.getD i.val 0 : ℝ) * u i := by
          have : ∀ i : Fin B, ((tQ - (v.getD i.val 0 : ℚ) : ℚ) : ℝ) * u i =
              (tQ : ℝ) * u i - (v.getD i.val 0 : ℝ) * u i := fun i => by push_cast; ring
          simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
        linarith
    · have hR' : cuts.map Array.ofFn ++ [Array.ofFn fun i : Fin B => ratOfInt (v.getD i.val 0) - mkRat tNum tDen.toNat] =
          (cuts ++ [fun i : Fin B => (v.getD i.val 0 : ℚ) - tQ]).map Array.ofFn := by
        rw [List.map_append, List.map_singleton]; simp only [htQ, ratOfInt_eq, tQ]
      rw [hR'] at hR
      refine ihR _ hR fun c hc => ?_
      rcases List.mem_append.mp hc with hc0 | hc1
      · exact hcuts c hc0
      · rcases List.mem_singleton.mp hc1 with rfl
        have heq : (∑ i : Fin B, (((v.getD i.val 0 : ℚ) - tQ : ℚ) : ℝ) * u i) =
            (∑ i : Fin B, (v.getD i.val 0 : ℝ) * u i) - (tQ : ℝ) := by
          have : ∀ i : Fin B, (((v.getD i.val 0 : ℚ) - tQ : ℚ) : ℝ) * u i =
              (v.getD i.val 0 : ℝ) * u i - (tQ : ℝ) * u i := fun i => by push_cast; ring
          simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
        linarith

/-- Dihedral fundamental-domain transport using `CyclicDP.GlobalOracleRealization.dihedralTransportData_valid`
and `CyclicAngleTransport.Data.prefix_identity`. -/
private theorem dihedral_fundamental_domain_nat {B denK : Nat} (hB : 0 < B)
    (kTri : Array Int) (symGroup : List DihedralElem) (symC0 : Array Int)
    (symCuts : List (Fin B → ℚ))
    (hsym : DiskCovering.N30.Lower.Energy.SchurRLT.checkDihedralGroup B kTri symGroup symC0 = some symCuts)
    (H rhsTarget : ℝ) (u : Fin B → ℝ)
    (hu0 : ∀ i, 0 ≤ u i) (huH : ∀ i, u i ≤ H) (hsum : ∑ i : Fin B, u i = 1)
    (hF : boundaryFormF (fun j k => (kEntryQ B denK kTri j.val k.val : ℝ)) u ≤ rhsTarget) :
    ∃ u' : Fin B → ℝ,
      (∀ i, 0 ≤ u' i) ∧ (∀ i, u' i ≤ H) ∧ (∑ i : Fin B, u' i = 1) ∧
      (∀ c ∈ symCuts, 0 ≤ ∑ i : Fin B, (c i : ℝ) * u' i) ∧
      boundaryFormF (fun j k => (kEntryQ B denK kTri j.val k.val : ℝ)) u' ≤ rhsTarget := by
  unfold DiskCovering.N30.Lower.Energy.SchurRLT.checkDihedralGroup at hsym
  simp only [hB, ↓reduceDIte] at hsym
  cases hemp : symGroup.isEmpty
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hsym
    cases hcsz : (symC0.size != B)
    · simp only [hcsz, Bool.false_eq_true, ↓reduceIte] at hsym
      split_ifs at hsym with hok
      simp only [Option.some.injEq] at hsym; subst hsym
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
      rcases hok with ⟨⟨⟨_, hokK⟩, _⟩, hokCl⟩
      -- Map each dihedral element `g` to its certified `CyclicAngleTransport.Data B`
      let dOf (g : DihedralElem) : Data B :=
        dihedralTransportData B hB (if g.reverse then g.param + 1 else g.param) g.reverse
      have hdValid : ∀ g, (dOf g).Valid := fun g =>
        dihedralTransportData_valid B hB (if g.reverse then g.param + 1 else g.param) g.reverse
      have hp0 : ∀ g : DihedralElem, ((g.param + 1) % B + B - 1) % B = g.param % B := by
        intro g
        by_cases hB1 : B = 1
        · subst hB1; simp
        · have h1B : 1 < B := by omega
          have hlt := Nat.mod_lt g.param hB
          have h1 : (g.param + 1) % B = if g.param % B + 1 < B then g.param % B + 1 else 0 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt h1B]
            split_ifs with hlt2
            · exact Nat.mod_eq_of_lt hlt2
            · have heq : g.param % B + 1 = B := by omega
              rw [heq, Nat.mod_self]
          rw [h1]; split_ifs with hlt2
          · rw [show g.param % B + 1 + B - 1 = g.param % B + B by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          · have heq : g.param % B = B - 1 := by omega
            rw [zero_add, heq, Nat.mod_eq_of_lt (by omega)]
      have hd_gap : ∀ g (j : Fin B), (dOf g).gap j = stepPermFn B hB g j := by
        intro g j; apply Fin.ext
        cases hrev : g.reverse
        · dsimp [dOf, dihedralTransportData, stepPermFn]; simp only [hrev, Bool.false_eq_true, ↓reduceIte]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        · dsimp [dOf, dihedralTransportData, stepPermFn]; simp only [hrev, ↓reduceIte]
          rw [hp0 g]; congr 1; omega
      have hd_anc : ∀ g (j : Fin B), (dOf g).anchor j = anchorPermFn B hB g j := by
        intro g j; apply Fin.ext
        cases hrev : g.reverse
        · dsimp [dOf, dihedralTransportData, anchorPermFn]; simp only [hrev, Bool.false_eq_true, ↓reduceIte]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        · dsimp [dOf, dihedralTransportData, anchorPermFn]; simp only [hrev, ↓reduceIte]
          rw [hp0 g]
      let spEquiv (g : DihedralElem) : Fin B ≃ Fin B := (dOf g).gapEquiv (hdValid g)
      have hsp_apply : ∀ g j, spEquiv g j = stepPermFn B hB g j := hd_gap
      have hancBij : ∀ g : DihedralElem, Function.Bijective (anchorPermFn B hB g) := fun g => by
        refine Finite.injective_iff_bijective.mp fun i j hij => ?_
        have hv := congrArg Fin.val hij
        unfold anchorPermFn at hv
        apply Fin.ext
        cases hrev : g.reverse
        · simp only [hrev, Bool.false_eq_true, ↓reduceIte] at hv
          exact DiskCovering.N30.Lower.Residual.CyclicDP.GlobalOracleRealization.mod_add_cancel i.isLt j.isLt hv
        · simp only [hrev, ↓reduceIte] at hv
          have hp := Nat.mod_lt g.param hB
          have hadd : ((g.param % B + B - i.val) + (i.val + j.val)) % B =
              ((g.param % B + B - j.val) + (i.val + j.val)) % B := by
            rw [Nat.add_mod, hv, ← Nat.add_mod]
          have h1 : g.param % B + B - i.val + (i.val + j.val) = j.val + (g.param % B + B) := by omega
          have h2 : g.param % B + B - j.val + (i.val + j.val) = i.val + (g.param % B + B) := by omega
          rw [h1, h2] at hadd
          exact (DiskCovering.N30.Lower.Residual.CyclicDP.GlobalOracleRealization.mod_add_cancel j.isLt i.isLt hadd).symm
      let apEquiv (g : DihedralElem) : Fin B ≃ Fin B := Equiv.ofBijective _ (hancBij g)
      let act (g : DihedralElem) (v : Fin B → ℝ) : Fin B → ℝ := fun i => v (spEquiv g i)
      -- Prove `boundaryFormF K (act g u) = boundaryFormF K u` via `prefix_identity`
      have hF_full : ∀ (v : Fin B → ℝ),
          boundaryFormF (fun j k => (kEntryQ B denK kTri j.val k.val : ℝ)) v =
          ∑ j : Fin B, ∑ k : Fin B,
            (kEntryQ B denK kTri j.val k.val : ℝ) *
              Real.cos (2 * Real.pi * (anglePrefix v k - anglePrefix v j)) := by
        intro v
        have hksym : ∀ j k : Fin B, kEntryQ B denK kTri j.val k.val = kEntryQ B denK kTri k.val j.val := by
          intro j k; unfold kEntryQ kEntryInt triIndex; rw [min_comm, max_comm]
        have hseg : ∀ j k : Fin B, j.val < k.val →
            anglePrefix v k - anglePrefix v j =
              ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then v t else 0 := by
          intro j k hjk
          rw [← prefix_angle, ← prefix_angle]
          unfold prefixSum
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro t _
          by_cases h1 : t.val < j.val
          · simp [h1, show t.val < k.val by omega, show ¬ j.val ≤ t.val by omega]
          · by_cases h2 : t.val < k.val <;> simp [h1, h2, show j.val ≤ t.val by omega]
        have htri : (∑ j : Fin B, ∑ k : Fin B,
            (kEntryQ B denK kTri j.val k.val : ℝ) * Real.cos (2 * Real.pi * (anglePrefix v k - anglePrefix v j))) =
            (∑ j : Fin B, ∑ k : Fin B, if j = k then (kEntryQ B denK kTri j.val k.val : ℝ) * Real.cos (2 * Real.pi * (anglePrefix v k - anglePrefix v j)) else 0) +
            (∑ j : Fin B, ∑ k : Fin B, if j.val < k.val then (kEntryQ B denK kTri j.val k.val : ℝ) * Real.cos (2 * Real.pi * (anglePrefix v k - anglePrefix v j)) else 0) +
            (∑ j : Fin B, ∑ k : Fin B, if k.val < j.val then (kEntryQ B denK kTri j.val k.val : ℝ) * Real.cos (2 * Real.pi * (anglePrefix v k - anglePrefix v j)) else 0) := by
          simp only [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro k _
          rcases lt_trichotomy j.val k.val with hlt | heq | hgt
          · simp [show j ≠ k from fun h => by subst h; omega, hlt, show ¬ k.val < j.val by omega]
          · have : j = k := Fin.ext heq; subst this; simp
          · simp [show j ≠ k from fun h => by subst h; omega, show ¬ j.val < k.val by omega, hgt]
        have hdiag : (∑ j : Fin B, ∑ k : Fin B,
            if j = k then (kEntryQ B denK kTri j.val k.val : ℝ) * Real.cos (2 * Real.pi * (anglePrefix v k - anglePrefix v j)) else 0) =
            ∑ j : Fin B, (kEntryQ B denK kTri j.val j.val : ℝ) := by
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [Ne.symm hkj]
          · simp
        have hgt : (∑ j : Fin B, ∑ k : Fin B,
            if k.val < j.val then (kEntryQ B denK kTri j.val k.val : ℝ) * Real.cos (2 * Real.pi * (anglePrefix v k - anglePrefix v j)) else 0) =
            ∑ j : Fin B, ∑ k : Fin B,
            if j.val < k.val then (kEntryQ B denK kTri j.val k.val : ℝ) * Real.cos (2 * Real.pi * (anglePrefix v k - anglePrefix v j)) else 0 := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro k _
          rw [hksym k j, show 2 * Real.pi * (anglePrefix v j - anglePrefix v k) =
            -(2 * Real.pi * (anglePrefix v k - anglePrefix v j)) by ring, Real.cos_neg]
        rw [htri, hdiag, hgt]; unfold boundaryFormF
        have h2 : (∑ j : Fin B, ∑ k : Fin B,
            if j.val < k.val then 2 * (kEntryQ B denK kTri j.val k.val : ℝ) *
              Real.cos (2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0) else 0) =
            (∑ j : Fin B, ∑ k : Fin B,
            if j.val < k.val then 2 * (kEntryQ B denK kTri j.val k.val : ℝ) *
              Real.cos (2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then u t else 0) else 0) := rfl
        have hcomb : (∑ j : Fin B, ∑ k : Fin B,
            if j.val < k.val then 2 * (kEntryQ B denK kTri j.val k.val : ℝ) *
              Real.cos (2 * Real.pi * ∑ t : Fin B, if j.val ≤ t.val ∧ t.val < k.val then v t else 0) else 0) =
            (∑ j : Fin B, ∑ k : Fin B,
              if j.val < k.val then (kEntryQ B denK kTri j.val k.val : ℝ) *
                Real.cos (2 * Real.pi * (anglePrefix v k - anglePrefix v j)) else 0) +
            (∑ j : Fin B, ∑ k : Fin B,
              if j.val < k.val then (kEntryQ B denK kTri j.val k.val : ℝ) *
                Real.cos (2 * Real.pi * (anglePrefix v k - anglePrefix v j)) else 0) := by
          simp only [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro k _
          by_cases hjk : j.val < k.val
          · simp only [hjk, ↓reduceIte, hseg j k hjk]; ring
          · simp [hjk]
        linarith
      have hF_inv : ∀ g ∈ symGroup,
          boundaryFormF (fun j k => (kEntryQ B denK kTri j.val k.val : ℝ)) (act g u) =
          boundaryFormF (fun j k => (kEntryQ B denK kTri j.val k.val : ℝ)) u := by
        intro g hg
        rw [hF_full (act g u), hF_full u]
        have hcos_tr : ∀ j k : Fin B,
            Real.cos (2 * Real.pi * (anglePrefix (act g u) k - anglePrefix (act g u) j)) =
            Real.cos (2 * Real.pi * (anglePrefix u (apEquiv g k) - anglePrefix u (apEquiv g j))) := by
          intro j k
          have hk := (dOf g).prefix_identity (hdValid g) u k
          have hj := (dOf g).prefix_identity (hdValid g) u j
          rw [hsum, mul_one] at hk hj
          have hact : (fun t => u ((dOf g).gap t)) = act g u := rfl
          rw [hact] at hk hj
          have hap : ∀ x, (dOf g).anchor x = apEquiv g x := hd_anc g
          rw [hap k] at hk; rw [hap j] at hj
          have hdiff : 2 * Real.pi * (anglePrefix (act g u) k - anglePrefix (act g u) j) =
              ((dOf g).sign : ℝ) * (2 * Real.pi * (anglePrefix u (apEquiv g k) - anglePrefix u (apEquiv g j))) +
                ((((dOf g).period k - (dOf g).period j : Int) : ℝ) * (2 * Real.pi)) := by
            rw [hk, hj]; push_cast; ring
          rw [hdiff, Real.cos_add_int_mul_two_pi]
          dsimp [Data.sign, dOf]
          cases g.reverse <;> simp [Real.cos_neg]
        have hK_tr : ∀ j k : Fin B,
            (kEntryQ B denK kTri j.val k.val : ℝ) =
            (kEntryQ B denK kTri (apEquiv g j).val (apEquiv g k).val : ℝ) := by
          intro j k
          have hinv := hokK g hg j (List.mem_finRange j) k (List.mem_finRange k)
          unfold kEntryQ
          have hap_val : ∀ t : Fin B, (apEquiv g t).val = (anchorPermFn B hB g t).val := fun _ => rfl
          rw [hap_val j, hap_val k, hinv]
        trans ∑ j : Fin B, ∑ k : Fin B,
            (kEntryQ B denK kTri (apEquiv g j).val (apEquiv g k).val : ℝ) *
              Real.cos (2 * Real.pi * (anglePrefix u (apEquiv g k) - anglePrefix u (apEquiv g j)))
        · apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro k _
          rw [hK_tr j k, hcos_tr j k]
        · rw [Equiv.sum_comp (apEquiv g) (fun a => ∑ k : Fin B,
              (kEntryQ B denK kTri a.val (apEquiv g k).val : ℝ) *
                Real.cos (2 * Real.pi * (anglePrefix u (apEquiv g k) - anglePrefix u a)))]
          apply Finset.sum_congr rfl; intro j _
          exact Equiv.sum_comp (apEquiv g) (fun b =>
            (kEntryQ B denK kTri j.val b.val : ℝ) * Real.cos (2 * Real.pi * (anglePrefix u b - anglePrefix u j)))
      let score (g : DihedralElem) : ℝ := ∑ j : Fin B, (symC0.getD j.val 0 : ℝ) * act g u j
      have hne : symGroup ≠ [] := by intro h; rw [h] at hemp; simp at hemp
      have hne_fin : symGroup.toFinset.Nonempty := by
        rcases List.exists_mem_of_ne_nil symGroup hne with ⟨g0, hg0⟩
        exact ⟨g0, List.mem_toFinset.mpr hg0⟩
      obtain ⟨gStar, hgStar, hmax⟩ := Finset.exists_max_image symGroup.toFinset score hne_fin
      have hgStarMem : gStar ∈ symGroup := List.mem_toFinset.mp hgStar
      refine ⟨act gStar u, fun i => hu0 _, fun i => huH _, ?_, ?_, ?_⟩
      · exact (Equiv.sum_comp (spEquiv gStar) u).trans hsum
      · intro c hc
        rcases List.mem_map.mp hc with ⟨h, hh, rfl⟩
        have hcl := List.contains_iff_mem.mp (hokCl gStar hgStarMem h hh)
        rcases List.mem_map.mp hcl with ⟨g3, hg3, hvecEq⟩
        have hspEq : ∀ j : Fin B, spEquiv g3 j = spEquiv gStar (spEquiv h j) := by
          intro j; apply Fin.ext
          have hget := congrArg (fun l => l[j.val]?) hvecEq
          have hjLen : j.val < (List.finRange B).length := by simp [j.isLt]
          simp only [List.getElem?_map, List.getElem?_eq_getElem hjLen, List.getElem_finRange,
            Option.map_some, Option.some.injEq, Fin.cast_mk, Fin.eta] at hget
          simpa only [hsp_apply] using hget
        have hfind : ∀ i : Fin B,
            ((List.finRange B).find? fun j => stepPermFn B hB h j == i) = some ((spEquiv h).symm i) := by
          intro i
          have hp : ∀ j : Fin B, (stepPermFn B hB h j == i) = true ↔ j = (spEquiv h).symm i := by
            intro j; rw [beq_iff_eq, ← hsp_apply h j]
            exact (Equiv.eq_symm_apply (spEquiv h)).symm
          cases hf : (List.finRange B).find? (fun j => stepPermFn B hB h j == i) with
          | none =>
            have hno := List.find?_eq_none.mp hf ((spEquiv h).symm i) (List.mem_finRange _)
            exact False.elim (hno ((hp _).mpr rfl))
          | some j0 =>
            have hsat : (stepPermFn B hB h j0 == i) = true :=
              List.find?_some (p := fun j => stepPermFn B hB h j == i) hf
            exact congrArg some ((hp j0).mp hsat)
        have hcut_eq : (∑ i : Fin B,
            (((symC0.getD i.val 0 : ℚ) -
              match (List.finRange B).find? fun j => stepPermFn B hB h j == i with
              | some j => (symC0.getD j.val 0 : ℚ) | none => 0 : ℚ) : ℝ) * act gStar u i) =
            score gStar - score g3 := by
          have hterm : ∀ i : Fin B,
              (((symC0.getD i.val 0 : ℚ) -
                match (List.finRange B).find? fun j => stepPermFn B hB h j == i with
                | some j => (symC0.getD j.val 0 : ℚ) | none => 0 : ℚ) : ℝ) * act gStar u i =
              (symC0.getD i.val 0 : ℝ) * act gStar u i -
                (symC0.getD ((spEquiv h).symm i).val 0 : ℝ) * act gStar u i := by
            intro i; rw [hfind i]; push_cast; ring
          simp_rw [hterm, Finset.sum_sub_distrib]
          congr 1
          rw [← Equiv.sum_comp (spEquiv h)]
          apply Finset.sum_congr rfl; intro j _
          simp only [Equiv.symm_apply_apply, act, hspEq j]
        exact (sub_nonneg.mpr (hmax g3 (List.mem_toFinset.mpr hg3))).trans_eq hcut_eq.symm
      · rw [hF_inv gStar hgStarMem]; exact hF
    · simp [hcsz] at hsym
  · simp only [hemp, ↓reduceIte] at hsym
    split_ifs at hsym with hc0
    simp only [Option.some.injEq] at hsym; subst hsym
    exact ⟨u, hu0, huH, hsum, by simp, hF⟩

/-- **Main Native Schur-RLT Exclusion Theorem**: for ANY certified interval backend `ops`
(`ops.Sound`), `checkSchurRLTCert ops HermitianSchurNative.checkTerms HermitianSchurNative.checkSymmetricTable cert = true`
excludes every geometric `SchurRLTRealization cert`. -/
theorem checkSchurRLTCert_excluded (ops : IvOps) (hops : ops.Sound) (cert : SchurRLTCert)
    (hchk : checkSchurRLTCert ops HermitianSchurNative.checkTerms
      HermitianSchurNative.checkSymmetricTable cert = true)
    (R : SchurRLTRealization cert) :
    False := by
  unfold checkSchurRLTCert at hchk
  dsimp only at hchk
  split_ifs at hchk with hbad
  have hok : checkSchurHeaderGuard ops cert = true := by simpa [Bool.not_eq_true'] using hbad
  unfold checkSchurHeaderGuard at hok
  simp only [allIdx_eq_range_all, allArray_eq_toList_all, mkRat_zero_one, mkRat_one_two,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  rcases hok with ⟨⟨⟨hhdr, hAncOk⟩, hFaceOk⟩, hRodPos⟩
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB3, hBn⟩, _⟩, _⟩, _⟩, hfacesOk⟩, hUposQ⟩, hUhalfQ⟩, hHposQ⟩, hHhalfQ⟩, hHsinInt⟩, hdenY⟩, _⟩, _⟩, _⟩, _⟩
  rw [checkDihedralGroup_eq, checkSchurBlock_eq] at hchk
  cases hsym : DiskCovering.N30.Lower.Energy.SchurRLT.checkDihedralGroup cert.B cert.kTri cert.symGroup cert.symC0 with
  | none => simp [hsym] at hchk
  | some symCuts =>
    simp only [hsym, Option.map_some, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hblock, htree⟩
    have hdown := Block.downward (b := schurBlock cert) hblock R.z
    have hKeq := eval_buildKTerms_eq_boundaryFormF (denK := cert.denK) cert.kTri R.u R.phase
      (R.z ∘ Fin.castAdd (cert.n + cert.faces.size)) R.anchor_polar
    set rodSum : Int :=
      (List.range cert.B).foldl (fun acc j =>
        acc + cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0) 0 +
      (List.range cert.faces.size).foldl (fun acc fi =>
        acc + cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
          cert.faceRodW.getD (3 * fi + 2) 0) 0
    have hQ_le : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z (DiskCovering.N30.Lower.Energy.SchurRLT.buildQTerms cert) ≤
        ((ratDiv (ratOfInt rodSum) (ratOfNat cert.denY) * (cert.U * cert.U) : ℚ) : ℝ) := by
      have hBpos : 0 < cert.B := by omega
      have hdYpos : (0 : ℝ) < (cert.denY : ℝ) := Nat.cast_pos.mpr hdenY
      set N := cert.B + (cert.n + cert.faces.size)
      set dY : ℚ := (cert.denY : ℚ)
      have hfoldInt : ∀ (l : List Nat) (f : Nat → Int) (acc : Int),
          l.foldl (fun a i => a + f i) acc = acc + (l.map f).sum := by
        intro l f; induction l with
        | nil => intro acc; simp
        | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
      have hanc_le : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          ((List.range cert.B).flatMap fun j =>
            let w0 : ℚ := (cert.ancRodW.getD (2 * j) 0 : ℚ) / dY
            let w1 : ℚ := (cert.ancRodW.getD (2 * j + 1) 0 : ℚ) / dY
            (match DiskCovering.N30.Lower.Energy.SchurRLT.mkFin? N j, DiskCovering.N30.Lower.Energy.SchurRLT.mkFin? N (cert.B + j) with
              | some a, some b => if w0 == 0 then [] else [(w0, .rod a b)] | _, _ => []) ++
            (match DiskCovering.N30.Lower.Energy.SchurRLT.mkFin? N j, DiskCovering.N30.Lower.Energy.SchurRLT.mkFin? N (cert.B + (j + 1) % cert.B) with
              | some a, some b => if w1 == 0 then [] else [(w1, .rod a b)] | _, _ => [])) ≤
          (((List.range cert.B).foldl (fun acc j =>
            acc + cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0) 0 : Int) : ℝ) /
            (cert.denY : ℝ) * R.r ^ 2 := by
        rw [hschur_eval_flatMap]
        have hf : (List.range cert.B).foldl (fun acc j =>
            acc + cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0) 0 =
            ((List.range cert.B).map fun j => cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0).sum := by
          simpa only [add_assoc, zero_add] using
            hfoldInt (List.range cert.B) (fun j => cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0) 0
        rw [hf]
        have hcast : ((((List.range cert.B).map fun j =>
            cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0).sum : Int) : ℝ) / (cert.denY : ℝ) * R.r ^ 2 =
            ((List.range cert.B).map fun j =>
              ((cert.ancRodW.getD (2 * j) 0 : ℝ) / (cert.denY : ℝ) +
               (cert.ancRodW.getD (2 * j + 1) 0 : ℝ) / (cert.denY : ℝ)) * R.r ^ 2).sum := by
          have hl : ∀ (l : List Nat), (((l.map fun j => cert.ancRodW.getD (2 * j) 0 +
              cert.ancRodW.getD (2 * j + 1) 0).sum : Int) : ℝ) / (cert.denY : ℝ) * R.r ^ 2 =
              (l.map fun j => ((cert.ancRodW.getD (2 * j) 0 : ℝ) / (cert.denY : ℝ) +
                (cert.ancRodW.getD (2 * j + 1) 0 : ℝ) / (cert.denY : ℝ)) * R.r ^ 2).sum := by
            intro l; induction l with
            | nil => simp
            | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add]; rw [← ih]; ring
          exact hl _
        rw [hcast]
        refine list_map_sum_le (List.range cert.B) _ _ fun j hj => ?_
        have hjB : j < cert.B := List.mem_range.mp hj
        have hmod : (j + 1) % cert.B < cert.B := Nat.mod_lt _ hBpos
        rw [eval_append]
        simp only [DiskCovering.N30.Lower.Energy.SchurRLT.mkFin?, show j < N by omega, show cert.B + j < N by omega,
          show cert.B + (j + 1) % cert.B < N by omega, ↓reduceDIte]
        have hev0 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
            (if ((cert.ancRodW.getD (2 * j) 0 : ℚ) / dY == 0) = true then []
             else [((cert.ancRodW.getD (2 * j) 0 : ℚ) / dY, Atom.rod ⟨j, by omega⟩ ⟨cert.B + j, by omega⟩)]) =
            ((cert.ancRodW.getD (2 * j) 0 : ℝ) / (cert.denY : ℝ)) *
              sqDist (R.z ⟨j, by omega⟩) (R.z ⟨cert.B + j, by omega⟩) := by
          split_ifs with h0
          · have : ((cert.ancRodW.getD (2 * j) 0 : ℚ) / dY : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
            simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]; push_cast [dY] at this; rw [this, zero_mul]
          · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, Atom.eval, dY]
        have hev1 : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
            (if ((cert.ancRodW.getD (2 * j + 1) 0 : ℚ) / dY == 0) = true then []
             else [((cert.ancRodW.getD (2 * j + 1) 0 : ℚ) / dY, Atom.rod ⟨j, by omega⟩ ⟨cert.B + (j + 1) % cert.B, by omega⟩)]) =
            ((cert.ancRodW.getD (2 * j + 1) 0 : ℝ) / (cert.denY : ℝ)) *
              sqDist (R.z ⟨j, by omega⟩) (R.z ⟨cert.B + (j + 1) % cert.B, by omega⟩) := by
          split_ifs with h0
          · have : ((cert.ancRodW.getD (2 * j + 1) 0 : ℚ) / dY : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
            simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]; push_cast [dY] at this; rw [this, zero_mul]
          · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, Atom.eval, dY]
        rw [hev0, hev1, ← R.anchor_rod_eq ⟨j, hjB⟩ (by dsimp; omega) (by dsimp; omega)]
        have hsNN : 0 ≤ (cert.ancRodW.getD (2 * j) 0 : ℝ) / (cert.denY : ℝ) +
            (cert.ancRodW.getD (2 * j + 1) 0 : ℝ) / (cert.denY : ℝ) := by
          rw [← add_div]; exact div_nonneg (by exact_mod_cast hAncOk j hjB) hdYpos.le
        nlinarith [R.anchor_rod_le ⟨j, hjB⟩ (by omega)]
      have hfac_le : DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
          ((List.range cert.faces.size).flatMap fun fi =>
            let (u, v, w) := cert.faces.getD fi (0, 0, 0)
            let w0 : ℚ := (cert.faceRodW.getD (3 * fi) 0 : ℚ) / dY
            let w1 : ℚ := (cert.faceRodW.getD (3 * fi + 1) 0 : ℚ) / dY
            let w2 : ℚ := (cert.faceRodW.getD (3 * fi + 2) 0 : ℚ) / dY
            let wf := cert.B + cert.n + fi
            let mkR (wt : ℚ) (c : Nat) : Terms N :=
              match DiskCovering.N30.Lower.Energy.SchurRLT.mkFin? N wf, DiskCovering.N30.Lower.Energy.SchurRLT.mkFin? N (cert.B + c) with
              | some a, some b => if wt == 0 then [] else [(wt, .rod a b)] | _, _ => []
            mkR w0 u ++ mkR w1 v ++ mkR w2 w) ≤
          (((List.range cert.faces.size).foldl (fun acc fi =>
            acc + cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
              cert.faceRodW.getD (3 * fi + 2) 0) 0 : Int) : ℝ) /
            (cert.denY : ℝ) * R.r ^ 2 := by
        rw [hschur_eval_flatMap]
        have hf : (List.range cert.faces.size).foldl (fun acc fi =>
            acc + cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
              cert.faceRodW.getD (3 * fi + 2) 0) 0 =
            ((List.range cert.faces.size).map fun fi =>
              cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
                cert.faceRodW.getD (3 * fi + 2) 0).sum := by
          simpa only [add_assoc, zero_add] using
            hfoldInt (List.range cert.faces.size) (fun fi =>
              cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
                cert.faceRodW.getD (3 * fi + 2) 0) 0
        rw [hf]
        have hcast : ((((List.range cert.faces.size).map fun fi =>
            cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
              cert.faceRodW.getD (3 * fi + 2) 0).sum : Int) : ℝ) / (cert.denY : ℝ) * R.r ^ 2 =
            ((List.range cert.faces.size).map fun fi =>
              ((cert.faceRodW.getD (3 * fi) 0 : ℝ) / (cert.denY : ℝ) +
               (cert.faceRodW.getD (3 * fi + 1) 0 : ℝ) / (cert.denY : ℝ) +
               (cert.faceRodW.getD (3 * fi + 2) 0 : ℝ) / (cert.denY : ℝ)) * R.r ^ 2).sum := by
          have hl : ∀ (l : List Nat), (((l.map fun fi => cert.faceRodW.getD (3 * fi) 0 +
              cert.faceRodW.getD (3 * fi + 1) 0 + cert.faceRodW.getD (3 * fi + 2) 0).sum : Int) : ℝ) /
              (cert.denY : ℝ) * R.r ^ 2 =
              (l.map fun fi => ((cert.faceRodW.getD (3 * fi) 0 : ℝ) / (cert.denY : ℝ) +
                (cert.faceRodW.getD (3 * fi + 1) 0 : ℝ) / (cert.denY : ℝ) +
                (cert.faceRodW.getD (3 * fi + 2) 0 : ℝ) / (cert.denY : ℝ)) * R.r ^ 2).sum := by
            intro l; induction l with
            | nil => simp
            | cons x xs ih => simp only [List.map_cons, List.sum_cons, Int.cast_add]; rw [← ih]; ring
          exact hl _
        rw [hcast]
        refine list_map_sum_le (List.range cert.faces.size) _ _ fun fi hfi => ?_
        have hfiF : fi < cert.faces.size := List.mem_range.mp hfi
        have hfget : cert.faces.getD fi (0, 0, 0) = cert.faces[fi] := by simp [Array.getD, hfiF]
        have hvb := hfacesOk _ (Array.getElem_mem_toList hfiF)
        rw [hfget]; dsimp only
        rcases htri : cert.faces[fi] with ⟨u, v, w⟩
        rw [htri] at hvb; dsimp only at hvb
        rw [eval_append, eval_append]
        have hevR : ∀ (wt : Int) (c : Nat) (hc : cert.B + c < N),
            DiskCovering.Energy.Schur.Exact.HermitianSchur.eval R.z
              (match DiskCovering.N30.Lower.Energy.SchurRLT.mkFin? N (cert.B + cert.n + fi), DiskCovering.N30.Lower.Energy.SchurRLT.mkFin? N (cert.B + c) with
               | some a, some b => if ((wt : ℚ) / dY == 0) = true then [] else [((wt : ℚ) / dY, Atom.rod a b)]
               | _, _ => []) =
            ((wt : ℝ) / (cert.denY : ℝ)) * sqDist (R.z ⟨cert.B + cert.n + fi, by omega⟩) (R.z ⟨cert.B + c, hc⟩) := by
          intro wt c hc
          simp only [DiskCovering.N30.Lower.Energy.SchurRLT.mkFin?, show cert.B + cert.n + fi < N by omega, hc, ↓reduceDIte]
          split_ifs with h0
          · have : ((wt : ℚ) / dY : ℝ) = 0 := by exact_mod_cast beq_iff_eq.mp h0
            simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval]; push_cast [dY] at this; rw [this, zero_mul]
          · simp [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval, Atom.eval, dY]
        rw [hevR _ u (by omega), hevR _ v (by omega), hevR _ w (by omega)]
        have hfeq := R.face_rod_eq ⟨fi, hfiF⟩
        have hfle := R.face_rod_le ⟨fi, hfiF⟩
        simp only [Fin.getElem_fin, htri] at hfeq hfle
        rw [← (hfeq (by omega) (by omega) (by omega)).1, ← (hfeq (by omega) (by omega) (by omega)).2]
        have hsNN : 0 ≤ (cert.faceRodW.getD (3 * fi) 0 : ℝ) / (cert.denY : ℝ) +
            (cert.faceRodW.getD (3 * fi + 1) 0 : ℝ) / (cert.denY : ℝ) +
            (cert.faceRodW.getD (3 * fi + 2) 0 : ℝ) / (cert.denY : ℝ) := by
          have : (cert.faceRodW.getD (3 * fi) 0 : ℝ) / (cert.denY : ℝ) +
              (cert.faceRodW.getD (3 * fi + 1) 0 : ℝ) / (cert.denY : ℝ) +
              (cert.faceRodW.getD (3 * fi + 2) 0 : ℝ) / (cert.denY : ℝ) =
              ((cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
                cert.faceRodW.getD (3 * fi + 2) 0 : Int) : ℝ) / (cert.denY : ℝ) := by push_cast; ring
          rw [this]; exact div_nonneg (by exact_mod_cast hFaceOk fi hfiF) hdYpos.le
        nlinarith [hfle (by omega)]
      unfold DiskCovering.N30.Lower.Energy.SchurRLT.buildQTerms; rw [eval_append]
      have hQ_step := add_le_add hanc_le hfac_le
      have hr2 : R.r ^ 2 ≤ (cert.U : ℝ) ^ 2 := by
        rw [pow_two, pow_two]; exact mul_self_le_mul_self R.r_pos.le R.r_le_U
      have hrodNN : (0 : ℝ) ≤ (rodSum : ℝ) / (cert.denY : ℝ) :=
        div_nonneg (by exact_mod_cast hRodPos.le) hdYpos.le
      have hmono := mul_le_mul_of_nonneg_left hr2 hrodNN
      have hadd_div : ((((List.range cert.B).foldl (fun acc j =>
          acc + cert.ancRodW.getD (2 * j) 0 + cert.ancRodW.getD (2 * j + 1) 0) 0 : Int) : ℝ) / (cert.denY : ℝ)) * R.r ^ 2 +
          ((((List.range cert.faces.size).foldl (fun acc fi =>
          acc + cert.faceRodW.getD (3 * fi) 0 + cert.faceRodW.getD (3 * fi + 1) 0 +
            cert.faceRodW.getD (3 * fi + 2) 0) 0 : Int) : ℝ) / (cert.denY : ℝ)) * R.r ^ 2 =
          ((rodSum : ℝ) / (cert.denY : ℝ)) * R.r ^ 2 := by
        dsimp [rodSum]; push_cast; ring
      refine hQ_step.trans ?_
      rw [hadd_div, ratDiv_eq, ratOfInt_eq, ratOfNat_eq]
      push_cast; rw [← pow_two]; exact hmono
    have hF_le : boundaryFormF (fun j k => (kEntryQ cert.B cert.denK cert.kTri j.val k.val : ℝ)) R.u ≤
        ((ratDiv (ratOfInt rodSum) (ratOfNat cert.denY) * (cert.U * cert.U) : ℚ) : ℝ) := by
      dsimp [schurBlock] at hdown; rw [hKeq] at hdown; linarith
    have huH : ∀ i : Fin cert.B, R.u i ≤ (cert.H : ℝ) := by
      intro i
      have hU_lt_sin : (cert.U : ℝ) < Real.sin (Real.pi * (cert.H : ℝ)) := by
        have hUhi := (FixedIv.ofRat_contains cert.U).2
        have hsin := (hops.sin_contains (hops.mul_contains FixedIv.pi_contains (FixedIv.ofRat_contains cert.H))).1
        have hlt : ((FixedIv.ofRat cert.U).hi : ℝ) / (S : ℝ) <
            ((ops.sin (ops.mul FixedIv.pi (FixedIv.ofRat cert.H))).lo : ℝ) / (S : ℝ) :=
          div_lt_div_of_pos_right (by exact_mod_cast hHsinInt) S_pos_real
        linarith
      have hHpi : Real.pi * (cert.H : ℝ) ≤ Real.pi / 2 := by
        have hHhalf : (cert.H : ℝ) < 1 / 2 := by
          have : (cert.H : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hHhalfQ
          norm_num at this; exact this
        nlinarith [Real.pi_pos]
      have hH0 : -(Real.pi / 2) ≤ Real.pi * (cert.H : ℝ) := by
        have hHp : (0 : ℝ) < (cert.H : ℝ) := Rat.cast_pos.mpr hHposQ
        nlinarith [Real.pi_pos]
      have harc : Real.arcsin R.r ≤ Real.pi * (cert.H : ℝ) := by
        have h1 : Real.arcsin R.r ≤ Real.arcsin (Real.sin (Real.pi * (cert.H : ℝ))) :=
          Real.arcsin_le_arcsin (R.r_le_U.trans hU_lt_sin.le)
        rwa [Real.arcsin_sin hH0 hHpi] at h1
      have hle := (R.u_le_arcsin i).trans harc
      nlinarith [Real.pi_pos]
    obtain ⟨u', hu0', huH', hsum', hcuts', hF'⟩ :=
      dihedral_fundamental_domain_nat (by omega) cert.kTri cert.symGroup cert.symC0 symCuts hsym
        (cert.H : ℝ) ((ratDiv (ratOfInt rodSum) (ratOfNat cert.denY) * (cert.U * cert.U) : ℚ) : ℝ)
        R.u R.u_nonneg huH R.u_sum hF_le
    have hstrict := checkHyperplaneTree_sound ops hops symCuts cert.tree htree u' hu0' huH' hsum' hcuts'
    linarith

/-- Construct a `SchurRLTRealization cert` directly from `D: RadialStrictVoronoiCover 30 radius`
given only the combinatorial header facts (`3 ≤ B < n` and face vertex bounds). -/
def schurRLTRealizationOfCoverOfGuard
    (D : RadialStrictVoronoiCover 30 radius)
    (cert : SchurRLTCert)
    (hB3 : 3 ≤ cert.B) (hBn : cert.B < cert.n)
    (hfacesOk : ∀ f ∈ cert.faces.toList, f.1 < cert.n ∧ f.2.1 < cert.n ∧ f.2.2 < cert.n)
    (m : PhysicalSchurTriangulationMatch D cert) :
    SchurRLTRealization cert := by
  have hfacesVert : ∀ fi : Fin cert.faces.size,
      (cert.faces[fi]).1 < cert.n ∧ (cert.faces[fi]).2.1 < cert.n ∧ (cert.faces[fi]).2.2 < cert.n :=
    fun fi => hfacesOk _ (Array.getElem_mem_toList fi.isLt)
  let st : K5PhysicalState D := K5PhysicalState.ofCover D
  let d : Data D.B := dihedralTransportData D.B D.boundary.count_pos m.shift m.mirror
  have hd : d.Valid := dihedralTransportData_valid D.B D.boundary.count_pos m.shift m.mirror
  have hdRev : d.reverse = m.mirror := dihedralTransportData_reverse D.B D.boundary.count_pos m.shift m.mirror
  let fOf : Fin cert.faces.size → D.Face := fun fi =>
    let hv := hfacesVert fi
    Classical.choose (m.hFaceExists fi hv.1 hv.2.1 hv.2.2)
  have hfSpec : ∀ fi : Fin cert.faces.size,
      m.vMap ⟨(cert.faces[fi]).1, (hfacesVert fi).1⟩ ∈ (fOf fi).val ∧
      m.vMap ⟨(cert.faces[fi]).2.1, (hfacesVert fi).2.1⟩ ∈ (fOf fi).val ∧
      m.vMap ⟨(cert.faces[fi]).2.2, (hfacesVert fi).2.2⟩ ∈ (fOf fi).val :=
    fun fi => Classical.choose_spec (m.hFaceExists fi (hfacesVert fi).1 (hfacesVert fi).2.1 (hfacesVert fi).2.2)
  let zPts : Fin (cert.B + (cert.n + cert.faces.size)) → Point := fun idx =>
    if h1 : idx.val < cert.B then
      reflect m.mirror (ofComplex (st.anchor (d.anchor ⟨idx.val, m.hB.symm ▸ h1⟩)))
    else if h2 : idx.val < cert.B + cert.n then
      reflect m.mirror (ofComplex (st.z (m.vMap ⟨idx.val - cert.B, by omega⟩)))
    else
      reflect m.mirror (ofComplex (st.wFace (fOf ⟨idx.val - cert.B - cert.n, by omega⟩)))
  have hzAnc : ∀ (j : Fin cert.B) (hj : j.val < cert.B + (cert.n + cert.faces.size)),
      zPts ⟨j.val, hj⟩ = reflect m.mirror (D.boundary.switch (d.anchor ⟨j.val, m.hB.symm ▸ j.isLt⟩)) := by
    intro j hj; dsimp [zPts]; simp only [j.isLt, ↓reduceDIte, st.anchor_eq, ofComplex_toComplex]
  have hzSite : ∀ (u : Fin cert.n) (hu : cert.B + u.val < cert.B + (cert.n + cert.faces.size)),
      zPts ⟨cert.B + u.val, hu⟩ = reflect m.mirror (D.center (m.vMap u)) := by
    intro u hu; dsimp [zPts]
    have hnot1 : ¬ cert.B + u.val < cert.B := by omega
    have h2 : cert.B + u.val < cert.B + cert.n := by omega
    simp only [hnot1, h2, ↓reduceDIte, Nat.add_sub_cancel_left, st.z_eq, ofComplex_toComplex]
  have hzFace : ∀ (fi : Fin cert.faces.size)
      (hf : cert.B + cert.n + fi.val < cert.B + (cert.n + cert.faces.size)),
      zPts ⟨cert.B + cert.n + fi.val, hf⟩ = reflect m.mirror (D.witness (fOf fi)) := by
    intro fi hf; dsimp [zPts]
    have hnot1 : ¬ cert.B + cert.n + fi.val < cert.B := by omega
    have hnot2 : ¬ cert.B + cert.n + fi.val < cert.B + cert.n := by omega
    simp only [hnot1, hnot2, ↓reduceDIte,
      show cert.B + cert.n + fi.val - cert.B - cert.n = fi.val by omega,
      st.wFace_eq, ofComplex_toComplex]
  let uVec : Fin cert.B → ℝ := fun i => st.gapRad (d.gap ⟨i.val, m.hB.symm ▸ i.isLt⟩) / (2 * Real.pi)
  let ph : ℝ := (d.sign : ℝ) * st.φ d.base
  have hAncOwnerRods : ∀ (j : Fin cert.B),
      let a := d.anchor ⟨j.val, m.hB.symm ▸ j.isLt⟩
      let o0 := m.vMap ⟨j.val, by omega⟩
      let o1 := m.vMap ⟨(j.val + 1) % cert.B, Nat.lt_trans (Nat.mod_lt _ (by omega)) hBn⟩
      sqDist (D.boundary.switch a) (D.center o0) = sqDist (D.boundary.switch a) (D.center o1) ∧
      sqDist (D.boundary.switch a) (D.center o0) ≤ D.rho ^ 2 := by
    intro j
    let jD : Fin D.B := ⟨j.val, m.hB.symm ▸ j.isLt⟩
    have ho0 : m.vMap ⟨j.val, by omega⟩ =
        D.boundary.owner (dihedralOwnerIdx D.B D.boundary.count_pos m.shift m.mirror jD) := m.hBound j (by omega)
    have ho1 : m.vMap ⟨(j.val + 1) % cert.B, Nat.lt_trans (Nat.mod_lt _ (by omega)) hBn⟩ =
        D.boundary.owner (dihedralOwnerIdx D.B D.boundary.count_pos m.shift m.mirror
          ⟨(jD.val + 1) % D.B, Nat.mod_lt _ D.boundary.count_pos⟩) := by
      have h := m.hBound ⟨(j.val + 1) % cert.B, Nat.mod_lt _ (by omega)⟩
        (Nat.lt_trans (Nat.mod_lt _ (by omega)) hBn)
      convert h using 2; apply Fin.ext; simp [jD, m.hB]
    rw [ho0, ho1]
    cases hmir : m.mirror
    · have hinc := dihedral_anchor_incidence_false D m.shift jD
      dsimp only [d]; rw [hmir, ← hinc.1, ← hinc.2]
      exact ⟨D.boundary.switch_equidistant _, (D.anchor_rods _).2⟩
    · have hinc := dihedral_anchor_incidence_true D m.shift jD
      dsimp only [d]; rw [hmir, ← hinc.2, ← hinc.1]
      have heq := D.boundary.switch_equidistant ((dihedralTransportData D.B D.boundary.count_pos m.shift true).anchor jD)
      exact ⟨heq.symm, heq ▸ (D.anchor_rods _).2⟩
  refine
    { r := D.rho, r_pos := cover_rho_pos D, r_le_U := m.hU, z := zPts, u := uVec, phase := ph
      u_nonneg := fun i => div_nonneg (st.gapRad_pos _).le (by positivity)
      u_le_arcsin := fun i => ?_, u_sum := ?_, anchor_polar := fun j => ?_
      anchor_rod_eq := fun j hj1 hj2 => ?_, anchor_rod_le := fun j hj1 => ?_
      face_rod_eq := fun fi => ?_, face_rod_le := fun fi => ?_ }
  · have hg := gapRad_le_two_arcsin_rho D (d.gap ⟨i.val, m.hB.symm ▸ i.isLt⟩)
    have hmul : Real.pi * uVec i = st.gapRad (d.gap ⟨i.val, m.hB.symm ▸ i.isLt⟩) / 2 := by
      dsimp [uVec]; field_simp [Real.pi_ne_zero]
    linarith
  · have hreidx : (∑ i : Fin cert.B, uVec i) =
        (∑ i : Fin D.B, st.gapRad (d.gap i)) / (2 * Real.pi) := by
      rw [Finset.sum_div, ← Equiv.sum_comp (finCongr m.hB)]
      exact Finset.sum_congr rfl fun _ _ => rfl
    rw [hreidx, d.sum_gap hd, st.gapRad_sum]
    field_simp [Real.pi_ne_zero]
  · have hcast : Fin.castAdd (cert.n + cert.faces.size) j = ⟨j.val, by omega⟩ := rfl
    rw [hcast, hzAnc j (by omega), ← hdRev]
    have htr := (st.anchor_cyclic_transport d hd).1 ⟨j.val, m.hB.symm ▸ j.isLt⟩
    rw [htr]
    have hpref : anglePrefix (fun k : Fin D.B => st.gapRad (d.gap k)) ⟨j.val, m.hB.symm ▸ j.isLt⟩ =
        2 * Real.pi * ∑ t : Fin cert.B, if t.val < j.val then uVec t else 0 := by
      rw [← prefix_angle]; unfold prefixSum
      rw [Finset.mul_sum, ← Equiv.sum_comp (finCongr m.hB)]
      refine Finset.sum_congr rfl fun t _ => ?_
      change (if t.val < j.val then st.gapRad (d.gap t) else 0) =
        2 * Real.pi * if t.val < j.val then st.gapRad (d.gap t) / (2 * Real.pi) else 0
      split_ifs
      · field_simp [Real.pi_ne_zero]
      · simp
    rw [hpref]; rfl
  · rw [hzAnc j (by omega), hzSite ⟨j.val, by omega⟩ hj1,
      hzSite ⟨(j.val + 1) % cert.B, Nat.lt_trans (Nat.mod_lt _ (by omega)) hBn⟩ hj2,
      sqDist_reflect, sqDist_reflect]
    exact (hAncOwnerRods j).1
  · rw [hzAnc j (by omega), hzSite ⟨j.val, by omega⟩ hj1, sqDist_reflect]
    exact (hAncOwnerRods j).2
  · have hv := hfacesVert fi; have hsp := hfSpec fi
    rcases htri : cert.faces[fi] with ⟨a, b, c⟩; simp only [htri] at hv hsp
    intro ha hb hc
    rw [hzFace fi (by omega), hzSite ⟨a, hv.1⟩ ha, hzSite ⟨b, hv.2.1⟩ hb,
      hzSite ⟨c, hv.2.2⟩ hc, sqDist_reflect, sqDist_reflect, sqDist_reflect]
    exact ⟨D.witness_equal_distance (fOf fi) hsp.1 hsp.2.1,
           D.witness_equal_distance (fOf fi) hsp.1 hsp.2.2⟩
  · have hv := hfacesVert fi; have hsp := hfSpec fi
    rcases htri : cert.faces[fi] with ⟨a, b, c⟩; simp only [htri] at hv hsp
    intro ha; rw [hzFace fi (by omega), hzSite ⟨a, hv.1⟩ ha, sqDist_reflect]
    exact D.witness_rods (fOf fi) hsp.1

theorem k5_native_schur_rlt_excluded (ops : IvOps) (hops : ops.Sound)
    (D : RadialStrictVoronoiCover 30 radius) (cert : SchurRLTCert)
    (hchk : checkSchurRLTCert ops HermitianSchurNative.checkTerms
      HermitianSchurNative.checkSymmetricTable cert = true)
    (m : PhysicalSchurTriangulationMatch D cert) :
    False := by
  have hHdr : checkSchurHeaderGuard ops cert = true := by
    unfold checkSchurRLTCert at hchk; dsimp only at hchk
    split_ifs at hchk with hbad; simpa [Bool.not_eq_true'] using hbad
  unfold checkSchurHeaderGuard at hHdr
  simp only [allArray_eq_toList_all, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hHdr
  rcases hHdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB3, hBn⟩, _⟩, _⟩, _⟩, hfacesOk⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact checkSchurRLTCert_excluded ops hops cert hchk
    (schurRLTRealizationOfCoverOfGuard D cert hB3 hBn
      (fun f hf => ⟨(hfacesOk f hf).1.1, (hfacesOk f hf).1.2, (hfacesOk f hf).2⟩) m)

theorem k5_native_schur_rlt_k1_excluded (ops : IvOps) (hops : ops.Sound)
    (D : RadialStrictVoronoiCover 30 radius) (cert : SchurRLTCert)
    (hchk : checkSchurRLTCert ops HermitianSchurNative.checkTerms
      HermitianSchurNative.checkSymmetricTable cert = true)
    (hU : D.rho ≤ (cert.U : ℝ))
    {k1Faces : Array TriFace} {isoShift : Nat} {isoMirror : Bool}
    {isoMap isoInv : Array Nat}
    (hIso : DiskCovering.N30.Lower.Energy.HermitianObstruction.checkK1FaceIso cert.n cert.B k1Faces cert.faces
      isoShift isoMirror isoMap isoInv = true)
    (m : PhysicalK1TriangulationMatch D cert.n cert.B k1Faces) :
    False :=
  k5_native_schur_rlt_excluded ops hops D cert hchk
    (PhysicalSchurTriangulationMatch.ofK1Iso hU hIso m)

theorem checkSchurBundleFromArray_sound (ops : IvOps) (data : Array Int)
    (certs : Array SchurRLTCert) (cnt : Nat)
    (hdec : decodeSchurBundle data = some certs)
    (hchk : checkSchurBundleFromArray ops HermitianSchurNative.checkTerms
      HermitianSchurNative.checkSymmetricTable data = some cnt) :
    certs.size = cnt ∧ 0 < cnt ∧
      ∀ cert ∈ certs.toList,
        checkSchurRLTCert ops HermitianSchurNative.checkTerms
          HermitianSchurNative.checkSymmetricTable cert = true := by
  unfold checkSchurBundleFromArray at hchk
  rw [hdec] at hchk; dsimp only at hchk
  split_ifs at hchk with hok
  simp only [Option.some.injEq] at hchk; subst hchk
  rw [allArray_eq_toList_all] at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hok
  have hpos : 0 < certs.size := by
    by_contra h0
    have hemp : certs.isEmpty = true := Array.isEmpty_iff_size_eq_zero.mpr (by omega)
    rw [hemp] at hok; cases hok.1
  exact ⟨rfl, hpos, hok.2⟩

theorem checkSchurBundleFromArray_exists (ops : IvOps) (data : Array Int) (cnt : Nat)
    (hchk : checkSchurBundleFromArray ops HermitianSchurNative.checkTerms
      HermitianSchurNative.checkSymmetricTable data = some cnt) :
    ∃ certs : Array SchurRLTCert,
      decodeSchurBundle data = some certs ∧ certs.size = cnt ∧ 0 < cnt ∧
        ∀ cert ∈ certs.toList,
          checkSchurRLTCert ops HermitianSchurNative.checkTerms
            HermitianSchurNative.checkSymmetricTable cert = true := by
  unfold checkSchurBundleFromArray at hchk
  cases hdec : decodeSchurBundle data with
  | none => simp [hdec] at hchk
  | some certs =>
    have hs := checkSchurBundleFromArray_sound ops data certs cnt hdec (by
      unfold checkSchurBundleFromArray; rw [hdec]; simpa [hdec] using hchk)
    exact ⟨certs, rfl, hs⟩

/-- **Payload-Parameterized K5 Schur-RLT Exclusion**:
quantifies over an abstract `payload: CompactStream.Payload` so certificate shards
never inline large stream literals into theorem goal types. -/
theorem schur_payload_excluded (ops : IvOps) (hops : ops.Sound)
    (payload : Payload) (certs : Array SchurRLTCert) (cnt : Nat)
    (hdec : decodeSchurPayload payload = some certs)
    (hchk : checkSchurPayload ops payload = some cnt)
    (D : RadialStrictVoronoiCover 30 radius)
    (hMatch : ∃ cert ∈ certs.toList, Nonempty (PhysicalSchurTriangulationMatch D cert)) :
    False := by
  unfold decodeSchurPayload at hdec
  unfold checkSchurPayload at hchk
  cases hp : payload.decode with
  | none => simp [hp] at hdec
  | some data =>
    simp only [hp] at hdec hchk
    have hs := checkSchurBundleFromArray_sound ops data certs cnt hdec hchk
    rcases hMatch with ⟨cert, hmem, ⟨m⟩⟩
    exact k5_native_schur_rlt_excluded ops hops D cert (hs.2.2 cert hmem) m

theorem schur_payload_k1_excluded (ops : IvOps) (hops : ops.Sound)
    (payload : Payload) (certs : Array SchurRLTCert) (cnt : Nat)
    (hdec : decodeSchurPayload payload = some certs)
    (hchk : checkSchurPayload ops payload = some cnt)
    (D : RadialStrictVoronoiCover 30 radius)
    (hMatch : ∃ cert ∈ certs.toList,
      D.rho ≤ (cert.U : ℝ) ∧
      ∃ (k1Faces : Array TriFace) (isoShift : Nat) (isoMirror : Bool) (isoMap isoInv : Array Nat),
        DiskCovering.N30.Lower.Energy.HermitianObstruction.checkK1FaceIso cert.n cert.B k1Faces cert.faces
          isoShift isoMirror isoMap isoInv = true ∧
        Nonempty (PhysicalK1TriangulationMatch D cert.n cert.B k1Faces)) :
    False := by
  rcases hMatch with ⟨cert, hmem, hU, k1Faces, isoShift, isoMirror, isoMap, isoInv, hIso, ⟨m⟩⟩
  exact schur_payload_excluded ops hops payload certs cnt hdec hchk D
    ⟨cert, hmem, ⟨PhysicalSchurTriangulationMatch.ofK1Iso hU hIso m⟩⟩

/-! ## Section 6: Unified K5 Native Leaf Discharge -/

/-- Unified K5 native leaf discharge evidence on `D: RadialStrictVoronoiCover 30 radius`
parameterized over an arbitrary certified interval backend `ops: IvOps`. -/
inductive K5NativeLeafDischarge (ops : IvOps) (D : RadialStrictVoronoiCover 30 radius) : Prop where
  | ofHermitianK1 (cert : HermitianCert)
      (hchk : checkHermitianCert ops HermitianSchurNative.checkTerms cert = true)
      (hU : D.rho ≤ (cert.U : ℝ))
      (hMatch : PhysicalK1TriangulationMatch D cert.n cert.B cert.k1Faces)
  | ofHermitianDirect (cert : HermitianCert)
      (hchk : checkHermitianCert ops HermitianSchurNative.checkTerms cert = true)
      (hU : D.rho ≤ (cert.U : ℝ))
      (hMatch : PhysicalOrientedTriangulationMatch D cert.n cert.B cert.faces)
  | ofSchurRLT (cert : SchurRLTCert)
      (hchk : checkSchurRLTCert ops HermitianSchurNative.checkTerms
        HermitianSchurNative.checkSymmetricTable cert = true)
      (hMatch : PhysicalSchurTriangulationMatch D cert)
  | ofSchurRLTK1 (cert : SchurRLTCert)
      (hchk : checkSchurRLTCert ops HermitianSchurNative.checkTerms
        HermitianSchurNative.checkSymmetricTable cert = true)
      (hU : D.rho ≤ (cert.U : ℝ))
      (k1Faces : Array TriFace) (isoShift : Nat) (isoMirror : Bool)
      (isoMap isoInv : Array Nat)
      (hIso : DiskCovering.N30.Lower.Energy.HermitianObstruction.checkK1FaceIso cert.n cert.B k1Faces cert.faces
        isoShift isoMirror isoMap isoInv = true)
      (hMatch : PhysicalK1TriangulationMatch D cert.n cert.B k1Faces)

theorem K5NativeLeafDischarge.excluded {ops : IvOps} (hops : ops.Sound)
    {D : RadialStrictVoronoiCover 30 radius} (h : K5NativeLeafDischarge ops D) : False := by
  cases h with
  | ofHermitianK1 cert hchk hU m => exact k5_native_hermitian_excluded ops hops D cert hchk hU m
  | ofHermitianDirect cert hchk hU m => exact k5_native_hermitian_direct_excluded ops hops D cert hchk hU m
  | ofSchurRLT cert hchk m => exact k5_native_schur_rlt_excluded ops hops D cert hchk m
  | ofSchurRLTK1 cert hchk hU _ _ _ _ _ hIso m =>
      exact k5_native_schur_rlt_k1_excluded ops hops D cert hchk hU hIso m

/-- **Full Partition-Tree Physical Exclusion with Native K5 Discharge**:
discharges every `k5` leaf via any certified `IvOps` native backend (`Hermitian`
or `Schur-RLT`) alongside `active`, `empty`, and `cand` leaves on
`D: RadialStrictVoronoiCover 30 radius`. -/
theorem partition_tree_with_k5_native_excluded
    {ops : IvOps} (hops : ops.Sound)
    {dom : DomainSpec} {skels : Array SkelMeta} {nLeaves : Nat} {tree : PartitionTree}
    {obs : List LeafObligation}
    (hVal : validatePartitionTree dom nLeaves tree = some obs)
    (hEmptyOk : checkAllEmptyLeaves dom skels obs = true)
    (hSkUniq : ∀ sk1 ∈ skels.toList, ∀ sk2 ∈ skels.toList, sk1.sid = sk2.sid → sk1 = sk2)
    (D : RadialStrictVoronoiCover 30 radius)
    (emb : PhysicalSkeletonEmbedding D dom skels)
    (hActive : ∀ (lid : Nat) (ob : LeafObligation),
      ob ∈ obs → ob.kind = .active lid →
      wordInObligation dom emb.sk emb.sk.sid (extractedShellWord D emb.ring) ob = true →
      ActiveLeafPhysicalDischarge D)
    (hCand : ∀ ob ∈ obs, ob.kind = .cand →
      wordInObligation dom emb.sk emb.sk.sid (extractedShellWord D emb.ring) ob = true →
      PhysicalCandEdgeMatchShifted D)
    (hK5 : ∀ ob ∈ obs, ob.kind = .k5 →
      wordInObligation dom emb.sk emb.sk.sid (extractedShellWord D emb.ring) ob = true →
      K5NativeLeafDischarge ops D) :
    False :=
  partition_tree_unified_physical_excluded hVal hEmptyOk hSkUniq D emb hActive hCand
    (fun ob hob hkind hwin => (hK5 ob hob hkind hwin).excluded hops)

end

end DiskCovering.N30.Lower.Residual.Bridges.GlobalOracleNative
