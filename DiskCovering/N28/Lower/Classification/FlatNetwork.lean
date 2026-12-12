module

public import DiskCovering.N28.Lower.Energy.IntegerGramSound
public import DiskCovering.N28.Root.ComparisonRadius
public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.Energy.Simplex.SignedCircleSimplex
public import DiskCovering.Geometry.UnitDiskVoronoi.Circle

@[expose] public section

/-! An exact scalar response from the original rods to their circle anchors.
The same rational pair weights are used by the grounded Gram and by the
whole-simplex lower bound. -/
namespace DiskCovering.N28.Lower.Classification.FlatNetwork
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (sqDist_eq)

open Geometry.UnitDiskVoronoi Exact.Certificate.CompactData
open DiskCovering.Energy.Simplex.SignedCircleCertificate
open scoped BigOperators

structure Network (n b p e : ℕ) where
  ground : Fin n
  anchor : Fin b → Fin n
  pair : Fin p → Fin b × Fin b
  edge : Fin e → Fin n × Fin n
  weights : Fin e → ℕ

structure Response (n : ℕ) where
  scaleSq : Int
  columns : List (DiskCovering.N28.Lower.Energy.Area.IntegerGram.Vector n)
  turns : Array Int
  pairData : Array Int

def readEntry (n : ℕ) : Reader (DiskCovering.N28.Lower.Energy.Area.IntegerGram.Entry n) := fun cursor => do
  let (i,cursor) ← readNat cursor
  let (value,cursor) ← readInt cursor
  if h : i < n then return ((⟨i,h⟩,value),cursor)
  else none

def readResponse (n : ℕ) : Reader (Response n) := fun cursor => do
  let (scaleSq,cursor) ← readInt cursor
  let (columns,cursor) ← readList (readList (readEntry n)) cursor
  let (turns,cursor) ← readList readInt cursor
  let (pairData,cursor) ← readList readInt cursor
  return (⟨scaleSq,columns,turns.toArray,pairData.toArray⟩,cursor)

def den : ℚ := 10^12
def gapCap : ℚ := 72475077327373/10^15

namespace Network

variable {n b p e : ℕ} (G : Network n b p e) (W : Response n)

abbrev Term (n : ℕ) := (Fin n × Fin n) × Int

def edgeForm (t : Term n) : DiskCovering.N28.Lower.Energy.Area.IntegerGram.Form n :=
  let a : DiskCovering.N28.Lower.Energy.Area.IntegerGram.Vector n := [(t.1.1,1),(t.1.2,-1)]
  DiskCovering.N28.Lower.Energy.Area.IntegerGram.scale t.2 (DiskCovering.N28.Lower.Energy.Area.IntegerGram.outer a a)

private theorem form_sum (ts : List (Term n)) (x : Fin n → ℝ) :
    DiskCovering.N28.Lower.Energy.Area.IntegerGram.value (ts.flatMap edgeForm) x =
      (ts.map (fun t => (t.2 : ℝ)*(x t.1.1-x t.1.2)^2)).sum := by
  induction ts with
  | nil => simp [DiskCovering.N28.Lower.Energy.Area.IntegerGram.value]
  | cons t ts ih =>
    simp only [List.flatMap_cons,DiskCovering.N28.Lower.Energy.Area.IntegerGram.value_append,ih,List.map_cons,List.sum_cons]
    congr 1
    rw [edgeForm,DiskCovering.N28.Lower.Energy.Area.IntegerGram.value_scale,DiskCovering.N28.Lower.Energy.Area.IntegerGram.value_outer]
    simp only [DiskCovering.N28.Lower.Energy.Area.IntegerGram.linear,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Int.cast_neg,Int.cast_one,one_mul,neg_one_mul,add_zero]
    ring

def datum {n : ℕ} (W : Response n) (j k : ℕ) := W.pairData.getD (6*j+k) 0
def upperTerm (j : Fin e) : Term n := (G.edge j,(G.weights j : Int))
def lowerTerm (j : Fin p) : Term n :=
  ((G.anchor (G.pair j).1,G.anchor (G.pair j).2),-datum W j.val 0)
def grounded : DiskCovering.N28.Lower.Energy.Area.IntegerGram.Form n :=
  ((List.ofFn G.upperTerm ++ List.ofFn (G.lowerTerm W)).flatMap edgeForm) ++ [((G.ground,G.ground),10^12)]

def price (j : Fin p) : ℚ := (datum W j.val 0 : ℚ)/den
def rodWeight (j : Fin e) : ℚ := (G.weights j : ℚ)/den
def cost : ℚ := (∑ j, G.rodWeight j) * upperRadiusQ^2
def bound : ℚ := G.cost+1/10^10

def circle : Certificate b p where
  gapCap := gapCap
  anchor i := (W.turns.getD i.val 0 : ℚ)/10^15
  pairs j := ⟨(G.pair j).1,(G.pair j).2,price W j,(datum W j.val 1 : ℚ)/10^13,2,
    (datum W j.val 2 : ℚ)/10^13,(datum W j.val 3 : ℚ)/10^13,
    (datum W j.val 4 : ℚ)/10^13,(datum W j.val 5 : ℚ)/10^13⟩
  gram := ⟨#[],#[],0⟩
  negativeUpperThreshold := fun _ => 0
  negativeLowerThreshold := fun _ => 0
  negativeRadius := fun _ => 0
  linearThreshold := 0

def check : Bool :=
  DiskCovering.N28.Lower.Energy.Area.IntegerGram.check W.scaleSq (G.grounded W) W.columns &&
  DiskCovering.Energy.Simplex.SignedCircleCertificate.baseCheck (G.circle W) &&
  DiskCovering.Energy.Simplex.SignedCircleSimplex.checkCore (G.circle W) (fun _ => 1) G.bound

private theorem one_axis
    (ok : DiskCovering.N28.Lower.Energy.Area.IntegerGram.check W.scaleSq (G.grounded W) W.columns = true)
    (x : Fin n → ℝ) (hx : x G.ground=0) :
    (∑ j : Fin p, (datum W j.val 0 : ℝ)*(x (G.anchor (G.pair j).1)-x (G.anchor (G.pair j).2))^2) ≤
      ∑ j : Fin e, (G.weights j : ℝ)*(x (G.edge j).1-x (G.edge j).2)^2 := by
  have h := DiskCovering.N28.Lower.Energy.Area.IntegerGram.check_sound W.scaleSq (G.grounded W) W.columns ok x
  rw [grounded,DiskCovering.N28.Lower.Energy.Area.IntegerGram.value_append,form_sum] at h
  simp only [List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    upperTerm,lowerTerm,Int.cast_natCast,Int.cast_neg,neg_mul,
    Finset.sum_neg_distrib] at h
  have h0 : DiskCovering.N28.Lower.Energy.Area.IntegerGram.value ([((G.ground,G.ground),10^12)] : DiskCovering.N28.Lower.Energy.Area.IntegerGram.Form n) x = 0 := by
    simp [DiskCovering.N28.Lower.Energy.Area.IntegerGram.value,hx]
  rw [h0] at h
  linarith

private theorem boundary_lower
    (ok : DiskCovering.N28.Lower.Energy.Area.IntegerGram.check W.scaleSq (G.grounded W) W.columns = true)
    (z : Fin n → Point) :
    (∑ j : Fin p, (price W j : ℝ)*sqDist (z (G.anchor (G.pair j).1)) (z (G.anchor (G.pair j).2))) ≤
      ∑ j : Fin e, (G.rodWeight j : ℝ)*sqDist (z (G.edge j).1) (z (G.edge j).2) := by
  let x (i : Fin n) := (z i).1-(z G.ground).1
  let y (i : Fin n) := (z i).2-(z G.ground).2
  have hx := one_axis G W ok x (by simp [x])
  have hy := one_axis G W ok y (by simp [y])
  have eq (i j : Fin n) : sqDist (z i) (z j)=(x i-x j)^2+(y i-y j)^2 := by
    dsimp [sqDist,x,y]
    ring
  have h : (∑ j : Fin p, (datum W j.val 0 : ℝ)*sqDist (z (G.anchor (G.pair j).1)) (z (G.anchor (G.pair j).2))) ≤
      ∑ j : Fin e, (G.weights j : ℝ)*sqDist (z (G.edge j).1) (z (G.edge j).2) := by
    simp_rw [eq,mul_add,Finset.sum_add_distrib]
    exact add_le_add hx hy
  have hh := div_le_div_of_nonneg_right h (show (0:ℝ)≤10^12 by norm_num)
  unfold price rodWeight den
  push_cast
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  exact hh

theorem exclude (ok : G.check W = true) (z : Fin n → Point) (g u : Fin b → ℝ) (phase : ℝ)
    (hgu : CappedTurns (G.circle W) g u) (hpoint : ∀ i, z (G.anchor i) = boundaryPoint (phase+u i))
    (hrods : ∀ j, sqDist (z (G.edge j).1) (z (G.edge j).2) ≤ upperRadius^2) : False := by
  obtain ⟨hgrams,hcore⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hgram,hbase⟩ := Bool.and_eq_true_iff.mp hgrams
  have ac : DiskCovering.Energy.Simplex.SignedCircleSimplex.check (G.circle W) (fun _ => 1) G.bound=true :=
    Bool.and_eq_true_iff.mpr ⟨hbase,hcore⟩
  have henergy := DiskCovering.Energy.Simplex.SignedCircleSimplex.check_sound _ _ _ ac g u hgu
  have edge_lower := boundary_lower G W hgram z
  have hs (i j : Fin b) : sqDist (z (G.anchor i)) (z (G.anchor j)) =
      2*(1-Real.cos (2*Real.pi*(u j-u i))) := by
    rw [hpoint,hpoint,sqDist_eq,boundaryPoint_sqNorm,boundaryPoint_sqNorm,boundaryPoint_dot]
    rw [show 2*Real.pi*(phase+u i-(phase+u j)) = -(2*Real.pi*(u j-u i)) by ring,
      Real.cos_neg]
    ring
  have hcircle : DiskCovering.Energy.Simplex.SignedCircleCertificate.energy (G.circle W) u ≤
      ∑ j : Fin e,(G.rodWeight j : ℝ)*sqDist (z (G.edge j).1) (z (G.edge j).2) := by
    simp_rw [hs] at edge_lower
    simpa only [DiskCovering.Energy.Simplex.SignedCircleCertificate.energy,circle,mul_left_comm,mul_assoc,mul_comm] using edge_lower
  have cost_le : (∑ j : Fin e,(G.rodWeight j : ℝ)*sqDist (z (G.edge j).1) (z (G.edge j).2)) ≤
      (G.cost : ℝ) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun (j : Fin e) _ =>
      mul_le_mul_of_nonneg_left (hrods j) (show (0:ℝ)≤(G.rodWeight j:ℝ) by
        unfold rodWeight den
        positivity))
    simpa only [cost,Rat.cast_mul,Rat.cast_sum,Rat.cast_pow,upperRadius,Finset.sum_mul] using h
  have impossible := (henergy.trans hcircle).trans cost_le
  change ((G.cost+1/10^10 : ℚ) : ℝ) ≤ (G.cost : ℝ) at impossible
  push_cast at impossible
  linarith

end Network

end DiskCovering.N28.Lower.Classification.FlatNetwork
