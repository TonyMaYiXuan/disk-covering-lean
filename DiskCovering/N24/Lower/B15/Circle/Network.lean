module

public import DiskCovering.N24.Lower.B15.Circle.Frame
public import DiskCovering.N24.Lower.B15.Circle.SourceData
public import DiskCovering.Energy.Graph.RoundedSchur
meta import DiskCovering.N24.Lower.B15.Circle.Frame
meta import DiskCovering.N24.Lower.B15.Circle.SourceData
meta import DiskCovering.Energy.Graph.RoundedSchur
import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle
open Energy.Graph (edgeNetwork)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Energy Energy.Graph Energy.Graph.RoundedSchur
open scoped BigOperators

abbrev Model := Fin 23
abbrev Pair := Fin 28
abbrev Index := Fin 5 → Port
def massScale : ℕ := 10^17
def coeffScale : ℕ := 10^12
def model (m : Model) : Core :=
  ⟨((SourceData.modelIds.decode.getD #[]).getD m.val 0).toNat%39,by omega⟩
def mass (m : Model) (e : Rod) := ((SourceData.masses.decode.getD #[]).getD (40*m.val+e.val) 0).toNat
def stiffness (m : Model) (p : Pair) := ((SourceData.conductances.decode.getD #[]).getD (28*m.val+p.val) 0).toNat
def pair : Pair → Port × Port := (
  _root_.Matrix.vecCons ((0,1)) <|
  _root_.Matrix.vecCons ((0,2)) <|
  _root_.Matrix.vecCons ((0,3)) <|
  _root_.Matrix.vecCons ((0,4)) <|
  _root_.Matrix.vecCons ((0,5)) <|
  _root_.Matrix.vecCons ((0,6)) <|
  _root_.Matrix.vecCons ((0,7)) <|
  _root_.Matrix.vecCons ((1,2)) <|
  _root_.Matrix.vecCons ((1,3)) <|
  _root_.Matrix.vecCons ((1,4)) <|
  _root_.Matrix.vecCons ((1,5)) <|
  _root_.Matrix.vecCons ((1,6)) <|
  _root_.Matrix.vecCons ((1,7)) <|
  _root_.Matrix.vecCons ((2,3)) <|
  _root_.Matrix.vecCons ((2,4)) <|
  _root_.Matrix.vecCons ((2,5)) <|
  _root_.Matrix.vecCons ((2,6)) <|
  _root_.Matrix.vecCons ((2,7)) <|
  _root_.Matrix.vecCons ((3,4)) <|
  _root_.Matrix.vecCons ((3,5)) <|
  _root_.Matrix.vecCons ((3,6)) <|
  _root_.Matrix.vecCons ((3,7)) <|
  _root_.Matrix.vecCons ((4,5)) <|
  _root_.Matrix.vecCons ((4,6)) <|
  _root_.Matrix.vecCons ((4,7)) <|
  _root_.Matrix.vecCons ((5,6)) <|
  _root_.Matrix.vecCons ((5,7)) <|
  _root_.Matrix.vecCons ((6,7)) <|
  _root_.Matrix.vecEmpty)
def portPair (p : Pair) := (anchor (pair p).1,anchor (pair p).2)
def distance (p : Pair) := (pair p).2.val-(pair p).1.val
def inside (p : Pair) (i : Port) : Bool := decide ((pair p).1 ≤ i ∧ i < (pair p).2)
def count (β : Index) (p : Pair) := ((List.ofFn β).filter (inside p)).length
def chord (p : Pair) (k : Nat) : Int :=
  (SourceData.coefficients.decode.getD #[]).getD (6*(distance p-1)+k) 0
def net {n : ℕ} {E : Type} [Fintype E] (e : E → Fin n × Fin n) (w : E → ℕ) : Energy.Graph.RoundedSchur.Matrix n :=
  fun i j => ∑ t, if (e t).1=(e t).2 then 0 else
    (if (e t).1=i ∧ (e t).2=j then w t else 0)+(if (e t).1=j ∧ (e t).2=i then w t else 0)
def input (m : Model) := net (rod (model m)) (mass m)
def boundary (m : Model) := net portPair (stiffness m)
def order := ((List.range 17).map (·+8)).reverse
def responseCheck (m : Model) : Bool :=
  match runIndices order (input m) with
  | none => false
  | some W => decide (∀ i j : V,W i j=boundary m i j)
theorem mass_le : ∀ m : Model,∑ e,mass m e≤massScale := by native_decide
theorem well_formed : ∀ m : Model,WellFormed (input m) := by native_decide
-- Store the decoded edge weights and finite endpoint tables before scanning matrix entries.
@[noinline] private def networkTable {k : Nat}
    (e : Vector (V × V) k) (w : Vector Nat k) : Table :=
  tableOfMatrix (net (fun i : Fin k => e[i.val]) (fun i : Fin k => w[i.val]))

private theorem networkTable_eq {k : Nat} (e : Fin k → V × V) (w : Fin k → Nat) :
    networkTable (Vector.ofFn e) (Vector.ofFn w) = tableOfMatrix (net e w) := by
  simp [networkTable]

@[noinline] private def inputTable (m : Model) : Table :=
  networkTable (Vector.ofFn (rod (model m))) (Vector.ofFn (mass m))

@[noinline] private def boundaryTable (m : Model) : Table :=
  networkTable (Vector.ofFn portPair) (Vector.ofFn (stiffness m))

-- Compare the stored elimination result with the original boundary matrix entrywise.
@[noinline] private def responseTableCheck (A B : Table) : Bool :=
  match runIndicesTable (n := 25) order A with
  | none => false
  | some W => decide (∀ i j : V, tableView W i j = tableView B i j)

private theorem responseTableCheck_eq (m : Model) :
    responseTableCheck (tableOfMatrix (input m)) (tableOfMatrix (boundary m)) = responseCheck m := by
  unfold responseTableCheck responseCheck
  rw [← tableView_ofMatrix (input m), ← runIndicesTable_binding]
  cases h : runIndicesTable (n := 25) order (tableOfMatrix (input m)) <;>
    simp only [h, Option.map_none, Option.map_some, tableView_ofMatrix]

private theorem responseTablesChecked :
    (List.finRange 23).all (fun m => responseTableCheck (inputTable m) (boundaryTable m)) = true := by
  native_decide

theorem responseChecked (m : Model) : responseCheck m = true := by
  have h := List.all_eq_true.mp responseTablesChecked m (List.mem_finRange m)
  rw [inputTable, boundaryTable, networkTable_eq, networkTable_eq] at h
  exact (responseTableCheck_eq m).symm.trans h

noncomputable section
theorem cast_net {n : ℕ} {E : Type} [Fintype E] (e : E → Fin n × Fin n) (w : E → ℕ) :
    realMatrix (net e w)=edgeNetwork e (fun i=>(w i:ℝ)) := by
  funext i j
  simp only [realMatrix,net,edgeNetwork,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : (e k).1 = (e k).2
  · simp only [h,ite_true,Nat.cast_zero,ne_self_iff_false,ite_false]
  · simp only [h,ite_false]
    split_ifs <;> push_cast <;> simp only [zero_add,add_zero]

theorem network_bound (edges : Rod → V × V) (w : Rod → ℕ) (K : Pair → ℕ)
    (z : V → Point) {T : ℝ} (hT : 0≤T)
    (hr : ∀ e,sqDist (z (edges e).1) (z (edges e).2)≤T)
    (hw : WellFormed (net edges w)) (hMass : ∑ e,w e≤massScale)
    {W : Energy.Graph.RoundedSchur.Matrix 25} (h : runIndices order (net edges w)=some W)
    (he : W=net portPair K) :
    (∑ p : Pair,(K p:ℝ)*sqDist (z (anchor (pair p).1)) (z (anchor (pair p).2)))≤(massScale:ℝ)*T := by
  have bound := (runIndices_sound order (net edges w) W hw h).2 z
  rw [he,cast_net,cast_net,networkEnergy_edgeNetwork,networkEnergy_edgeNetwork] at bound
  change (∑ p : Pair,(K p:ℝ)*sqDist (z (anchor (pair p).1)) (z (anchor (pair p).2)))≤_ at bound
  refine bound.trans ?_
  calc
    _ ≤ ∑ e,(w e:ℝ)*T := Finset.sum_le_sum (fun e _ =>
      mul_le_mul_of_nonneg_left (hr e) (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [←Finset.sum_mul,←Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hMass) hT

theorem energy_le (m : Model) (z : V → Point)
    (hr : ∀ e, sqDist (z (rod (model m) e).1) (z (rod (model m) e).2)≤DiskCovering.N24.Lower.B15.Radial.tau^2) :
    (∑ p : Pair,(stiffness m p:ℝ)*sqDist (z (anchor (pair p).1)) (z (anchor (pair p).2)))≤
      (massScale:ℝ)*DiskCovering.N24.Lower.B15.Radial.tau^2 := by
  have ck:=responseChecked m
  unfold responseCheck at ck
  cases h : runIndices order (input m) with
  | none => simp [h] at ck
  | some W =>
    simp only [h] at ck
    have he : W=boundary m := funext (fun i=>funext (fun j=>(of_decide_eq_true ck) i j))
    exact network_bound (rod (model m)) (mass m) (stiffness m) z (sq_nonneg _) hr
      (well_formed m) (mass_le m) h he

end
end DiskCovering.N24.Lower.B15.Circle
