module

public import DiskCovering.N13.Lower.Forest.Catalog
public import DiskCovering.N13.Lower.Forest.TreeData
public import DiskCovering.N13.Lower.Forest.LocalExclusion
meta import DiskCovering.Basic
meta import DiskCovering.Energy.Graph.AnchorIsolation
meta import DiskCovering.Energy.Graph.Force
meta import DiskCovering.Energy.Graph.GramDomination
meta import DiskCovering.Energy.Graph.GraphEnergy
meta import DiskCovering.Exact.Matrix.HarmonicResponse
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.IntervalHorner
meta import DiskCovering.Exact.Interval.RationalTrig50
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Certificate.Matrix.IntervalMatrixPositive
meta import DiskCovering.Exact.Root.BoxContraction
meta import DiskCovering.Exact.Root.PolynomialContraction
meta import DiskCovering.Exact.Root.RationalContractionBounds
meta import DiskCovering.Exact.Root.RootIsolation
meta import DiskCovering.Geometry.Basic.Plane
meta import DiskCovering.Geometry.Basic.Rotation
meta import DiskCovering.N13.Configuration
meta import DiskCovering.N13.Lower.Forest.Block000
meta import DiskCovering.N13.Lower.Forest.Block001
meta import DiskCovering.N13.Lower.Forest.Block002
meta import DiskCovering.N13.Lower.Forest.Block003
meta import DiskCovering.N13.Lower.Forest.Block004
meta import DiskCovering.N13.Lower.Forest.Block005
meta import DiskCovering.N13.Lower.Forest.Block006
meta import DiskCovering.N13.Lower.Forest.Block007
meta import DiskCovering.N13.Lower.Forest.Block008
meta import DiskCovering.N13.Lower.Forest.Block009
meta import DiskCovering.N13.Lower.Forest.Block010
meta import DiskCovering.N13.Lower.Forest.Block011
meta import DiskCovering.N13.Lower.Forest.Block012
meta import DiskCovering.N13.Lower.Forest.Block013
meta import DiskCovering.N13.Lower.Forest.Block014
meta import DiskCovering.N13.Lower.Forest.Block015
meta import DiskCovering.N13.Lower.Forest.Block016
meta import DiskCovering.N13.Lower.Forest.Block017
meta import DiskCovering.N13.Lower.Forest.Block018
meta import DiskCovering.N13.Lower.Forest.Block019
meta import DiskCovering.N13.Lower.Forest.Block020
meta import DiskCovering.N13.Lower.Forest.Block021
meta import DiskCovering.N13.Lower.Forest.Block022
meta import DiskCovering.N13.Lower.Forest.Block023
meta import DiskCovering.N13.Lower.Forest.Block024
meta import DiskCovering.N13.Lower.Forest.Block025
meta import DiskCovering.N13.Lower.Forest.Block026
meta import DiskCovering.N13.Lower.Forest.Block027
meta import DiskCovering.N13.Lower.Forest.Block028
meta import DiskCovering.N13.Lower.Forest.Block029
meta import DiskCovering.N13.Lower.Forest.Block030
meta import DiskCovering.N13.Lower.Forest.Block031
meta import DiskCovering.N13.Lower.Forest.Block032
meta import DiskCovering.N13.Lower.Forest.Block033
meta import DiskCovering.N13.Lower.Forest.Block034
meta import DiskCovering.N13.Lower.Forest.Block035
meta import DiskCovering.N13.Lower.Forest.Block036
meta import DiskCovering.N13.Lower.Forest.Block037
meta import DiskCovering.N13.Lower.Forest.Block038
meta import DiskCovering.N13.Lower.Forest.Block039
meta import DiskCovering.N13.Lower.Forest.Catalog
meta import DiskCovering.N13.Lower.Forest.Checker
meta import DiskCovering.N13.Lower.Forest.Domain
meta import DiskCovering.N13.Lower.Forest.DualExclusion
meta import DiskCovering.N13.Lower.Forest.ForceBounds
meta import DiskCovering.N13.Lower.Forest.Join
meta import DiskCovering.N13.Lower.Forest.LocalAnchor
meta import DiskCovering.N13.Lower.Forest.LocalExclusion
meta import DiskCovering.N13.Lower.Forest.TreeData
meta import DiskCovering.N13.Root.Accepted
meta import DiskCovering.N13.Root.AnchorData
meta import DiskCovering.N13.Root.AnchorMatrix
meta import DiskCovering.N13.Root.AnchorPositive
meta import DiskCovering.N13.Root.Checker
meta import DiskCovering.N13.Root.Equations
meta import DiskCovering.N13.Root.Existence
meta import DiskCovering.N13.Root.Input
meta import DiskCovering.N13.Root.InverseBlock000
meta import DiskCovering.N13.Root.InverseBlock001
meta import DiskCovering.N13.Root.InverseBlock002
meta import DiskCovering.N13.Root.LocalEnergy
meta import DiskCovering.N13.Root.LocalGeometry
meta import DiskCovering.N13.Root.LocalRigidity
meta import DiskCovering.N13.Root.Polynomial
meta import DiskCovering.N13.Root.RadiusBounds
meta import DiskCovering.N13.Root.Stationarity

@[expose] public section

namespace DiskCovering.N13.Lower.Forest

open DiskCovering.CompactData

def decodedTreeKeys : Option (List LeafKey) :=
  match parse treeCode (readList readTree) with
  | none => none
  | some ts =>
    if (ts.map Tree.residual).mergeSort (· ≤ ·) == List.range 1761 &&
        (ts.map fun t => t.nodes.size).sum == 4739 && ts.all candidateShape then gather Tree.expected ts else none

def decodedLeafKeys : Option (List LeafKey) := gather blockKeys blocks

def checkLink : Bool :=
  match decodedTreeKeys, decodedLeafKeys with
  | some expected, some actual => decide (expected.length = 3250 ∧ expected = actual)
  | _, _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem link_checked : checkLink = true := by native_decide

theorem domain_leaf_keys_agree :
    ∃ keys, decodedTreeKeys = some keys ∧ decodedLeafKeys = some keys ∧ keys.length = 3250 := by
  have h := link_checked
  unfold checkLink at h
  cases hx : decodedTreeKeys with
  | none => simp [hx] at h
  | some expected =>
    cases hy : decodedLeafKeys with
    | none => simp [hx, hy] at h
    | some actual =>
      simp only [hx, hy, decide_eq_true_eq] at h
      exact ⟨expected, rfl, by rw [h.2], h.1⟩

theorem actual_tree_selects_checked_leaf {ts : List Tree} {t : Tree}
    (ht : parse treeCode (readList readTree) = some ts) (hm : t ∈ ts)
    {x : Nat → ℝ} (hx : t.Feasible x) :
    ∃ l, checkLeaf l = true ∧ l.checkRootRanges = true ∧
      l.key.Belongs t.residual t.boundary t.rods ∧ l.key.Covers x := by
  obtain ⟨ks,hk,hl,_⟩ := domain_leaf_keys_agree
  simp only [decodedTreeKeys,ht] at hk
  split at hk
  · exact select_leaf hk hl each_block_checked hm hx
  · cases hk

/-- Every noncandidate member of the archived topology collection excludes
the whole closed angular domain at U, with the listed graph's actual rods. -/
theorem noncandidate_no_realization {ts : List Tree} {t : Tree}
    (ht : parse treeCode (readList readTree) = some ts) (hm : t ∈ ts)
    (hn : t.residual ≠ 1138) {x : Nat → ℝ} (hx : t.Feasible x)
    (z : Nat → Point) (hz : z 0 = (1,0))
    (hr : ∀ e ∈ t.rods, length (vsub (z e.1) (z e.2)) ≤ upperRadius)
    (ha : ∀ j, j+1 < t.boundary →
      z (j+1) = (Real.cos (2*Real.pi*x (j+1)/160000), Real.sin (2*Real.pi*x (j+1)/160000))) :
    False := by
  obtain ⟨l,hc,_,hcase,hcov⟩ := actual_tree_selects_checked_leaf ht hm hx
  cases l with
  | dual id i cs rs => exact selected_dual_impossible z hc hcase hcov hz hr ha
  | localLeaf id i rs =>
    simp only [checkLeaf,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact hn (hcase.1.symm.trans hc.1.1.1)

theorem tree_shape_checked {ts : List Tree} {t : Tree}
    (ht : parse treeCode (readList readTree) = some ts) (hm : t ∈ ts) : candidateShape t = true := by
  obtain ⟨ks,hk,_,_⟩ := domain_leaf_keys_agree
  simp only [decodedTreeKeys,ht] at hk
  split at hk
  next h => exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 t hm
  next => cases hk

theorem residual_no_strict_realization {ts : List Tree} {t : Tree}
    (ht : parse treeCode (readList readTree) = some ts) (hm : t ∈ ts)
    {x : Nat → ℝ} (hx : t.Feasible x) (z : Nat → Point) (hz : z 0 = (1,0))
    (hr : ∀ e ∈ t.rods, length (vsub (z e.1) (z e.2)) < radius)
    (ha : ∀ j, j+1 < t.boundary → z (j+1) = direction (x (j+1))) : False := by
  obtain ⟨l,hc,hroot,hcase,hcov⟩ := actual_tree_selects_checked_leaf ht hm hx
  cases l with
  | dual id i cs rs =>
    have hUpper : radius ≤ upperRadius := radius_bounds.2.trans (by norm_num [upperRadius])
    exact selected_dual_impossible z hc hcase hcov hz (fun e he => (hr e he).le.trans hUpper) ha
  | localLeaf id i rs =>
    exact selected_local_impossible z hc hroot hcase hcov (tree_shape_checked ht hm) hz hr ha

end DiskCovering.N13.Lower.Forest
