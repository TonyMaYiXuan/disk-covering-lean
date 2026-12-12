module

public import DiskCovering.N24.Upper.Bounds
public import DiskCovering.N24.Upper.MeshData
public import DiskCovering.N24.Configuration
public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.N24.Upper.Bounds
meta import DiskCovering.N24.Upper.MeshData
meta import DiskCovering.N24.Configuration
meta import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

namespace DiskCovering.N24.Upper
open Geometry.Rod (orient)
open Geometry.Basic (cross)
open Exact.Interval
open Geometry.Rod.MeshCertificate (Step)

def centerBox : Fin 24 → PointBounds := (
  _root_.Matrix.vecCons ((⟨(116013/25000000),(92811/20000000)⟩,⟨(-1/100000000),(1/50000000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(36848463/100000000),(18424233/50000000)⟩,⟨(-28257163/100000000),(-706429/2500000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(44999999/100000000),(22500001/50000000)⟩,⟨(-1/100000000),(1/50000000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(36848463/100000000),(18424233/50000000)⟩,⟨(706429/2500000),(28257163/100000000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(-15065413/50000000),(-30130823/100000000)⟩,⟨(-6734223/20000000),(-4208889/12500000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(-15065413/50000000),(-30130823/100000000)⟩,⟨(4208889/12500000),(6734223/20000000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(2489651/50000000),(995861/20000000)⟩,⟨(350401/800000),(684377/1562500)⟩)) <|
  _root_.Matrix.vecCons ((⟨(-10929977/25000000),(-8743981/20000000)⟩,⟨(-1/100000000),(1/50000000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(2489651/50000000),(995861/20000000)⟩,⟨(-684377/1562500),(-350401/800000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(-74769831/100000000),(-18692457/25000000)⟩,⟨(32671669/100000000),(4083959/12500000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(-74769831/100000000),(-18692457/25000000)⟩,⟨(-4083959/12500000),(-32671669/100000000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(41571103/50000000),(83142209/100000000)⟩,⟨(8909879/50000000),(17819761/100000000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(41571103/50000000),(83142209/100000000)⟩,⟨(-17819761/100000000),(-8909879/50000000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(20179409/50000000),(40358821/100000000)⟩,⟨(-36326833/50000000),(-72653663/100000000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(20179409/50000000),(40358821/100000000)⟩,⟨(72653663/100000000),(36326833/50000000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(-26069039/100000000),(-6517259/25000000)⟩,⟨(77298549/100000000),(9662319/12500000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(-60904817/100000000),(-30452407/50000000)⟩,⟨(66442879/100000000),(33221441/50000000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(-60904817/100000000),(-30452407/50000000)⟩,⟨(-33221441/50000000),(-66442879/100000000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(-26069039/100000000),(-6517259/25000000)⟩,⟨(-9662319/12500000),(-77298549/100000000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(-44406979/50000000),(-17762791/20000000)⟩,⟨(-1/100000000),(1/50000000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(69437793/100000000),(17359449/25000000)⟩,⟨(-52271703/100000000),(-522717/1000000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(3646089/50000000),(7292181/100000000)⟩,⟨(87717971/100000000),(43858987/50000000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(3646089/50000000),(7292181/100000000)⟩,⟨(-43858987/50000000),(-87717971/100000000)⟩)) <|
  _root_.Matrix.vecCons ((⟨(69437793/100000000),(17359449/25000000)⟩,⟨(522717/1000000),(52271703/100000000)⟩)) <|
  _root_.Matrix.vecEmpty)
def anchorBox : Fin 15 → PointBounds := ![(⟨(-41499/50000),(-16599/20000)⟩,⟨(-55783/100000),(-2789/5000)⟩), (⟨(-48367/100000),(-12091/25000)⟩,⟨(-87527/100000),(-21881/25000)⟩), (⟨(-7261/50000),(-14519/100000)⟩,⟨(-49471/50000),(-98939/100000)⟩), (⟨(30657/100000),(1533/5000)⟩,⟨(-47593/50000),(-95183/100000)⟩), (⟨(16153/25000),(12923/20000)⟩,⟨(-19081/25000),(-76321/100000)⟩), (⟨(18243/20000),(45609/50000)⟩,⟨(-8197/20000),(-20491/50000)⟩), (⟨(99999/100000),(50001/50000)⟩,⟨(-1/100000),(1/50000)⟩), (⟨(18243/20000),(45609/50000)⟩,⟨(20491/50000),(8197/20000)⟩), (⟨(16153/25000),(12923/20000)⟩,⟨(76321/100000),(19081/25000)⟩), (⟨(30657/100000),(1533/5000)⟩,⟨(95183/100000),(47593/50000)⟩), (⟨(-7261/50000),(-14519/100000)⟩,⟨(98939/100000),(49471/50000)⟩), (⟨(-48367/100000),(-12091/25000)⟩,⟨(21881/25000),(87527/100000)⟩), (⟨(-41499/50000),(-16599/20000)⟩,⟨(2789/5000),(55783/100000)⟩), (⟨(-48659/50000),(-19463/20000)⟩,⟨(719/3125),(23011/100000)⟩), (⟨(-48659/50000),(-19463/20000)⟩,⟨(-23011/100000),(-719/3125)⟩)]
def radiusBox : Bounds := ⟨(752161/12500000),(6017291/100000000)⟩
attribute [irreducible] centerBox anchorBox radiusBox

def coordinateBox (j : Fin 42) : Bounds :=
  ⟨Root.seed j - Root.boxRadius, Root.seed j + Root.boxRadius⟩

theorem coordinate_mem (j : Fin 42) : Contains (coordinateBox j) (Root.exactRoot j) := by
  simpa [Contains, coordinateBox] using Root.coordinate_bounds j

private def expressionBox : Root.Expr 42 → Bounds
  | .const q => pointBounds q
  | .var i => coordinateBox i
  | .add a b => addBounds (expressionBox a) (expressionBox b)
  | .neg a => negBounds (expressionBox a)
  | .mul a b => mulBounds (expressionBox a) (expressionBox b)

private theorem expression_mem (e : Root.Expr 42) :
    Contains (expressionBox e) (e.eval Root.exactRoot) := by
  induction e with
  | const q => exact pointBounds_contains q
  | var i => exact coordinate_mem i
  | add a b ha hb => exact addBounds_contains ha hb
  | neg a ha => exact negBounds_contains ha
  | mul a b ha hb => exact mulBounds_contains ha hb

private def CenterRow (i : Fin 24) : Prop :=
  CheckSubset (expressionBox (Root.centerExpr i).1) (centerBox i).1 ∧
  CheckSubset (expressionBox (Root.centerExpr i).2) (centerBox i).2

private instance (i : Fin 24) : Decidable (CenterRow i) := by
  unfold CenterRow
  infer_instance

private theorem center_rows : (Finset.univ : Finset (Fin 24)).checkAll (fun i => decide (CenterRow i)) = true := by
  native_decide

private theorem radius_subset : CheckSubset (coordinateBox 23) radiusBox := by
  native_decide

theorem radius_mem : Contains radiusBox (Root.exactRoot 23) :=
  Exact.Interval.subset radius_subset (coordinate_mem 23)

theorem center_mem (i : Fin 24) : (centerBox i).Holds (centers i) := by
  have h : CenterRow i :=
    of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp center_rows i (Finset.mem_univ _))
  obtain ⟨hx, hy⟩ := h
  exact ⟨Exact.Interval.subset hx (expression_mem (Root.centerExpr i).1),
         Exact.Interval.subset hy (expression_mem (Root.centerExpr i).2)⟩

noncomputable def anchor (i : Fin 15) : Point :=
  contactAnchor (centers (ownerCycle i)) (centers (ownerCycle (i+1))) (Root.exactRoot 23)

def rawAnchorBox (i : Fin 15) : PointBounds :=
  anchorB (centerBox (ownerCycle i)) (centerBox (ownerCycle (i+1))) radiusBox

private def AnchorRow (i : Fin 15) : Prop :=
  NonzeroB (denomB (centerBox (ownerCycle i)) (centerBox (ownerCycle (i+1)))) ∧
  CheckSubset (rawAnchorBox i).1 (anchorBox i).1 ∧
  CheckSubset (rawAnchorBox i).2 (anchorBox i).2 ∧
  0 < (detB (anchorBox i) (anchorBox (i+1))).lo

private instance (i : Fin 15) : Decidable (AnchorRow i) := by
  unfold AnchorRow
  infer_instance

private theorem anchor_rows :
    (Finset.univ : Finset (Fin 15)).checkAll (fun i => decide (AnchorRow i)) = true := by
  native_decide

private theorem anchor_row (i : Fin 15) : AnchorRow i :=
  of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp anchor_rows i (Finset.mem_univ _))

theorem denom_nonzeroB (i : Fin 15) :
    NonzeroB (denomB (centerBox (ownerCycle i)) (centerBox (ownerCycle (i+1)))) :=
  (anchor_row i).1

theorem anchor_mem (i : Fin 15) : (anchorBox i).Holds (anchor i) := by
  have h : (rawAnchorBox i).Holds (anchor i) :=
    anchorB_sound (center_mem _) (center_mem _) radius_mem (denom_nonzeroB i)
  exact ⟨Exact.Interval.subset (anchor_row i).2.1 h.1,
         Exact.Interval.subset (anchor_row i).2.2.1 h.2⟩

theorem anchor_cross_pos (i : Fin 15) : 0 < cross (anchor i) (anchor (i+1)) :=
  pos_sound (detB_sound (anchor_mem i) (anchor_mem (i+1))) (anchor_row i).2.2.2

noncomputable def meshVertex (j : ℕ) : Point :=
  if h : j < 24 then centers ⟨j,h⟩ else
  if h' : j < 39 then anchor ⟨j-24,by omega⟩ else (0,0)

def meshBox (j : ℕ) : PointBounds :=
  if h : j < 24 then centerBox ⟨j,h⟩ else
  if h' : j < 39 then anchorBox ⟨j-24,by omega⟩ else (pointBounds 0,pointBounds 0)

theorem mesh_mem (j : ℕ) : (meshBox j).Holds (meshVertex j) := by
  unfold meshBox meshVertex
  split_ifs with first second
  · exact center_mem _
  · exact anchor_mem _
  · exact ⟨by simpa using pointBounds_contains 0, by simpa using pointBounds_contains 0⟩

theorem orient_of_checked {a b c : ℕ} (h : facesPositive meshBox a b c) :
    0 < orient (meshVertex a) (meshVertex b) (meshVertex c) :=
  pos_sound (orientB_sound (mesh_mem _) (mesh_mem _) (mesh_mem _)) h

theorem steps_accepted : meshSteps.all (validStepB meshBox) = true := by
  native_decide

theorem all_steps_sound (s : Step) (hs : s ∈ meshSteps) : s.Valid meshVertex :=
  step_sound mesh_mem s ((List.all_eq_true.mp steps_accepted) s hs)

end DiskCovering.N24.Upper
