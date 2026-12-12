module

public import DiskCovering.N17.Upper.MeshCover
meta import DiskCovering.N17.Upper.MeshCover
public import DiskCovering.Exact.Certificate.FiniteChecks
meta import DiskCovering.Exact.Certificate.FiniteChecks

@[expose] public section

namespace DiskCovering.N17.Upper.Checker
open Geometry.Basic (cross sqNorm vsub)
open Geometry.Rod (orient)

open Exact.Interval Exact.Certificate.FiniteChecks Geometry.Rod.MeshCertificate
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev E := Expr 157
abbrev EP := E × E

def atom (i : Fin 157) : E := .input i

def bounds (i : Fin 157) : Bounds :=
  ⟨Root.OriginalData.center i-Root.OriginalData.boxRadius,
    Root.OriginalData.center i+Root.OriginalData.boxRadius⟩

theorem inputs_contained (x : Fin 157 → ℝ) (hx : Root.OriginalData.Box x) (i : Fin 157) :
    Contains (bounds i) (x i) := by
  have h := abs_le.mp (hx i)
  constructor <;> dsimp [bounds] <;> push_cast <;> linarith [h.1,h.2]

def nodeExpr (i : Fin 42) : EP :=
  if h : i.val = 0 then (1,0) else
    (atom ⟨2*(i.val-1),by omega⟩,atom ⟨2*(i.val-1)+1,by omega⟩)

def vertexExpr (i : ℕ) : EP :=
  if hi : i < 29 then nodeExpr ⟨i,by omega⟩ else (0,0)

def witnessExpr (f : Fin 20) : EP :=
  match Input.witnessNode f with
  | some w => nodeExpr w
  | none => (.rational (Input.witnessConstant f).1,
      .rational (Input.witnessConstant f).2)

noncomputable def evalPoint (x : Fin 157 → ℝ) (p : EP) : Point :=
  (p.1.eval x,p.2.eval x)

@[simp] theorem eval_atom (x : Fin 157 → ℝ) (i : Fin 157) :
    (atom i).eval x = x i := rfl

@[simp] theorem eval_node (x : Fin 157 → ℝ) (i : Fin 42) :
    evalPoint x (nodeExpr i) = Root.OriginalData.node x i := by
  by_cases h : i.val = 0 <;>
    simp [nodeExpr, Root.OriginalData.node, h, evalPoint, atom]

@[simp] theorem eval_vertex (x : Fin 157 → ℝ) (i : ℕ) :
    evalPoint x (vertexExpr i) = vertex x i := by
  by_cases h : i < 29
  · simpa only [vertexExpr, vertex, dite_eq_left h] using eval_node x ⟨i, by omega⟩
  · simp [vertexExpr, vertex, h, evalPoint]

@[simp] theorem eval_witness (x : Fin 157 → ℝ) (f : Fin 20) :
    evalPoint x (witnessExpr f) = witness x f := by
  cases h : Input.witnessNode f with
  | none => simp [witnessExpr, witness, h, evalPoint]
  | some w => simpa only [witnessExpr, witness, h] using eval_node x w

def crossExpr (a b : EP) : E := a.1*b.2-a.2*b.1
def orientExpr (a b c : EP) : E :=
  crossExpr (b.1-a.1,b.2-a.2) (c.1-a.1,c.2-a.2)
def distanceExpr (a b : EP) : E :=
  (a.1-b.1)*(a.1-b.1)+(a.2-b.2)*(a.2-b.2)

@[simp] theorem eval_cross (x : Fin 157 → ℝ) (a b : EP) :
    (crossExpr a b).eval x = cross (evalPoint x a) (evalPoint x b) := by
  simp [crossExpr,cross,evalPoint]

@[simp] theorem eval_orient (x : Fin 157 → ℝ) (a b c : EP) :
    (orientExpr a b c).eval x = orient (evalPoint x a) (evalPoint x b)
      (evalPoint x c) := by
  simp [orientExpr,crossExpr,orient,cross,vsub,evalPoint]

@[simp] theorem eval_distance (x : Fin 157 → ℝ) (a b : EP) :
    (distanceExpr a b).eval x = sqDist (evalPoint x a) (evalPoint x b) := by
  simp [distanceExpr,sqDist,evalPoint,pow_two]

/-- Shared vertices give literal zero determinants, so interval dependency
does not turn an exact boundary identity into a failed sign check. -/
def triangleExpr (a b c : ℕ) : E :=
  if a=b ∨ b=c ∨ c=a then 0 else
    orientExpr (vertexExpr a) (vertexExpr b) (vertexExpr c)

@[simp] theorem eval_triangle (x : Fin 157 → ℝ) (a b c : ℕ) :
    (triangleExpr a b c).eval x = orient (vertex x a) (vertex x b) (vertex x c) := by
  by_cases hab : a=b
  · subst b
    simp [triangleExpr,orient,cross,vsub]
  by_cases hbc : b=c
  · subst c
    simp [triangleExpr]
  by_cases hca : c=a
  · subst c
    simp [triangleExpr]
  simp [triangleExpr,hab,hbc,hca]

def triangle (relation : Relation) (a b c : ℕ) : Formula 157 :=
  ⟨relation,triangleExpr a b c⟩

def stepFormulas : Step → List (Formula 157)
  | .insert a b c u =>
      [triangle .positive a b c,triangle .positive a b u,
       triangle .positive b c u,triangle .positive c a u]
  | .flip a b c d =>
      [triangle .positive a b c,triangle .positive a c d,
       triangle .positive a b d,triangle .positive b c d]
  | .edge a b c u | .merge a b c u =>
      [triangle .positive a b c,triangle .positive a u c,
       triangle .positive u b c,triangle .zero a b u]

def fanFormula (i : Fin 12) : Formula 157 :=
  ⟨.positive,crossExpr (vertexExpr i.val) (vertexExpr (Input.next i).val)⟩

def surroundFormulas : List (Formula 157) :=
  [⟨.positive,crossExpr (vertexExpr 0) (vertexExpr 4)⟩,
   ⟨.positive,crossExpr (vertexExpr 4) (vertexExpr 8)⟩,
   ⟨.positive,crossExpr (vertexExpr 8) (vertexExpr 0)⟩]

def sourceFormula (f : Fin 44) : Formula 157 :=
  triangle .positive (Input.sourceFace f).a (Input.sourceFace f).b (Input.sourceFace f).c

def parentFormula (k : Fin 46) (j l : Fin 3) : Formula 157 :=
  triangle .nonnegative ((Input.sourceFace (Input.parent k)).vertex j)
    ((Input.sourceFace (Input.parent k)).vertex (next3 j)) ((Input.finalFace k).vertex l)

def parentFormulas : List (Formula 157) :=
  (List.ofFn fun k : Fin 46 =>
    (List.ofFn fun j : Fin 3 => List.ofFn (parentFormula k j)).flatten).flatten

def slackFormula (f : Fin 20) (j : Fin 3) : Formula 157 :=
  ⟨.nonnegative,atom 82-distanceExpr (witnessExpr f)
    (vertexExpr (12+(Input.centerFace f j).val))⟩

def slackFormulas : List (Formula 157) :=
  (List.ofFn fun f : Fin 20 =>
    match Input.witnessNode f with
    | some _ => []
    | none => List.ofFn (slackFormula f)).flatten

def radiusFormula : Formula 157 := ⟨.positive,1-atom 82⟩

def formulas : List (Formula 157) :=
  Input.steps.flatMap stepFormulas ++ List.ofFn fanFormula ++ surroundFormulas ++
  List.ofFn sourceFormula ++ parentFormulas ++ slackFormulas ++ [radiusFormula]

def check : Bool := formulas.all (fun f => f.check bounds)

/-- Exact evaluation is performed by Lean, with no imported report bit. -/
theorem actual_check : check = true := by native_decide

theorem holds_of_check (x : Fin 157 → ℝ) (hx : Root.OriginalData.Box x)
    (hc : check = true) {f : Formula 157} (hf : f ∈ formulas) : f.Holds x :=
  f.check_sound bounds x (inputs_contained x hx) ((List.all_eq_true.mp hc) f hf)

theorem parentFormula_mem (k : Fin 46) (j l : Fin 3) :
    parentFormula k j l ∈ parentFormulas := by
  apply List.mem_flatten.mpr
  refine ⟨(List.ofFn fun j : Fin 3 => List.ofFn (parentFormula k j)).flatten,
    List.mem_ofFn.mpr ⟨k,rfl⟩, ?_⟩
  apply List.mem_flatten.mpr
  exact ⟨List.ofFn (parentFormula k j), List.mem_ofFn.mpr ⟨j,rfl⟩,
    List.mem_ofFn.mpr ⟨l,rfl⟩⟩

theorem slackFormula_mem (f : Fin 20) (j : Fin 3) (hf : Input.witnessNode f = none) :
    slackFormula f j ∈ slackFormulas := by
  apply List.mem_flatten.mpr
  refine ⟨List.ofFn (slackFormula f), ?_, List.mem_ofFn.mpr ⟨j,rfl⟩⟩
  apply List.mem_ofFn.mpr
  exact ⟨f,by rw [hf]⟩

theorem facts (x : Fin 157 → ℝ) (hx : Root.OriginalData.Box x)
    (hr : ℝ) (hr0 : 0 ≤ hr) (hrt : hr^2 = x 82)
    (hrods : ∀ e, sqDist (Root.OriginalData.node x (Root.OriginalData.edges e).1)
      (Root.OriginalData.node x (Root.OriginalData.edges e).2) = x 82)
    (hunit : ∀ i, sqNorm (Root.OriginalData.anchors x i) = 1) : Facts x hr := by
  have H {f : Formula 157} (hf : f ∈ formulas) : f.Holds x :=
    holds_of_check x hx actual_check hf
  refine ⟨hr0, ?_, ?_, hunit, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hh := H (f := radiusFormula) (by simp [formulas])
    simpa [radiusFormula,Exact.Certificate.FiniteChecks.Formula.Holds,Exact.Certificate.FiniteChecks.Relation.Holds,hrt,sub_pos] using hh
  · intro e
    rw [hrt]
    exact hrods e
  · intro s hs
    have hall : ∀ f ∈ stepFormulas s, f.Holds x := by
      intro f hf
      apply H
      simp only [formulas,List.mem_append,List.mem_flatMap]
      aesop
    cases s <;> simpa [stepFormulas,triangle,Exact.Certificate.FiniteChecks.Formula.Holds,Exact.Certificate.FiniteChecks.Relation.Holds,Geometry.Rod.MeshCertificate.Step.Valid] using hall
  · intro i
    have hh := H (f := fanFormula i) (by
      have hm : fanFormula i ∈ List.ofFn fanFormula := List.mem_ofFn.mpr ⟨i,rfl⟩
      simp only [formulas,List.mem_append]
      aesop)
    simpa [fanFormula,Exact.Certificate.FiniteChecks.Formula.Holds,Exact.Certificate.FiniteChecks.Relation.Holds] using hh
  · have hh : ∀ f ∈ surroundFormulas, f.Holds x := by
      intro f hf
      apply H
      simp only [formulas,List.mem_append]
      aesop
    have h0 : vertex x 0 = Root.OriginalData.anchors x 0 := vertex_anchor x 0
    have h4 : vertex x 4 = Root.OriginalData.anchors x 4 := vertex_anchor x 4
    have h8 : vertex x 8 = Root.OriginalData.anchors x 8 := vertex_anchor x 8
    simpa [surroundFormulas,Exact.Certificate.FiniteChecks.Formula.Holds,Exact.Certificate.FiniteChecks.Relation.Holds,h0,h4,h8] using hh
  · intro f
    have hh := H (f := sourceFormula f) (by
      have hm : sourceFormula f ∈ List.ofFn sourceFormula := List.mem_ofFn.mpr ⟨f,rfl⟩
      simp only [formulas,List.mem_append]
      aesop)
    simpa [sourceFormula,triangle,Exact.Certificate.FiniteChecks.Formula.Holds,Exact.Certificate.FiniteChecks.Relation.Holds] using hh
  · intro k j l
    have hh := H (f := parentFormula k j l) (by
      have hm := parentFormula_mem k j l
      simp only [formulas,List.mem_append]
      aesop)
    simpa [parentFormula,triangle,Exact.Certificate.FiniteChecks.Formula.Holds,Exact.Certificate.FiniteChecks.Relation.Holds] using hh
  · intro f j
    cases hn : Input.witnessNode f with
    | some w =>
        have hb := Input.active_edges f j
        rw [hn] at hb
        obtain ⟨e, he⟩ := hb
        have hh := hrods e
        rw [he] at hh
        simpa [witness,hn,Root.OriginalData.centers,Input.centerNode,hrt] using hh.le
    | none =>
        have hh := H (f := slackFormula f j) (by
          have hm := slackFormula_mem f j hn
          simp only [formulas,List.mem_append]
          aesop)
        simpa [slackFormula,Exact.Certificate.FiniteChecks.Formula.Holds,Exact.Certificate.FiniteChecks.Relation.Holds,sub_nonneg,hrt] using hh

end DiskCovering.N17.Upper.Checker

namespace DiskCovering.N17.Upper
open Geometry.Basic (sqNorm)

/-- Full closed-disk coverage for the actual original source system.
Only root-box membership, the actual 63 rod equalities and the 12 unit
anchor equalities remain to be supplied by the same-root recovery. -/
theorem source_cover (x : Fin 157 → ℝ) (hx : Root.OriginalData.Box x)
    (r : ℝ) (hr : 0 ≤ r) (hrt : r^2 = x 82)
    (hrods : ∀ e, sqDist (Root.OriginalData.node x (Root.OriginalData.edges e).1)
      (Root.OriginalData.node x (Root.OriginalData.edges e).2) = x 82)
    (hunit : ∀ i, sqNorm (Root.OriginalData.anchors x i) = 1) :
    covers 17 (Root.OriginalData.centers x) r :=
  source_cover_of_facts (Checker.facts x hx r hr hrt hrods hunit)

end DiskCovering.N17.Upper
