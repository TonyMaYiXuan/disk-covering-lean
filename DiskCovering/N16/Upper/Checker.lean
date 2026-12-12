module

public import DiskCovering.Exact.Certificate.FiniteChecks
public import DiskCovering.N16.Upper.MeshCover

@[expose] public section

/-! The executable upper-cover interface for the fixed N=16 root.
The 50 formulas below are both the code that runs and the hypotheses whose
geometric meaning is proved here. No certificate can replace the radius,
centers, mesh or formula list.
-/
namespace DiskCovering.N16.Upper.Checker
open Root (ImportRegular exactRoot)
open Geometry.Basic (cross vsmul vsub)
open Geometry.Rod (orient)

open DiskCovering.N16.Root
open Exact.Interval Exact.Certificate.FiniteChecks Geometry.Rod.MeshCertificate
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

abbrev E := Expr 18
abbrev EP := E × E
def atom (i : Fin 18) : E := .input i

/-- Already kernel-proved enclosures at the unique original root. -/
def bounds : Fin 18 → Bounds :=
  fun i => (#v[Root.Circuit.b1,Root.Circuit.b8,Root.Circuit.b11,Root.Circuit.b15,Root.Circuit.b26,Root.Circuit.b38,Root.Circuit.b29,Root.Circuit.b49,Root.Circuit.b53,Root.Circuit.b57,Root.Circuit.b61,Root.Circuit.b83,Root.Circuit.b87,Root.Circuit.b25,Root.Circuit.b37,Root.Circuit.b41,Root.Circuit.b44,Root.Circuit.b78] : Vector Bounds 18)[i]

noncomputable def values : Fin 18 → ℝ :=
  fun i => (#v[exactRoot.R,s exactRoot.t,h exactRoot.t,b exactRoot.t exactRoot.R,c exactRoot.t exactRoot.R,f exactRoot.t exactRoot.R,g exactRoot.t exactRoot.R,(W exactRoot.t exactRoot.R).1,(W exactRoot.t exactRoot.R).2,(V exactRoot.t exactRoot.R).1,(V exactRoot.t exactRoot.R).2,(Q exactRoot.t exactRoot.R).1,(Q exactRoot.t exactRoot.R).2,1-(exactRoot.R-s exactRoot.t-1)^2/4,1-(exactRoot.R-h exactRoot.t-2)^2/4,(b exactRoot.t exactRoot.R)^2+(c exactRoot.t exactRoot.R)^2,(f exactRoot.t exactRoot.R)^2+(g exactRoot.t exactRoot.R)^2,delta exactRoot.t exactRoot.R] : Vector ℝ 18)[i]

theorem inputs_contained (i : Fin 18) : Contains (bounds i) (values i) := by
  have hr : ∀ j : Fin 18, Contains (bounds j)
    ((fun k => (#v[Root.Circuit.n1 (exactRoot.t,exactRoot.R),Root.Circuit.n8 (exactRoot.t,exactRoot.R),Root.Circuit.n11 (exactRoot.t,exactRoot.R),Root.Circuit.n15 (exactRoot.t,exactRoot.R),Root.Circuit.n26 (exactRoot.t,exactRoot.R),Root.Circuit.n38 (exactRoot.t,exactRoot.R),Root.Circuit.n29 (exactRoot.t,exactRoot.R),Root.Circuit.n49 (exactRoot.t,exactRoot.R),Root.Circuit.n53 (exactRoot.t,exactRoot.R),Root.Circuit.n57 (exactRoot.t,exactRoot.R),Root.Circuit.n61 (exactRoot.t,exactRoot.R),Root.Circuit.n83 (exactRoot.t,exactRoot.R),Root.Circuit.n87 (exactRoot.t,exactRoot.R),Root.Circuit.n25 (exactRoot.t,exactRoot.R),Root.Circuit.n37 (exactRoot.t,exactRoot.R),Root.Circuit.n41 (exactRoot.t,exactRoot.R),Root.Circuit.n44 (exactRoot.t,exactRoot.R),Root.Circuit.n78 (exactRoot.t,exactRoot.R)] : Vector ℝ 18)[k]) j) := by
    intro j
    fin_cases j
    · exact Root.Ranges.Circuit.range1 (exactRoot.t,exactRoot.R) exactRoot.inBox
    · exact Root.Ranges.Circuit.range8 (exactRoot.t,exactRoot.R) exactRoot.inBox
    · exact Root.Ranges.Circuit.range11 (exactRoot.t,exactRoot.R) exactRoot.inBox
    · exact Root.Ranges.Circuit.range15 (exactRoot.t,exactRoot.R) exactRoot.inBox
    · exact Root.Ranges.Circuit.range26 (exactRoot.t,exactRoot.R) exactRoot.inBox
    · exact Root.Ranges.Circuit.range38 (exactRoot.t,exactRoot.R) exactRoot.inBox
    · exact Root.Ranges.Circuit.range29 (exactRoot.t,exactRoot.R) exactRoot.inBox
    · exact Root.Ranges.Circuit.range49 (exactRoot.t,exactRoot.R) exactRoot.inBox
    · exact Root.Ranges.Circuit.range53 (exactRoot.t,exactRoot.R) exactRoot.inBox
    · exact Root.Ranges.Circuit.range57 (exactRoot.t,exactRoot.R) exactRoot.inBox
    · exact Root.Ranges.Circuit.range61 (exactRoot.t,exactRoot.R) exactRoot.inBox
    · exact Root.Ranges.Circuit.range83 (exactRoot.t,exactRoot.R) exactRoot.inBox
    · exact Root.Ranges.Circuit.range87 (exactRoot.t,exactRoot.R) exactRoot.inBox
    · exact Root.Ranges.Circuit.range25 (exactRoot.t,exactRoot.R) exactRoot.inBox
    · exact Root.Ranges.Circuit.range37 (exactRoot.t,exactRoot.R) exactRoot.inBox
    · exact Root.Ranges.Circuit.range41 (exactRoot.t,exactRoot.R) exactRoot.inBox
    · exact Root.Ranges.Circuit.range44 (exactRoot.t,exactRoot.R) exactRoot.inBox
    · exact Root.Ranges.Circuit.range78 (exactRoot.t,exactRoot.R) exactRoot.inBox
  simpa [values,bounds,Root.Circuit.n0,Root.Circuit.n1,Root.Circuit.n2,Root.Circuit.n3,Root.Circuit.n4,Root.Circuit.n5,Root.Circuit.n6,Root.Circuit.n7,Root.Circuit.n8,Root.Circuit.n9,Root.Circuit.n10,Root.Circuit.n11,Root.Circuit.n12,Root.Circuit.n13,Root.Circuit.n14,Root.Circuit.n15,Root.Circuit.n16,Root.Circuit.n17,Root.Circuit.n18,Root.Circuit.n19,Root.Circuit.n20,Root.Circuit.n21,Root.Circuit.n22,Root.Circuit.n23,Root.Circuit.n24,Root.Circuit.n25,Root.Circuit.n26,Root.Circuit.n27,Root.Circuit.n28,Root.Circuit.n29,Root.Circuit.n30,Root.Circuit.n31,Root.Circuit.n32,Root.Circuit.n33,Root.Circuit.n34,Root.Circuit.n35,Root.Circuit.n36,Root.Circuit.n37,Root.Circuit.n38,Root.Circuit.n39,Root.Circuit.n40,Root.Circuit.n41,Root.Circuit.n42,Root.Circuit.n43,Root.Circuit.n44,Root.Circuit.n45,Root.Circuit.n46,Root.Circuit.n47,Root.Circuit.n48,Root.Circuit.n49,Root.Circuit.n50,Root.Circuit.n51,Root.Circuit.n52,Root.Circuit.n53,Root.Circuit.n54,Root.Circuit.n55,Root.Circuit.n56,Root.Circuit.n57,Root.Circuit.n58,Root.Circuit.n59,Root.Circuit.n60,Root.Circuit.n61,Root.Circuit.n62,Root.Circuit.n63,Root.Circuit.n64,Root.Circuit.n65,Root.Circuit.n66,Root.Circuit.n67,Root.Circuit.n68,Root.Circuit.n69,Root.Circuit.n70,Root.Circuit.n71,Root.Circuit.n72,Root.Circuit.n73,Root.Circuit.n74,Root.Circuit.n75,Root.Circuit.n76,Root.Circuit.n77,Root.Circuit.n78,Root.Circuit.n79,Root.Circuit.n80,Root.Circuit.n81,Root.Circuit.n82,Root.Circuit.n83,Root.Circuit.n84,Root.Circuit.n85,Root.Circuit.n86,Root.Circuit.n87,s,h,b,c,f,g,W,V,Q,delta,pow_two,sub_eq_add_neg,div_eq_mul_inv] using hr i

def radiusExpr : E := 1 / atom 0
def rawVertex : Fin 11 → EP :=
  ![(0,0),(0,atom 2),(atom 1,1),(atom 1+1,0),
    (0,atom 2+2),(atom 3-1,atom 4),(atom 5,atom 6-1),
    (atom 0,0),(0,atom 0),(atom 7,atom 8),(atom 9,atom 10)]

def vertex (i : ℕ) : EP :=
  if i = 7 then (1,0) else if i = 8 then (0,1) else
    if hi : i < 11 then
      (radiusExpr*(rawVertex ⟨i,hi⟩).1,radiusExpr*(rawVertex ⟨i,hi⟩).2)
    else (0,0)

noncomputable def evalPoint (p : EP) : Point := (p.1.eval values,p.2.eval values)

@[simp] theorem eval_atom (i : Fin 18) : (atom i).eval values = values i := rfl
@[simp] theorem eval_radius : radiusExpr.eval values = radius := by
  simp [radiusExpr,atom,Exact.Certificate.FiniteChecks.Expr.eval,values,radius, Root.radius,ExactRoot.radius]

@[simp] theorem eval_vertex (i : ℕ) : evalPoint (vertex i) = vertices i := by
  by_cases hi : i < 11
  · interval_cases i <;>
      simp [vertex,rawVertex,evalPoint,atom,Exact.Certificate.FiniteChecks.Expr.eval,radiusExpr,values,vertices,rawVertices,vsmul,
        pointO,pointZ,pointP,pointT,pointS,pointU,pointL,pointW,pointV,pointA,pointE,
        radius, Root.radius,ExactRoot.radius,exactRoot.R_positive.ne']
  · have h7 : i ≠ 7 := by omega
    have h8 : i ≠ 8 := by omega
    simp [vertex,hi,h7,h8,evalPoint,vertices]

def crossExpr (a b : EP) : E := a.1*b.2-a.2*b.1
def orientExpr (a b c : EP) : E :=
  crossExpr (b.1-a.1,b.2-a.2) (c.1-a.1,c.2-a.2)
def sqDistExpr (a b : EP) : E :=
  (a.1-b.1)*(a.1-b.1)+(a.2-b.2)*(a.2-b.2)

@[simp] theorem eval_cross (a b : EP) :
    (crossExpr a b).eval values = cross (evalPoint a) (evalPoint b) := by
  simp [crossExpr,cross,evalPoint]
@[simp] theorem eval_orient (a b c : EP) :
    (orientExpr a b c).eval values = orient (evalPoint a) (evalPoint b) (evalPoint c) := by
  simp [orientExpr,crossExpr,orient,cross,vsub,evalPoint]
@[simp] theorem eval_sqDist (a b : EP) :
    (sqDistExpr a b).eval values = sqDist (evalPoint a) (evalPoint b) := by
  simp [sqDistExpr,sqDist,evalPoint,pow_two]

def triangle (r : Relation) (a b c : ℕ) : Formula 18 :=
  ⟨r,orientExpr (vertex a) (vertex b) (vertex c)⟩

def stepFormulas : Step → List (Formula 18)
  | .insert a b c u =>
      [triangle .positive a b c,triangle .positive a b u,
       triangle .positive b c u,triangle .positive c a u]
  | .flip a b c d =>
      [triangle .positive a b c,triangle .positive a c d,
       triangle .positive a b d,triangle .positive b c d]
  | .edge a b c u | .merge a b c u =>
      [triangle .positive a b c,triangle .positive a u c,
       triangle .positive u b c,triangle .zero a b u]

def regularFormulas : List (Formula 18) :=
  [⟨.nonnegative,atom 13⟩,⟨.nonnegative,atom 14⟩,
   ⟨.nonzero,atom 15⟩,⟨.nonzero,atom 16⟩,⟨.nonzero,atom 17⟩]

def fanFormula (i : Fin 3) : Formula 18 :=
  ⟨.positive,crossExpr (vertex (Input.quarterAnchors ⟨i.val,by omega⟩))
    (vertex (Input.quarterAnchors ⟨i.val+1,by omega⟩))⟩

def slackFormula (k : Fin 2) : Formula 18 :=
  ⟨.nonnegative,radiusExpr*radiusExpr -
    sqDistExpr (vertex (Input.slackVertices k))
      (radiusExpr*atom 11,radiusExpr*atom 12)⟩

/-- One fixed finite formula list. Its order and completeness are defined here,
not supplied by an input file or inferred from a successful run. -/
def formulas : List (Formula 18) :=
  regularFormulas ++ Input.steps.flatMap stepFormulas ++
    List.ofFn fanFormula ++ List.ofFn slackFormula

def check : Bool := formulas.all (fun f => f.check bounds)

private theorem holds_of_check (hc : check = true) {f : Formula 18}
    (hf : f ∈ formulas) : f.Holds values :=
  f.check_sound bounds values inputs_contained ((List.all_eq_true.mp hc) f hf)

theorem exact_facts_of_check (hc : check = true) : ExactUpperFacts := by
  have hr : ∀ f ∈ regularFormulas, f.Holds values := by
    intro f hf
    exact holds_of_check hc (by simp [formulas,hf])
  have hregular : ImportRegular exactRoot := by
    simp [regularFormulas,Exact.Certificate.FiniteChecks.Formula.Holds,Exact.Certificate.FiniteChecks.Relation.Holds,values,-sub_nonneg] at hr
    exact ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2⟩
  refine ⟨hregular,?_,?_,?_⟩
  · intro step hs
    have ht : ∀ f ∈ stepFormulas step, f.Holds values := by
      intro f hf
      exact holds_of_check hc (by
        simp only [formulas,List.mem_append,List.mem_flatMap]
        aesop)
    cases step <;> simpa [stepFormulas,triangle,Exact.Certificate.FiniteChecks.Formula.Holds,Exact.Certificate.FiniteChecks.Relation.Holds,Geometry.Rod.MeshCertificate.Step.Valid] using ht
  · intro i
    have hf := holds_of_check hc (f := fanFormula i) (by
      have hm : fanFormula i ∈ List.ofFn fanFormula := List.mem_ofFn.mpr ⟨i,rfl⟩
      simp only [formulas,List.mem_append]
      aesop)
    simpa [fanFormula,Exact.Certificate.FiniteChecks.Formula.Holds,Exact.Certificate.FiniteChecks.Relation.Holds,anchors] using hf
  · intro k
    have hf := holds_of_check hc (f := slackFormula k) (by
      have hm : slackFormula k ∈ List.ofFn slackFormula := List.mem_ofFn.mpr ⟨k,rfl⟩
      simp only [formulas,List.mem_append]
      aesop)
    have hq : evalPoint (radiusExpr*atom 11,radiusExpr*atom 12) = centers 8 := by
      simp [evalPoint,atom,Exact.Certificate.FiniteChecks.Expr.eval,radiusExpr,values,centers,rawCenters,vsmul,radius, Root.radius,ExactRoot.radius]
    simpa [slackFormula,Exact.Certificate.FiniteChecks.Formula.Holds,Exact.Certificate.FiniteChecks.Relation.Holds,hq,pow_two,sub_nonneg] using hf

end DiskCovering.N16.Upper.Checker

namespace DiskCovering.N16.Upper

/-- An accepted check gives coverage for the original exact-root centers. -/
theorem check_sound (h : Checker.check = true) : covers 16 centers radius :=
  centers_cover_of_exact_facts (Checker.exact_facts_of_check h)

end DiskCovering.N16.Upper

