module

public import DiskCovering.N16.Lower.Candidate.Input
public import DiskCovering.N16.Lower.Candidate.Graph
public import DiskCovering.N16.Root.ConfigurationContacts
public import DiskCovering.N16.Root.Radius
public import DiskCovering.Geometry.Circle.CircleIntersection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

namespace DiskCovering.N16.Candidate

open DiskCovering.N16.Root
open scoped BigOperators
noncomputable section

abbrev Anchor := Fin 12
abbrev Angle := Fin 12 → ℝ

def anchorNode (i : Anchor) : Node := ⟨i.val,by omega⟩
def anchorSet : Finset Node := Finset.univ.filter (fun i => i.val < 12)
def rotateRight (p : Point) : Point := (p.2,-p.1)

def starCenter (i : Fin 16) : Point :=
  rotateRight (normalizedCenters exactRoot (Candidate.Input.centerOrder i))

/-- Same contact points as the imported construction, rotated and reflected.
The correspondence to the outer-intersection formulas is a named open goal. -/
def starAnchor : Anchor → Point :=
  let v := vsmul radius (pointV exactRoot)
  let w := vsmul radius (pointW exactRoot)
  ![(1,0),(v.2,v.1),(w.2,w.1),(0,1),(-w.2,w.1),(-v.2,v.1),
    (-1,0),(-v.2,-v.1),(-w.2,-w.1),(0,-1),(w.2,-w.1),(v.2,-v.1)]

def starWitness : Fin 10 → Point :=
  let j := radius*(h exactRoot.t+2)
  let k := radius*(s exactRoot.t+1)
  let a := radius*s exactRoot.t
  let b := radius*h exactRoot.t
  ![(j,0),(radius,a),(0,k),(-radius,a),(-j,0),
    (-radius,-a),(0,-k),(radius,-a),(b,0),(-b,0)]

def star (i : Node) : Point :=
  if ha : i.val < 12 then starAnchor ⟨i.val,ha⟩ else
  if hc : i.val < 28 then starCenter ⟨i.val-12,by omega⟩ else
  starWitness ⟨i.val-28,by omega⟩

def circlePoint (θ : Angle) (i : Anchor) : Point :=
  (Real.cos (θ i),Real.sin (θ i))

def extendedAngle (θ : Angle) (i : ℕ) : ℝ :=
  if hb : i < 12 then θ ⟨i,by omega⟩ else 2*Real.pi

def gap (θ : Angle) (i : Anchor) : ℝ :=
  extendedAngle θ (i.val+1)-extendedAngle θ i.val

/-- Closed necessary angle domain; zero gaps are allowed after padding. -/
def OrderedDomain (θ : Angle) : Prop :=
  θ 0 = 0 ∧ ∀ i, 0 ≤ gap θ i ∧ gap θ i ≤ (Candidate.Input.cap : ℝ)

/-- Larger convex domain. Its simplex vertices may have negative gaps. -/
def OuterDomain (θ : Angle) : Prop :=
  θ 0 = 0 ∧ ∀ i, gap θ i ≤ (Candidate.Input.cap : ℝ)

def simplexSurplus : ℝ := 12*(Candidate.Input.cap : ℝ)-2*Real.pi
def simplexCoordinate (θ : Angle) (i : Anchor) : ℝ :=
  ((Candidate.Input.cap : ℝ)-gap θ i)/simplexSurplus
def InSimplex (x : Anchor → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

def starAngles : Angle :=
  let v := pointV exactRoot
  let w := pointW exactRoot
  let av := Real.arctan (v.1/v.2)
  let aw := Real.arctan (w.1/w.2)
  ![0,av,aw,Real.pi/2,Real.pi-aw,Real.pi-av,Real.pi,
    Real.pi+av,Real.pi+aw,3*Real.pi/2,2*Real.pi-aw,2*Real.pi-av]

def CoreRods (z : Node → Point) (ρ : ℝ) : Prop :=
  ∀ e : Edge, length (vsub (z (Candidate.Input.edges e).1) (z (Candidate.Input.edges e).2)) ≤ ρ
def FullRods (z : Fin 46 → Point) (ρ : ℝ) : Prop :=
  ∀ e : Fin 78, length (vsub (z (Candidate.Input.fullEdges e).1)
    (z (Candidate.Input.fullEdges e).2)) ≤ ρ
def Restriction (z : Fin 46 → Point) : Node → Point := fun i => z (Candidate.Input.nodeMap i)
def AnchorAgreement (z : Node → Point) (θ : Angle) : Prop :=
  ∀ i, z (anchorNode i) = circlePoint θ i

theorem mem_anchorSet_iff (v : Node) :
    v ∈ anchorSet ↔ v.val < 12 := by
  simp [anchorSet]

theorem anchorAgreement_on_set {z : Node → Point} {θ : Angle}
    (h : AnchorAgreement z θ) :
    ∀ v, v ∈ anchorSet →
      ∃ i : Anchor, v = anchorNode i ∧ z v = circlePoint θ i := by
  intro v hv
  have hlt : v.val < 12 := (mem_anchorSet_iff v).mp hv
  refine ⟨⟨v.val,hlt⟩, ?_, ?_⟩
  · simp [anchorNode]
  · simpa [anchorNode] using h ⟨v.val,hlt⟩

theorem anchor_models_agree_on_set {a z : Node → Point} {θ : Angle}
    (ha : ∀ i : Anchor, a (anchorNode i) = circlePoint θ i)
    (hz : AnchorAgreement z θ) :
    ∀ v, v ∈ anchorSet → a v = z v := by
  intro v hv
  obtain ⟨i, hvi, _⟩ := anchorAgreement_on_set hz v hv
  rw [hvi, ha i, hz i]

theorem ordered_in_outer {θ : Angle} (hθ : OrderedDomain θ) : OuterDomain θ :=
  ⟨hθ.1, fun i => (hθ.2 i).2⟩

theorem gap_sum (θ : Angle) (hzero : θ 0 = 0) :
    ∑ i : Anchor, gap θ i = 2 * Real.pi := by
  let f : ℕ → ℝ := fun i => extendedAngle θ (i+1)-extendedAngle θ i
  have hconvert : (∑ i : Anchor, gap θ i) =
      ∑ i ∈ Finset.range 12, f i := by
    simpa [f, gap] using (Fin.sum_univ_eq_sum_range f 12)
  rw [hconvert, Finset.sum_range_sub]
  simp [extendedAngle, hzero]

theorem outer_to_simplex {θ : Angle}
    (hsurplus : 0 < simplexSurplus) (hθ : OuterDomain θ) :
    InSimplex (simplexCoordinate θ) := by
  constructor
  · intro i
    unfold simplexCoordinate
    exact div_nonneg (sub_nonneg.mpr (hθ.2 i)) (le_of_lt hsurplus)
  · unfold simplexCoordinate simplexSurplus
    rw [← Finset.sum_div]
    have hsum := gap_sum θ hθ.1
    have hden : 12 * (Candidate.Input.cap : ℝ) - 2 * Real.pi ≠ 0 :=
      ne_of_gt hsurplus
    have hnum : ∑ i : Anchor, ((Candidate.Input.cap : ℝ) - gap θ i) =
        12 * (Candidate.Input.cap : ℝ) - 2 * Real.pi := by
      rw [Finset.sum_sub_distrib, hsum]
      norm_num
    rw [hnum]
    exact div_self hden

/-- Actual graph restriction, not an assumption about independent copies of centers. -/
theorem core_rods_of_full {z : Fin 46 → Point} {ρ : ℝ} (h : FullRods z ρ) :
    CoreRods (Restriction z) ρ := by
  intro e
  have hp := Candidate.Input.core_edge_binding e
  have hs := congrArg Prod.fst hp
  have ht := congrArg Prod.snd hp
  change Candidate.Input.nodeMap (Candidate.Input.edges e).1 =
    (Candidate.Input.fullEdges (Candidate.Input.edgeMap e)).1 at hs
  change Candidate.Input.nodeMap (Candidate.Input.edges e).2 =
    (Candidate.Input.fullEdges (Candidate.Input.edgeMap e)).2 at ht
  change length (vsub (z (Candidate.Input.nodeMap (Candidate.Input.edges e).1))
    (z (Candidate.Input.nodeMap (Candidate.Input.edges e).2))) ≤ ρ
  rw [hs,ht]
  exact h (Candidate.Input.edgeMap e)

theorem restricted_anchors {z : Fin 46 → Point} {θ : Angle}
    (h : ∀ i : Anchor, z ⟨i.val,by omega⟩ = circlePoint θ i) :
    AnchorAgreement (Restriction z) θ := by
  intro i
  simpa only [Restriction,anchorNode,Candidate.Input.anchor_node_binding] using h i

theorem rotateRight_sqDist (p q : Point) :
    sqDist (rotateRight p) (rotateRight q) = sqDist p q := by
  dsimp [rotateRight,sqDist]
  ring

theorem rotateRight_sqNorm (p : Point) :
    sqNorm (rotateRight p) = sqNorm p := by
  dsimp [rotateRight, sqNorm]
  ring

theorem rotateRight_vsmul (a : ℝ) (p : Point) :
    rotateRight (vsmul a p) = vsmul a (rotateRight p) := by
  ext <;> dsimp [rotateRight, vsmul]
  ring

theorem starAnchor_sqNorm (h : ImportRegular exactRoot) (i : Anchor) :
    sqNorm (starAnchor i) = 1 := by
  have hw := (import_outer_circles exactRoot h).1
  have hv := (import_outer_circles exactRoot h).2
  have hr : radius * exactRoot.R = 1 := by
    simpa only [radius] using exactRoot.radius_mul_R
  have hr2 : radius^2 * exactRoot.R^2 = 1 := by
    rw [← mul_pow, hr]
    norm_num
  fin_cases i <;>
    simp [starAnchor, sqNorm, vsmul] <;>
    simp [sqNorm] at hw hv ⊢ <;>
    nlinarith [hr2, hw, hv]

theorem star_edge_zero_contact (h : ImportRegular exactRoot) :
    sqDist (star (Candidate.Input.edges 0).1)
      (star (Candidate.Input.edges 0).2) = radius^2 := by
  have hc := (import_C_contacts exactRoot h).2.2.2
  have hr : radius * exactRoot.R = 1 := by
    simpa only [radius] using exactRoot.radius_mul_R
  have ha : star (Candidate.Input.edges 0).1 =
      vsmul radius (rotateRight (pointE exactRoot)) := by
    simp [star, Candidate.Input.edges, starAnchor, pointE, vsmul,
      rotateRight, hr]
  have hb : star (Candidate.Input.edges 0).2 =
      vsmul radius (rotateRight (outerC exactRoot)) := by
    simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder,
      normalizedCenters, rawCenters, outerC, rotateRight, vsmul, radius]
  calc
    _ = sqDist (vsmul radius (rotateRight (pointE exactRoot)))
        (vsmul radius (rotateRight (outerC exactRoot))) := by rw [ha, hb]
    _ = radius^2 * sqDist (rotateRight (pointE exactRoot))
        (rotateRight (outerC exactRoot)) := sqDist_scale _ _ _
    _ = radius^2 * sqDist (pointE exactRoot) (outerC exactRoot) := by
      rw [rotateRight_sqDist]
    _ = radius^2 := by rw [hc]; ring

theorem star_edge_zero_length (h : ImportRegular exactRoot) :
    length (vsub (star (Candidate.Input.edges 0).1)
      (star (Candidate.Input.edges 0).2)) = radius := by
  have hc := star_edge_zero_contact h
  let d := vsub (star (Candidate.Input.edges 0).1)
      (star (Candidate.Input.edges 0).2)
  have hsq : length d ^ 2 = radius^2 := by
    calc
      length d ^ 2 = sqNorm d := length_sq d
      _ = sqDist (star (Candidate.Input.edges 0).1)
          (star (Candidate.Input.edges 0).2) := by
        simp [d, sqNorm, sqDist, vsub]
      _ = radius^2 := hc
  have hr := radius_positive
  have hnonneg := length_nonneg d
  change length d = radius
  nlinarith

def swapPoint (p : Point) : Point := (p.2,p.1)
def negatePoint (p : Point) : Point := (-p.1,-p.2)
def reflectY (p : Point) : Point := (-p.1,p.2)

theorem sqDist_swapPoint (p q : Point) :
    sqDist (swapPoint p) (swapPoint q) = sqDist p q := by
  dsimp [swapPoint, sqDist]
  ring

theorem sqDist_negatePoint (p q : Point) :
    sqDist (negatePoint p) (negatePoint q) = sqDist p q := by
  dsimp [negatePoint, sqDist]
  ring

theorem sqDist_reflectY (p q : Point) :
    sqDist (reflectY p) (reflectY q) = sqDist p q := by
  dsimp [reflectY, sqDist]
  ring

theorem sqDist_rotateRight' (p q : Point) :
    sqDist (rotateRight p) (rotateRight q) = sqDist p q :=
  rotateRight_sqDist p q

theorem scaled_unit_contact {T : Point → Point}
    (hT : ∀ p q, sqDist (T p) (T q) = sqDist p q)
    {p q : Point} (h : sqDist p q = 1) :
    sqDist (vsmul radius (T p)) (vsmul radius (T q)) = radius^2 := by
  rw [sqDist_scale, hT, h]
  ring

def rotateLeft (p : Point) : Point :=
  rotateRight (rotateRight (rotateRight p))
def negateRotateRight (p : Point) : Point := negatePoint (rotateRight p)
def negateSwap (p : Point) : Point := negatePoint (swapPoint p)

theorem sqDist_rotateLeft (p q : Point) :
    sqDist (rotateLeft p) (rotateLeft q) = sqDist p q := by
  dsimp [rotateLeft]
  rw [sqDist_rotateRight', sqDist_rotateRight', sqDist_rotateRight']

theorem sqDist_negateRotateRight (p q : Point) :
    sqDist (negateRotateRight p) (negateRotateRight q) = sqDist p q := by
  dsimp [negateRotateRight]
  rw [sqDist_negatePoint, sqDist_rotateRight']

theorem sqDist_negateSwap (p q : Point) :
    sqDist (negateSwap p) (negateSwap q) = sqDist p q := by
  dsimp [negateSwap]
  rw [sqDist_negatePoint, sqDist_swapPoint]

theorem boundary_rods_contact (h : ImportRegular exactRoot) :
    ∀ e : Fin 24, sqDist (star (Candidate.Input.edges ⟨e.val,by omega⟩).1)
      (star (Candidate.Input.edges ⟨e.val,by omega⟩).2) = radius^2 := by
  intro e
  fin_cases e
  · have hc := (import_C_contacts exactRoot h).2.2.2
    have hr : radius * exactRoot.R = 1 := by
      simpa only [radius] using exactRoot.radius_mul_R
    have ha : star (Candidate.Input.edges 0).1 =
        vsmul radius (rotateRight (pointE exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointE, vsmul, rotateRight, hr]
    have hb : star (Candidate.Input.edges 0).2 =
        vsmul radius (rotateRight (outerC exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerC, rotateRight, vsmul, rotateRight, radius]
    have hk : sqDist (star (Candidate.Input.edges 0).1)
        (star (Candidate.Input.edges 0).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateRight' hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_C_contacts exactRoot h).2.2.1
    have ha : star (Candidate.Input.edges 1).1 =
        vsmul radius (swapPoint (pointV exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointV, vsmul, swapPoint, radius]
    have hb : star (Candidate.Input.edges 1).2 =
        vsmul radius (swapPoint (outerC exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerC, rotateRight, vsmul, swapPoint, radius]
    have hk : sqDist (star (Candidate.Input.edges 1).1)
        (star (Candidate.Input.edges 1).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_swapPoint hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_Q_contacts exactRoot h).2.1
    have ha : star (Candidate.Input.edges 2).1 =
        vsmul radius (swapPoint (pointW exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointW, vsmul, swapPoint, radius]
    have hb : star (Candidate.Input.edges 2).2 =
        vsmul radius (swapPoint (centerQ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, centerQ, rotateRight, vsmul, swapPoint, radius]
    have hk : sqDist (star (Candidate.Input.edges 2).1)
        (star (Candidate.Input.edges 2).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_swapPoint hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_B_contacts exactRoot h).2.1
    have hr : radius * exactRoot.R = 1 := by
      simpa only [radius] using exactRoot.radius_mul_R
    have ha : star (Candidate.Input.edges 3).1 =
        vsmul radius (swapPoint (pointA exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointA, vsmul, swapPoint, hr]
    have hb : star (Candidate.Input.edges 3).2 =
        vsmul radius (swapPoint (outerB exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerB, rotateRight, vsmul, swapPoint, radius]
    have hk : sqDist (star (Candidate.Input.edges 3).1)
        (star (Candidate.Input.edges 3).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_swapPoint hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_B_contacts exactRoot h).2.2.1
    have ha : star (Candidate.Input.edges 4).1 =
        vsmul radius (rotateLeft (pointW exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointW, vsmul, rotateLeft, rotateRight, radius]
    have hb : star (Candidate.Input.edges 4).2 =
        vsmul radius (rotateLeft (outerB exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerB, rotateRight, vsmul, rotateLeft, rotateRight, radius]
    have hk : sqDist (star (Candidate.Input.edges 4).1)
        (star (Candidate.Input.edges 4).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateLeft hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_Q_contacts exactRoot h).2.2
    have ha : star (Candidate.Input.edges 5).1 =
        vsmul radius (rotateLeft (pointV exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointV, vsmul, rotateLeft, rotateRight, radius]
    have hb : star (Candidate.Input.edges 5).2 =
        vsmul radius (rotateLeft (centerQ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, centerQ, rotateRight, vsmul, rotateLeft, rotateRight, radius]
    have hk : sqDist (star (Candidate.Input.edges 5).1)
        (star (Candidate.Input.edges 5).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateLeft hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_C_contacts exactRoot h).2.2.2
    have hr : radius * exactRoot.R = 1 := by
      simpa only [radius] using exactRoot.radius_mul_R
    have ha : star (Candidate.Input.edges 6).1 =
        vsmul radius (negateRotateRight (pointE exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointE, vsmul, negateRotateRight, negatePoint, rotateRight, hr]
    have hb : star (Candidate.Input.edges 6).2 =
        vsmul radius (negateRotateRight (outerC exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerC, rotateRight, vsmul, negateRotateRight, negatePoint, rotateRight, radius]
    have hk : sqDist (star (Candidate.Input.edges 6).1)
        (star (Candidate.Input.edges 6).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_negateRotateRight hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_C_contacts exactRoot h).2.2.1
    have ha : star (Candidate.Input.edges 7).1 =
        vsmul radius (negateSwap (pointV exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointV, vsmul, negateSwap, negatePoint, swapPoint, radius]
    have hb : star (Candidate.Input.edges 7).2 =
        vsmul radius (negateSwap (outerC exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerC, rotateRight, vsmul, negateSwap, negatePoint, swapPoint, radius]
    have hk : sqDist (star (Candidate.Input.edges 7).1)
        (star (Candidate.Input.edges 7).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_negateSwap hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_Q_contacts exactRoot h).2.1
    have ha : star (Candidate.Input.edges 8).1 =
        vsmul radius (negateSwap (pointW exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointW, vsmul, negateSwap, negatePoint, swapPoint, radius]
    have hb : star (Candidate.Input.edges 8).2 =
        vsmul radius (negateSwap (centerQ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, centerQ, rotateRight, vsmul, negateSwap, negatePoint, swapPoint, radius]
    have hk : sqDist (star (Candidate.Input.edges 8).1)
        (star (Candidate.Input.edges 8).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_negateSwap hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_B_contacts exactRoot h).2.1
    have hr : radius * exactRoot.R = 1 := by
      simpa only [radius] using exactRoot.radius_mul_R
    have ha : star (Candidate.Input.edges 9).1 =
        vsmul radius (negateSwap (pointA exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointA, vsmul, negateSwap, negatePoint, swapPoint, hr]
    have hb : star (Candidate.Input.edges 9).2 =
        vsmul radius (negateSwap (outerB exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerB, rotateRight, vsmul, negateSwap, negatePoint, swapPoint, radius]
    have hk : sqDist (star (Candidate.Input.edges 9).1)
        (star (Candidate.Input.edges 9).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_negateSwap hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_B_contacts exactRoot h).2.2.1
    have ha : star (Candidate.Input.edges 10).1 =
        vsmul radius (rotateRight (pointW exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointW, vsmul, rotateRight, radius]
    have hb : star (Candidate.Input.edges 10).2 =
        vsmul radius (rotateRight (outerB exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerB, rotateRight, vsmul, rotateRight, radius]
    have hk : sqDist (star (Candidate.Input.edges 10).1)
        (star (Candidate.Input.edges 10).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateRight' hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_Q_contacts exactRoot h).2.2
    have ha : star (Candidate.Input.edges 11).1 =
        vsmul radius (rotateRight (pointV exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointV, vsmul, rotateRight, radius]
    have hb : star (Candidate.Input.edges 11).2 =
        vsmul radius (rotateRight (centerQ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, centerQ, rotateRight, vsmul, rotateRight, radius]
    have hk : sqDist (star (Candidate.Input.edges 11).1)
        (star (Candidate.Input.edges 11).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateRight' hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_C_contacts exactRoot h).2.2.2
    have hr : radius * exactRoot.R = 1 := by
      simpa only [radius] using exactRoot.radius_mul_R
    have ha : star (Candidate.Input.edges 12).1 =
        vsmul radius (swapPoint (pointE exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointE, vsmul, swapPoint, hr]
    have hb : star (Candidate.Input.edges 12).2 =
        vsmul radius (swapPoint (outerC exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerC, rotateRight, vsmul, swapPoint, radius]
    have hk : sqDist (star (Candidate.Input.edges 12).1)
        (star (Candidate.Input.edges 12).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_swapPoint hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_Q_contacts exactRoot h).2.2
    have ha : star (Candidate.Input.edges 13).1 =
        vsmul radius (swapPoint (pointV exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointV, vsmul, swapPoint, radius]
    have hb : star (Candidate.Input.edges 13).2 =
        vsmul radius (swapPoint (centerQ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, centerQ, rotateRight, vsmul, swapPoint, radius]
    have hk : sqDist (star (Candidate.Input.edges 13).1)
        (star (Candidate.Input.edges 13).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_swapPoint hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_B_contacts exactRoot h).2.2.1
    have ha : star (Candidate.Input.edges 14).1 =
        vsmul radius (swapPoint (pointW exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointW, vsmul, swapPoint, radius]
    have hb : star (Candidate.Input.edges 14).2 =
        vsmul radius (swapPoint (outerB exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerB, rotateRight, vsmul, swapPoint, radius]
    have hk : sqDist (star (Candidate.Input.edges 14).1)
        (star (Candidate.Input.edges 14).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_swapPoint hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_B_contacts exactRoot h).2.1
    have hr : radius * exactRoot.R = 1 := by
      simpa only [radius] using exactRoot.radius_mul_R
    have ha : star (Candidate.Input.edges 15).1 =
        vsmul radius (rotateLeft (pointA exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointA, vsmul, rotateLeft, rotateRight, hr]
    have hb : star (Candidate.Input.edges 15).2 =
        vsmul radius (rotateLeft (outerB exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerB, rotateRight, vsmul, rotateLeft, rotateRight, radius]
    have hk : sqDist (star (Candidate.Input.edges 15).1)
        (star (Candidate.Input.edges 15).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateLeft hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_Q_contacts exactRoot h).2.1
    have ha : star (Candidate.Input.edges 16).1 =
        vsmul radius (rotateLeft (pointW exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointW, vsmul, rotateLeft, rotateRight, radius]
    have hb : star (Candidate.Input.edges 16).2 =
        vsmul radius (rotateLeft (centerQ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, centerQ, rotateRight, vsmul, rotateLeft, rotateRight, radius]
    have hk : sqDist (star (Candidate.Input.edges 16).1)
        (star (Candidate.Input.edges 16).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateLeft hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_C_contacts exactRoot h).2.2.1
    have ha : star (Candidate.Input.edges 17).1 =
        vsmul radius (rotateLeft (pointV exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointV, vsmul, rotateLeft, rotateRight, radius]
    have hb : star (Candidate.Input.edges 17).2 =
        vsmul radius (rotateLeft (outerC exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerC, rotateRight, vsmul, rotateLeft, rotateRight, radius]
    have hk : sqDist (star (Candidate.Input.edges 17).1)
        (star (Candidate.Input.edges 17).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateLeft hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_C_contacts exactRoot h).2.2.2
    have hr : radius * exactRoot.R = 1 := by
      simpa only [radius] using exactRoot.radius_mul_R
    have ha : star (Candidate.Input.edges 18).1 =
        vsmul radius (negateSwap (pointE exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointE, vsmul, negateSwap, negatePoint, swapPoint, hr]
    have hb : star (Candidate.Input.edges 18).2 =
        vsmul radius (negateSwap (outerC exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerC, rotateRight, vsmul, negateSwap, negatePoint, swapPoint, radius]
    have hk : sqDist (star (Candidate.Input.edges 18).1)
        (star (Candidate.Input.edges 18).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_negateSwap hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_Q_contacts exactRoot h).2.2
    have ha : star (Candidate.Input.edges 19).1 =
        vsmul radius (negateSwap (pointV exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointV, vsmul, negateSwap, negatePoint, swapPoint, radius]
    have hb : star (Candidate.Input.edges 19).2 =
        vsmul radius (negateSwap (centerQ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, centerQ, rotateRight, vsmul, negateSwap, negatePoint, swapPoint, radius]
    have hk : sqDist (star (Candidate.Input.edges 19).1)
        (star (Candidate.Input.edges 19).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_negateSwap hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_B_contacts exactRoot h).2.2.1
    have ha : star (Candidate.Input.edges 20).1 =
        vsmul radius (negateSwap (pointW exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointW, vsmul, negateSwap, negatePoint, swapPoint, radius]
    have hb : star (Candidate.Input.edges 20).2 =
        vsmul radius (negateSwap (outerB exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerB, rotateRight, vsmul, negateSwap, negatePoint, swapPoint, radius]
    have hk : sqDist (star (Candidate.Input.edges 20).1)
        (star (Candidate.Input.edges 20).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_negateSwap hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_B_contacts exactRoot h).2.1
    have hr : radius * exactRoot.R = 1 := by
      simpa only [radius] using exactRoot.radius_mul_R
    have ha : star (Candidate.Input.edges 21).1 =
        vsmul radius (rotateRight (pointA exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointA, vsmul, rotateRight, hr]
    have hb : star (Candidate.Input.edges 21).2 =
        vsmul radius (rotateRight (outerB exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerB, rotateRight, vsmul, rotateRight, radius]
    have hk : sqDist (star (Candidate.Input.edges 21).1)
        (star (Candidate.Input.edges 21).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateRight' hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_Q_contacts exactRoot h).2.1
    have ha : star (Candidate.Input.edges 22).1 =
        vsmul radius (rotateRight (pointW exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointW, vsmul, rotateRight, radius]
    have hb : star (Candidate.Input.edges 22).2 =
        vsmul radius (rotateRight (centerQ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, centerQ, rotateRight, vsmul, rotateRight, radius]
    have hk : sqDist (star (Candidate.Input.edges 22).1)
        (star (Candidate.Input.edges 22).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateRight' hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_C_contacts exactRoot h).2.2.1
    have ha : star (Candidate.Input.edges 23).1 =
        vsmul radius (rotateRight (pointV exactRoot)) := by
      simp [star, Candidate.Input.edges, starAnchor, pointV, vsmul, rotateRight, radius]
    have hb : star (Candidate.Input.edges 23).2 =
        vsmul radius (rotateRight (outerC exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerC, rotateRight, vsmul, rotateRight, radius]
    have hk : sqDist (star (Candidate.Input.edges 23).1)
        (star (Candidate.Input.edges 23).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateRight' hc
    simpa [Candidate.Input.edges] using hk

def mirrorRotateRight (p : Point) : Point := mirror (rotateRight p)
def mirrorRotateLeft (p : Point) : Point := mirror (rotateLeft p)
def mirrorSwap (p : Point) : Point := mirror (swapPoint p)

theorem sqDist_mirrorRotateRight (p q : Point) :
    sqDist (mirrorRotateRight p) (mirrorRotateRight q) = sqDist p q := by
  dsimp [mirrorRotateRight]
  rw [sqDist_mirror, rotateRight_sqDist]

theorem sqDist_mirrorRotateLeft (p q : Point) :
    sqDist (mirrorRotateLeft p) (mirrorRotateLeft q) = sqDist p q := by
  dsimp [mirrorRotateLeft]
  rw [sqDist_mirror, sqDist_rotateLeft]

theorem sqDist_mirrorSwap (p q : Point) :
    sqDist (mirrorSwap p) (mirrorSwap q) = sqDist p q := by
  dsimp [mirrorSwap]
  rw [sqDist_mirror, sqDist_swapPoint]

theorem face_rods_contact (h : ImportRegular exactRoot) :
    ∀ e : Fin 30, sqDist (star (Candidate.Input.edges ⟨24+e.val,by omega⟩).1)
      (star (Candidate.Input.edges ⟨24+e.val,by omega⟩).2) = radius^2 := by
  intro e
  fin_cases e
  · have hc := (import_C_contacts exactRoot h).1
    have ha : star (Candidate.Input.edges 24).1 =
        vsmul radius (rotateRight (pointS exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointS, vsmul, rotateRight, rotateRight, radius]
    have hb : star (Candidate.Input.edges 24).2 =
        vsmul radius (rotateRight (outerC exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerC, rotateRight, vsmul, rotateRight, radius]
    have hk : sqDist (star (Candidate.Input.edges 24).1)
        (star (Candidate.Input.edges 24).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateRight' hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_C_contacts exactRoot h).1
    have ha : star (Candidate.Input.edges 25).1 =
        vsmul radius (mirrorRotateRight (pointS exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointS, vsmul, mirrorRotateRight, mirrorRotateRight, mirror, rotateRight, radius]
    have hb : star (Candidate.Input.edges 25).2 =
        vsmul radius (mirrorRotateRight (outerC exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerC, rotateRight, vsmul, mirrorRotateRight, radius, mirror]
    have hk : sqDist (star (Candidate.Input.edges 25).1)
        (star (Candidate.Input.edges 25).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_mirrorRotateRight hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_J_contacts exactRoot h).2.2.2
    have ha : star (Candidate.Input.edges 26).1 =
        vsmul radius (rotateRight (pointS exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointS, vsmul, rotateRight, rotateRight, radius]
    have hb : star (Candidate.Input.edges 26).2 =
        vsmul radius (rotateRight (innerJ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, innerJ, rotateRight, vsmul, rotateRight, radius]
    have hk : sqDist (star (Candidate.Input.edges 26).1)
        (star (Candidate.Input.edges 26).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateRight' hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_Q_contacts exactRoot h).1
    have ha : star (Candidate.Input.edges 27).1 =
        vsmul radius (swapPoint (pointP exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointP, vsmul, swapPoint, swapPoint, radius]
    have hb : star (Candidate.Input.edges 27).2 =
        vsmul radius (swapPoint (centerQ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, centerQ, rotateRight, vsmul, swapPoint, radius]
    have hk : sqDist (star (Candidate.Input.edges 27).1)
        (star (Candidate.Input.edges 27).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_swapPoint hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_J_contacts exactRoot h).2.1
    have ha : star (Candidate.Input.edges 28).1 =
        vsmul radius (swapPoint (pointP exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointP, vsmul, swapPoint, swapPoint, radius]
    have hb : star (Candidate.Input.edges 28).2 =
        vsmul radius (swapPoint (innerJ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, innerJ, rotateRight, vsmul, swapPoint, radius]
    have hk : sqDist (star (Candidate.Input.edges 28).1)
        (star (Candidate.Input.edges 28).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_swapPoint hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_I_contacts exactRoot h).2.2.1
    have ha : star (Candidate.Input.edges 29).1 =
        vsmul radius (swapPoint (pointP exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointP, vsmul, swapPoint, swapPoint, radius]
    have hb : star (Candidate.Input.edges 29).2 =
        vsmul radius (swapPoint (innerI exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, innerI, rotateRight, vsmul, swapPoint, radius]
    have hk : sqDist (star (Candidate.Input.edges 29).1)
        (star (Candidate.Input.edges 29).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_swapPoint hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_B_contacts exactRoot h).1
    have ha : star (Candidate.Input.edges 30).1 =
        vsmul radius (swapPoint (pointT exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointT, vsmul, swapPoint, swapPoint, radius]
    have hb : star (Candidate.Input.edges 30).2 =
        vsmul radius (swapPoint (outerB exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerB, rotateRight, vsmul, swapPoint, radius]
    have hk : sqDist (star (Candidate.Input.edges 30).1)
        (star (Candidate.Input.edges 30).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_swapPoint hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_B_contacts exactRoot h).1
    have ha : star (Candidate.Input.edges 31).1 =
        vsmul radius (rotateLeft (pointT exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointT, vsmul, rotateLeft, rotateLeft, rotateRight, radius]
    have hb : star (Candidate.Input.edges 31).2 =
        vsmul radius (rotateLeft (outerB exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerB, rotateRight, vsmul, rotateLeft, radius]
    have hk : sqDist (star (Candidate.Input.edges 31).1)
        (star (Candidate.Input.edges 31).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateLeft hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_I_contacts exactRoot h).1
    have ha : star (Candidate.Input.edges 32).1 =
        vsmul radius (swapPoint (pointT exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointT, vsmul, swapPoint, swapPoint, radius]
    have hb : star (Candidate.Input.edges 32).2 =
        vsmul radius (swapPoint (innerI exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, innerI, rotateRight, vsmul, swapPoint, radius]
    have hk : sqDist (star (Candidate.Input.edges 32).1)
        (star (Candidate.Input.edges 32).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_swapPoint hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_Q_contacts exactRoot h).1
    have ha : star (Candidate.Input.edges 33).1 =
        vsmul radius (rotateLeft (pointP exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointP, vsmul, rotateLeft, rotateLeft, rotateRight, radius]
    have hb : star (Candidate.Input.edges 33).2 =
        vsmul radius (rotateLeft (centerQ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, centerQ, rotateRight, vsmul, rotateLeft, radius]
    have hk : sqDist (star (Candidate.Input.edges 33).1)
        (star (Candidate.Input.edges 33).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateLeft hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_I_contacts exactRoot h).2.2.1
    have ha : star (Candidate.Input.edges 34).1 =
        vsmul radius (rotateLeft (pointP exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointP, vsmul, rotateLeft, rotateLeft, rotateRight, radius]
    have hb : star (Candidate.Input.edges 34).2 =
        vsmul radius (rotateLeft (innerI exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, innerI, rotateRight, vsmul, rotateLeft, radius]
    have hk : sqDist (star (Candidate.Input.edges 34).1)
        (star (Candidate.Input.edges 34).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateLeft hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_J_contacts exactRoot h).2.1
    have ha : star (Candidate.Input.edges 35).1 =
        vsmul radius (rotateLeft (pointP exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointP, vsmul, rotateLeft, rotateLeft, rotateRight, radius]
    have hb : star (Candidate.Input.edges 35).2 =
        vsmul radius (rotateLeft (innerJ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, innerJ, rotateRight, vsmul, rotateLeft, radius]
    have hk : sqDist (star (Candidate.Input.edges 35).1)
        (star (Candidate.Input.edges 35).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateLeft hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_C_contacts exactRoot h).1
    have ha : star (Candidate.Input.edges 36).1 =
        vsmul radius (rotateLeft (pointS exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointS, vsmul, rotateLeft, rotateLeft, rotateRight, radius]; ring
    have hb : star (Candidate.Input.edges 36).2 =
        vsmul radius (rotateLeft (outerC exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerC, rotateRight, vsmul, rotateLeft, radius]
    have hk : sqDist (star (Candidate.Input.edges 36).1)
        (star (Candidate.Input.edges 36).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateLeft hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_C_contacts exactRoot h).1
    have ha : star (Candidate.Input.edges 37).1 =
        vsmul radius (mirrorRotateLeft (pointS exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointS, vsmul, mirrorRotateLeft, mirrorRotateLeft, mirror, rotateLeft, rotateRight, radius]; ring
    have hb : star (Candidate.Input.edges 37).2 =
        vsmul radius (mirrorRotateLeft (outerC exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerC, rotateRight, vsmul, mirrorRotateLeft, radius, mirror, rotateLeft]
    have hk : sqDist (star (Candidate.Input.edges 37).1)
        (star (Candidate.Input.edges 37).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_mirrorRotateLeft hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_J_contacts exactRoot h).2.2.2
    have ha : star (Candidate.Input.edges 38).1 =
        vsmul radius (rotateLeft (pointS exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointS, vsmul, rotateLeft, rotateLeft, rotateRight, radius]; ring
    have hb : star (Candidate.Input.edges 38).2 =
        vsmul radius (rotateLeft (innerJ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, innerJ, rotateRight, vsmul, rotateLeft, radius]
    have hk : sqDist (star (Candidate.Input.edges 38).1)
        (star (Candidate.Input.edges 38).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateLeft hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_Q_contacts exactRoot h).1
    have ha : star (Candidate.Input.edges 39).1 =
        vsmul radius (negateSwap (pointP exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointP, vsmul, negateSwap, negateSwap, negatePoint, swapPoint, radius]
    have hb : star (Candidate.Input.edges 39).2 =
        vsmul radius (negateSwap (centerQ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, centerQ, rotateRight, vsmul, negateSwap, radius, negatePoint, swapPoint]
    have hk : sqDist (star (Candidate.Input.edges 39).1)
        (star (Candidate.Input.edges 39).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_negateSwap hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_J_contacts exactRoot h).2.1
    have ha : star (Candidate.Input.edges 40).1 =
        vsmul radius (negateSwap (pointP exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointP, vsmul, negateSwap, negateSwap, negatePoint, swapPoint, radius]
    have hb : star (Candidate.Input.edges 40).2 =
        vsmul radius (negateSwap (innerJ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, innerJ, rotateRight, vsmul, negateSwap, radius, negatePoint, swapPoint]
    have hk : sqDist (star (Candidate.Input.edges 40).1)
        (star (Candidate.Input.edges 40).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_negateSwap hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_I_contacts exactRoot h).2.2.1
    have ha : star (Candidate.Input.edges 41).1 =
        vsmul radius (negateSwap (pointP exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointP, vsmul, negateSwap, negateSwap, negatePoint, swapPoint, radius]
    have hb : star (Candidate.Input.edges 41).2 =
        vsmul radius (negateSwap (innerI exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, innerI, rotateRight, vsmul, negateSwap, radius, negatePoint, swapPoint]
    have hk : sqDist (star (Candidate.Input.edges 41).1)
        (star (Candidate.Input.edges 41).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_negateSwap hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_B_contacts exactRoot h).1
    have ha : star (Candidate.Input.edges 42).1 =
        vsmul radius (negateSwap (pointT exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointT, vsmul, negateSwap, negateSwap, negatePoint, swapPoint, radius]; ring
    have hb : star (Candidate.Input.edges 42).2 =
        vsmul radius (negateSwap (outerB exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerB, rotateRight, vsmul, negateSwap, radius, negatePoint, swapPoint]
    have hk : sqDist (star (Candidate.Input.edges 42).1)
        (star (Candidate.Input.edges 42).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_negateSwap hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_B_contacts exactRoot h).1
    have ha : star (Candidate.Input.edges 43).1 =
        vsmul radius (rotateRight (pointT exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointT, vsmul, rotateRight, rotateRight, radius]; ring
    have hb : star (Candidate.Input.edges 43).2 =
        vsmul radius (rotateRight (outerB exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, outerB, rotateRight, vsmul, rotateRight, radius]
    have hk : sqDist (star (Candidate.Input.edges 43).1)
        (star (Candidate.Input.edges 43).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateRight' hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_I_contacts exactRoot h).1
    have ha : star (Candidate.Input.edges 44).1 =
        vsmul radius (rotateRight (pointT exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointT, vsmul, rotateRight, rotateRight, radius]; ring
    have hb : star (Candidate.Input.edges 44).2 =
        vsmul radius (rotateRight (innerI exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, innerI, rotateRight, vsmul, rotateRight, radius]
    have hk : sqDist (star (Candidate.Input.edges 44).1)
        (star (Candidate.Input.edges 44).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateRight' hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_Q_contacts exactRoot h).1
    have ha : star (Candidate.Input.edges 45).1 =
        vsmul radius (mirrorSwap (pointP exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointP, vsmul, mirrorSwap, mirrorSwap, mirror, swapPoint, radius]
    have hb : star (Candidate.Input.edges 45).2 =
        vsmul radius (mirrorSwap (centerQ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, centerQ, rotateRight, vsmul, mirrorSwap, radius, mirror, swapPoint]
    have hk : sqDist (star (Candidate.Input.edges 45).1)
        (star (Candidate.Input.edges 45).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_mirrorSwap hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_J_contacts exactRoot h).2.1
    have ha : star (Candidate.Input.edges 46).1 =
        vsmul radius (mirrorSwap (pointP exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointP, vsmul, mirrorSwap, mirrorSwap, mirror, swapPoint, radius]
    have hb : star (Candidate.Input.edges 46).2 =
        vsmul radius (mirrorSwap (innerJ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, innerJ, rotateRight, vsmul, mirrorSwap, radius, mirror, swapPoint]
    have hk : sqDist (star (Candidate.Input.edges 46).1)
        (star (Candidate.Input.edges 46).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_mirrorSwap hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_I_contacts exactRoot h).2.2.1
    have ha : star (Candidate.Input.edges 47).1 =
        vsmul radius (mirrorSwap (pointP exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointP, vsmul, mirrorSwap, mirrorSwap, mirror, swapPoint, radius]
    have hb : star (Candidate.Input.edges 47).2 =
        vsmul radius (mirrorSwap (innerI exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, innerI, rotateRight, vsmul, mirrorSwap, radius, mirror, swapPoint]
    have hk : sqDist (star (Candidate.Input.edges 47).1)
        (star (Candidate.Input.edges 47).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_mirrorSwap hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_J_contacts exactRoot h).1
    have ha : star (Candidate.Input.edges 48).1 =
        vsmul radius (rotateRight (pointZ exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointZ, vsmul, rotateRight, rotateRight, radius]
    have hb : star (Candidate.Input.edges 48).2 =
        vsmul radius (rotateRight (innerJ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, innerJ, rotateRight, vsmul, rotateRight, radius]
    have hk : sqDist (star (Candidate.Input.edges 48).1)
        (star (Candidate.Input.edges 48).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateRight' hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_I_contacts exactRoot h).2.2.2.1
    have ha : star (Candidate.Input.edges 49).1 =
        vsmul radius (mirrorRotateRight (pointZ exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointZ, vsmul, mirrorRotateRight, mirrorRotateRight, mirror, rotateRight, radius]
    have hb : star (Candidate.Input.edges 49).2 =
        vsmul radius (mirrorRotateRight (innerI exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, innerI, rotateRight, vsmul, mirrorRotateRight, radius, mirror]
    have hk : sqDist (star (Candidate.Input.edges 49).1)
        (star (Candidate.Input.edges 49).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_mirrorRotateRight hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_I_contacts exactRoot h).2.2.2.1
    have ha : star (Candidate.Input.edges 50).1 =
        vsmul radius (rotateRight (pointZ exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointZ, vsmul, rotateRight, rotateRight, radius]
    have hb : star (Candidate.Input.edges 50).2 =
        vsmul radius (rotateRight (innerI exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, innerI, rotateRight, vsmul, rotateRight, radius]
    have hk : sqDist (star (Candidate.Input.edges 50).1)
        (star (Candidate.Input.edges 50).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateRight' hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_I_contacts exactRoot h).2.2.2.1
    have ha : star (Candidate.Input.edges 51).1 =
        vsmul radius (rotateLeft (pointZ exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointZ, vsmul, rotateLeft, rotateLeft, rotateRight, radius]
    have hb : star (Candidate.Input.edges 51).2 =
        vsmul radius (rotateLeft (innerI exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, innerI, rotateRight, vsmul, rotateLeft, radius]
    have hk : sqDist (star (Candidate.Input.edges 51).1)
        (star (Candidate.Input.edges 51).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateLeft hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_J_contacts exactRoot h).1
    have ha : star (Candidate.Input.edges 52).1 =
        vsmul radius (rotateLeft (pointZ exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointZ, vsmul, rotateLeft, rotateLeft, rotateRight, radius]
    have hb : star (Candidate.Input.edges 52).2 =
        vsmul radius (rotateLeft (innerJ exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, innerJ, rotateRight, vsmul, rotateLeft, radius]
    have hk : sqDist (star (Candidate.Input.edges 52).1)
        (star (Candidate.Input.edges 52).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_rotateLeft hc
    simpa [Candidate.Input.edges] using hk
  · have hc := (import_I_contacts exactRoot h).2.2.2.1
    have ha : star (Candidate.Input.edges 53).1 =
        vsmul radius (mirrorRotateLeft (pointZ exactRoot)) := by
      simp [star, Candidate.Input.edges, starWitness, pointZ, vsmul, mirrorRotateLeft, mirrorRotateLeft, mirror, rotateLeft, rotateRight, radius]
    have hb : star (Candidate.Input.edges 53).2 =
        vsmul radius (mirrorRotateLeft (innerI exactRoot)) := by
      simp [star, Candidate.Input.edges, starCenter, Candidate.Input.centerOrder, normalizedCenters, rawCenters, innerI, rotateRight, vsmul, mirrorRotateLeft, radius, mirror, rotateLeft]
    have hk : sqDist (star (Candidate.Input.edges 53).1)
        (star (Candidate.Input.edges 53).2) = radius^2 := by
      rw [ha, hb]
      exact scaled_unit_contact sqDist_mirrorRotateLeft hc
    simpa [Candidate.Input.edges] using hk

theorem core_rods_contact (h : ImportRegular exactRoot) :
    ∀ e : Edge, sqDist (star (Candidate.Input.edges e).1)
      (star (Candidate.Input.edges e).2) = radius^2 := by
  intro e
  by_cases he : e.val < 24
  · let i : Fin 24 := ⟨e.val, he⟩
    have hb := boundary_rods_contact h i
    simpa [i] using hb
  · have he24 : 24 ≤ e.val := by omega
    let j : Fin 30 := ⟨e.val-24, by omega⟩
    have hf := face_rods_contact h j
    have hidx : (⟨24 + (e.val-24), by omega⟩ : Fin 54) = e := by
      ext
      change 24 + (e.val-24) = e.val
      omega
    simpa [j, hidx] using hf

theorem core_rods_length (h : ImportRegular exactRoot) :
    ∀ e : Edge, length (vsub (star (Candidate.Input.edges e).1)
      (star (Candidate.Input.edges e).2)) = radius := by
  intro e
  have hc := core_rods_contact h e
  let d := vsub (star (Candidate.Input.edges e).1)
      (star (Candidate.Input.edges e).2)
  have hsq : length d ^ 2 = radius^2 := by
    calc
      length d ^ 2 = sqNorm d := length_sq d
      _ = sqDist (star (Candidate.Input.edges e).1)
          (star (Candidate.Input.edges e).2) := by
        simp [d, sqNorm, sqDist, vsub]
      _ = radius^2 := hc
  have hr := radius_positive
  have hnonneg := length_nonneg d
  change length d = radius
  nlinarith

theorem cos_arctan_ratio {x y R : ℝ} (hx : 0 < x) (hy : 0 < y) (hR : 0 < R)
    (hnorm : x^2+y^2=R^2) :
    Real.cos (Real.arctan (x/y)) = y/R := by
  have hq : 0 ≤ 1+(x/y)^2 := by positivity
  have hs := Real.sq_sqrt hq
  have hsq : (R/y)^2 = 1+(x/y)^2 := by
    field_simp [ne_of_gt hy]
    nlinarith [hnorm]
  have hsy : 0 < R/y := div_pos hR hy
  have hsqrt : Real.sqrt (1+(x/y)^2) = R/y := by
    have hsn := Real.sqrt_nonneg (1+(x/y)^2)
    nlinarith
  rw [Real.cos_arctan, hsqrt]
  field_simp [ne_of_gt hR, ne_of_gt hy]

theorem sin_arctan_ratio {x y R : ℝ} (hx : 0 < x) (hy : 0 < y) (hR : 0 < R)
    (hnorm : x^2+y^2=R^2) :
    Real.sin (Real.arctan (x/y)) = x/R := by
  have hq : 0 ≤ 1+(x/y)^2 := by positivity
  have hs := Real.sq_sqrt hq
  have hsq : (R/y)^2 = 1+(x/y)^2 := by
    field_simp [ne_of_gt hy]
    nlinarith [hnorm]
  have hsy : 0 < R/y := div_pos hR hy
  have hsqrt : Real.sqrt (1+(x/y)^2) = R/y := by
    have hsn := Real.sqrt_nonneg (1+(x/y)^2)
    nlinarith
  rw [Real.sin_arctan, hsqrt]
  field_simp [ne_of_gt hR, ne_of_gt hy]

theorem star_angles_circlePoint
    (h : ImportRegular exactRoot)
    (hvx : 0 < (pointV exactRoot).1) (hvy : 0 < (pointV exactRoot).2)
    (hwx : 0 < (pointW exactRoot).1) (hwy : 0 < (pointW exactRoot).2) :
    ∀ i : Anchor, circlePoint starAngles i = starAnchor i := by
  have houter := import_outer_circles exactRoot h
  have hR := exactRoot.R_positive
  have hVcos := cos_arctan_ratio hvx hvy hR (by
    simpa [sqNorm] using houter.2)
  have hVsin := sin_arctan_ratio hvx hvy hR (by
    simpa [sqNorm] using houter.2)
  have hWcos := cos_arctan_ratio hwx hwy hR (by
    simpa [sqNorm] using houter.1)
  have hWsin := sin_arctan_ratio hwx hwy hR (by
    simpa [sqNorm] using houter.1)
  have hr : radius = 1/exactRoot.R := rfl
  have hsin3 : Real.sin (3*Real.pi/2) = -1 := by
    rw [show (3:ℝ)*Real.pi/2 = Real.pi + Real.pi/2 by ring,
      Real.sin_add, Real.sin_pi, Real.cos_pi,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  have hcos3 : Real.cos (3*Real.pi/2) = 0 := by
    rw [show (3:ℝ)*Real.pi/2 = Real.pi + Real.pi/2 by ring,
      Real.cos_add, Real.sin_pi, Real.cos_pi,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  intro i
  fin_cases i <;>
    simp [circlePoint, starAngles, starAnchor, vsmul, hr, hVcos, hVsin, hWcos, hWsin,
      Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi_sub,
      Real.cos_pi_sub, Real.sin_two_pi_sub, Real.cos_two_pi_sub,
      Real.sin_add, Real.cos_add, hsin3, hcos3] <;> ring_nf <;> simp

theorem star_anchor_index (i : Anchor) : star (anchorNode i) = starAnchor i := by
  simp [star,anchorNode,i.isLt]

end
end DiskCovering.N16.Candidate
