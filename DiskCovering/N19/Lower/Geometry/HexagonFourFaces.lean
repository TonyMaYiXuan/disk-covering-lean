module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic

@[expose] public section

/-!
Four triangular faces on the six vertices of one boundary cycle.

The finite input is the complete set of four-element subsets of the twenty
three-element vertex sets.  The predicate checks all fifteen unordered
edges against the actual boundary incidences.  No triangulation catalogue,
origin mark, or plane embedding is an input.  Its output retains a dihedral
relabeling and identifies the weak dual as the four-vertex star or path.
-/

namespace DiskCovering.N19.Lower.Geometry.HexagonFourFaces

abbrev Vertex := Fin 6
abbrev Triangle := Finset Vertex
abbrev Faces := Finset Triangle

inductive Shape where
  | central
  | fan
  | zigzag
  deriving DecidableEq

instance : Fintype Shape where
  elems := {.central, .fan, .zigzag}
  complete := by intro k; cases k <;> simp

def next (i : Vertex) : Vertex := i + 1

def boundaryAdjacent (i j : Vertex) : Prop := j = next i ∨ i = next j

instance (i j : Vertex) : Decidable (boundaryAdjacent i j) := by
  unfold boundaryAdjacent
  infer_instance

def incidence (fs : Faces) (i j : Vertex) : ℕ :=
  (fs.filter fun f => i ∈ f ∧ j ∈ f).card

def Incidences (fs : Faces) : Prop :=
  ∀ i j : Vertex, i ≠ j →
    if boundaryAdjacent i j then incidence fs i j = 1
    else incidence fs i j = 0 ∨ incidence fs i j = 2

instance (fs : Faces) : Decidable (Incidences fs) := by
  unfold Incidences
  infer_instance

/-- The first face is central in the star.  In each path model the face
order is the actual weak-dual path order. -/
def face : Shape → Fin 4 → Triangle
  | .central => ![{0, 2, 4}, {0, 1, 2}, {2, 3, 4}, {0, 4, 5}]
  | .fan => ![{0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}]
  | .zigzag => ![{0, 1, 2}, {0, 2, 3}, {0, 3, 5}, {3, 4, 5}]

def corners : Shape → Fin 4 → Fin 3 → Vertex
  | .central => ![![0, 2, 4], ![0, 1, 2], ![2, 3, 4], ![0, 4, 5]]
  | .fan => ![![0, 1, 2], ![0, 2, 3], ![0, 3, 4], ![0, 4, 5]]
  | .zigzag => ![![0, 1, 2], ![0, 2, 3], ![0, 3, 5], ![3, 4, 5]]

theorem corners_face (kind : Shape) (i : Fin 4) :
    face kind i = {corners kind i 0, corners kind i 1, corners kind i 2} := by
  have h : ∀ k j, face k j = {corners k j 0, corners k j 1, corners k j 2} := by
    decide +kernel
  exact h kind i

theorem corners_injective (kind : Shape) (i : Fin 4) :
    Function.Injective (corners kind i) := by
  have h : ∀ k j, Function.Injective (corners k j) := by decide +kernel
  exact h kind i

def diagram (kind : Shape) : Faces := Finset.univ.image (face kind)

def relabel (start : Vertex) (reverse : Bool) (i : Vertex) : Vertex :=
  if reverse then start - i else start + i

theorem relabel_bijective (start : Vertex) (reverse : Bool) :
    Function.Bijective (relabel start reverse) := by
  have h : ∀ s r, Function.Bijective (relabel s r) := by decide +kernel
  exact h start reverse

noncomputable def relabelEquiv (start : Vertex) (reverse : Bool) : Vertex ≃ Vertex :=
  Equiv.ofBijective _ (relabel_bijective start reverse)

def roleFace (kind : Shape) (start : Vertex) (reverse : Bool) (i : Fin 4) : Triangle :=
  (face kind i).image (relabel start reverse)

def roleFaces (kind : Shape) (start : Vertex) (reverse : Bool) : Faces :=
  (diagram kind).image (Finset.image (relabel start reverse))

def Represented (fs : Faces) : Prop :=
  ∃ kind start reverse, fs = roleFaces kind start reverse

instance (fs : Faces) : Decidable (Represented fs) := by
  unfold Represented
  infer_instance

def candidates : Finset Faces :=
  ((Finset.univ : Finset Vertex).powersetCard 3).powersetCard 4

def checkOn (families : Finset Faces) : Bool :=
  @decide (∀ fs ∈ families, Incidences fs → Represented fs)
    (Finset.decidableDforallFinset (s := families))

private theorem checkOn_sound {families : Finset Faces}
    (hcheck : checkOn families = true) :
    ∀ fs ∈ families, Incidences fs → Represented fs := by
  unfold checkOn at hcheck
  exact @of_decide_eq_true (∀ fs ∈ families, Incidences fs → Represented fs)
    (Finset.decidableDforallFinset (s := families)) hcheck

/-- A pure finite gate over precisely C(20,4) candidate face families. -/
def check : Bool := checkOn candidates

theorem candidates_card : candidates.card = 4845 := by
  norm_num [candidates, Finset.card_powersetCard, Nat.choose]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_check : check = true := by native_decide

set_option maxRecDepth 8192 in
theorem classify (fs : Faces) (hfour : fs.card = 4)
    (hthree : ∀ f ∈ fs, f.card = 3) (hinc : Incidences fs) : Represented fs := by
  have hm : fs ∈ candidates := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, hfour⟩
    intro f hf
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hthree f hf⟩
  exact checkOn_sound (families := candidates) actual_check fs hm hinc

theorem face_card (kind : Shape) (i : Fin 4) : (face kind i).card = 3 := by
  have h : ∀ k j, (face k j).card = 3 := by decide +kernel
  exact h kind i

theorem face_injective (kind : Shape) : Function.Injective (face kind) := by
  have h : ∀ k, Function.Injective (face k) := by decide +kernel
  exact h kind

theorem roleFace_injective (kind : Shape) (start : Vertex) (reverse : Bool) :
    Function.Injective (roleFace kind start reverse) :=
  (Finset.image_injective (relabel_bijective start reverse).1).comp (face_injective kind)

theorem roleFaces_eq_image (kind : Shape) (start : Vertex) (reverse : Bool) :
    roleFaces kind start reverse = Finset.univ.image (roleFace kind start reverse) := by
  simp only [roleFaces, diagram, Finset.image_image]
  rfl

def DualAdjacent (fs : Fin 4 → Triangle) (i j : Fin 4) : Prop :=
  i ≠ j ∧ (fs i ∩ fs j).card = 2

def starAdjacent (i j : Fin 4) : Prop := i ≠ j ∧ (i = 0 ∨ j = 0)
def pathAdjacent (i j : Fin 4) : Prop := i.val + 1 = j.val ∨ j.val + 1 = i.val

instance (fs : Fin 4 → Triangle) (i j : Fin 4) : Decidable (DualAdjacent fs i j) := by
  unfold DualAdjacent
  infer_instance

instance (i j : Fin 4) : Decidable (starAdjacent i j) := by
  unfold starAdjacent
  infer_instance

instance (i j : Fin 4) : Decidable (pathAdjacent i j) := by
  unfold pathAdjacent
  infer_instance

/-- The actual four-face weak dual is the star in the central case and
the path in the two-ear cases.  This is stronger than a mere count of
possible degree sequences. -/
theorem face_dual (kind : Shape) (i j : Fin 4) :
    DualAdjacent (face kind) i j ↔
      if kind = .central then starAdjacent i j else pathAdjacent i j := by
  have h : ∀ k i j, DualAdjacent (face k) i j ↔
      if k = .central then starAdjacent i j else pathAdjacent i j := by
    decide +kernel
  exact h kind i j

theorem roleFace_dual (kind : Shape) (start : Vertex) (reverse : Bool) (i j : Fin 4) :
    DualAdjacent (roleFace kind start reverse) i j ↔
      if kind = .central then starAdjacent i j else pathAdjacent i j := by
  have hcard : ((roleFace kind start reverse i) ∩ (roleFace kind start reverse j)).card =
      (face kind i ∩ face kind j).card := by
    rw [roleFace, roleFace, ← Finset.image_inter _ _ (relabel_bijective start reverse).1,
      Finset.card_image_of_injective _ (relabel_bijective start reverse).1]
  simpa only [DualAdjacent, hcard] using face_dual kind i j

def EarIndex (kind : Shape) (i : Fin 4) : Prop :=
  if kind = .central then i ≠ 0 else i = 0 ∨ i = 3

instance (kind : Shape) (i : Fin 4) : Decidable (EarIndex kind i) := by
  unfold EarIndex
  infer_instance

/-- Every leaf of the classified four-node dual is an actual three-step
boundary ear, also after reflection. -/
theorem role_ear (kind : Shape) (start : Vertex) (reverse : Bool) (i : Fin 4)
    (hi : EarIndex kind i) :
    ∃ j, roleFace kind start reverse i = {j, next j, next (next j)} := by
  have h : ∀ k s r i, EarIndex k i →
      ∃ j, roleFace k s r i = {j, next j, next (next j)} := by
    decide +kernel
  exact h kind start reverse i hi

/-- The source edge index for a reflected cycle is the *previous* end
of the same original undirected edge.  This retains the correct owner. -/
def edgeLabel (start : Vertex) (reverse : Bool) (i : Vertex) : Vertex :=
  if reverse then relabel start reverse (next i) else relabel start reverse i

theorem edgeLabel_bijective (start : Vertex) (reverse : Bool) :
    Function.Bijective (edgeLabel start reverse) := by
  have h : ∀ s r, Function.Bijective (edgeLabel s r) := by decide +kernel
  exact h start reverse

theorem edgeLabel_endpoints (start : Vertex) (reverse : Bool) (i : Vertex) :
    {edgeLabel start reverse i, next (edgeLabel start reverse i)} =
      ({relabel start reverse i, relabel start reverse (next i)} : Finset Vertex) := by
  have h : ∀ s r j,
      {edgeLabel s r j, next (edgeLabel s r j)} =
        ({relabel s r j, relabel s r (next j)} : Finset Vertex) := by
    decide +kernel
  exact h start reverse i

theorem edgeLabel_ordered (start : Vertex) (reverse : Bool) (i : Vertex) :
    if reverse then
      edgeLabel start reverse i = relabel start reverse (next i) ∧
        next (edgeLabel start reverse i) = relabel start reverse i
    else
      edgeLabel start reverse i = relabel start reverse i ∧
        next (edgeLabel start reverse i) = relabel start reverse (next i) := by
  have h : ∀ (s : Vertex) (r : Bool) (j : Vertex), if r then
      edgeLabel s r j = relabel s r (next j) ∧
        next (edgeLabel s r j) = relabel s r j
    else edgeLabel s r j = relabel s r j ∧
        next (edgeLabel s r j) = relabel s r (next j) := by
    decide +kernel
  exact h start reverse i

/-- In a fan, the complementary ear-first half starts at the same end
and reverses the cyclic order.  In a zigzag, it starts three vertices
later and keeps that order. -/
def otherStart (kind : Shape) (start : Vertex) (reverse : Bool) : Vertex :=
  if kind = .fan then start else relabel start reverse 3

def otherReverse (kind : Shape) (reverse : Bool) : Bool :=
  if kind = .fan then !reverse else reverse

theorem other_faces (kind : Shape) (start : Vertex) (reverse : Bool)
    (hk : kind ≠ .central) :
    roleFaces kind (otherStart kind start reverse) (otherReverse kind reverse) =
      roleFaces kind start reverse := by
  have h : ∀ k s r, k ≠ .central →
      roleFaces k (otherStart k s r) (otherReverse k r) = roleFaces k s r := by
    decide +kernel
  exact h kind start reverse hk

theorem other_face (kind : Shape) (start : Vertex) (reverse : Bool)
    (hk : kind ≠ .central) (i : Fin 4) :
    roleFace kind (otherStart kind start reverse) (otherReverse kind reverse) i =
      roleFace kind start reverse (Fin.rev i) := by
  have h : ∀ k s r, k ≠ .central → ∀ i,
      roleFace k (otherStart k s r) (otherReverse k r) i = roleFace k s r (Fin.rev i) := by
    decide +kernel
  exact h kind start reverse hk i

theorem other_first_edges (kind : Shape) (start : Vertex) (reverse : Bool)
    (hk : kind ≠ .central) :
    ({0, 1, 2} : Finset Vertex).image
        (edgeLabel (otherStart kind start reverse) (otherReverse kind reverse)) =
      ({3, 4, 5} : Finset Vertex).image (edgeLabel start reverse) := by
  have h : ∀ k s r, k ≠ .central →
      ({0, 1, 2} : Finset Vertex).image (edgeLabel (otherStart k s r) (otherReverse k r)) =
        ({3, 4, 5} : Finset Vertex).image (edgeLabel s r) := by
    decide +kernel
  exact h kind start reverse hk

theorem other_endpoints (kind : Shape) (start : Vertex) (reverse : Bool)
    (hk : kind ≠ .central) :
    if kind = .fan then
      relabel (otherStart kind start reverse) (otherReverse kind reverse) 0 = relabel start reverse 0 ∧
      relabel (otherStart kind start reverse) (otherReverse kind reverse) 3 = relabel start reverse 3
    else
      relabel (otherStart kind start reverse) (otherReverse kind reverse) 0 = relabel start reverse 3 ∧
      relabel (otherStart kind start reverse) (otherReverse kind reverse) 3 = relabel start reverse 0 := by
  have h : ∀ k s r, k ≠ .central →
      if k = .fan then
        relabel (otherStart k s r) (otherReverse k r) 0 = relabel s r 0 ∧
        relabel (otherStart k s r) (otherReverse k r) 3 = relabel s r 3
      else
        relabel (otherStart k s r) (otherReverse k r) 0 = relabel s r 3 ∧
        relabel (otherStart k s r) (otherReverse k r) 3 = relabel s r 0 := by
    decide +kernel
  exact h kind start reverse hk

end DiskCovering.N19.Lower.Geometry.HexagonFourFaces
