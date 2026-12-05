module

public import DiskCovering.Basic
public import DiskCovering.N15.Root.SystemData

@[expose] public section

/-!
The actual 148-dimensional quadratic system and its specified rational box.
The finite coefficient table is interpreted here over ℝ.  A `RootSpec` is an
honest assertion about this table; this file does not select a default root.
-/
namespace DiskCovering.N15.Root

abbrev Vector := Fin 148 → ℝ

/-- The finite closed box used by this root problem. -/
structure RootBox where
  lower : Vector
  upper : Vector

def RootBox.Contains (b : RootBox) (z : Vector) : Prop :=
  ∀ i, b.lower i ≤ z i ∧ z i ≤ b.upper i

/-- Zero extension is used only to interpret the sparse file format.  The
executable range check in `SystemData` verifies every occurring index. -/
def extend {R : Type*} [Zero R] (z : Fin 148 → R) (i : ℕ) : R :=
  if h : i < 148 then z ⟨i, h⟩ else 0

@[simp] theorem extend_fin {R : Type*} [Zero R]
    (z : Fin 148 → R) (i : Fin 148) : extend z i.val = z i := by
  simp [extend]

noncomputable def system (z : Vector) (i : Fin 148) : ℝ :=
  (polynomials.getD i.val ⟨0, [], []⟩).eval (extend z)

/-- Node 0 is the fixed source-frame anchor (1,0); nodes 1,…,38 use
coordinates 0,…,75.  Centers are nodes 11,…,25, and active witnesses 26,…,38. -/
noncomputable def node (z : Vector) (i : ℕ) : Point :=
  if i = 0 then (1, 0)
  else (extend z (2 * (i - 1)), extend z (2 * (i - 1) + 1))

noncomputable def point (z : Vector) (i : Fin 39) : Point := node z i.val

noncomputable def center (z : Vector) (i : Fin 15) : Point := node z (11 + i.val)

noncomputable def anchor (z : Vector) (i : Fin 11) : Point := node z i.val

noncomputable def witness (z : Vector) (i : Fin 13) : Point := node z (26 + i.val)

noncomputable def weight (z : Vector) (i : Fin 61) : ℝ :=
  z ⟨77 + i.val, by have := i.isLt; omega⟩

noncomputable def anchorMultiplier (z : Vector) (i : Fin 10) : ℝ :=
  z ⟨138 + i.val, by have := i.isLt; omega⟩

noncomputable def midpoint (i : Fin 148) : ℝ :=
  (centerNumerators.getD i.val 0 : ℝ) / (centerDenominator : ℝ)

noncomputable def box (e : ℕ) : RootBox :=
  ⟨fun i => midpoint i - 1 / (10 : ℝ) ^ e,
   fun i => midpoint i + 1 / (10 : ℝ) ^ e⟩

noncomputable def outerBox : RootBox := box 60
noncomputable def tightBox : RootBox := box 80

/-- The source root must solve all 148 equations and belong to the actual
10⁻⁸⁰ box around the 90-decimal rational midpoint. -/
def RootSpec (z : Vector) : Prop := system z = 0 ∧ tightBox.Contains z

/-- Explicit mathematical obligation; this is not asserted as a theorem. -/
def RootGoal : Prop := ∃! z : Vector, RootSpec z

@[simp] theorem node_zero (z : Vector) : node z 0 = (1, 0) := by
  simp [node]

@[simp] theorem point_zero (z : Vector) : point z 0 = (1, 0) := by
  simp [point]

end DiskCovering.N15.Root
