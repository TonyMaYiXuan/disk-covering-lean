module

public import DiskCovering.Exact.Root.DifferenceContraction
public import DiskCovering.Exact.Root.RationalClosedBox
public import DiskCovering.Exact.Root.BoxForest

@[expose] public section

/-! Rational closed-box trees with a checked difference-bound contraction
at each node. Leaf checks supply the problem's exclusion theorem. -/

namespace DiskCovering.N18.Lower.Exact.RationalBoxTree
open DiskCovering.Exact.Root (BoxForest ClosedBox DifferenceBounds)

structure QBox (n : ℕ) where
  lo : Fin n → ℚ
  hi : Fin n → ℚ

def QBox.real {n : ℕ} (b : QBox n) : ClosedBox n :=
  DiskCovering.Exact.Root.ClosedBox.ofRat b.lo b.hi

def QBox.Contains {n : ℕ} (b : QBox n) (x : Fin n → ℝ) : Prop :=
  b.real.Contains x

def QBox.left {n : ℕ} (b : QBox n) (i : Fin n) (q : ℚ) : QBox n :=
  ⟨b.lo, Function.update b.hi i q⟩

def QBox.right {n : ℕ} (b : QBox n) (i : Fin n) (q : ℚ) : QBox n :=
  ⟨Function.update b.lo i q, b.hi⟩

theorem QBox.split_covers {n : ℕ} (b : QBox n) (i : Fin n) (q : ℚ)
    {x : Fin n → ℝ} (hx : b.Contains x) :
    (b.left i q).Contains x ∨ (b.right i q).Contains x :=
  DiskCovering.Exact.Root.ClosedBox.ofRat_split_covers b.lo b.hi i q hx

abbrev QDBM (n : ℕ) := Fin n → Fin n → ℚ

def QDBM.real {n : ℕ} (M : QDBM n) : Fin n → Fin n → ℝ :=
  fun i j => (M i j : ℝ)

/-- The matrix convention is `x j - x i ≤ M i j`. -/
def QDBM.Contains {n : ℕ} (M : QDBM n) (x : Fin n → ℝ) : Prop :=
  DifferenceBounds M.real x

/-- Tightening matrix entries restricts the entire difference-bound domain. -/
theorem QDBM.contains_of_entrywise {n : ℕ} {source target : QDBM n}
    (h : ∀ i j, target i j ≤ source i j) {x : Fin n → ℝ}
    (hx : target.Contains x) : source.Contains x := by
  intro i j
  have hij : (target i j : ℝ) ≤ (source i j : ℝ) := by exact_mod_cast h i j
  exact (hx i j).trans hij

/-- The entries to and from the zero coordinate give bounds for every coordinate. -/
theorem QDBM.box_contains_of_zero {n : ℕ} {M : QDBM (n + 1)} {b : QBox (n + 1)}
    {x : Fin (n + 1) → ℝ} (hm : M.Contains x) (hz : x 0 = 0)
    (hbox : ∀ i, b.lo i ≤ -M i 0 ∧ M 0 i ≤ b.hi i) : b.Contains x := by
  intro i
  change (b.lo i : ℝ) ≤ x i ∧ x i ≤ (b.hi i : ℝ)
  have hl : 0 - x i ≤ (M i 0 : ℝ) := by simpa only [hz, QDBM.real] using hm i 0
  have hu : x i - 0 ≤ (M 0 i : ℝ) := by simpa only [hz, QDBM.real] using hm 0 i
  have hlo : (b.lo i : ℝ) ≤ -(M i 0 : ℝ) := by exact_mod_cast (hbox i).1
  have hhi : (M 0 i : ℝ) ≤ (b.hi i : ℝ) := by exact_mod_cast (hbox i).2
  constructor <;> linarith

structure ContractionSources (n : ℕ) where
  lowerSource : Fin n → Fin n
  upperSource : Fin n → Fin n

def contractionCheck {n : ℕ} (M : QDBM n) (old new : QBox n)
    (s : ContractionSources n) : Bool :=
  decide (∀ j,
    new.lo j ≤ old.lo (s.lowerSource j) - M j (s.lowerSource j) ∧
    old.hi (s.upperSource j) + M (s.upperSource j) j ≤ new.hi j)

/-- All feasible points survive a checked difference-bound contraction. -/
theorem contractionCheck_sound {n : ℕ} {M : QDBM n} {old new : QBox n}
    {s : ContractionSources n} (hc : contractionCheck M old new s = true)
    {x : Fin n → ℝ} (hm : M.Contains x) (hx : old.Contains x) :
    new.Contains x := by
  refine DiskCovering.Exact.Root.ClosedBox.contains_of_differenceRefines (raw := old.real) (M := M.real) ?_ hx hm
  have hh : ∀ j,
      new.lo j ≤ old.lo (s.lowerSource j) - M j (s.lowerSource j) ∧
      old.hi (s.upperSource j) + M (s.upperSource j) j ≤ new.hi j := by
    simpa only [contractionCheck, decide_eq_true_eq] using hc
  intro j
  exact ⟨Or.inr ⟨s.lowerSource j, by
      dsimp [QBox.real, DiskCovering.Exact.Root.ClosedBox.ofRat, QDBM.real]
      exact_mod_cast (hh j).1⟩,
    Or.inr ⟨s.upperSource j, by
      dsimp [QBox.real, DiskCovering.Exact.Root.ClosedBox.ofRat, QDBM.real]
      exact_mod_cast (hh j).2⟩⟩

/-- A genuinely finite tree.  Backward pointers and missing children cannot be
represented.  `bounds` is the contracted box at the node, not its parent box. -/
inductive ClosedTree (n : ℕ) (L : Type*) where
  | leaf (bounds : QBox n) (sources : ContractionSources n) (label : L)
  | split (bounds : QBox n) (sources : ContractionSources n)
      (axis : Fin n) (cut : ℚ) (left right : ClosedTree n L)
  | empty (bounds : QBox n) (sources : ContractionSources n) (axis : Fin n)

def ClosedTree.nodeCount {n : ℕ} {L : Type*} : ClosedTree n L → ℕ
  | .leaf _ _ _ => 1
  | .split _ _ _ _ left right => 1 + left.nodeCount + right.nodeCount
  | .empty _ _ _ => 1

def ClosedTree.splitCount {n : ℕ} {L : Type*} : ClosedTree n L → ℕ
  | .leaf _ _ _ => 0
  | .split _ _ _ _ left right => 1 + left.splitCount + right.splitCount
  | .empty _ _ _ => 0

def ClosedTree.countLeaves {n : ℕ} {L : Type*} (p : L → Bool) : ClosedTree n L → ℕ
  | .leaf _ _ label => if p label then 1 else 0
  | .split _ _ _ _ left right => left.countLeaves p + right.countLeaves p
  | .empty _ _ _ => 0

def ClosedTree.HasLeaf {n : ℕ} {L : Type*} (label : L) : ClosedTree n L → Prop
  | .leaf _ _ l => l = label
  | .split _ _ _ _ left right => left.HasLeaf label ∨ right.HasLeaf label
  | .empty _ _ _ => False

def ClosedTree.check {n : ℕ} {L : Type*} (M : QDBM n)
    (leafCheck : QBox n → L → Bool) (incoming : QBox n) : ClosedTree n L → Bool
  | .leaf b s l => contractionCheck M incoming b s && leafCheck b l
  | .split b s i q left right =>
      contractionCheck M incoming b s &&
        left.check M leafCheck (b.left i q) && right.check M leafCheck (b.right i q)
  | .empty b s i => contractionCheck M incoming b s && decide (b.hi i < b.lo i)

/-- Interpret the checked boxes and the original leaf labels as a semantic
forest. Each narrowing is valid on the same difference-bound domain. -/
private theorem ClosedTree.checkedForest {n : ℕ} {L : Type*}
    (tree : ClosedTree n L) (M : QDBM n) (leafCheck : QBox n → L → Bool)
    (P : (Fin n → ℝ) → Prop)
    (leafSound : ∀ b l, tree.HasLeaf l → leafCheck b l = true →
      ∀ x, P x → b.Contains x → False)
    (incoming : QBox n) (hc : tree.check M leafCheck incoming = true) :
    ∃ forest : BoxForest n L M.Contains incoming.real,
      forest.ForallLeaves (fun _ box => ∀ x, box.Contains x → P x → False) := by
  induction tree generalizing incoming with
  | leaf b s l =>
      have hh : contractionCheck M incoming b s = true ∧ leafCheck b l = true := by
        simpa only [ClosedTree.check, Bool.and_eq_true] using hc
      exact ⟨.tighten (fun _ hm hx => contractionCheck_sound hh.1 hm hx) (.leaf l),
        fun x hx hp => leafSound b l rfl hh.2 x hp hx⟩
  | split b s i q left right ihl ihr =>
      have hh : (contractionCheck M incoming b s = true ∧
          left.check M leafCheck (b.left i q) = true) ∧
          right.check M leafCheck (b.right i q) = true := by
        simpa only [ClosedTree.check, Bool.and_eq_true] using hc
      have leftChecked := ihl (fun b l hl => leafSound b l (Or.inl hl)) (b.left i q) hh.1.2
      have rightChecked := ihr (fun b l hr => leafSound b l (Or.inr hr)) (b.right i q) hh.2
      obtain ⟨leftForest, hleft⟩ : ∃ forest : BoxForest n L M.Contains (b.real.left i q),
          forest.ForallLeaves (fun _ box => ∀ x, box.Contains x → P x → False) := by
        have hb : (b.left i q).real = b.real.left i q := DiskCovering.Exact.Root.ClosedBox.ofRat_left b.lo b.hi i q
        rw [← hb]
        exact leftChecked
      obtain ⟨rightForest, hright⟩ : ∃ forest : BoxForest n L M.Contains (b.real.right i q),
          forest.ForallLeaves (fun _ box => ∀ x, box.Contains x → P x → False) := by
        have hb : (b.right i q).real = b.real.right i q := DiskCovering.Exact.Root.ClosedBox.ofRat_right b.lo b.hi i q
        rw [← hb]
        exact rightChecked
      exact ⟨.tighten (fun _ hm hx => contractionCheck_sound hh.1.1 hm hx)
        (.split i q leftForest rightForest), ⟨hleft, hright⟩⟩
  | empty b s i =>
      have hh : contractionCheck M incoming b s = true ∧ b.hi i < b.lo i := by
        simpa only [ClosedTree.check, Bool.and_eq_true, decide_eq_true_eq] using hc
      have hrev : (b.hi i : ℝ) < (b.lo i : ℝ) := by exact_mod_cast hh.2
      exact ⟨.tighten (fun _ hm hx => contractionCheck_sound hh.1 hm hx)
        (.empty (b.real.empty_of_reversed i hrev)), trivial⟩

/-- Exclude the entire incoming box using the common closed-forest induction. -/
theorem ClosedTree.excludes_of_check {n : ℕ} {L : Type*}
    (tree : ClosedTree n L) (M : QDBM n) (leafCheck : QBox n → L → Bool)
    (P : (Fin n → ℝ) → Prop)
    (leafSound : ∀ b l, tree.HasLeaf l → leafCheck b l = true →
      ∀ x, P x → b.Contains x → False)
    (incoming : QBox n) (hc : tree.check M leafCheck incoming = true)
    (x : Fin n → ℝ) (hp : P x) (hm : M.Contains x)
    (hx : incoming.Contains x) : False := by
  obtain ⟨forest, leaves⟩ := tree.checkedForest M leafCheck P leafSound incoming hc
  exact forest.excludes leaves x hx hp hm

end DiskCovering.N18.Lower.Exact.RationalBoxTree
