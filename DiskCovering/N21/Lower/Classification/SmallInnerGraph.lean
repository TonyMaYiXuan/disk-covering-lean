module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

@[expose] public section

/-!
Pure finite completeness of the five possible small inner graphs.
An untrusted certificate supplies only a binary decision tree. Both
values of every chosen edge occur. Every discarded leaf is checked
against one explicit necessary property of the actual inner graph.
-/

namespace DiskCovering.N21.Lower.Classification.SmallInnerGraph

open scoped BigOperators

abbrev Graph (n : ℕ) := Fin n → Fin n → Bool
abbrev Triangle (n : ℕ) := Finset (Fin n)

def boundaryDir {n : ℕ} (k : ℕ) (i j : Fin n) : Prop :=
  i.val < k ∧ j.val = (i.val+1)%k

def boundaryPair {n : ℕ} (k : ℕ) (i j : Fin n) : Prop :=
  boundaryDir k i j ∨ boundaryDir k j i

instance {n : ℕ} (k : ℕ) (i j : Fin n) : Decidable (boundaryDir k i j) := by
  unfold boundaryDir
  infer_instance

instance {n : ℕ} (k : ℕ) (i j : Fin n) : Decidable (boundaryPair k i j) := by
  unfold boundaryPair
  infer_instance

def neighbors {n : ℕ} (G : Graph n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => G i j=true

def common {n : ℕ} (G : Graph n) (i j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => G i v=true ∧ G j v=true

def target {n : ℕ} (k : ℕ) (i j : Fin n) : ℕ :=
  if boundaryPair k i j then 1 else 2

def triangles {n : ℕ} (G : Graph n) : Finset (Triangle n) :=
  (Finset.univ.powersetCard 3).filter fun T =>
    ∀ i ∈ T, ∀ j ∈ T, i ≠ j → G i j=true

/-- Positive orientation of the increasing triple a<b<c:
a→b, b→c, c→a. This definition also gives zero on nonedges. -/
def forward {n : ℕ} (T : Triangle n) (i j : Fin n) : Prop :=
  ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T,
    a.val < b.val ∧ b.val < c.val ∧
      ((i=a ∧ j=b) ∨ (i=b ∧ j=c) ∨ (i=c ∧ j=a))

def increasingCycle {n : ℕ} (i j a b c : Fin n) : Prop :=
  a.val < b.val ∧ b.val < c.val ∧
    ((i = a ∧ j = b) ∨ (i = b ∧ j = c) ∨ (i = c ∧ j = a))

instance {n : ℕ} (i j a b c : Fin n) :
    Decidable (increasingCycle i j a b c) := by
  unfold increasingCycle
  infer_instance

instance {n : ℕ} (T : Triangle n) (i j : Fin n) : Decidable (forward T i j) := by
  change Decidable (∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, increasingCycle i j a b c)
  letI (a b : Fin n) : Decidable (∃ c ∈ T, increasingCycle i j a b c) :=
    Finset.decidableExistsAndFinset
  letI (a : Fin n) : Decidable (∃ b ∈ T, ∃ c ∈ T, increasingCycle i j a b c) :=
    Finset.decidableExistsAndFinset
  exact Finset.decidableExistsAndFinset

def coeff {n : ℕ} (T : Triangle n) (i j : Fin n) : ℤ :=
  (if forward T i j then 1 else 0)-(if forward T j i then 1 else 0)

def boundaryTarget {n : ℕ} (k : ℕ) (i j : Fin n) : ℤ :=
  (if boundaryDir k i j then 1 else 0)-(if boundaryDir k j i then 1 else 0)

set_option maxHeartbeats 0 in
/-- Every directed three-cycle is one of the two orientations of its
sorted triangle. The finite bound is the actual largest inner graph;
the statement quantifies over all labels and both tested edge endpoints. -/
theorem triangle_cycle_coeff {n : ℕ} (hn : n ≤ 9)
    (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ∃ sign : Bool, ∀ i j : Fin n,
      ((if (i,j) ∈ ({(a,b),(b,c),(c,a)} : Finset (Fin n × Fin n)) then 1 else 0) -
        (if (j,i) ∈ ({(a,b),(b,c),(c,a)} : Finset (Fin n × Fin n)) then 1 else 0) : ℤ) =
        if sign then coeff {a,b,c} i j else -coeff {a,b,c} i j := by
  have h : ∀ (m : Fin 10) (a b c : Fin m.val),
      a ≠ b → b ≠ c → c ≠ a →
      ∃ sign : Bool, ∀ i j : Fin m.val,
        ((if (i,j) ∈ ({(a,b),(b,c),(c,a)} : Finset (Fin m.val × Fin m.val)) then 1 else 0) -
          (if (j,i) ∈ ({(a,b),(b,c),(c,a)} : Finset (Fin m.val × Fin m.val)) then 1 else 0) : ℤ) =
          if sign then coeff {a,b,c} i j else -coeff {a,b,c} i j := by
    native_decide
  exact h ⟨n,by omega⟩ a b c hab hbc hca

/-- A choice of positive/negative orientation for each actual clique,
with the actual directed cycle as its integral boundary. -/
def OrientedFaces {n : ℕ} (k : ℕ) (faces : Finset (Triangle n))
    (coefficient : Triangle n → Fin n → Fin n → ℤ) : Prop :=
  ∃ S ∈ faces.powerset,
    ∀ i j : Fin n,
      (∑ T ∈ faces, if T ∈ S then coefficient T i j else -coefficient T i j) =
        boundaryTarget k i j

instance {n : ℕ} (k : ℕ) (faces : Finset (Triangle n))
    (coefficient : Triangle n → Fin n → Fin n → ℤ) :
    Decidable (OrientedFaces k faces coefficient) := by
  unfold OrientedFaces
  -- Traverse subsets of the actual face family.  Inferring a generic
  -- Fintype existential here would enumerate all finite families of all
  -- subsets of Fin n, rather than the at most 2^10 orientations tested
  -- by the actual rejection leaves.
  exact Finset.decidableExistsAndFinset

def Oriented {n : ℕ} (k : ℕ) (G : Graph n) : Prop :=
  OrientedFaces k (triangles G) coeff

private def coeffData {n : ℕ} (T : Triangle n) : Array (Array ℤ) :=
  Array.ofFn fun i : Fin n =>
    Array.ofFn fun j : Fin n => coeff T i j

private theorem coeffData_read {n : ℕ} (T : Triangle n) (i j : Fin n) :
    ((coeffData T).getD i.val #[]).getD j.val 0 = coeff T i j := by
  simp [coeffData]

private def coefficientLookup {n : ℕ} (entries : List (Triangle n × Array (Array ℤ))) :
    Triangle n → Fin n → Fin n → ℤ :=
  fun T i j =>
    match entries.lookup T with
    | some rows => (rows.getD i.val #[]).getD j.val 0
    | none => coeff T i j

private theorem coefficientLookup_eq {n : ℕ} (faces : List (Triangle n)) :
    coefficientLookup (faces.map fun T => (T, coeffData T)) = coeff := by
  funext T i j
  induction faces with
  | nil => rfl
  | cons f rest ih =>
      by_cases h : f = T
      · subst f
        simpa only [coefficientLookup, List.map_cons, List.lookup_cons_self] using
          coeffData_read T i j
      · have hne : (T == f) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
        simpa [coefficientLookup, List.lookup, hne] using ih

private def orientationCheck {n : ℕ} (k : ℕ) (G : Graph n) : Bool :=
  let faces := triangles G
  let ordered := ((List.finRange n).sublistsLen 3).filterMap fun labels =>
    let T := labels.toFinset
    if T ∈ faces then some T else none
  let entries := ordered.map fun T => (T, coeffData T)
  decide (OrientedFaces k faces (coefficientLookup entries))

instance {n : ℕ} (k : ℕ) (G : Graph n) : Decidable (Oriented k G) :=
  inferInstanceAs (Decidable (OrientedFaces k (triangles G) coeff))

private theorem orientationCheck_eq {n : ℕ} (k : ℕ) (G : Graph n) :
    orientationCheck k G = decide (Oriented k G) := by
  simp only [orientationCheck, coefficientLookup_eq, Oriented]
  rfl

def LinkConnected {n : ℕ} (G : Graph n) : Prop :=
  ∀ v : Fin n, ∀ S : Finset (Fin n),
    S ⊆ neighbors G v → S.Nonempty → S ≠ neighbors G v →
      ∃ x ∈ S, ∃ y ∈ neighbors G v \ S, G x y=true

structure Valid {n : ℕ} (k : ℕ) (extra : Bool) (G : Graph n) : Prop where
  symm : ∀ i j, G i j=G j i
  loop : ∀ i, G i i=false
  boundary : ∀ i j, boundaryDir k i j → G i j=true
  degree : ∀ i j, G i j=true → (common G i j).card=target k i j
  extra_degree : extra=true → ∀ v : Fin n, v.val=k → 2 ≤ (neighbors G v).card
  link : LinkConnected G
  oriented : Oriented k G

def FullWheel {n : ℕ} (k : ℕ) (G : Graph n) : Prop :=
  ∃ v : Fin n, v.val=k ∧ ∀ i : Fin n, i.val<k → G v i=true

def HasEar {n : ℕ} (k : ℕ) (G : Graph n) : Prop :=
  ∃ i j l : Fin n, boundaryDir k i j ∧ boundaryDir k j l ∧
    G i j=true ∧ G j l=true ∧ G i l=true

def Goal {n : ℕ} (k : ℕ) (extra : Bool) (G : Graph n) : Prop :=
  (triangles G).card=k-2+(if extra then 2 else 0) ∧
    (extra=true → FullWheel k G ∨ HasEar k G)

instance {n : ℕ} (k : ℕ) (extra : Bool) (G : Graph n) :
    Decidable (Goal k extra G) := by
  unfold Goal FullWheel HasEar
  infer_instance

def Extends {n : ℕ} (lo hi G : Graph n) : Prop :=
  (∀ i j, lo i j=true → G i j=true) ∧
  (∀ i j, G i j=true → hi i j=true)

def setEdge {n : ℕ} (G : Graph n) (i j : Fin n) (b : Bool) : Graph n :=
  fun u v => if (u=i ∧ v=j) ∨ (u=j ∧ v=i) then b else G u v

def initialLo {n : ℕ} (k : ℕ) : Graph n :=
  fun i j => decide (boundaryPair k i j)

def initialHi (n : ℕ) : Graph n :=
  fun i j => decide (i ≠ j)

theorem initial_extends {n k : ℕ} {extra : Bool} {G : Graph n}
    (hG : Valid k extra G) : Extends (initialLo k) (initialHi n) G := by
  constructor
  · intro i j h
    rcases of_decide_eq_true h with hij | hji
    · exact hG.boundary i j hij
    · rw [hG.symm]
      exact hG.boundary j i hji
  · intro i j h
    apply decide_eq_true
    intro hij
    subst j
    simp [hG.loop] at h

theorem common_mono {n : ℕ} {G H : Graph n}
    (h : ∀ i j, G i j=true → H i j=true) (i j : Fin n) :
    (common G i j).card ≤ (common H i j).card := by
  apply Finset.card_le_card
  intro v hv
  simp only [common,Finset.mem_filter,Finset.mem_univ,true_and] at hv ⊢
  exact ⟨h i v hv.1,h j v hv.2⟩

theorem neighbors_mono {n : ℕ} {G H : Graph n}
    (h : ∀ i j, G i j=true → H i j=true) (i : Fin n) :
    (neighbors G i).card ≤ (neighbors H i).card := by
  apply Finset.card_le_card
  intro v hv
  simp only [neighbors,Finset.mem_filter,Finset.mem_univ,true_and] at hv ⊢
  exact h i v hv

theorem closed_extends {n : ℕ} {lo hi G : Graph n}
    (h : Extends lo hi G) (hc : ∀ i j,lo i j=hi i j) : G=lo := by
  funext i j
  have h₁ := h.1 i j
  have h₂ := h.2 i j
  rw [← hc i j] at h₂
  cases hG : G i j <;> cases hL : lo i j <;> simp_all

theorem extends_yes {n : ℕ} {lo hi G : Graph n} {i j : Fin n}
    (h : Extends lo hi G) (hs : ∀ u v,G u v=G v u) (he : G i j=true) :
    Extends (setEdge lo i j true) hi G := by
  refine ⟨?_,h.2⟩
  intro u v huv
  by_cases hij : (u=i ∧ v=j) ∨ (u=j ∧ v=i)
  · rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact he
    · rw [hs u v]
      exact he
  · exact h.1 u v (by simpa only [setEdge,ite_eq_right hij] using huv)

theorem extends_no {n : ℕ} {lo hi G : Graph n} {i j : Fin n}
    (h : Extends lo hi G) (hs : ∀ u v,G u v=G v u) (he : G i j=false) :
    Extends lo (setEdge hi i j false) G := by
  refine ⟨h.1,?_⟩
  intro u v huv
  by_cases hij : (u=i ∧ v=j) ∨ (u=j ∧ v=i)
  · rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp_all
    · rw [hs u v,he] at huv
      contradiction
  · simpa only [setEdge,ite_eq_right hij] using h.2 u v huv

/-- Every branch retains both values, including values the external
generator thought were forced. Rejection nodes carry explicit witnesses. -/
inductive Tree (n : ℕ) where
  | incidence (i j : Fin n)
  | extra (v : Fin n)
  | goal
  | link (v : Fin n) (cut : Finset (Fin n))
  | orientation
  | split (i j : Fin n) (yes no : Tree n)
deriving Inhabited

def linkObstruction {n : ℕ} (G : Graph n) (v : Fin n) (S : Finset (Fin n)) : Prop :=
  S ⊆ neighbors G v ∧ S.Nonempty ∧ S ≠ neighbors G v ∧
    ∀ x ∈ S, ∀ y ∈ neighbors G v \ S, G x y=false

instance {n : ℕ} (G : Graph n) (v : Fin n) (S : Finset (Fin n)) :
    Decidable (linkObstruction G v S) := by
  unfold linkObstruction
  infer_instance

@[no_expose] def check {n : ℕ} (k : ℕ) (extra : Bool) (lo hi : Graph n) : Tree n → Bool
  | .incidence i j => decide (lo i j=true ∧
      ((common lo i j).card > target k i j ∨ (common hi i j).card < target k i j))
  | .extra v => decide (extra=true ∧ v.val=k ∧ (neighbors hi v).card<2)
  | .goal => decide ((∀ i j,lo i j=hi i j) ∧ Goal k extra lo)
  | .link v S => decide ((∀ i j,lo i j=hi i j) ∧ linkObstruction lo v S)
  | .orientation => decide (∀ i j,lo i j=hi i j) && !orientationCheck k lo
  | .split i j yes no =>
      check k extra (setEdge lo i j true) hi yes &&
        check k extra lo (setEdge hi i j false) no

theorem check_sound {n k : ℕ} {extra : Bool} (t : Tree n) :
    ∀ (lo hi G : Graph n), Extends lo hi G → Valid k extra G →
      check k extra lo hi t=true → Goal k extra G := by
  induction t with
  | incidence i j =>
      intro lo hi G h hG hc
      have hc := of_decide_eq_true hc
      have hd := hG.degree i j (h.1 i j hc.1)
      have hl := common_mono h.1 i j
      have hu := common_mono h.2 i j
      rcases hc.2 with hc | hc <;> omega
  | extra v =>
      intro lo hi G h hG hc
      have hc := of_decide_eq_true hc
      have hd := hG.extra_degree hc.1 v hc.2.1
      have hu := neighbors_mono h.2 v
      omega
  | goal =>
      intro lo hi G h hG hc
      have hc := of_decide_eq_true hc
      simpa only [closed_extends h hc.1] using hc.2
  | link v S =>
      intro lo hi G h hG hc
      have hc := of_decide_eq_true hc
      have he := closed_extends h hc.1
      rw [← he] at hc
      obtain ⟨x,hx,y,hy,hxy⟩ := hG.link v S hc.2.1 hc.2.2.1 hc.2.2.2.1
      have hn := hc.2.2.2.2 x hx y hy
      simp_all
  | orientation =>
      intro lo hi G h hG hc
      have hc : (∀ i j, lo i j = hi i j) ∧ ¬ Oriented k lo := by
        simpa only [check, orientationCheck_eq, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, decide_eq_false_iff_not] using hc
      exact False.elim (hc.2 (by simpa only [← closed_extends h hc.1] using hG.oriented))
  | split i j yes no ihyes ihno =>
      intro lo hi G h hG hc
      have hc : check k extra (setEdge lo i j true) hi yes=true ∧
          check k extra lo (setEdge hi i j false) no=true := by
        simpa only [check,Bool.and_eq_true] using hc
      cases he : G i j with
      | false =>
          exact ihno lo (setEdge hi i j false) G (extends_no h hG.symm he) hG hc.2
      | true =>
          exact ihyes (setEdge lo i j true) hi G (extends_yes h hG.symm he) hG hc.1

theorem complete {n k : ℕ} {extra : Bool} (t : Tree n)
    (hc : check k extra (initialLo k) (initialHi n) t=true)
    (G : Graph n) (hG : Valid k extra G) : Goal k extra G :=
  check_sound t _ _ G (initial_extends hG) hG hc

end DiskCovering.N21.Lower.Classification.SmallInnerGraph

