module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic

@[expose] public section

/-!
Root-face decomposition of a finite triangulated polygon.

The input is an unordered finite set of triangles on an ordered set of
boundary occurrences.  Its hypotheses are edge incidence and noncrossing,
not an assertion that it already has a recursive construction.  Occurrences
may subsequently be mapped to repeated physical labels; this is the reason
the statement also applies to a cut annulus.
-/

namespace DiskCovering.N23.Lower.Combinatorics.PolygonTriangulation

structure Triangle where
  first : Nat
  middle : Nat
  last : Nat
  deriving DecidableEq, Repr, Inhabited

def Triangle.edges (t : Triangle) : Finset (Nat × Nat) :=
  {(t.first,t.middle), (t.middle,t.last), (t.first,t.last)}

def Triangle.Ordered (a b : Nat) (t : Triangle) : Prop :=
  a ≤ t.first ∧ t.first < t.middle ∧ t.middle < t.last ∧ t.last ≤ b

instance (a b : Nat) (t : Triangle) : Decidable (t.Ordered a b) := by
  unfold Triangle.Ordered
  infer_instance

def Cross (e d : Nat × Nat) : Prop :=
  (e.1 < d.1 ∧ d.1 < e.2 ∧ e.2 < d.2) ∨
  (d.1 < e.1 ∧ e.1 < d.2 ∧ d.2 < e.2)

instance (e d : Nat × Nat) : Decidable (Cross e d) := by
  unfold Cross
  infer_instance

def incident (t : Triangle) (u v : Nat) : Prop := (u,v) ∈ t.edges

instance (t : Triangle) (u v : Nat) : Decidable (incident t u v) := by
  unfold incident
  infer_instance

def edgeCount (F : Finset Triangle) (u v : Nat) : Nat :=
  (F.filter (fun t => incident t u v)).card

def BoundaryEdge (a b u v : Nat) : Prop := u+1 = v ∨ (u = a ∧ v = b)

instance (a b u v : Nat) : Decidable (BoundaryEdge a b u v) := by
  unfold BoundaryEdge
  infer_instance

/-- An ordinary finite polygon triangulation, expressed without a peeling
order.  Intervals with at most two occurrences contain no triangles. -/
structure Triangulates (a b : Nat) (F : Finset Triangle) : Prop where
  ordered : ∀ t ∈ F, t.Ordered a b
  noncrossing : ∀ t ∈ F, ∀ s ∈ F, ∀ e ∈ t.edges, ∀ d ∈ s.edges, ¬ Cross e d
  boundary : a+1 < b → ∀ u v, a ≤ u → u < v → v ≤ b →
    BoundaryEdge a b u v → edgeCount F u v = 1
  internal : a+1 < b → ∀ u v, a ≤ u → u < v → v ≤ b →
    ¬ BoundaryEdge a b u v → edgeCount F u v = 0 ∨ edgeCount F u v = 2

theorem incident_iff (t : Triangle) (u v : Nat) :
    incident t u v ↔
      (u = t.first ∧ v = t.middle) ∨
      (u = t.middle ∧ v = t.last) ∨
      (u = t.first ∧ v = t.last) := by
  simp only [incident, Triangle.edges, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]

theorem incident_bounds {t : Triangle} {a b u v : Nat}
    (ht : t.Ordered a b) (hi : incident t u v) :
    a ≤ u ∧ u < v ∧ v ≤ b := by
  rcases ht with ⟨ha,h₁,h₂,hb⟩
  rcases (incident_iff t u v).mp hi with h | h | h <;>
    rcases h with ⟨rfl,rfl⟩ <;> omega

theorem incident_inside {t : Triangle} {u v : Nat}
    (ht : t.first < t.middle ∧ t.middle < t.last)
    (hi : incident t u v) : t.first ≤ u ∧ u < v ∧ v ≤ t.last :=
  incident_bounds ⟨le_rfl, ht.1, ht.2, le_rfl⟩ hi

theorem empty_of_short {a b : Nat} {F : Finset Triangle}
    (h : Triangulates a b F) (hshort : b ≤ a+1) : F = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have := h.ordered t ht
  dsimp [Triangle.Ordered] at this
  omega

theorem empty_triangulates (a b : Nat) (hshort : b ≤ a+1) :
    Triangulates a b ∅ := by
  refine ⟨by simp, by simp, ?_, ?_⟩ <;> intro hwide <;> omega

def leftFaces (F : Finset Triangle) (k : Nat) : Finset Triangle :=
  F.filter (fun t => t.last ≤ k)

def rightFaces (F : Finset Triangle) (k : Nat) : Finset Triangle :=
  F.filter (fun t => k ≤ t.first)

theorem left_right_disjoint {a b : Nat} {F : Finset Triangle}
    (h : Triangulates a b F) (k : Nat) :
    Disjoint (leftFaces F k) (rightFaces F k) := by
  apply Finset.disjoint_left.mpr
  intro t hl hr
  have hl' := Finset.mem_filter.mp hl
  have hr' := Finset.mem_filter.mp hr
  have ht := h.ordered t hl'.1
  dsimp [Triangle.Ordered] at ht
  omega

theorem root_not_left {a k b : Nat} {F : Finset Triangle} (hkb : k < b) :
    (⟨a,k,b⟩ : Triangle) ∉ leftFaces F k := by
  simp [leftFaces, hkb.not_ge]

theorem root_not_right {a k b : Nat} {F : Finset Triangle} (hak : a < k) :
    (⟨a,k,b⟩ : Triangle) ∉ rightFaces F k := by
  simp [rightFaces, hak.not_ge]

/-- The closing boundary edge has exactly one incident triangle. -/
theorem exists_root {a b : Nat} {F : Finset Triangle}
    (h : Triangulates a b F) (hwide : a+1 < b) :
    ∃ k, a < k ∧ k < b ∧ (⟨a,k,b⟩ : Triangle) ∈ F ∧
      ∀ t ∈ F, incident t a b → t = ⟨a,k,b⟩ := by
  have hc := h.boundary hwide a b le_rfl (by omega) le_rfl (Or.inr ⟨rfl,rfl⟩)
  obtain ⟨t,ht,hu⟩ := Finset.card_eq_one_iff_existsUnique.mp hc
  have htF := (Finset.mem_filter.mp ht).1
  have hti := (Finset.mem_filter.mp ht).2
  have hto := h.ordered t htF
  rcases hto with ⟨ha,h₁,h₂,hb⟩
  have hx : t.first = a ∧ t.last = b := by
    rcases (incident_iff t a b).mp hti with h | h | h <;> omega
  have he : t = ⟨a,t.middle,b⟩ := by
    cases t
    simp_all
  refine ⟨t.middle, by omega, by omega, he ▸ htF, ?_⟩
  intro s hs hi
  exact (hu s (Finset.mem_filter.mpr ⟨hs,hi⟩)).trans he

/-- Noncrossing with the two root sides forces every remaining face into
one closed interval.  Edge uniqueness handles the only exceptional case. -/
theorem root_face_partition {a k b : Nat} {F : Finset Triangle}
    (h : Triangulates a b F) (_hak : a < k) (_hkb : k < b)
    (hr : (⟨a,k,b⟩ : Triangle) ∈ F)
    (hu : ∀ t ∈ F, incident t a b → t = ⟨a,k,b⟩) :
    F = insert ⟨a,k,b⟩ (leftFaces F k ∪ rightFaces F k) := by
  apply Finset.ext
  intro t
  constructor
  · intro ht
    by_cases hl : t.last ≤ k
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨ht,hl⟩))
    by_cases hr' : k ≤ t.first
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨ht,hr'⟩))
    have ho := h.ordered t ht
    rcases ho with ⟨ha,h₁,h₂,hb⟩
    have htk : t.first < k := by omega
    have hkt : k < t.last := by omega
    have he : (t.first,t.last) ∈ t.edges := by simp [Triangle.edges]
    have hx : t.first = a := by
      by_contra hne
      have hac : a < t.first := by omega
      have hno := h.noncrossing ⟨a,k,b⟩ hr t ht (a,k)
        (by simp [Triangle.edges]) (t.first,t.last) he
      exact hno (Or.inl ⟨hac,htk,hkt⟩)
    have hz : t.last = b := by
      by_contra hne
      have hcb : t.last < b := by omega
      have hno := h.noncrossing t ht ⟨a,k,b⟩ hr (t.first,t.last) he
        (k,b) (by simp [Triangle.edges])
      exact hno (Or.inl ⟨htk,hkt,hcb⟩)
    have hi : incident t a b := by simp [incident, Triangle.edges, hx, hz]
    exact Finset.mem_insert.mpr (Or.inl (hu t ht hi))
  · intro ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hr
    rcases Finset.mem_union.mp ht with ht | ht <;>
      exact (Finset.mem_filter.mp ht).1

private theorem no_right_incident {a k b u v : Nat} {F : Finset Triangle}
    (h : Triangulates a b F) (huv : u < v) (hvk : v ≤ k) :
    (rightFaces F k).filter (fun t => incident t u v) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have h₁ := Finset.mem_filter.mp ht
  have h₂ := Finset.mem_filter.mp h₁.1
  have ho := h.ordered t h₂.1
  have hi := incident_inside ⟨ho.2.1,ho.2.2.1⟩ h₁.2
  omega

private theorem no_left_incident {a k b u v : Nat} {F : Finset Triangle}
    (h : Triangulates a b F) (huv : u < v) (hku : k ≤ u) :
    (leftFaces F k).filter (fun t => incident t u v) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have h₁ := Finset.mem_filter.mp ht
  have h₂ := Finset.mem_filter.mp h₁.1
  have ho := h.ordered t h₂.1
  have hi := incident_inside ⟨ho.2.1,ho.2.2.1⟩ h₁.2
  omega

private theorem count_left {a k b u v : Nat} {F : Finset Triangle}
    (h : Triangulates a b F) (hkb : k < b) (huv : u < v) (hvk : v ≤ k)
    (hp : F = insert ⟨a,k,b⟩ (leftFaces F k ∪ rightFaces F k)) :
    edgeCount F u v = edgeCount (leftFaces F k) u v +
      if incident ⟨a,k,b⟩ u v then 1 else 0 := by
  have hzero := no_right_incident h huv hvk
  have hn : (⟨a,k,b⟩ : Triangle) ∉
      (leftFaces F k).filter (fun t => incident t u v) := by
    intro hh
    exact root_not_left hkb (Finset.mem_filter.mp hh).1
  conv_lhs => unfold edgeCount; rw [hp, Finset.filter_insert, Finset.filter_union, hzero]
  by_cases hi : incident ⟨a,k,b⟩ u v <;> simp [hi, edgeCount, hn]

private theorem count_right {a k b u v : Nat} {F : Finset Triangle}
    (h : Triangulates a b F) (hak : a < k) (huv : u < v) (hku : k ≤ u)
    (hp : F = insert ⟨a,k,b⟩ (leftFaces F k ∪ rightFaces F k)) :
    edgeCount F u v = edgeCount (rightFaces F k) u v +
      if incident ⟨a,k,b⟩ u v then 1 else 0 := by
  have hzero := no_left_incident h huv hku
  have hn : (⟨a,k,b⟩ : Triangle) ∉
      (rightFaces F k).filter (fun t => incident t u v) := by
    intro hh
    exact root_not_right hak (Finset.mem_filter.mp hh).1
  conv_lhs => unfold edgeCount; rw [hp, Finset.filter_insert, Finset.filter_union, hzero]
  by_cases hi : incident ⟨a,k,b⟩ u v <;> simp [hi, edgeCount, hn]

theorem left_triangulates {a k b : Nat} {F : Finset Triangle}
    (h : Triangulates a b F) (hak : a < k) (hkb : k < b)
    (hr : (⟨a,k,b⟩ : Triangle) ∈ F)
    (hp : F = insert ⟨a,k,b⟩ (leftFaces F k ∪ rightFaces F k)) :
    Triangulates a k (leftFaces F k) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    have hm := Finset.mem_filter.mp ht
    have ho := h.ordered t hm.1
    exact ⟨ho.1,ho.2.1,ho.2.2.1,hm.2⟩
  · intro t ht s hs e he d hd
    exact h.noncrossing t (Finset.mem_filter.mp ht).1 s
      (Finset.mem_filter.mp hs).1 e he d hd
  · intro hwide u v hau huv hvk hbnd
    have hcount := count_left h hkb huv hvk hp
    have hri : incident ⟨a,k,b⟩ u v ↔ u = a ∧ v = k := by
      rw [incident_iff]
      dsimp only [Triangle.first, Triangle.middle, Triangle.last]
      omega
    rcases hbnd with hadj | ⟨rfl,rfl⟩
    · have hnot : ¬ incident ⟨a,k,b⟩ u v := by rw [hri]; omega
      have hpar := h.boundary (by omega) u v hau huv (by omega) (Or.inl hadj)
      simp only [hnot, ↓reduceIte, Nat.add_zero] at hcount
      omega
    · have hpar := h.internal (by omega) u v le_rfl hak hkb.le
        (by unfold BoundaryEdge; omega)
      have hi : incident ⟨u,v,b⟩ u v := by simp [incident, Triangle.edges]
      simp only [hi, ↓reduceIte] at hcount
      omega
  · intro hwide u v hau huv hvk hbnd
    have hcount := count_left h hkb huv hvk hp
    have hnot : ¬ incident ⟨a,k,b⟩ u v := by
      rw [incident_iff]
      dsimp only [Triangle.first, Triangle.middle, Triangle.last]
      unfold BoundaryEdge at hbnd
      omega
    have hpar := h.internal (by omega) u v hau huv (by omega)
      (by unfold BoundaryEdge at *; omega)
    simp only [hnot, ↓reduceIte, Nat.add_zero] at hcount
    simpa only [hcount] using hpar

theorem right_triangulates {a k b : Nat} {F : Finset Triangle}
    (h : Triangulates a b F) (hak : a < k) (hkb : k < b)
    (hr : (⟨a,k,b⟩ : Triangle) ∈ F)
    (hp : F = insert ⟨a,k,b⟩ (leftFaces F k ∪ rightFaces F k)) :
    Triangulates k b (rightFaces F k) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    have hm := Finset.mem_filter.mp ht
    have ho := h.ordered t hm.1
    exact ⟨hm.2,ho.2.1,ho.2.2.1,ho.2.2.2⟩
  · intro t ht s hs e he d hd
    exact h.noncrossing t (Finset.mem_filter.mp ht).1 s
      (Finset.mem_filter.mp hs).1 e he d hd
  · intro hwide u v hku huv hvb hbnd
    have hcount := count_right h hak huv hku hp
    have hri : incident ⟨a,k,b⟩ u v ↔ u = k ∧ v = b := by
      rw [incident_iff]
      dsimp only [Triangle.first, Triangle.middle, Triangle.last]
      omega
    rcases hbnd with hadj | ⟨rfl,rfl⟩
    · have hnot : ¬ incident ⟨a,k,b⟩ u v := by rw [hri]; omega
      have hpar := h.boundary (by omega) u v (by omega) huv hvb (Or.inl hadj)
      simp only [hnot, ↓reduceIte, Nat.add_zero] at hcount
      omega
    · have hpar := h.internal (by omega) u v hak.le hkb le_rfl
        (by unfold BoundaryEdge; omega)
      have hi : incident ⟨a,u,v⟩ u v := by simp [incident, Triangle.edges]
      simp only [hi, ↓reduceIte] at hcount
      omega
  · intro hwide u v hku huv hvb hbnd
    have hcount := count_right h hak huv hku hp
    have hnot : ¬ incident ⟨a,k,b⟩ u v := by
      rw [incident_iff]
      dsimp only [Triangle.first, Triangle.middle, Triangle.last]
      unfold BoundaryEdge at hbnd
      omega
    have hpar := h.internal (by omega) u v (by omega) huv hvb
      (by unfold BoundaryEdge at *; omega)
    simp only [hnot, ↓reduceIte, Nat.add_zero] at hcount
    simpa only [hcount] using hpar

/-- Complete root-face splitting, derived from finite incidence and
noncrossing.  The two smaller inputs retain every original face exactly. -/
theorem split {a b : Nat} {F : Finset Triangle}
    (h : Triangulates a b F) (hwide : a+1 < b) :
    ∃ k, a < k ∧ k < b ∧
      Triangulates a k (leftFaces F k) ∧
      Triangulates k b (rightFaces F k) ∧
      F = insert ⟨a,k,b⟩ (leftFaces F k ∪ rightFaces F k) := by
  obtain ⟨k,hak,hkb,hr,hu⟩ := exists_root h hwide
  have hp := root_face_partition h hak hkb hr hu
  exact ⟨k,hak,hkb,left_triangulates h hak hkb hr hp,
    right_triangulates h hak hkb hr hp,hp⟩

theorem cross_symm (e d : Nat × Nat) : Cross e d ↔ Cross d e := by
  unfold Cross
  exact or_comm

private theorem outside_count_zero {a b u v : Nat} {F : Finset Triangle}
    (h : Triangulates a b F) (hout : u < a ∨ b < v) : edgeCount F u v = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have hm := Finset.mem_filter.mp ht
  have hb := incident_bounds (h.ordered t hm.1) hm.2
  omega

private theorem glue_disjoint {a k b : Nat} {L R : Finset Triangle}
    (hl : Triangulates a k L) (hr : Triangulates k b R) : Disjoint L R := by
  apply Finset.disjoint_left.mpr
  intro t ht hs
  have h₁ := hl.ordered t ht
  have h₂ := hr.ordered t hs
  dsimp [Triangle.Ordered] at h₁ h₂
  omega

private theorem glue_root_not_mem {a k b : Nat} {L R : Finset Triangle}
    (hak : a < k) (hkb : k < b)
    (hl : Triangulates a k L) (hr : Triangulates k b R) :
    (⟨a,k,b⟩ : Triangle) ∉ L ∪ R := by
  intro hm
  rcases Finset.mem_union.mp hm with hm | hm
  · have ho := hl.ordered ⟨a,k,b⟩ hm
    dsimp [Triangle.Ordered] at ho
    omega
  · have ho := hr.ordered ⟨a,k,b⟩ hm
    dsimp [Triangle.Ordered] at ho
    omega

private theorem glue_count {a k b u v : Nat} {L R : Finset Triangle}
    (hak : a < k) (hkb : k < b)
    (hl : Triangulates a k L) (hr : Triangulates k b R) :
    edgeCount (insert ⟨a,k,b⟩ (L ∪ R)) u v =
      edgeCount L u v + edgeCount R u v +
        if incident ⟨a,k,b⟩ u v then 1 else 0 := by
  have hd : Disjoint (L.filter (fun t => incident t u v))
      (R.filter (fun t => incident t u v)) :=
    (glue_disjoint hl hr).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hn : (⟨a,k,b⟩ : Triangle) ∉
      (L.filter (fun t => incident t u v)) ∪
      (R.filter (fun t => incident t u v)) := by
    intro hm
    apply glue_root_not_mem hak hkb hl hr
    rcases Finset.mem_union.mp hm with hm | hm
    · exact Finset.mem_union_left _ (Finset.mem_filter.mp hm).1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mp hm).1
  unfold edgeCount
  rw [Finset.filter_insert, Finset.filter_union]
  by_cases hi : incident ⟨a,k,b⟩ u v <;>
    simp [hi, hn, Finset.card_union_of_disjoint hd]

private theorem no_cross_root_left {a k b : Nat} {t : Triangle}
    (_hak : a < k) (hkb : k < b) (ht : t.Ordered a k)
    {e d : Nat × Nat} (he : e ∈ (⟨a,k,b⟩ : Triangle).edges)
    (hd : d ∈ t.edges) : ¬ Cross e d := by
  have hdb := incident_bounds ht hd
  simp only [Triangle.edges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> unfold Cross <;> dsimp at * <;> omega

private theorem no_cross_root_right {a k b : Nat} {t : Triangle}
    (hak : a < k) (_hkb : k < b) (ht : t.Ordered k b)
    {e d : Nat × Nat} (he : e ∈ (⟨a,k,b⟩ : Triangle).edges)
    (hd : d ∈ t.edges) : ¬ Cross e d := by
  have hdb := incident_bounds ht hd
  simp only [Triangle.edges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> unfold Cross <;> dsimp at * <;> omega

private theorem no_cross_left_right {a k b : Nat} {t s : Triangle}
    (ht : t.Ordered a k) (hs : s.Ordered k b)
    {e d : Nat × Nat} (he : e ∈ t.edges) (hd : d ∈ s.edges) : ¬ Cross e d := by
  have heb := incident_bounds ht he
  have hdb := incident_bounds hs hd
  unfold Cross
  omega

private theorem glue_incidence {a k b u v : Nat} {L R : Finset Triangle}
    (hak : a < k) (hkb : k < b)
    (hl : Triangulates a k L) (hr : Triangulates k b R)
    (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b) :
    (BoundaryEdge a b u v → edgeCount (insert ⟨a,k,b⟩ (L ∪ R)) u v = 1) ∧
    (¬ BoundaryEdge a b u v →
      edgeCount (insert ⟨a,k,b⟩ (L ∪ R)) u v = 0 ∨
      edgeCount (insert ⟨a,k,b⟩ (L ∪ R)) u v = 2) := by
  have hc := glue_count (u := u) (v := v) hak hkb hl hr
  by_cases hleft : v ≤ k
  · have hz := outside_count_zero hr (u := u) (v := v) (Or.inl (by omega))
    have hi : incident ⟨a,k,b⟩ u v ↔ u = a ∧ v = k := by
      rw [incident_iff]
      dsimp only [Triangle.first, Triangle.middle, Triangle.last]
      omega
    by_cases hshort : k ≤ a+1
    · have he := empty_of_short hl hshort
      have heq : u = a ∧ v = k := by omega
      have hi' := hi.mpr heq
      have hzl : edgeCount L u v = 0 := by rw [he]; simp [edgeCount]
      have hone : edgeCount (insert ⟨a,k,b⟩ (L ∪ R)) u v = 1 := by
        simpa only [hzl,hz,hi',↓reduceIte,Nat.zero_add] using hc
      have hbnd : BoundaryEdge a b u v := Or.inl (by omega)
      exact ⟨fun _ => hone, fun hh => False.elim (hh hbnd)⟩
    · have hw : a+1 < k := by omega
      by_cases heq : u = a ∧ v = k
      · have hbnd : BoundaryEdge a k u v := Or.inr heq
        have hlocal := hl.boundary hw u v hau huv hleft hbnd
        have hi' := hi.mpr heq
        have htwo : edgeCount (insert ⟨a,k,b⟩ (L ∪ R)) u v = 2 := by
          simp only [hlocal,hz,hi',↓reduceIte] at hc
          omega
        have hn : ¬ BoundaryEdge a b u v := by unfold BoundaryEdge; omega
        exact ⟨fun hh => False.elim (hn hh), fun _ => Or.inr htwo⟩
      · have hn : ¬ incident ⟨a,k,b⟩ u v := fun hh => heq (hi.mp hh)
        have he : edgeCount (insert ⟨a,k,b⟩ (L ∪ R)) u v = edgeCount L u v := by
          simpa only [hz,hn,↓reduceIte,Nat.add_zero] using hc
        have hbnd : BoundaryEdge a b u v ↔ BoundaryEdge a k u v := by
          unfold BoundaryEdge
          omega
        refine ⟨?_,?_⟩
        · intro hh
          rw [he]
          exact hl.boundary hw u v hau huv hleft (hbnd.mp hh)
        · intro hh
          rw [he]
          exact hl.internal hw u v hau huv hleft (fun hh' => hh (hbnd.mpr hh'))
  · by_cases hright : k ≤ u
    · have hz := outside_count_zero hl (u := u) (v := v) (Or.inr (by omega))
      have hi : incident ⟨a,k,b⟩ u v ↔ u = k ∧ v = b := by
        rw [incident_iff]
        dsimp only [Triangle.first, Triangle.middle, Triangle.last]
        omega
      by_cases hshort : b ≤ k+1
      · have he := empty_of_short hr hshort
        have heq : u = k ∧ v = b := by omega
        have hi' := hi.mpr heq
        have hzr : edgeCount R u v = 0 := by rw [he]; simp [edgeCount]
        have hone : edgeCount (insert ⟨a,k,b⟩ (L ∪ R)) u v = 1 := by
          simpa only [hz,hzr,hi',↓reduceIte,Nat.zero_add] using hc
        have hbnd : BoundaryEdge a b u v := Or.inl (by omega)
        exact ⟨fun _ => hone, fun hh => False.elim (hh hbnd)⟩
      · have hw : k+1 < b := by omega
        by_cases heq : u = k ∧ v = b
        · have hbnd : BoundaryEdge k b u v := Or.inr heq
          have hlocal := hr.boundary hw u v hright huv hvb hbnd
          have hi' := hi.mpr heq
          have htwo : edgeCount (insert ⟨a,k,b⟩ (L ∪ R)) u v = 2 := by
            simp only [hlocal,hz,hi',↓reduceIte] at hc
            omega
          have hn : ¬ BoundaryEdge a b u v := by unfold BoundaryEdge; omega
          exact ⟨fun hh => False.elim (hn hh), fun _ => Or.inr htwo⟩
        · have hn : ¬ incident ⟨a,k,b⟩ u v := fun hh => heq (hi.mp hh)
          have he : edgeCount (insert ⟨a,k,b⟩ (L ∪ R)) u v = edgeCount R u v := by
            simpa only [hz,hn,↓reduceIte,Nat.zero_add,Nat.add_zero] using hc
          have hbnd : BoundaryEdge a b u v ↔ BoundaryEdge k b u v := by
            unfold BoundaryEdge
            omega
          refine ⟨?_,?_⟩
          · intro hh
            rw [he]
            exact hr.boundary hw u v hright huv hvb (hbnd.mp hh)
          · intro hh
            rw [he]
            exact hr.internal hw u v hright huv hvb (fun hh' => hh (hbnd.mpr hh'))
    · have hzl := outside_count_zero hl (u := u) (v := v) (Or.inr (by omega))
      have hzr := outside_count_zero hr (u := u) (v := v) (Or.inl (by omega))
      have hi : incident ⟨a,k,b⟩ u v ↔ u = a ∧ v = b := by
        rw [incident_iff]
        dsimp only [Triangle.first, Triangle.middle, Triangle.last]
        omega
      by_cases heq : u = a ∧ v = b
      · have hi' := hi.mpr heq
        have hone : edgeCount (insert ⟨a,k,b⟩ (L ∪ R)) u v = 1 := by
          simpa only [hzl,hzr,hi',↓reduceIte,Nat.zero_add] using hc
        have hbnd : BoundaryEdge a b u v := Or.inr heq
        exact ⟨fun _ => hone, fun hh => False.elim (hh hbnd)⟩
      · have hn : ¬ incident ⟨a,k,b⟩ u v := fun hh => heq (hi.mp hh)
        have hzero : edgeCount (insert ⟨a,k,b⟩ (L ∪ R)) u v = 0 := by
          simpa only [hzl,hzr,hn,↓reduceIte,Nat.zero_add] using hc
        have hbnd : ¬ BoundaryEdge a b u v := by unfold BoundaryEdge; omega
        exact ⟨fun hh => False.elim (hbnd hh), fun _ => Or.inl hzero⟩

/-- Gluing the two interval triangulations to the root face gives exactly
the incidence and noncrossing conditions used as input to `split`. -/
theorem glue {a k b : Nat} {L R : Finset Triangle}
    (hak : a < k) (hkb : k < b)
    (hl : Triangulates a k L) (hr : Triangulates k b R) :
    Triangulates a b (insert ⟨a,k,b⟩ (L ∪ R)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨le_rfl,hak,hkb,le_rfl⟩
    rcases Finset.mem_union.mp ht with ht | ht
    · have ho := hl.ordered t ht
      exact ⟨ho.1,ho.2.1,ho.2.2.1,ho.2.2.2.trans hkb.le⟩
    · have ho := hr.ordered t ht
      exact ⟨hak.le.trans ho.1,ho.2.1,ho.2.2.1,ho.2.2.2⟩
  · intro t ht s hs e he d hd
    rcases Finset.mem_insert.mp ht with rfl | ht
    · rcases Finset.mem_insert.mp hs with rfl | hs
      · simp only [Triangle.edges, Finset.mem_insert, Finset.mem_singleton] at he hd
        rcases he with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
          unfold Cross <;> dsimp <;> omega
      · rcases Finset.mem_union.mp hs with hs | hs
        · exact no_cross_root_left hak hkb (hl.ordered s hs) he hd
        · exact no_cross_root_right hak hkb (hr.ordered s hs) he hd
    · rcases Finset.mem_insert.mp hs with rfl | hs
      · rw [cross_symm]
        rcases Finset.mem_union.mp ht with ht | ht
        · exact no_cross_root_left hak hkb (hl.ordered t ht) hd he
        · exact no_cross_root_right hak hkb (hr.ordered t ht) hd he
      · rcases Finset.mem_union.mp ht with ht | ht <;>
          rcases Finset.mem_union.mp hs with hs | hs
        · exact hl.noncrossing t ht s hs e he d hd
        · exact no_cross_left_right (hl.ordered t ht) (hr.ordered s hs) he hd
        · rw [cross_symm]
          exact no_cross_left_right (hl.ordered s hs) (hr.ordered t ht) hd he
        · exact hr.noncrossing t ht s hs e he d hd
  · intro _ u v hau huv hvb hbnd
    exact (glue_incidence hak hkb hl hr hau huv hvb).1 hbnd
  · intro _ u v hau huv hvb hbnd
    exact (glue_incidence hak hkb hl hr hau huv hvb).2 hbnd

/-- Pure root-face enumeration.  Fuel bounds only recursive depth.  With
fuel at least `b-a`, all finite triangulations of the interval occur. -/
def enumerate : Nat → Nat → Nat → Finset (Finset Triangle)
  | 0, a, b => if b ≤ a+1 then {∅} else ∅
  | fuel+1, a, b =>
      if b ≤ a+1 then {∅}
      else (Finset.Ioo a b).biUnion fun k =>
        ((enumerate fuel a k).product (enumerate fuel k b)).image
          (fun p => insert ⟨a,k,b⟩ (p.1 ∪ p.2))

theorem enumerate_sound (fuel a b : Nat) {F : Finset Triangle}
    (hF : F ∈ enumerate fuel a b) : Triangulates a b F := by
  induction fuel generalizing a b F with
  | zero =>
    simp only [enumerate] at hF
    split_ifs at hF with hs
    · have : F = ∅ := Finset.mem_singleton.mp hF
      subst F
      exact empty_triangulates a b hs
    · simp at hF
  | succ fuel ih =>
    simp only [enumerate] at hF
    split_ifs at hF with hs
    · have : F = ∅ := Finset.mem_singleton.mp hF
      subst F
      exact empty_triangulates a b hs
    · obtain ⟨k,hk,hF⟩ := Finset.mem_biUnion.mp hF
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hF
      have hk' := Finset.mem_Ioo.mp hk
      have hp' := Finset.mem_product.mp hp
      exact glue hk'.1 hk'.2 (ih a k hp'.1) (ih k b hp'.2)

theorem enumerate_complete (fuel a b : Nat) {F : Finset Triangle}
    (h : Triangulates a b F) (hfuel : b-a ≤ fuel) : F ∈ enumerate fuel a b := by
  induction fuel generalizing a b F with
  | zero =>
    have hs : b ≤ a+1 := by omega
    have he := empty_of_short h hs
    simp [enumerate,hs,he]
  | succ fuel ih =>
    by_cases hs : b ≤ a+1
    · have he := empty_of_short h hs
      simp [enumerate,hs,he]
    · obtain ⟨k,hak,hkb,hl,hr,hparts⟩ := split h (by omega)
      have hfl : k-a ≤ fuel := by omega
      have hfr : b-k ≤ fuel := by omega
      rw [enumerate, ite_eq_right hs]
      apply Finset.mem_biUnion.mpr
      refine ⟨k,Finset.mem_Ioo.mpr ⟨hak,hkb⟩,?_⟩
      apply Finset.mem_image.mpr
      refine ⟨(leftFaces F k,rightFaces F k),?_,hparts.symm⟩
      exact Finset.mem_product.mpr ⟨ih a k hl hfl,ih k b hr hfr⟩

/-- In particular the executable finite enumeration is exactly the
geometric incidence specification, without an enumeration premise. -/
theorem mem_enumerate_iff {fuel a b : Nat} (hfuel : b-a ≤ fuel)
    (F : Finset Triangle) : F ∈ enumerate fuel a b ↔ Triangulates a b F :=
  ⟨enumerate_sound fuel a b, fun h => enumerate_complete fuel a b h hfuel⟩

end DiskCovering.N23.Lower.Combinatorics.PolygonTriangulation
