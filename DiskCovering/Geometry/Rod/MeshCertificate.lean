module

public import DiskCovering.Geometry.Rod.Triangulation

@[expose] public section

namespace DiskCovering.Geometry.Rod.MeshCertificate
open DiskCovering.Geometry.Basic (InTriangle)
noncomputable section

structure Face where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq, Repr

def Face.vertex (f : Face) : Fin 3 → ℕ := ![f.a,f.b,f.c]

def Face.Contains (v : ℕ → Point) (f : Face) (p : Point) : Prop :=
  InTriangle (v f.a) (v f.b) (v f.c) p

theorem triangle_cycle {a b c p : Point} :
    InTriangle a b c p ↔ InTriangle b c a p := by
  constructor
  · rintro ⟨w,hw,hs,hx,hy⟩
    refine ⟨![w 1,w 2,w 0], ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> apply hw
    all_goals simp [Fin.sum_univ_succ] at hs hx hy ⊢
    · linarith
    · linarith
    · linarith
  · rintro ⟨w,hw,hs,hx,hy⟩
    refine ⟨![w 2,w 0,w 1], ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> apply hw
    all_goals simp [Fin.sum_univ_succ] at hs hx hy ⊢
    · linarith
    · linarith
    · linarith

theorem triangle_reverse {a b c p : Point} :
    InTriangle a b c p ↔ InTriangle c b a p := by
  constructor <;> rintro ⟨w,hw,hs,hx,hy⟩
  all_goals refine ⟨![w 2,w 1,w 0], ?_, ?_, ?_, ?_⟩
  all_goals try {intro i; fin_cases i <;> simp <;> apply hw}
  all_goals
    simp [Fin.sum_univ_succ] at hs hx hy ⊢
    linarith

/-- Rotation only: canonicalization never reverses orientation. -/
def Face.normalize (f : Face) : Face :=
  if f.a ≤ f.b ∧ f.a ≤ f.c then f
  else if f.b ≤ f.a ∧ f.b ≤ f.c then ⟨f.b,f.c,f.a⟩
  else ⟨f.c,f.a,f.b⟩

@[simp] theorem Face.contains_normalize (v : ℕ → Point) (f : Face) (p : Point) :
    f.normalize.Contains v p ↔ f.Contains v p := by
  unfold Face.normalize
  split_ifs
  · rfl
  · exact triangle_cycle.symm
  · exact (triangle_cycle.trans triangle_cycle).symm

def Contains (v : ℕ → Point) (faces : List Face) (p : Point) : Prop :=
  ∃ f ∈ faces, f.Contains v p

inductive Step where
  | insert (a b c u : ℕ)
  | flip (a b c d : ℕ)
  | edge (a b c u : ℕ)
  | merge (a b c u : ℕ)
  deriving DecidableEq, Repr

def Step.oldFaces : Step → List Face
  | .insert a b c _ => [(Face.mk a b c).normalize]
  | .flip a b c d => [(Face.mk a b c).normalize,(Face.mk a c d).normalize]
  | .edge a b c _ => [(Face.mk a b c).normalize]
  | .merge a b c u => [(Face.mk a u c).normalize,(Face.mk u b c).normalize]

def Step.newFaces : Step → List Face
  | .insert a b c u => [(Face.mk u a b).normalize,(Face.mk u b c).normalize,(Face.mk u c a).normalize]
  | .flip a b c d => [(Face.mk a b d).normalize,(Face.mk b c d).normalize]
  | .edge a b c u => [(Face.mk a u c).normalize,(Face.mk u b c).normalize]
  | .merge a b c _ => [(Face.mk a b c).normalize]

/-- These are the exact finite facts checked externally. They refer to real
vertices; a verifier must prove them for the actual root, not just its midpoint. -/
def Step.Valid (v : ℕ → Point) : Step → Prop
  | .insert a b c u =>
      0 < orient (v a) (v b) (v c) ∧ 0 < orient (v a) (v b) (v u) ∧
      0 < orient (v b) (v c) (v u) ∧ 0 < orient (v c) (v a) (v u)
  | .flip a b c d =>
      0 < orient (v a) (v b) (v c) ∧ 0 < orient (v a) (v c) (v d) ∧
      0 < orient (v a) (v b) (v d) ∧ 0 < orient (v b) (v c) (v d)
  | .edge a b c u | .merge a b c u =>
      0 < orient (v a) (v b) (v c) ∧ 0 < orient (v a) (v u) (v c) ∧
      0 < orient (v u) (v b) (v c) ∧ orient (v a) (v b) (v u) = 0

theorem Step.local_sound (s : Step) (v : ℕ → Point) (hs : s.Valid v) {p : Point}
    (hp : Contains v s.oldFaces p) : Contains v s.newFaces p := by
  cases s with
  | insert a b c u =>
    rcases hp with ⟨f,hf,hp⟩
    simp only [Step.oldFaces,List.mem_singleton] at hf
    subst f
    rw [Face.contains_normalize] at hp
    obtain h | h | h := triangle_insert hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hp
    · exact ⟨(Face.mk u a b).normalize,by simp [Step.newFaces],by rw [Face.contains_normalize]; exact h⟩
    · exact ⟨(Face.mk u b c).normalize,by simp [Step.newFaces],by rw [Face.contains_normalize]; exact h⟩
    · exact ⟨(Face.mk u c a).normalize,by simp [Step.newFaces],by rw [Face.contains_normalize]; exact h⟩
  | flip a b c d =>
    rcases hp with ⟨f,hf,hp⟩
    have h : InTriangle (v a) (v b) (v c) p ∨ InTriangle (v a) (v c) (v d) p := by
      simp [Step.oldFaces] at hf
      rcases hf with rfl | rfl
      · exact Or.inl (by rw [Face.contains_normalize] at hp; exact hp)
      · exact Or.inr (by rw [Face.contains_normalize] at hp; exact hp)
    obtain h | h := triangle_flip hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 h
    · exact ⟨(Face.mk a b d).normalize,by simp [Step.newFaces],by rw [Face.contains_normalize]; exact h⟩
    · exact ⟨(Face.mk b c d).normalize,by simp [Step.newFaces],by rw [Face.contains_normalize]; exact h⟩
  | edge a b c u =>
    rcases hp with ⟨f,hf,hp⟩
    simp only [Step.oldFaces,List.mem_singleton] at hf
    subst f
    rw [Face.contains_normalize] at hp
    obtain h | h := triangle_split_collinear hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hp
    · exact ⟨(Face.mk a u c).normalize,by simp [Step.newFaces],by rw [Face.contains_normalize]; exact h⟩
    · exact ⟨(Face.mk u b c).normalize,by simp [Step.newFaces],by rw [Face.contains_normalize]; exact h⟩
  | merge a b c u =>
    rcases hp with ⟨f,hf,hp⟩
    have h : InTriangle (v a) (v u) (v c) p ∨ InTriangle (v u) (v b) (v c) p := by
      simp [Step.oldFaces] at hf
      rcases hf with rfl | rfl
      · exact Or.inl (by rw [Face.contains_normalize] at hp; exact hp)
      · exact Or.inr (by rw [Face.contains_normalize] at hp; exact hp)
    exact ⟨(Face.mk a b c).normalize,by simp [Step.newFaces],by
      rw [Face.contains_normalize]
      exact triangle_merge_collinear hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 h⟩

def Step.apply (s : Step) (faces : List Face) : List Face :=
  faces.filter (fun f => decide (f ∉ s.oldFaces)) ++ s.newFaces

theorem Step.apply_sound (s : Step) (v : ℕ → Point) (hs : s.Valid v)
    (faces : List Face) {p : Point} (hp : Contains v faces p) :
    Contains v (s.apply faces) p := by
  classical
  obtain ⟨f,hf,hp⟩ := hp
  by_cases h : f ∈ s.oldFaces
  · obtain ⟨g,hg,hp⟩ := s.local_sound v hs ⟨f,h,hp⟩
    exact ⟨g,List.mem_append_right _ hg,hp⟩
  · exact ⟨f,List.mem_append_left _ (by simp [hf,h]),hp⟩

def run : List Step → List Face → List Face
  | [], faces => faces
  | s::ss, faces => run ss (s.apply faces)

/-- The semantic bridge for a finite rewrite certificate. This theorem is
independent of disk count, algebraic degree, and how the certificate was found. -/
theorem run_sound (steps : List Step) (v : ℕ → Point)
    (hs : ∀ s ∈ steps, s.Valid v) (faces : List Face) {p : Point}
    (hp : Contains v faces p) : Contains v (run steps faces) p := by
  induction steps generalizing faces with
  | nil => exact hp
  | cons s ss ih =>
    exact ih (fun t ht => hs t (by simp [ht])) (s.apply faces)
      (s.apply_sound v (hs s (by simp)) faces hp)

/-- A point in the initial mesh can be handled by the certificate of whichever
terminal face contains it. -/
theorem run_elim {steps : List Step} {v : ℕ → Point} {faces : List Face}
    {p : Point} {Goal : Prop} (hs : ∀ s ∈ steps, s.Valid v)
    (hp : Contains v faces p)
    (terminal : ∀ f ∈ run steps faces, f.Contains v p → Goal) : Goal := by
  obtain ⟨f, hf, hfp⟩ := run_sound steps v hs faces hp
  exact terminal f hf hfp

/-- Cover the whole disk by the checked interior mesh and its boundary caps. -/
theorem covers_of_regions {n : ℕ} {centers : Fin n → Point} {radius : ℝ}
    {steps : List Step} {v : ℕ → Point} {faces : List Face}
    {ι : Type*} {cap : ι → Point → Prop} (hr : 0 ≤ radius)
    (regions : ∀ p, inUnitDisk p → Contains v faces p ∨ ∃ i, cap i p)
    (hs : ∀ s ∈ steps, s.Valid v)
    (terminal : ∀ f ∈ run steps faces, ∀ p, f.Contains v p →
      ∃ i, sqDist p (centers i) ≤ radius ^ 2)
    (boundary : ∀ i p, cap i p → ∃ j, sqDist p (centers j) ≤ radius ^ 2) :
    covers n centers radius := by
  refine ⟨hr, fun p hp => ?_⟩
  rcases regions p hp with h | ⟨i, hi⟩
  · exact run_elim hs h (fun f hf => terminal f hf p)
  · exact boundary i p hi


end
end DiskCovering.Geometry.Rod.MeshCertificate
