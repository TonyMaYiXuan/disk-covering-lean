module

public import DiskCovering.N26.Upper.Enclosures
public import DiskCovering.N26.Upper.Mesh

@[expose] public section

namespace DiskCovering.N26.Upper
open DiskCovering.N26.Root (reflectX reflectY antipode anchorsAt)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open Exact.Interval Geometry.Rod.MeshCertificate

def orientBound (a b c : ℕ) : Bounds :=
  let p := vertexBounds a
  let q := vertexBounds b
  let r := vertexBounds c
  subBounds
    (mulBounds (subBounds q.1 p.1) (subBounds r.2 p.2))
    (mulBounds (subBounds q.2 p.2) (subBounds r.1 p.1))

def pos (a b c : ℕ) : Bool := decide (0 < (orientBound a b c).lo)

theorem pos_sound {z : Root.Variables} (hz : z ∈ Root.box) {a b c : ℕ}
    (h : pos a b c = true) : 0 < orient (vertex z a) (vertex z b) (vertex z c) := by
  have allv := (enclose z hz).2
  obtain ⟨pa,pb⟩ := allv a
  obtain ⟨qa,qb⟩ := allv b
  obtain ⟨ra,rb⟩ := allv c
  have inside : Contains (orientBound a b c) (orient (vertex z a) (vertex z b) (vertex z c)) :=
    subBounds_contains (mulBounds_contains (subBounds_contains qa pa) (subBounds_contains rb pb))
      (mulBounds_contains (subBounds_contains qb pb) (subBounds_contains ra pa))
  have hlo : 0 < (orientBound a b c).lo := of_decide_eq_true h
  exact lt_of_lt_of_le (by exact_mod_cast hlo) inside.1

def zeroTriples : List (ℕ × ℕ × ℕ) :=
  [(41,26,0),(33,34,8),(25,24,42),(24,25,42)]

theorem zero_sound (z : Root.Variables) {a b u : ℕ} (h : (a,b,u) ∈ zeroTriples) :
    orient (vertex z a) (vertex z b) (vertex z u) = 0 := by
  simp only [zeroTriples,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · change orient (reflectX ((Real.sqrt (1-z 2)),Real.sqrt (z 2)))
      (Real.sqrt (1-z 2),Real.sqrt (z 2)) (Real.sqrt (1-z 2),0) = 0
    simp [orient,vsub,cross,reflectX]
  · change orient (reflectY ((Real.sqrt (1-z 2)),Real.sqrt (z 2)))
      (antipode ((Real.sqrt (1-z 2)),Real.sqrt (z 2))) (-(Real.sqrt (1-z 2)),0) = 0
    simp [orient,vsub,cross,reflectY,antipode]
  · change orient (-(z 1),0) (z 1,0) (0,0) = 0
    simp [orient,vsub,cross]
  · change orient (z 1,0) (-(z 1),0) (0,0) = 0
    simp [orient,vsub,cross]

def stepCheck : Step → Bool
  | .insert a b c u => ((pos a b c && pos a b u) && pos b c u) && pos c a u
  | .flip a b c d => ((pos a b c && pos a c d) && pos a b d) && pos b c d
  | .edge a b c u | .merge a b c u =>
      ((pos a b c && pos a u c) && pos u b c) && zeroTriples.contains (a,b,u)

theorem stepCheck_sound (z : Root.Variables) (hz : z ∈ Root.box) (s : Step)
    (h : stepCheck s = true) : s.Valid (vertex z) := by
  cases s <;> simp only [stepCheck,Bool.and_eq_true,List.contains_iff_mem] at h
  all_goals rcases h with ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
  all_goals refine ⟨pos_sound hz h1,pos_sound hz h2,pos_sound hz h3,?_⟩
  all_goals first | exact pos_sound hz h4 | exact zero_sound z h4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem steps_check : steps.all stepCheck = true := by decide +kernel

theorem steps_valid (z : Root.Variables) (hz : z ∈ Root.box) :
    ∀ s ∈ steps, s.Valid (vertex z) :=
  fun s hs => stepCheck_sound z hz s (List.all_eq_true.mp steps_check s hs)

def rayPos (i j : Fin 16) := pos 42 (26+i.val) (26+j.val)

theorem rayPos_sound {z : Root.Variables} (hz : z ∈ Root.box) {i j : Fin 16}
    (h : rayPos i j = true) : 0 < cross (anchorsAt z i) (anchorsAt z j) := by
  have hs := pos_sound hz h
  simpa [orient,vsub] using hs

set_option maxRecDepth 4096 in
theorem adjacent_checked : ∀ i : Fin 16, rayPos i (next i) = true := by decide +kernel

theorem surrounding_checked : rayPos 0 5 = true ∧ rayPos 5 10 = true ∧ rayPos 10 0 = true :=
  by decide +kernel

end DiskCovering.N26.Upper
