module

public import DiskCovering.N27.Lower.B14.Area14.Transport

@[expose] public section

namespace DiskCovering.N27.Classification.Area14

open DiskCovering.N27.Area.B14

def fan (w : List Nat) (i : Nat) : List (List Nat) :=
  let o := (w.take i).sum
  let a := 28+i%w.length
  let b := 28+(i+1)%w.length
  [a,b,14+o%14] :: (List.range (w.getD i 0)).map fun j =>
    [b,14+(o+j)%14,14+(o+j+1)%14]

theorem faces_full (w : List Nat) :
    faces false w = (List.range w.length).flatMap (fan w) := by
  unfold faces fan
  simp

def anchors (i : Nat) : List (Nat × Nat) := [(i,14+i),(i,14+(i+1)%14)]

/-- The physical center and anchor slots precede the individual face
witness slots. -/
theorem in_range_of_face {w : List Nat} {f : List Nat} (hf : f ∈ faces false w)
    {v : Nat} (hv : v ∈ f) : v < 28+w.length := by
  rw [faces_full] at hf
  obtain ⟨i,hi,hf⟩ := List.mem_flatMap.mp hf
  have hi' := List.mem_range.mp hi
  have hw : 0 < w.length := by omega
  have ha := Nat.mod_lt i hw
  have hb := Nat.mod_lt (i+1) hw
  rcases List.mem_cons.mp hf with rfl | h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    have ho := Nat.mod_lt (w.take i).sum (by decide : 0 < 14)
    omega
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    have h₁ := Nat.mod_lt ((w.take i).sum+j) (by decide : 0 < 14)
    have h₂ := Nat.mod_lt ((w.take i).sum+j+1) (by decide : 0 < 14)
    omega

def Ring (w : List Nat) (s : ℝ) (z : Nat → Point) : Prop :=
  (∀ i, i < 14 → sqNorm (z i) = 1) ∧
  (∀ i, i < 14 → ∀ e ∈ anchors i, sqDist (z e.1) (z e.2) ≤ s^2) ∧
  (∀ f ∈ faces false w, ∃ p : Point, ∀ v ∈ f, sqDist p (z v) ≤ s^2) ∧
  (polygon w.length 28 z ≤ ((24-w.length : Nat) : ℝ)*(triangleQ : ℝ)*s^2) ∧
  ((lowerQ : ℝ) ≤ polygon 14 0 z)

namespace Ring

variable {w : List Nat} {s : ℝ} {z : Nat → Point}

theorem unit (h : Ring w s z) : ∀ i, i < 14 → sqNorm (z i) = 1 :=
  h.1

theorem arms (h : Ring w s z) : ∀ i, i < 14 → ∀ e ∈ anchors i, sqDist (z e.1) (z e.2) ≤ s^2 :=
  h.2.1

theorem face (h : Ring w s z) : ∀ f ∈ faces false w, ∃ p : Point, ∀ v ∈ f, sqDist p (z v) ≤ s^2 :=
  h.2.2.1

theorem shell (h : Ring w s z) : polygon w.length 28 z ≤ ((24-w.length : Nat) : ℝ)*(triangleQ : ℝ)*s^2 :=
  h.2.2.2.1

theorem lower (h : Ring w s z) : (lowerQ : ℝ) ≤ polygon 14 0 z :=
  h.2.2.2.2

end Ring

end DiskCovering.N27.Classification.Area14
