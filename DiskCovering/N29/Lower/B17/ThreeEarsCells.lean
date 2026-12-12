module

public import DiskCovering.N29.Lower.B17.OwnerAngle
meta import DiskCovering.N29.Lower.B17.OwnerAngle

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars
open B18.Classification.Eighteen Exact.Interval SeventeenEleven.Domain
open scoped BigOperators
def edge (k : ℕ) : ℚ := ownerRange.lo+(ownerRange.hi-ownerRange.lo)*k/48
def cell (i : Fin 48) : Bounds := ⟨edge i.val,edge (i.val+1)⟩

theorem rows : ∀ b i, SeventeenEleven.Ear.Compound.Price.good b (cell i)=true ∧ 0<(cell i).lo := by native_decide
def ordinaryAngles : Vector ℚ 48 := Vector.ofFn (fun i => SeventeenEleven.Ear.Compound.Price.angle false (cell i))
def jumpAngles : Vector ℚ 48 := Vector.ofFn (fun i => SeventeenEleven.Ear.Compound.Price.angle true (cell i))
def cached (b : Bool) : Vector ℚ 48 := if b then jumpAngles else ordinaryAngles
theorem cached_at (b : Bool) (i : Fin 48) : (cached b)[i]=SeventeenEleven.Ear.Compound.Price.angle b (cell i) := by
  cases b <;> simp [cached,jumpAngles,ordinaryAngles]
noncomputable section
theorem cover {x : ℝ} (h : Contains ownerRange x) : ∃ i : Fin 48, Contains (cell i) x := by
  by_contra absent
  have no (i : Fin 48) : ¬Contains (cell i) x := fun m => absent ⟨i,m⟩
  have base : (edge 0:ℝ)≤x := by simpa [edge] using h.1
  have stop : x≤(edge 48:ℝ) := by
    have z : edge 48=ownerRange.hi := by norm_num [edge,ownerRange,far,B18.Classification.Eighteen.Chord.q]
    rw [z];exact h.2
  have pass (k : ℕ) : k<48 → (edge (k+1):ℝ)<x := by
    induction k with
    | zero =>
      intro _;by_contra! bad
      exact no 0 ⟨base,bad⟩
    | succ k ih =>
      intro hk;by_contra! bad
      exact no ⟨k+1,hk⟩ ⟨(ih (by omega)).le,bad⟩
  exact (pass 47 (by decide)).not_ge stop

end
end DiskCovering.N29.Lower.B17.Classification.SeventeenThreeEars
