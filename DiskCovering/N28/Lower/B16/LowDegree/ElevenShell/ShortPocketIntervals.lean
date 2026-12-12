module

public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SectorForcing
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.ShortPocketIntervals

open DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SectorForcing Geometry.UnitDiskVoronoi.VoronoiWalkChains
open scoped BigOperators

theorem shellStep_eq_add (i : Fin 11) (k : ℕ) :
    shellStep i k = i + Fin.ofNat 11 k := by
  apply Fin.ext
  simp [shellStep, Fin.val_add, Nat.add_mod_mod]

theorem shellStep_sub_val (i j : Fin 11) : shellStep i (j - i).val = j := by
  have hcast (v : Fin 11) : Fin.ofNat 11 v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
  rw [shellStep_eq_add, hcast]
  abel

theorem val_shellStep_sub (i : Fin 11) {k : ℕ} (hk : k < 11) :
    (shellStep i k - i).val = k := by
  rw [shellStep_eq_add, add_sub_cancel_left]
  exact Nat.mod_eq_of_lt hk

/-- An undirected short chord has weight one when its short shell path
contains the designated step. Weights are taken in the field of order two. -/
def weight (target i j : Fin 11) : ZMod 2 :=
  if ((target - i).val < (j - i).val ∧ (j - i).val ≤ 4) ∨
      ((target - j).val < (i - j).val ∧ (i - j).val ≤ 4) then 1 else 0

theorem weight_comm (target i j : Fin 11) : weight target i j = weight target j i := by
  simp only [weight, or_comm]

private theorem reverse_not_short : ∀ i j : Fin 11,
    0 < (j-i).val → (j-i).val ≤ 4 → ¬ (i-j).val ≤ 4 := by decide +kernel

theorem weight_arc (target start : Fin 11) {span : ℕ} (hspan : span ≤ 4) :
    weight target start (shellStep start span) =
      if (target - start).val < span then 1 else 0 := by
  by_cases h0 : span = 0
  · subst span
    simp [weight, shellStep_zero]
  have hv := val_shellStep_sub start (show span < 11 by omega)
  have hpos' : 0 < (shellStep start span - start).val := by omega
  have hle' : (shellStep start span - start).val ≤ 4 := by omega
  have hr := reverse_not_short start (shellStep start span) hpos' hle'
  simp [weight, hv, hspan, hr]

theorem weight_step (target i : Fin 11) :
    weight target i (i + 1) = if target = i then 1 else 0 := by
  rw [show i + 1 = shellStep i 1 from (shellStep_eq_add i 1).symm,
    weight_arc target i (by decide)]
  have ht : (target-i).val < 1 ↔ target = i := by
    rw [Nat.lt_one_iff]
    constructor
    · exact fun h => sub_eq_zero.mp (Fin.ext h)
    · rintro rfl
      simp
  simp [ht]

theorem weight_triangle (target a : Fin 11) {p q s : ℕ}
    (hp : p ≤ 4) (hq : q ≤ 4) (hs : s ≤ 4) :
    weight target (shellStep a p) (shellStep a q) +
      weight target (shellStep a q) (shellStep a s) +
      weight target (shellStep a s) (shellStep a p) = 0 := by
  have hbase : ∀ (t : Fin 11) (i j k : Fin 5),
      weight t (Fin.ofNat 11 i.val) (Fin.ofNat 11 j.val) +
        weight t (Fin.ofNat 11 j.val) (Fin.ofNat 11 k.val) +
        weight t (Fin.ofNat 11 k.val) (Fin.ofNat 11 i.val) = 0 := by decide +kernel
  have shift (i j : Fin 11) : weight target (a + i) (a + j) = weight (target - a) i j := by
    have hd (x y : Fin 11) : (a+x) - (a+y) = x-y := by abel
    have ht (x : Fin 11) : target - (a+x) = target-a-x := by abel
    simp only [weight, hd, ht]
  simp only [shellStep_eq_add, shift]
  exact hbase (target - a) ⟨p, by omega⟩ ⟨q, by omega⟩ ⟨s, by omega⟩

end DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.ShortPocketIntervals
