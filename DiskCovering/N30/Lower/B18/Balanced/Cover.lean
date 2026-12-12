module

public import DiskCovering.N30.Lower.B18.Balanced.Data
public import Mathlib.Data.Fintype.Pi
meta import DiskCovering.N30.Lower.B18.Balanced.Data

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Balanced

def withDeficits (a b : Fin 10) (j : Fin 10) : Fin 3 :=
  ⟨2 - (if j=a then 1 else 0) - (if j=b then 1 else 0), by omega⟩

def rawKey (m : Fin 5) (w : Fin 10 → Fin 3) : Nat :=
  (34000+m.val)*10^9 + 48*((List.finRange 10).foldl (fun v j => 5*v+(w j).val) 0)

def placement (m : Fin 5) (a b : Fin 10) : Placement :=
  placements.getD (55*m.val + (List.range a.val).foldl (fun v j => v+(10-j)) 0 + (b.val-a.val)) default

/-- One physical mounting per domain element. Only the 246 canonical receiver
matrices are needed; the other 24 are transported by exact reflected label maps. -/
theorem placements_valid : ∀ (m : Fin 5) (a b : Fin 10), a ≤ b →
    (withDeficits a b 1).val ≠ 0 →
    transportOK (rawKey m (withDeficits a b)) (placement m a b) = true := by native_decide

/-- Ten integral steps, each at most two and totalling eighteen, have exactly two
unit deficits, possibly on the same physical shell. -/
theorem deficits_complete : ∀ w : Fin 10 → Fin 3, (∑ j, (w j).val) = 18 →
    ∃ a b : Fin 10, a ≤ b ∧ w = withDeficits a b := by
  intro w hs
  let d : Fin 10 → ℕ := fun j => 2 - (w j).val
  have hsum : (∑ j : Fin 10, d j) = 2 := by
    have h20 : (∑ j : Fin 10, ((w j).val + d j)) = 20 := by
      have hconst : ∀ j : Fin 10, (w j).val + d j = 2 := fun j => by
        dsimp only [d]; have := (w j).isLt; omega
      simp [hconst]
    rw [Finset.sum_add_distrib, hs] at h20
    omega
  let S : Finset (Fin 10) := Finset.univ.filter (fun j => 0 < d j)
  have hSsum : (∑ j ∈ S, d j) = 2 := by
    rw [← hsum]
    exact Finset.sum_filter_of_ne (fun j _ hne => Nat.pos_of_ne_zero hne)
  have hcard_le : S.card ≤ 2 := by
    calc S.card = ∑ _j ∈ S, 1 := by simp
      _ ≤ ∑ j ∈ S, d j := Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
      _ = 2 := hSsum
  have hcard_ne : S.card ≠ 0 := by
    intro h0
    have hE : S = ∅ := Finset.card_eq_zero.mp h0
    rw [hE, Finset.sum_empty] at hSsum
    omega
  have hcard : S.card = 1 ∨ S.card = 2 := by omega
  rcases hcard with h1 | h2
  · obtain ⟨a, hSa⟩ := Finset.card_eq_one.mp h1
    have hda : d a = 2 := by simpa [hSa] using hSsum
    refine ⟨a, a, le_rfl, funext fun j => Fin.ext ?_⟩
    by_cases hja : j = a
    · subst hja
      have := (w j).isLt
      simp only [withDeficits, ↓reduceIte]
      dsimp only [d] at hda
      omega
    · have hjS : j ∉ S := by simp [hSa, hja]
      have hdj : d j = 0 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hjS
        exact hjS
      have := (w j).isLt
      simp only [withDeficits, hja, ↓reduceIte]
      dsimp only [d] at hdj
      omega
  · obtain ⟨x, y, hxy, hSxy⟩ := Finset.card_eq_two.mp h2
    have hpair : ∀ (a b : Fin 10), a ≠ b → a ≤ b → S = {a, b} →
        ∃ a' b' : Fin 10, a' ≤ b' ∧ w = withDeficits a' b' := by
      intro a b hab hle hSab
      have hsum2 : d a + d b = 2 := by
        rw [hSab, Finset.sum_pair hab] at hSsum
        exact hSsum
      have hda_pos : 0 < d a := (Finset.mem_filter.mp (show a ∈ S by rw [hSab]; simp)).2
      have hdb_pos : 0 < d b := (Finset.mem_filter.mp (show b ∈ S by rw [hSab]; simp)).2
      refine ⟨a, b, hle, funext fun j => Fin.ext ?_⟩
      by_cases hja : j = a
      · subst hja
        have := (w j).isLt
        simp only [withDeficits, ↓reduceIte, hab]
        dsimp only [d] at hsum2 hda_pos hdb_pos
        omega
      · by_cases hjb : j = b
        · subst hjb
          have := (w j).isLt
          simp only [withDeficits, hja, ↓reduceIte]
          dsimp only [d] at hsum2 hda_pos hdb_pos
          omega
        · have hjS : j ∉ S := by simp [hSab, hja, hjb]
          have hdj : d j = 0 := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hjS
            exact hjS
          have := (w j).isLt
          simp only [withDeficits, hja, hjb, ↓reduceIte]
          dsimp only [d] at hdj
          omega
    rcases le_total x y with hle | hle
    · exact hpair x y hxy hle hSxy
    · exact hpair y x hxy.symm hle (by rw [hSxy, Finset.pair_comm])

theorem balanced_excluded (m : Fin 5) (w : Fin 10 → Fin 3) (hs : (∑ j, (w j).val) = 18)
    (htip : (w 1).val ≠ 0) (real : Realization (rawKey m w)) : False := by
  obtain ⟨a,b,hab,rfl⟩ := deficits_complete w hs
  exact transport_excludes _ (placements_valid m a b hab htip) real

end DiskCovering.N30.Lower.B18.Balanced
