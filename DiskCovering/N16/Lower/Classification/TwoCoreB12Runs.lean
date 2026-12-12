module

public import DiskCovering.N16.Lower.Classification.TwoCoreB12Word
public import DiskCovering.N16.Lower.Classification.TwoCoreFourGuardSpacing
public import DiskCovering.N16.Lower.Classification.TwoCoreNeighborSpan
public import DiskCovering.N16.Lower.Classification.FanRunParameters

@[expose] public section

/-! Both run bounds are attached to the actual B12 active word. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering Root DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section

theorem b12ActiveCount_pos (ear : Option (Fin 12)) : 0 < b12ActiveCount ear := by
  cases ear <;> simp [b12ActiveCount]

private theorem b12_active_edge (ear : Option (Fin 12))
    (i : Fin (b12ActiveCount ear)) :
    let a := b12Active ear i
    let b := b12Active ear (finRotate _ i)
    finRotate 12 a = b ∨ ∃ e, ear = some e ∧ a = e ∧ b = (finRotate 12)^[2] e := by
  cases ear with
  | none => exact Or.inl rfl
  | some e =>
    have hs := (activeAfterEar_specs rfl e).2.2 i
    by_cases hi : i.val = 0
    · rw [ite_eq_left hi] at hs
      exact Or.inr ⟨e,rfl,hs.1,hs.2⟩
    · rw [ite_eq_right hi] at hs
      exact Or.inl hs.1.symm

private theorem b12_active_five : ∀ (ear : Option (Fin 12))
    (i : Fin (b12ActiveCount ear)),
    let a := b12Active ear i
    let b := b12Active ear ((finRotate _)^[5] i)
    (finRotate 12)^[6] a = b ∨ (finRotate 12)^[6] a = finRotate 12 b := by
  intro ear
  cases ear with
  | none => decide +kernel
  | some e => revert e; decide +kernel

private theorem b12_core_edges_adjacent : ∀ (rev : Bool) (j : Fin 4),
    next (b12CoreEdge rev j) = b12CoreEdge rev (finRotate 4 j) ∨
    next (b12CoreEdge rev (finRotate 4 j)) = b12CoreEdge rev j := by
  decide +kernel

private theorem b12_active_cast_rotate {B : ℕ} (hB : B = 12) (x : Fin 12) (k : ℕ) :
    Fin.cast hB.symm ((finRotate 12)^[k] x) = (finRotate B)^[k] (Fin.cast hB.symm x) := by
  subst B
  rfl

private theorem b12_active_cast_next {B : ℕ} (hB : B = 12) (x : Fin 12) :
    Fin.cast hB.symm (finRotate 12 x) = next (Fin.cast hB.symm x) := by
  subst B
  exact Fin.ext (finRotate_val x)

/-- Two guards of consecutive normalized inner edges cannot bound one active
edge. An ordinary edge uses the common anchor, and an ear base uses the
one-guard bound on its actual ear. -/
private theorem twoCore_B12_guards_not_active_adjacent
    (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 12)
    (hn : 4 = s.I) (c : TwoCoreSupportedCycle ρ s 4 hn)
    (ear : Option (Fin 12)) (hear : b12EarSpec ρ s hB ear)
    (rev : Bool) (j : Fin 4) (i : Fin (b12ActiveCount ear))
    (h₁ : c.guardIndex (b12CoreEdge rev j) =
      Fin.cast hB.symm (b12Active ear i))
    (h₂ : c.guardIndex (b12CoreEdge rev (finRotate 4 j)) =
      Fin.cast hB.symm (b12Active ear (finRotate _ i))) : False := by
  classical
  rcases b12_active_edge ear i with h | ⟨e,rfl,hstart,hend⟩
  · have hnext : next (c.guardIndex (b12CoreEdge rev j)) =
        c.guardIndex (b12CoreEdge rev (finRotate 4 j)) := by
      rw [h₁,h₂,← b12_active_cast_next hB,h]
    rcases b12_core_edges_adjacent rev j with he | he
    · apply c.four_guards_not_adjacent (b12CoreEdge rev j)
      exact Or.inl (by simpa only [he] using hnext)
    · apply c.four_guards_not_adjacent (b12CoreEdge rev (finRotate 4 j))
      exact Or.inr (by simpa only [he] using hnext)
  · let e' := Fin.cast hB.symm e
    let cap := twoCoreEarCap ρ s e'
    let a := b12CoreEdge rev j
    let b := b12CoreEdge rev (finRotate 4 j)
    let inside := (Finset.univ : Finset (Fin 4)).filter (fun k => c.guardIndex k ∈ cap)
    have hcount : inside.card = 1 := c.four_ear_exactly_one_guard hB e' hear
    have ha : a ∈ inside := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change c.guardIndex (b12CoreEdge rev j) ∈ cap
      rw [h₁,hstart]
      exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
    have hb : b ∈ inside := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change c.guardIndex (b12CoreEdge rev (finRotate 4 j)) ∈ cap
      rw [h₂,hend,b12_active_cast_rotate hB]
      exact Finset.mem_image.mpr ⟨2,Finset.mem_univ _,rfl⟩
    have hne : ∀ (rev : Bool) (j : Fin 4), b12CoreEdge rev j ≠
        b12CoreEdge rev (finRotate 4 j) := by decide +kernel
    have hsub : ({a,b} : Finset (Fin 4)) ⊆ inside := by
      intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact ha
      · exact hb
    have h := Finset.card_le_card hsub
    rw [hcount,Finset.card_pair (hne rev j)] at h
    omega

theorem b12_ordered_index_next {m : ℕ} (first i j : Fin m)
    (hj : j.val = (i.val+1)%m) :
    (finRotate m)^[j.val] first = finRotate m ((finRotate m)^[i.val] first) := by
  apply Fin.ext
  simp only [finRotate_iterate_val,finRotate_val,hj,Nat.add_mod_mod,Nat.mod_add_mod]
  congr 1

/-- Prefix boundaries of an ordered, surjective word carry the two actual
labels on either side of the cyclic transition. -/
private theorem b12_word_run_boundary {m : ℕ} {word : Fin m → Fin 4}
    (hm : 0 < m) (hmono : Monotone word) (hsurj : Function.Surjective word)
    (j : Fin 4) :
    let p := orderedWordPrefix word (j.val+1)
    ∃ (i k : Fin m), i.val+1 = p ∧ k.val = p%m ∧
      word i = j ∧ word k = finRotate 4 j := by
  have hprefix := orderedWordPrefix_mono word
  have hend := (orderedWordPrefix_ends word).2
  have hsum (k : Fin 4) : orderedWordPrefix word k.val < orderedWordPrefix word (k.val+1) := by
    obtain ⟨i,hi⟩ := hsurj k
    have := (orderedWord_at_run hmono i k).mp hi
    omega
  let p := orderedWordPrefix word (j.val+1)
  have hp : p ≤ m := (hprefix (by have := j.isLt; omega)).trans_eq hend
  have hpositive : 0 < p := by have := hsum j; omega
  let i : Fin m := ⟨p-1,by omega⟩
  let k : Fin m := ⟨p%m,Nat.mod_lt _ hm⟩
  refine ⟨i,k,by change p-1+1 = p; omega,rfl,?_,?_⟩
  · apply (orderedWord_at_run hmono i j).mpr
    change orderedWordPrefix word j.val ≤ p-1 ∧ p-1 < p
    have := hsum j
    omega
  · apply (orderedWord_at_run hmono k (finRotate 4 j)).mpr
    have he := finRotate_val j
    by_cases hj : j.val+1 < 4
    · rw [Nat.mod_eq_of_lt hj] at he
      have hk := hsum (finRotate 4 j)
      rw [he] at hk
      change orderedWordPrefix word (finRotate 4 j).val ≤ p%m ∧
        p%m < orderedWordPrefix word ((finRotate 4 j).val+1)
      have hle : orderedWordPrefix word (j.val+1+1) ≤ m :=
        (hprefix (by omega)).trans_eq hend
      have hlt : p < m := by change orderedWordPrefix word (j.val+1) < m; omega
      rw [he,Nat.mod_eq_of_lt hlt]
      exact ⟨le_rfl,hk⟩
    · have hj' : j.val+1 = 4 := by have := j.isLt; omega
      rw [hj',Nat.mod_self] at he
      have hp' : p = m := by dsimp [p]; rw [hj',hend]
      change orderedWordPrefix word (finRotate 4 j).val ≤ p%m ∧
        p%m < orderedWordPrefix word ((finRotate 4 j).val+1)
      rw [he,hp',Nat.mod_self,(orderedWordPrefix_ends word).1]
      have h0 := hsum (finRotate 4 j)
      rw [he,(orderedWordPrefix_ends word).1] at h0
      exact ⟨le_rfl,h0⟩

theorem twoCore_B12_prefix_guard (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 12)
    (hn : 4 = s.I) (c : TwoCoreSupportedCycle ρ s 4 hn)
    (ear : Option (Fin 12)) (first : Fin (b12ActiveCount ear))
    (ordered : Fin (b12ActiveCount ear) → Fin 4) (rev : Bool)
    (hmono : Monotone ordered) (hsurj : Function.Surjective ordered)
    (hguard : ∀ (i j : Fin (b12ActiveCount ear)),
      j.val = (i.val+1) % b12ActiveCount ear →
      ∀ k : Fin 4, ordered i = k → ordered j = finRotate 4 k →
        c.guardIndex (b12CoreEdge rev k) = Fin.cast hB.symm
          (b12Active ear ((finRotate _)^[j.val] first))) (j : Fin 4) :
    c.guardIndex (b12CoreEdge rev j) = Fin.cast hB.symm
      (b12Active ear ((finRotate _)^[orderedWordPrefix ordered (j.val+1) %
        b12ActiveCount ear] first)) := by
  have hm : 0 < b12ActiveCount ear := b12ActiveCount_pos ear
  obtain ⟨i,k,hi,hk,hwi,hwk⟩ := b12_word_run_boundary hm hmono hsurj j
  rw [← hk]
  exact hguard i k (by rw [hi,hk]) j hwi hwk

theorem twoCore_B12_run_bounds (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 12)
    (hn : 4 = s.I) (c : TwoCoreSupportedCycle ρ s 4 hn)
    (ear : Option (Fin 12)) (hear : b12EarSpec ρ s hB ear)
    (first : Fin (b12ActiveCount ear)) (rev : Bool)
    (ordered : Fin (b12ActiveCount ear) → Fin 4)
    (row : Fin (b12ActiveCount ear) → Fin s.faces.length)
    (hrow : ∀ i, faceVertices (s.faces.get (row i)) =
      {(b12Active ear ((finRotate _)^[i.val] first)).val,
        (b12Active ear (finRotate _ ((finRotate _)^[i.val] first))).val,
        (twoCoreInnerSite ρ s 4 hn (b12CoreLabel rev (ordered i))).val})
    (hmono : Monotone ordered) (hsurj : Function.Surjective ordered)
    (hguard : ∀ j : Fin 4, c.guardIndex (b12CoreEdge rev j) = Fin.cast hB.symm
      (b12Active ear ((finRotate _)^[orderedWordPrefix ordered (j.val+1) %
        b12ActiveCount ear] first))) (j : Fin 4) :
    2 ≤ fanGet (fanRunLengths ordered) j.val ∧
      fanGet (fanRunLengths ordered) j.val ≤ 4 := by
  let m := b12ActiveCount ear
  let rot := finRotate m
  let p := orderedWordPrefix ordered j.val
  let q := orderedWordPrefix ordered (j.val+1)
  let active (i : Fin m) := Fin.cast hB.symm (b12Active ear i)
  have hm : 0 < m := b12ActiveCount_pos ear
  have hp := fanRunLengths_positive hmono hsurj j
  rw [fanRunLengths_at] at hp ⊢
  change 1 ≤ q-p at hp
  change 2 ≤ q-p ∧ q-p ≤ 4
  have hq : q ≤ m :=
    (orderedWordPrefix_mono ordered (show j.val+1 ≤ 4 by have := j.isLt; omega)).trans_eq
      (orderedWordPrefix_ends ordered).2
  constructor
  · by_contra h
    have he : q = p+1 := by omega
    let k := (finRotate 4).symm j
    have hk : finRotate 4 k = j := (finRotate 4).apply_symm_apply j
    have hpMod : orderedWordPrefix ordered (k.val+1) % m = p := by
      have hval := finRotate_val k
      rw [hk] at hval
      by_cases hlt : k.val+1 < 4
      · rw [Nat.mod_eq_of_lt hlt] at hval
        rw [← hval,show orderedWordPrefix ordered j.val = p by rfl,
          Nat.mod_eq_of_lt (by omega)]
      · have hk' : k.val+1 = 4 := by have := k.isLt; omega
        rw [hk',Nat.mod_self] at hval
        rw [hk',(orderedWordPrefix_ends ordered).2,Nat.mod_self]
        dsimp [p]
        rw [hval,(orderedWordPrefix_ends ordered).1]
    let i := (rot : Fin m → Fin m)^[p] first
    have h₁ : c.guardIndex (b12CoreEdge rev k) = active i := by
      have h₁ := hguard k
      change c.guardIndex (b12CoreEdge rev k) =
        active ((rot : Fin m → Fin m)^[orderedWordPrefix ordered (k.val+1)%m] first) at h₁
      rwa [hpMod] at h₁
    have h₂ : c.guardIndex (b12CoreEdge rev (finRotate 4 k)) = active (rot i) := by
      rw [hk]
      have h₂ := hguard j
      change c.guardIndex (b12CoreEdge rev j) =
        active ((rot : Fin m → Fin m)^[q%m] first) at h₂
      have hiter : (rot : Fin m → Fin m)^[q%m] first = rot i := by
        apply Fin.ext
        simp only [i,rot,finRotate_val,finRotate_iterate_val,Nat.add_mod_mod,Nat.mod_add_mod,he]
        congr 1
      rwa [hiter] at h₂
    exact twoCore_B12_guards_not_active_adjacent ρ s hB hn c ear hear rev k i h₁ h₂
  · by_contra h
    let i : Fin m := ⟨p,by omega⟩
    let k : Fin m := ⟨p+4,by omega⟩
    let a := (rot : Fin m → Fin m)^[p] first
    let b := (rot : Fin m → Fin m)^[5] a
    let x := twoCoreInnerSite ρ s 4 hn (b12CoreLabel rev j)
    have hi : ordered i = j := (orderedWord_at_run hmono i j).mpr ⟨le_rfl,by change p < q; omega⟩
    have hk : ordered k = j := (orderedWord_at_run hmono k j).mpr
      ⟨by change p ≤ p+4; omega,by change p+4 < q; omega⟩
    have hb : rot ((rot : Fin m → Fin m)^[k.val] first) = b := by
      change rot ((rot : Fin m → Fin m)^[p+4] first) = b
      rw [show p+4 = 4+p by omega,Function.iterate_add_apply]
      exact (Function.iterate_succ_apply' (rot : Fin m → Fin m) 4 a).symm
    have hrowi := hrow i
    have hrowk := hrow k
    change faceVertices (s.faces.get (row i)) =
      {(active a).val,(active (rot a)).val,
        (twoCoreInnerSite ρ s 4 hn (b12CoreLabel rev (ordered i))).val} at hrowi
    change faceVertices (s.faces.get (row k)) =
      {(active ((rot : Fin m → Fin m)^[k.val] first)).val,
        (active (rot ((rot : Fin m → Fin m)^[k.val] first))).val,
        (twoCoreInnerSite ρ s 4 hn (b12CoreLabel rev (ordered k))).val} at hrowk
    rw [hi] at hrowi
    rw [hk,hb] at hrowk
    have hcontra (right : Bool)
        (he : (finRotate s.B)^[6] (active a) = if right then next (active b) else active b) :=
      twoCore_common_neighbor_not_two_six_gaps ρ s (active a) (active b) x (row i) (row k)
        (by rw [hrowi]; simp) (by rw [hrowi]; simp [x])
        (by rw [hrowk]; simp) (by rw [hrowk]; simp [x])
        right 6 (by decide) (by decide) (by omega) he
    rcases b12_active_five ear a with he | he
    · apply hcontra false
      change (finRotate s.B)^[6] (Fin.cast hB.symm (b12Active ear a)) =
        Fin.cast hB.symm (b12Active ear b)
      rw [← b12_active_cast_rotate hB,he]
    · apply hcontra true
      change (finRotate s.B)^[6] (Fin.cast hB.symm (b12Active ear a)) =
        next (Fin.cast hB.symm (b12Active ear b))
      rw [← b12_active_cast_rotate hB,he,b12_active_cast_next hB]

end
end DiskCovering.N16.Lower.Classification
