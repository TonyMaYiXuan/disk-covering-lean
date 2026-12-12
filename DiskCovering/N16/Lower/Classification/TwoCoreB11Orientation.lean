module

public import DiskCovering.N16.Lower.Classification.TwoCoreB11Word
public import DiskCovering.Geometry.FiniteComplex.FiniteRingWord
public import DiskCovering.N16.Lower.Classification.InnerFanFiniteBridge

@[expose] public section

/-! The original B11 boundary edges see the five inner sites in one cyclic order. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open Root DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles

private theorem b11_next_eq_rotate {n : ℕ} (i : Fin n) :
    next i = finRotate n i := Fin.ext (finRotate_val i).symm

private theorem five_ring_edge_injective :
    Function.Injective (fun k : Fin 5 => s(k,finRotate 5 k)) := by
  have h : ∀ i j : Fin 5, s(i,finRotate 5 i) = s(j,finRotate 5 j) → i = j := by
    decide +kernel
  intro i j hij
  exact h i j hij

theorem TwoCoreSupportedCycle.B11_word_orientation {ρ : ℝ} {s : TwoCoreInput ρ}
    {hn : 5 = s.I} (c : TwoCoreSupportedCycle ρ s 5 hn) (hB : s.B = 11)
    (word : Fin s.B → Fin 5) (row : Fin s.B → Fin s.faces.length)
    (hrow : ∀ i, faceVertices (s.faces.get (row i)) =
      {(twoCoreOwnerAfter ρ s i 0).val,(twoCoreOwnerAfter ρ s i 1).val,
        (twoCoreInnerSite ρ s 5 hn (word i)).val}) :
    (∀ i, word i = word (finRotate s.B i) ∨ word (finRotate s.B i) = finRotate 5 (word i)) ∨
    (∀ i, word i = word (finRotate s.B i) ∨ word i = finRotate 5 (word (finRotate s.B i))) := by
  have hchange (i : Fin s.B) (hi : word i ≠ word (finRotate s.B i)) :
      ∃ k : Fin 5, c.guardIndex k = finRotate s.B i ∧
        s(word i,word (finRotate s.B i)) = s(k,finRotate 5 k) := by
    obtain ⟨k,hg,hstep⟩ := c.B11_word_change hB word row hrow i hi
    refine ⟨k,hg,?_⟩
    rcases hstep with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨h₁,h₂.trans (b11_next_eq_rotate k)⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨h₂.trans (b11_next_eq_rotate k),h₁⟩)
  apply cyclic_word_ring_orientation (by omega) word
  · intro i
    by_cases hi : word i = word (finRotate s.B i)
    · exact Or.inl hi
    · obtain ⟨k,_,hs⟩ := c.B11_word_change hB word row hrow i hi
      rcases hs with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Or.inr (Or.inl (by simpa only [h₁,b11_next_eq_rotate] using h₂))
      · exact Or.inr (Or.inr (by simpa only [h₁,b11_next_eq_rotate] using h₂))
  · intro i j hi hj he
    obtain ⟨a,ha,hea⟩ := hchange i hi
    obtain ⟨b,hb,heb⟩ := hchange j hj
    have hab := five_ring_edge_injective (hea.symm.trans (he.trans heb))
    apply (finRotate s.B).injective
    exact ha.symm.trans (by rw [hab,hb])
  · intro k
    let i := (finRotate s.B).symm (c.guardIndex k)
    have hi : finRotate s.B i = c.guardIndex k := (finRotate s.B).apply_symm_apply _
    have hne := c.B11_guard_changes_word hB word row hrow k
    have hne' : word i ≠ word (finRotate s.B i) := by
      rw [hi]
      exact hne
    obtain ⟨j,hj,hstep⟩ := hchange i hne'
    have he := c.guardIndex_injective (hj.trans hi)
    exact ⟨i,he ▸ hstep⟩

/-- Reflect the inner labels if necessary while fixing the fan pivot. -/
def b11CoreLabel (reverse : Bool) (j : Fin 5) : Fin 5 :=
  if reverse then ⟨(5-j.val)%5, by omega⟩ else j

theorem b11CoreLabel_involutive (reverse : Bool) (j : Fin 5) :
    b11CoreLabel reverse (b11CoreLabel reverse j) = j := by
  cases reverse <;> revert j <;> decide +kernel

private theorem b11_core_step_forward (rev : Bool) (x y : Fin 5) :
    (if rev then x = finRotate 5 y else y = finRotate 5 x) →
    b11CoreLabel rev y = finRotate 5 (b11CoreLabel rev x) := by
  cases rev <;> revert x y <;> decide +kernel

/-- Old edge label corresponding to the j-th edge in the normalized order. -/
def b11CoreEdge (rev : Bool) (j : Fin 5) : Fin 5 :=
  if rev then b11CoreLabel rev (finRotate 5 j) else j

theorem b11CoreEdge_ends (rev : Bool) (j : Fin 5) :
    s(b11CoreEdge rev j,next (b11CoreEdge rev j)) =
      s(b11CoreLabel rev j,b11CoreLabel rev (finRotate 5 j)) := by
  cases rev <;> revert j <;> decide +kernel

/-- The first actual core edge of the two-edge block at normalized inner label j. -/
def b11UnitEdge (rev : Bool) (j : Fin 5) : Fin 5 :=
  b11CoreEdge rev (if rev then j else (finRotate 5).symm j)

theorem b11UnitEdge_injective (rev : Bool) : Function.Injective (b11UnitEdge rev) := by
  have h : ∀ a b : Fin 5, b11UnitEdge rev a = b11UnitEdge rev b → a = b := by
    cases rev <;> decide +kernel
  intro i j hij
  exact h i j hij

theorem b11UnitEdge_ends (rev : Bool) (j : Fin 5) :
    (b11UnitEdge rev j = b11CoreEdge rev ((finRotate 5).symm j) ∧
      next (b11UnitEdge rev j) = b11CoreEdge rev j) ∨
    (b11UnitEdge rev j = b11CoreEdge rev j ∧
      next (b11UnitEdge rev j) = b11CoreEdge rev ((finRotate 5).symm j)) := by
  cases rev <;> revert j <;> decide +kernel

private theorem five_ring_edge_injective_next :
    Function.Injective (fun k : Fin 5 => s(k,next k)) := by
  have h : ∀ i j : Fin 5, s(i,next i) = s(j,next j) → i = j := by decide +kernel
  intro i j hij
  exact h i j hij

/-- Cut the original B11 boundary word at the last-to-first transition.
The positive direction of the outer owner cycle is preserved. -/
theorem TwoCoreSupportedCycle.B11_ordered_word {ρ : ℝ} {s : TwoCoreInput ρ}
    {hn : 5 = s.I} (c : TwoCoreSupportedCycle ρ s 5 hn) (hB : s.B = 11)
    (word : Fin s.B → Fin 5) (row : Fin s.B → Fin s.faces.length)
    (hrow : ∀ i, faceVertices (s.faces.get (row i)) =
      {(twoCoreOwnerAfter ρ s i 0).val,(twoCoreOwnerAfter ρ s i 1).val,
        (twoCoreInnerSite ρ s 5 hn (word i)).val}) :
    ∃ (rev : Bool) (first : Fin s.B),
      let index := fun i : Fin s.B => (finRotate s.B)^[i.val] first
      let ordered := fun i : Fin s.B => b11CoreLabel rev (word (index i))
      Monotone ordered ∧ Function.Surjective ordered ∧
      ∀ i j : Fin s.B, index j = finRotate s.B (index i) →
        ∀ k : Fin 5, ordered i = k → ordered j = finRotate 5 k →
          c.guardIndex (b11CoreEdge rev k) = index j := by
  have hstep := c.B11_word_orientation hB word row hrow
  obtain ⟨rev, hstep⟩ : ∃ rev : Bool,
      ∀ i, word i = word (finRotate s.B i) ∨
        (if rev then word i = finRotate 5 (word (finRotate s.B i))
          else word (finRotate s.B i) = finRotate 5 (word i)) := by
    rcases hstep with h | h
    · exact ⟨false,by simpa using h⟩
    · exact ⟨true,by simpa using h⟩
  let normalized := b11CoreLabel rev ∘ word
  have hforward (i : Fin s.B) : normalized i = normalized (finRotate s.B i) ∨
      normalized (finRotate s.B i) = finRotate 5 (normalized i) := by
    rcases hstep i with h | h
    · exact Or.inl (congrArg (b11CoreLabel rev) h)
    · exact Or.inr (b11_core_step_forward rev _ _ h)
  have htrans (i : Fin s.B) (k : Fin 5) (h₀ : normalized i = k)
      (h₁ : normalized (finRotate s.B i) = finRotate 5 k) :
      c.guardIndex (b11CoreEdge rev k) = finRotate s.B i := by
    have hne : ∀ k : Fin 5, k ≠ finRotate 5 k := by decide +kernel
    have hw : word i ≠ word (finRotate s.B i) := by
      intro he
      exact hne k (h₀.symm.trans ((congrArg (b11CoreLabel rev) he).trans h₁))
    obtain ⟨e,hg,he⟩ := c.B11_word_change hB word row hrow i hw
    have hi : word i = b11CoreLabel rev k :=
      (b11CoreLabel_involutive rev _).symm.trans (congrArg (b11CoreLabel rev) h₀)
    have hj : word (finRotate s.B i) = b11CoreLabel rev (finRotate 5 k) :=
      (b11CoreLabel_involutive rev _).symm.trans (congrArg (b11CoreLabel rev) h₁)
    have hedge : s(e,next e) = s(word i,word (finRotate s.B i)) := by
      rcases he with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨ha.symm,hb.symm⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨ha.symm,hb.symm⟩)
    rw [hi,hj,← b11CoreEdge_ends rev k] at hedge
    rw [← five_ring_edge_injective_next hedge,hg]
  have hs (k : Fin 5) : ∃ i, normalized i = k := by
    let e := b11CoreEdge rev k
    let i := (finRotate s.B).symm (c.guardIndex e)
    have hrot : finRotate s.B i = c.guardIndex e := (finRotate s.B).apply_symm_apply _
    have hne : word i ≠ word (finRotate s.B i) := by
      rw [hrot]
      exact c.B11_guard_changes_word hB word row hrow e
    obtain ⟨g,hg,hxy⟩ := c.B11_word_change hB word row hrow i hne
    have he := c.guardIndex_injective (hg.trans hrot)
    rw [he] at hxy
    have hp : s(normalized i,normalized (finRotate s.B i)) = s(k,finRotate 5 k) := by
      have he' : s(word i,word (finRotate s.B i)) = s(e,next e) := by
        rcases hxy with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨h₀,h₁⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨h₁,h₀⟩)
      have hh := congrArg (Sym2.map (b11CoreLabel rev)) (he'.trans (b11CoreEdge_ends rev k))
      simpa only [Sym2.map_mk,normalized,Function.comp_apply,
        b11CoreLabel_involutive rev k,b11CoreLabel_involutive rev (finRotate 5 k)] using hh
    rcases Sym2.eq_iff.mp hp with ⟨h,_⟩ | ⟨_,h⟩
    · exact ⟨i,h⟩
    · exact ⟨finRotate s.B i,h⟩
  let cut := (finRotate s.B).symm (c.guardIndex (b11CoreEdge rev 4))
  have hcut (i : Fin s.B) (h₀ : (normalized i).val + 1 = 5)
      (h₁ : (normalized (finRotate s.B i)).val = 0) : i = cut := by
    have hi : normalized i = 4 := Fin.ext (by omega)
    have hj : normalized (finRotate s.B i) = finRotate 5 4 := Fin.ext h₁
    exact (finRotate s.B).injective
      ((htrans i 4 hi hj).symm.trans ((finRotate s.B).apply_symm_apply _).symm)
  let first := finRotate s.B cut
  refine ⟨rev,first,(cyclic_word_cut_forward normalized hforward cut hcut).1,?_,?_⟩
  · intro k
    obtain ⟨i,hi⟩ := hs k
    refine ⟨(finCycle first).symm i,?_⟩
    change normalized ((finRotate s.B)^[(↑((finCycle first).symm i) : ℕ)] first) = k
    rw [← finCycle_eq_cycle_iteration, Equiv.apply_symm_apply,hi]
  · intro i j hj k h₀ h₁
    change (finRotate s.B)^[j.val] first =
      finRotate s.B ((finRotate s.B)^[i.val] first) at hj
    change normalized ((finRotate s.B)^[j.val] first) = finRotate 5 k at h₁
    rw [hj] at h₁
    exact (htrans _ k h₀ h₁).trans hj.symm

end DiskCovering.N16.Lower.Classification
