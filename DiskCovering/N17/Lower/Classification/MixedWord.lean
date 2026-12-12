module

public import DiskCovering.N17.Lower.Classification.MixedCoordinates
public import DiskCovering.Geometry.FiniteComplex.FiniteAnnularWord

@[expose] public section

/-! The complete actual mixed-face cycle, with both coordinate directions
normalized and cut at its last inner step.  The outer coordinate keeps the
actual positive owner order.  Reversal changes the enumeration of the
same incidence cycle; the optional inner reflection only relabels inner
vertices.  Neither operation assumes a reflection symmetry of the points.
-/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.Geometry.FiniteComplex.FiniteCyclicList
open scoped BigOperators

noncomputable section

open scoped Classical

namespace MixedWordIndex

def reverse (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨n - 1 - i.val, by have := i.isLt; omega⟩
  invFun i := ⟨n - 1 - i.val, by have := i.isLt; omega⟩
  left_inv := by intro i; apply Fin.ext; dsimp; have := i.isLt; omega
  right_inv := by intro i; apply Fin.ext; dsimp; have := i.isLt; omega

@[simp] theorem reverse_symm (n : ℕ) : (reverse n).symm = reverse n := rfl

theorem reverse_next {n : ℕ} (i : Fin n) :
    reverse n (finRotate n i) = (finRotate n).symm (reverse n i) := by
  apply (finRotate n).injective
  rw [(finRotate n).apply_symm_apply]
  apply Fin.ext
  rw [finRotate_val]
  change ((n - 1 - (finRotate n i).val) + 1) % n = n - 1 - i.val
  rw [finRotate_val]
  by_cases hi : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    omega
  · have he : i.val + 1 = n := by have := i.isLt; omega
    rw [he, Nat.mod_self]
    have hn : 0 < n := by have := i.isLt; omega
    have hz : n - 1 - 0 + 1 = n := by omega
    rw [hz, Nat.mod_self]
    omega

theorem reverse_prev {n : ℕ} (i : Fin n) :
    reverse n ((finRotate n).symm i) = finRotate n (reverse n i) := by
  have h := reverse_next ((finRotate n).symm i)
  rw [(finRotate n).apply_symm_apply] at h
  have h' := congrArg (finRotate n) h
  simpa only [(finRotate n).apply_symm_apply] using h'.symm

def turn (n k : ℕ) : Equiv.Perm (Fin n) := (finRotate n) ^ k

theorem turn_apply {n : ℕ} (k : ℕ) (i : Fin n) :
    turn n k i = (finRotate n)^[k] i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
      simp only [turn, pow_succ, Equiv.Perm.mul_apply, Function.iterate_succ_apply]
      simpa only [turn] using ih (finRotate n i)

theorem turn_commute {n : ℕ} (k : ℕ) (i : Fin n) :
    turn n k (finRotate n i) = finRotate n (turn n k i) := by
  simp only [turn_apply]
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']

theorem turn_symm_commute {n : ℕ} (k : ℕ) (i : Fin n) :
    (turn n k).symm (finRotate n i) = finRotate n ((turn n k).symm i) := by
  apply (turn n k).injective
  rw [(turn n k).apply_symm_apply, turn_commute, (turn n k).apply_symm_apply]

theorem turn_from_zero {n : ℕ} (start : Fin n) :
    turn n start.val ⟨0, by have := start.isLt; omega⟩ = start := by
  apply Fin.ext
  rw [turn_apply, finRotate_iterate_val]
  simp only [Nat.zero_add, Nat.mod_eq_of_lt start.isLt]

theorem turn_from_start {n : ℕ} (start i : Fin n) :
    turn n start.val i = (finRotate n)^[i.val] start := by
  apply Fin.ext
  rw [turn_apply, finRotate_iterate_val, finRotate_iterate_val]
  rw [Nat.add_comm]

/-- A labelling commuting with the positive cycle is exactly a cyclic
shift.  This formula transports ear positions along the same cut. -/
theorem commuting_val {n : ℕ} (hn : 0 < n) (p : Fin n → Fin n)
    (hp : ∀ i, p (finRotate n i) = finRotate n (p i)) (i : Fin n) :
    (p i).val = ((p ⟨0, hn⟩).val + i.val) % n := by
  let zero : Fin n := ⟨0, hn⟩
  have hiter : ∀ k : ℕ, p ((finRotate n)^[k] zero) = (finRotate n)^[k] (p zero) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', hp, ih, Function.iterate_succ_apply']
  have hi : (finRotate n)^[i.val] zero = i := by
    apply Fin.ext
    rw [finRotate_iterate_val]
    simp only [zero, Nat.zero_add, Nat.mod_eq_of_lt i.isLt]
  have h := congrArg Fin.val (hiter i.val)
  rw [hi, finRotate_iterate_val] at h
  exact h

def Forward {L n : ℕ} (w : Fin L → Fin n) : Prop :=
  ∀ t, w t = w (finRotate L t) ∨ w (finRotate L t) = finRotate n (w t)

def Backward {L n : ℕ} (w : Fin L → Fin n) : Prop :=
  ∀ t, w t = w (finRotate L t) ∨ w t = finRotate n (w (finRotate L t))

theorem reverse_of_backward {L n : ℕ} (w : Fin L → Fin n) (h : Backward w) :
    Forward (fun t => w (reverse L t)) := by
  intro t
  have hs := h ((finRotate L).symm (reverse L t))
  rw [(finRotate L).apply_symm_apply] at hs
  dsimp only
  rw [reverse_next]
  exact hs.elim (fun he => Or.inl he.symm) (fun he => Or.inr he)

theorem reverse_of_forward {L n : ℕ} (w : Fin L → Fin n) (h : Forward w) :
    Backward (fun t => w (reverse L t)) := by
  intro t
  have hs := h ((finRotate L).symm (reverse L t))
  rw [(finRotate L).apply_symm_apply] at hs
  dsimp only
  rw [reverse_next]
  exact hs.elim (fun he => Or.inl he.symm) (fun he => Or.inr he)

theorem reverse_labels_of_backward {L n : ℕ} (w : Fin L → Fin n) (h : Backward w) :
    Forward (fun t => reverse n (w t)) := by
  intro t
  rcases h t with he | he
  · exact Or.inl (congrArg (reverse n) he)
  · right
    have hs := congrArg (reverse n) he
    rw [reverse_next] at hs
    have hh := congrArg (finRotate n) hs
    simpa only [(finRotate n).apply_symm_apply] using hh.symm

/-- Canonical index of a nonstationary unordered ring edge. -/
theorem edge_index_exists {L n : ℕ} (w : Fin L → Fin n)
    (hstep : ∀ t, w t = w (finRotate L t) ∨
      w (finRotate L t) = finRotate n (w t) ∨
      w t = finRotate n (w (finRotate L t)))
    (t : Fin L) (ht : w t ≠ w (finRotate L t)) :
    ∃ k : Fin n, s(w t, w (finRotate L t)) = s(k, finRotate n k) := by
  rcases hstep t with h | h | h
  · exact (ht h).elim
  · exact ⟨w t, by rw [h]⟩
  · exact ⟨w (finRotate L t), by rw [h]; exact Sym2.eq_swap⟩

theorem projection_surjective {L n : ℕ} (w : Fin L → Fin n)
    (hcover : ∀ k : Fin n, ∃ t, s(w t, w (finRotate L t)) = s(k, finRotate n k)) :
    Function.Surjective w := by
  intro k
  obtain ⟨t, ht⟩ := hcover k
  rcases Sym2.eq_iff.mp ht with ⟨h, _⟩ | ⟨_, h⟩
  · exact ⟨t, h⟩
  · exact ⟨finRotate L t, h⟩

theorem map_pair {A B : Type*} (f : A → B) {a b c d : A}
    (h : s(a, b) = s(c, d)) : s(f a, f b) = s(f c, f d) := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Sym2.eq_swap

def edgeIndex {L n : ℕ} (w : Fin L → Fin n)
    (hstep : ∀ t, w t = w (finRotate L t) ∨
      w (finRotate L t) = finRotate n (w t) ∨
      w t = finRotate n (w (finRotate L t)))
    (t : {t : Fin L // w t ≠ w (finRotate L t)}) : Fin n :=
  Classical.choose (edge_index_exists w hstep t.val t.property)

theorem edgeIndex_spec {L n : ℕ} (w : Fin L → Fin n)
    (hstep : ∀ t, w t = w (finRotate L t) ∨
      w (finRotate L t) = finRotate n (w t) ∨
      w t = finRotate n (w (finRotate L t)))
    (t : {t : Fin L // w t ≠ w (finRotate L t)}) :
    s(w t.val, w (finRotate L t.val)) =
      s(edgeIndex w hstep t, finRotate n (edgeIndex w hstep t)) :=
  Classical.choose_spec (edge_index_exists w hstep t.val t.property)

theorem edgeIndex_bijective {L n : ℕ} (hn : 3 ≤ n) (w : Fin L → Fin n)
    (hstep : ∀ t, w t = w (finRotate L t) ∨
      w (finRotate L t) = finRotate n (w t) ∨
      w t = finRotate n (w (finRotate L t)))
    (hunique : ∀ i j, w i ≠ w (finRotate L i) → w j ≠ w (finRotate L j) →
      s(w i, w (finRotate L i)) = s(w j, w (finRotate L j)) → i = j)
    (hcover : ∀ k : Fin n, ∃ t, s(w t, w (finRotate L t)) = s(k, finRotate n k)) :
    Function.Bijective (edgeIndex w hstep) := by
  constructor
  · intro i j he
    apply Subtype.ext
    apply hunique i.val j.val i.property j.property
    rw [edgeIndex_spec w hstep i, edgeIndex_spec w hstep j, he]
  · intro k
    obtain ⟨t, ht⟩ := hcover k
    have hne : w t ≠ w (finRotate L t) := by
      intro he
      rw [he] at ht
      rcases Sym2.eq_iff.mp ht with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · exact rotate_ne (by omega) k (h₁.symm.trans h₀)
      · exact rotate_ne (by omega) k (h₀.symm.trans h₁)
    refine ⟨⟨t, hne⟩, ?_⟩
    apply pair_index_injective hn
    exact (edgeIndex_spec w hstep ⟨t, hne⟩).symm.trans ht

end MixedWordIndex

namespace SupportedCycle
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N17.Lower.Classification.MixedWordIndex

variable {ρ : ℝ} {G : PreparedCover ρ} (S : SupportedCycle G) (R : G.OuterRingData)

theorem word_coordinates_injective : Function.Injective
    (fun t : Fin S.edgeCycle.length => (S.outerWord R t, S.innerWord t)) := by
  intro i j he
  apply S.edgeCycle.vertex_injective
  exact S.edge_coordinates_injective R he

theorem mixed_word_length : S.edgeCycle.length = R.count + S.cycle.length := by
  let P : Fin S.edgeCycle.length → Prop := fun t =>
    S.outerWord R t ≠ S.outerWord R (finRotate S.edgeCycle.length t)
  have hcomp (t : Fin S.edgeCycle.length) :
      ¬ P t ↔ S.innerWord t ≠ S.innerWord (finRotate S.edgeCycle.length t) := by
    constructor
    · intro ho hi
      have he : S.outerWord R t = S.outerWord R (finRotate S.edgeCycle.length t) := not_not.mp ho
      exact S.walk_coordinates_distinct R t (Prod.ext he hi)
    · intro hi ho
      rcases S.walk_step R t with ⟨he, _⟩ | ⟨he, _⟩
      · exact hi he.symm
      · exact ho he.symm
  let eqInner : {t : Fin S.edgeCycle.length // ¬ P t} ≃
      {t : Fin S.edgeCycle.length // S.innerWord t ≠ S.innerWord (finRotate S.edgeCycle.length t)} := {
    toFun := fun t => ⟨t.val, (hcomp t.val).mp t.property⟩
    invFun := fun t => ⟨t.val, (hcomp t.val).mpr t.property⟩
    left_inv := by intro t; rfl
    right_inv := by intro t; rfl }
  apply DiskCovering.Geometry.FiniteComplex.FiniteAnnularWord.length_of_partition_bijections P
    (edgeIndex (S.outerWord R) (S.outer_projection_step R))
    (fun t => edgeIndex S.innerWord (S.inner_projection_step R) (eqInner t))
  · exact edgeIndex_bijective R.count_ge_three (S.outerWord R)
      (S.outer_projection_step R) (S.outer_projection_unique R) (S.outer_projection_cover R)
  · exact (edgeIndex_bijective S.length_ge_three S.innerWord
      (S.inner_projection_step R) (S.inner_projection_unique R) (S.inner_projection_cover R)).comp
        eqInner.bijective

/-- Relabelling data before the inner cut.  `edge_pair` records the actual
old transition face, including the shift required by a reversed traversal. -/
structure ForwardFrame where
  position : Equiv.Perm (Fin S.edgeCycle.length)
  facePosition : Equiv.Perm (Fin S.edgeCycle.length)
  innerLabel : Equiv.Perm (Fin S.cycle.length)
  innerLabel_identity_or_reverse : innerLabel = Equiv.refl _ ∨ innerLabel = reverse S.cycle.length
  edge_pair : ∀ t,
    s(position t, position (finRotate S.edgeCycle.length t)) =
      s(facePosition t, finRotate S.edgeCycle.length (facePosition t))
  outer_forward : Forward (fun t => S.outerWord R (position t))
  inner_forward : Forward (fun t => innerLabel.symm (S.innerWord (position t)))

theorem forwardFrame_exists : Nonempty (S.ForwardFrame R) := by
  obtain ⟨ho, hi⟩ := S.projection_orientations R
  rcases ho with ho | ho
  · rcases hi with hi | hi
    · exact ⟨{
        position := Equiv.refl _
        facePosition := Equiv.refl _
        innerLabel := Equiv.refl _
        innerLabel_identity_or_reverse := Or.inl rfl
        edge_pair := fun _ => rfl
        outer_forward := ho
        inner_forward := hi }⟩
    · exact ⟨{
        position := Equiv.refl _
        facePosition := Equiv.refl _
        innerLabel := reverse S.cycle.length
        innerLabel_identity_or_reverse := Or.inr rfl
        edge_pair := fun _ => rfl
        outer_forward := ho
        inner_forward := reverse_labels_of_backward S.innerWord hi }⟩
  · have hedge (t : Fin S.edgeCycle.length) :
        s(reverse S.edgeCycle.length t, reverse S.edgeCycle.length (finRotate S.edgeCycle.length t)) =
        s((finRotate S.edgeCycle.length).symm (reverse S.edgeCycle.length t),
          finRotate S.edgeCycle.length ((finRotate S.edgeCycle.length).symm (reverse S.edgeCycle.length t))) := by
      rw [reverse_next, (finRotate S.edgeCycle.length).apply_symm_apply]
      exact Sym2.eq_swap
    rcases hi with hi | hi
    · exact ⟨{
        position := reverse S.edgeCycle.length
        facePosition := (reverse S.edgeCycle.length).trans (finRotate S.edgeCycle.length).symm
        innerLabel := reverse S.cycle.length
        innerLabel_identity_or_reverse := Or.inr rfl
        edge_pair := hedge
        outer_forward := reverse_of_backward (S.outerWord R) ho
        inner_forward := reverse_labels_of_backward _ (reverse_of_forward S.innerWord hi) }⟩
    · exact ⟨{
        position := reverse S.edgeCycle.length
        facePosition := (reverse S.edgeCycle.length).trans (finRotate S.edgeCycle.length).symm
        innerLabel := Equiv.refl _
        innerLabel_identity_or_reverse := Or.inl rfl
        edge_pair := hedge
        outer_forward := reverse_of_backward (S.outerWord R) ho
        inner_forward := reverse_of_backward S.innerWord hi }⟩

namespace ForwardFrame
open DiskCovering.Geometry.Basic (length)

variable {S R} (F : S.ForwardFrame R)

def outer (t : Fin S.edgeCycle.length) : Fin R.count := S.outerWord R (F.position t)
def inner (t : Fin S.edgeCycle.length) : Fin S.cycle.length := F.innerLabel.symm (S.innerWord (F.position t))

theorem inner_surjective : Function.Surjective F.inner := by
  exact F.innerLabel.symm.surjective.comp
    ((projection_surjective S.innerWord (S.inner_projection_cover R)).comp F.position.surjective)

theorem coordinates_injective : Function.Injective (fun t => (F.outer t, F.inner t)) := by
  intro i j he
  change (S.outerWord R (F.position i), F.innerLabel.symm (S.innerWord (F.position i))) =
    (S.outerWord R (F.position j), F.innerLabel.symm (S.innerWord (F.position j))) at he
  have ho : S.outerWord R (F.position i) = S.outerWord R (F.position j) :=
    congrArg (fun p : Fin R.count × Fin S.cycle.length => p.1) he
  have hi : S.innerWord (F.position i) = S.innerWord (F.position j) :=
    F.innerLabel.symm.injective (congrArg (fun p : Fin R.count × Fin S.cycle.length => p.2) he)
  apply F.position.injective
  apply S.word_coordinates_injective R
  exact Prod.ext ho hi

theorem one_stays (t : Fin S.edgeCycle.length) :
    F.outer t = F.outer (finRotate S.edgeCycle.length t) ∨
    F.inner t = F.inner (finRotate S.edgeCycle.length t) := by
  have hs := S.walk_step R (F.facePosition t)
  have hp := F.edge_pair t
  rcases Sym2.eq_iff.mp hp with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · rcases hs with ⟨hi, _⟩ | ⟨ho, _⟩
    · exact Or.inr (by dsimp only [inner]; rw [h₀, h₁, hi])
    · exact Or.inl (by dsimp only [outer]; rw [h₀, h₁, ho])
  · rcases hs with ⟨hi, _⟩ | ⟨ho, _⟩
    · exact Or.inr (by dsimp only [inner]; rw [h₀, h₁, hi])
    · exact Or.inl (by dsimp only [outer]; rw [h₀, h₁, ho])

theorem step (t : Fin S.edgeCycle.length) :
    (F.outer (finRotate S.edgeCycle.length t) = finRotate R.count (F.outer t) ∧
      F.inner (finRotate S.edgeCycle.length t) = F.inner t) ∨
    (F.outer (finRotate S.edgeCycle.length t) = F.outer t ∧
      F.inner (finRotate S.edgeCycle.length t) = finRotate S.cycle.length (F.inner t)) := by
  have hne : (F.outer t, F.inner t) ≠
      (F.outer (finRotate S.edgeCycle.length t), F.inner (finRotate S.edgeCycle.length t)) := by
    intro he
    exact rotate_ne (by have := S.edgeCycle.length_ge_three; omega) t
      (F.coordinates_injective he).symm
  rcases F.one_stays t with ho | hi
  · rcases F.inner_forward t with hstay | hfor
    · exact (hne (Prod.ext ho hstay)).elim
    · exact Or.inr ⟨ho.symm, hfor⟩
  · rcases F.outer_forward t with hstay | hfor
    · exact (hne (Prod.ext hstay hi)).elim
    · exact Or.inl ⟨hfor, hi.symm⟩

theorem face_members (t : Fin S.edgeCycle.length) :
    R.site (F.outer t) ∈ (S.walkFace (F.facePosition t)).val.val ∧
    S.cycle.vertex (F.innerLabel (F.inner t)) ∈ (S.walkFace (F.facePosition t)).val.val ∧
    R.site (F.outer (finRotate S.edgeCycle.length t)) ∈ (S.walkFace (F.facePosition t)).val.val ∧
    S.cycle.vertex (F.innerLabel (F.inner (finRotate S.edgeCycle.length t))) ∈
      (S.walkFace (F.facePosition t)).val.val := by
  have hm := S.walkFace_members R (F.facePosition t)
  have hp := F.edge_pair t
  simp only [outer, inner, Equiv.apply_symm_apply]
  rcases Sym2.eq_iff.mp hp with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · simpa only [h₀, h₁] using hm
  · simpa only [h₀, h₁] using And.intro hm.2.2.1 (And.intro hm.2.2.2 (And.intro hm.1 hm.2.1))

theorem inner_pair (t : Fin S.edgeCycle.length) :
    s(F.innerLabel (F.inner t), F.innerLabel (F.inner (finRotate S.edgeCycle.length t))) =
      s(S.innerWord (F.facePosition t),
        S.innerWord (finRotate S.edgeCycle.length (F.facePosition t))) := by
  simp only [inner, Equiv.apply_symm_apply]
  exact map_pair S.innerWord (F.edge_pair t)

theorem inner_stays_iff (t : Fin S.edgeCycle.length) :
    F.inner t = F.inner (finRotate S.edgeCycle.length t) ↔
      S.innerWord (F.facePosition t) = S.innerWord (finRotate S.edgeCycle.length (F.facePosition t)) := by
  have hp := F.edge_pair t
  rcases Sym2.eq_iff.mp hp with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · change F.innerLabel.symm (S.innerWord (F.position t)) =
      F.innerLabel.symm (S.innerWord (F.position (finRotate S.edgeCycle.length t))) ↔ _
    rw [h₀, h₁]
    exact ⟨fun h => F.innerLabel.symm.injective h, fun h => congrArg F.innerLabel.symm h⟩
  · change F.innerLabel.symm (S.innerWord (F.position t)) =
      F.innerLabel.symm (S.innerWord (F.position (finRotate S.edgeCycle.length t))) ↔ _
    rw [h₀, h₁]
    exact ⟨fun h => (F.innerLabel.symm.injective h).symm,
      fun h => congrArg F.innerLabel.symm h.symm⟩

theorem inner_unique (i j : Fin S.edgeCycle.length)
    (hi : F.inner i ≠ F.inner (finRotate S.edgeCycle.length i))
    (hj : F.inner j ≠ F.inner (finRotate S.edgeCycle.length j))
    (he : s(F.inner i, F.inner (finRotate S.edgeCycle.length i)) =
      s(F.inner j, F.inner (finRotate S.edgeCycle.length j))) : i = j := by
  apply F.facePosition.injective
  apply S.inner_projection_unique R (F.facePosition i) (F.facePosition j)
    (fun h => hi ((F.inner_stays_iff i).mpr h))
    (fun h => hj ((F.inner_stays_iff j).mpr h))
  exact (F.inner_pair i).symm.trans ((map_pair F.innerLabel he).trans (F.inner_pair j))

def innerZero (_F : S.ForwardFrame R) : Fin S.cycle.length := ⟨0, by have := S.length_ge_three; omega⟩
def innerLast (_F : S.ForwardFrame R) : Fin S.cycle.length := ⟨S.cycle.length - 1, by have := S.length_ge_three; omega⟩

theorem innerLast_next : finRotate S.cycle.length F.innerLast = F.innerZero := by
  apply Fin.ext
  rw [finRotate_val]
  change (S.cycle.length - 1 + 1) % S.cycle.length = 0
  rw [Nat.sub_add_cancel (by have := S.length_ge_three; omega), Nat.mod_self]

theorem label_closing_pair :
    s(F.innerLabel.symm F.innerLast, F.innerLabel.symm F.innerZero) = s(F.innerLast, F.innerZero) := by
  rcases F.innerLabel_identity_or_reverse with h | h
  · rw [h]
    rfl
  · rw [h, reverse_symm]
    have hlast : reverse S.cycle.length F.innerLast = F.innerZero := by
      apply Fin.ext
      change S.cycle.length - 1 - (S.cycle.length - 1) = 0
      omega
    have hzero : reverse S.cycle.length F.innerZero = F.innerLast := by
      apply Fin.ext
      change S.cycle.length - 1 - 0 = S.cycle.length - 1
      omega
    rw [hlast, hzero]
    exact Sym2.eq_swap

theorem closing_cover : ∃ t : Fin S.edgeCycle.length,
    s(F.inner t, F.inner (finRotate S.edgeCycle.length t)) = s(F.innerLast, F.innerZero) := by
  obtain ⟨old, hold⟩ := S.inner_projection_cover R F.innerLast
  rw [F.innerLast_next] at hold
  let t := F.facePosition.symm old
  have hp := F.inner_pair t
  rw [show F.facePosition t = old from F.facePosition.apply_symm_apply old, hold] at hp
  have hmap := map_pair F.innerLabel.symm hp
  simp only [Equiv.symm_apply_apply] at hmap
  exact ⟨t, hmap.trans F.label_closing_pair⟩

theorem closing_forward (t : Fin S.edgeCycle.length)
    (ht : s(F.inner t, F.inner (finRotate S.edgeCycle.length t)) = s(F.innerLast, F.innerZero)) :
    F.inner t = F.innerLast ∧ F.inner (finRotate S.edgeCycle.length t) = F.innerZero := by
  have hn : F.innerLast ≠ F.innerZero := by
    intro h
    have hv := congrArg Fin.val h
    change S.cycle.length - 1 = 0 at hv
    have := S.length_ge_three
    omega
  rcases F.inner_forward t with hstay | hfor
  · change F.inner t = F.inner (finRotate S.edgeCycle.length t) at hstay
    rw [hstay] at ht
    rcases Sym2.eq_iff.mp ht with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · exact (hn (h₀.symm.trans h₁)).elim
    · exact (hn (h₁.symm.trans h₀)).elim
  · change F.inner (finRotate S.edgeCycle.length t) = finRotate S.cycle.length (F.inner t) at hfor
    have hindex : F.inner t = F.innerLast := by
      apply pair_index_injective S.length_ge_three
      change s(F.inner t, finRotate S.cycle.length (F.inner t)) =
        s(F.innerLast, finRotate S.cycle.length F.innerLast)
      rw [← hfor, F.innerLast_next]
      exact ht
    exact ⟨hindex, by rw [hfor, hindex, F.innerLast_next]⟩

theorem unique_wrap (cut : Fin S.edgeCycle.length)
    (hcut : s(F.inner cut, F.inner (finRotate S.edgeCycle.length cut)) = s(F.innerLast, F.innerZero)) :
    ∀ t, (F.inner t).val + 1 = S.cycle.length →
      (F.inner (finRotate S.edgeCycle.length t)).val = 0 → t = cut := by
  intro t ht hn
  have hfirst : F.inner t = F.innerLast := Fin.ext (by
    change (F.inner t).val = S.cycle.length - 1
    omega)
  have hlast : F.inner (finRotate S.edgeCycle.length t) = F.innerZero := Fin.ext hn
  have hcut' := F.closing_forward cut hcut
  have hne : F.innerLast ≠ F.innerZero := by
    intro he
    have hv := congrArg Fin.val he
    change S.cycle.length - 1 = 0 at hv
    have := S.length_ge_three
    omega
  apply F.inner_unique t cut
  · rw [hfirst, hlast]
    exact hne
  · rw [hcut'.1, hcut'.2]
    exact hne
  · rw [hfirst, hlast, hcut]

end ForwardFrame

/-- The normal form and its original geometric identities.  The face map
is a bijection onto *all* actual mixed faces.  Coordinate relabellings are
recorded explicitly so the consumer can build the same actual rods. -/
structure NormalizedMixedWord where
  word : DiskCovering.Geometry.FiniteComplex.FiniteAnnularWord.OrderedWord R.count S.cycle.length
  length_eq : word.length = S.edgeCycle.length
  outerLabel : Equiv.Perm (Fin R.count)
  outerLabel_forward : ∀ i, outerLabel (finRotate R.count i) = finRotate R.count (outerLabel i)
  innerLabel : Equiv.Perm (Fin S.cycle.length)
  innerLabel_identity_or_reverse : innerLabel = Equiv.refl _ ∨ innerLabel = reverse S.cycle.length
  face : Fin word.length → G.MixedFace
  face_bijective : Function.Bijective face
  members : ∀ t,
    R.site (outerLabel (word.outer t)) ∈ (face t).val.val ∧
    S.cycle.vertex (innerLabel (word.inner t)) ∈ (face t).val.val ∧
    R.site (outerLabel (word.outer (finRotate word.length t))) ∈ (face t).val.val ∧
    S.cycle.vertex (innerLabel (word.inner (finRotate word.length t))) ∈ (face t).val.val

def normalizedMixedWord : S.NormalizedMixedWord R := by
  let F := Classical.choice (S.forwardFrame_exists R)
  let cut := Classical.choose F.closing_cover
  have hcut := Classical.choose_spec F.closing_cover
  let start := finRotate S.edgeCycle.length cut
  let cutMap := turn S.edgeCycle.length start.val
  let outerLabel := turn R.count (F.outer start).val
  let out : Fin S.edgeCycle.length → Fin R.count := fun t => outerLabel.symm (F.outer (cutMap t))
  let inn : Fin S.edgeCycle.length → Fin S.cycle.length := fun t => F.inner (cutMap t)
  have hcutNext (t : Fin S.edgeCycle.length) :
      cutMap (finRotate S.edgeCycle.length t) = finRotate S.edgeCycle.length (cutMap t) :=
    turn_commute start.val t
  have houterNext (i : Fin R.count) : outerLabel.symm (finRotate R.count i) =
      finRotate R.count (outerLabel.symm i) := turn_symm_commute (F.outer start).val i
  have hmono : Monotone inn := by
    have h := (cyclic_word_cut_forward F.inner F.inner_forward cut (F.unique_wrap cut hcut)).1
    simpa only [inn, cutMap, turn_from_start] using h
  have hfirst : out ⟨0, by have := S.edgeCycle.length_ge_three; omega⟩ =
      ⟨0, by have := R.count_ge_three; omega⟩ := by
    dsimp only [out]
    apply outerLabel.injective
    rw [outerLabel.apply_symm_apply]
    have hc : cutMap ⟨0, by have := S.edgeCycle.length_ge_three; omega⟩ = start := turn_from_zero start
    rw [hc]
    exact (turn_from_zero (F.outer start)).symm
  have hstep (t : Fin S.edgeCycle.length) :
      (out (finRotate S.edgeCycle.length t) = finRotate R.count (out t) ∧
        inn (finRotate S.edgeCycle.length t) = inn t) ∨
      (out (finRotate S.edgeCycle.length t) = out t ∧
        inn (finRotate S.edgeCycle.length t) = finRotate S.cycle.length (inn t)) := by
    rcases F.step (cutMap t) with ⟨ho, hi⟩ | ⟨ho, hi⟩
    · left
      dsimp only [out, inn]
      rw [hcutNext, ho, hi, houterNext]
      exact ⟨rfl, rfl⟩
    · right
      dsimp only [out, inn]
      rw [hcutNext, ho, hi]
      exact ⟨rfl, rfl⟩
  let W : DiskCovering.Geometry.FiniteComplex.FiniteAnnularWord.OrderedWord R.count S.cycle.length := {
    outer_pos := by have := R.count_ge_three; omega
    inner_ge_two := by have := S.length_ge_three; omega
    length := S.edgeCycle.length
    length_eq := S.mixed_word_length R
    outer := out
    inner := inn
    inner_monotone := hmono
    inner_surjective := F.inner_surjective.comp cutMap.surjective
    outer_first := hfirst
    step := hstep }
  refine {
    word := W
    length_eq := rfl
    outerLabel := outerLabel
    outerLabel_forward := fun i => turn_commute (F.outer start).val i
    innerLabel := F.innerLabel
    innerLabel_identity_or_reverse := F.innerLabel_identity_or_reverse
    face := fun t => S.walkFace (F.facePosition (cutMap t))
    face_bijective := (S.walkFace_bijective.comp F.facePosition.bijective).comp cutMap.bijective
    members := ?_ }
  intro t
  have hm := F.face_members (cutMap t)
  change R.site (outerLabel (out t)) ∈ (S.walkFace (F.facePosition (cutMap t))).val.val ∧
    S.cycle.vertex (F.innerLabel (inn t)) ∈ (S.walkFace (F.facePosition (cutMap t))).val.val ∧
    R.site (outerLabel (out (finRotate S.edgeCycle.length t))) ∈
      (S.walkFace (F.facePosition (cutMap t))).val.val ∧
    S.cycle.vertex (F.innerLabel (inn (finRotate S.edgeCycle.length t))) ∈
      (S.walkFace (F.facePosition (cutMap t))).val.val
  simpa only [out, inn, Equiv.apply_symm_apply, hcutNext] using hm

namespace NormalizedMixedWord
open DiskCovering.Geometry.Basic (length)

variable {S R} (N : S.NormalizedMixedWord R)

def outerSite (k : ℕ) : Fin 17 := R.site (N.outerLabel (N.word.outerIndex k))
def innerSite (j : Fin S.cycle.length) : Fin 17 := S.cycle.vertex (N.innerLabel j)

theorem innerSite_inner (j : Fin S.cycle.length) : G.InnerSite (N.innerSite j) :=
  S.vertex_inner (N.innerLabel j)

theorem outerSite_outer (k : ℕ) : ¬ G.InnerSite (N.outerSite k) :=
  R.outer (N.outerLabel (N.word.outerIndex k))

theorem outerSite_ne_innerSite (k : ℕ) (j : Fin S.cycle.length) :
    N.outerSite k ≠ N.innerSite j := by
  intro h
  exact N.outerSite_outer k (h.symm ▸ N.innerSite_inner j)

theorem innerSite_injective : Function.Injective N.innerSite :=
  S.cycle.vertex_injective.comp N.innerLabel.injective

theorem outerSite_next_ne (k : ℕ) : N.outerSite k ≠ N.outerSite (k + 1) := by
  intro h
  have he := N.outerLabel.injective (R.site_injective h)
  rw [N.word.outerIndex_next] at he
  exact rotate_ne (by have := R.count_ge_three; omega) _ he.symm

/-- Every BBI term in the fan word is the same original mixed face and
has exactly the displayed original sites. -/
theorem bbi_face (j : Fin S.cycle.length) (h : ℕ) (hh : h < N.word.fan j) :
    (N.face (N.word.runIndex j h hh.le)).val.val =
      {N.outerSite (N.word.fanPrefix j.val + h),
        N.outerSite (N.word.fanPrefix j.val + h + 1), N.innerSite j} := by
  let t := N.word.runIndex j h hh.le
  have hm := N.members t
  dsimp only [t] at hm
  have hs := N.word.bbi_step j h hh
  have ha : N.outerSite (N.word.fanPrefix j.val + h) ∈ (N.face t).val.val := by
    simpa only [hs.1, outerSite] using hm.1
  have hb : N.outerSite (N.word.fanPrefix j.val + h + 1) ∈ (N.face t).val.val := by
    simpa only [hs.2.1, outerSite] using hm.2.2.1
  have hc : N.innerSite j ∈ (N.face t).val.val := by
    simpa only [hs.2.2.1, innerSite] using hm.2.1
  exact G.face_eq_three (N.face t).val _ _ _ (N.outerSite_next_ne _)
    (N.outerSite_ne_innerSite _ j) (N.outerSite_ne_innerSite _ j) ha hb hc

/-- Every BII guard term is also its original face, with its original
two inner endpoints.  This remains valid when the fan length is zero. -/
theorem bii_face (j : Fin S.cycle.length) :
    (N.face (N.word.lastIndex j)).val.val =
      {N.outerSite (N.word.fanPrefix (j.val + 1)), N.innerSite j,
        N.innerSite (finRotate S.cycle.length j)} := by
  have hm := N.members (N.word.lastIndex j)
  have hs := N.word.bii_step j
  have ha : N.outerSite (N.word.fanPrefix (j.val + 1)) ∈
      (N.face (N.word.lastIndex j)).val.val := by
    simpa only [hs.1, outerSite] using hm.1
  have hb : N.innerSite j ∈ (N.face (N.word.lastIndex j)).val.val := by
    simpa only [hs.2.2.1, innerSite] using hm.2.1
  have hc : N.innerSite (finRotate S.cycle.length j) ∈ (N.face (N.word.lastIndex j)).val.val := by
    simpa only [hs.2.2.2, innerSite] using hm.2.2.2
  exact G.face_eq_three (N.face (N.word.lastIndex j)).val _ _ _
    (N.outerSite_ne_innerSite _ j) (N.outerSite_ne_innerSite _ _)
    (N.innerSite_injective.ne (rotate_ne (by have := S.length_ge_three; omega) j).symm)
    ha hb hc

theorem face_normal_form (f : G.MixedFace) :
    (∃ j : Fin S.cycle.length, ∃ h : ℕ, ∃ hh : h < N.word.fan j,
      f = N.face (N.word.runIndex j h hh.le)) ∨
    ∃ j : Fin S.cycle.length, f = N.face (N.word.lastIndex j) := by
  obtain ⟨t, rfl⟩ := N.face_bijective.2 f
  rcases N.word.step_normal_form t with ⟨j, h, hh, he⟩ | ⟨j, he⟩
  · exact Or.inl ⟨j, h, hh, congrArg N.face he⟩
  · exact Or.inr ⟨j, congrArg N.face he⟩

end NormalizedMixedWord

end SupportedCycle

end
end DiskCovering.N17.Lower.Classification
