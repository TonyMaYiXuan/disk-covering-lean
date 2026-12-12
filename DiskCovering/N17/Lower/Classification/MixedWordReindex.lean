module

public import DiskCovering.N17.Lower.Classification.MixedWord

@[expose] public section

/-! Cyclically choose a different first inner vertex in an actual collar
word.  The word positions and outer origin are cut at the same guard;
the original positive outer order, original mixed faces, and their entire
range remain fixed as geometric objects.  This operation supplies the
kernel-pivot alignment for all four rotation classes of a hexagon and
the unique rotation class of a quadrilateral or pentagon.
-/

namespace DiskCovering.N17.Lower.Classification
open DiskCovering.Geometry.Basic (length)
namespace MixedWordReindex
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.Geometry.FiniteComplex.FiniteAnnularWord
open DiskCovering.Geometry.FiniteComplex.FiniteCyclicList
open DiskCovering.N17.Lower.Classification.MixedWordIndex
open scoped Classical

noncomputable section

variable {M I : ℕ}

structure Rotation (W : OrderedWord M I) where
  word : OrderedWord M I
  length_eq : word.length = W.length
  position : Fin word.length ≃ Fin W.length
  position_next : ∀ t, position (finRotate word.length t) = finRotate W.length (position t)
  outerShift : Equiv.Perm (Fin M)
  innerShift : Equiv.Perm (Fin I)
  outerShift_forward : ∀ i, outerShift (finRotate M i) = finRotate M (outerShift i)
  innerShift_forward : ∀ i, innerShift (finRotate I i) = finRotate I (innerShift i)
  outer_binding : ∀ t, outerShift (word.outer t) = W.outer (position t)
  inner_binding : ∀ t, innerShift (word.inner t) = W.inner (position t)

def atPivot (W : OrderedWord M I) (pivot : Fin I) : Rotation W := by
  let previous := (finRotate I).symm pivot
  let cut := W.lastIndex previous
  let start := finRotate W.length cut
  let position := turn W.length start.val
  let innerShift := turn I pivot.val
  let outerShift := turn M (W.outer start).val
  let rawInner : Fin W.length → Fin I := fun t => innerShift.symm (W.inner t)
  let out : Fin W.length → Fin M := fun t => outerShift.symm (W.outer (position t))
  let inn : Fin W.length → Fin I := fun t => rawInner (position t)
  let zeroI : Fin I := ⟨0, by have := W.inner_ge_two; omega⟩
  let lastI : Fin I := ⟨I - 1, by have := W.inner_ge_two; omega⟩
  have hlastNext : finRotate I lastI = zeroI := by
    apply Fin.ext
    rw [finRotate_val]
    change (I - 1 + 1) % I = 0
    rw [Nat.sub_add_cancel (by have := W.inner_ge_two; omega), Nat.mod_self]
  have hshiftZero : innerShift zeroI = pivot := turn_from_zero pivot
  have hshiftLast : innerShift lastI = previous := by
    apply (finRotate I).injective
    rw [← turn_commute, hlastNext, hshiftZero]
    exact ((finRotate I).apply_symm_apply pivot).symm
  have hforward : Forward rawInner := by
    intro t
    rcases W.step t with ⟨_, hi⟩ | ⟨_, hi⟩
    · exact Or.inl (congrArg innerShift.symm hi.symm)
    · right
      dsimp only [rawInner]
      rw [hi, turn_symm_commute]
  have hunique : ∀ t, (rawInner t).val + 1 = I →
      (rawInner (finRotate W.length t)).val = 0 → t = cut := by
    intro t ht hn
    have hfirst : rawInner t = lastI := Fin.ext (by
      change (rawInner t).val = I - 1
      omega)
    have hnext : rawInner (finRotate W.length t) = zeroI := Fin.ext hn
    have hne : rawInner t ≠ rawInner (finRotate W.length t) := by
      rw [hfirst, hnext]
      intro he
      have hv := congrArg Fin.val he
      change I - 1 = 0 at hv
      have := W.inner_ge_two
      omega
    have hchange : W.inner t ≠ W.inner (finRotate W.length t) := by
      intro he
      exact hne (congrArg innerShift.symm he)
    have htlast := W.changing_step_lastIndex t hchange
    have hj : W.inner t = previous := by
      have hh := congrArg innerShift hfirst
      simpa only [rawInner, Equiv.apply_symm_apply, hshiftLast] using hh
    simpa only [cut, hj] using htlast
  have hmono : Monotone inn := by
    have h := (cyclic_word_cut_forward rawInner hforward cut hunique).1
    simpa only [inn, position, turn_from_start] using h
  have hposNext (t : Fin W.length) :
      position (finRotate W.length t) = finRotate W.length (position t) :=
    turn_commute start.val t
  have houtNext (i : Fin M) : outerShift.symm (finRotate M i) =
      finRotate M (outerShift.symm i) := turn_symm_commute (W.outer start).val i
  have hinNext (i : Fin I) : innerShift.symm (finRotate I i) =
      finRotate I (innerShift.symm i) := turn_symm_commute pivot.val i
  have hfirst : out ⟨0, W.length_pos⟩ = ⟨0, W.outer_pos⟩ := by
    dsimp only [out]
    apply outerShift.injective
    rw [outerShift.apply_symm_apply]
    have hz : position ⟨0, W.length_pos⟩ = start := turn_from_zero start
    rw [hz]
    exact (turn_from_zero (W.outer start)).symm
  have hstep (t : Fin W.length) :
      (out (finRotate W.length t) = finRotate M (out t) ∧
        inn (finRotate W.length t) = inn t) ∨
      (out (finRotate W.length t) = out t ∧
        inn (finRotate W.length t) = finRotate I (inn t)) := by
    rcases W.step (position t) with ⟨ho, hi⟩ | ⟨ho, hi⟩
    · left
      dsimp only [out, inn, rawInner]
      rw [hposNext, ho, hi, houtNext]
      exact ⟨rfl, rfl⟩
    · right
      dsimp only [out, inn, rawInner]
      rw [hposNext, ho, hi, hinNext]
      exact ⟨rfl, rfl⟩
  let newWord : OrderedWord M I := {
    outer_pos := W.outer_pos
    inner_ge_two := W.inner_ge_two
    length := W.length
    length_eq := W.length_eq
    outer := out
    inner := inn
    inner_monotone := hmono
    inner_surjective := innerShift.symm.surjective.comp (W.inner_surjective.comp position.surjective)
    outer_first := hfirst
    step := hstep }
  exact {
    word := newWord
    length_eq := rfl
    position := position
    position_next := hposNext
    outerShift := outerShift
    innerShift := innerShift
    outerShift_forward := fun i => turn_commute (W.outer start).val i
    innerShift_forward := fun i => turn_commute pivot.val i
    outer_binding := fun _ => outerShift.apply_symm_apply _
    inner_binding := fun _ => innerShift.apply_symm_apply _ }

theorem atPivot_innerShift (W : OrderedWord M I) (pivot : Fin I) :
    (atPivot W pivot).innerShift = turn I pivot.val := rfl

end
end MixedWordReindex

namespace SupportedCycle.NormalizedMixedWord
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open DiskCovering.Geometry.FiniteComplex.FiniteCyclicList
open DiskCovering.N17.Lower.Classification.MixedWordIndex

noncomputable section

variable {ρ : ℝ} {G : PreparedCover ρ} {S : SupportedCycle G} {R : G.OuterRingData}

/-- A cyclic reindexing of a normalized actual word.  All original face
identities are transported by the same position equivalence. -/
structure Reindexed (N : S.NormalizedMixedWord R) where
  rotation : DiskCovering.N17.Lower.Classification.MixedWordReindex.Rotation N.word

def atInnerPivot (N : S.NormalizedMixedWord R) (pivot : Fin S.cycle.length) : N.Reindexed :=
  ⟨DiskCovering.N17.Lower.Classification.MixedWordReindex.atPivot N.word pivot⟩

namespace Reindexed
open DiskCovering.Geometry.Basic (length)

variable {N : S.NormalizedMixedWord R} (D : N.Reindexed)

def word := D.rotation.word
def outerLabel : Equiv.Perm (Fin R.count) := D.rotation.outerShift.trans N.outerLabel
def innerLabel : Equiv.Perm (Fin S.cycle.length) := D.rotation.innerShift.trans N.innerLabel
def face (t : Fin D.word.length) : G.MixedFace := N.face (D.rotation.position t)
def outerSite (k : ℕ) : Fin 17 := R.site (D.outerLabel (D.word.outerIndex k))
def innerSite (j : Fin S.cycle.length) : Fin 17 := S.cycle.vertex (D.innerLabel j)

theorem outerLabel_forward (i : Fin R.count) :
    D.outerLabel (finRotate R.count i) = finRotate R.count (D.outerLabel i) := by
  change N.outerLabel (D.rotation.outerShift (finRotate R.count i)) = _
  rw [D.rotation.outerShift_forward, N.outerLabel_forward]
  rfl

theorem face_bijective : Function.Bijective D.face :=
  N.face_bijective.comp D.rotation.position.bijective

theorem members (t : Fin D.word.length) :
    R.site (D.outerLabel (D.word.outer t)) ∈ (D.face t).val.val ∧
    S.cycle.vertex (D.innerLabel (D.word.inner t)) ∈ (D.face t).val.val ∧
    R.site (D.outerLabel (D.word.outer (finRotate D.word.length t))) ∈ (D.face t).val.val ∧
    S.cycle.vertex (D.innerLabel (D.word.inner (finRotate D.word.length t))) ∈ (D.face t).val.val := by
  change Fin D.rotation.word.length at t
  have h := N.members (D.rotation.position t)
  change R.site (N.outerLabel (D.rotation.outerShift (D.rotation.word.outer t))) ∈
      (N.face (D.rotation.position t)).val.val ∧
    S.cycle.vertex (N.innerLabel (D.rotation.innerShift (D.rotation.word.inner t))) ∈
      (N.face (D.rotation.position t)).val.val ∧
    R.site (N.outerLabel (D.rotation.outerShift
      (D.rotation.word.outer (finRotate D.rotation.word.length t)))) ∈
      (N.face (D.rotation.position t)).val.val ∧
    S.cycle.vertex (N.innerLabel (D.rotation.innerShift
      (D.rotation.word.inner (finRotate D.rotation.word.length t)))) ∈
      (N.face (D.rotation.position t)).val.val
  rw [D.rotation.outer_binding t, D.rotation.inner_binding t,
    D.rotation.outer_binding (finRotate D.rotation.word.length t),
    D.rotation.inner_binding (finRotate D.rotation.word.length t), D.rotation.position_next]
  exact h

theorem innerSite_injective : Function.Injective D.innerSite :=
  S.cycle.vertex_injective.comp D.innerLabel.injective

theorem outerSite_ne_innerSite (k : ℕ) (j : Fin S.cycle.length) :
    D.outerSite k ≠ D.innerSite j := by
  intro h
  have hi : G.InnerSite (D.innerSite j) := S.vertex_inner (D.innerLabel j)
  exact R.outer _ (h.symm ▸ hi)

theorem outerSite_next_ne (k : ℕ) : D.outerSite k ≠ D.outerSite (k + 1) := by
  intro h
  have he := D.outerLabel.injective (R.site_injective h)
  rw [D.word.outerIndex_next] at he
  exact rotate_ne (by have := R.count_ge_three; omega) _ he.symm

theorem bbi_face (j : Fin S.cycle.length) (h : ℕ) (hh : h < D.word.fan j) :
    (D.face (D.word.runIndex j h hh.le)).val.val =
      {D.outerSite (D.word.fanPrefix j.val + h),
        D.outerSite (D.word.fanPrefix j.val + h + 1), D.innerSite j} := by
  let t := D.word.runIndex j h hh.le
  have hm := D.members t
  dsimp only [t] at hm
  have hs := D.word.bbi_step j h hh
  exact G.face_eq_three (D.face t).val _ _ _ (D.outerSite_next_ne _)
    (D.outerSite_ne_innerSite _ j) (D.outerSite_ne_innerSite _ j)
    (by simpa only [hs.1, outerSite] using hm.1)
    (by simpa only [hs.2.1, outerSite] using hm.2.2.1)
    (by simpa only [hs.2.2.1, innerSite] using hm.2.1)

theorem bii_face (j : Fin S.cycle.length) :
    (D.face (D.word.lastIndex j)).val.val =
      {D.outerSite (D.word.fanPrefix (j.val + 1)), D.innerSite j,
        D.innerSite (finRotate S.cycle.length j)} := by
  have hm := D.members (D.word.lastIndex j)
  have hs := D.word.bii_step j
  exact G.face_eq_three (D.face (D.word.lastIndex j)).val _ _ _
    (D.outerSite_ne_innerSite _ j) (D.outerSite_ne_innerSite _ _)
    (D.innerSite_injective.ne (rotate_ne (by have := S.length_ge_three; omega) j).symm)
    (by simpa only [hs.1, outerSite] using hm.1)
    (by simpa only [hs.2.2.1, innerSite] using hm.2.1)
    (by simpa only [hs.2.2.2, innerSite] using hm.2.2.2)

theorem face_normal_form (f : G.MixedFace) :
    (∃ j : Fin S.cycle.length, ∃ h : ℕ, ∃ hh : h < D.word.fan j,
      f = D.face (D.word.runIndex j h hh.le)) ∨
    ∃ j : Fin S.cycle.length, f = D.face (D.word.lastIndex j) := by
  obtain ⟨t, rfl⟩ := D.face_bijective.2 f
  rcases D.word.step_normal_form t with ⟨j, h, hh, he⟩ | ⟨j, he⟩
  · exact Or.inl ⟨j, h, hh, congrArg D.face he⟩
  · exact Or.inr ⟨j, congrArg D.face he⟩

end Reindexed

theorem atInnerPivot_innerLabel (N : S.NormalizedMixedWord R) (pivot : Fin S.cycle.length)
    (j : Fin S.cycle.length) :
    (N.atInnerPivot pivot).innerLabel j = N.innerLabel (turn S.cycle.length pivot.val j) := rfl

end
end SupportedCycle.NormalizedMixedWord
end DiskCovering.N17.Lower.Classification
