module

public import DiskCovering.N23.Lower.Classification.B13Structure
public import DiskCovering.N23.Lower.Classification.FanZeros

@[expose] public section

/-! Mark the middle owner of each actual two-step fan. The selected
face pairs are disjoint, and marked owners are never adjacent. Both
facts come from the bijection of original OOI faces with owner edges. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

def twoFanSites : Finset (Fin D.centralBoundary.size) :=
  Finset.univ.filter (fun i => D.fanLength i = 2)

abbrev TwoFan := {i // i ∈ D.twoFanSites}

theorem twoFan_length (i : D.TwoFan) : D.fanLength i.val = 2 :=
  (Finset.mem_filter.mp i.property).2

def twoFanOwner (hq : D.outsideCentral.card = 0) (i : D.TwoFan) : Fin D.B :=
  D.fanOwner hq i.val ⟨1, by rw [D.twoFan_length i]; omega⟩

def twoFanPosition (i : D.TwoFan) (k : Fin 2) :
    Σ j : Fin D.centralBoundary.size, Fin (D.fanLength j) :=
  ⟨i.val, Fin.cast (D.twoFan_length i).symm k⟩

theorem twoFanPosition_injective : Function.Injective
    (fun x : D.TwoFan × Fin 2 => D.twoFanPosition x.1 x.2) := by
  intro x y h
  have hi : x.1 = y.1 := Subtype.ext (congrArg Sigma.fst h)
  have hk : x.2 = y.2 := by
    apply Fin.ext
    exact congrArg (fun z : Σ j : Fin D.centralBoundary.size, Fin (D.fanLength j) =>
      z.2.val) h
  exact Prod.ext hi hk

theorem twoFan_start_next (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0)
    (i : D.TwoFan) :
    D.boundary.next (D.fanPosition hq (D.twoFanPosition i 0)) = D.twoFanOwner hq i := by
  have h := D.fanOwner_next hq hc i.val
    (Fin.cast (D.twoFan_length i).symm (0 : Fin 2))
  exact h.symm

theorem twoFanPosition_one (hq : D.outsideCentral.card = 0) (i : D.TwoFan) :
    D.fanPosition hq (D.twoFanPosition i 1) = D.twoFanOwner hq i := rfl

theorem twoFanOwner_injective (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0) :
    Function.Injective (D.twoFanOwner hq) := by
  intro i j hij
  have hp := D.fanPosition_injective hq hc
    ((D.twoFanPosition_one hq i).trans (hij.trans (D.twoFanPosition_one hq j).symm))
  exact Subtype.ext (congrArg Sigma.fst hp)

theorem twoFanOwner_not_next (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0)
    (i j : D.TwoFan) : D.twoFanOwner hq j ≠ D.boundary.next (D.twoFanOwner hq i) := by
  intro h
  have hp : D.fanPosition hq (D.twoFanPosition j 0) =
      D.fanPosition hq (D.twoFanPosition i 1) := by
    apply D.boundary.next_injective
    rw [D.twoFan_start_next hq hc, D.twoFanPosition_one, h]
  have he := D.fanPosition_injective hq hc hp
  have hv := congrArg (fun z : Σ k : Fin D.centralBoundary.size, Fin (D.fanLength k) =>
    z.2.val) he
  change (0 : ℕ) = 1 at hv
  omega

def markedOwner (hB : D.B = 13) (i : D.TwoFan) : Fin 13 :=
  Fin.cast hB (D.twoFanOwner (D.b13_no_outside hB) i)

def markedOwners (hB : D.B = 13) : Finset (Fin 13) := Finset.univ.image (D.markedOwner hB)

theorem markedOwner_injective (hB : D.B = 13) : Function.Injective (D.markedOwner hB) := by
  intro i j h
  apply D.twoFanOwner_injective (D.b13_no_outside hB) (D.b13_capCount_zero hB)
  have hv : (D.twoFanOwner (D.b13_no_outside hB) i).val =
      (D.twoFanOwner (D.b13_no_outside hB) j).val := by
    simpa [markedOwner] using congrArg Fin.val h
  exact Fin.ext hv

theorem markedOwners_card (hB : D.B = 13) : (D.markedOwners hB).card = D.twoFanSites.card := by
  rw [markedOwners, Finset.card_image_of_injective _ (D.markedOwner_injective hB),
    Finset.card_univ, Fintype.card_coe]

theorem markedOwners_noAdjacent (hB : D.B = 13) :
    (D.b13Ring hB).NoAdjacent (D.markedOwners hB) := by
  intro a ha hna
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hna
  apply D.twoFanOwner_not_next (D.b13_no_outside hB) (D.b13_capCount_zero hB) i j
  apply Fin.ext
  have h := congrArg Fin.val hj
  change (D.twoFanOwner (D.b13_no_outside hB) j).val =
    (finRotate 13 (D.markedOwner hB i)).val at h
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at h
  simpa only [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next, markedOwner, Fin.val_cast, hB] using h

def twoFanFace (i : D.TwoFan) (k : Fin 2) : D.Face :=
  D.fanFace i.val (Fin.cast (D.twoFan_length i).symm k)

theorem twoFanFace_injective (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0) :
    Function.Injective (fun x : D.TwoFan × Fin 2 => D.twoFanFace x.1 x.2) := by
  intro x y hxy
  have he : D.boundaryFace (D.fanPosition hq (D.twoFanPosition x.1 x.2)) =
      D.boundaryFace (D.fanPosition hq (D.twoFanPosition y.1 y.2)) := by
    change D.boundaryFace (D.fanOwner hq x.1.val (Fin.cast (D.twoFan_length x.1).symm x.2).castSucc) =
      D.boundaryFace (D.fanOwner hq y.1.val (Fin.cast (D.twoFan_length y.1).symm y.2).castSucc)
    rw [← D.fanFace_boundaryFace hq hc, ← D.fanFace_boundaryFace hq hc]
    exact hxy
  exact D.twoFanPosition_injective
    (D.fanPosition_injective hq hc (D.boundaryFace_injective hc he))

def markedFaces : Finset D.Face :=
  Finset.univ.image (fun x : D.TwoFan × Fin 2 => D.twoFanFace x.1 x.2)

theorem markedFaces_card (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0) :
    D.markedFaces.card = 2 * D.twoFanSites.card := by
  rw [markedFaces, Finset.card_image_of_injective _ (D.twoFanFace_injective hq hc),
    Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  omega

theorem markedFaces_sum (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0) :
    (∑ f ∈ D.markedFaces, D.faceArea f) =
      ∑ i : D.TwoFan, (D.faceArea (D.twoFanFace i 0) + D.faceArea (D.twoFanFace i 1)) := by
  rw [markedFaces, Finset.sum_image]
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  · intro x _ y _ h
    exact D.twoFanFace_injective hq hc h

theorem markedFaces_complement_card (hB : D.B = 13) :
    ((Finset.univ : Finset D.Face) \ D.markedFaces).card +
      2 * (D.markedOwners hB).card = 31 := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D.markedFaces)
  rw [D.markedFaces_card (D.b13_no_outside hB) (D.b13_capCount_zero hB),
    Finset.card_univ, D.b13_full_face_count hB] at h
  rwa [D.markedOwners_card]

theorem markedOwners_count (hB : D.B = 13) :
    (D.markedOwners hB).card + D.centralShell.card = 13 + D.zeroFans.card := by
  have per (i : Fin D.centralBoundary.size) :
      D.fanLength i + (if D.fanLength i = 0 then 1 else 0) =
        1 + (if D.fanLength i = 2 then 1 else 0) := by
    have hi := D.b13_all_fans_le_two hB i
    by_cases h0 : D.fanLength i = 0
    · simp [h0]
    by_cases h2 : D.fanLength i = 2
    · simp [h2]
    have h1 : D.fanLength i = 1 := by omega
    simp [h1]
  have h : (∑ i : Fin D.centralBoundary.size,
      (D.fanLength i + if D.fanLength i = 0 then 1 else 0)) =
      ∑ i : Fin D.centralBoundary.size,
        (1 + if D.fanLength i = 2 then 1 else 0) :=
    Finset.sum_congr rfl fun i _ => per i
  have hz : (∑ i, if D.fanLength i = 0 then (1 : ℕ) else 0) = D.zeroFans.card := by
    simp only [zeroFans, Finset.card_filter]
  have ht : (∑ i, if D.fanLength i = 2 then (1 : ℕ) else 0) = D.twoFanSites.card := by
    simp only [twoFanSites, Finset.card_filter]
  simp only [Finset.sum_add_distrib, hz, ht, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, D.centralBoundary_size,
    D.b13_all_fans_sum hB] at h
  rw [D.markedOwners_card]
  omega

theorem b13_eight_zeroFans (hB : D.B = 13) (hs : D.centralShell.card = 8) :
    D.zeroFans.card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have h0 := (Finset.mem_filter.mp hi).2
  have he := (D.fan_zero_iff_support_repeat (D.b13_no_outside hB) i).mp h0
  exact D.previous_ne_self i (EarStar.b13_support_injective D hB hs he)

theorem b13_eight_marked_count (hB : D.B = 13) (hs : D.centralShell.card = 8) :
    (D.markedOwners hB).card = 5 := by
  have h := D.markedOwners_count hB
  have hz := D.b13_eight_zeroFans hB hs
  omega

theorem b13_nine_repeated_marked_count (hB : D.B = 13)
    (hs : D.centralShell.card = 9) (hn : ¬ Function.Injective D.supportOwner) :
    (D.markedOwners hB).card = 5 ∨ (D.markedOwners hB).card = 6 := by
  obtain ⟨i, hi⟩ := D.exists_zero_of_support_not_injective
    (D.b13_no_outside hB) (D.b13_capCount_zero hB) hn
  have hz0 : 0 < D.zeroFans.card := Finset.card_pos.mpr
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hz2 := D.zero_fan_count_le_two (D.b13_no_outside hB)
  have h := D.markedOwners_count hB
  omega

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
