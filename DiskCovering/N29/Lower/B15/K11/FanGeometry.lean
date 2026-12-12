module

public import DiskCovering.N29.Lower.Classification.ShellFaceBudget

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim ShellPatch diskEdges onBlock ownerShell positiveOwners)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)

open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators

noncomputable section

def fanSlot {k : ℕ} (size : k = 11) (start : Fin 11) (t : Fin 4) : Fin k :=
  finCongr size.symm (start + Fin.castLE (by decide) t)

private theorem fanSlot_injective {k : ℕ} (size : k = 11) (start : Fin 11) :
    Function.Injective (fanSlot size start) := by
  subst k
  have distinct : ∀ j : Fin 11, Function.Injective (fanSlot rfl j) := by
    unfold Function.Injective
    decide +kernel
  exact distinct start

private theorem side_injective {k : ℕ} (size : k = 11) :
    Function.Injective (fun i : Fin k => ({i, finRotate k i} : Finset (Fin k))) :=
  size.symm ▸ (by unfold Function.Injective; decide +kernel :
    Function.Injective (fun i : Fin 11 => ({i, finRotate 11 i} : Finset (Fin 11))))

/-- The four marked triangles supply four genuine face points and a single
area budget for the remaining eleven original central faces. -/
theorem physical_four_fan {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) {Q : Finset (Fin n)}
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (size : P.size = 11) (sites : Q.card = 14)
    (stokes : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d P.vertices)
    (j : Fin 11) {x : Fin n} (deep : x ∈ Q \ ownerShell Q (positiveOwners d) (diskEdges D.labels.1))
    (atFace : ∀ t : Fin 4, let i := fanSlot size j t
      P.inside i = {P.vertices i, P.vertices (finRotate P.size i), x}) :
    (∃ w : Fin 4 → Point, ∀ t : Fin 4, let i := fanSlot size j t
      inUnitDisk (w t) ∧
        sqDist (d (P.vertices i)) (w t) ≤ r^2 ∧
        sqDist (d (P.vertices (finRotate P.size i))) (w t) ≤ r^2 ∧
        sqDist (d x) (w t) ≤ r^2) ∧
    (∑ i, cross (d (P.vertices i)) (d (P.vertices (finRotate P.size i)))) / 2 -
      (∑ t : Fin 4, let i := fanSlot size j t
        |orient (d (P.vertices i)) (d (P.vertices (finRotate P.size i))) (d x)| / 2) ≤
      11 * (DiskCovering.N29.Lower.Classification.OriginalArea.faceCap : ℝ) * r^2 := by
  classical
  let slots := fanSlot size j
  have genuine (t : Fin 4) : P.inside (slots t) ∈ D.labels.1 := (Finset.mem_filter.mp (P.inside_mem _)).1
  have notShell (i : Fin P.size) : P.vertices i ≠ x := fun eq => (Finset.mem_sdiff.mp deep).2
    (eq ▸ (P.vertex_set ▸ Finset.mem_image_of_mem P.vertices (Finset.mem_univ i)))
  have pair (t : Fin 4) : (P.inside (slots t)).erase x =
      ({slots t, finRotate P.size (slots t)} : Finset (Fin P.size)).image P.vertices := by
    rw [atFace t, Finset.image_insert, Finset.image_singleton]
    ext z
    change z ∈ ({P.vertices (slots t), P.vertices (finRotate P.size (slots t)), x} : Finset (Fin n)).erase x ↔
      z ∈ ({P.vertices (slots t), P.vertices (finRotate P.size (slots t))} : Finset (Fin n))
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    by_cases equal : z = x
    · subst z
      simp only [Ne.symm (notShell (slots t)), Ne.symm (notShell (finRotate P.size (slots t))),
        ne_eq, not_true_eq_false, false_and, or_self]
    · tauto
  have injective : Function.Injective (P.inside ∘ slots) := by
    intro a b eq
    apply fanSlot_injective size j
    apply side_injective size
    apply Finset.image_injective P.vertices.injective
    rw [← pair a, ← pair b]
    exact congrArg (fun f => f.erase x) eq
  constructor
  · choose w unit rods using fun t => D.face_rods M.covering (genuine t)
    refine ⟨w, fun t => ⟨unit t, ?_, ?_, ?_⟩⟩
    all_goals exact (rods t _ (by rw [atFace t]; simp)).1
  obtain ⟨T, pos⟩ := D.incidences.recurs.original_orientation M
  let faces := onBlock D.labels.1 Q
  let fan := Finset.univ.image (P.inside ∘ slots)
  have sub : fan ⊆ faces := by
    intro f m
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp m
    exact P.inside_mem _
  have rem : faces.card - fan.card = 11 := by
    have all : faces.card + P.size + 2 = 2 * Q.card := P.face_count
    have cardinal : fan.card = 4 := by simp [fan, Finset.card_image_of_injective _ injective]
    omega
  have remove : (∑ f ∈ fan, DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f) = ∑ t : Fin 4,
      |orient (d (P.vertices (slots t))) (d (P.vertices (finRotate P.size (slots t)))) (d x)| / 2 := by
    unfold fan
    rw [Finset.sum_image injective.injOn]
    apply Finset.sum_congr rfl
    intro t _
    change DiskCovering.N29.Lower.Classification.OriginalArea.raw T d (P.inside (slots t)) = _
    exact (atFace t) ▸ DiskCovering.N29.Lower.Classification.OriginalArea.raw_triangle T pos ((atFace t) ▸ genuine t)
  have upper := DiskCovering.N29.Lower.Classification.BlockStokes.remaining_area T pos M.covering (stokes T) sub
  change _ / 2 - (∑ f ∈ fan, DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f) ≤
    ((faces.card - fan.card : ℕ) : ℝ) * (DiskCovering.N29.Lower.Classification.OriginalArea.faceCap : ℝ) * r^2 at upper
  rw [rem, remove] at upper
  exact upper

/-- The outward side of each actual annular triangle determines the sign
for the area polynomial of the marked fan on the same shell. -/
theorem signed_fan_budget {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) {Q : Finset (Fin n)}
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (size : P.size = 11) (sites : Q.card = 14)
    (disjoint : Disjoint Q (positiveOwners d))
    (stokes : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d P.vertices)
    (j : Fin 11) {x : Fin n} (deep : x ∈ Q \ ownerShell Q (positiveOwners d) (diskEdges D.labels.1))
    (atFace : ∀ t : Fin 4, let i := fanSlot size j t
      P.inside i = {P.vertices i, P.vertices (finRotate P.size i), x})
    (outward : ∀ i, 0 ≤ orient (d (P.vertices (finRotate P.size i))) (d (P.vertices i)) (d (P.supporter i))) :
    (∑ i, cross (d (P.vertices i)) (d (P.vertices (finRotate P.size i)))) / 2 -
      (∑ t : Fin 4, let i := fanSlot size j t
        orient (d (P.vertices i)) (d (P.vertices (finRotate P.size i))) (d x) / 2) ≤
      11 * (DiskCovering.N29.Lower.Classification.OriginalArea.faceCap : ℝ) * r^2 := by
  classical
  have side_ne : ∀ i : Fin P.size, i ≠ finRotate P.size i := size.symm ▸
    (by decide +kernel : ∀ i : Fin 11, i ≠ finRotate 11 i)
  have side (t : Fin 4) : let i := fanSlot size j t
      0 ≤ orient (d (P.vertices i)) (d (P.vertices (finRotate P.size i))) (d x) := by
    let i := fanSlot size j t
    let a := P.vertices i
    let b := P.vertices (finRotate P.size i)
    let y := P.supporter i
    obtain ⟨af, bf⟩ := P.inside_edge i
    obtain ⟨real, sub⟩ := Finset.mem_filter.mp (P.inside_mem i)
    have owner : y ∈ positiveOwners d := P.genuine_owner i
    have yQ : y ∉ Q := fun hit => Finset.disjoint_left.mp disjoint hit owner
    have yface : y ∈ ({a,b,y} : Finset (Fin n)) := by simp
    have distinct : P.inside i ≠ ({a,b,y} : Finset (Fin n)) :=
      fun eq => yQ (sub (eq.symm ▸ yface))
    have off (k : Fin P.size) : P.vertices k ≠ x := fun eq => (Finset.mem_sdiff.mp deep).2
      (eq ▸ (P.vertex_set ▸ Finset.mem_image_of_mem P.vertices (Finset.mem_univ k)))
    have xf : x ∈ P.inside i := (atFace t).symm ▸ (by simp)
    have product := D.incidences.recurs.original_opposite M real (P.outside i) distinct
      (P.vertices.injective.ne (side_ne i)) (off i) (off (finRotate P.size i))
      (fun eq : a = y => yQ (eq ▸ sub af)) (fun eq : b = y => yQ (eq ▸ sub bf))
      af bf xf (by simp) (by simp) yface
    have signed : orient (d a) (d b) (d y) = -orient (d b) (d a) (d y) := by
      dsimp [orient, cross, vsub]
      ring
    have outside : orient (d a) (d b) (d y) ≤ 0 := by linarith only [signed, outward i]
    change orient (d a) (d b) (d x) * orient (d a) (d b) (d y) < 0 at product
    change 0 ≤ orient (d a) (d b) (d x)
    by_contra! neg
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos neg.le outside)) product
  have bound := (physical_four_fan D M P size sites stokes j deep atFace).2
  simp_rw [abs_of_nonneg (side _)] at bound
  exact bound

end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
