module

public import DiskCovering.N28.Lower.Classification.FaceBudget
public import DiskCovering.N28.Root.ComparisonRadius

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.ElevenShell
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm unitDisk_iff vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped Classical BigOperators

noncomputable section

/-- Eleven rim vertices and one deep vertex use all twelve interior labels. -/
theorem patch_full {c : Fin 28 → Point} (C : BoundaryCycle c) (h16 : C.count = 16)
    (root : InteriorVertex c) (hroot : root.val ∉ shellSites c)
    (D : Data c (originalBlock root)) (h11 : D.size = 11) :
    originalBlock root = interiorSites c := by
  have hI := boundary_card_add_interior_card c
  rw [← C.count_eq_boundary_card, h16] at hI
  have hsub := originalBlock_subset root
  have hupper := Finset.card_le_card hsub
  have hpos := Finset.card_pos.mpr
    ⟨root.val, Finset.mem_sdiff.mpr ⟨origin_mem root, hroot⟩⟩
  have hrim := D.size_eq_shell_card
  rw [h11] at hrim
  have hsplit := Finset.card_sdiff_add_card_inter (originalBlock root) (shellSites c)
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- The eleven original rim sites and one deep site exhaust the interior
sites of a 28-center cover with sixteen boundary owners. -/
theorem patch_size {c : Fin 28 → Point} {r : ℝ} (h : NormalizedCover c r)
    (C : BoundaryCycle c) (h16 : C.count = 16) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (D : Data c (originalBlock root))
    (h11 : D.size = 11) :
    deepSites c = {root.val} ∧ (faces c (originalBlock root)).card = 11 := by
  let Q := originalBlock root
  have hI := boundary_card_add_interior_card c
  rw [← C.count_eq_boundary_card, h16] at hI
  have hR : root.val ∈ Q \ shellSites c := Finset.mem_sdiff.mpr ⟨origin_mem root, hroot⟩
  have hrim := D.size_eq_shell_card
  rw [h11] at hrim
  have hsplit := Finset.card_sdiff_add_card_inter Q (shellSites c)
  change 11 = (Q ∩ shellSites c).card at hrim
  have hEq : Q = interiorSites c := patch_full C h16 root hroot D h11
  have hQ : Q.card = 12 := by rw [hEq]; omega
  have hdeep : deepSites c = {root.val} := by
    have hs : (Q \ shellSites c).card = 1 := by omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hs
    rw [hi, Finset.mem_singleton] at hR
    simpa only [deepSites, ← hEq, hR] using hi
  have hf := Geometry.CentralPatch.CentralPatchEuler.face_count h root hroot
    (by rw [show originalBlock root = Q from rfl, hEq]; exact Finset.sdiff_subset)
    (show 3 ≤ Q.card by omega) D
  rw [h11] at hf
  change (Geometry.CentralPatch.CentralPatchEuler.faceSets c Q).card + 11 + 2 = 2 * Q.card at hf
  have hmap : (faces c Q).image Subtype.val = Geometry.CentralPatch.CentralPatchEuler.faceSets c Q := by
    ext t
    constructor
    · rintro ht
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨f.prop, (Finset.mem_filter.mp hf).2⟩
    · intro ht
      obtain ⟨ht, hQ⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_image.mpr ⟨⟨t, ht⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩, rfl⟩
  refine ⟨hdeep, ?_⟩
  change (faces c Q).card = 11
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, hmap]
  omega

/-- The part left after removing actual segment faces has exactly the
remaining face budget. It may touch itself or have several components. -/
theorem complement_budget {n : Nat} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (Q : Finset (Fin n))
    (segment : Finset (VoronoiFace c)) (hsub : segment ⊆ faces c Q)
    (h11 : (faces c Q).card = 11) :
    (∑ e ∈ rim c Q, cross (c e.1) (c e.2)) -
      (∑ f ∈ segment, ∑ e ∈ directedEdges (positiveTriangle f), cross (c e.1) (c e.2)) ≤
      ((11 - segment.card : Nat) : ℝ) * (3 * Real.sqrt 3 / 2 * r^2) := by
  let value : Fin n × Fin n → ℝ := fun e => cross (c e.1) (c e.2)
  let faceValue : VoronoiFace c → ℝ := fun f => ∑ e ∈ directedEdges (positiveTriangle f), value e
  have hboundary := sum_faces_eq_boundary (faces c Q)
    (fun f => directedEdges (positiveTriangle f)) value
    (fun f _ g _ e hf hg => directed_edge_unique h f g e hf hg)
    (fun e _ => by simp [value, cross, Prod.swap]; ring)
  change (∑ f ∈ faces c Q, faceValue f) = ∑ e ∈ rim c Q, value e at hboundary
  change (∑ e ∈ rim c Q, value e) - (∑ f ∈ segment, faceValue f) ≤ _
  rw [← hboundary, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  calc
    _ ≤ ∑ _f ∈ faces c Q \ segment, 3 * Real.sqrt 3 / 2 * r^2 :=
      Finset.sum_le_sum (fun f _ => Classification.FaceBudget.face_bound h f)
    _ = _ := by simp [Finset.card_sdiff_of_subset hsub, h11]

/-- The eleven-shell radial price uses the sole actual deep center. Every
point strictly inside the disk of radius `1 - 4 * upperRadius` must be
covered by that center, including points opposite its radial direction. -/
theorem deep_norm {n : Nat} {c : Fin n → Point} {r : ℝ}
    (hc : covers n c r) (hr : r ≤ upperRadius) {z : Fin n}
    (hz : deepSites c = {z}) : sqNorm (c z) ≤ (5 * upperRadius - 1)^2 := by
  have hcap : 0 ≤ 5 * upperRadius - 1 := by norm_num [upperRadius, upperRadiusQ]
  rw [← length_sq]
  apply (sq_le_sq₀ (length_nonneg _) hcap).mpr
  by_contra! hbad
  have hroom : 0 < 1 - 4 * upperRadius := by norm_num [upperRadius, upperRadiusQ]
  have hunit : 1 - 4 * upperRadius ≤ 1 := by norm_num [upperRadius, upperRadiusQ]
  obtain ⟨L, hL, hroomL⟩ := exists_between
    (show max 0 (r - length (c z)) < 1 - 4 * upperRadius from max_lt hroom (by linarith))
  have hLpos := (le_max_left 0 (r - length (c z))).trans_lt hL
  have hLunit := hroomL.le.trans hunit
  have hpositive : 0 < length (c z) := hcap.trans_lt hbad
  let t := L / length (c z)
  have ht : 0 < t := div_pos hLpos hpositive
  have htL : t * length (c z) = L := div_mul_cancel₀ L hpositive.ne'
  let x := vsmul t (vsmul (-1) (c z))
  have hneg : length (vsmul (-1) (c z)) = length (c z) := by
    have h : vsmul (-1) (c z) = vsub (0, 0) (c z) := by
      ext <;> simp [vsub, vsmul]
    rw [h, length_zero_vsub]
  have hx : length x = L := by rw [show x = _ from rfl, length_vsmul_nonneg _ _ ht.le, hneg, htL]
  obtain ⟨i, hi⟩ := hc.2 x ((unitDisk_iff x).mpr (by
    rw [← length_sq, hx]
    exact pow_le_one₀ hLpos.le hLunit))
  have hnear := length_le_radius_of_sqDist_le hc.1 hi
  have htriangle := length_vsub_triangle (c i) x (0, 0)
  rw [length_vsub_zero, length_vsub_zero, length_vsub_swap (c i) x, hx] at htriangle
  have hinterior : i ∈ interiorSites c := by
    apply mem_interiorSites.mpr
    intro ho
    linarith only [boundary_center_far hc ho, hnear, htriangle, hroomL, hc.1, hr]
  have hnonshell : i ∉ shellSites c := by
    intro hs
    linarith only [shell_far hc hs, hnear, htriangle, hroomL, hr]
  have hiz : i = z := by simpa only [hz, Finset.mem_singleton] using
    (show i ∈ deepSites c from Finset.mem_sdiff.mpr ⟨hinterior, hnonshell⟩)
  subst i
  have hdiff : vsub (c z) x = vsmul (1 + t) (c z) := by
    ext <;> dsimp [x, vsub, vsmul] <;> ring
  rw [length_vsub_swap, hdiff, length_vsmul_nonneg _ _ (by positivity), add_mul, one_mul, htL] at hnear
  linarith only [hnear, (le_max_right 0 (r - length (c z))).trans_lt hL]

end
end DiskCovering.N28.Lower.B16.LowDegree.ElevenShell
