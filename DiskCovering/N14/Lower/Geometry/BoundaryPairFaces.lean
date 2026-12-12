module

public import DiskCovering.N14.Lower.Geometry.ActualPairSupport
public import DiskCovering.Geometry.Radial.RadialBoundaryVertices

@[expose] public section

/-! Exact face incidence at a real boundary contact. Triple witnesses can
only occupy endpoints of the actual shared segment; a boundary endpoint
cannot also be a triple witness. -/

namespace DiskCovering.N14.Lower.Geometry.BoundaryPairFaces
open DiskCovering.Geometry.Basic (PreparedCover PreparedRadialCover blend blend_sqNorm sqDist_pos sqNorm unitDisk_iff)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

theorem witness_inside {budget : ℕ} {ρ : ℝ} (C : PreparedCover budget ρ) (f : C.Face) :
    sqNorm f.witness < 1 := by
  exact (triple_voronoi_tie_is_trivalent_interior C.center
    C.general_position.no_three C.general_position.no_four C.general_position.no_boundary_three
    (f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    (f.labels.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    (f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 2))
    (f.witness_mem C.general_position.no_three _ (f.labels_mem 0))
    (f.witness_mem C.general_position.no_three _ (f.labels_mem 1))
    (f.witness_mem C.general_position.no_three _ (f.labels_mem 2))).1

private theorem face_at_endpoint {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) {i j : Fin C.m} (hij : i ≠ j)
    {p q : Point} (hpq : p ≠ q)
    (hip : VoronoiCell C.center i p) (hjp : VoronoiCell C.center j p)
    (hiq : VoronoiCell C.center i q) (hjq : VoronoiCell C.center j q)
    (segment : ∀ x, (VoronoiCell C.center i x ∧ VoronoiCell C.center j x) ↔
      ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ x = blend a p q)
    (f : C.Face) (hif : i ∈ f.val) (hjf : j ∈ f.val) :
    f.witness = p ∨ f.witness = q := by
  obtain ⟨a, ha0, ha1, he⟩ := (segment f.witness).1
    ⟨f.witness_mem C.general_position.no_three i hif,
      f.witness_mem C.general_position.no_three j hjf⟩
  by_cases hz : a = 0
  · right
    simpa [hz, blend] using he
  by_cases ho : a = 1
  · left
    simpa [ho, blend] using he
  have ha : 0 < a := lt_of_le_of_ne ha0 (Ne.symm hz)
  have hb : a < 1 := lt_of_le_of_ne ha1 ho
  have htwo := (pair_shared_edge_strict_interior_has_exactly_two_owners C.center
    C.general_position.no_three hij hpq hip hjp hiq hjq ha hb).2.2
  obtain ⟨k, hkf, hki, hkj⟩ := face_exists_third_label f i j
  have hk := f.witness_mem C.general_position.no_three k hkf
  rw [he] at hk
  exact ((htwo k hk).elim hki hkj).elim

theorem at_most_one_face_of_boundary_contact {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) {i j : Fin C.m} (hij : i ≠ j)
    (p : Point) (hp : sqNorm p = 1)
    (hpi : VoronoiCell C.center i p) (hpj : VoronoiCell C.center j p)
    (f g : C.Face) (hif : i ∈ f.val) (hjf : j ∈ f.val)
    (hig : i ∈ g.val) (hjg : j ∈ g.val) : f = g := by
  obtain ⟨a, b, hai, haj, hbi, hbj, hsegment⟩ :=
    shared_pair_cell_is_segment C.center C.centers_injective hij ⟨p, hpi, hpj⟩
  obtain ⟨w, hw, hwi, hwj, _⟩ :=
    DiskCovering.N14.Lower.Geometry.ActualPairSupport.strict_pair_witness C ⟨hij, p, hpi, hpj⟩
  have hab : a ≠ b := by
    intro he
    obtain ⟨s, _, _, hs⟩ := (hsegment p).1 ⟨hpi, hpj⟩
    obtain ⟨t, _, _, ht⟩ := (hsegment w).1 ⟨hwi, hwj⟩
    have hblend (v : ℝ) : blend v b b = b := by
      apply Prod.ext <;> dsimp [blend] <;> ring
    have hpb : p = b := by simpa only [he, hblend] using hs
    have hwb : w = b := by simpa only [he, hblend] using ht
    have hwp : w = p := hwb.trans hpb.symm
    rw [hwp, hp] at hw
    linarith
  have hpEnd : p = a ∨ p = b := by
    obtain ⟨t, ht0, ht1, ht⟩ := (hsegment p).1 ⟨hpi, hpj⟩
    by_cases hz : t = 0
    · right
      simpa [hz, blend] using ht
    by_cases ho : t = 1
    · left
      simpa [ho, blend] using ht
    have hpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hz)
    have hlt : t < 1 := lt_of_le_of_ne ht1 ho
    have hna := (unitDisk_iff a).1 hai.1
    have hnb := (unitDisk_iff b).1 hbi.1
    have hdist : 0 < sqDist a b := sqDist_pos hab
    have hpenalty : 0 < t * (1 - t) * sqDist a b :=
      mul_pos (mul_pos hpos (sub_pos.mpr hlt)) hdist
    have hid := blend_sqNorm t a b
    have hta := mul_le_mul_of_nonneg_left hna ht0
    have htb := mul_le_mul_of_nonneg_left hnb (sub_nonneg.mpr ht1)
    rw [← ht] at hid
    exfalso
    linarith
  have hfEnd := face_at_endpoint C hij hab hai haj hbi hbj hsegment f hif hjf
  have hgEnd := face_at_endpoint C hij hab hai haj hbi hbj hsegment g hig hjg
  have hfp : f.witness ≠ p := by
    intro he
    have hi := witness_inside C f
    rw [he, hp] at hi
    linarith
  have hgp : g.witness ≠ p := by
    intro he
    have hi := witness_inside C g
    rw [he, hp] at hi
    linarith
  apply DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.witness_injective C.general_position.no_three
    C.general_position.no_four C.general_position.no_boundary_three
  rcases hpEnd with hpa | hpb
  · have hfb := hfEnd.resolve_left (fun he => hfp (he.trans hpa.symm))
    have hgb := hgEnd.resolve_left (fun he => hgp (he.trans hpa.symm))
    exact hfb.trans hgb.symm
  · have hfa := hfEnd.resolve_right (fun he => hfp (he.trans hpb.symm))
    have hga := hgEnd.resolve_right (fun he => hgp (he.trans hpb.symm))
    exact hfa.trans hga.symm

/-- A boundary contact in the actual radial normalization has exactly one
incident face. The existence assertion uses the retained no-return theorem,
which rules out a shared segment with two different boundary endpoints. -/
theorem unique_face_of_boundary_contact {budget : ℕ} {ρ : ℝ}
    (C : PreparedRadialCover budget ρ) (hρ : ρ < 1 / 2)
    {i j : Fin C.m} (hij : i ≠ j)
    (p : Point) (hp : sqNorm p = 1)
    (hpi : VoronoiCell C.center i p) (hpj : VoronoiCell C.center j p) :
    ∃! f : C.toPreparedCover.Face, i ∈ f.val ∧ j ∈ f.val := by
  obtain ⟨q, k, _, hki, hkj, hqi, hqj, hqk⟩ :=
    DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryVertices.boundary_switch_has_inner_triple C.normalizedCover hρ
      hij hp hpi hpj
  obtain ⟨f, hf, _⟩ := triple_voronoi_tie_mem_faces C.center C.general_position.no_three
    hij hkj.symm hki.symm hqi hqj hqk
  refine ⟨f, ?_, ?_⟩
  · simp [hf]
  · intro g hg
    exact at_most_one_face_of_boundary_contact C.toPreparedCover hij p hp hpi hpj
      g f hg.1 hg.2 (by simp [hf]) (by simp [hf])

/-- Once two distinct actual faces are known on a pair, they are the whole
pair-face set. This is a local three-owner fact, not a mesh assumption. -/
theorem all_faces_of_two {budget : ℕ} {ρ : ℝ} (C : PreparedCover budget ρ)
    {i j : Fin C.m} (hij : i ≠ j) (f g : C.Face) (hfg : f ≠ g)
    (hif : i ∈ f.val) (hjf : j ∈ f.val) (hig : i ∈ g.val) (hjg : j ∈ g.val)
    (h : C.Face) (hih : i ∈ h.val) (hjh : j ∈ h.val) : h = f ∨ h = g := by
  by_contra hn
  push Not at hn
  exact no_three_pair_voronoi_faces C.center C.centers_injective C.general_position.no_three
    C.general_position.no_four C.general_position.no_boundary_three hij
    f g h hif hjf hig hjg hih hjh hfg hn.1.symm hn.2.symm

end
end DiskCovering.N14.Lower.Geometry.BoundaryPairFaces
