module

public import DiskCovering.N27.Upper.Regions
public import DiskCovering.Geometry.Rod.MeshRegionCoverage

@[expose] public section

namespace DiskCovering.N27.Upper
open Root (radiusAt radiusAt_pos)
open Geometry.Basic (InTriangle cross dot sqNorm sqNorm_nonneg vadd vsub)
open Geometry.Circle (CircularCap unit_pair_chord_level)
open Geometry.Rod (orient orient_reverse triangle_of_halfplanes)
noncomputable section
open DiskCovering.N27.Upper.Configuration Root.Chart

theorem cap_of_orient_nonpos {a b p : Point}
    (ha : sqNorm a = 1) (hb : sqNorm b = 1) (hab : 0 < cross a b)
    (hp : inUnitDisk p) (hside : orient a b p ≤ 0) : CircularCap a b p := by
  have hid : cross a b*(dot (vadd a b) a-dot (vadd a b) p) =
      dot (vadd a b) a*orient a b p := by
    have he : cross a b*(dot (vadd a b) a-dot (vadd a b) p)-
        dot (vadd a b) a*orient a b p =
        (sqNorm b-sqNorm a)*(a.2*p.1-a.1*p.2) := by
      dsimp [cross,dot,vadd,orient,vsub,sqNorm]
      ring
    rw [ha,hb] at he
    linarith
  have hlevel : 0 ≤ dot (vadd a b) a := by
    rw [unit_pair_chord_level ha hb]
    exact div_nonneg (sqNorm_nonneg _) (by norm_num)
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos hlevel hside
  rw [← hid] at hnonpos
  refine ⟨hp,?_⟩
  by_contra h
  have hpos := mul_pos hab (sub_pos.mpr (lt_of_not_ge h))
  linarith

/-- Every point on the left of all fifteen boundary edges is in one of the
thirteen anchor-fan triangles. This is an explicit finite sign argument. -/
theorem polygon_fan {z : Root.Vector} (facts : CoverFacts z) {p : Point}
    (hleft : ∀ i : Fin 15, 0 ≤ orient (anchorsAt z i) (anchorsAt z (next i)) p) :
    ∃ i : Fin 13, InTriangle (anchorsAt z 0) (anchorsAt z (fanA i))
      (anchorsAt z (fanB i)) p := by
  have h1 : 0 ≤ orient (anchorsAt z 0) (anchorsAt z 1) p := hleft 0
  have h14 : orient (anchorsAt z 0) (anchorsAt z 14) p ≤ 0 := by
    have hh : 0 ≤ orient (anchorsAt z 14) (anchorsAt z 0) p := hleft 14
    rw [orient_reverse] at hh
    linarith

  by_cases h2 : orient (anchorsAt z 0) (anchorsAt z 2) p ≤ 0
  ·
    refine ⟨0,triangle_of_halfplanes (facts.fan_positive 0) h1 (hleft 1) ?_⟩
    change 0 ≤ orient (anchorsAt z 2) (anchorsAt z 0) p
    have hh : orient (anchorsAt z 2) (anchorsAt z 0) p = -orient (anchorsAt z 0) (anchorsAt z 2) p := orient_reverse _ _ _
    rw [hh]
    exact neg_nonneg.mpr h2
  ·
    have hp2 : 0 ≤ orient (anchorsAt z 0) (anchorsAt z 2) p := (lt_of_not_ge h2).le
    by_cases h3 : orient (anchorsAt z 0) (anchorsAt z 3) p ≤ 0
    ·
      refine ⟨1,triangle_of_halfplanes (facts.fan_positive 1) hp2 (hleft 2) ?_⟩
      change 0 ≤ orient (anchorsAt z 3) (anchorsAt z 0) p
      have hh : orient (anchorsAt z 3) (anchorsAt z 0) p = -orient (anchorsAt z 0) (anchorsAt z 3) p := orient_reverse _ _ _
      rw [hh]
      exact neg_nonneg.mpr h3
    ·
      have hp3 : 0 ≤ orient (anchorsAt z 0) (anchorsAt z 3) p := (lt_of_not_ge h3).le
      by_cases h4 : orient (anchorsAt z 0) (anchorsAt z 4) p ≤ 0
      ·
        refine ⟨2,triangle_of_halfplanes (facts.fan_positive 2) hp3 (hleft 3) ?_⟩
        change 0 ≤ orient (anchorsAt z 4) (anchorsAt z 0) p
        have hh : orient (anchorsAt z 4) (anchorsAt z 0) p = -orient (anchorsAt z 0) (anchorsAt z 4) p := orient_reverse _ _ _
        rw [hh]
        exact neg_nonneg.mpr h4
      ·
        have hp4 : 0 ≤ orient (anchorsAt z 0) (anchorsAt z 4) p := (lt_of_not_ge h4).le
        by_cases h5 : orient (anchorsAt z 0) (anchorsAt z 5) p ≤ 0
        ·
          refine ⟨3,triangle_of_halfplanes (facts.fan_positive 3) hp4 (hleft 4) ?_⟩
          change 0 ≤ orient (anchorsAt z 5) (anchorsAt z 0) p
          have hh : orient (anchorsAt z 5) (anchorsAt z 0) p = -orient (anchorsAt z 0) (anchorsAt z 5) p := orient_reverse _ _ _
          rw [hh]
          exact neg_nonneg.mpr h5
        ·
          have hp5 : 0 ≤ orient (anchorsAt z 0) (anchorsAt z 5) p := (lt_of_not_ge h5).le
          by_cases h6 : orient (anchorsAt z 0) (anchorsAt z 6) p ≤ 0
          ·
            refine ⟨4,triangle_of_halfplanes (facts.fan_positive 4) hp5 (hleft 5) ?_⟩
            change 0 ≤ orient (anchorsAt z 6) (anchorsAt z 0) p
            have hh : orient (anchorsAt z 6) (anchorsAt z 0) p = -orient (anchorsAt z 0) (anchorsAt z 6) p := orient_reverse _ _ _
            rw [hh]
            exact neg_nonneg.mpr h6
          ·
            have hp6 : 0 ≤ orient (anchorsAt z 0) (anchorsAt z 6) p := (lt_of_not_ge h6).le
            by_cases h7 : orient (anchorsAt z 0) (anchorsAt z 7) p ≤ 0
            ·
              refine ⟨5,triangle_of_halfplanes (facts.fan_positive 5) hp6 (hleft 6) ?_⟩
              change 0 ≤ orient (anchorsAt z 7) (anchorsAt z 0) p
              have hh : orient (anchorsAt z 7) (anchorsAt z 0) p = -orient (anchorsAt z 0) (anchorsAt z 7) p := orient_reverse _ _ _
              rw [hh]
              exact neg_nonneg.mpr h7
            ·
              have hp7 : 0 ≤ orient (anchorsAt z 0) (anchorsAt z 7) p := (lt_of_not_ge h7).le
              by_cases h8 : orient (anchorsAt z 0) (anchorsAt z 8) p ≤ 0
              ·
                refine ⟨6,triangle_of_halfplanes (facts.fan_positive 6) hp7 (hleft 7) ?_⟩
                change 0 ≤ orient (anchorsAt z 8) (anchorsAt z 0) p
                have hh : orient (anchorsAt z 8) (anchorsAt z 0) p = -orient (anchorsAt z 0) (anchorsAt z 8) p := orient_reverse _ _ _
                rw [hh]
                exact neg_nonneg.mpr h8
              ·
                have hp8 : 0 ≤ orient (anchorsAt z 0) (anchorsAt z 8) p := (lt_of_not_ge h8).le
                by_cases h9 : orient (anchorsAt z 0) (anchorsAt z 9) p ≤ 0
                ·
                  refine ⟨7,triangle_of_halfplanes (facts.fan_positive 7) hp8 (hleft 8) ?_⟩
                  change 0 ≤ orient (anchorsAt z 9) (anchorsAt z 0) p
                  have hh : orient (anchorsAt z 9) (anchorsAt z 0) p = -orient (anchorsAt z 0) (anchorsAt z 9) p := orient_reverse _ _ _
                  rw [hh]
                  exact neg_nonneg.mpr h9
                ·
                  have hp9 : 0 ≤ orient (anchorsAt z 0) (anchorsAt z 9) p := (lt_of_not_ge h9).le
                  by_cases h10 : orient (anchorsAt z 0) (anchorsAt z 10) p ≤ 0
                  ·
                    refine ⟨8,triangle_of_halfplanes (facts.fan_positive 8) hp9 (hleft 9) ?_⟩
                    change 0 ≤ orient (anchorsAt z 10) (anchorsAt z 0) p
                    have hh : orient (anchorsAt z 10) (anchorsAt z 0) p = -orient (anchorsAt z 0) (anchorsAt z 10) p := orient_reverse _ _ _
                    rw [hh]
                    exact neg_nonneg.mpr h10
                  ·
                    have hp10 : 0 ≤ orient (anchorsAt z 0) (anchorsAt z 10) p := (lt_of_not_ge h10).le
                    by_cases h11 : orient (anchorsAt z 0) (anchorsAt z 11) p ≤ 0
                    ·
                      refine ⟨9,triangle_of_halfplanes (facts.fan_positive 9) hp10 (hleft 10) ?_⟩
                      change 0 ≤ orient (anchorsAt z 11) (anchorsAt z 0) p
                      have hh : orient (anchorsAt z 11) (anchorsAt z 0) p = -orient (anchorsAt z 0) (anchorsAt z 11) p := orient_reverse _ _ _
                      rw [hh]
                      exact neg_nonneg.mpr h11
                    ·
                      have hp11 : 0 ≤ orient (anchorsAt z 0) (anchorsAt z 11) p := (lt_of_not_ge h11).le
                      by_cases h12 : orient (anchorsAt z 0) (anchorsAt z 12) p ≤ 0
                      ·
                        refine ⟨10,triangle_of_halfplanes (facts.fan_positive 10) hp11 (hleft 11) ?_⟩
                        change 0 ≤ orient (anchorsAt z 12) (anchorsAt z 0) p
                        have hh : orient (anchorsAt z 12) (anchorsAt z 0) p = -orient (anchorsAt z 0) (anchorsAt z 12) p := orient_reverse _ _ _
                        rw [hh]
                        exact neg_nonneg.mpr h12
                      ·
                        have hp12 : 0 ≤ orient (anchorsAt z 0) (anchorsAt z 12) p := (lt_of_not_ge h12).le
                        by_cases h13 : orient (anchorsAt z 0) (anchorsAt z 13) p ≤ 0
                        ·
                          refine ⟨11,triangle_of_halfplanes (facts.fan_positive 11) hp12 (hleft 12) ?_⟩
                          change 0 ≤ orient (anchorsAt z 13) (anchorsAt z 0) p
                          have hh : orient (anchorsAt z 13) (anchorsAt z 0) p = -orient (anchorsAt z 0) (anchorsAt z 13) p := orient_reverse _ _ _
                          rw [hh]
                          exact neg_nonneg.mpr h13
                        ·
                          have hp13 : 0 ≤ orient (anchorsAt z 0) (anchorsAt z 13) p := (lt_of_not_ge h13).le
                          refine ⟨12,triangle_of_halfplanes (facts.fan_positive 12) hp13 (hleft 13) ?_⟩
                          change 0 ≤ orient (anchorsAt z 14) (anchorsAt z 0) p
                          have hh : orient (anchorsAt z 14) (anchorsAt z 0) p = -orient (anchorsAt z 0) (anchorsAt z 14) p := orient_reverse _ _ _
                          rw [hh]
                          exact neg_nonneg.mpr h14

theorem disk_regions {z : Root.Vector} (facts : CoverFacts z) (hz : Root.IsRoot z)
    {p : Point} (hp : inUnitDisk p) :
    Geometry.Rod.MeshCertificate.Contains (vertices z) initial p ∨
      ∃ i : Fin 15, CircularCap (anchorsAt z i) (anchorsAt z (next i)) p := by
  by_cases hleft : ∀ i : Fin 15, 0 ≤ orient (anchorsAt z i) (anchorsAt z (next i)) p
  · obtain ⟨i,hi⟩ := polygon_fan facts hleft
    exact Or.inl (fan_triangle_mem z i hi)
  · push Not at hleft
    obtain ⟨i,hi⟩ := hleft
    exact Or.inr ⟨i, cap_of_orient_nonpos (anchors_unit hz i)
      (anchors_unit hz (next i)) (facts.arc_positive i) hp hi.le⟩

theorem boundary_cap_cover {z : Root.Vector} (hz : Root.IsRoot z) (i : Fin 15)
    {p : Point} (hp : CircularCap (anchorsAt z i) (anchorsAt z (next i)) p) :
    ∃ j : Fin 27, sqDist p (centersAt z j) ≤ (z 4)^2 := by
  refine ⟨boundaryIndex (next i),?_⟩
  exact Geometry.Circle.CircularCap.distance_le (anchors_unit hz i) (anchors_unit hz (next i))
    (radiusAt_sq_lt_one hz) (boundary_contacts_right hz i).le
    (boundary_contacts_left hz (next i)).le hp

/-- The common mesh-cover theorem consumes the actual initial regions,
rewrite validity, terminal faces and boundary caps at the same chart root. -/
theorem covers_of_facts {z : Root.Vector} (hz : Root.IsRoot z) (facts : CoverFacts z) :
    covers 27 (centersAt z) (radiusAt z) := by
  refine ⟨(radiusAt_pos hz).le, fun p hp => ?_⟩
  exact Geometry.Rod.MeshCertificate.point_covered_of_regions
    (steps := steps) (v := vertices z) (faces := initial)
    (cap := fun i : Fin 15 => CircularCap (anchorsAt z i) (anchorsAt z (next i)))
    (disk_regions facts hz hp) facts.mesh_valid
    (fun _ hf => terminal_face_cover facts hz hf) (fun i hcap => boundary_cap_cover hz i hcap)

end
end DiskCovering.N27.Upper
