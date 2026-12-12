module

public import DiskCovering.N12.Upper.GeometryBounds

@[expose] public section

namespace DiskCovering.N12.Upper
open Root (KKT Params RootBox active_contacts anchors centersAt faceIndices next9)
open Geometry.Rod (orient)
open Geometry.Basic (cross vsub)
open Geometry.Rod.MeshCertificate GeometrySigns.GeometryBounds GeometryRanges.GeometryBounds DiskCovering.N12.Upper.GeometryBounds
noncomputable section

theorem mesh_valid (x : Params) (hx : RootBox x) :
    ∀ s ∈ steps, s.Valid (vertices x) := by
  intro s hs
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
  fin_cases i
  · exact ⟨mesh_0_0 x hx, mesh_0_1 x hx, mesh_0_2 x hx, mesh_0_3 x hx⟩
  · exact ⟨mesh_1_0 x hx, mesh_1_1 x hx, mesh_1_2 x hx, mesh_1_3 x hx⟩
  · exact ⟨mesh_2_0 x hx, mesh_2_1 x hx, mesh_2_2 x hx, mesh_2_3 x hx⟩
  · exact ⟨mesh_3_0 x hx, mesh_3_1 x hx, mesh_3_2 x hx, mesh_3_3 x hx⟩
  · exact ⟨mesh_4_0 x hx, mesh_4_1 x hx, mesh_4_2 x hx, mesh_4_3 x hx⟩
  · exact ⟨mesh_5_0 x hx, mesh_5_1 x hx, mesh_5_2 x hx, mesh_5_3 x hx⟩
  · exact ⟨mesh_6_0 x hx, mesh_6_1 x hx, mesh_6_2 x hx, mesh_6_3 x hx⟩
  · exact ⟨mesh_7_0 x hx, mesh_7_1 x hx, mesh_7_2 x hx, mesh_7_3 x hx⟩
  · exact ⟨mesh_8_0 x hx, mesh_8_1 x hx, mesh_8_2 x hx, mesh_8_3 x hx⟩
  · exact ⟨mesh_9_0 x hx, mesh_9_1 x hx, mesh_9_2 x hx, by norm_num [vertices, centersAt, anchors, orient, cross, vsub]⟩
  · exact ⟨mesh_10_0 x hx, mesh_10_1 x hx, mesh_10_2 x hx, by norm_num [vertices, centersAt, anchors, orient, cross, vsub]⟩
  · exact ⟨mesh_11_0 x hx, mesh_11_1 x hx, mesh_11_2 x hx, by
      norm_num [vertices, centersAt, anchors, orient, cross, vsub]
      ring⟩
  · exact ⟨mesh_12_0 x hx, mesh_12_1 x hx, mesh_12_2 x hx, by
      norm_num [vertices, centersAt, anchors, orient, cross, vsub]
      ring⟩
  · exact ⟨mesh_13_0 x hx, mesh_13_1 x hx, mesh_13_2 x hx, by
      norm_num [vertices, centersAt, anchors, orient, cross, vsub]
      ring⟩
  · exact ⟨mesh_14_0 x hx, mesh_14_1 x hx, mesh_14_2 x hx, by
      norm_num [vertices, centersAt, anchors, orient, cross, vsub]
      ring⟩
  · exact ⟨mesh_15_0 x hx, mesh_15_1 x hx, mesh_15_2 x hx, mesh_15_3 x hx⟩
  · exact ⟨mesh_16_0 x hx, mesh_16_1 x hx, mesh_16_2 x hx, mesh_16_3 x hx⟩
  · exact ⟨mesh_17_0 x hx, mesh_17_1 x hx, mesh_17_2 x hx, mesh_17_3 x hx⟩
  · exact ⟨mesh_18_0 x hx, mesh_18_1 x hx, mesh_18_2 x hx, mesh_18_3 x hx⟩
  · exact ⟨mesh_19_0 x hx, mesh_19_1 x hx, mesh_19_2 x hx, mesh_19_3 x hx⟩
  · exact ⟨mesh_20_0 x hx, mesh_20_1 x hx, mesh_20_2 x hx, mesh_20_3 x hx⟩
  · exact ⟨mesh_21_0 x hx, mesh_21_1 x hx, mesh_21_2 x hx, mesh_21_3 x hx⟩
  · exact ⟨mesh_22_0 x hx, mesh_22_1 x hx, mesh_22_2 x hx, mesh_22_3 x hx⟩
  · exact ⟨mesh_23_0 x hx, mesh_23_1 x hx, mesh_23_2 x hx, mesh_23_3 x hx⟩
  · exact ⟨mesh_24_0 x hx, mesh_24_1 x hx, mesh_24_2 x hx, mesh_24_3 x hx⟩
  · exact ⟨mesh_25_0 x hx, mesh_25_1 x hx, mesh_25_2 x hx, mesh_25_3 x hx⟩
  · exact ⟨mesh_26_0 x hx, mesh_26_1 x hx, mesh_26_2 x hx, mesh_26_3 x hx⟩
  · exact ⟨mesh_27_0 x hx, mesh_27_1 x hx, mesh_27_2 x hx, mesh_27_3 x hx⟩
  · exact ⟨mesh_28_0 x hx, mesh_28_1 x hx, mesh_28_2 x hx, mesh_28_3 x hx⟩
  · exact ⟨mesh_29_0 x hx, mesh_29_1 x hx, mesh_29_2 x hx, mesh_29_3 x hx⟩
  · exact ⟨mesh_30_0 x hx, mesh_30_1 x hx, mesh_30_2 x hx, mesh_30_3 x hx⟩
  · exact ⟨mesh_31_0 x hx, mesh_31_1 x hx, mesh_31_2 x hx, mesh_31_3 x hx⟩
  · exact ⟨mesh_32_0 x hx, mesh_32_1 x hx, mesh_32_2 x hx, mesh_32_3 x hx⟩

theorem fan_positive (x : Params) (hx : RootBox x) (i : Fin 9) :
    0 < cross (anchors x i) (anchors x (next9 i)) := by
  fin_cases i
  · exact fan_0 x hx
  · exact fan_1 x hx
  · exact fan_2 x hx
  · exact fan_3 x hx
  · exact fan_4 x hx
  · exact fan_5 x hx
  · exact fan_6 x hx
  · exact fan_7 x hx
  · exact fan_8 x hx

theorem central_positive (x : Params) (hx : RootBox x) :
    0 < orient (centersAt x 9) (centersAt x 10) (centersAt x 11) := core_12 x hx

theorem core_contacts (x : Params) (hk : KKT x) (hx : RootBox x)
    (k : Fin 13) (j : Fin 3) :
    sqDist (coreWitnesses x k) (centersAt x (faceIndices k j)) ≤ (x 0)^2 := by
  fin_cases k <;> fin_cases j
  · have h := slack_0_0 x hx
    change sqDist (coreWitnesses x 0) (centersAt x 0) ≤ (x 0)^2
    linarith only [h]
  · have h := slack_0_1 x hx
    change sqDist (coreWitnesses x 0) (centersAt x 1) ≤ (x 0)^2
    linarith only [h]
  · have h := slack_0_11 x hx
    change sqDist (coreWitnesses x 0) (centersAt x 11) ≤ (x 0)^2
    linarith only [h]
  · have h := slack_1_0 x hx
    change sqDist (coreWitnesses x 1) (centersAt x 0) ≤ (x 0)^2
    linarith only [h]
  · have h := slack_1_10 x hx
    change sqDist (coreWitnesses x 1) (centersAt x 10) ≤ (x 0)^2
    linarith only [h]
  · have h := slack_1_8 x hx
    change sqDist (coreWitnesses x 1) (centersAt x 8) ≤ (x 0)^2
    linarith only [h]
  · exact (active_contacts x hk 3 0).le
  · exact (active_contacts x hk 3 2).le
  · exact (active_contacts x hk 3 1).le
  · exact (active_contacts x hk 0 0).le
  · exact (active_contacts x hk 0 1).le
  · exact (active_contacts x hk 0 2).le
  · have h := slack_4_2 x hx
    change sqDist (coreWitnesses x 4) (centersAt x 2) ≤ (x 0)^2
    linarith only [h]
  · have h := slack_4_3 x hx
    change sqDist (coreWitnesses x 4) (centersAt x 3) ≤ (x 0)^2
    linarith only [h]
  · have h := slack_4_11 x hx
    change sqDist (coreWitnesses x 4) (centersAt x 11) ≤ (x 0)^2
    linarith only [h]
  · have h := slack_5_3 x hx
    change sqDist (coreWitnesses x 5) (centersAt x 3) ≤ (x 0)^2
    linarith only [h]
  · have h := slack_5_4 x hx
    change sqDist (coreWitnesses x 5) (centersAt x 4) ≤ (x 0)^2
    linarith only [h]
  · have h := slack_5_9 x hx
    change sqDist (coreWitnesses x 5) (centersAt x 9) ≤ (x 0)^2
    linarith only [h]
  · exact (active_contacts x hk 4 0).le
  · exact (active_contacts x hk 4 1).le
  · exact (active_contacts x hk 4 2).le
  · exact (active_contacts x hk 1 0).le
  · exact (active_contacts x hk 1 1).le
  · exact (active_contacts x hk 1 2).le
  · have h := slack_8_5 x hx
    change sqDist (coreWitnesses x 8) (centersAt x 5) ≤ (x 0)^2
    linarith only [h]
  · have h := slack_8_6 x hx
    change sqDist (coreWitnesses x 8) (centersAt x 6) ≤ (x 0)^2
    linarith only [h]
  · have h := slack_8_9 x hx
    change sqDist (coreWitnesses x 8) (centersAt x 9) ≤ (x 0)^2
    linarith only [h]
  · have h := slack_9_6 x hx
    change sqDist (coreWitnesses x 9) (centersAt x 6) ≤ (x 0)^2
    linarith only [h]
  · have h := slack_9_7 x hx
    change sqDist (coreWitnesses x 9) (centersAt x 7) ≤ (x 0)^2
    linarith only [h]
  · have h := slack_9_10 x hx
    change sqDist (coreWitnesses x 9) (centersAt x 10) ≤ (x 0)^2
    linarith only [h]
  · exact (active_contacts x hk 5 0).le
  · exact (active_contacts x hk 5 2).le
  · exact (active_contacts x hk 5 1).le
  · exact (active_contacts x hk 2 0).le
  · exact (active_contacts x hk 2 1).le
  · exact (active_contacts x hk 2 2).le
  · have h := slack_12_9 x hx
    change sqDist (coreWitnesses x 12) (centersAt x 9) ≤ (x 0)^2
    linarith only [h]
  · have h := slack_12_10 x hx
    change sqDist (coreWitnesses x 12) (centersAt x 10) ≤ (x 0)^2
    linarith only [h]
  · have h := slack_12_11 x hx
    change sqDist (coreWitnesses x 12) (centersAt x 11) ≤ (x 0)^2
    linarith only [h]
end
end DiskCovering.N12.Upper
