module

public import DiskCovering.N6.Upper.Circuit.Binding

@[expose] public section

/-! The finite geometric facts are discharged on the same actual root box. -/

namespace DiskCovering.N6.Upper
open Root (a actualCenters actual_contacts b point1 point5 pointA pointB pointD)
open Geometry.Rod (orient)
open Geometry.Basic (cross vsub)
open Geometry.Rod.MeshCertificate DiskCovering.N6.Upper.UpperInput Circuit.UpperCircuit Circuit.Ranges.UpperCircuit
noncomputable section

theorem actual_facts : Facts := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change 0 < orient (vertices 0) (vertices 1) (vertices 2) ∧
        0 < orient (vertices 0) (vertices 7) (vertices 2) ∧
        0 < orient (vertices 7) (vertices 1) (vertices 2) ∧
        orient (vertices 0) (vertices 1) (vertices 7) = 0
      refine ⟨sign0,sign1,sign2,?_⟩
      simp [vertices,pointB,orient,cross,vsub]
    · change 0 < orient (vertices 5) (vertices 0) (vertices 4) ∧
        0 < orient (vertices 5) (vertices 6) (vertices 4) ∧
        0 < orient (vertices 6) (vertices 0) (vertices 4) ∧
        orient (vertices 5) (vertices 0) (vertices 6) = 0
      refine ⟨sign3,sign4,sign5,?_⟩
      simp [vertices,pointA,orient,cross,vsub]
    · change 0 < orient (vertices 3) (vertices 4) (vertices 0) ∧
        0 < orient (vertices 3) (vertices 9) (vertices 0) ∧
        0 < orient (vertices 9) (vertices 4) (vertices 0) ∧
        orient (vertices 3) (vertices 4) (vertices 9) = 0
      refine ⟨sign6,sign7,sign8,?_⟩
      simp only [vertices,pointD,point1,point5,orient,cross,vsub]
      ring
    · exact ⟨sign9,sign10,sign11,sign12⟩
    · exact ⟨sign13,sign14,sign15,sign16⟩
    · exact ⟨sign17,sign18,sign19,sign20⟩
    · exact ⟨sign21,sign22,sign23,sign24⟩
    · exact ⟨sign25,sign26,sign27,sign28⟩
    · change 0 < orient (vertices 6) (vertices 7) (vertices 8) ∧
        0 < orient (vertices 6) (vertices 0) (vertices 8) ∧
        0 < orient (vertices 0) (vertices 7) (vertices 8) ∧
        orient (vertices 6) (vertices 7) (vertices 0) = 0
      refine ⟨sign29,sign30,sign31,?_⟩
      simp [vertices,pointA,pointB,orient,cross,vsub]
  · intro i
    fin_cases i
    · simpa [anchors,vertices,orient,cross,vsub] using sign32
    · simpa [anchors,vertices,orient,cross,vsub] using sign33
    · simpa [anchors,vertices,orient,cross,vsub] using sign34
    · simpa [anchors,vertices,orient,cross,vsub] using sign35
  · have endA : sqDist (-1,0) (pointA a) ≤ radius^2 := by linarith [sign39]
    have endB : sqDist (1,0) (pointB b) ≤ radius^2 := by linarith [sign40]
    rcases actual_contacts with ⟨hp1,hp2,hp5,h1A,h1D,h2B,h2C,h3A,h3B,h3C,h5D,h5C⟩
    intro i
    fin_cases i
    · constructor
      · simpa [anchors,arcCenters,centers,actualCenters] using endB
      · simpa [anchors,arcCenters,centers,actualCenters] using h2B.le
    · constructor
      · simpa [anchors,arcCenters,centers,actualCenters] using h2C.le
      · simpa [anchors,arcCenters,centers,actualCenters] using h5C.le
    · constructor
      · simpa [anchors,arcCenters,centers,actualCenters] using h5D.le
      · simpa [anchors,arcCenters,centers,actualCenters] using h1D.le
    · constructor
      · simpa [anchors,arcCenters,centers,actualCenters] using h1A.le
      · simpa [anchors,arcCenters,centers,actualCenters] using endA
  · linarith [sign36]
  · linarith [sign37]
  · linarith [sign38]

theorem centers_cover : covers 6 centers radius := centers_cover_of_facts actual_facts

theorem radius_feasible : feasible 6 radius := ⟨centers,centers_cover⟩

theorem optimalRadius_le_radius : optimalRadius 6 ≤ radius :=
  csInf_le (feasible_bddBelow 6) radius_feasible

end
end DiskCovering.N6.Upper
