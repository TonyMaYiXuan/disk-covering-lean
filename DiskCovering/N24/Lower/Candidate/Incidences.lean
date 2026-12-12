module

public import DiskCovering.N24.Lower.Candidate.RootNetwork

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate
open Root (contact_0_1_8 contact_0_3_6 contact_0_4_7 contact_0_4_8 contact_0_5_6 contact_0_5_7 contact_10_17 contact_10_19 contact_11_12 contact_11_23 contact_12_20 contact_13_20 contact_13_22 contact_14_21 contact_14_23 contact_15_16 contact_15_21 contact_17_18 contact_18_22 contact_1_12_20 contact_1_8_13 contact_3_11_23 contact_3_6_14 contact_4_10_17 contact_4_7_10 contact_4_8_18 contact_5_6_15 contact_5_7_9 contact_5_9_16 contact_6_14_21 contact_7_10_19 contact_7_9_19 contact_8_13_22 contact_9_16 contact_9_19)
noncomputable section

theorem residual_zero (j : Fin 35) : (contacts j).residual = 0 := by
  fin_cases j
  · exact contact_9_16
  · exact contact_9_19
  · exact contact_10_17
  · exact contact_10_19
  · exact contact_11_12
  · exact contact_11_23
  · exact contact_12_20
  · exact contact_13_20
  · exact contact_13_22
  · exact contact_14_21
  · exact contact_14_23
  · exact contact_15_16
  · exact contact_15_21
  · exact contact_17_18
  · exact contact_18_22
  · exact contact_0_1_8
  · exact contact_0_3_6
  · exact contact_0_4_7
  · exact contact_0_4_8
  · exact contact_0_5_6
  · exact contact_0_5_7
  · exact contact_1_8_13
  · exact contact_1_12_20
  · exact contact_3_6_14
  · exact contact_3_11_23
  · exact contact_4_7_10
  · exact contact_4_8_18
  · exact contact_4_10_17
  · exact contact_5_6_15
  · exact contact_5_7_9
  · exact contact_5_9_16
  · exact contact_6_14_21
  · exact contact_7_9_19
  · exact contact_7_10_19
  · exact contact_8_13_22

theorem critical_contact (j : Fin 35) (v : Fin 24) (h : v ∈ (contacts j).members) :
    sqDist (contacts j).witness (centers v) = radius^2 := by
  have hd := determinant_nonzero j
  have he := residual_zero j
  rw [DiskCovering.N24.Root.radius_sq]
  cases hc : contacts j with
  | boundary a b =>
    rw [hc] at hd he h
    rcases Upper.anchor_incidences hd he with ⟨_,ha,hb⟩
    simp only [Contact.members,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact ha
    · exact hb
  | triangle a b c =>
    rw [hc] at hd he h
    rcases triangle_exact hd he with ⟨ha,hb,hc'⟩
    simp only [Contact.members,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc'

theorem all_rods_tight (e : Rod) :
    sqDist (criticalNodes (edges e).1) (criticalNodes (edges e).2) = radius^2 := by
  change sqDist (criticalNodes (contactVertex (rodAddress e).source))
    (criticalNodes (centerVertex (rodAddress e).center)) = radius^2
  rw [witness_lookup,center_lookup]
  apply critical_contact
  exact (all_physical_rods _ _).2 ⟨e,rfl,rfl⟩

end
end DiskCovering.N24.Lower.Candidate
