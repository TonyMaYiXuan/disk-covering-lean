module

public import DiskCovering.N23.Lower.Classification.ClusterBudget

@[expose] public section

/-! Mixed actual-owner clusters.  The hypotheses use the exact union,
so overlapping owners are removed only once.  The two centers are actual
geometric witnesses supplied by the consumer; no new cover is postulated.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (gapCap)
open DiskCovering.Geometry.Basic (length vsub)

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem no_seven_rest_mixed_clusters (S T : Finset (Fin D.B))
    (hrest : D.B-(S∪T).card≤7) (p q : Point)
    (hp : ∀ j∈S,length (vsub (D.center (D.boundary.owner j)) p)≤2*D.rho)
    (hq : ∀ j∈T,length (vsub (D.center (D.boundary.owner j)) q)≤D.rho) :
    False := by
  have h:=D.cluster_budget (k:=2) ![S,T] ![p,q] ![3*D.rho,2*D.rho]
    (by intro i;fin_cases i <;> simp <;> linarith [D.radius_nonneg])
    (by intro i;fin_cases i <;> simp <;> linarith [D.rho_quarter])
    (by
      intro i j hj
      fin_cases i
      · change j∈S at hj
        change length (vsub (D.center (D.boundary.owner j)) p)+D.rho≤3*D.rho
        linarith [hp j hj]
      · change j∈T at hj
        change length (vsub (D.center (D.boundary.owner j)) q)+D.rho≤2*D.rho
        linarith [hq j hj])
  have hu : D.clusterUnion ![S,T]=S∪T := by
    ext j
    simp only [D.mem_clusterUnion,Finset.mem_union]
    constructor
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (hj|hj)
      · exact ⟨0,hj⟩
      · exact ⟨1,hj⟩
  rw [hu] at h
  norm_num [Fin.sum_univ_two] at h
  have hn : (0 : ℝ)≤Real.arcsin D.rho/Real.pi :=
    div_nonneg (Real.arcsin_nonneg.mpr D.radius_nonneg) Real.pi_pos.le
  have hc : ((D.B-(S∪T).card : ℕ) : ℝ)≤7 := by exact_mod_cast hrest
  have hm:=mul_le_mul_of_nonneg_right hc hn
  have h₁:=D.arcsin_radius_lt_cap
  have h₂:=D.arcsin_two_radius_lt
  have h₃:=D.arcsin_three_radius_lt
  norm_num [gapCap] at h₁
  linarith

/-- Three shallow-owner clusters with at most two remaining physical
owners already exceed the boundary coverage budget. -/
theorem no_two_rest_three_clusters (S T V : Finset (Fin D.B))
    (hrest : D.B-((S∪T)∪V).card≤2) (p q z : Point)
    (hp : ∀ j∈S,length (vsub (D.center (D.boundary.owner j)) p)≤2*D.rho)
    (hq : ∀ j∈T,length (vsub (D.center (D.boundary.owner j)) q)≤2*D.rho)
    (hz : ∀ j∈V,length (vsub (D.center (D.boundary.owner j)) z)≤2*D.rho) :
    False := by
  have h:=D.cluster_budget (k:=3) ![S,T,V] ![p,q,z] (fun _=>3*D.rho)
    (by intro i;linarith [D.radius_nonneg])
    (by intro i;linarith [D.rho_quarter])
    (by
      intro i j hj
      fin_cases i
      · change j∈S at hj
        change length (vsub (D.center (D.boundary.owner j)) p)+D.rho≤3*D.rho
        linarith [hp j hj]
      · change j∈T at hj
        change length (vsub (D.center (D.boundary.owner j)) q)+D.rho≤3*D.rho
        linarith [hq j hj]
      · change j∈V at hj
        change length (vsub (D.center (D.boundary.owner j)) z)+D.rho≤3*D.rho
        linarith [hz j hj])
  have hu : D.clusterUnion ![S,T,V]=(S∪T)∪V := by
    ext j
    simp only [D.mem_clusterUnion,Finset.mem_union]
    constructor
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro ((hj|hj)|hj)
      · exact ⟨0,hj⟩
      · exact ⟨1,hj⟩
      · exact ⟨2,hj⟩
  rw [hu] at h
  norm_num [Fin.sum_univ_succ] at h
  have hn : (0 : ℝ)≤Real.arcsin D.rho/Real.pi :=
    div_nonneg (Real.arcsin_nonneg.mpr D.radius_nonneg) Real.pi_pos.le
  have hc : ((D.B-((S∪T)∪V).card : ℕ) : ℝ)≤2 := by exact_mod_cast hrest
  have hm:=mul_le_mul_of_nonneg_right hc hn
  have h₁:=D.arcsin_radius_lt_cap
  have h₃:=D.arcsin_three_radius_lt
  norm_num [gapCap] at h₁
  rw [← Finset.union_assoc] at h
  linarith

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
