module

public import DiskCovering.N23.Lower.Classification.OuterCaps

@[expose] public section

/-! Small clusters are charged on the fifteen original responsibility
arcs. These estimates neither delete an owner nor replace the actual
outer boundary by the boundary left after removing triangular ears. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (gapCap)
open DiskCovering.Geometry.Basic (length vsub)

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem b15_no_five_triple_clusters (hB : D.B=15)
    (S T : Finset (Fin D.B)) (hS : S.card=5) (hT : T.card=3)
    (hST : Disjoint S T) (p q : Point)
    (hp : ∀ j∈S, length (vsub (D.center (D.boundary.owner j)) p)≤2*D.rho)
    (hq : ∀ j∈T, length (vsub (D.center (D.boundary.owner j)) q)≤D.rho) :
    False := by
  have h := D.cluster_budget (k:=2) ![S,T] ![p,q] ![3*D.rho,2*D.rho]
    (by intro i; fin_cases i <;> simp <;> linarith [D.radius_nonneg])
    (by intro i; fin_cases i <;> simp <;> linarith [D.rho_quarter])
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
  have hc : (S∪T).card=8 := by
    rw [Finset.card_union_of_disjoint hST,hS,hT]
  rw [hu,hc,hB] at h
  norm_num [Fin.sum_univ_two] at h
  have h₁ := D.arcsin_radius_lt_cap
  have h₂ := D.arcsin_two_radius_lt
  have h₃ := D.arcsin_three_radius_lt
  norm_num [gapCap] at h₁
  linarith

theorem b15_no_three_disjoint_triples (hB : D.B=15)
    (S T V : Finset (Fin D.B)) (hS : S.card=3) (hT : T.card=3) (hV : V.card=3)
    (hST : Disjoint S T) (hSV : Disjoint S V) (hTV : Disjoint T V)
    (p q z : Point)
    (hp : ∀ j∈S, length (vsub (D.center (D.boundary.owner j)) p)≤D.rho)
    (hq : ∀ j∈T, length (vsub (D.center (D.boundary.owner j)) q)≤D.rho)
    (hz : ∀ j∈V, length (vsub (D.center (D.boundary.owner j)) z)≤D.rho) :
    False := by
  have h := D.cluster_budget (k:=3) ![S,T,V] ![p,q,z] (fun _=>2*D.rho)
    (by intro i; linarith [D.radius_nonneg])
    (by intro i; linarith [D.rho_quarter])
    (by
      intro i j hj
      fin_cases i
      · change j∈S at hj
        change length (vsub (D.center (D.boundary.owner j)) p)+D.rho≤2*D.rho
        linarith [hp j hj]
      · change j∈T at hj
        change length (vsub (D.center (D.boundary.owner j)) q)+D.rho≤2*D.rho
        linarith [hq j hj]
      · change j∈V at hj
        change length (vsub (D.center (D.boundary.owner j)) z)+D.rho≤2*D.rho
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
  have hc : ((S∪T)∪V).card=9 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hSV,hTV⟩),
      Finset.card_union_of_disjoint hST,hS,hT,hV]
  rw [hu,hc,hB] at h
  norm_num at h
  have h₁ := D.arcsin_radius_lt_cap
  have h₂ := D.arcsin_two_radius_lt
  norm_num [gapCap] at h₁
  linarith

theorem b15_three_outer_faces_not_disjoint (hB : D.B=15) (f g k : D.Face)
    (hf : f∈D.outerFaces) (hg : g∈D.outerFaces) (hk : k∈D.outerFaces)
    (hfg : Disjoint (D.outerIndices f) (D.outerIndices g))
    (hfk : Disjoint (D.outerIndices f) (D.outerIndices k))
    (hgk : Disjoint (D.outerIndices g) (D.outerIndices k)) : False :=
  D.b15_no_three_disjoint_triples hB _ _ _
    (D.outerIndices_card f hf) (D.outerIndices_card g hg) (D.outerIndices_card k hk)
    hfg hfk hgk (D.witness f) (D.witness g) (D.witness k)
    (fun _ hj=>D.outerIndices_witness f hj)
    (fun _ hj=>D.outerIndices_witness g hj)
    (fun _ hj=>D.outerIndices_witness k hj)

theorem b15_outer_pair_triple_not_disjoint (hB : D.B=15) (f g k : D.Face)
    (hf : f∈D.outerFaces) (hg : g∈D.outerFaces) (hk : k∈D.outerFaces)
    (hi : (D.outerIndices f∩D.outerIndices g).card=1)
    (hd : Disjoint (D.outerIndices f∪D.outerIndices g) (D.outerIndices k)) : False := by
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hi
  have ham : a∈D.outerIndices f∩D.outerIndices g := by rw [ha]; simp
  have hc : (D.outerIndices f∪D.outerIndices g).card=5 := by
    have h := Finset.card_union_add_card_inter (D.outerIndices f) (D.outerIndices g)
    rw [D.outerIndices_card f hf,D.outerIndices_card g hg,hi] at h
    omega
  apply D.b15_no_five_triple_clusters hB _ _ hc (D.outerIndices_card k hk)
    hd (D.center (D.boundary.owner a)) (D.witness k)
  · intro j hj
    rcases Finset.mem_union.mp hj with hj|hj
    · exact D.face_edge_length f ((D.mem_outerIndices f j).mp hj)
        ((D.mem_outerIndices f a).mp (Finset.mem_inter.mp ham).1)
    · exact D.face_edge_length g ((D.mem_outerIndices g j).mp hj)
        ((D.mem_outerIndices g a).mp (Finset.mem_inter.mp ham).2)
  · exact fun _ hj=>D.outerIndices_witness k hj

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
