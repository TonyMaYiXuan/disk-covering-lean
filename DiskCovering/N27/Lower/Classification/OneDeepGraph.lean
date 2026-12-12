module

public import DiskCovering.N27.Lower.Classification.OneDeepDiagram

@[expose] public section

/-! The complete one-deep face grammar projected to its exact common
physical edge set.  Only this proved projection is used by central
responsibility clauses; actual face witnesses are recovered upstream. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepGraph
open DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator DiskCovering.N27.Lower.Classification.OneDeepDiagram DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi

abbrev Graph (k : ℕ) := Finset (Label k×Label k)

def ofComplex {k : ℕ} (T : Complex k) : Graph k :=
  T.biUnion (fun f => (f.product f).filter (fun p => p.1<p.2))

theorem mem_iff {k : ℕ} (T : Complex k) (a b : Label k) :
    (a,b)∈ofComplex T ↔ a<b ∧ ∃ f∈T,a∈f ∧ b∈f := by
  simp only [ofComplex,Finset.mem_biUnion,Finset.mem_filter]
  constructor
  · rintro ⟨f,hf,hab,hlt⟩
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    exact ⟨hlt,f,hf,ha,hb⟩
  · rintro ⟨hlt,f,hf,ha,hb⟩
    exact ⟨f,hf,Finset.mem_product.mpr ⟨ha,hb⟩,hlt⟩

def family (k : ℕ) (hk : k≤12) : Finset (Graph k) :=
  (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.all hk 4).image ofComplex

def neighbors {k : ℕ} (G : Graph k) : Finset (Fin k) :=
  Finset.univ.filter (fun j => (shellLabel j,deepLabel k)∈G)

theorem neighbors_complex {k : ℕ} (T : Complex k) :
    neighbors (ofComplex T)=DiskCovering.N27.Lower.Classification.OneDeepDiagram.neighbors T := by
  ext j
  simp only [neighbors,DiskCovering.N27.Lower.Classification.OneDeepDiagram.neighbors,Finset.mem_filter,Finset.mem_univ,
    true_and,mem_iff,DiskCovering.N27.Lower.Classification.OneDeepDiagram.adjacent,Bool.and_eq_true,Finset.checkAny_eq_true,decide_eq_true_eq]
  have hlt : shellLabel j<deepLabel k := by
    change j.val<k
    exact j.isLt
  have hne : deepLabel k≠shellLabel j := ne_of_gt hlt
  constructor
  · rintro ⟨_,f,hf,hj,hX⟩
    exact ⟨hne,f,hf,hX,hj⟩
  · rintro ⟨_,f,hf,hX,hj⟩
    exact ⟨hlt,f,hf,hj,hX⟩

noncomputable section
variable {R : ℝ} {b k : ℕ} {C : ActualCompetitor R} {u : Fin k → Fin b}
variable (D : ActualBoundaryDiagram C u) (hdeep : C.blockDeep.card=1)

def actual : Graph k := ofComplex (DiskCovering.N27.Lower.Classification.OneDeepDiagram.complex D hdeep)

theorem actual_mem (hk : k≤12) (hcheck : DiskCovering.N27.Lower.Classification.OneDeepCentralReindex.check k hk=true) :
    actual D hdeep∈family k hk :=
  Finset.mem_image.mpr ⟨_,DiskCovering.N27.Lower.Classification.OneDeepDiagram.complex_mem D hdeep hk hcheck,rfl⟩

theorem actual_edge (a c : Label k) (h : (a,c)∈actual D hdeep) :
    VoronoiAdjacent C.centers (DiskCovering.N27.Lower.Classification.OneDeepDiagram.center D a) (DiskCovering.N27.Lower.Classification.OneDeepDiagram.center D c) := by
  obtain ⟨hlt,f,hf,ha,hc⟩ := (mem_iff _ _ _).mp h
  apply (DiskCovering.N27.Lower.Classification.OneDeepDiagram.adjacent_exact D hdeep a c).mp
  simpa only [DiskCovering.N27.Lower.Classification.OneDeepDiagram.adjacent,Bool.and_eq_true,Finset.checkAny_eq_true,decide_eq_true_eq] using
    (show a≠c ∧ ∃ f∈DiskCovering.N27.Lower.Classification.OneDeepDiagram.complex D hdeep,a∈f ∧ c∈f from
      ⟨ne_of_lt hlt,f,hf,ha,hc⟩)

theorem actual_neighbors_card : (neighbors (actual D hdeep)).card=C.deepNeighbors.card := by
  rw [actual,neighbors_complex,DiskCovering.N27.Lower.Classification.OneDeepDiagram.neighbors_card D hdeep]

end
end DiskCovering.N27.Lower.Classification.OneDeepGraph
