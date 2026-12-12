module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.ActualBoundary
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkLists
public import DiskCovering.Geometry.FiniteComplex.FiniteRingWord

@[expose] public section

/-! The mixed annulus is built from *all* actual BBI and BII faces.  Its
adjacencies are actual BI edges.  Each such edge has exactly two incident
mixed faces, and each mixed face has exactly two such edges.  Thus the
degree-two assertion is obtained from the prepared cover, before selecting
any cap/fan model or finite catalogue entry.
-/

namespace DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.SupportedCycle Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteLinkIncidence
open scoped Classical
noncomputable section

def Outer {m : ℕ} (centers : Fin m → Point) (v : Fin m) : Prop :=
  v ∈ unitBoundaryCells centers

def Mixed {m : ℕ} {centers : Fin m → Point} (f : ActualFace centers) : Prop :=
  (∃ b ∈ f.val, Outer centers b) ∧ (∃ i ∈ f.val, ¬ Outer centers i)

def BI {m : ℕ} (centers : Fin m → Point) (e : Sym2 (Fin m)) : Prop :=
  ∃ b i : Fin m, e = s(b,i) ∧ Outer centers b ∧ ¬ Outer centers i

theorem bi_pair {m : ℕ} (centers : Fin m → Point) (a b : Fin m) :
    BI centers s(a,b) ↔
      (Outer centers a ∧ ¬ Outer centers b) ∨ (Outer centers b ∧ ¬ Outer centers a) := by
  constructor
  · rintro ⟨v,w,he,hv,hw⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨hv,hw⟩
    · exact Or.inr ⟨hv,hw⟩
  · rintro (⟨ha,hb⟩ | ⟨hb,ha⟩)
    · exact ⟨a,b,rfl,ha,hb⟩
    · exact ⟨b,a,by simp only [Sym2.eq_swap],hb,ha⟩

def biEdges {m : ℕ} {centers : Fin m → Point} (f : ActualFace centers) :
    Finset (Sym2 (Fin m)) := f.linkTriangle.edges.filter (BI centers)

theorem bi_edges_two {m : ℕ} {centers : Fin m → Point} (f : ActualFace centers)
    (hf : Mixed f) : (biEdges f).card = 2 := by
  classical
  have h01 : f.labels 0 ≠ f.labels 1 := f.labels.injective.ne (by decide)
  have h12 : f.labels 1 ≠ f.labels 2 := f.labels.injective.ne (by decide)
  have h02 : f.labels 0 ≠ f.labels 2 := f.labels.injective.ne (by decide)
  have hm : (Outer centers (f.labels 0) ∨ Outer centers (f.labels 1) ∨
      Outer centers (f.labels 2)) ∧
      (¬ Outer centers (f.labels 0) ∨ ¬ Outer centers (f.labels 1) ∨
      ¬ Outer centers (f.labels 2)) := by
    simpa [Mixed,f.mem_iff_labels,or_left_comm,or_assoc] using hf
  by_cases h0 : Outer centers (f.labels 0) <;>
    by_cases h1 : Outer centers (f.labels 1) <;>
      by_cases h2 : Outer centers (f.labels 2)
  all_goals simp [h0,h1,h2] at hm
  all_goals simp [biEdges,SupportedCycle.ActualFace.linkTriangle,Geometry.FiniteComplex.FiniteLinkEuler.Triangle.edges,
    Finset.filter_insert,Finset.filter_singleton,bi_pair,h0,h1,h2,
    h01,h12,h02,h01.symm,h02.symm]

theorem mixed_of_bi_face {m : ℕ} {centers : Fin m → Point}
    (e : Sym2 (Fin m)) (he : BI centers e) (f : ActualFace centers)
    (hf : e ∈ f.linkTriangle.edges) : Mixed f := by
  obtain ⟨b,i,rfl,hb,hi⟩ := he
  have hpair := (f.linkTriangle_edge b i).1 hf
  exact ⟨⟨b,hpair.2.1,hb⟩,⟨i,hpair.2.2,hi⟩⟩

abbrev Face {m : ℕ} (centers : Fin m → Point) := {f : ActualFace centers // Mixed f}

def graph {m : ℕ} (centers : Fin m → Point) : SimpleGraph (Face centers) :=
  localFaceGraph (BI centers) (fun f e => e ∈ f.val.linkTriangle.edges)

theorem bi_not_boundary {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : BoundaryModel m r centers) (e : Sym2 (Fin m)) (he : BI centers e) :
    e.toFinset ∉ model.boundaryEdges := by
  obtain ⟨b,i,rfl,hb,hi⟩ := he
  intro hboundary
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hboundary
  have hmem : i ∈ ({model.cycle.owner j,model.cycle.owner (model.cycle.next j)} : Finset (Fin m)) := by
    rw [hj]
    simp
  rcases Finset.mem_insert.mp hmem with heq | hmem
  · apply hi
    rw [heq]
    exact (model.cycle.owner_range _).2 ⟨j,rfl⟩
  · have heq := Finset.mem_singleton.mp hmem
    apply hi
    rw [heq]
    exact (model.cycle.owner_range _).2 ⟨model.cycle.next j,rfl⟩

theorem bi_actual_incidence_two {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : BoundaryModel m r centers) (e : Sym2 (Fin m)) (he : BI centers e)
    (f : ActualFace centers) (hf : e ∈ f.linkTriangle.edges) :
    (Finset.univ.filter (fun g : ActualFace centers => e ∈ g.linkTriangle.edges)).card = 2 := by
  classical
  obtain ⟨b,i,rfl,hb,hi⟩ := he
  have hpair := (f.linkTriangle_edge b i).1 hf
  have hadj : (Geometry.UnitDiskVoronoi.actualLinkSkeleton centers).Adj b i :=
    ⟨hpair.1,f.witness,
      f.witness_mem model.normalized.no_three_collinear b hpair.2.1,
      f.witness_mem model.normalized.no_three_collinear i hpair.2.2⟩
  have hc := model.actualLink_pair_incidence model.normalized.no_three_collinear
    model.normalized.no_four_cocircular model.normalized.no_boundary_circumcenter b i hadj
  have hn := bi_not_boundary model s(b,i) ⟨b,i,rfl,hb,hi⟩
  have hn' : ({b,i} : Finset (Fin m)) ∉ model.boundaryEdges := by
    simpa only [Sym2.toFinset_mk_eq] using hn
  simpa only [hn',ite_false] using hc

theorem bi_mixed_incidence_two {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : BoundaryModel m r centers) (e : Sym2 (Fin m)) (he : BI centers e)
    (f : Face centers) (hf : e ∈ f.val.linkTriangle.edges) :
    (Finset.univ.filter (fun g : Face centers => e ∈ g.val.linkTriangle.edges)).card = 2 := by
  classical
  let all := Finset.univ.filter (fun g : ActualFace centers => e ∈ g.linkTriangle.edges)
  let mixed := Finset.univ.filter (fun g : Face centers => e ∈ g.val.linkTriangle.edges)
  have himage : mixed.image Subtype.val = all := by
    ext g
    constructor
    · intro hg
      obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hh).2⟩
    · intro hg
      have hedge := (Finset.mem_filter.mp hg).2
      let h : Face centers := ⟨g,mixed_of_bi_face e he g hedge⟩
      exact Finset.mem_image.mpr ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hedge⟩,rfl⟩
  have hcard := Finset.card_image_of_injective mixed (@Subtype.val_injective _ _)
  rw [himage] at hcard
  change mixed.card = 2
  rw [←hcard]
  exact bi_actual_incidence_two model e he f.val hf

/-- Every actual mixed face, including every BBI face adjacent to a removed
BBB cap, has degree exactly two in the one graph on all mixed faces. -/
theorem actual_degree_two {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : BoundaryModel m r centers) (f : Face centers) :
    (graph centers).degree f = 2 := by
  classical
  obtain ⟨e₁,e₂,hne,hes⟩ := Finset.card_eq_two.mp (bi_edges_two f.val f.property)
  have he₁ : BI centers e₁ ∧ e₁ ∈ f.val.linkTriangle.edges := by
    have hmem : e₁ ∈ biEdges f.val := by rw [hes]; simp
    unfold biEdges at hmem
    have h := Finset.mem_filter.mp hmem
    exact ⟨h.2,h.1⟩
  have he₂ : BI centers e₂ ∧ e₂ ∈ f.val.linkTriangle.edges := by
    have hmem : e₂ ∈ biEdges f.val := by rw [hes]; simp
    unfold biEdges at hmem
    have h := Finset.mem_filter.mp hmem
    exact ⟨h.2,h.1⟩
  have hlocal (e : Sym2 (Fin m)) :
      (BI centers e ∧ e ∈ f.val.linkTriangle.edges) ↔ e = e₁ ∨ e = e₂ := by
    have h : e ∈ biEdges f.val ↔ e = e₁ ∨ e = e₂ := by rw [hes]; simp
    simpa [biEdges,and_comm] using h
  have hdeg := degree_of_two_local_edges (BI centers)
    (fun g : Face centers => fun e => e ∈ g.val.linkTriangle.edges) f e₁ e₂ hlocal
    (by
      intro g hgf hg₁ hg₂
      exact Geometry.UnitDiskVoronoi.actualLink_unique_face_of_two_edges model.normalized.no_three_collinear
        g.val f.val e₁ e₂ (fun h => hgf (Subtype.ext h)) hne hg₁ he₁.2 hg₂ he₂.2)
  have hcount₁ := bi_mixed_incidence_two model e₁ he₁.1 f he₁.2
  have hcount₂ := bi_mixed_incidence_two model e₂ he₂.1 f he₂.2
  have hmem₁ : f ∈ Finset.univ.filter (fun g : Face centers => e₁ ∈ g.val.linkTriangle.edges) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,he₁.2⟩
  have hmem₂ : f ∈ Finset.univ.filter (fun g : Face centers => e₂ ∈ g.val.linkTriangle.edges) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,he₂.2⟩
  change (localFaceGraph (BI centers) (fun g : Face centers =>
    fun e => e ∈ g.val.linkTriangle.edges)).degree f = 2
  rw [hdeg,Finset.card_erase_of_mem hmem₁,Finset.card_erase_of_mem hmem₂,hcount₁,hcount₂]

theorem actual_ordered_cycle {m : ℕ} {r : ℝ} {centers : Fin m → Point}
    (model : BoundaryModel m r centers) (hconnected : (graph centers).Connected) :
    ∃ xs : List (Face centers), xs.Nodup ∧ 3 ≤ xs.length ∧
      (∀ f, f ∈ xs) ∧
      ∀ f g, (graph centers).Adj f g ↔
        s(f,g) ∈ (Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map (fun fg => s(fg.1,fg.2)) := by
  classical
  exact Geometry.FiniteComplex.FiniteLinkOrder.exists_ordered_cycle_of_degree_two (graph centers)
    hconnected (actual_degree_two model)

end
end DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces
