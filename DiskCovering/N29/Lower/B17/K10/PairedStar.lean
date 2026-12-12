module

public import DiskCovering.N29.Lower.B17.K10.StarOrder
public import DiskCovering.N29.Lower.Classification.OriginalFourFaces
public import DiskCovering.N29.Lower.Classification.OriginalStarAngles

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim cycleNext positiveOwners rimEdges)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

abbrev StarSet (D : PhysicalDiagram d mark r) (x : Fin n) := D.labels.1.filter (fun f => x∈f)

/-- Each of the k actual incident faces supplies its own distinct opposite
face on its link edge, all in the original triangulation. -/
structure PairedStar (D : PhysicalDiagram d mark r) (x : Fin n) where
  opposite : ↥(StarSet D x) ↪ Finset (Fin n)
  actual : ∀ f,opposite f∈D.labels.1
  outside : ∀ f,x∉opposite f
  shared : ∀ f,f.val.erase x⊆opposite f
  nonowners : ∀ f : ↥(StarSet D x),Disjoint (f.val.erase x) (positiveOwners d)
  degree : (StarSet D x).card=(neighbors D.labels.1 x).card
  angles : (∑ f∈StarSet D x,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x)=2*Real.pi

theorem paired_star (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q) {x : Fin n}
    (deep : x∈Q\shell Q (positiveOwners d) D.labels.1) : Nonempty (PairedStar D x) := by
  have xq := (Finset.mem_sdiff.mp deep).1
  have non := Finset.disjoint_left.mp A.nonowners xq
  let F := StarSet D x
  let e := fun f : ↥F => f.val.erase x
  have data (f : ↥F) : f.val∈D.labels.1 ∧ x∈f.val := Finset.mem_filter.mp f.property
  have size (f : ↥F) : (e f).card=2 := by
    change (f.val.erase x).card=2
    rw [Finset.card_erase_of_mem (data f).2,(D.incidences.faces _ (data f).1).1]
  have neighbors' (f : ↥F) : e f⊆neighbors D.labels.1 x := by
    intro z m
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp m
    exact adjacent_of_face (data f).1 ne.symm (data f).2 mem
  have interior (f : ↥F) : Disjoint (e f) (positiveOwners d) := by
    apply Finset.disjoint_left.mpr
    intro i m owner
    exact (Finset.mem_sdiff.mp deep).2 (Finset.mem_filter.mpr ⟨xq,i,owner,mem_neighbors.mp (neighbors' f m)⟩)
  have boundary (u : Finset (Fin n)) (m : u∈rimEdges D.labels.2) : u⊆positiveOwners d := by
    obtain ⟨⟨a,b⟩,rim,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨t,_,id⟩ := Finset.mem_image.mp (D.listed.2.2.symm ▸ rim)
    have one := congrArg Prod.fst id
    have two := congrArg Prod.snd id
    change D.owner t=a at one
    change D.owner (cycleNext t)=b at two
    have own (k) : D.owner k∈positiveOwners d := D.listed.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
    exact Finset.insert_subset_iff.mpr ⟨one ▸ own t,Finset.singleton_subset_iff.mpr (two ▸ own _)⟩
  have candidate (f : ↥F) : ∃ g∈D.labels.1,x∉g ∧ e f⊆g := by
    have nr : e f∉rimEdges D.labels.2 := by
      intro h
      obtain ⟨z,m⟩ := Finset.card_pos.mp (show 0<(e f).card by rw [size];decide)
      exact Finset.disjoint_left.mp (interior f) m (boundary _ h m)
    have sub : e f⊆f.val := Finset.erase_subset _ _
    let rows := D.labels.1.filter (fun g => e f⊆g)
    have two : rows.card=2 := (D.incidences.recurs.edge_incidence (data f).1 sub (size f)).trans (ite_eq_right nr)
    have self : f.val∈rows := Finset.mem_filter.mpr ⟨(data f).1,sub⟩
    obtain ⟨g,hg⟩ := Finset.card_pos.mp (show 0<(rows.erase f.val).card by rw [Finset.card_erase_of_mem self,two];decide)
    obtain ⟨different,member⟩ := Finset.mem_erase.mp hg
    obtain ⟨actual,contains⟩ := Finset.mem_filter.mp member
    refine ⟨g,actual,?_,contains⟩
    intro xg
    have incl : f.val⊆g := by
      rw [←Finset.insert_erase (data f).2];exact Finset.insert_subset_iff.mpr ⟨xg,contains⟩
    exact different (Finset.eq_of_subset_of_card_le incl (by rw [(D.incidences.faces _ actual).1,(D.incidences.faces _ (data f).1).1])).symm
  choose other actual outside shared using candidate
  have edgeInj : Function.Injective e := by
    intro f g id
    apply Subtype.ext
    simpa only [e,Finset.insert_erase (data f).2,Finset.insert_erase (data g).2] using congrArg (insert x) id
  have inj : Function.Injective other := by
    intro f g id
    by_contra! diff
    exact DiskCovering.N29.Lower.Classification.OriginalFour.opposite_distinct D (size f) (size g) (edgeInj.ne diff)
      (shared f) (id.symm ▸ shared g) (actual f) (outside f) (neighbors' f) (neighbors' g)
  exact ⟨⟨⟨other,inj⟩,actual,outside,shared,interior,(original_degree D non).2,DiskCovering.N29.Lower.Classification.OriginalAngles.star D M x non⟩⟩

theorem PairedStar.disjoint {x : Fin n} (P : PairedStar D x) :
    Disjoint (StarSet D x) (Finset.univ.image P.opposite) := by
  apply Finset.disjoint_left.mpr
  intro f star h
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp h
  exact P.outside g (Finset.mem_filter.mp star).2

/-- The union size is exactly 2k; it can be subtracted from any full
39-face budget without charging a repeated triangle. -/
theorem PairedStar.card_union {x : Fin n} (P : PairedStar D x) :
    (StarSet D x ∪ Finset.univ.image P.opposite).card=2*(neighbors D.labels.1 x).card := by
  rw [Finset.card_union_of_disjoint P.disjoint,Finset.card_image_of_injective _ P.opposite.injective,
    Finset.card_univ,Fintype.card_coe,P.degree];omega

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
