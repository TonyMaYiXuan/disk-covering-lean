module

public import DiskCovering.N29.Lower.Classification.AnnularRimSum

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.AnnularPrice
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OriginalAngles DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter Geometry.Basic.VectorAngle
open DiskCovering.N29.Lower.Classification.B17Unit22 B17Unit22.OrdinaryFoot
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- All real rim SOO faces, core faces and remaining faces are priced on
one original complex. Every non-core, non-rim face needs one genuine
owner; no choice of angular prices can change the incidence sets. -/
theorem budget (c : Price) (ceiling : ℚ) (fuel : ℕ)
    (rpos : 0≤c.rate) (spos : 0≤c.slope) (checked : run c owners owners turns fuel=true)
    (singleOK : singleRun c.rate ceiling ⟨0,22/7⟩ 22=true)
    (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q) (coarse : 10/49≤r)
    (hu : r≤(Root.cap:ℝ)) (hb : 3≤(positiveOwners d).card)
    (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    (meets : ∀ f∈D.labels.1,f∉onBlock D.labels.1 Q → ∃ i∈f,i∈positiveOwners d) :
    2*Real.pi*((c.slope:ℝ)+c.rate)+((positiveOwners d).card:ℝ)*c.intercept≤
      ((D.labels.1.card-(positiveOwners d).card-(onBlock D.labels.1 Q).card:ℕ):ℝ)*ceiling+
        ((onBlock D.labels.1 Q).card:ℝ)*(13/10) := by
  let F := D.labels.1
  let O := positiveOwners d
  let C := onBlock F Q
  obtain ⟨a,pa⟩ := D.incidences.recurs.original_orientation M
  obtain ⟨S,rows,sc,necessary⟩ := rim_required c fuel spos checked M coarse hu hb noOOO a pa
  let T := F\(S∪C)
  let g := fun f => area a d f-(c.rate:ℝ)*ownerAngle d f
  have subS : S⊆F := fun _ hh => (Finset.mem_filter.mp (rows hh)).1
  have subC : C⊆F := Finset.filter_subset _ _
  have dis : Disjoint S C := by
    apply Finset.disjoint_left.mpr
    intro h hs hc
    have two := (Finset.mem_filter.mp (rows hs)).2
    have empty : Disjoint h O := Finset.disjoint_left.mpr
      (fun x hx => Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp hc).2 hx))
    rw [Finset.disjoint_iff_inter_eq_empty.mp empty,Finset.card_empty] at two
    omega
  have sub := Finset.union_subset subS subC
  have tc := Finset.card_sdiff_add_card_eq_card sub
  change T.card+(S∪C).card=F.card at tc
  rw [Finset.card_union_of_disjoint dis,sc] at tc
  change T.card + (O.card + C.card) = F.card at tc
  have ts : T.card=F.card-O.card-C.card := by omega
  have budgetC : (∑ h∈C,g h)≤(C.card:ℝ)*(13/10:ℝ) := by
    calc
      _ ≤ ∑ _h∈C,(13/10:ℝ) := by
        apply Finset.sum_le_sum
        intro h hh
        have empty := Finset.disjoint_left.mpr (fun j hj => Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp hh).2 hj))
        have zero : ownerAngle d h=0 := by unfold ownerAngle;rw [Finset.disjoint_iff_inter_eq_empty.mp empty,Finset.sum_empty]
        simpa [g,zero] using absolute_cap a pa M hu (subC hh)
      _ = _ := by simp
  have budgetT : (∑ h∈T,g h)≤(T.card:ℝ)*(ceiling:ℝ) := by
    calc
      _ ≤ ∑ _h∈T,(ceiling:ℝ) := by
        apply Finset.sum_le_sum
        intro h hh
        obtain ⟨core,miss⟩ := Finset.mem_sdiff.mp hh
        have outside : h∉C := fun m => miss (Finset.mem_union_right S m)
        obtain ⟨j,hj,jo⟩ := meets h core outside
        exact one_price a pa M hu rpos singleOK core hj jo
      _ = _ := by simp
  have central : C⊆F\S := fun h hh => Finset.mem_sdiff.mpr ⟨subC hh,fun s => Finset.disjoint_left.mp dis s hh⟩
  have rest : (F\S)\C=T := by ext h; simp [T,not_or,and_assoc]
  have sum := Finset.sum_sdiff (f:=g) central
  rw [rest] at sum
  change 2*Real.pi*((c.slope:ℝ)+c.rate)+(O.card:ℝ)*c.intercept≤∑ h∈F\S,g h at necessary
  rw [←sum] at necessary
  rw [←ts]
  exact necessary.trans (add_le_add budgetT budgetC)

end
end DiskCovering.N29.Lower.Classification.AnnularPrice
