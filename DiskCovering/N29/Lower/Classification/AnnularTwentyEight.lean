module

public import DiskCovering.N29.Lower.Classification.AnnularBudget
public import DiskCovering.N29.Lower.Classification.AnnularRimProbe

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.AnnularPrice
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.OriginalAngles DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter Geometry.Basic.VectorAngle
open DiskCovering.N29.Lower.Classification.B17Unit22 B17Unit22.OrdinaryFoot
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- Source-level extinction of the 28-disk branch (B17) given the Boolean
whole-domain price check. All counts, both circumcircle apex branches and
the original annulus sums are supplied here by the physical minimum. -/
theorem exclude_pair (checked : run price17 owners owners turns 66=true)
    (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q) (coarse : 10/49≤r)
    (hu : r≤(Root.cap:ℝ)) (hn : n=28) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) (hq : Q.card=11)
    (full : Q=Finset.univ \ positiveOwners d) (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d) : False := by
  have C := P.face_count
  have c11 : (onBlock D.labels.1 Q).card=11 := by omega
  have count := D.incidences.face_count
  have f37 : D.labels.1.card=37 := by omega
  have price := budget price17 single17 66 (by norm_num [price17,rate17]) (by norm_num [price17,slope17])
    checked single_checked M A coarse hu (by omega) noOOO (by
      intro f hf no
      have fail : ¬f⊆Q := fun sub => no (Finset.mem_filter.mpr ⟨hf,sub⟩)
      obtain ⟨i,hi,hq'⟩ := Finset.not_subset.mp fail
      exact ⟨i,hi,by rw [full] at hq';simpa using hq'⟩)
  rw [f37,hb,c11] at price
  norm_num [price17,rate17,slope17,intercept17,single17] at price
  linarith only [price,Real.pi_gt_d6]

end
end DiskCovering.N29.Lower.Classification.AnnularPrice
