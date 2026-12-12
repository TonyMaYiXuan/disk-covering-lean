module

public import DiskCovering.N29.Lower.B16.SmallPriceData
public import DiskCovering.N29.Lower.Classification.AnnularBudget
meta import DiskCovering.N29.Lower.B16.SmallPriceData
meta import DiskCovering.N29.Lower.Classification.AnnularBudget

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.AnnularPrice
open DiskCovering.N29.Lower.Classification.AnnularPrice (budget owners run turns)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem small16_checked : run small16 owners owners turns 32=true := by native_decide

/-- At 28 sites there are 38 actual faces. Eleven shell edges give eleven
core faces and exactly eleven remaining faces after the sixteen rim SOOs. -/
theorem small16_eleven {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
    (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (coarse : 10/49≤r) (hu : r≤(Root.cap:ℝ)) (hn : n=28) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=11) (hq : Q.card=12)
    (full : Q=Finset.univ \ positiveOwners d) (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d) : False := by
  have c := P.face_count
  have f := D.incidences.face_count
  have central : (onBlock D.labels.1 Q).card=11 := by omega
  have total : D.labels.1.card=38 := by omega
  have B := budget small16 ceiling16 32 (by norm_num [small16]) (by norm_num [small16])
    small16_checked small16_single M A coarse hu (by omega) none (by
      intro t ht out
      have ns : ¬t⊆Q := fun sub => out (Finset.mem_filter.mpr ⟨ht,sub⟩)
      obtain ⟨i,hit,miss⟩ := Finset.not_subset.mp ns
      exact ⟨i,hit,by rw [full] at miss;simpa using miss⟩)
  rw [total,hb,central] at B
  norm_num [small16,ceiling16] at B
  linarith only [B,Real.pi_gt_d6]

end
end DiskCovering.N29.Lower.B16.Classification.AnnularPrice
