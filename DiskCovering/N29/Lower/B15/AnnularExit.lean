module

public import DiskCovering.N29.Lower.Classification.AnnularBudget
public import DiskCovering.N29.Lower.Classification.AnnularRimProbe

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenOuter
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.AnnularPrice
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- At fourteen SSO faces the actual block would have thirteen vertices and
twelve shell vertices. The entire original annulus already spends more
than its total capacity at the unpaired rational prices. -/
theorem at_most_thirteen (ck : run price15 owners owners turns 66=true)
    (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q) (coarse : 10/49≤r)
    (hu : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (o : Outside D Q)
    (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
    (counts : (row D 1).card=if Q.card=14 then P.size else P.size+2) :
    (row D 1).card≤13 := by
  have inside := zero_faces A o
  have deep : P.size<Q.card := P.size_eq.symm ▸ A.shell_lt
  by_contra! many
  rcases o with ⟨q,all⟩|⟨q,leaf⟩
  · simp only [q, ite_true] at counts
    omega
  · simp [q] at counts
    have size : P.size=12 := by omega
    have central := P.face_count
    have C : (onBlock D.labels.1 Q).card=12 := by omega
    have total := D.incidences.face_count
    have F : D.labels.1.card=41 := by omega
    have B := budget price15 single15 66 (by norm_num [price15,rate15]) (by norm_num [price15,slope15])
      ck single_fifteen_checked M A coarse hu (by omega) noOOO (by
        intro f hf outside
        by_contra! none
        have dis : Disjoint f (positiveOwners d) := Finset.disjoint_left.mpr (fun i hi => none i hi)
        exact outside (inside ▸ Finset.mem_filter.mpr ⟨hf,dis⟩))
    rw [F,hb,C] at B
    norm_num [price15,rate15,slope15,intercept15,single15] at B
    linarith only [B,Real.pi_gt_d6]

end
end DiskCovering.N29.Lower.B15.Classification.FifteenOuter
