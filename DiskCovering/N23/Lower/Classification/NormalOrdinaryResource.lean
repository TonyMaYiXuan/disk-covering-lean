module

public import DiskCovering.N23.Lower.Classification.NormalExceptionalBudget

@[expose] public section

/-! A parameterized resource identity for actual normal-owner groupings.
It permits a proved full-domain price to change without changing the
physical faces, phase sum, selected owners or original boundary arcs.
This is a consequence of those actual quantities, not a new exclusion
assumption or a stand-alone numerical certificate. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} {S : OriginStar D} (G : DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data D S)

theorem ordinary_resource_budget {η C : ℝ} (hη : 0≤η)
    (hprice : ∀ o∈G.usedOwners,G.ownerNet η o+(Energy.Analytic.RadialStrictVoronoiCover.arc D) o≤C)
    (K : Finset (Fin D.B)) :
    1≤((G.usedOwners.card : ℝ)-((G.exceptionalOwners K).card : ℝ))*C+
      (∑ o∈G.exceptionalOwners K,G.ownerNet η o)-1+
      ((D.B : ℝ)-(G.usedOwners.card : ℝ)+((G.exceptionalOwners K).card : ℝ)-
        (K.card : ℝ))*(gapCap : ℝ)+(∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)+2*η := by
  let T:=G.usedOwners\K
  let J:=G.exceptionalOwners K
  have hdis : Disjoint T K := by
    apply Finset.disjoint_left.mpr
    intro o ho hk
    exact (Finset.mem_sdiff.mp ho).2 hk
  have hTJ : Disjoint T J := by
    apply Finset.disjoint_left.mpr
    intro o ho hj
    exact (Finset.mem_sdiff.mp ho).2 (Finset.mem_inter.mp hj).2
  have hparts : T∪J=G.usedOwners := by
    ext o
    simp only [T,J,exceptionalOwners,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    constructor
    · intro h
      exact h.elim And.left And.left
    · intro ho
      by_cases hk : o∈K
      · exact Or.inr ⟨ho,hk⟩
      · exact Or.inl ⟨ho,hk⟩
  have hsum : (∑ o∈G.usedOwners,G.ownerNet η o)=
      (∑ o∈T,G.ownerNet η o)+(∑ o∈J,G.ownerNet η o) := by
    rw [←hparts,Finset.sum_union hTJ]
  have hc : T.card+J.card=G.usedOwners.card := by
    rw [←Finset.card_union_of_disjoint hTJ,hparts]
  have hcR : (T.card : ℝ)+(J.card : ℝ)=(G.usedOwners.card : ℝ) := by exact_mod_cast hc
  have hn : 1-2*η≤∑ o∈G.usedOwners,G.ownerNet η o := by
    rw [G.owner_net_sum]
    exact G.net_lower hη
  rw [hsum] at hn
  have hp:=Finset.sum_le_sum (s:=T)
    (fun o ho=>hprice o (Finset.mem_sdiff.mp ho).1)
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hp
  have ha:=DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.disjoint_arc_lower D T K hdis
  have hcard : (T.card : ℝ)=(G.usedOwners.card : ℝ)-(J.card : ℝ) := by linarith only [hcR]
  rw [hcard] at hp ha
  change 1≤((G.usedOwners.card : ℝ)-(J.card : ℝ))*C+
    (∑ o∈J,G.ownerNet η o)-1+
    ((D.B : ℝ)-(G.usedOwners.card : ℝ)+(J.card : ℝ)-(K.card : ℝ))*(gapCap : ℝ)+
      (∑ o∈K,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)+2*η
  linarith only [hn,hp,ha]

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.NormalOwnerGrouping.Data
