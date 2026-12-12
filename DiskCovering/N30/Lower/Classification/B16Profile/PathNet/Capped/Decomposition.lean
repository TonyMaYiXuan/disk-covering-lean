module

public import DiskCovering.N30.Lower.Combinatorics.CappedSimplex
public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Separation

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Capped.SixteenProfile.Net
open scoped BigOperators Classical

abbrev I := Fin 16
abbrev Edge := I×I

theorem partition (l : I→ℝ) (hi : ∀i,l i≤2/3) (total : ∑i,l i=1) :
    ∃T : Finset I,1/3≤∑i∈T,l i ∧ (∑i∈T,l i)≤2/3:=by
  simpa only [show 1-(2/3:ℝ)=1/3 by norm_num] using DiskCovering.N30.Lower.Combinatorics.CappedSimplex.partition l le_rfl hi total

noncomputable def atPair (f : I→ℝ) (e : Edge) := (2*f e.1+f e.2)/3

/-- Push a capped simplex point onto the ordered distinct 2:1 vertices.
The scalar two-group weights are chosen so the first group pays its actual
mass, while independent draws within opposite groups never coincide. -/
structure Distribution (l : I→ℝ) where
  weight : Edge→ℝ
  positive : ∀ e,0≤weight e
  diagonal : ∀ j,weight (j,j)=0
  mass : ∑ e,weight e=1
  moment : ∀ f : I→ℝ,(∑ e,weight e*atPair f e)=∑ i,l i*f i

theorem exists_distribution (l : I→ℝ) (nonneg : ∀ j,0≤l j) (hi : ∀ j,l j≤2/3) (total : ∑ j,l j=1) :
    Nonempty (Distribution l) := by
  obtain ⟨D⟩:=DiskCovering.N30.Lower.Combinatorics.CappedSimplex.exists_distribution l le_rfl (by norm_num : (2/3:ℝ)<1) nonneg hi total
  refine ⟨⟨D.weight,D.positive,D.diagonal,D.mass,?_⟩⟩
  intro f
  simpa only [show ∀e,DiskCovering.N30.Lower.Combinatorics.CappedSimplex.mix (2/3) f e=atPair f e by intro e;unfold DiskCovering.N30.Lower.Combinatorics.CappedSimplex.mix atPair;ring] using D.moment f

end DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Capped.SixteenProfile.Net
