module

public import DiskCovering.N30.Lower.B18.OriginalEarsDisjoint
public import DiskCovering.N30.Lower.Classification.OwnerChord.Pair
public import DiskCovering.N30.Lower.Classification.OriginalEarPrice

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OriginalEars
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile
open Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

abbrev TripleChord (i : Fin D.B) := VoronoiAdjacent D.center (O D i) (vertex D i 3)

/-- A three-step owner diagonal accounts for every pure original face. -/
theorem all_two (hb : D.B=18) (hn : D.m≤30) (hU : D.rho<upperRadius) {i : Fin D.B}
    (P : TripleChord D i) : layer D (Q D) 0=Classification.OwnerChord.cap D P := by
  ext f
  constructor
  · intro hf
    by_contra outside
    obtain ⟨j,k,t,W⟩:=window D hb hn hU ((pure_iff D f).mpr hf)
    obtain ⟨disjointSteps,disjointFaces⟩:=disjoint_caps D hb hn hU P outside W
    exact Classification.OwnerChord.no_disjoint_large D hb hn hU W.lower W.upper P (edge D hb W) disjointSteps disjointFaces
  · intro hf
    exact (pure_iff D f).mp (cap_pure D hb hn hU (by decide) (by decide) P hf)

theorem no_triple_span (hb : D.B=18) (hn : D.m≤30) (hU : D.rho<upperRadius)
    (no : ¬∃i,TripleChord D i) : MixedSpan D := by
  intro f _ i j hi hj ne
  have E:=original_pair D ne hi hj
  obtain ⟨k,lo,up,h⟩:=Classification.OwnerChord.span_three D hb hn hU E
  rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl
  · rcases h with a|a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr h)
  · rcases h with a|a
    · exact (no ⟨i, by dsimp only [TripleChord, vertex]; rw [a]; exact E⟩).elim
    · exact (no ⟨j, by dsimp only [TripleChord, vertex]; rw [a]; exact E.symm⟩).elim

def ShortEar (f : D.Face) (i : Fin D.B) : Prop := f.val={vertex D i 0,vertex D i 1,vertex D i 2}

private theorem contains_step {i u : Fin D.B} {f : D.Face} (h : ShortEar D f i) (hu : u∈steps D i 2) :
    O D u∈f.val ∧ O D (N D u)∈f.val := by
  obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hu
  have bound:=Finset.mem_range.mp ht
  rw [show N D (path D i t)=path D i (t+1) from (path_step D i t).symm,h]
  rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> simp [vertex]

/-- Distinct three-owner ears use disjoint original boundary steps. -/
theorem disjoint_ears {i j : Fin D.B} {f g : D.Face} (ne : f≠g) (a : ShortEar D f i) (b : ShortEar D g j) :
    Disjoint (steps D i 2) (steps D j 2) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  obtain ⟨f0,f1⟩:=contains_step D a hu
  obtain ⟨g0,g1⟩:=contains_step D b hv
  exact ne (common_outer_impossible D u f0 f1 g0 g1)

structure Independent : Prop where
  consecutive : ∀ f∈layer D (Q D) 0,∃ i,ShortEar D f i
  disjoint : ∀ {f g : D.Face} {i j : Fin D.B}, f≠g → ShortEar D f i → ShortEar D g j →
    Disjoint (steps D i 2) (steps D j 2)

structure Quadrilateral (i : Fin D.B) : Prop where
  chord : TripleChord D i
  all_faces : layer D (Q D) 0=Classification.OwnerChord.cap D chord
  labels : let v:=Classification.OwnerChord.four D i
    ∃ f g : D.Face,f≠g ∧ layer D (Q D) 0={f,g} ∧
      ((f.val={v 0,v 1,v 2} ∧ g.val={v 0,v 2,v 3}) ∨ (f.val={v 0,v 1,v 3} ∧ g.val={v 1,v 2,v 3}))

theorem physical (root : InteriorVertex D.center) (hn : D.m≤30) (hb : D.B=18) (hU : D.rho<upperRadius) :
    ears D≤3 ∧ ((MixedSpan D ∧ Independent D) ∨ ∃ i,Quadrilateral D i) := by
  by_cases existsChord : ∃ i,TripleChord D i
  · obtain ⟨i,P⟩:=existsChord
    have allF:=all_two D hb hn hU P
    obtain ⟨f,g,fg,cap,form⟩:=Classification.OwnerChord.quadrilateral D hb hn hU P
    have pair:=allF.trans cap
    have two : ears D=2:=by unfold ears;rw [pair,Finset.card_pair fg]
    exact ⟨by omega,Or.inr ⟨i,P,allF,f,g,fg,pair,form⟩⟩
  · have span:=no_triple_span D hb hn hU existsChord
    refine ⟨Classification.OriginalEarPrice.eighteen_at_most_three D root hn hb span hU,Or.inl ⟨span,?_,fun ne a b=>disjoint_ears D ne a b⟩⟩
    intro f hf
    obtain ⟨i,k,t,W⟩:=window D hb hn hU ((pure_iff D f).mpr hf)
    have lo:=W.lower;have up:=W.upper
    rcases (show k=2 ∨ k=3 by omega) with rfl|rfl
    · obtain ⟨tl,th⟩:=W.inside
      have et : t=1:=by omega
      exact ⟨i,by simpa only [ShortEar,et] using W.labels⟩
    · exact (existsChord ⟨i,edge D hb W⟩).elim

theorem at_most_three (root : InteriorVertex D.center) (hn : D.m≤30) (hb : D.B=18) (hU : D.rho<upperRadius) :
    ears D≤3 := (physical D root hn hb hU).1

end
end DiskCovering.N30.Lower.B18.OriginalEars
