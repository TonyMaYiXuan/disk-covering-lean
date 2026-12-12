module

public import DiskCovering.N30.Lower.B17.Whole.Ten.TenLowCaps
public import DiskCovering.N30.Lower.B17.DeepGeometry.DeepPairCeiling
meta import DiskCovering.N30.Lower.B17.Whole.Ten.TenLowCuts
meta import DiskCovering.N30.Lower.B17.Whole.Ten.TenLowCaps
meta import DiskCovering.N30.Lower.B17.DeepGeometry.DeepPairCeiling

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Ten.TenLowShell
open DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph DiskCovering.N30.Lower.B17.Whole.Ten.TenLowCuts
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Fin.NatCast

def short (i : Rim) : Chord := (i.val : ℕ)
abbrev long := DiskCovering.N30.Lower.B17.Whole.Ten.TenQuadSource.long

/-- An ordered crossing is a chord with one end strictly inside a short cut
and its other end strictly outside. Both orientations of the second chord enter. -/
def crosses (a b : Chord) : Bool :=
  restricted a (ends b).1 (.inl (ends b).2) || restricted a (ends b).2 (.inl (ends b).1)

def compatible (s : Chords) : Bool := s.checkAll fun a=>s.checkAll fun b=> !(crosses a b)

def shellList : Finset Chords :=
  let shortRows:=(Finset.univ : Finset Rim).image short
  let oneLong:=insert (∅ : Chords) ((Finset.univ : Finset Rim).image fun i=>{long i})
  (shortRows.powerset.biUnion fun a=>oneLong.image (fun b=>a ∪ b)).filter fun s=>compatible s=true

attribute [irreducible] shellList

private theorem split_index : ∀c : Chord,(∃i : Rim,c=short i) ∨ (∃i : Rim,c=long i) := by decide +kernel

theorem listed {c : Chords} (few : (Finset.univ.filter fun i : Rim=>long i∈c).card≤1)
    (noncrossing : compatible c=true) : c∈shellList := by
  let s:=(Finset.univ : Finset Rim).image short
  let t:=Finset.univ.filter fun i : Rim=>long i∈c
  have eq:(c ∩ s) ∪ t.image long=c := by
    ext e
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_image]
    constructor
    · rintro (⟨h,_⟩|⟨i,hi,rfl⟩)
      · exact h
      · exact (Finset.mem_filter.mp hi).2
    · intro h
      rcases split_index e with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact Or.inl ⟨h,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
      · exact Or.inr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  have mem:t.image long∈insert (∅ : Chords) ((Finset.univ : Finset Rim).image fun i=>{long i}) := by
    rcases Nat.eq_zero_or_pos t.card with h|h
    · simp [Finset.card_eq_zero.mp h]
    · obtain ⟨i,hi⟩:=Finset.card_eq_one.mp (show t.card=1 by change t.card≤1 at few;omega)
      simp only [hi,Finset.image_singleton]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  unfold shellList
  rw [Finset.mem_filter]
  refine ⟨?_,noncrossing⟩
  rw [Finset.mem_biUnion]
  exact ⟨c∩s,Finset.mem_powerset.mpr Finset.inter_subset_right,Finset.mem_image.mpr ⟨t.image long,mem,eq⟩⟩

theorem cardinal : shellList.card=753 := by native_decide

/-- Conditions on the word of three deep-site adjacencies which are known on
the physical disk before pricing its receiver word. -/
structure Incidence (g : Graph) : Prop where
  shell : g.chords∈shellList
  links : 2≤joins g.links
  degrees : ∀d : Deep,4≤g.inner (.inr d) ∧ g.inner (.inr d)≤9
  no44 : ∀d e : Deep,dd g.links d e=true → ¬(g.inner (.inr d)=4 ∧ g.inner (.inr e)=4)
  sparse : g.chords.card+lower g=16+joins g.links
  faces : ∀a b,g.adj a b=true → g.common a b=if boundary a b then 1 else 2
  privateSites : ∀c∈g.chords,∀i d,skipped c i → g.adj (.inl i) (.inr d)=false
  noClique : ∀d e f : Deep,∀i : Rim,dd g.links d e=true → dd g.links d f=true → dd g.links e f=true →
    g.adj (.inl i) (.inr d)=true → g.adj (.inl i) (.inr e)=true → g.adj (.inl i) (.inr f)=false

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (three : (deepSites M.diagram.center).card=3)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
local notation "G" => raw M P hk three

include hm hb whole in
theorem physical (few : ears D≤1) : Incidence G := by
  have geom:=geometry M P hk three hm hb whole
  have actual:=physical_edges M P hk three hm hb whole
  have sep:=@separates ρ M P hk three hm hb whole
  have endsJoined (b : Chord) (h : b∈((raw M P hk three).chords)) : ((raw M P hk three).adj) (.inl (ends b).1) (.inl (ends b).2)=true := by
    apply (actual _ _).mpr
    exact (Finset.mem_filter.mp h).2
  have comp : compatible ((raw M P hk three).chords)=true := by
    apply (Finset.checkAll_eq_true _ _).mpr
    intro c hc
    apply (Finset.checkAll_eq_true _ _).mpr
    intro b hb'
    suffices notCross : crosses c b=false by simp only [notCross,Bool.not_false]
    apply Bool.eq_false_iff.mpr
    intro hit
    have edge:=endsJoined b hb'
    rcases (Bool.or_eq_true _ _).mp hit with a|a
    · have contrary:=sep hc (ends b).1 (.inl (ends b).2) a
      simp [edge] at contrary
    · have rev: ((raw M P hk three).adj) (.inl (ends b).2) (.inl (ends b).1)=true :=
        (actual _ _).mpr (Classification.TwoDeepEdge.symmetry ((actual _ _).mp edge))
      have contrary:=sep hc (ends b).2 (.inl (ends b).1) a
      simp [rev] at contrary
  have few1:=DiskCovering.N30.Lower.B17.Whole.Ten.TenLowCaps.at_most_one M P hk three hm hb whole few
  have lst:=listed few1 comp
  refine ⟨lst,
    deep_links M P hk three hm hb whole,?_,?_,(central_equation M P whole hk three hm hb).1,
    geom.2.2,?_,?_⟩
  · intro d
    rw [geom.1]
    exact ⟨interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points _
      (mem_interiorSites.mp (owned M P hk three (.inr d))),
      DeepGeometry.DeepPairCeiling.nine M hm hb (low_mem M three d)⟩
  · intro d e link both
    exact Classification.Quadrilateral.no_adjacent_four M (owned M P hk three (.inr d)) (owned M P hk three (.inr e))
      ((geom.1 d).symm.trans both.1) ((geom.1 e).symm.trans both.2) ((actual _ _).mp link)
  · intro c hc i d inner
    exact sep hc i (.inr d) (by simp [restricted,inner])
  · intro d e f i de df ef id ie
    have back (a : Deep) (h : ((raw M P hk three).adj) (.inl i) (.inr a)=true) : ((raw M P hk three).adj) (.inr a) (.inl i)=true :=
      (actual _ _).mpr (Classification.TwoDeepEdge.symmetry ((actual _ _).mp h))
    exact forbids_four M P hk three hm hb whole (.inr d) (.inr e) (.inl i) (.inr f)
      de (back d id) df (back e ie) ef
end

end DiskCovering.N30.Lower.B17.Whole.Ten.TenLowShell
