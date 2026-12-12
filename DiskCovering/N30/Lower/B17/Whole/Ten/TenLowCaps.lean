module

public import DiskCovering.N30.Lower.B17.Whole.Ten.TenQuadSource
public import DiskCovering.N30.Lower.B17.Rings.RingMesh

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Ten.TenLowCaps
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph DiskCovering.N30.Lower.B17.Whole.Ten.TenQuadSource DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B15.PositiveCells.ShellFan B18.Planar.B18Actual
open scoped Classical Fin.NatCast
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (three : (deepSites M.diagram.center).card=3)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
local notation "G" => raw M P hk three
local notation "S" => shell M P hk

include hm hb whole in
theorem span_two (few : ears D≤1) (i : Rim) (hit : long i∈((raw M P hk three).chords)) :
    2≤B18.Caps.Quad.B18Actual.QuadCut.span M P whole i:=by
  have counts:=private_degree M P hk three hm hb whole i hit
  have A:=geometry M P hk three hm hb whole
  have h1:=A.2.1 (i+1);have h2:=A.2.1 (i+2)
  have low (j : Rim) : 4≤(neighbors M.diagram.center (S j)).card:=
    interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points _
      (mem_interiorSites.mp (owned M P hk three (.inl j)))
  have lo1:=low (i+1);have lo2:=low (i+2)
  have widthLe (s : Fin P.size) : width M P whole s≤B18.Planar.B18Actual.RunGeometry.steps M P whole s:=by
    by_cases zero:ears D=0
    · exact (Rings.RingMesh.zero_steps M P whole zero s).symm.le
    have one:ears D=1:=by omega
    obtain ⟨q,eq⟩:=Finset.card_eq_one.mp ((B18.Planar.B18Actual.RunGeometry.ear_count M P whole few).trans one)
    rw [Rings.RingMesh.one_width M P whole eq];omega
  have idx (j : ℕ) : shellAt M P j=((j:Rim).cast hk.symm):=by apply Fin.ext;simp [shellAt,hk,Fin.val_natCast]
  by_contra! short
  change B18.Planar.B18Actual.RunGeometry.steps M P whole (shellAt M P (i.val+1))+
    B18.Planar.B18Actual.RunGeometry.steps M P whole (shellAt M P (i.val+2))<2 at short
  rw [idx,idx] at short
  push_cast at short
  have w1:=widthLe ((i+1).cast hk.symm);have w2:=widthLe ((i+2).cast hk.symm)
  apply Classification.Quadrilateral.no_adjacent_four M (owned M P hk three (.inl (i+1))) (owned M P hk three (.inl (i+2)))
    (by show (neighbors M.diagram.center (S (i+1))).card=4;omega) (by show (neighbors M.diagram.center (S (i+2))).card=4;omega)
  apply (physical_edges M P hk three hm hb whole _ _).mp
  have same : ∀i : Rim,ring (i+1) (i+2)=true:=by decide +kernel
  simp only [TenGraph.Graph.adj,rimEdge,same,Bool.true_or]

include hm hb whole in
/-- The whole original ten-shell, three-deep low-degree family has at most
one quadrilateral cap, in either orientation and for every original ear. -/
theorem at_most_one (few : ears D≤1) :
    (Finset.univ.filter fun i : Rim=>long i∈((raw M P hk three).chords)).card≤1:=by
  by_contra! many
  obtain ⟨p,hp,q,hq,ne⟩:=Finset.one_lt_card.mp many
  have pTrue:=(Finset.mem_filter.mp hp).2
  have qTrue:=(Finset.mem_filter.mp hq).2
  obtain ⟨⟨C⟩,a⟩:=cap M P hk three hm hb whole p pTrue
  obtain ⟨⟨K⟩,b⟩:=cap M P hk three hm hb whole q qTrue
  exact B18.Caps.Quad.B18Actual.QuadExit.of_real_caps M P hk whole (Or.inl rfl) hm (Or.inl hb)
    (Classification.ShortCaps.mixed_span_seventeen D hb hm.le (M.diagram.rho_lt.trans radius_lt_upperRadius))
    (active G) a b ne C K (fun _=>⟨span_two M P hk three hm hb whole few p pTrue,
    span_two M P hk three hm hb whole few q qTrue⟩)

end
end DiskCovering.N30.Lower.B17.Whole.Ten.TenLowCaps
