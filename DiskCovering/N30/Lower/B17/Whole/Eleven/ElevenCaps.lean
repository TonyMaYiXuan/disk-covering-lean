module

public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenMesh
public import DiskCovering.N30.Lower.B18.Caps.Quad.Exit
meta import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenMesh
meta import DiskCovering.N30.Lower.B18.Caps.Quad.Exit

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCaps
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.ShortSeparator
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B15.PositiveCells.ShellFan (width shellAt)
open scoped BigOperators Fin.NatCast

def privateSites (G : Graph) : Prop :=
  let starts:=B18.Caps.B18Actual.CapCombinatorics.doubleStarts (live G)
  starts.card=quadCount G.chords ∧ ∀i∈starts,
    G.inner (.inl (i+1))+G.inner (.inl (i+2))=5 ∧ G.adj (.inl (i+1)) (.inl (i+2))=true

instance (G : Graph) : Decidable (privateSites G) := by unfold privateSites; infer_instance

private theorem every : ∀(m:Fin 1038) (i:Rim) (b s:Bool), privateSites (ElevenCatalog.Placement.mk m i b s).draw := by
  native_decide

theorem placed_private (G : Graph) (p : Placement) (h : Placed G p) : privateSites G :=
  h.1 ▸ every p.model p.start p.back p.swap

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (deepSites M.diagram.center).card=2)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
local notation "G" => g M P hk two

include hm hb whole in
theorem live_labels : live G = B18.Planar.B18Actual.ActiveCycle.labels M P hk (deep M two 0) (deep M two 1) := by
  ext i
  have ns : shell M P hk i∉deepSites M.diagram.center :=
    fun h=>(Finset.mem_sdiff.mp h).2 (shell_mem M P hk i)
  have ph:=physical_edges M P hk two hm hb whole
  have a:=ph (.inr 0) (.inl i)
  have b:=ph (.inr 1) (.inl i)
  change (i∈((g M P hk two).left)∪((g M P hk two).right)) ↔ _
  unfold B18.Planar.B18Actual.ActiveCycle.labels
  rw [Finset.mem_filter]
  simp only [B18.K10.B18Actual.TenDss.active,Finset.mem_univ,true_and,Finset.mem_sdiff,Finset.mem_union,mem_neighbors]
  change (i∈((g M P hk two).left) ∨ i∈((g M P hk two).right)) ↔
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent M.diagram.center (deep M two 0) (shell M P hk i) ∨
     DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent M.diagram.center (deep M two 1) (shell M P hk i)) ∧ shell M P hk i∉deepSites M.diagram.center
  simpa [ElevenGraph.Graph.adj,ElevenGraph.Graph.mask,ns] using
    (show (((g M P hk two).adj) (.inr 0) (.inl i)=true ∨ ((g M P hk two).adj) (.inr 1) (.inl i)=true) ↔
      (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent M.diagram.center (deep M two 0) (shell M P hk i) ∨
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent M.diagram.center (deep M two 1) (shell M P hk i)) from or_congr a b)

private theorem width_le (few : ears D≤1) (s : Fin P.size) :
    width M P whole s≤B18.Planar.B18Actual.RunGeometry.steps M P whole s:=by
  by_cases zero:ears D=0
  · exact (DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord.zero_steps M P whole zero s).symm.le
  have one:ears D=1:=by omega
  obtain ⟨q,eq⟩:=Finset.card_eq_one.mp ((B18.Planar.B18Actual.RunGeometry.ear_count M P whole few).trans one)
  rw [DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord.one_width M P whole eq];omega

include hm hb in
theorem span_two (p : Placement) (place : Placed G p) (few : ears D≤1) (i : Rim)
    (hit : i ∈ B18.Caps.B18Actual.CapCombinatorics.doubleStarts (live G)) :
    2≤B18.Caps.Quad.B18Actual.QuadCut.span M P whole i:=by
  have ⟨counts,joined⟩:=(placed_private G p place).2 i hit
  let H:=DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.physical M P hk two hm hb whole
  have original:=H.edges (.inl (i+1)) (.inl (i+2))
  have edge:=original.mp joined
  have low (j : Rim) : 4≤(neighbors M.diagram.center (shell M P hk j)).card :=
    interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points _
      (mem_interiorSites.mp (owned M P hk two (.inl j)))
  have h1:=shell_degree M P hk two hm hb whole H (i+1)
  have h2:=shell_degree M P hk two hm hb whole H (i+2)
  have l1:=low (i+1); have l2:=low (i+2)
  have idx (j : ℕ) : shellAt M P j=((j:Rim).cast hk.symm) := by
    apply Fin.ext; simp [shellAt,hk,Fin.val_natCast]
  by_contra! short
  change B18.Planar.B18Actual.RunGeometry.steps M P whole (shellAt M P (i.val+1))+
    B18.Planar.B18Actual.RunGeometry.steps M P whole (shellAt M P (i.val+2))<2 at short
  rw [idx,idx] at short
  push_cast at short
  have w1:=width_le M P whole few ((i+1).cast hk.symm)
  have w2:=width_le M P whole few ((i+2).cast hk.symm)
  apply Classification.Quadrilateral.no_adjacent_four M (owned M P hk two (.inl (i+1))) (owned M P hk two (.inl (i+2)))
    (by show (neighbors M.diagram.center (shell M P hk (i+1))).card=4;omega)
    (by show (neighbors M.diagram.center (shell M P hk (i+2))).card=4;omega)
  exact edge

include hm hb whole in
/-- Every physically installed eleven-shell graph belongs to the first 664 original models. -/
theorem model_bound (p : Placement) (place : Placed G p) (few : ears D≤1) : p.model.val<664 := by
  apply place.2.mpr
  by_contra! many
  let x:=deep M two 0; let y:=deep M two 1
  have ne:x≠y:=(deep M two).injective.ne (by decide : (0:Deep)≠1)
  have pair:deepSites M.diagram.center={x,y}:=by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset (low_mem M two 0)
      (Finset.singleton_subset_iff.mpr (low_mem M two 1)))
    rw [two,Finset.card_pair ne]
  have edge:=DeepGeometry.DeepGraph.two_adjacent M (DeepGeometry.DeepGraph.connected M hm.le hb) ne pair
  have size:=(placed_private G p place).1
  obtain ⟨a,ha,b,bmem,ab⟩:=Finset.one_lt_card.mp (size.symm ▸ many)
  have labels:=live_labels M P hk two hm hb whole
  exact B18.Caps.Quad.B18Actual.QuadExit.two_caps M P hk whole (Or.inr rfl) hm (Or.inl hb)
    (Classification.ShortCaps.mixed_span_seventeen D hb hm.le (M.diagram.rho_lt.trans radius_lt_upperRadius))
    pair edge (labels ▸ ha) (labels ▸ bmem) ab (fun _=>⟨span_two M P hk two hm hb whole p place few a ha,
      span_two M P hk two hm hb whole p place few b bmem⟩)

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCaps
