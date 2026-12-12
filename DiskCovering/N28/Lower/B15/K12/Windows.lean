module

public import DiskCovering.N28.Lower.B15.K12.Windows.Checker
meta import DiskCovering.N28.Lower.B15.K12.Windows.Checker
meta import DiskCovering.N28.Lower.Classification.OrientedPatch
import DiskCovering.N28.Lower.B15.K12.Windows.Degenerate
meta import DiskCovering.N28.Lower.B15.K12.Windows.Degenerate
import DiskCovering.N28.Lower.B15.K12.Windows.VertexTwo
meta import DiskCovering.N28.Lower.B15.K12.Windows.VertexTwo
import DiskCovering.N28.Lower.B15.K12.Windows.VerticesThreeToFive
meta import DiskCovering.N28.Lower.B15.K12.Windows.VerticesThreeToFive
import DiskCovering.N28.Lower.B15.K12.Windows.VerticesEightAndNine
meta import DiskCovering.N28.Lower.B15.K12.Windows.VerticesEightAndNine
import DiskCovering.N28.Lower.B15.K12.Windows.VertexTen
meta import DiskCovering.N28.Lower.B15.K12.Windows.VertexTen
import DiskCovering.N28.Lower.B15.K12.Windows.VertexEleven
meta import DiskCovering.N28.Lower.B15.K12.Windows.VertexEleven
import DiskCovering.N28.Lower.B15.K12.Windows.DeepVertex
meta import DiskCovering.N28.Lower.B15.K12.Windows.DeepVertex

@[expose] public section

namespace DiskCovering.N28.Lower.B15.K12.TwelveWindows
open Windows.TwelveWindows (Good checkRows_sound run)
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Classification.AnnularReading
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open B16.LowDegree.UnmarkedRing Classification.OneDeepPatch
open B16.LowDegree.PortBalance
open Geometry.FiniteComplex.FiniteBoundaryIntegral
open Classification.OrientedPatch (corners edges)
open scoped BigOperators

open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt cycle)

private theorem represents_filter (s : Space Windows.TwelveWindows.Tile Windows.TwelveWindows.Tile) {X : Finset Windows.TwelveWindows.Tile}
    (R : s.Represents X) (keep : Windows.TwelveWindows.Tile → Bool) (h : ∀ f ∈ X, keep f = true) :
    ({ s with faces := s.faces.filter keep } : Space Windows.TwelveWindows.Tile Windows.TwelveWindows.Tile).Represents X :=
  ⟨fun f hf => List.mem_filter.mpr ⟨R.listed f hf, h f hf⟩, R.allowed, R.limit, R.exact_count⟩

private theorem certificates (a : Windows.TwelveWindows.Node) : run a = true := by
  fin_cases a
  · exact checkRows_sound _ Windows.TwelveWindows.Degenerate.checked _ (by decide +kernel)
  · exact checkRows_sound _ Windows.TwelveWindows.Degenerate.checked _ (by decide +kernel)
  · exact checkRows_sound _ Windows.TwelveWindows.VertexTwo.checked _ (by decide +kernel)
  · exact checkRows_sound _ Windows.TwelveWindows.VerticesThreeToFive.checked _ (by decide +kernel)
  · exact checkRows_sound _ Windows.TwelveWindows.VerticesThreeToFive.checked _ (by decide +kernel)
  · exact checkRows_sound _ Windows.TwelveWindows.VerticesThreeToFive.checked _ (by decide +kernel)
  · exact checkRows_sound _ Windows.TwelveWindows.Degenerate.checked _ (by decide +kernel)
  · exact checkRows_sound _ Windows.TwelveWindows.Degenerate.checked _ (by decide +kernel)
  · exact checkRows_sound _ Windows.TwelveWindows.VerticesEightAndNine.checked _ (by decide +kernel)
  · exact checkRows_sound _ Windows.TwelveWindows.VerticesEightAndNine.checked _ (by decide +kernel)
  · exact checkRows_sound _ Windows.TwelveWindows.VertexTen.checked _ (by decide +kernel)
  · exact checkRows_sound _ Windows.TwelveWindows.VertexEleven.checked _ (by decide +kernel)
  · exact checkRows_sound _ Windows.TwelveWindows.DeepVertex.checked _ (by decide +kernel)

open scoped Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem uniqueDeep (h15 : C.count=15) (h12 : A.rim.size=12) (Q : originalBlock A.root=interiorSites d) :
    deepSites d={A.root.val} := by
  have parts:=shell_card_add_deep_card d
  have count:=boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h15] at count
  have shell:=A.rim.size_eq_shell_card
  have eq : originalBlock A.root ∩ shellSites d = shellSites d :=
    Finset.inter_eq_right.mpr (Q.symm ▸ Finset.filter_subset _ _)
  rw [eq] at shell
  have one : (deepSites d).card=1 := by omega
  obtain ⟨z,hz⟩:=Finset.card_eq_one.mp one
  have root : A.root.val∈deepSites d:=Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩
  have eq : A.root.val=z:=by simpa only [hz,Finset.mem_singleton] using root
  simpa only [eq] using hz

theorem actual (h15 : C.count=15) (h12 : A.rim.size=12) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (Q : originalBlock A.root=interiorSites d) (free : DiskCovering.N28.Lower.B15.OwnerChords.Free C h15) (hp : PrivateWitnesses d σ)
    {rev : Bool} (S : Reading 12 A.rim.size rev) (D : deepSites d={A.root.val}) : Good (chart S D).patch := by
  let T:=chart S D
  let X:=T.patch
  let base:=Classification.OneDeepPatch.space 12
  have R : base.Represents X := Classification.OneDeepPatch.represents S D h12 hu hn
  have ring : Classification.OneDeepPatch.ringEdge ({0,1}:Windows.TwelveWindows.Tile)=true:=by decide
  have present : ({0,1}:Windows.TwelveWindows.Tile)∈base.edges:=by native_decide
  have number : (base.atEdge X {0,1}).card=1:=by simpa [base,Classification.OneDeepPatch.space,ring] using R.exact_count _ present (Or.inl ring)
  obtain ⟨f,only⟩:=Finset.card_eq_one.mp number
  have one : f∈base.atEdge X {0,1}:=only.symm ▸ Finset.mem_singleton_self _
  obtain ⟨inside,hit⟩:=Finset.mem_filter.mp one
  have ab : ({0,1}:Windows.TwelveWindows.Tile)⊆f:=of_decide_eq_true hit
  have size : f.card=3:=(Finset.mem_powersetCard.mp (Finset.mem_filter.mp inside).1).2
  obtain ⟨a,fa,apart⟩:=Finset.exists_mem_notMem_of_card_lt_card (s:={0,1}) (t:=f) (by simp [size] : ({0,1}:Windows.TwelveWindows.Tile).card<f.card)
  have equal : ({0,1,a}:Windows.TwelveWindows.Tile)=f:=by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨ab (by simp),Finset.insert_subset_iff.mpr ⟨ab (by simp),by simpa using fa⟩⟩
    · have a0 : a≠0 ∧ a≠1 := by simpa using apart
      simp [size,Ne.symm a0.1,Ne.symm a0.2]
  have keep (g : Windows.TwelveWindows.Tile) (hg : g ∈ X) : ¬((0 : Windows.TwelveWindows.Node) ∈ g ∧ (1 : Windows.TwelveWindows.Node) ∈ g) ∨ g = {0, 1, a} := by
    by_cases edge : (0 : Windows.TwelveWindows.Node) ∈ g ∧ (1 : Windows.TwelveWindows.Node) ∈ g
    · right
      have pair : ({0,1} : Windows.TwelveWindows.Tile) ⊆ g :=
        Finset.insert_subset_iff.mpr ⟨edge.1, Finset.singleton_subset_iff.mpr edge.2⟩
      have mem : g ∈ base.atEdge X {0,1} := Finset.mem_filter.mpr ⟨hg,decide_eq_true pair⟩
      exact (Finset.mem_singleton.mp (only ▸ mem)).trans equal.symm
    · exact Or.inl edge
  have restricted : (Windows.TwelveWindows.space a).Represents X :=
    represents_filter base R (fun f => decide (¬(0 ∈ f ∧ 1 ∈ f) ∨ f = ({0,1,a} : Windows.TwelveWindows.Tile)))
      (fun f hf => decide_eq_true (keep f hf))
  have card:=boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h15,←Q] at card
  have count:=A.faces
  have sizeX:=Classification.OneDeepPatch.count S D 12 (by omega)
  let finish (Y : Finset Windows.TwelveWindows.Tile) :=
    !((Windows.TwelveWindows.space a).closed Y) || !(decide (5 ≤ Classification.OneDeepPatch.internal Y 12 ∧ Classification.OneDeepPatch.internal Y 12 ≤ 7)) ||
      decide (Good Y)
  have answer : finish X = true := by
    apply Classification.OneDeepPatch.Fast.sound (Windows.TwelveWindows.space a) restricted
    change Classification.OneDeepPatch.Fast.run (Windows.TwelveWindows.space a) (Classification.OneDeepPatch.Fast.build (Windows.TwelveWindows.space a)) finish (chart S D).patch.card ∅
      ⟨(Classification.OneDeepPatch.Fast.build (Windows.TwelveWindows.space a)).waiting, (Classification.OneDeepPatch.Fast.build (Windows.TwelveWindows.space a)).free⟩ = true
    rw [sizeX]
    exact certificates a
  have deg:=DiskCovering.N28.Lower.B15.DeepPrice.degree A h15 h12 hu hn Q free hp
  have dg : 5≤Classification.OneDeepPatch.internal X 12 ∧ Classification.OneDeepPatch.internal X 12≤7 :=by
    rw [show Classification.OneDeepPatch.internal X 12=(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d A.root.val).card from Classification.OneDeepPatch.original_degree S D]
    rcases deg with ha|hb|hc <;> omega
  unfold finish at answer
  rw [(Windows.TwelveWindows.space a).closed_of_represents restricted, decide_eq_true dg, Bool.not_true, Bool.false_or,
    Bool.false_or] at answer
  exact of_decide_eq_true answer

end
end DiskCovering.N28.Lower.B15.K12.TwelveWindows
