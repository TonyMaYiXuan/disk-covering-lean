module

public import DiskCovering.N25.Lower.Classification.CentralCountAlternatives
public import DiskCovering.N25.Lower.Classification.BoundaryArcBounds

public import DiskCovering.N25.Lower.B15.DoubleFan.BalancedSupport
public import DiskCovering.N25.Lower.B15.DoubleFan.Central
public import DiskCovering.N25.Lower.B15.K8.One.Completion
public import DiskCovering.N25.Lower.B15.K8.Annulus.Placement
public import DiskCovering.N25.Lower.B15.ShellChord.Complete
public import DiskCovering.N25.Lower.B15.TwoEars.Actual
public import DiskCovering.N25.Lower.B15.NonWheel.Final.Catalog
public import DiskCovering.N25.Lower.B15.K9.Core.Actual
public import DiskCovering.N25.Lower.B15.K9.Exterior.Routes
public import DiskCovering.N25.Lower.Classification.EightOneCoreActual

@[expose] public section

namespace DiskCovering.N25.Classification.B15Exclusion

open UnitDiskVoronoi CentralBarrier TwoLayerBoundaryCount

/-- The actual one-deep central patch uses its original rim order. Both
eight-shell budget alternatives retain the very same cached core theorem. -/
def OneDeepSource {ρ : ℝ} (C : Prepared25 ρ) : Prop :=
  (∃ p : EightOneCoreActual.Parameters C,
    B16CoreModel.CatalogHit B16CoreData.actual
      (EightOneCoreActual.actualFaces C C.centralBoundary p)) ∨
  (∃ p : B15.NineCore.Actual.Parameters C,
    let m := B15.NineCore.Actual.chords C C.centralBoundary p
    let n := B15.NineCore.Actual.neighbors C C.centralBoundary p
    m ⊆ B15.NineCore.chordPool ∧ n ⊆ Finset.range 9 ∧ 4 ≤ n.card ∧
      m.card + n.card = 9 ∧ B15.NineCore.ShellDegree m ∧ B15.NineCore.GraphIncidences m n ∧
      B15.NineCore.Actual.actualFaces C C.centralBoundary p = B15.NineCore.cliqueFaces m n ∧
      ∃ (k : Fin 97) (a b : B15.NineCore.Frame),
        m.image (B15.NineCore.Frame.edge a) = (B15.NineCore.graph k).1.image (B15.NineCore.Frame.edge b) ∧
        n.image (B15.NineCore.Frame.turn a) = (B15.NineCore.graph k).2.image (B15.NineCore.Frame.turn b))

theorem source_or_two_deep {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 15) :
    OneDeepSource C ∨ ((deepSites C.center).card = 2 ∧ C.centralShell.card = 8 ∧
      C.centralBlock = interiorSites C.center ∧ C.m = 25) := by
  have eight (hs : C.centralShell.card = 8) (hd : (deepSites C.center).card = 1) :
      OneDeepSource C := by
    let p := EightOneCoreActual.parameters C hB hs hd
    exact Or.inl ⟨p,EightOneCoreActual.actual_core C C.centralBoundary p⟩
  rcases C.b15_count_alternatives hB with h | h | h | h
  · exact Or.inl (eight h.1 h.2.1)
  · exact Or.inl (eight h.1 h.2.1)
  · exact Or.inr ⟨h.2.1,h.1,C.central_eq_interior_of_outside_card_zero h.2.2.1,h.2.2.2⟩
  · let p := B15.NineCore.Actual.parameters C (by omega) h.1 h.2.1
    exact Or.inl (Or.inr ⟨p,B15.NineCore.Actual.chords_subset C C.centralBoundary p,
      B15.NineCore.Actual.neighbors_subset C C.centralBoundary p,
      B15.NineCore.Actual.neighbors_card_lower C C.centralBoundary p,
      B15.NineCore.Actual.chord_neighbor_count C C.centralBoundary p,
      B15.NineCore.Actual.actual_shell_degree C C.centralBoundary p,
      B15.NineCore.Actual.actual_graph_incidences C C.centralBoundary p,
      B15.NineCore.Actual.actualFaces_eq_cliques C C.centralBoundary p,
      B15.NineCore.Actual.actual_catalog C C.centralBoundary p⟩)

/-- A nine-shell chart is attached by its nine actual exterior supports and,
if required, by intersection with the true central triangle table. -/
def NineRoute {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15) : Prop :=
  ∃ (p : B15.NineCore.Actual.Parameters C) (r : B15.NineExterior.Route)
    (m : BoundaryPhase.CyclicMap 15),
    (∀ j, m.index (B15.NineExterior.fanEnd r.word j).val =
      (B15.NineExterior.PhysicalWord.supporter C C.centralBoundary p hB j).val) ∧
    (r ∈ B15.NineExterior.routes ∨ B15.NineExterior.CoreHit r ∧
      r.fitsCore (B15.NineCore.Actual.actualFaces C C.centralBoundary p) = true)

theorem excludeNineRoute {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=15}
    (source : NineRoute C hB) : False := by
  obtain ⟨p,r,m,support,branch⟩ := source
  rcases branch with h | ⟨h,fits⟩
  · exact B15.NineExterior.exterior_supports_impossible C C.centralBoundary p hB h m support
  · exact B15.NineExterior.central_supports_impossible C C.centralBoundary p hB h m support fits

/-- Test the numeric route on the original nine-shell fan and central faces. -/
def NineLookup {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15) : Prop :=
  ∃ (p : B15.NineCore.Actual.Parameters C) (shells : BoundaryPhase.CyclicMap 9) (rev : Bool),
    B15.NineExterior.lookup (B15.NineExterior.Relabel.word C C.centralBoundary p hB shells rev)
      ((B15.NineCore.Actual.actualFaces C C.centralBoundary p).image
        (B15.NineExterior.Relabel.pullFace shells))=true

theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 15) : False := by
  classical
  by_cases unmarked : ∃ (hd : (deepSites C.center).card=2) (_ : ¬B15.DoubleFan.Central.Chord C hB hd)
      (m : BoundaryPhase.CyclicMap 15) (b : Fin 8),
      B15.DoubleFan.Balanced.EndOwners C hB hd m b ∧ Annulus.SingleSteps C
  · obtain ⟨hd,hn,m,b,ends,simple⟩ := unmarked
    exact B15.DoubleFan.Balanced.unmarked_impossible C hB hd hn m b ends simple
  by_cases ring : ∃ (hd : (deepSites C.center).card=2) (_ : ¬ B15.DoubleFan.Central.Chord C hB hd)
      (m : BoundaryPhase.CyclicMap 15) (b : Fin 8), B15.DoubleFan.Balanced.FanNeighbors C hB hd m b
  · obtain ⟨hd,hn,m,b,hs⟩ := ring
    exact B15.DoubleFan.Balanced.neighbors_impossible C hB hd hn m b hs
  by_cases eight : B15.EightAnnulus.Physical C hB
  · exact B15.EightAnnulus.physical_impossible eight
  by_cases look : NineLookup C hB
  · obtain ⟨p,shells,rev,hit⟩ := look
    exact B15.NineExterior.impossible_of_lookup C C.centralBoundary p hB shells rev hit
  by_cases nine : NineRoute C hB
  · exact excludeNineRoute nine
  by_cases ext : ∃ (r : B15.NineExterior.Route) (_ : r ∈ B15.NineExterior.routes),
      Nonempty (B15.NineExterior.SparseOriginal C r.word)
  · obtain ⟨r,hr,⟨t⟩⟩ := ext
    exact B15.NineExterior.impossible_on_word hr t
  by_cases faceSource : B15.NineExterior.OriginalOccurs C hB
  · exact B15.NineExterior.original_impossible faceSource
  by_cases doubleFan : B15.DoubleFan.OriginalOccurs C hB
  · obtain ⟨m,k,sites,faces,hrows⟩ := doubleFan
    exact (B15.DoubleFan.fromOriginal C hB m k sites faces hrows).impossible
  have remaining : B15.NineCore.Actual.Parameters C := by
    rcases source_or_two_deep C hB with (⟨p,_⟩ | ⟨p,_⟩) | ⟨hd,_,_,_⟩
    · exact (B15.EightOne.impossible C hB p).elim
    · exact p
    · exact (B15.EightAnnulus.Placement.chordless_impossible C hB hd
        (B15.DoubleFan.Central.no_chord C hB hd)).elim
  obtain ⟨s⟩ := B15.NonWheel.source C C.centralBoundary remaining hB
  exact B15.NonWheel.Final.original s

end DiskCovering.N25.Classification.B15Exclusion
