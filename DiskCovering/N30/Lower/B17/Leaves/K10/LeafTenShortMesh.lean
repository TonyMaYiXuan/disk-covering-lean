module

public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenRecovered

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenShortMesh
open K9.LeafNineWords K9.LeafNineTariff K9.LeafNineMount K9.LeafNineBand K9.LeafNineWalk DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchMesh
open DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskNames DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDiskRows DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPlacement DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenRestoredData DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPatchSets DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenDeepNames K9.LeafNineCoreChart
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.EighteenFan.Dominant.Triangle DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} {A : Leaf M p x} (Q : Installation M P A)
variable (Z : Deeps M)

def signed (site : ℕ→Fin M.diagram.m) (r : Bool) (t : Triangle) : Prop :=
  if r then paid M (site t.2.1) (site t.1) (site t.2.2) else paid M (site t.1) (site t.2.1) (site t.2.2)

theorem toFace {site : ℕ→Fin M.diagram.m} {r : Bool} {t : Triangle} (h : signed (M:=M) site r t) :
    Nonempty (RealFace M site r t):=by
  cases r
  · obtain ⟨F⟩:=h; exact ⟨⟨F.face,F.labels,F.oriented⟩⟩
  · obtain ⟨F⟩:=h
    exact ⟨⟨F.face,by rw [F.labels];ext v;simp [or_left_comm],F.oriented⟩⟩

theorem mesh (disk : DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenFill.Disk (active Q Z)) (charged : K9.LeafNinePatterns.taxed Q.pattern=true) :
    ∃(j : Fin 17) (F : Faces) (Z' : Deeps M),
      let s:=DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords.restored (tail j) F (markSlots Q.picks)
      s∈DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenSources.permitted j.val ∧
      ∀t∈s.faces,Nonempty (RealFace M (number Q Z') Q.back t):=by
  obtain ⟨j,marks,fit,outerRows⟩:=DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenRestoredData.restored Q charged
  obtain ⟨F,present,Z',core⟩:=DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenRecovered.selected Q Z disk
  refine ⟨j,F,Z',DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenSources.contains present marks fit,?_⟩
  intro t inS
  rcases List.mem_append.mp inS with center|edge
  · obtain ⟨u,inside,rfl⟩:=List.mem_map.mp center
    exact core u inside
  · apply toFace
    have bound:=outer_bounded j marks t edge
    have a:=short_outer Q Z' (bound t.1 (by simp [slots])).2
    have b:=short_outer Q Z' (bound t.2.1 (by simp [slots])).2
    have d:=short_outer Q Z' (bound t.2.2 (by simp [slots])).2
    obtain ⟨v,vm,eq⟩:=outerRows t edge
    have trueRow:=DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenNumbering.all_raw_faces M P Q.roles Q.i A.boundary Q.band v vm
    let raw:=image (exteriorName Q.k Q.back) Q.back t
    have original : paid M (Q.rawToSite raw.1) (Q.rawToSite raw.2.1) (Q.rawToSite raw.2.2):=by
      rcases eq with e|e|e
      · change raw=v at e;rw [e];exact trueRow
      · change raw=DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenMirror.turn v at e;rw [e];exact rotate M trueRow
      · change raw=DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenMirror.turn (DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenMirror.turn v) at e;rw [e];exact rotate M (rotate M trueRow)
    unfold signed
    rw [a,b,d]
    cases e:Q.back <;> simpa only [raw,image,e,Bool.false_eq_true,ite_false,ite_true,outer] using original

end
end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenShortMesh
