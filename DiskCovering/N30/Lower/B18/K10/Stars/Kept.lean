module

public import DiskCovering.N30.Lower.B18.K10.Pairs.Chart
public import DiskCovering.N30.Lower.B18.K10.Stars.Boundary
public import DiskCovering.N30.Lower.B18.K10.Degrees.Bill

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenKeptStar
open B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.BoundaryFacePrices DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.StarFaceGeometry DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBoundary
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole
local notation "I" => interpret M T.P T.ten hb T.x T.y

/-- A retained star is either deep or a shell receiving no SOO face. -/
def retained (w : Word) : Interior→Prop
  | .inl i=>w.width i=0
  | .inr _=>True

theorem receiver_pos (f : ↥(layer D (Q D) 1)) : 0<((originalWord M T.P T.ten T.whole).width) (receiver M T f):=by
  let v:=(entries M T.P T.whole).symm f
  have h:=v.2.isLt
  change 0<B15.PositiveCells.ShellFan.width M T.P T.whole (shellIdx M T.P T.ten (receiver M T f))
  have eq : shellIdx M T.P T.ten (receiver M T f)=v.1:=by apply Fin.ext;rfl
  rw [eq];omega

theorem member (i : Interior) (keep : retained W i) {f : M.diagram.Face} (whereI:I (.inr i)∈f.val) :
    f∈Pairs.B18Actual.TenPairChart.layers M:=by
  rcases i with z|b
  · have zero : ((originalWord M T.P T.ten T.whole).width) z=0:=keep
    have xi:=center_inside M T hb (.inl z)
    have atZ:=Finset.mem_inter.mpr ⟨whereI,xi⟩
    have count:=Finset.card_pos.mpr ⟨_,atZ⟩
    have bound:=(Finset.card_le_card (Finset.inter_subset_left (s₁:=f.val) (s₂:=Q D))).trans f.card.le
    have one : (f.val∩Q D).card≠1:=by
      intro c
      have inOne:f∈layer D (Q D) 1:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,c⟩
      let g:↥(layer D (Q D) 1):=⟨f,inOne⟩
      let r:=receiver M T g
      have both : I (shell r)∈f.val∩Q D:=Finset.mem_inter.mpr ⟨receives M T hb g,center_inside M T hb (.inl r)⟩
      have eq:=Finset.card_le_one.mp c.le _ atZ _ both
      have lift : (shell z:Site)=shell r:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge eq
      have name:z=r:=Sum.inl.inj (Sum.inr.inj lift)
      have hit:=receiver_pos M T g
      change 0<((originalWord M T.P T.ten T.whole).width) r at hit
      rw [←name,zero] at hit
      omega
    rcases (show (f.val∩Q D).card=3 ∨ (f.val∩Q D).card=2 by omega) with k|k
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩)
  · have deep:I (.inr (.inr b))∈deepSites M.diagram.center:=by cases b <;> rw [T.pair] <;> simp [interpret,Bare.B18Actual.BareGrammar.label]
    exact Finset.mem_union_left _ (Classification.B17Profile.SeventeenProfile.at_deep D deep whereI)

theorem physical (i : Interior) (keep : retained W i) :
    (∑f∈Pairs.B18Actual.TenPairChart.layers M,(if I (.inr i)∈f.val then angleAt (I (.inr i)) f else 0))=2*Real.pi:=by
  have eq (f : M.diagram.Face) :
      (if I (.inr i)∈f.val then angleAt (I (.inr i)) f else 0)=angleAt (I (.inr i)) f:=by
    by_cases h:I (.inr i)∈f.val <;> simp [angleAt,h]
  simp only [eq]
  apply all_angles M.diagram.normalizedCover (mem_interiorSites.mp (center_inside M T hb i))
  intro f hf
  exact member M T hb i keep ((mem_star _ _).mp hf)

end
end DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenKeptStar
