module

public import DiskCovering.N30.Lower.B18.Fans.Chart
meta import DiskCovering.N30.Lower.B18.Fans.Chart

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Planar.Mesh.B18Actual.RawMesh
open K10.B18Actual.TenOuter DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open scoped Classical

def vertex : Site → Nat
  | .inl i=>18+i.val
  | .inr (.inl i)=>36+i.val
  | .inr (.inr false)=>46
  | .inr (.inr true)=>47

def label (s : Finset Site) := (s.image vertex).sort (·≤·)
def rows (S : Finset (Finset Site)) := (S.image label).sort (·≤·)
def zero : K10.B18Actual.TenFaceMap.Frame := ⟨0,0,false⟩

private theorem vertices : ∀s : Site,18≤vertex s ∧ vertex s<48 ∧ K10.B18Actual.TenFaceMap.decode zero (vertex s)=s := by native_decide

theorem read (s : Finset Site) : ((label s).map (K10.B18Actual.TenFaceMap.decode zero)).toFinset=s := by
  ext v
  simp only [List.mem_toFinset,List.mem_map,label,Finset.mem_sort,Finset.mem_image]
  constructor
  · rintro ⟨_,⟨t,mt,rfl⟩,eq⟩
    rw [(vertices t).2.2] at eq
    exact eq ▸ mt
  · intro h
    exact ⟨vertex v,⟨v,h,rfl⟩,(vertices v).2.2⟩

theorem distinct : Function.Injective label := by
  intro s t eq
  rw [←read s,←read t,eq]

theorem fits (S : Finset (Finset Site)) (count : S.card=40) : K10.B18Actual.TenFaceMap.fits zero (rows S) S=true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact decide_eq_true (by simp [rows,Finset.card_image_of_injective _ distinct,count])
  · apply List.all_eq_true.mpr
    intro r hit
    obtain ⟨t,mt,rfl⟩:=Finset.mem_image.mp (by simpa only [rows,Finset.mem_sort] using hit)
    apply Bool.and_eq_true_iff.mpr
    refine ⟨List.all_eq_true.mpr ?_,decide_eq_true ((read t).symm ▸ mt)⟩
    intro v hv
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp (by simpa only [label,Finset.mem_sort] using hv)
    exact decide_eq_true ⟨(vertices a).1,(vertices a).2.1⟩

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)
local notation "I" => K10.B18Actual.TenOuter.interpret M P hk hb x y

theorem inj (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y) : Function.Injective I := by
  have inn (t : Fin 10 ⊕ Bool) : I (.inr t)∈Q D:=by
    have dx : x∈deepSites M.diagram.center:=by rw [pair];simp
    have dy : y∈deepSites M.diagram.center:=by rw [pair];simp
    rcases t with s|b
    · exact (Finset.mem_filter.mp (K10.B18Actual.TenCuts.site_mem M P hk s)).1
    · cases b
      · exact (Finset.mem_sdiff.mp dx).1
      · exact (Finset.mem_sdiff.mp dy).1
  have out (t : Fin 18) : I (.inl t)∉Q D:=by
    intro mem
    exact (mem_interiorSites.mp mem) (M.diagram.boundary.owner_boundary _)
  intro a b eq
  rcases a with i|u <;> rcases b with j|v
  · exact congrArg Sum.inl ((K10.B18Actual.TenNetwork.pinOrder M P hb).injective (M.diagram.boundary.owner_injective eq))
  · exact (out i (eq.symm ▸ inn v)).elim
  · exact (out j (eq ▸ inn u)).elim
  · rcases u with i|d
    · exact (Caps.Single.B18Actual.OneCap.shell_preimage M P hk hb x y pair i _ eq.symm).symm
    · rcases v with i|e
      · exact Caps.Single.B18Actual.OneCap.shell_preimage M P hk hb x y pair i _ eq
      · cases d <;> cases e <;> first | rfl | exact (edge.1 eq).elim | exact (edge.1 eq.symm).elim

include whole hb in
theorem count (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y) :
    (K10.B18Actual.TenFaceMap.source M P hk whole x y).card=40 := by
  have physical:=K10.B18Actual.TenRaw.original_rows M P hk whole hb x y hm pair edge
  have lhs:=Finset.card_image_of_injective (K10.B18Actual.TenFaceMap.source M P hk whole x y) (Finset.image_injective (inj M P hk hb x y pair edge))
  have rhs:=Finset.card_image_of_injective (Finset.univ : Finset M.diagram.Face) Subtype.val_injective
  have total:=Classification.UnifiedKernels.OriginalNetwork.face_count D
  rw [hm,hb] at total
  change (K10.B18Actual.TenFaceMap.source M P hk whole x y).image (Finset.image I)=_ at physical
  rw [physical,rhs,Finset.card_univ] at lhs
  omega

include whole hb in
theorem table (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y) :
    Nonempty (K9.Shell.B18Actual.NineSource.Table D hb (rows (K10.B18Actual.TenFaceMap.source M P hk whole x y))) :=
  K10.B18Actual.TenFaceMap.physical M P hk whole hb x y hm pair edge zero _ (fits _ (count M P hk whole hb x y hm pair edge))

include whole hb in
/-- The actual K10 diagram, with no table or pose supplied by a caller,
satisfies every accepted adjacent-fan window and same-centre radial test. -/
theorem original (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (cuts : List Fans.Window.B18Actual.FanClosure.Hint) (f : Radial.B18Actual.RadialSite.Four) :
    Fans.Window.B18Actual.FanClosure.verify (rows (K10.B18Actual.TenFaceMap.source M P hk whole x y)) cuts f=false := by
  obtain ⟨T⟩:=table M P hk whole hb x y hm pair edge
  exact Bool.eq_false_iff.mpr (fun good=>Fans.Window.B18Actual.FanClosure.excluded T cuts f good)

end
end DiskCovering.N30.Lower.B18.Planar.Mesh.B18Actual.RawMesh
