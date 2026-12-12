module

public import DiskCovering.N30.Lower.B18.Planar.Mesh.Raw
meta import DiskCovering.N30.Lower.B18.Planar.Mesh.Raw

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Planar.B18Actual.ZeroShell
open K10.B18Actual.TenOuter DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical

def select (F : Finset (Finset Site)) (s : Fin 10) := F.filter (fun t=>shell s∈t)

private theorem arithmetic : ∀s : Fin 10,s+1≠s ∧ s+1≠s-1 ∧ s-1+1=s := by native_decide

theorem rim_mem (W : Word) (s i : Fin 10) :
    shell s∈rimRow W i ↔ s=i ∨ s=i+1 := by simp [rimRow,shell,own]

theorem entry (W : Word) (s i : Fin 10) (j : Fin (W.width i)) {t : Finset Site}
    (member : t∈entryRows W i j) (near : shell s∈t) : s=i := by
  unfold entryRows at member
  split at member
  next=>
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl
    · simp [shell,earRow,own] at near
    · simpa [shell,skippedRow,own] using near
  next=>
    obtain rfl:=Finset.mem_singleton.mp member
    simpa [shell,singleRow,own] using near

theorem two_rims (W : Word) (s : Fin 10) (unused : W.width s=0) :
    select (Caps.B18Actual.CapAnnulus.annulus W) s={rimRow W s,rimRow W (s-1)} := by
  ext f
  constructor
  · intro mem
    obtain ⟨source,near⟩:=Finset.mem_filter.mp mem
    rcases Finset.mem_union.mp source with rim|port
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp rim
      rcases (rim_mem W s i).mp near with here|other
      · simp [here]
      · have atPrev : i=s-1:=by rw [other];abel
        simp [atPrev]
    · obtain ⟨i,_,g⟩:=Finset.mem_biUnion.mp port
      obtain ⟨j,_,t⟩:=Finset.mem_biUnion.mp g
      have equal:=entry W s i j t near
      subst i
      have hi:=j.isLt
      omega
  · intro mem
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using mem :
      f=rimRow W s ∨ f=rimRow W (s-1)) with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ s)),
        (rim_mem W _ _).mpr (Or.inl rfl)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (s-1))),
        (rim_mem W _ _).mpr (Or.inr (arithmetic s).2.2.symm)⟩

theorem apart (W : Word) (s : Fin 10) : rimRow W s≠rimRow W (s-1) := by
  intro eq
  have on:=(rim_mem W (s+1) s).mpr (Or.inr rfl)
  rw [eq] at on
  rcases (rim_mem W _ _).mp on with yes|other
  · exact (arithmetic s).2.1 yes
  · exact (arithmetic s).1 (other.trans (arithmetic s).2.2)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)
local notation "I" => K10.B18Actual.TenOuter.interpret M P hk hb x y
local notation "S" => K10.B18Actual.TenFaceMap.source M P hk whole x y
local notation "C" => Caps.B18Actual.CapBalanced.originalCenter M P hk x y
local notation "W" => originalWord M P hk whole

include whole hb in
theorem full_degree (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (s : Fin 10) : (select S s).card=(neighbors M.diagram.center (K10.B18Actual.TenCuts.site M P hk s)).card := by
  let z:=K10.B18Actual.TenCuts.site M P hk s
  have complete:=K10.B18Actual.TenRaw.original_rows M P hk whole hb x y hm pair edge
  change Finset.image (Finset.image I) S = _ at complete
  have near : (select S s).image (Finset.image I)=(B16.StarFaceGeometry.star M.diagram.center z).image Subtype.val:=by
    ext g
    constructor
    · intro h
      obtain ⟨t,on,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨src,atShell⟩:=Finset.mem_filter.mp on
      have allFaces:=Finset.mem_image_of_mem (Finset.image I) src
      obtain ⟨f,_,same⟩:=Finset.mem_image.mp (complete ▸ allFaces)
      refine Finset.mem_image.mpr ⟨f,(mem_star _ _).mpr ?_,same⟩
      rw [same]
      exact Finset.mem_image_of_mem I atShell
    · intro h
      obtain ⟨f,adj,rfl⟩:=Finset.mem_image.mp h
      have allFaces:=Finset.mem_image_of_mem Subtype.val (Finset.mem_univ f)
      obtain ⟨t,src,eq⟩:=Finset.mem_image.mp (complete.symm ▸ allFaces)
      have it:= (mem_star _ _).mp adj
      rw [←eq] at it
      obtain ⟨u,on,same⟩:=Finset.mem_image.mp it
      have fixed:=Caps.Single.B18Actual.OneCap.shell_preimage M P hk hb x y pair s u same
      exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨src,fixed ▸ on⟩,eq⟩
  have original:=congrArg Finset.card near
  rw [Finset.card_image_of_injective _ (Finset.image_injective (Mesh.B18Actual.RawMesh.inj M P hk hb x y pair edge)),
    Finset.card_image_of_injective _ Subtype.val_injective,star_card M.diagram.normalizedCover
      (mem_interiorSites.mp (Finset.mem_filter.mp (K10.B18Actual.TenCuts.site_mem M P hk s)).1)] at original
  exact original

theorem rim_not_center (w : Word) (j : Fin 10) : rimRow w j∉C := by
  intro inside
  obtain ⟨f,_,eq⟩:=Finset.mem_image.mp inside
  have owner : own («prefix» w (j.val+1))∈rimRow w j:=by simp [rimRow]
  rw [←eq] at owner
  obtain ⟨v,_,same⟩:=Finset.mem_image.mp owner
  cases same

include whole hb in
theorem degree (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (s : Fin 10) (empty : ((originalWord M P hk whole).width) s=0) :
    (select C s).card+2=(neighbors M.diagram.center (K10.B18Actual.TenCuts.site M P hk s)).card := by
  have full:=full_degree M P hk whole hb x y hm pair edge s
  have system : S=C∪Caps.B18Actual.CapAnnulus.annulus W:=by
    unfold K10.B18Actual.TenFaceMap.source K10.B18Actual.TenOuter.raw Caps.B18Actual.CapAnnulus.annulus
    exact Finset.union_assoc _ _ _
  rw [system] at full
  have pieces : select (C∪Caps.B18Actual.CapAnnulus.annulus W) s=select C s∪select (Caps.B18Actual.CapAnnulus.annulus W) s:=
    Finset.filter_union _ _ _
  rw [pieces,two_rims W s empty] at full
  have dis : Disjoint (select C s) {rimRow W s,rimRow W (s-1)}:=by
    apply Finset.disjoint_left.mpr
    intro f inC belongs
    have core:=(Finset.mem_filter.mp inC).1
    rcases (by simpa using belongs : f=rimRow W s ∨ f=rimRow W (s-1)) with rfl|rfl
    · exact rim_not_center M P hk x y W s core
    · exact rim_not_center M P hk x y W (s-1) core
  rw [Finset.card_union_of_disjoint dis,Finset.card_pair (apart W s)] at full
  exact full

include whole hb in
theorem marked (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (one : ears D=1) (s : Fin 10) (zero : steps W s=0)
    (six : (neighbors M.diagram.center (K10.B18Actual.TenCuts.site M P hk s)).card=6) : Caps.B18Actual.CapMother.marked C s := by
  obtain ⟨t,h,real⟩:=Caps.B18Actual.CapRead.original M P hk whole one
  have count:=Caps.B18Actual.CapRead.true_steps W t h real s
  have empty : ((originalWord M P hk whole).width) s=0:=by omega
  have members:=degree M P hk whole hb x y hm pair edge s empty
  change (select C s).card=4
  omega

end
end DiskCovering.N30.Lower.B18.Planar.B18Actual.ZeroShell
