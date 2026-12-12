module

public import DiskCovering.N30.Lower.B18.K10.Ports
public import DiskCovering.N30.Lower.B18.K10.Cuts
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenDss
open B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Z" => deepSites M.diagram.center

def dss := (layer D (Q D) 3).filter (fun f => (f.val∩Z).card=1)
def base (f : ↥(dss M)) := f.val.val \ Z
def active (x y : Fin M.diagram.m) := (neighbors M.diagram.center x ∪ neighbors M.diagram.center y) \ Z

theorem base_card (f : ↥(dss M)) : (base M f).card=2 := by
  have card := Finset.card_sdiff_add_card_inter f.val.val Z
  have one := (Finset.mem_filter.mp f.property).2
  have three := f.val.card
  change (f.val.val \ Z).card=2
  omega

theorem source (f : ↥(dss M)) :
    ∃ a∈Z, f.val.val=insert a (base M f) := by
  obtain ⟨a,eq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp f.property).2
  have hit : a∈f.val.val∩Z := by rw [eq]; simp
  obtain ⟨af,az⟩ := Finset.mem_inter.mp hit
  refine ⟨a,az,?_⟩
  ext v
  constructor
  · intro vf
    by_cases vz : v∈Z
    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (eq ▸ Finset.mem_inter.mpr ⟨vf,vz⟩)))
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨vf,vz⟩)
  · intro h
    exact (Finset.mem_insert.mp h).elim (fun e=>e.symm ▸ af) (fun b=>(Finset.mem_sdiff.mp b).1)

theorem base_shell (f : ↥(dss M)) {p : Fin M.diagram.m} (h : p∈base M f) : p∈shellSites M.diagram.center := by
  obtain ⟨inside,none⟩ := Finset.mem_sdiff.mp h
  have iq := (core_iff D f.val).mp (Finset.mem_filter.mp f.property).1 inside
  by_contra out
  exact none (Finset.mem_sdiff.mpr ⟨iq,out⟩)

/-- A DSS triangle is determined by its unordered pair of original shell vertices. If
two different deep sources shared that pair, their adjacency would give a four-clique. -/
theorem base_injective_of_edge {x y : Fin M.diagram.m} (pair : Z={x,y}) (deepEdge : VoronoiAdjacent M.diagram.center x y) :
    Function.Injective (base M) := by
  intro f g same
  obtain ⟨a,az,fa⟩ := source M f
  obtain ⟨b,bz,gb⟩ := source M g
  rw [←same] at gb
  by_cases ab : a=b
  · exact Subtype.ext (Subtype.ext (fa.trans (by simpa [ab] using gb.symm)))
  have edge : VoronoiAdjacent M.diagram.center a b := by
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at az bz
    rcases az with rfl|rfl <;> rcases bz with rfl|rfl
    · exact (ab rfl).elim
    · exact deepEdge
    · exact deepEdge.symm
    · exact (ab rfl).elim
  obtain ⟨i,j,ij,sh⟩ := Finset.card_eq_two.mp (base_card M f)
  have hi : i∈base M f := by rw [sh]; simp
  have hj : j∈base M f := by rw [sh]; simp
  have im := (Finset.mem_sdiff.mp hi).2
  have jm := (Finset.mem_sdiff.mp hj).2
  have ai : a≠i := fun h=>im (h ▸ az)
  have aj : a≠j := fun h=>jm (h ▸ az)
  have bi : b≠i := fun h=>im (h ▸ bz)
  have bj : b≠j := fun h=>jm (h ▸ bz)
  have af : a∈f.val.val := fa.symm ▸ Finset.mem_insert_self _ _
  have bg : b∈g.val.val := gb.symm ▸ Finset.mem_insert_self _ _
  have fi : i∈f.val.val := fa.symm ▸ Finset.mem_insert_of_mem hi
  have fj : j∈f.val.val := fa.symm ▸ Finset.mem_insert_of_mem hj
  have gi : i∈g.val.val := gb.symm ▸ Finset.mem_insert_of_mem hi
  have gj : j∈g.val.val := gb.symm ▸ Finset.mem_insert_of_mem hj
  exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent M.diagram.normalizedCover M.diagram.prepared.private_points edge
    (Classification.ShortCaps.original_pair D ai af fi) (Classification.ShortCaps.original_pair D aj af fj)
    (Classification.ShortCaps.original_pair D bi bg gi) (Classification.ShortCaps.original_pair D bj bg gj)
    (Classification.ShortCaps.original_pair D ij fi fj)).elim

theorem base_active {x y : Fin M.diagram.m} (pair : Z={x,y}) (f : ↥(dss M)) :
    base M f ⊆ active M x y := by
  obtain ⟨a,az,fa⟩ := source M f
  have af : a∈f.val.val := fa.symm ▸ Finset.mem_insert_self _ _
  intro p hp
  obtain ⟨pf,pn⟩ := Finset.mem_sdiff.mp hp
  have ap : a≠p := fun h=>pn (h ▸ az)
  have bond := mem_neighbors.mpr (Classification.ShortCaps.original_pair D ap af pf)
  apply Finset.mem_sdiff.mpr
  refine ⟨?_,pn⟩
  rw [pair,Finset.mem_insert,Finset.mem_singleton] at az
  rcases az with rfl|rfl
  · exact Finset.mem_union_left _ bond
  · exact Finset.mem_union_right _ bond

theorem census_of_edge {x y : Fin M.diagram.m} (pair : Z={x,y}) (edge : VoronoiAdjacent M.diagram.center x y) :
    (dss M).card=(active M x y).card ∧
      (dss M).card+(shellTriangles D).card+2=(layer D (Q D) 3).card := by
  have xy := edge.1
  let F := layer D (Q D) 3
  let A := shellTriangles D
  let B := DiskCovering.N30.Lower.B18.TwoEars.bothDeep D x y
  have dx : x∈Z := by rw [pair]; simp
  have two : ((deepSites M.diagram.center).card)=2 := by rw [pair,Finset.card_pair xy]
  have twoBoth := (DiskCovering.N30.Lower.B18.TwoEars.both_card D xy pair).trans (ite_eq_left edge)
  have aSub : A⊆F := fun f hf=>(core_iff D f).mpr
    ((Finset.mem_filter.mp hf).2.trans (fun _ h=>(Finset.mem_filter.mp h).1))
  have bSub : B⊆F\A := by
    intro f hf
    have central := at_deep D dx (Finset.mem_filter.mp hf).2.1
    have cnt := (DiskCovering.N30.Lower.B18.TwoEars.both_iff D xy pair f).mp hf
    apply Finset.mem_sdiff.mpr
    refine ⟨central,?_⟩
    intro pure
    rw [(DiskCovering.N30.Lower.B18.TwoEars.pure_iff D central).mp pure] at cnt
    simp at cnt
  have shape : dss M=(F\A)\B := by
    ext f
    constructor
    · intro h
      obtain ⟨central,size⟩ := Finset.mem_filter.mp h
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨central,?_⟩,?_⟩
      · intro pure
        rw [(DiskCovering.N30.Lower.B18.TwoEars.pure_iff D central).mp pure] at size
        simp at size
      · intro hf
        have h2 := (DiskCovering.N30.Lower.B18.TwoEars.both_iff D xy pair f).mp hf
        omega
    · intro h
      obtain ⟨notPure,notBoth⟩ := Finset.mem_sdiff.mp h
      obtain ⟨central,apart⟩ := Finset.mem_sdiff.mp notPure
      have bound := Finset.card_le_card (Finset.inter_subset_right (s₁:=f.val) (s₂:=Z))
      have nz : (f.val∩Z).card≠0 := fun h=>apart ((DiskCovering.N30.Lower.B18.TwoEars.pure_iff D central).mpr (Finset.card_eq_zero.mp h))
      have n2 : (f.val∩Z).card≠2 := fun h=>notBoth ((DiskCovering.N30.Lower.B18.TwoEars.both_iff D xy pair f).mpr h)
      exact Finset.mem_filter.mpr ⟨central,by omega⟩
  have split₁ := Finset.card_sdiff_add_card_eq_card aSub
  have split₂ := Finset.card_sdiff_add_card_eq_card bSub
  rw [←shape] at split₂
  have bsize : B.card=2 := twoBoth
  have dssCount : (dss M).card+A.card+2=F.card := by omega
  let X := neighbors M.diagram.center x
  let Y := neighbors M.diagram.center y
  have inc := Finset.card_union_add_card_inter X Y
  have meet : (X∩Y).card=2 := DiskCovering.N30.Lower.B18.K10.B18Actual.TenPorts.common_count M x y (Finset.mem_sdiff.mp dx).1 edge
  have sub : Z⊆X∪Y := by
    intro a ha
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact Finset.mem_union_right _ (mem_neighbors.mpr edge.symm)
    · exact Finset.mem_union_left _ (mem_neighbors.mpr edge)
  have activeCount : (active M x y).card+((deepSites M.diagram.center).card)=(X∪Y).card := Finset.card_sdiff_add_card_eq_card sub
  let SX := B16.StarFaceGeometry.star M.diagram.center x
  let SY := B16.StarFaceGeometry.star M.diagram.center y
  have dy : y∈Z := by rw [pair]; simp
  have sx : SX.card=X.card := B16.StarFaceGeometry.star_card M.diagram.normalizedCover
    (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1)
  have sy : SY.card=Y.card := B16.StarFaceGeometry.star_card M.diagram.normalizedCover
    (mem_interiorSites.mp (Finset.mem_sdiff.mp dy).1)
  have both : SX∩SY=B := by ext f; simp [SX,SY,B,DiskCovering.N30.Lower.B18.TwoEars.bothDeep]
  have cover : SX∪SY=F\A := by
    ext f
    constructor
    · intro hit
      have use : ∃ z∈Z,z∈f.val := by
        rcases Finset.mem_union.mp hit with l|r
        · exact ⟨x,dx,(B16.StarFaceGeometry.mem_star f x).mp l⟩
        · exact ⟨y,dy,(B16.StarFaceGeometry.mem_star f y).mp r⟩
      obtain ⟨z,zd,zf⟩:=use
      exact Finset.mem_sdiff.mpr ⟨at_deep D zd zf,fun h=>(Finset.mem_sdiff.mp zd).2 ((Finset.mem_filter.mp h).2 zf)⟩
    · intro hit
      obtain ⟨central,nonpure⟩ := Finset.mem_sdiff.mp hit
      have nz := Finset.nonempty_iff_ne_empty.mpr (fun eq=>nonpure ((DiskCovering.N30.Lower.B18.TwoEars.pure_iff D central).mpr eq))
      obtain ⟨z,mem⟩ := nz
      obtain ⟨zf,zd⟩ := Finset.mem_inter.mp mem
      rw [pair,Finset.mem_insert,Finset.mem_singleton] at zd
      rcases zd with hx|hy
      · exact Finset.mem_union_left _ ((B16.StarFaceGeometry.mem_star f x).mpr (hx ▸ zf))
      · exact Finset.mem_union_right _ ((B16.StarFaceGeometry.mem_star f y).mpr (hy ▸ zf))
  have deg := Finset.card_union_add_card_inter SX SY
  rw [both,cover,sx,sy] at deg
  exact ⟨by omega,dssCount⟩

theorem census (hm : M.diagram.m=30) (hb : M.diagram.B=18) (P : Data M.diagram.center (originalBlock M.root))
    (ten : P.size=10) (whole : originalBlock M.root=Q D)
    {x y : Fin M.diagram.m} (xy : x≠y) (pair : Z={x,y}) :
    (dss M).card=(active M x y).card ∧ (dss M).card+(shellTriangles D).card=10 := by
  have edge := B17.DeepGeometry.DeepGraph.two_adjacent M (DiskCovering.N30.Lower.B18.K10.B18Actual.TenPorts.connected M hm hb whole) xy pair
  have general := census_of_edge M pair edge
  have n := DiskCovering.N30.Lower.B18.TwoEars.ten_faces M P hm hb whole ten
  exact ⟨general.1,by omega⟩

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenDss
