module

public import DiskCovering.N28.Lower.Minimality.EarTip
meta import DiskCovering.N28.Lower.Minimality.EarTip

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.ThreeChain
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 27→Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

def licensed {k : ℕ} (tip i j : Fin k) := i≠j ∧ (step i j ∨ (step i tip ∧ step tip j))
instance {k : ℕ} (tip i j : Fin k) : Decidable (licensed tip i j) := by unfold licensed; infer_instance

/-- A subset of five, six or seven vertices of the nine-cycle with just
one permitted shortcut always has a vertex of induced degree at most one. -/
private theorem induced_leaf {k : ℕ} (nine : k=9) :
    ∀ (t : Fin k) (U : Finset (Fin k)),5≤U.card → U.card≤7 →
    ∃ i∈U,∀ j∈U,∀ l∈U,licensed t i j → licensed t i l → j=l := by
  subst k; native_decide

theorem license (Q : originalBlock A.root=interiorSites d) (ears : OnlyEars A)
    (few : (Finset.univ.filter (fun i => ¬HasDeep A i)).card≤1) :
    ∃ t : Fin A.rim.size,∀ i j,VoronoiAdjacent d (A.rim.vertex i) (A.rim.vertex j) → licensed t i j := by
  let _ : Nonempty (Fin A.rim.size) := ⟨⟨0,by have := A.eight; omega⟩⟩
  obtain ⟨t,ht⟩ := Finset.card_le_one_iff_subset_singleton.mp few
  refine ⟨t,fun i j edge => ⟨fun eq => edge.1 (congrArg A.rim.vertex eq),?_⟩⟩
  rcases shortcut A Q ears edge with good|⟨u,p,q,no⟩
  · exact Or.inl good
  · have he : u=t := Finset.mem_singleton.mp (ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩))
    exact Or.inr (he ▸ And.intro p q)

theorem deep_neighbor (hn : NormalizedCover d upperRadius) (Q : originalBlock A.root=interiorSites d)
    (nine : A.rim.size=9) (ears : OnlyEars A)
    (few : (Finset.univ.filter (fun i => ¬HasDeep A i)).card≤1)
    (low : ∀ i∉unitBoundaryCells d,4<(neighbors d i).card)
    (high : ∀ z∈deepSites d,(neighbors d z).card≤7)
    {z : Fin 27} (hz : z∈deepSites d) : ∃ y∈deepSites d,VoronoiAdjacent d z y := by
  by_contra absent
  let v := A.rim.vertex
  let U := Finset.univ.filter (fun i => VoronoiAdjacent d z (v i))
  have zi := (Finset.mem_sdiff.mp hz).1
  have zshell := (Finset.mem_sdiff.mp hz).2
  have zo := mem_interiorSites.mp zi
  have all (y : Fin 27) (edge : VoronoiAdjacent d z y) : ∃ i∈U,v i=y := by
    have inside := deep_neighbor_interior zi zshell edge
    have iy : y∈shellSites d := by
      by_contra notshell
      exact absent ⟨y,Finset.mem_sdiff.mpr ⟨inside,notshell⟩,edge⟩
    have present : y∈Finset.univ.image v := by rw [A.rim.vertex_image]; exact Finset.mem_inter.mpr ⟨Q.symm ▸ inside,iy⟩
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp present
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.symm ▸ edge⟩,hi⟩
  have actual : U.image v=neighbors d z := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      exact mem_neighbors.mpr (Finset.mem_filter.mp hi).2
    · intro hy
      exact Finset.mem_image.mpr (all y (mem_neighbors.mp hy))
  have total := Finset.card_image_of_injective U v.injective
  rw [actual] at total
  obtain ⟨t,lic⟩ := license A Q ears few
  obtain ⟨i,hi,solo⟩ := induced_leaf nine t U (by have := low z zo; omega)
    (by have := high z hz; omega)
  have ziEdge : VoronoiAdjacent d z (v i) := (Finset.mem_filter.mp hi).2
  obtain ⟨f,zf,xf⟩ := neighbor_has_face hn zo (mem_neighbors.mpr ziEdge)
  obtain ⟨g,gf,zg,xg⟩ := interior_edge_second_face hn zo f zf xf ziEdge.1
  have side (f : VoronoiFace d) (zf : z∈f.val) (xf : v i∈f.val) :
      ∃ j∈U,licensed t i j ∧ f.val={z,v i,v j} := by
    obtain ⟨y,hy,yz,yx⟩ := face_exists_third_label f z (v i)
    obtain ⟨j,hj,rfl⟩ := all y (from_face hn zf hy yz.symm)
    exact ⟨j,hj,lic i j (from_face hn xf hy yx.symm),
      face_vertices_of_three hn f ziEdge.1 yz.symm yx.symm zf xf hy⟩
  obtain ⟨j,hj,xj,face⟩ := side f zf xf
  obtain ⟨k,hk,xk,other⟩ := side g zg xg
  have eq := solo j hj k hk xj xk
  subst k
  exact gf (Subtype.ext (other.trans face.symm))

/-- The two actual deep labels share an edge and have exactly two common
neighbors, both on the shell. A third common neighbor would produce a
third original face at the very same edge. -/
theorem two_ports (hn : NormalizedCover d upperRadius) (hs : NormalizedCover d σ) (hp : PrivateWitnesses d σ)
    (Q : originalBlock A.root=interiorSites d) (nine : A.rim.size=9) (two : (deepSites d).card=2)
    (ears : OnlyEars A) (few : (Finset.univ.filter (fun i => ¬HasDeep A i)).card≤1)
    (low : ∀ i∉unitBoundaryCells d,4<(neighbors d i).card)
    (high : ∀ z∈deepSites d,(neighbors d z).card≤7) :
    ∃ x y : Fin 27,deepSites d={x,y} ∧ x≠y ∧ VoronoiAdjacent d x y ∧
      (Finset.univ.filter (fun i : Fin A.rim.size =>
        VoronoiAdjacent d x (A.rim.vertex i) ∧ VoronoiAdjacent d y (A.rim.vertex i))).card=2 := by
  obtain ⟨x,y,xy,deep⟩ := Finset.card_eq_two.mp two
  have xD : x∈deepSites d := by rw [deep]; simp
  have yD : y∈deepSites d := by rw [deep]; simp
  obtain ⟨w,hw,link⟩ := deep_neighbor A hn Q nine ears few low high xD
  rw [deep,Finset.mem_insert,Finset.mem_singleton] at hw
  have wY := hw.resolve_left link.1.symm
  subst w
  let v := A.rim.vertex
  let S := Finset.univ.filter (fun i : Fin A.rim.size => VoronoiAdjacent d x (v i) ∧ VoronoiAdjacent d y (v i))
  have xo := mem_interiorSites.mp (Finset.mem_sdiff.mp xD).1
  obtain ⟨f,xf,yf⟩ := neighbor_has_face hn xo (mem_neighbors.mpr link)
  obtain ⟨g,gf,xg,yg⟩ := interior_edge_second_face hn xo f xf yf xy
  have third (f : VoronoiFace d) (xf : x∈f.val) (yf : y∈f.val) :
      ∃ i∈S,f.val={x,y,v i} := by
    obtain ⟨z,hz,zx,zy⟩ := face_exists_third_label f x y
    have xz := from_face hn xf hz zx.symm
    have yz := from_face hn yf hz zy.symm
    have iz := deep_neighbor_interior (Finset.mem_sdiff.mp xD).1 (Finset.mem_sdiff.mp xD).2 xz
    have shell : z∈shellSites d := by
      by_contra neg
      have h : z∈deepSites d := Finset.mem_sdiff.mpr ⟨iz,neg⟩
      simp [deep,zx,zy] at h
    have ring : z∈Finset.univ.image v := by rw [A.rim.vertex_image]; exact Finset.mem_inter.mpr ⟨Q.symm ▸ iz,shell⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ring
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,xz,yz⟩,face_vertices_of_three hn f xy zx.symm zy.symm xf yf hz⟩
  obtain ⟨i,hi,fi⟩ := third f xf yf
  obtain ⟨j,hj,gj⟩ := third g xg yg
  have diff : i≠j := fun he => gf (Subtype.ext (gj.trans ((he ▸ fi).symm)))
  have one := Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.touching_faces_card_le_two hn (Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent link)
  let T := Finset.univ.filter (fun a : VoronoiFace d => Geometry.UnitDiskVoronoi.VoronoiCycleFilling.touch a (Geometry.UnitDiskVoronoi.VoronoiCycleFilling.edgeOfAdjacent link))
  have hit (a : VoronoiFace d) (xa : x∈a.val) (ya : y∈a.val) : a∈T := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    exact Finset.insert_subset_iff.mpr ⟨xa,Finset.singleton_subset_iff.mpr ya⟩
  have tt : {f,g}=T := Finset.eq_of_subset_of_card_le
    (by intro a ha; rcases Finset.mem_insert.mp ha with h|h
        · exact h.symm ▸ hit f xf yf
        · exact (Finset.mem_singleton.mp h).symm ▸ hit g xg yg)
    (by rw [Finset.card_pair gf.symm]; exact one)
  have list : S={i,j} := by
    ext k
    constructor
    · intro hk
      obtain ⟨xk,yk⟩ := (Finset.mem_filter.mp hk).2
      obtain ⟨a,ak⟩ := Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face hs hp link yk xk.symm
      have hT := hit a (by rw [ak]; simp) (by rw [ak]; simp)
      rw [←tt,Finset.mem_insert,Finset.mem_singleton] at hT
      have vk : v k∈a.val := by rw [ak]; simp
      rcases hT with eq|eq
      · rw [eq,fi,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at vk
        exact Finset.mem_insert.mpr (Or.inl (v.injective ((vk.resolve_left xk.1.symm).resolve_left yk.1.symm)))
      · rw [eq,gj,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at vk
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (v.injective ((vk.resolve_left xk.1.symm).resolve_left yk.1.symm))))
    · intro hk
      rcases Finset.mem_insert.mp hk with eq|eq
      · exact eq.symm ▸ hi
      · exact (Finset.mem_singleton.mp eq).symm ▸ hj
  refine ⟨x,y,deep,xy,link,?_⟩
  change S.card=2
  rw [list,Finset.card_pair diff]

end
end DiskCovering.N28.Lower.Minimality.ThreeChain
