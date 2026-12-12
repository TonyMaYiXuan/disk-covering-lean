module

public import DiskCovering.N28.Lower.B18.SingleDeep.ActualLink
public import DiskCovering.N28.Lower.B18.K9.Shell.Links
public import DiskCovering.N28.Lower.B18.ShortChords
public import DiskCovering.N28.Lower.B16.K9.Shell
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique
meta import DiskCovering.N28.Lower.B18.SingleDeep.ActualLink
meta import DiskCovering.N28.Lower.B18.ShortChords
meta import DiskCovering.N28.Lower.B16.K9.Shell
meta import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique

@[expose] public section

namespace DiskCovering.N28.Lower.B18.SingleDeep.Links
open Root (upperRadius)
open Classification.ActualCentral Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical
noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

def near (a b : Fin 9) : Prop := b=a+1 ∨ a=b+1 ∨ b=a+2 ∨ a=b+2
private instance (i j : Fin 9) : Decidable (near i j) := by unfold near; infer_instance

private theorem offsets : ∀ a b : Fin 9,a≠b → near a b ∨ b=a+3 ∨ b=a+4 ∨ a=b+3 ∨ a=b+4 := by decide
private theorem opposite : ∀ a b : Fin 9,near a b → near (a+2) b → b=a+1 := by decide
private theorem beside : ∀ a b : Fin 9,near a b → near (a+1) b → b=a+2 ∨ b+1=a := by decide
private theorem sep : ∀ a : Fin 9, a≠a+2 ∧ a+2≠a+1 ∧ a≠a+2+1 := by decide
private theorem previous_adj : ∀ a b : Fin 9,b+1=a → b+2=a+1 := by decide

private theorem adj_rev {x y : Fin 28} (h : VoronoiAdjacent d x y) : VoronoiAdjacent d y x := by
  obtain ⟨he,p,hl,hr⟩ := h
  exact ⟨he.symm,p,hr,hl⟩

include A in
private theorem adj_face (f : VoronoiFace d) {x y : Fin 28} (hx : x∈f.val) (hy : y∈f.val) (hne : x≠y) :
    VoronoiAdjacent d x y :=
  ⟨hne,f.witness,f.witness_mem A.diagram.normalized.no_three_collinear _ hx,
    f.witness_mem A.diagram.normalized.no_three_collinear _ hy⟩

theorem site_injective (h9 : A.rim.size=9) : Function.Injective (site A h9) :=
  fun _ _ h => (finCongr h9.symm).injective (A.rim.vertex.injective h)

theorem near_of_adjacent (h9 : A.rim.size=9) (hu : σ<upperRadius)
    (hn : NormalizedCover d upperRadius) {i j : Fin 9} (h : VoronoiAdjacent d (site A h9 i) (site A h9 j)) :
    near i j := by
  have diff : i≠j := fun he => h.1 (congrArg (site A h9) he)
  have far (b t : Fin 9) (ht : t=3 ∨ t=4) :
      ¬ VoronoiAdjacent d (site A h9 b) (site A h9 (b+t)) := by
    simpa [site,DiskCovering.N28.Lower.B18.ShortChords.index] using DiskCovering.N28.Lower.B18.ShortChords.actual A h9 hu hn b t ht
  rcases offsets i j diff with ok|he|he|he|he
  · exact ok
  · exact (far i 3 (Or.inl rfl) (he ▸ h)).elim
  · exact (far i 4 (Or.inr rfl) (he ▸ h)).elim
  · exact (far j 3 (Or.inl rfl) (he ▸ adj_rev h)).elim
  · exact (far j 4 (Or.inr rfl) (he ▸ adj_rev h)).elim

private theorem labels (h9 : A.rim.size=9) (h1 : (deepSites d).card=1) {z : Fin 28}
    (hz : z∈originalBlock A.root) : z=A.root.val ∨ ∃ j,site A h9 j=z := by
  by_cases hs : z∈shellSites d
  · right
    have hmem := Finset.mem_inter.mpr ⟨hz,hs⟩
    rw [← A.rim.vertex_image] at hmem
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hmem
    exact ⟨Fin.cast h9 k,by simpa [site] using hk⟩
  · have hd : z∈deepSites d := Finset.mem_sdiff.mpr ⟨originalBlock_subset A.root hz,hs⟩
    have hr : A.root.val∈deepSites d := Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp h1
    rw [hv,Finset.mem_singleton] at hd hr
    exact Or.inl (hd.trans hr.symm)

theorem site_next (h9 : A.rim.size=9) (i : Fin 9) :
    Fin.cast h9.symm (i+1)=finRotate A.rim.size (Fin.cast h9.symm i) := by
  apply Fin.ext
  rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  change (i.val+1)%9=(i.val+1)%A.rim.size
  rw [h9]

/-- An internal chord of length two has exactly two faces. The third label on
one side is the intervening shell site, and on the other side the actual deep site. -/
theorem skip_faces (h9 : A.rim.size=9) (h1 : (deepSites d).card=1)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (i : Fin 9)
    (h : VoronoiAdjacent d (site A h9 i) (site A h9 (i+2))) :
    {site A h9 i,site A h9 (i+2),A.root.val}∈voronoiFaces d ∧
    {site A h9 i,site A h9 (i+2),site A h9 (i+1)}∈voronoiFaces d := by
  let s := site A h9
  let e : Finset (Fin 28) := {s i,s (i+2)}
  let Q := originalBlock A.root
  let faces := (faceSets d Q).filter fun f => e⊆f
  have memQ (t : Fin 9) : s t∈Q := (Finset.mem_inter.mp (A.rim.vertex_mem _)).1
  have he : e∈edges d Q := Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff d _ _).mpr h,
    by exact Finset.insert_subset_iff.mpr ⟨memQ i,Finset.singleton_subset_iff.mpr (memQ (i+2))⟩⟩
  have off : e∉boundaryPairs d Q := by
    intro hh
    have hs := B16.K9.NineShell.rim_step A.rim (((finCongr h9.symm).injective).ne (sep i).1) hh
    change (Fin.cast h9.symm (i+2)=finRotate _ (Fin.cast h9.symm i)) ∨
      (Fin.cast h9.symm i=finRotate _ (Fin.cast h9.symm (i+2))) at hs
    rw [←site_next A h9,←site_next A h9] at hs
    rcases hs with he|he
    · exact (sep i).2.1 (((finCongr h9.symm).injective) he)
    · exact (sep i).2.2 (((finCongr h9.symm).injective) he)
  have hc := original_edge_incidence A.diagram.normalized A.root A.rootDeep A.deep
    (by have := A.ten; omega) e he
  change faces.card=_ at hc
  rw [ite_eq_right off] at hc
  let deep : Finset (Fin 28) := {s i,s (i+2),A.root.val}
  let ear : Finset (Fin 28) := {s i,s (i+2),s (i+1)}
  have sub : faces⊆{deep,ear} := by
    intro f hf
    obtain ⟨hmem,hes⟩ := Finset.mem_filter.mp hf
    obtain ⟨hreal,hQ⟩ := Finset.mem_filter.mp hmem
    let F : VoronoiFace d := ⟨f,hreal⟩
    have hi : s i∈f := hes (by simp [e])
    have hj : s (i+2)∈f := hes (by simp [e])
    obtain ⟨z,hz,hzi,hzj⟩ := face_exists_third_label F (s i) (s (i+2))
    have hface := face_vertices_of_three A.diagram.normalized F h.1 hzi.symm hzj.symm hi hj hz
    rcases labels A h9 h1 (hQ hz) with hl|⟨b,hb⟩
    · exact Finset.mem_insert.mpr (Or.inl (by simpa [deep,hl] using hface))
    · change s b=z at hb
      subst z
      have q1 := near_of_adjacent A h9 hu hn (adj_face A F hi hz hzi.symm)
      have q2 := near_of_adjacent A h9 hu hn (adj_face A F hj hz hzj.symm)
      have hb := opposite i b q1 q2
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (by simpa [ear,hb] using hface)))
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [hc]; exact Finset.card_le_two)
  have mem (f : Finset (Fin 28)) (hf : f∈({deep,ear}:Finset _)) : f∈voronoiFaces d := by
    rw [←eq] at hf
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1
  exact ⟨mem deep (by simp),mem ear (by simp)⟩

/-- Every missed neighbor in the actual deep link is an isolated ear tip.
The two actual wing sites both touch the deep center. -/
theorem missed_ear (h9 : A.rim.size=9) (h1 : (deepSites d).card=1)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (i : Fin 9) (hi : flags A h9 i=false) :
    ∃ b : Fin 9,b+1=i ∧ flags A h9 b=true ∧ flags A h9 (i+1)=true ∧
      {site A h9 b,site A h9 (i+1),site A h9 i}∈voronoiFaces d := by
  let k := Fin.cast h9.symm i
  let s := site A h9
  let F := A.rim.insideFace k
  obtain ⟨z,hz,hv,hw,hvw,hwu,hvu,_⟩ := directed_edge_owners A.diagram.normalized F (A.rim.inside_edge k)
  have sw : A.rim.vertex (finRotate A.rim.size k) = s (i+1) := by
    exact congrArg A.rim.vertex (site_next A h9 i).symm
  rw [sw] at hw hvw hwu
  change s i∈F.val at hv
  have no : ¬ VoronoiAdjacent d A.root.val (s i) := by simpa [flags,mem_neighbors] using hi
  have deep_site (t : Fin 9) : A.root.val≠s t := by
    rintro he
    exact A.rootDeep (he.symm ▸ (Finset.mem_inter.mp (A.rim.vertex_mem (Fin.cast h9.symm t))).2)
  have wing (t : Fin 9) (h : VoronoiAdjacent d (s t) (s (t+2))) :
      flags A h9 t=true ∧ flags A h9 (t+2)=true ∧ {s t,s (t+2),s (t+1)}∈voronoiFaces d := by
    obtain ⟨df,ear⟩ := skip_faces A h9 h1 hu hn t h
    let f : VoronoiFace d := ⟨_,df⟩
    have one := adj_face A f (by simp [f]) (by simp [f,s] : s t∈f.val) (deep_site t)
    have two := adj_face A f (by simp [f]) (by simp [f,s] : s (t+2)∈f.val) (deep_site (t+2))
    exact ⟨by simpa [flags,mem_neighbors] using one,by simpa [flags,mem_neighbors] using two,ear⟩
  rcases labels A h9 h1 (A.rim.inside_subset k hz) with hdeep|⟨y,hy⟩
  · exact (no (adj_rev (hdeep ▸ adj_face A F hv hz hvu))).elim
  · change s y=z at hy
    subst z
    have p := adj_face A F hv hz hvu
    have q := adj_face A F hw hz hwu
    rcases beside i y (near_of_adjacent A h9 hu hn p) (near_of_adjacent A h9 hu hn q) with he|he
    · rw [he] at p
      have ht := (wing i p).1
      simp [hi] at ht
    · have same := previous_adj i y he
      have v := wing y (by rw [same]; exact adj_rev q)
      exact ⟨y,he,v.1,by simpa only [same] using v.2.1,by simpa only [same,he] using v.2.2⟩

theorem mask_classification : ∀ m : Mask,
    (∀ i : Fin 9,neighbor m i=true ∨ neighbor m (i+1)=true) →
    K9.Shell.NineShell.Links.admissible m ∨ ∀ i,neighbor m i=true := by native_decide

theorem shape (h9 : A.rim.size=9) (h1 : (deepSites d).card=1)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) :
    K9.Shell.NineShell.Links.admissible (maskOf (flags A h9)) ∨ ∀ i,flags A h9 i=true := by
  have hi (i : Fin 9) : flags A h9 i=true ∨ flags A h9 (i+1)=true := by
    cases he : flags A h9 i with
    | true => exact Or.inl rfl
    | false =>
      obtain ⟨_,_,_,h,_⟩ := missed_ear A h9 h1 hu hn i he
      exact Or.inr h
  simpa only [neighbor_maskOf] using mask_classification (maskOf (flags A h9))
    (fun i => by simpa only [neighbor_maskOf] using hi i)

end
end DiskCovering.N28.Lower.B18.SingleDeep.Links
