module

public import DiskCovering.N24.Lower.B13.AnnularLedger
public import DiskCovering.N24.Lower.B13.DecorationCatalog

@[expose] public section

namespace DiskCovering.N24.Lower.B13.Decorated
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B13.CoreLabels DiskCovering.N24.Lower.B13.CoreBounds DiskCovering.N24.Lower.B13.CoreDirectory DiskCovering.N24.Lower.B13.CoreExtension DiskCovering.N24.Lower.B13.AnnularLedger DiskCovering.N24.Lower.B13.DecorationChecks
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : DiskCovering.N24.Lower.B13.Central.Patch D) (L : Labels D C)

def onFace (f : VoronoiFace D.center) := Finset.univ.filter (fun v : Fin 11=>L.site v∈f.val)

theorem coded_vertices {f : VoronoiFace D.center} (hf : f∈original D C) :
    vertices (encoded D C L f)=onFace D C L f := by
  ext v
  simp only [onFace,Finset.mem_filter,Finset.mem_univ,true_and]
  exact occurs D C L hf v

theorem vertex_image : (family D C L).image vertices = (original D C).image (onFace D C L) := by
  rw [family,Finset.image_image]
  exact Finset.image_congr (fun f hf=>coded_vertices D C L hf)

theorem face_injective : Set.InjOn (onFace D C L) (original D C : Set _) := by
  intro f hf g hg eq
  apply Subtype.ext
  ext x
  have fh:=(Finset.mem_filter.mp hf).2
  have gh:=(Finset.mem_filter.mp hg).2
  constructor
  · intro mem
    let v:=index D C L x
    have iv : L.site v=x := recover D C L (fh mem)
    have h : v∈onFace D C L f := Finset.mem_filter.mpr ⟨Finset.mem_univ _,iv.symm ▸ mem⟩
    rw [eq] at h
    simpa only [iv] using (Finset.mem_filter.mp h).2
  · intro mem
    let v:=index D C L x
    have iv : L.site v=x := recover D C L (gh mem)
    have h : v∈onFace D C L g := Finset.mem_filter.mpr ⟨Finset.mem_univ _,iv.symm ▸ mem⟩
    rw [←eq] at h
    simpa only [iv] using (Finset.mem_filter.mp h).2

theorem hits_physical (G : Shape) (eq : (family D C L).image vertices=G) (v : Fin 11) :
    hits G v=(incident (family D C L) v).card := by
  rw [←eq,vertex_image,hits,Finset.filter_image,Finset.card_image_of_injOn
    ((face_injective D C L).mono (Finset.filter_subset _ _)),incidence_card]
  congr 1
  ext f
  simp [physical,onFace]

private def fiveLabels := Finset.univ.filter (fun v : Fin 11 => (neighbors D.center (L.site v)).card=5)

private theorem mapped_fives (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) :
    (fiveLabels D C L).image L.site=DiskCovering.N24.Lower.B13.Central.fives D := by
  ext j
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨originalBlock_subset C.root (site_mem D C L v),(Finset.mem_filter.mp hv).2⟩
  · intro h
    obtain ⟨hi,d⟩:=Finset.mem_filter.mp h
    have hq : j∈originalBlock C.root := by rw [DiskCovering.N24.Lower.B13.Central.all_interior D hu hb hm C]; exact hi
    have e:=recover D C L hq
    refine Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e⟩
    rwa [e]

theorem two_marks (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) :
    ∃ a b : Fin 11,a<b ∧ ∀ v : Fin 11,(neighbors D.center (L.site v)).card=degree a b v := by
  have data:=DiskCovering.N24.Lower.B13.Central.nine_shells D hu hb hm C
  have eq: (fiveLabels D C L).card=2 := by
    rw [←Finset.card_image_of_injective _ L.site.injective,mapped_fives D C L hu hb hm]; exact data.2.2.1
  obtain ⟨x,y,xy,q⟩:=Finset.card_eq_two.mp eq
  obtain ⟨a,b,lt,marks⟩ : ∃a b : Fin 11,a<b ∧ fiveLabels D C L={a,b} := by
    rcases lt_or_gt_of_ne xy with o|o
    · exact ⟨x,y,o,q⟩
    · exact ⟨y,x,o,q.trans (Finset.pair_comm _ _)⟩
  refine ⟨a,b,lt,fun v=>?_⟩
  have test : (neighbors D.center (L.site v)).card=5 ↔ v=a ∨ v=b := by
    have e:=Finset.ext_iff.mp marks v
    simpa [fiveLabels] using e
  have hi:=originalBlock_subset C.root (site_mem D C L v)
  have bd:=DiskCovering.N24.Lower.B13.Degree.range D hu hb hm _ (mem_interiorSites.mp hi)
  have no : (neighbors D.center (L.site v)).card≠7 := by
    intro h
    have mem : L.site v∈DiskCovering.N24.Lower.B13.Central.sevens D:=Finset.mem_filter.mpr ⟨hi,h⟩
    rw [Finset.card_eq_zero.mp data.2.2.2] at mem
    exact Finset.notMem_empty _ mem
  dsimp only [degree]
  split <;> grind

theorem actual (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) :
    ∃ j : Fin 14,∃ t : Fin 36,
      (original D C).image (onFace D C L)=(DiskCovering.N24.Lower.B13.DualShapes.central j).image (fun f=>f.image (act t)) ∧
      ∀ i : Fin 9,(fans D C L (shellAct t i)).card=DiskCovering.N24.Lower.B13.DualShapes.fan j i := by
  obtain ⟨k,G⟩:=DiskCovering.N24.Lower.B13.CoreCatalogue.actual_index D C L hu hb hm
  obtain ⟨a,b,ab,deg⟩:=two_marks D C L hu hb hm
  have H:=hits_physical D C L _ G
  have shell (i : Fin 9) : hits (shapeAt k) (Fin.castAdd 2 i)+2+(fans D C L i).card=
      degree a b (Fin.castAdd 2 i) := by
    have d:=full_degree D C L hu hb hm i
    rw [deg] at d
    rw [H]
    omega
  have hfan i : guess (shapeAt k) a b i=(fans D C L i).card := by
    have h:=shell i; dsimp only [guess]; omega
  have ok : DiskCovering.N24.Lower.B13.DecorationChecks.feasible (shapeAt k) a b := by
    refine ⟨ab,?_,?_,?_,?_,?_,?_⟩
    · intro f hf both
      rw [←G,vertex_image] at hf
      obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hf
      have ia:=originalBlock_subset C.root (site_mem D C L a)
      have ib:=originalBlock_subset C.root (site_mem D C L b)
      have da : (neighbors D.center (L.site a)).card=5 := by simpa [degree] using deg a
      have db : (neighbors D.center (L.site b)).card=5 := by simpa [degree] using deg b
      exact (DiskCovering.N24.Lower.B13.MultiStar.nonadjacent D hu hb hm (mem_interiorSites.mp ia) (mem_interiorSites.mp ib) da db)
        (mem_neighbors.mpr ⟨L.site.injective.ne ab.ne,D.witness g,
          D.witness_nearest g (Finset.mem_filter.mp both.1).2,D.witness_nearest g (Finset.mem_filter.mp both.2).2⟩)
    · intro v
      exact (H _).trans ((deep_degree D C L hu hb hm v).symm.trans (deg _))
    · intro v; rw [hfan]; exact shell v
    · intro v; rw [hfan]; exact fan_le_two D C L hu hb v
    · simp_rw [hfan]; exact fan_sum D C L hu hb hm
    · simp_rw [hfan]; exact positive_fans D C L hu hb hm
  obtain ⟨j,t,hg,hf⟩:=DiskCovering.N24.Lower.B13.DecorationChecks.sound (DiskCovering.N24.Lower.B13.Decorations.accepted k) a b ok
  exact ⟨j,t,(vertex_image D C L).symm.trans (G.trans hg),fun i=>(hfan _).symm.trans (hf i)⟩

end
end DiskCovering.N24.Lower.B13.Decorated
