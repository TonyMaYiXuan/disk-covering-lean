module

public import DiskCovering.N30.Lower.Classification.ShortCapsComponents

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators

noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- Original spoke incidences at the parent of a leaf. The outer indices are the third
labels on the two original faces sharing its unique nonowner spoke. -/
structure LeafWedge (p x : Fin D.m) where
  a : Fin D.B
  b : Fin D.B
  different : a≠b
  f : D.Face
  g : D.Face
  fg : f≠g
  f_labels : f.val={p,x,D.boundary.owner a}
  g_labels : g.val={p,x,D.boundary.owner b}
  left : VoronoiAdjacent D.center (D.boundary.owner a) p
  right : VoronoiAdjacent D.center p (D.boundary.owner b)

private theorem edge_of_face (f : D.Face) {x y : Fin D.m} (hne : x≠y)
    (hx : x∈f.val) (hy : y∈f.val) : VoronoiAdjacent D.center x y :=
  ⟨hne,f.witness,f.witness_mem D.normalizedCover.no_three_collinear _ hx,
    f.witness_mem D.normalizedCover.no_three_collinear _ hy⟩

theorem common_wedge {p x : Fin D.m} (hp : p∈D.interiorSites) (hx : x∈D.interiorSites)
    (hpx : VoronoiAdjacent D.center p x)
    (honly : ∀ y, y∈D.interiorSites → VoronoiAdjacent D.center x y → VoronoiAdjacent D.center p y → False) :
    Nonempty (LeafWedge D p x) := by
  have _ := hx
  have h₂ := interior_pair_faces_card D.normalizedCover (Finset.mem_sdiff.mp hp).2 hpx
  change (edgeFaces D p x).card=2 at h₂
  obtain ⟨f,g,hfg,hset⟩ := Finset.card_eq_two.mp h₂
  have hf : f∈edgeFaces D p x := by rw [hset]; simp
  have hg : g∈edgeFaces D p x := by rw [hset]; simp
  obtain ⟨hpf,hxf⟩ := (Finset.mem_filter.mp hf).2
  obtain ⟨hpg,hxg⟩ := (Finset.mem_filter.mp hg).2
  obtain ⟨a,haf,hap,hax⟩ := face_exists_third_label f p x
  obtain ⟨b,hbg,hbp,hbx⟩ := face_exists_third_label g p x
  have index (z : Fin D.m) (t : D.Face) (hz : z∈t.val) (hx' : x∈t.val) (hp' : p∈t.val)
      (hzp : z≠p) (hzx : z≠x) : ∃ j, D.boundary.owner j=z := by
    apply (D.boundary.owner_range z).mp
    by_contra hni
    exact honly z (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hni⟩)
      (edge_of_face D t hzx.symm hx' hz) (edge_of_face D t hzp.symm hp' hz)
  obtain ⟨i,hi⟩ := index a f haf hxf hpf hap hax
  obtain ⟨j,hj⟩ := index b g hbg hxg hpg hbp hbx
  have hf' := face_vertices_of_three D.normalizedCover f hpx.1 hap.symm hax.symm hpf hxf haf
  have hg' := face_vertices_of_three D.normalizedCover g hpx.1 hbp.symm hbx.symm hpg hxg hbg
  have hab : i≠j := by
    intro he
    have h : a=b := hi.symm.trans ((congrArg D.boundary.owner he).trans hj)
    apply hfg
    apply Subtype.ext
    rw [hf',hg',h]
  refine ⟨⟨i,j,hab,f,g,hfg,by rwa [hi],by rwa [hj],?_,?_⟩⟩
  · rw [hi]
    exact edge_of_face D f hap haf hpf
  · rw [hj]
    exact edge_of_face D g hbp.symm hpg hbg

theorem leaf_wedge {p x : Fin D.m} (hp : p∈D.interiorSites) (hx : x∈D.interiorSites)
    (hpx : VoronoiAdjacent D.center p x)
    (honly : ∀ y, y∈D.interiorSites → VoronoiAdjacent D.center x y → y=p) :
    Nonempty (LeafWedge D p x) :=
  common_wedge D hp hx hpx (fun t ht e e' => e'.1 (honly t ht e).symm)

def LeafWedge.reverse {p x : Fin D.m} (W : LeafWedge D p x) : LeafWedge D p x :=
  ⟨W.b,W.a,W.different.symm,W.g,W.f,W.fg.symm,W.g_labels,W.f_labels,W.right.symm,W.left.symm⟩

theorem shorter_order (a b : Fin D.B) (hab : a≠b) (hn : D.B≤18) :
    (∃ k, 0<k ∧ k≤9 ∧ k<D.B ∧ path D a k=b) ∨
    (∃ k, 0<k ∧ k≤9 ∧ k<D.B ∧ path D b k=a) := by
  have hneq : a.val≠b.val := fun h=>hab (Fin.ext h)
  have diff (i j : Fin D.B) (hi : i.val<j.val) :
      path D i (j.val-i.val)=j ∧ path D j (D.B-(j.val-i.val))=i := by
    constructor
    · apply Fin.ext
      rw [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,
        show i.val+(j.val-i.val)=j.val by omega,Nat.mod_eq_of_lt j.isLt]
    · apply Fin.ext
      rw [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,
        show j.val+(D.B-(j.val-i.val))=i.val+D.B by have := j.isLt; omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
  rcases lt_or_gt_of_ne hneq with h | h
  · obtain ⟨u,v⟩ := diff a b h
    by_cases hs : b.val-a.val≤9
    · exact Or.inl ⟨_,by omega,hs,by have := b.isLt; omega,u⟩
    · exact Or.inr ⟨_,by have := b.isLt; omega,by omega,by omega,v⟩
  · obtain ⟨u,v⟩ := diff b a h
    by_cases hs : a.val-b.val≤9
    · exact Or.inr ⟨_,by omega,hs,by have := a.isLt; omega,u⟩
    · exact Or.inl ⟨_,by have := a.isLt; omega,by omega,by omega,v⟩

/-- Extract a short outer arc and its actual two-edge separator from an arbitrary leaf.
No presumed order of the two third labels is needed. -/
theorem oriented_leaf_wedge {p x : Fin D.m} (W : LeafWedge D p x) (hB : D.B≤18) :
    ∃ (V : LeafWedge D p x) (k : ℕ), 0<k ∧ k≤9 ∧ k<D.B ∧ path D V.a k=V.b := by
  rcases shorter_order D W.a W.b W.different hB with ⟨k,h₀,h₁,h₂,h₃⟩ | ⟨k,h₀,h₁,h₂,h₃⟩
  · exact ⟨W,k,h₀,h₁,h₂,h₃⟩
  · exact ⟨LeafWedge.reverse D W,k,h₀,h₁,h₂,h₃⟩

private theorem leaf_spoke_zero {p x : Fin D.m} (W : LeafWedge D p x)
    (hp : p∈D.interiorSites) (hx : x∈D.interiorSites) (hpx : p≠x)
    {k : ℕ} (hb : path D W.a k=W.b)
    (P : Bridge D W.a (path D W.a k)) (hm : P.middle=p)
    (e : Edge D.center) (he : p∈e.val) :
    capChain D P e + faceBoundary W.f e + faceBoundary W.g e=0 := by
  have hpo (i : Fin D.B) : p≠D.boundary.owner i := by
    intro h; exact (Finset.mem_sdiff.mp hp).2 (h ▸ D.boundary.owner_boundary i)
  have hxo (i : Fin D.B) : x≠D.boundary.owner i := by
    intro h; exact (Finset.mem_sdiff.mp hx).2 (h ▸ D.boundary.owner_boundary i)
  have hab : D.boundary.owner W.a ≠ D.boundary.owner W.b :=
    D.boundary.owner_injective.ne W.different
  have hout : arcChain D W.a k e=0 := by
    simp only [arcChain,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro t _
    apply ite_eq_right
    intro h
    rw [h] at he
    rcases Finset.mem_insert.mp he with h | h
    · exact hpo _ h
    · exact hpo _ (Finset.mem_singleton.mp h)
  have hpair : ∃ u, u≠p ∧ e.val={p,u} := by
    rw [e.val_eq] at he
    rcases Finset.mem_insert.mp he with h | h
    · exact ⟨e.dst,by simpa only [h] using e.src_ne_dst.symm,by rw [h,e.val_eq]⟩
    · have hh := Finset.mem_singleton.mp h
      exact ⟨e.src,by simpa only [hh] using e.src_ne_dst,by rw [hh,e.val_eq]; exact Finset.pair_comm _ _⟩
  obtain ⟨u,hup,heu⟩ := hpair
  have eq_left : e=edgeOfAdjacent P.left.symm ↔ u=D.boundary.owner W.a := by
    rw [Subtype.ext_iff,heu]
    change {p,u}={P.middle,D.boundary.owner W.a} ↔ _
    rw [hm]
    constructor
    · intro h
      have hu : u∈({p,D.boundary.owner W.a}:Finset _) := by rw [←h]; simp
      simpa [hup] using hu
    · rintro rfl; rfl
  have eq_right : e=edgeOfAdjacent P.right.symm ↔ u=D.boundary.owner W.b := by
    rw [Subtype.ext_iff,heu]
    change {p,u}={D.boundary.owner (path D W.a k),P.middle} ↔ _
    rw [hm,hb,Finset.pair_comm (D.boundary.owner W.b) p]
    constructor
    · intro h
      have hu : u∈({p,D.boundary.owner W.b}:Finset _) := by rw [←h]; simp
      simpa [hup] using hu
    · rintro rfl; rfl
  change (arcChain D W.a k e+atom _ e+atom _ e)+_+_=0
  rw [hout]
  simp only [atom,eq_left,eq_right,faceBoundary,touch,heu,W.f_labels,W.g_labels,
    Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_insert,Finset.mem_singleton]
  by_cases h₁ : u=x <;> by_cases h₂ : u=D.boundary.owner W.a <;> by_cases h₃ : u=D.boundary.owner W.b
  all_goals
    first
    | exact False.elim (hxo _ (h₁.symm.trans h₂))
    | exact False.elim (hxo _ (h₁.symm.trans h₃))
    | exact False.elim (hab (h₂.symm.trans h₃))
    | simp_all [hab.symm,(hpo W.a).symm,(hpo W.b).symm,(hxo W.a).symm,(hxo W.b).symm]

def corrected {p x : Fin D.m} (W : LeafWedge D p x) {k : ℕ}
    (P : Bridge D W.a (path D W.a k)) (f : D.Face) : ZMod 2 :=
  coefficients D P f + (if f=W.f then 1 else 0) + (if f=W.g then 1 else 0)

private theorem corrected_zero {p x : Fin D.m} (W : LeafWedge D p x)
    (hp : p∈D.interiorSites) (hx : x∈D.interiorSites) (hpx : p≠x)
    {k : ℕ} (hb : path D W.a k=W.b)
    (P : Bridge D W.a (path D W.a k)) (hm : P.middle=p)
    (e : Edge D.center) (he : p∈e.val) : edgeCoefficient (corrected D W P) e=0 := by
  have hh : edgeCoefficient (corrected D W P) e = edgeCoefficient (coefficients D P) e +
      faceBoundary W.f e + faceBoundary W.g e := by
    simp [edgeCoefficient,corrected,add_mul,ite_mul,Finset.sum_add_distrib]
  rw [hh,cap_edge D P]
  exact leaf_spoke_zero D W hp hx hpx hb P hm e he

private theorem constant_at_parent {p x : Fin D.m} (W : LeafWedge D p x)
    (hp : p∈D.interiorSites) (hx : x∈D.interiorSites) (hpx : p≠x)
    {k : ℕ} (hb : path D W.a k=W.b)
    (P : Bridge D W.a (path D W.a k)) (hm : P.middle=p)
    {f g : D.Face} (hf : p∈f.val) (hg : p∈g.val) :
    corrected D W P f=corrected D W P g := by
  let c := corrected D W P
  have hh := corrected_zero D W hp hx hpx hb P hm
  have hbin (a : ZMod 2) : a=0 ∨ a=1 := by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_cases h : c f=0
  · exact h.trans (incident_faces_zero_of_one_zero D.normalizedCover c p hh f hf h g hg).symm
  by_cases h' : c g=0
  · exact ((h (incident_faces_zero_of_one_zero D.normalizedCover c p hh g hg h' f hf))).elim
  exact ((hbin _).resolve_left h).trans ((hbin _).resolve_left h').symm

theorem leaf_inside {p x : Fin D.m} (W : LeafWedge D p x)
    (hp : p∈D.interiorSites) (hx : x∈D.interiorSites) (hpx : p≠x)
    {k : ℕ} (h₀ : 0<k) (hk : k≤9) (hb : path D W.a k=W.b)
    (P : Bridge D W.a (path D W.a k)) (hm : P.middle=p)
    (hB : 16≤D.B ∧ D.B≤18) (hN : D.m≤30) (hU : D.rho<upperRadius)
    {y z : Fin D.m} (hy : y∈D.interiorSites) (hz : z∈D.interiorSites)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hpy : VoronoiAdjacent D.center p y) (hpz : VoronoiAdjacent D.center p z) :
    x∈insideSites D P := by
  by_contra hno
  have hmp : x≠P.middle := by rw [hm]; exact hpx.symm
  have hpf : p∈W.f.val := by rw [W.f_labels]; simp
  have hxf : x∈W.f.val := by rw [W.f_labels]; simp
  have hc : coefficients D P W.f=0 := by
    by_contra hh
    exact hno (Finset.mem_filter.mpr ⟨hx,hmp,W.f,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hh⟩,hxf⟩)
  have hshift : corrected D W P W.f=1 := by simp [corrected,hc,W.fg]
  have others (u : Fin D.m) (hu : u∈D.interiorSites) (hxu : x≠u)
      (hpu : VoronoiAdjacent D.center p u) : u∈insideSites D P := by
    obtain ⟨f,hfp,hfu⟩ := neighbor_has_face D.normalizedCover (Finset.mem_sdiff.mp hp).2
      (mem_neighbors.mpr hpu)
    have hnot (t : Fin D.B) : u∉({p,x,D.boundary.owner t} : Finset (Fin D.m)) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (h|h|h)
      · exact hpu.1 h.symm
      · exact hxu h.symm
      · exact (Finset.mem_sdiff.mp hu).2 (h ▸ D.boundary.owner_boundary t)
    have hff : f≠W.f := by intro h; rw [h,W.f_labels] at hfu; exact hnot _ hfu
    have hfg : f≠W.g := by intro h; rw [h,W.g_labels] at hfu; exact hnot _ hfu
    have hc' := (constant_at_parent D W hp hx hpx hb P hm hfp hpf).trans hshift
    simp only [corrected,ite_eq_right hff,ite_eq_right hfg,add_zero] at hc'
    exact Finset.mem_filter.mpr ⟨hu,(by rw [hm]; exact hpu.1.symm),f,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by rw [hc']; decide⟩,hfu⟩
  have hsize := actual_capacity D (l:=D.B-k) (by omega) h₀ (by omega) hB hN P hU
  exact hyz (Finset.card_le_one_iff.mp hsize (others y hy hxy hpy) (others z hz hxz hpz))

/-- At the parent, the selected side contains only the two original faces on the
leaf spoke. This controls intersections even for leaves with a common parent. -/
theorem leaf_parent_star {p x : Fin D.m} (W : LeafWedge D p x)
    (hp : p∈D.interiorSites) (hx : x∈D.interiorSites) (hpx : p≠x)
    {k : ℕ} (hb : path D W.a k=W.b)
    (P : Bridge D W.a (path D W.a k)) (hm : P.middle=p) (hin : x∈insideSites D P)
    {t : D.Face} (ht : t∈capFaces D P) (hpt : p∈t.val) : x∈t.val := by
  have hpf : p∈W.f.val := by rw [W.f_labels]; simp
  have hxf : x∈W.f.val := by rw [W.f_labels]; simp
  have hnon := (Finset.mem_filter.mp (inside_star D P hin W.f hxf)).2
  have hbin (a : ZMod 2) : a=0 ∨ a=1 := by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcf : coefficients D P W.f=1 := (hbin _).resolve_left hnon
  have hz : corrected D W P W.f=0 := by
    simp [corrected,hcf,W.fg]
  by_cases htf : t=W.f
  · exact htf ▸ hxf
  by_cases htg : t=W.g
  · rw [htg,W.g_labels]; simp
  have H := (constant_at_parent D W hp hx hpx hb P hm hpt hpf).trans hz
  exact ((Finset.mem_filter.mp ht).2 (by simpa [corrected,htf,htg] using H)).elim

/-- A genuine leaf whose parent has two other distinct nonowner neighbors has a tight
short cap. Its two true external labels and the orientation of the cap are constructed
from the original two faces. The cap contains exactly this one nonowner. -/
theorem leaf_cap {p x : Fin D.m} (hp : p∈D.interiorSites) (hx : x∈D.interiorSites)
    (hpx : VoronoiAdjacent D.center p x)
    (honly : ∀ y, y∈D.interiorSites → VoronoiAdjacent D.center x y → y=p)
    (hB : 16≤D.B ∧ D.B≤18) (hN : D.m≤30) (hU : D.rho<upperRadius)
    {y z : Fin D.m} (hy : y∈D.interiorSites) (hz : z∈D.interiorSites)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hpy : VoronoiAdjacent D.center p y) (hpz : VoronoiAdjacent D.center p z) :
    ∃ (W : LeafWedge D p x) (k : ℕ) (P : Bridge D W.a (path D W.a k)),
      P.middle=p ∧ path D W.a k=W.b ∧ (k=2 ∨ k=3) ∧ insideSites D P={x} := by
  obtain ⟨W⟩ := leaf_wedge D hp hx hpx honly
  obtain ⟨W,k,h₀,h₉,hk,hb⟩ := oriented_leaf_wedge D W hB.2
  let P : Bridge D W.a (path D W.a k) := ⟨p,hp,W.left,by rw [hb]; exact W.right⟩
  have hin := leaf_inside D W hp hx hpx.1 h₀ h₉ hb P rfl hB hN hU hy hz hxy hxz hyz hpy hpz
  have H := large_cap_counts D (l:=D.B-k) (by omega) (by omega) hB hN P hU
  have hsize := actual_capacity D (l:=D.B-k) (by omega) h₀ (by omega) hB hN P hU
  have heq : insideSites D P={x} := by
    ext t
    simp only [Finset.mem_singleton]
    exact ⟨fun ht => Finset.card_le_one_iff.mp hsize ht hin, fun h=>by rw [h]; exact hin⟩
  have hn : k≠1 := by rintro rfl; have hf := one_step_capacity D P; rw [heq,Finset.card_singleton] at hf; omega
  have hn' : k≠4 := by intro h; have hf := H.2.1 h; rw [heq,Finset.card_singleton] at hf; omega
  exact ⟨W,k,P,rfl,hb,by omega,heq⟩

/-- Degree-one nonowner with two independent nonowner spokes on its parent.
All indices belong to the original lattice of Voronoi adjacencies. -/
structure PhysicalLeaf (p x : Fin D.m) : Prop where
  parent_mem : p∈D.interiorSites
  leaf_mem : x∈D.interiorSites
  spoke : VoronoiAdjacent D.center p x
  only_neighbor : ∀ y, y∈D.interiorSites → VoronoiAdjacent D.center x y → y=p
  others : ∃ y∈D.interiorSites, ∃ z∈D.interiorSites,
    x≠y ∧ x≠z ∧ y≠z ∧ VoronoiAdjacent D.center p y ∧ VoronoiAdjacent D.center p z

theorem actual_leaf_cap {p x : Fin D.m} (L : PhysicalLeaf D p x)
    (hB : 16≤D.B ∧ D.B≤18) (hN : D.m≤30) (hU : D.rho<upperRadius) :
    ∃ (W : LeafWedge D p x) (k : ℕ) (P : Bridge D W.a (path D W.a k)),
      P.middle=p ∧ path D W.a k=W.b ∧ (k=2 ∨ k=3) ∧ insideSites D P={x} := by
  obtain ⟨y,hy,z,hz,hxy,hxz,hyz,hpy,hpz⟩ := L.others
  exact leaf_cap D L.parent_mem L.leaf_mem L.spoke L.only_neighbor hB hN hU hy hz hxy hxz hyz hpy hpz

end
end DiskCovering.N30.Lower.Classification.ShortCaps
