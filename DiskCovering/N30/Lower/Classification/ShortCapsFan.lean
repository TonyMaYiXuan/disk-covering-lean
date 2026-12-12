module

public import DiskCovering.N30.Lower.Classification.ShortCapsBlock
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- Three actual faces in the star of a parent along a triangular attachment. -/
structure TriangleWedge (p x y : Fin D.m) where
  a : Fin D.B
  b : Fin D.B
  different : a≠b
  f : D.Face
  g : D.Face
  t : D.Face
  gf : g≠f
  gt : g≠t
  ft : f≠t
  f_labels : f.val={p,x,D.boundary.owner a}
  g_labels : g.val={p,x,y}
  t_labels : t.val={p,y,D.boundary.owner b}
  left : VoronoiAdjacent D.center (D.boundary.owner a) p
  right : VoronoiAdjacent D.center p (D.boundary.owner b)

def TriangleWedge.reverse {p x y : Fin D.m} (W : TriangleWedge D p x y) : TriangleWedge D p y x :=
  ⟨W.b,W.a,W.different.symm,W.t,W.g,W.f,W.gt,W.gf,W.ft.symm,W.t_labels,
    by rw [W.g_labels,Finset.pair_comm x y],W.f_labels,W.right.symm,W.left.symm⟩

private theorem other_spoke_face {p x y : Fin D.m} (hp : p∈D.interiorSites)
    (px : VoronoiAdjacent D.center p x) (_py : VoronoiAdjacent D.center p y)
    (_xy : VoronoiAdjacent D.center x y)
    (avoid : ∀ z∈D.interiorSites,VoronoiAdjacent D.center p z → VoronoiAdjacent D.center x z → z=y)
    (g : D.Face) (hg : g.val={p,x,y}) :
    ∃ (i : Fin D.B) (f : D.Face), f≠g ∧ f.val={p,x,D.boundary.owner i} ∧
      VoronoiAdjacent D.center p (D.boundary.owner i) ∧ VoronoiAdjacent D.center x (D.boundary.owner i) := by
  let E := edgeFaces D p x
  have h₂ : E.card=2 := interior_pair_faces_card D.normalizedCover (Finset.mem_sdiff.mp hp).2 px
  have hge : g∈E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hg]; simp⟩
  obtain ⟨f,hfe,hfg⟩ : ∃ f∈E,f≠g := by
    by_contra! h
    have H : E⊆{g} := fun f hf=>Finset.mem_singleton.mpr (h f hf)
    have H' := Finset.card_le_card H
    simp [h₂] at H'
  obtain ⟨hpf,hxf⟩ := (Finset.mem_filter.mp hfe).2
  obtain ⟨z,hzf,hzp,hzx⟩ := face_exists_third_label f p x
  have H := face_vertices_of_three D.normalizedCover f px.1 hzp.symm hzx.symm hpf hxf hzf
  have pz := original_pair D hzp.symm hpf hzf
  have xz := original_pair D hzx.symm hxf hzf
  have hB : z∈unitBoundaryCells D.center := by
    by_contra hm
    have hz := avoid z (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hm⟩) pz xz
    exact hfg (Subtype.ext (by rw [H,hg,hz]))
  obtain ⟨i,hi⟩ := (D.boundary.owner_range z).mp hB
  exact ⟨i,f,hfg,by rwa [hi],hi ▸ pz,hi ▸ xz⟩

theorem triangle_wedge {p x y : Fin D.m} (hp : p∈D.interiorSites) (hx : x∈D.interiorSites)
    (_hy : y∈D.interiorSites) (px : VoronoiAdjacent D.center p x)
    (py : VoronoiAdjacent D.center p y) (xy : VoronoiAdjacent D.center x y)
    (onlyX : ∀ z∈D.interiorSites, VoronoiAdjacent D.center p z → VoronoiAdjacent D.center x z → z=y)
    (onlyY : ∀ z∈D.interiorSites, VoronoiAdjacent D.center p z → VoronoiAdjacent D.center y z → z=x) :
    Nonempty (TriangleWedge D p x y) := by
  obtain ⟨g,hg⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face D.normalizedCover
    D.prepared.private_points px xy py.symm
  obtain ⟨i,f,hfg,hf,hpi,hxi⟩ := other_spoke_face D hp px py xy onlyX g hg
  have hg' : g.val={p,y,x} := by rw [hg,Finset.pair_comm x y]
  obtain ⟨j,t,htg,ht,hpj,hyj⟩ := other_spoke_face D hp py px xy.symm onlyY g hg'
  have hij : i≠j := by
    rintro rfl
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent D.normalizedCover D.prepared.private_points px py hpi xy hxi hyj
  have hft : f≠t := by
    intro hh
    have hxf : x∈f.val := by rw [hf]; simp
    rw [hh,ht] at hxf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hxf
    rcases hxf with H|H|H
    · exact px.1 H.symm
    · exact xy.1 H
    · exact (Finset.mem_sdiff.mp hx).2 (H ▸ D.boundary.owner_boundary _)
  exact ⟨⟨i,j,hij,f,g,t,hfg.symm,htg.symm,hft,hf,hg,ht,hpi.symm,hpj⟩⟩

def fanShift {p x y : Fin D.m} (W : TriangleWedge D p x y) {k : ℕ}
    (P : Bridge D W.a (path D W.a k)) (f : D.Face) : ZMod 2 :=
  coefficients D P f+(if f=W.f then 1 else 0)+(if f=W.g then 1 else 0)+(if f=W.t then 1 else 0)

private theorem fan_zero {p x y : Fin D.m} (W : TriangleWedge D p x y)
    (hp : p∈D.interiorSites) (hx : x∈D.interiorSites) (hy : y∈D.interiorSites)
    (xy : x≠y) {k : ℕ} (eqb : path D W.a k=W.b) (P : Bridge D W.a (path D W.a k))
    (hm : P.middle=p) (e : Edge D.center) (hep : p∈e.val) : edgeCoefficient (fanShift D W P) e=0 := by
  have sum_eq : edgeCoefficient (fanShift D W P) e =
      capChain D P e+faceBoundary W.f e+faceBoundary W.g e+faceBoundary W.t e := by
    rw [←cap_edge D P]
    simp [edgeCoefficient,fanShift,add_mul,ite_mul,Finset.sum_add_distrib]
  rw [sum_eq]
  have no {v : Fin D.m} (hv : v∈D.interiorSites) (i : Fin D.B) : v≠D.boundary.owner i :=
    fun h=>(Finset.mem_sdiff.mp hv).2 (h ▸ D.boundary.owner_boundary _)
  have arc : arcChain D W.a k e=0 := by
    simp only [arcChain,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    apply ite_eq_right
    intro h; rw [h] at hep
    rcases Finset.mem_insert.mp hep with h | h
    · exact no hp _ h
    · exact no hp _ (Finset.mem_singleton.mp h)
  have other : ∃ u, u≠p ∧ e.val={p,u} := by
    rcases (e.mem_iff p).mp hep with h|h
    · exact ⟨e.dst,by simpa only [h] using e.src_ne_dst.symm,by rw [h,e.val_eq]⟩
    · exact ⟨e.src,by simpa only [h] using e.src_ne_dst,by rw [h,e.val_eq]; exact Finset.pair_comm _ _⟩
  obtain ⟨u,hup,hu⟩ := other
  have eq_pair (v : Fin D.m) : ({p,u}:Finset _)={p,v} ↔ u=v := by
    constructor
    · intro eq
      have h : u∈({p,v}:Finset _) := by rw [←eq]; simp
      simpa [hup] using h
    · rintro rfl; rfl
  have hl : e=edgeOfAdjacent P.left.symm ↔ u=D.boundary.owner W.a := by
    rw [Subtype.ext_iff,hu]
    change {p,u}={P.middle,D.boundary.owner W.a} ↔ _
    rw [hm,eq_pair]
  have hr : e=edgeOfAdjacent P.right.symm ↔ u=D.boundary.owner W.b := by
    rw [Subtype.ext_iff,hu]
    change {p,u}={D.boundary.owner (path D W.a k),P.middle} ↔ _
    rw [hm,eqb,Finset.pair_comm (D.boundary.owner W.b) p,eq_pair]
  change (arcChain D W.a k e+atom _ e+atom _ e)+_+_+_=0
  rw [arc]
  simp only [atom,hl,hr,faceBoundary,touch,hu,W.f_labels,W.g_labels,W.t_labels,
    Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_insert,Finset.mem_singleton]
  have hO := D.boundary.owner_injective.ne W.different
  have hxa := no hx W.a
  have hxb := no hx W.b
  have hya := no hy W.a
  have hyb := no hy W.b
  by_cases ex : u=x <;> by_cases ey : u=y <;> by_cases ea : u=D.boundary.owner W.a <;>
    by_cases eb : u=D.boundary.owner W.b
  all_goals
    first
    | exact False.elim (xy (ex.symm.trans ey))
    | exact False.elim (hxa (ex.symm.trans ea))
    | exact False.elim (hxb (ex.symm.trans eb))
    | exact False.elim (hya (ey.symm.trans ea))
    | exact False.elim (hyb (ey.symm.trans eb))
    | exact False.elim (hO (ea.symm.trans eb))
    | (simp [hup]; simp [ex, ey, ea, eb, xy, xy.symm, hO, hO.symm, hxa, hxa.symm, hxb, hxb.symm,
        hya, hya.symm, hyb, hyb.symm])

/-- The three consecutive parent faces cannot cut off an attached edge. A selected
central triangle contains both nonowners. With its coefficient zero, local F₂
propagation places both other parent neighbors on the short side instead. -/
private theorem three_fan_exit {p x y : Fin D.m} (W : TriangleWedge D p x y)
    (hp : p∈D.interiorSites) (hx : x∈D.interiorSites) (hy : y∈D.interiorSites)
    (px : p≠x) (py : p≠y) (xy : x≠y)
    {k : ℕ} (h₀ : 0<k) (hk : k≤9) (hB : 16≤D.B ∧ D.B≤18)
    (hN : D.m≤30) (hU : D.rho<upperRadius) (hb : path D W.a k=W.b)
    {u v : Fin D.m} (hu : u∈D.interiorSites) (hv : v∈D.interiorSites)
    (ux : u≠x) (uy : u≠y) (vx : v≠x) (vy : v≠y) (uv : u≠v)
    (pu : VoronoiAdjacent D.center p u) (pv : VoronoiAdjacent D.center p v) : False := by
  let P : Bridge D W.a (path D W.a k) := ⟨p,hp,W.left,hb ▸ W.right⟩
  have hC := actual_capacity D (l:=D.B-k) (by omega) h₀ (by omega) hB hN P hU
  have mem (z : Fin D.m) (hz : z∈D.interiorSites) (hzp : z≠p) (f : D.Face)
      (hf : coefficients D P f≠0) (hzf : z∈f.val) : z∈insideSites D P :=
    Finset.mem_filter.mpr ⟨hz,hzp,f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩,hzf⟩
  have hg0 : coefficients D P W.g=0 := by
    by_contra hg
    exact xy (Finset.card_le_one_iff.mp hC (mem x hx px.symm W.g hg (by rw [W.g_labels]; simp))
      (mem y hy py.symm W.g hg (by rw [W.g_labels]; simp)))
  have hg1 : fanShift D W P W.g=1 := by simp [fanShift,hg0,W.gf,W.gt]
  have hpg : p∈W.g.val := by rw [W.g_labels]; simp
  have other (z : Fin D.m) (hz : z∈D.interiorSites) (ex : z≠x) (ey : z≠y)
      (e : VoronoiAdjacent D.center p z) : z∈insideSites D P := by
    obtain ⟨f,hpf,hzf⟩ := neighbor_has_face D.normalizedCover (Finset.mem_sdiff.mp hp).2 (mem_neighbors.mpr e)
    have hO (i : Fin D.B) : z≠D.boundary.owner i := fun he=>(Finset.mem_sdiff.mp hz).2 (he ▸ D.boundary.owner_boundary i)
    have ff : f≠W.f := by intro h; rw [h,W.f_labels] at hzf; simp [e.1.symm,ex,hO] at hzf
    have fg : f≠W.g := by intro h; rw [h,W.g_labels] at hzf; simp [e.1.symm,ex,ey] at hzf
    have ft : f≠W.t := by intro h; rw [h,W.t_labels] at hzf; simp [e.1.symm,ey,hO] at hzf
    refine mem z hz e.1.symm f ?_ hzf
    intro hf
    have hz' : fanShift D W P f=0 := by simp [fanShift,hf,ff,fg,ft]
    have h := incident_faces_zero_of_one_zero D.normalizedCover (fanShift D W P) p
      (fan_zero D W hp hx hy xy hb P rfl) f hpf hz' W.g hpg
    rw [hg1] at h
    exact one_ne_zero h
  exact uv (Finset.card_le_one_iff.mp hC (other u hu ux uy pu) (other v hv vx vy pv))

theorem triangle_fan_exit {p x y : Fin D.m} (W : TriangleWedge D p x y)
    (hp : p∈D.interiorSites) (hx : x∈D.interiorSites) (hy : y∈D.interiorSites)
    (px : p≠x) (py : p≠y) (xy : x≠y)
    (hB : 16≤D.B ∧ D.B≤18) (hN : D.m≤30) (hU : D.rho<upperRadius)
    {u v : Fin D.m} (hu : u∈D.interiorSites) (hv : v∈D.interiorSites)
    (ux : u≠x) (uy : u≠y) (vx : v≠x) (vy : v≠y) (uv : u≠v)
    (pu : VoronoiAdjacent D.center p u) (pv : VoronoiAdjacent D.center p v) : False := by
  rcases shorter_order D W.a W.b W.different hB.2 with ⟨k,h₀,hk,_,hb⟩|⟨k,h₀,hk,_,hb⟩
  · exact three_fan_exit D W hp hx hy px py xy h₀ hk hB hN hU hb hu hv ux uy vx vy uv pu pv
  · exact three_fan_exit D (TriangleWedge.reverse D W) hp hy hx py px xy.symm h₀ hk hB hN hU hb
      hu hv uy ux vy vx uv pu pv

end
end DiskCovering.N30.Lower.Classification.ShortCaps
