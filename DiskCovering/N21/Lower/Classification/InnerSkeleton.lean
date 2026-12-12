module

public import DiskCovering.N21.Lower.Classification.OriginCarrier
public import DiskCovering.N21.Lower.Classification.SmallCorePaths
public import DiskCovering.Geometry.CentralPatch.CentralPatchLink

@[expose] public section

/-!
The actual inner graph is connected after deletion of any one vertex.
This is obtained from the selected physical cycle, the exact inner count,
and (when present) the two real neighbors of the origin-covering label.
The finite route certificate is mapped once to the original site graph.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.CentralPatch.CentralPatchLink Geometry.CentralPatch.CentralBarrier
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)

structure InnerSkeleton where
  hasExtra : Bool
  extra : Fin D.m
  left : Fin C.cycle.length
  right : Fin C.cycle.length
  distinct : left≠right
  extra_inner : hasExtra=true → extra∈D.interiorSites
  extra_off : hasExtra=true → extra∉C.vertices
  adjacent_left : hasExtra=true → VoronoiAdjacent D.center extra (C.cycle.vertex left)
  adjacent_right : hasExtra=true → VoronoiAdjacent D.center extra (C.cycle.vertex right)
  span : D.interiorSites=if hasExtra then insert extra C.vertices else C.vertices

namespace InnerSkeleton

variable {C} (S : C.InnerSkeleton)

def label (t : ℕ) : Fin D.m :=
  if ht : t<C.cycle.length then C.cycle.vertex ⟨t,ht⟩ else S.extra

theorem label_cycle (i : Fin C.cycle.length) : S.label i.val=C.cycle.vertex i := by
  simp [label,i.isLt]

theorem label_extra : S.label C.cycle.length=S.extra := by simp [label]

theorem active_mem (t : ℕ) (ht : DiskCovering.N21.Lower.Classification.SmallCorePaths.active C.cycle.length S.hasExtra t=true) :
    S.label t∈D.interiorSites := by
  have hh : t<C.cycle.length ∨ (S.hasExtra=true ∧ t=C.cycle.length) := by
    simpa [DiskCovering.N21.Lower.Classification.SmallCorePaths.active] using ht
  rcases hh with hh | ⟨he,rfl⟩
  · rw [label,dite_eq_left hh]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,C.vertex_is_interior _⟩
  · rw [S.label_extra]
    exact S.extra_inner he

theorem label_surjective {v : Fin D.m} (hv : v∈D.interiorSites) :
    ∃ t, DiskCovering.N21.Lower.Classification.SmallCorePaths.active C.cycle.length S.hasExtra t=true ∧ S.label t=v := by
  rw [S.span] at hv
  cases he : S.hasExtra with
  | false =>
    simp only [he,Bool.false_eq_true,ite_false] at hv
    obtain ⟨i,rfl⟩ := (C.mem_vertices v).mp hv
    exact ⟨i.val,by simp [DiskCovering.N21.Lower.Classification.SmallCorePaths.active,i.isLt],S.label_cycle i⟩
  | true =>
    simp only [he,ite_true] at hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ⟨C.cycle.length,by simp [DiskCovering.N21.Lower.Classification.SmallCorePaths.active],S.label_extra⟩
    · obtain ⟨i,rfl⟩ := (C.mem_vertices v).mp hv
      exact ⟨i.val,by simp [DiskCovering.N21.Lower.Classification.SmallCorePaths.active,i.isLt],S.label_cycle i⟩

theorem label_injective_active {u v : ℕ}
    (hu : DiskCovering.N21.Lower.Classification.SmallCorePaths.active C.cycle.length S.hasExtra u=true)
    (hv : DiskCovering.N21.Lower.Classification.SmallCorePaths.active C.cycle.length S.hasExtra v=true)
    (he : S.label u=S.label v) : u=v := by
  have hu' : u<C.cycle.length ∨ (S.hasExtra=true ∧ u=C.cycle.length) := by
    simpa [DiskCovering.N21.Lower.Classification.SmallCorePaths.active] using hu
  have hv' : v<C.cycle.length ∨ (S.hasExtra=true ∧ v=C.cycle.length) := by
    simpa [DiskCovering.N21.Lower.Classification.SmallCorePaths.active] using hv
  rcases hu' with hu' | ⟨huE,rfl⟩ <;> rcases hv' with hv' | ⟨hvE,rfl⟩
  · simp only [label,dite_eq_left hu',dite_eq_left hv'] at he
    exact congrArg Fin.val (C.cycle.vertex_injective he)
  · rw [S.label_extra,label,dite_eq_left hu'] at he
    exact False.elim (S.extra_off hvE ((C.mem_vertices _).mpr ⟨⟨u,hu'⟩,he⟩))
  · rw [S.label_extra,label,dite_eq_left hv'] at he
    exact False.elim (S.extra_off huE ((C.mem_vertices _).mpr ⟨⟨v,hv'⟩,he.symm⟩))
  · rfl

theorem cycle_adjacent (i : Fin C.cycle.length) :
    VoronoiAdjacent D.center (C.cycle.vertex i)
      (C.cycle.vertex (finRotate C.cycle.length i)) :=
  (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_actual_edge D) _ (C.cycle.edge_mem i)

theorem adjacent_transport (u v : ℕ)
    (h : DiskCovering.N21.Lower.Classification.SmallCorePaths.adjacent C.cycle.length S.hasExtra
      S.left.val S.right.val u v=true) :
    VoronoiAdjacent D.center (S.label u) (S.label v) := by
  have hh : u≠v ∧ ((u<C.cycle.length ∧ v<C.cycle.length ∧
      (v=(u+1)%C.cycle.length ∨ u=(v+1)%C.cycle.length)) ∨
      (S.hasExtra=true ∧ ((u=C.cycle.length ∧ (v=S.left.val ∨ v=S.right.val)) ∨
        (v=C.cycle.length ∧ (u=S.left.val ∨ u=S.right.val))))) := by
    simpa [DiskCovering.N21.Lower.Classification.SmallCorePaths.adjacent] using h
  rcases hh.2 with ⟨hu,hv,hstep⟩ | ⟨he,hstep⟩
  · have one {x y : ℕ} (hx : x<C.cycle.length) (hy : y<C.cycle.length)
        (hxy : y=(x+1)%C.cycle.length) :
        VoronoiAdjacent D.center (S.label x) (S.label y) := by
      have hrot : finRotate C.cycle.length (⟨x,hx⟩ : Fin C.cycle.length)=⟨y,hy⟩ := by
        apply Fin.ext
        rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
        exact hxy.symm
      have ha := cycle_adjacent (C := C) ⟨x,hx⟩
      rw [hrot] at ha
      simpa [label,hx,hy] using ha
    rcases hstep with hstep | hstep
    · exact one hu hv hstep
    · exact SimpleGraph.Adj.symm (G:=siteGraph D.center) (one hv hu hstep)
  · rcases hstep with ⟨rfl,hv⟩ | ⟨rfl,hu⟩
    · rw [S.label_extra]
      rcases hv with rfl | rfl
      · rw [S.label_cycle]
        exact S.adjacent_left he
      · rw [S.label_cycle]
        exact S.adjacent_right he
    · rw [S.label_extra]
      rcases hu with rfl | rfl
      · rw [S.label_cycle]
        exact SimpleGraph.Adj.symm (G:=siteGraph D.center) (S.adjacent_left he)
      · rw [S.label_cycle]
        exact SimpleGraph.Adj.symm (G:=siteGraph D.center) (S.adjacent_right he)

include S in
theorem avoiding_walk (hsize : C.cycle.length=6 ∨ C.cycle.length=7 ∨ C.cycle.length=8)
    {s x y : Fin D.m} (hs : s∈D.interiorSites) (hx : x∈D.interiorSites)
    (hy : y∈D.interiorSites) (hxs : x≠s) (hys : y≠s) :
    ∃ p : (siteGraph D.center).Walk x y,
      (∀ z∈p.support, z∈D.interiorSites) ∧ s∉p.support := by
  obtain ⟨ss,hss,ess⟩ := S.label_surjective hs
  obtain ⟨xx,hxx,exx⟩ := S.label_surjective hx
  obtain ⟨yy,hyy,eyy⟩ := S.label_surjective hy
  have hxss : xx≠ss := by intro he; exact hxs (exx.symm.trans ((congrArg S.label he).trans ess))
  have hyss : yy≠ss := by intro he; exact hys (eyy.symm.trans ((congrArg S.label he).trans ess))
  have hab : S.left.val≠S.right.val := by intro he; exact S.distinct (Fin.ext he)
  obtain ⟨p,hp⟩ := DiskCovering.N21.Lower.Classification.SmallCorePaths.route_sound (siteGraph D.center) S.label
    C.cycle.length S.hasExtra S.left.val S.right.val ss xx yy
    ⟨hsize,S.left.isLt,S.right.isLt,hab,hss,hxx,hyy,hxss,hyss⟩ S.adjacent_transport
  have hin : ∀ z∈p.support, z∈D.interiorSites := by
    intro z hz
    obtain ⟨t,ht,_,rfl⟩ := hp z hz
    exact S.active_mem t ht
  have hout : s∉p.support := by
    intro hs'
    obtain ⟨t,ht,hts,he⟩ := hp s hs'
    exact hts (S.label_injective_active ht hss (he.trans ess.symm))
  subst x
  subst y
  exact ⟨p,hin,hout⟩

include S in
theorem connected_walk (hsize : C.cycle.length=6 ∨ C.cycle.length=7 ∨ C.cycle.length=8)
    {x y : Fin D.m} (hx : x∈D.interiorSites) (hy : y∈D.interiorSites) :
    ∃ p : (siteGraph D.center).Walk x y, ∀ z∈p.support, z∈D.interiorSites := by
  have hthird : ∃ s∈D.interiorSites, s≠x ∧ s≠y := by
    by_contra! hn
    have hsub : D.interiorSites⊆{x,y} := by
      intro s hs
      by_cases hsx : s=x
      · simp [hsx]
      · simp [hn s hs hsx]
    have hcard := Finset.card_le_card hsub
    have htwo : ({x,y} : Finset (Fin D.m)).card≤2 := by
      by_cases hxy : x=y <;> simp [hxy]
    have hlen := C.length_le_interior_sites
    have hthree := C.three_le_length
    omega
  obtain ⟨s,hs,hsx,hsy⟩ := hthird
  obtain ⟨p,hp,_⟩ := S.avoiding_walk hsize hs hx hy hsx.symm hsy.symm
  exact ⟨p,hp⟩

include S in
/-- Connected restricted links follow from actual same-patch F₂ fillings.
The only path premise has just been constructed from the physical core. -/
theorem inner_link_reachable
    (hsize : C.cycle.length=6 ∨ C.cycle.length=7 ∨ C.cycle.length=8)
    {v a b : Fin D.m} (hv : v∈D.interiorSites) (ha : a∈D.interiorSites)
    (hb : b∈D.interiorSites) (hva : VoronoiAdjacent D.center v a)
    (hvb : VoronoiAdjacent D.center v b) :
    (link D.center D.interiorSites v).Reachable a b := by
  obtain ⟨p,hp,havoid⟩ := S.avoiding_walk hsize hv ha hb hva.1.symm hvb.1.symm
  apply reachable_of_avoiding_path D.normalizedCover D.interiorSites
    (by intro i hi; exact hi) ?_ hv ha hb hva hvb p hp havoid
  intro i hi
  exact (Finset.mem_sdiff.mp hi).1

include S in
theorem another_inner_neighbor
    (hsize : C.cycle.length=6 ∨ C.cycle.length=7 ∨ C.cycle.length=8)
    {v a : Fin D.m} (hv : v∈D.interiorSites) (ha : a∈D.interiorSites)
    (hva : VoronoiAdjacent D.center v a) :
    ∃ b∈D.interiorSites, b≠a ∧ VoronoiAdjacent D.center v b := by
  have hthird : ∃ w∈D.interiorSites, w≠v ∧ w≠a := by
    by_contra! hn
    have hsub : D.interiorSites⊆{v,a} := by
      intro w hw
      by_cases hwv : w=v
      · simp [hwv]
      · simp [hn w hw hwv]
    have hc := Finset.card_le_card hsub
    have hpair : ({v,a} : Finset (Fin D.m)).card=2 := by simp [hva.1]
    rw [hpair] at hc
    have hlen := C.length_le_interior_sites
    have hthree := C.three_le_length
    omega
  obtain ⟨w,hw,hwv,hwa⟩ := hthird
  obtain ⟨p,hpQ,hpa⟩ := S.avoiding_walk hsize ha hv hw hva.1 hwa
  obtain ⟨b,hvb,q,hp⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hwv.symm p
  rw [hp] at hpQ hpa
  refine ⟨b,hpQ b (by simp),?_,hvb⟩
  intro hba
  apply hpa
  change a∈v::q.support
  exact List.mem_cons.mpr (Or.inr (by simpa [hba] using q.start_mem_support))

include S in
theorem inner_edge_has_face
    (hsize : C.cycle.length=6 ∨ C.cycle.length=7 ∨ C.cycle.length=8)
    {v a : Fin D.m} (hv : v∈D.interiorSites) (ha : a∈D.interiorSites)
    (hva : VoronoiAdjacent D.center v a) :
    ∃ f : D.Face, v∈f.val ∧ a∈f.val ∧ f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) := by
  obtain ⟨b,hb,hba,hvb⟩ := S.another_inner_neighbor hsize hv ha hva
  obtain ⟨p⟩ := S.inner_link_reachable hsize hv ha hb hva hvb
  obtain ⟨t,hat,q,hp⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hba.symm p
  obtain ⟨_,_,_,f,hvf,haf,_,hfI⟩ := hat
  refine ⟨f,hvf,haf,((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) f).mpr ?_⟩
  intro i hi
  exact (Finset.mem_sdiff.mp (hfI hi)).2

end InnerSkeleton

def skeleton_of_all_inner (hcount : D.I=C.cycle.length) : C.InnerSkeleton where
  hasExtra:=false
  extra:=C.cycle.vertex ⟨0,C.cycle.length_pos⟩
  left:=⟨0,C.cycle.length_pos⟩
  right:=⟨1,by have h:=C.three_le_length; omega⟩
  distinct:=by intro he; have hh:=congrArg Fin.val he; norm_num at hh
  extra_inner:=by simp
  extra_off:=by simp
  adjacent_left:=by simp
  adjacent_right:=by simp
  span:=by simpa using (C.vertices_eq_interior hcount).symm

def skeleton_of_extra (hcount : D.I=C.cycle.length+1) (A : C.ExtraOriginSite) :
    C.InnerSkeleton where
  hasExtra:=true
  extra:=A.site
  left:=A.left
  right:=A.right
  distinct:=A.distinct
  extra_inner:=fun _=>A.inner
  extra_off:=fun _=>A.off
  adjacent_left:=fun _=>A.adjacent_left
  adjacent_right:=fun _=>A.adjacent_right
  span:=by simpa using C.interior_eq_insert_extra hcount A.inner A.off

/-- Exhaustive physical graph input for the remaining three B layers. -/
theorem inner_skeleton_exists (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) :
    (C.cycle.length=6 ∨ C.cycle.length=7 ∨ C.cycle.length=8) ∧
      Nonempty C.InnerSkeleton := by
  rcases hB with hB | hB | hB
  · obtain ⟨hk,_,hI,_⟩ := C.b12_exact_resources hR hB
    obtain ⟨A⟩ := C.b12_extra_origin_site hR hB
    exact ⟨Or.inr (Or.inr hk),⟨C.skeleton_of_extra (by omega) A⟩⟩
  · have hI := (C.b13_exact_counts hR hB).1
    rcases C.b13_resource_pairs hR hB with ⟨hk,_⟩ | ⟨hk,_⟩
    · obtain ⟨A⟩ := C.b13_seven_extra_origin_site hR hB hk
      exact ⟨Or.inr (Or.inl hk),⟨C.skeleton_of_extra (by omega) A⟩⟩
    · exact ⟨Or.inr (Or.inr hk),⟨C.skeleton_of_all_inner (by omega)⟩⟩
  · have hI := (C.b14_exact_counts hR hB).1
    rcases C.b14_resource_pairs hR hB with ⟨hk,_⟩ | ⟨hk,_⟩
    · obtain ⟨A⟩ := C.b14_six_extra_origin_site hR hB hk
      exact ⟨Or.inl hk,⟨C.skeleton_of_extra (by omega) A⟩⟩
    · exact ⟨Or.inr (Or.inl hk),⟨C.skeleton_of_all_inner (by omega)⟩⟩

include C in
theorem actual_inner_avoiding_walk (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)
    {s x y : Fin D.m} (hs : s∈D.interiorSites) (hx : x∈D.interiorSites)
    (hy : y∈D.interiorSites) (hxs : x≠s) (hys : y≠s) :
    ∃ p : (siteGraph D.center).Walk x y,
      (∀ z∈p.support, z∈D.interiorSites) ∧ s∉p.support := by
  obtain ⟨hsize,⟨S⟩⟩ := C.inner_skeleton_exists hR hB
  exact S.avoiding_walk hsize hs hx hy hxs hys

end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N21.Lower.Classification
