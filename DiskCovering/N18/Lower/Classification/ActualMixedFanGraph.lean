module

public import DiskCovering.N18.Lower.Classification.ActualMixedConnected

@[expose] public section

/-!
The actual mixed faces at one circle vertex form a path.  This local
description gives fan words directly and avoids introducing an additional
annular embedding or proving a separate projection-winding theorem.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

theorem common_vertex_on_shared_edge (f g : Face P) (hfg : f≠g)
    {e : Sym2 (Vertex P)} (hf : incident P f e) (hg : incident P g e)
    {v : Vertex P} (hvf : v∈f.val) (hvg : v∈g.val) : v∈e := by
  by_contra hv
  obtain ⟨a,b⟩ := e
  have hfm := (pair_incident_iff P f a b).1 hf
  have hgm := (pair_incident_iff P g a b).1 hg
  have hva : a≠v := by intro h; subst a; exact hv (by simp)
  have hvb : b≠v := by intro h; subst b; exact hv (by simp)
  have hfeq := Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members f hfm.1 hva hvb
    hfm.2.1 hfm.2.2 hvf
  have hgeq := Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members g hgm.1 hva hvb
    hgm.2.1 hgm.2.2 hvg
  exact hfg (Subtype.ext (hfeq.trans hgeq.symm))

theorem BBI_neighbor_contains_inner (f : MixedFace P) (hf : ¬IsBII P f.val)
    {v : Vertex P} (hvf : v∈f.val.val) (hvi : v∈P.innerSites)
    {g : MixedFace P} (hfg : (mixedGraph P).Adj f g) : v∈g.val.val := by
  obtain ⟨_,e,hBI,hfe,hge⟩ := hfg
  obtain ⟨a,hai,b,hbo,rfl⟩ := hBI
  have ham := ((pair_incident_iff P f.val a b).1 hfe).2.1
  have hav : a=v := mixed_not_BII_inner_unique P f hf ham hvf hai hvi
  exact hav ▸ ((pair_incident_iff P g.val a b).1 hge).2.1

theorem BI_other_mixed_face (e : Sym2 (Vertex P)) (he : IsBI P e)
    (f : MixedFace P) (hfe : incident P f.val e) :
    ∃ g : MixedFace P, g≠f ∧ incident P g.val e ∧
      ∀ q : Face P, incident P q e → q=f.val ∨ q=g.val := by
  let fs := Finset.univ.filter (fun q : Face P => incident P q e)
  have hc : fs.card=2 := BI_incidence_two P e he ⟨f.val,hfe⟩
  have hfm : f.val∈fs := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfe⟩
  have hpos : 0<(fs.erase f.val).card := by
    rw [Finset.card_erase_of_mem hfm,hc]
    norm_num
  obtain ⟨q,hq⟩ := Finset.card_pos.mp hpos
  have hqf : q≠f.val := (Finset.mem_erase.mp hq).1
  have hqe : incident P q e := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2
  let g : MixedFace P := ⟨q,BI_incident_mixed P he hqe⟩
  refine ⟨g,fun h => hqf (congrArg Subtype.val h),hqe,?_⟩
  intro r hre
  have hpair := incidentFaces_eq_pair (incident P) hqf.symm hfe hqe
    (incident_card_le_two P e)
  have hr : r∈incidentFaces (incident P) e := by simp [incidentFaces,hre]
  rw [hpair] at hr
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hr

namespace RawInnerLabeling

variable (L : RawInnerLabeling P)

theorem circleSupport_vertices (i : Fin L.branch.k) :
    (L.circleSupport P i).val.val =
      {L.circle.vertex i,L.circle.vertex (finRotate L.branch.k i),
        P.boundary.owner (L.circleSupportDatum P i).guard} := by
  let q := L.circleSupportDatum P i
  have hb : P.boundary.owner q.guard∈P.diagram.toPreparedCover.boundaryOwners :=
    (P.boundary.owner_range _).2 ⟨q.guard,rfl⟩
  exact Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members q.face
    (L.circle_vertex_forward_ne P i)
    (inner_outer_ne P (L.circle_vertex_inner P i) hb)
    (inner_outer_ne P (L.circle_vertex_inner P (finRotate L.branch.k i)) hb)
    q.first_mem q.second_mem q.owner_mem

theorem circleSupport_inner_iff (i : Fin L.branch.k) (v : Vertex P) :
    v∈(L.circleSupport P i).val.val ∧ v∈P.innerSites ↔
      v=L.circle.vertex i ∨ v=L.circle.vertex (finRotate L.branch.k i) := by
  rw [L.circleSupport_vertices P i]
  constructor
  · rintro ⟨hmem,hinner⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim ((inner_iff_not_outer P _).1 hinner
        ((P.boundary.owner_range _).2 ⟨_,rfl⟩))
  · rintro (rfl | rfl)
    · exact ⟨by simp,L.circle_vertex_inner P i⟩
    · exact ⟨by simp,L.circle_vertex_inner P (finRotate L.branch.k i)⟩

theorem circle_forward_two_ne (i : Fin L.branch.k) :
    finRotate L.branch.k (finRotate L.branch.k i)≠i := by
  intro h
  have hv : (i.val+2)%L.branch.k=i.val := by
    have hh := congrArg Fin.val h
    simpa only [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Nat.mod_add_mod,
      Nat.add_assoc,show (1 : Nat)+1=2 by omega] using hh
  have hk := L.circle_length_ge_five P
  have hi := i.isLt
  by_cases hlt : i.val+2<L.branch.k
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · have he : i.val+2=L.branch.k ∨ i.val+2=L.branch.k+1 := by omega
    rcases he with he | he
    · rw [he,Nat.mod_self] at hv
      omega
    · rw [he,Nat.add_mod_left,Nat.mod_eq_of_lt (show 1<L.branch.k by omega)] at hv
      omega

theorem circleSupport_injective : Function.Injective (L.circleSupport P) := by
  intro i j hij
  have hi : L.circle.vertex i∈(L.circleSupport P j).val.val := by
    rw [← hij]
    exact (L.circleSupportDatum P i).first_mem
  have hn : L.circle.vertex (finRotate L.branch.k i)∈(L.circleSupport P j).val.val := by
    rw [← hij]
    exact (L.circleSupportDatum P i).second_mem
  have hi' := (L.circleSupport_inner_iff P j _).1 ⟨hi,L.circle_vertex_inner P i⟩
  have hn' := (L.circleSupport_inner_iff P j _).1
    ⟨hn,L.circle_vertex_inner P (finRotate L.branch.k i)⟩
  rcases hi' with hi' | hi'
  · exact L.circle.injective hi'
  · have hir : i=finRotate L.branch.k j := L.circle.injective hi'
    rcases hn' with hn' | hn'
    · have hnr : finRotate L.branch.k i=j := L.circle.injective hn'
      exact False.elim (L.circle_forward_two_ne P j (by rwa [hir] at hnr))
    · exact (finRotate L.branch.k).injective (L.circle.injective hn')

theorem BII_at_circle_vertex (i : Fin L.branch.k) (f : MixedFace P)
    (hvf : L.circle.vertex i∈f.val.val) :
    IsBII P f.val ↔
      f=L.circleSupport P ((finRotate L.branch.k).symm i) ∨ f=L.circleSupport P i := by
  constructor
  · intro hf
    obtain ⟨j,rfl⟩ := (L.BII_iff_circleSupport P f).1 hf
    rcases (L.circleSupport_inner_iff P j _).1
      ⟨hvf,L.circle_vertex_inner P i⟩ with h | h
    · have hij : i=j := L.circle.injective h
      subst j
      exact Or.inr rfl
    · have hij : i=finRotate L.branch.k j := L.circle.injective h
      have hj : j=(finRotate L.branch.k).symm i :=
        (finRotate L.branch.k).eq_symm_apply.mpr hij.symm
      exact Or.inl (congrArg (L.circleSupport P) hj)
  · rintro (rfl | rfl) <;> exact L.circleSupport_BII P _

/-- Every inner vertex appearing in a mixed face is an actual circle
vertex.  The proof retains that vertex through the first BII face reached
in its full actual local link. -/
theorem mixed_inner_on_circle (f : MixedFace P) {v : Vertex P}
    (hvf : v∈f.val.val) (hvi : v∈P.innerSites) :
    ∃ i : Fin L.branch.k, v=L.circle.vertex i := by
  have hreach : ∃ g : MixedFace P,
      (mixedGraph P).Reachable f g ∧ IsBII P g.val ∧ v∈g.val.val := by
    by_contra hnone
    have hnotBII : ∀ g : MixedFace P, (mixedGraph P).Reachable f g →
        v∈g.val.val → ¬IsBII P g.val := by
      intro g hr hv hBII
      exact hnone ⟨g,hr,hBII,hv⟩
    obtain ⟨q,hqIII,hvq⟩ := L.inner_vertex_has_III P v hvi
    have hpath := localFaceReach P v f.val q hvf hvq
    rw [SimpleGraph.reachable_iff_reflTransGen] at hpath
    have htransport : ∀ (x : Face P), Relation.ReflTransGen (localFaceGraph P v).Adj f.val x →
        ∃ g : MixedFace P, g.val=x ∧ (mixedGraph P).Reachable f g := by
      intro x hp
      induction hp with
      | refl => exact ⟨f,rfl,SimpleGraph.Reachable.rfl⟩
      | @tail u w hprev hstep ih =>
          obtain ⟨a,ha,haReach⟩ := ih
          obtain ⟨hne,e,hve,hue,hwe⟩ := hstep
          have hae : incident P a.val e := by rwa [ha]
          have hva : v∈a.val.val := incident_endpoint P a.val hae hve
          have hBI : IsBI P e := BBI_local_edge_BI P a
            (hnotBII a haReach hva) hvi hve hae
          let b : MixedFace P := ⟨w,BI_incident_mixed P hBI hwe⟩
          refine ⟨b,rfl,haReach.trans (SimpleGraph.Adj.reachable ?_)⟩
          refine ⟨?_,e,hBI,hae,hwe⟩
          intro hab
          exact hne (ha.symm.trans (congrArg Subtype.val hab))
    obtain ⟨g,hg,_⟩ := htransport q hpath
    exact DiskCovering.N18.Lower.Classification.ActualDisk.IsMixed.not_III P g.property (hg.symm ▸ hqIII)
  obtain ⟨g,_,hg,hvg⟩ := hreach
  obtain ⟨i,rfl⟩ := (L.BII_iff_circleSupport P g).1 hg
  rcases (L.circleSupport_inner_iff P i v).1 ⟨hvg,hvi⟩ with h | h
  · exact ⟨i,h⟩
  · exact ⟨finRotate L.branch.k i,h⟩

abbrev FanFace (i : Fin L.branch.k) :=
  {f : MixedFace P // L.circle.vertex i∈f.val.val}

def fanGraph (i : Fin L.branch.k) : SimpleGraph (L.FanFace P i) :=
  (mixedGraph P).induce {f : MixedFace P | L.circle.vertex i∈f.val.val}

def fanStart (i : Fin L.branch.k) : L.FanFace P i :=
  ⟨L.circleSupport P ((finRotate L.branch.k).symm i),by
    change L.circle.vertex i ∈ (L.circleSupportDatum P ((finRotate L.branch.k).symm i)).face.val
    simpa only [(finRotate L.branch.k).apply_symm_apply] using
      (L.circleSupportDatum P ((finRotate L.branch.k).symm i)).second_mem⟩

def fanEnd (i : Fin L.branch.k) : L.FanFace P i :=
  ⟨L.circleSupport P i,(L.circleSupportDatum P i).first_mem⟩

theorem fanStart_ne_end (i : Fin L.branch.k) : L.fanStart P i≠L.fanEnd P i := by
  intro h
  have hi : (finRotate L.branch.k).symm i=i :=
    L.circleSupport_injective P (congrArg Subtype.val h)
  have hr := congrArg (finRotate L.branch.k) hi
  exact L.circle_forward_ne P i (by simpa only [(finRotate L.branch.k).apply_symm_apply] using hr.symm)

theorem fanFace_BII_iff (i : Fin L.branch.k) (f : L.FanFace P i) :
    IsBII P f.val.val ↔ f=L.fanStart P i ∨ f=L.fanEnd P i := by
  rw [L.BII_at_circle_vertex P i f.val f.property]
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (rfl | rfl) <;> simp only [fanStart,fanEnd,or_true,true_or]

theorem fan_BBI_degree (i : Fin L.branch.k) (f : L.FanFace P i)
    (hf : ¬IsBII P f.val.val) : (L.fanGraph P i).degree f=2 := by
  have hdegree : (L.fanGraph P i).degree f=(mixedGraph P).degree f.val := by
    apply SimpleGraph.degree_induce_of_neighborSet_subset
    intro g hg
    exact BBI_neighbor_contains_inner P f.val hf f.property
      (L.circle_vertex_inner P i) ((mixedGraph P).mem_neighborSet f.val g |>.1 hg)
  rw [hdegree,mixed_degree_two]

theorem fan_BII_degree (i : Fin L.branch.k) (f : L.FanFace P i)
    (hf : IsBII P f.val.val) : (L.fanGraph P i).degree f=1 := by
  obtain ⟨b,hb,hunique⟩ := mixed_BII_outer_unique P f.val hf
  let v := L.circle.vertex i
  have hvi : v∈P.innerSites := L.circle_vertex_inner P i
  have hBI : IsBI P s(v,b) := ⟨v,hvi,b,hb.2,rfl⟩
  have hfe : incident P f.val.val s(v,b) := (pair_incident_iff P _ _ _).2
    ⟨inner_outer_ne P hvi hb.2,f.property,hb.1⟩
  obtain ⟨g,hgf,hge,hall⟩ := BI_other_mixed_face P s(v,b) hBI f.val hfe
  let q : L.FanFace P i := ⟨g,incident_endpoint P g.val hge (by simp [v])⟩
  have hneighbor : (L.fanGraph P i).Adj f q :=
    ⟨hgf.symm,s(v,b),hBI,hfe,hge⟩
  have hset : (L.fanGraph P i).neighborFinset f={q} := by
    ext a
    rw [(L.fanGraph P i).mem_neighborFinset,Finset.mem_singleton]
    constructor
    · intro ha
      obtain ⟨hne,e,he,hfedge,haedge⟩ := ha
      have hve : v∈e := common_vertex_on_shared_edge P f.val.val a.val.val
        (fun h => hne (Subtype.ext h)) hfedge haedge f.property a.property
      obtain ⟨z,hzi,c,hco,heq⟩ := he
      have hzc : v=z := by
        rw [heq] at hve
        rcases Sym2.mem_iff.mp hve with h | h
        · exact h
        · exact False.elim ((inner_iff_not_outer P v).1 hvi (h.symm ▸ hco))
      have hcf : c∈f.val.val.val := incident_endpoint P f.val.val hfedge (by rw [heq]; simp)
      have hcb : c=b := hunique c ⟨hcf,hco⟩
      have hedge : e=s(v,b) := by rw [heq,← hzc,hcb]
      have haactual : incident P a.val.val s(v,b) := by rwa [← hedge]
      rcases hall a.val.val haactual with h | h
      · exact False.elim (hne (Subtype.ext h.symm))
      · exact Subtype.ext (Subtype.ext h)
    · rintro rfl
      exact hneighbor
  rw [← SimpleGraph.card_neighborFinset_eq_degree,hset,Finset.card_singleton]

end RawInnerLabeling

end
end DiskCovering.N18.Lower.Classification.ActualDisk
