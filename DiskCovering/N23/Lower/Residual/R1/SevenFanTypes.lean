module

public import DiskCovering.N23.Lower.Residual.R1.TwoFanSelection
public import DiskCovering.N23.Lower.Classification.SharedEarPortGeometry
public import DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate

@[expose] public section

/-! The unique actual short ear determines the N/M/T roles of every
positive fan. Two genuine three-step fans cannot both meet its three
vertices, because the three original fan lengths sum to at most six. -/
namespace DiskCovering.N23.Lower.Residual.R1.SevenFanTypes

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.StrictVoronoiCover.OriginEarStar
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.N23.Lower.Residual.R1.TwoFanSelection
open DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate
open scoped BigOperators Classical
noncomputable section

variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data D)

def normalFlag (c : StarCharge (D:=D)) : Bool :=
  match c with | .inl _ => true | .inr _ => false

include P in
theorem face_counts (hd : D.rootDegree=7) :
    Fintype.card (NormalFace D D.chosenOriginStar)=6 ∧
      Fintype.card (PatchFace D D.chosenOriginStar)=1 := by
  have hp := r1_full_charge_degree_patch_identity D D.chosenOriginStar P.deep P.full_charge
  have hn := charge_card D D.chosenOriginStar
  have hc := P.full_charge
  omega

include P in
theorem unique_patch (hd : D.rootDegree=7) :
    ∃ f : PatchFace D D.chosenOriginStar,∀ g : PatchFace D D.chosenOriginStar,g=f := by
  obtain ⟨f,hf⟩ := Finset.card_eq_one.mp (show
    (Finset.univ : Finset (PatchFace D D.chosenOriginStar)).card=1 by
      rw [Finset.card_univ]; exact (face_counts P hd).2)
  refine ⟨f,fun g => ?_⟩
  exact Finset.mem_singleton.mp (hf ▸ Finset.mem_univ g)

include P in
theorem normal_count (hd : D.rootDegree=7) :
    ((Finset.univ : Finset (StarCharge (D:=D))).filter
      (fun c => normalFlag c=true)).card=6 := by
  have he : ((Finset.univ : Finset (StarCharge (D:=D))).filter
      (fun c => normalFlag c=true)) =
      (Finset.univ : Finset (NormalFace D D.chosenOriginStar)).image Sum.inl := by
    ext c
    rw [Finset.mem_filter]
    cases c with
    | inl f => simp [normalFlag]
    | inr p => simp [normalFlag]
  rw [he,Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_univ]
  exact (face_counts P hd).1

theorem mem_group_iff_edge (hpos : ∀ k,0<D.fanLength k)
    (i : Fin D.centralBoundary.size) (c : StarCharge (D:=D)) :
    c∈group P i ↔ edge P c=previous D.centralBoundary i ∨ edge P c=i := by
  constructor
  · exact group_edge P hpos i c
  · intro hc
    apply (mem_group P i c).mpr
    have hm : owner P c∈D.fullSupportOwners∩D.fanOwners P.outside i := by
      rw [D.positive_fan_support_intersection P.outside P.caps hpos i]
      rcases hc with h | h
      · change D.supportOwner (edge P c)∈_
        rw [h]
        exact Finset.mem_insert_self _ _
      · change D.supportOwner (edge P c)∈_
        rw [h]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (Finset.mem_inter.mp hm).2

private theorem edge_incident_iff (i e : Fin D.centralBoundary.size) :
    (e=previous D.centralBoundary i ∨ e=i) ↔
      (D.centralBoundary.vertex i=D.centralBoundary.vertex e ∨
        D.centralBoundary.vertex i=D.centralBoundary.vertex (finRotate D.centralBoundary.size e)) := by
  constructor
  · rintro (rfl | rfl)
    · exact Or.inr (congrArg D.centralBoundary.vertex (next_previous D.centralBoundary i).symm)
    · exact Or.inl rfl
  · intro h
    rcases h with h | h
    · exact Or.inr (D.centralBoundary.vertex.injective h).symm
    · left
      have hv := D.centralBoundary.vertex.injective h
      change e=(finRotate D.centralBoundary.size).symm i
      rw [hv,(finRotate D.centralBoundary.size).symm_apply_apply]

theorem port_mem_group (hpos : ∀ k,0<D.fanLength k)
    (i : Fin D.centralBoundary.size) (f : PatchFace D D.chosenOriginStar) (k : Fin 2) :
    (Sum.inr (f,k) : StarCharge (D:=D))∈group P i ↔
      D.centralBoundary.vertex i=other f.val k ∨
        D.centralBoundary.vertex i=earVertex D D.chosenOriginStar f := by
  rw [mem_group_iff_edge P hpos,edge_incident_iff]
  have hs := r1_all_patches_short D D.chosenOriginStar P.boundary P.shell_card P.deep P.outside f
  rcases short_patch_port_endpoints D D.chosenOriginStar (shell P) f hs k with h | h
  · change (_=_ ∨ _=_) ↔ _
    simp only [edge, chargeEdge]
    rw [←h.1,←h.2]
  · change (_=_ ∨ _=_) ↔ _
    simp only [edge, chargeEdge]
    rw [←h.1,←h.2]
    exact or_comm

theorem normal_endpoint (hpos : ∀ k,0<D.fanLength k)
    (i : Fin D.centralBoundary.size) (f : NormalFace D D.chosenOriginStar)
    (hc : (Sum.inl f : StarCharge (D:=D))∈group P i) :
    ∃ k : Fin 2,D.centralBoundary.vertex i=other f.val k := by
  have hg := (mem_group_iff_edge P hpos i (.inl f)).mp hc
  have hr := (edge_incident_iff (D:=D) i (edge P (.inl f))).mp hg
  have hop := normal_opposite D D.chosenOriginStar f.val f.property
  have hmem : D.centralBoundary.vertex i=(opposite D D.chosenOriginStar f.val).1 ∨
      D.centralBoundary.vertex i=(opposite D D.chosenOriginStar f.val).2 := by
    rw [hop]
    exact hr
  unfold opposite at hmem
  split_ifs at hmem
  · rcases hmem with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  · rcases hmem with h | h
    · exact ⟨1,h⟩
    · exact ⟨0,h⟩

def kind (f : PatchFace D D.chosenOriginStar) (i : Fin D.centralBoundary.size) : Kind :=
  if D.centralBoundary.vertex i=earVertex D D.chosenOriginStar f then .T
  else if ∃ k : Fin 2,D.centralBoundary.vertex i=other f.val k then .M else .N

theorem kind_tip (f : PatchFace D D.chosenOriginStar) (i : Fin D.centralBoundary.size) :
    kind f i=.T ↔ D.centralBoundary.vertex i=earVertex D D.chosenOriginStar f := by
  unfold kind
  split_ifs <;> simp_all

theorem kind_endpoint (f : PatchFace D D.chosenOriginStar) (i : Fin D.centralBoundary.size)
    (hk : kind f i=.M) :
    D.centralBoundary.vertex i≠earVertex D D.chosenOriginStar f ∧
      ∃ k : Fin 2,D.centralBoundary.vertex i=other f.val k := by
  unfold kind at hk
  split_ifs at hk with ht he
  exact ⟨ht,he⟩

theorem kind_normal (f : PatchFace D D.chosenOriginStar) (i : Fin D.centralBoundary.size)
    (hk : kind f i=.N) :
    D.centralBoundary.vertex i≠earVertex D D.chosenOriginStar f ∧
      ¬∃ k : Fin 2,D.centralBoundary.vertex i=other f.val k := by
  unfold kind at hk
  split_ifs at hk with ht he
  exact ⟨ht,he⟩

private theorem flag_card_partition (s : Finset (StarCharge (D:=D))) :
    (s.filter (fun c => normalFlag c=true)).card+
      (s.filter (fun c => normalFlag c=false)).card=s.card := by
  have hd : Disjoint (s.filter (fun c => normalFlag c=true))
      (s.filter (fun c => normalFlag c=false)) := by
    apply Finset.disjoint_left.mpr
    intro c hc hd
    have ht := (Finset.mem_filter.mp hc).2
    have hf := (Finset.mem_filter.mp hd).2
    rw [ht] at hf
    cases hf
  have hu : s.filter (fun c => normalFlag c=true)∪s.filter (fun c => normalFlag c=false)=s := by
    ext c
    simp only [Finset.mem_union,Finset.mem_filter]
    cases normalFlag c <;> simp
  rw [←Finset.card_union_of_disjoint hd,hu]

theorem group_normal_count (hpos : ∀ k,0<D.fanLength k)
    (f : PatchFace D D.chosenOriginStar) (hunique : ∀ g : PatchFace D D.chosenOriginStar,g=f)
    (i : Fin D.centralBoundary.size) :
    ((group P i).filter (fun c => normalFlag c=true)).card=(kind f i).normalCount := by
  have hpart := flag_card_partition (group P i)
  rw [group_card P hpos i] at hpart
  have hports : ((group P i).filter (fun c => normalFlag c=false)) =
      ({Sum.inr (f,0),Sum.inr (f,1)} : Finset (StarCharge (D:=D))).filter (fun c => c∈group P i) := by
    ext c
    rw [Finset.mem_filter]
    cases c with
    | inl g => simp [normalFlag]
    | inr p =>
      obtain ⟨g,k⟩ := p
      rw [hunique g]
      fin_cases k <;> simp [normalFlag]
  rw [hports] at hpart
  unfold kind
  split_ifs with ht he
  · have h0 := (port_mem_group P hpos i f 0).mpr (Or.inr ht)
    have h1 := (port_mem_group P hpos i f 1).mpr (Or.inr ht)
    have hne : (Sum.inr (f,0) : StarCharge (D:=D))≠Sum.inr (f,1) := by
      intro h
      have hh := congrArg (fun p : PatchFace D D.chosenOriginStar×Fin 2 => p.2) (Sum.inr.inj h)
      exact (by decide : (0 : Fin 2)≠1) hh
    simp only [Finset.filter_insert,Finset.filter_singleton,h0,h1,ite_true,
      Finset.card_insert_of_notMem,Finset.mem_singleton,hne,not_false_eq_true,
      Finset.card_singleton] at hpart
    simp only [DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.Kind.normalCount]
    omega
  · obtain ⟨k,hk⟩ := he
    have hin : (Sum.inr (f,k) : StarCharge (D:=D))∈group P i :=
      (port_mem_group P hpos i f k).mpr (Or.inl hk)
    have hsingle : ({Sum.inr (f,0),Sum.inr (f,1)} : Finset (StarCharge (D:=D))).filter
        (fun c => c∈group P i)={Sum.inr (f,k)} := by
      have hkother : ∀ l : Fin 2,l≠k → (Sum.inr (f,l) : StarCharge (D:=D))∉group P i := by
        intro l hl hmem
        have heq := ((port_mem_group P hpos i f l).mp hmem).resolve_right ht
        have hother : other f.val k=other f.val l := hk.symm.trans heq
        fin_cases k <;> fin_cases l
        · exact hl rfl
        · exact other_distinct f.val hother
        · exact (other_distinct f.val) hother.symm
        · exact hl rfl
      fin_cases k
      · have hout := hkother 1 (by decide)
        have hin' : (Sum.inr (f,0) : StarCharge (D:=D)) ∈ group P i := hin
        simp [Finset.filter_insert,Finset.filter_singleton,hin',hout]
      · have hout := hkother 0 (by decide)
        have hin' : (Sum.inr (f,1) : StarCharge (D:=D)) ∈ group P i := hin
        simp [Finset.filter_insert,Finset.filter_singleton,hin',hout]
    rw [hsingle,Finset.card_singleton] at hpart
    simp only [DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.Kind.normalCount]
    omega
  · have h0 : (Sum.inr (f,0) : StarCharge (D:=D))∉group P i := by
      intro h
      exact he ⟨0,((port_mem_group P hpos i f 0).mp h).resolve_right ht⟩
    have h1 : (Sum.inr (f,1) : StarCharge (D:=D))∉group P i := by
      intro h
      exact he ⟨1,((port_mem_group P hpos i f 1).mp h).resolve_right ht⟩
    simp only [Finset.filter_insert,Finset.filter_singleton,h0,h1,ite_false,Finset.card_empty] at hpart
    simp only [DiskCovering.N23.Lower.Geometry.SevenTwoLongCertificate.Kind.normalCount]
    omega

theorem normal_kind_ne_tip (hpos : ∀ k,0<D.fanLength k)
    (f : PatchFace D D.chosenOriginStar) (i : Fin D.centralBoundary.size)
    (g : NormalFace D D.chosenOriginStar) (hg : (Sum.inl g : StarCharge (D:=D))∈group P i) :
    kind f i≠.T := by
  intro ht
  obtain ⟨k,hk⟩ := normal_endpoint P hpos i g hg
  have he := (kind_tip f i).mp ht
  exact earVertex_not_neighbor D D.chosenOriginStar f
    ((he.symm.trans hk).symm ▸ endpoint_neighbor D D.chosenOriginStar g.val k)

theorem port_kind_ne_normal (hpos : ∀ k,0<D.fanLength k)
    (f : PatchFace D D.chosenOriginStar) (i : Fin D.centralBoundary.size)
    (k : Fin 2) (hk : (Sum.inr (f,k) : StarCharge (D:=D))∈group P i) : kind f i≠.N := by
  intro hN
  have hn := kind_normal f i hN
  exact hn.2 ⟨k,((port_mem_group P hpos i f k).mp hk).resolve_right hn.1⟩

theorem nonnormal_index (f : PatchFace D D.chosenOriginStar) (i : Fin D.centralBoundary.size)
    (hi : kind f i≠.N) :
    i=earPrev D D.chosenOriginStar P.deep f ∨
      i=earIndex D D.chosenOriginStar P.deep f ∨ i=earNext D D.chosenOriginStar P.deep f := by
  by_cases ht : D.centralBoundary.vertex i=earVertex D D.chosenOriginStar f
  · exact Or.inr (Or.inl (D.centralBoundary.vertex.injective
      (ht.trans (earIndex_eq D D.chosenOriginStar P.deep f).symm)))
  have he : ∃ k : Fin 2,D.centralBoundary.vertex i=other f.val k := by
    by_contra h
    exact hi (by simp only [kind,ite_eq_right ht,ite_eq_right h])
  obtain ⟨k,hk⟩ := he
  have hm : D.centralBoundary.vertex i∈({other f.val 0,other f.val 1} : Finset (Fin D.m)) := by
    rw [hk]
    fin_cases k <;> simp
  rw [r1_ear_endpoints_rim D D.chosenOriginStar P.shell_card P.deep P.full_charge f] at hm
  rcases (show D.centralBoundary.vertex i=D.centralBoundary.vertex (earPrev D D.chosenOriginStar P.deep f) ∨
      D.centralBoundary.vertex i=D.centralBoundary.vertex (earNext D D.chosenOriginStar P.deep f) by
        simpa only [earPrev,earNext,Finset.mem_insert,Finset.mem_singleton] using hm) with h | h
  · exact Or.inl (D.centralBoundary.vertex.injective h)
  · exact Or.inr (Or.inr (D.centralBoundary.vertex.injective h))

include P in
theorem one_normal_fan (hpos : ∀ k,0<D.fanLength k)
    (f : PatchFace D D.chosenOriginStar) (i j : Fin D.centralBoundary.size)
    (hne : i≠j) (hi : D.fanLength i=3) (hj : D.fanLength j=3) :
    kind f i=.N ∨ kind f j=.N := by
  by_contra hn
  have hni : kind f i≠.N := fun h => hn (Or.inl h)
  have hnj : kind f j≠.N := fun h => hn (Or.inr h)
  have hsum := r1_ear_fan_sum_le_six D D.chosenOriginStar P.boundary P.shell_card
    P.deep P.full_charge P.outside f
  have hp := hpos (earPrev D D.chosenOriginStar P.deep f)
  have he := hpos (earIndex D D.chosenOriginStar P.deep f)
  have hh := hpos (earNext D D.chosenOriginStar P.deep f)
  rcases nonnormal_index P f i hni with rfl | rfl | rfl <;>
    rcases nonnormal_index P f j hnj with rfl | rfl | rfl <;> omega

end
end DiskCovering.N23.Lower.Residual.R1.SevenFanTypes
