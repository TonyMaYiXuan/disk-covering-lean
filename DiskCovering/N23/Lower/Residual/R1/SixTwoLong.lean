module

public import DiskCovering.N23.Lower.Residual.R1.TwoFanSelection
public import DiskCovering.N23.Lower.Classification.LongFanChargeGeometry
public import DiskCovering.N23.Lower.Geometry.TwoFanBudget

@[expose] public section

/-! Two actual positive three-step fans in the six-root case. Their
four selected charges keep their actual normal/ear roles, radial sites,
root phases and original outside witnesses throughout the final budget. -/
namespace DiskCovering.N23.Lower.Residual.R1.SixTwoLong
open Root (U)

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.StrictVoronoiCover.OriginEarStar
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.N23.Lower.Geometry.SharedEarShadow DiskCovering.N23.Lower.Geometry.SixTwoLongData DiskCovering.N23.Lower.Residual.R1.TwoFanSelection
open scoped BigOperators Classical
noncomputable section

variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data D)

include P in
private theorem face_counts (hd : D.rootDegree=6) :
    Fintype.card (NormalFace D D.chosenOriginStar)=4 ∧
      Fintype.card (PatchFace D D.chosenOriginStar)=2 := by
  have hp := r1_full_charge_degree_patch_identity D D.chosenOriginStar P.deep P.full_charge
  have hn := charge_card D D.chosenOriginStar
  have hc := P.full_charge
  omega

def normalSet : Finset (StarCharge (D:=D)) :=
  Finset.univ.filter (fun c => match c with | .inl _ => True | .inr _ => False)

include P in
theorem normalSet_card (hd : D.rootDegree=6) : (normalSet (D:=D)).card=4 := by
  have he : normalSet (D:=D) = (Finset.univ : Finset (NormalFace D D.chosenOriginStar)).image Sum.inl := by
    ext c
    cases c with
    | inl f => simp only [normalSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Sum.inl.injEq]
               exact ⟨fun _ => ⟨f,rfl⟩,fun _ => True.intro⟩
    | inr p => simp only [normalSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Sum.inl_ne_inr,exists_false]
  rw [he,Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_univ]
  exact (face_counts P hd).1

def arc (c : StarCharge (D:=D)) : ℝ := (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (owner P c)
def radial (i j : Fin D.centralBoundary.size) (c : StarCharge (D:=D)) : ℝ :=
  D.fanRadialAngle (selectedSite P i j c)

def value (i j : Fin D.centralBoundary.size) (c : StarCharge (D:=D)) : ℝ :=
  match c with
  | .inl _ => if c ∈ inside P i j then
      (8273/10000 : ℝ)*pricedEnvelope .E U (64143/1000000) (arc P c)+
        (1727/10000 : ℝ)*(67179/100000 : ℝ)*radial P i j c
    else pricedEnvelope .E U (16367/200000) (arc P c)
  | .inr _ => if c ∈ inside P i j then
      port (arc P c)-(44271/50000 : ℝ)*normal (arc P c)/4+
        (44271/200000 : ℝ)*radial P i j c
    else port (arc P c)

def endpointMark (i j : Fin D.centralBoundary.size)
    (f : PatchFace D D.chosenOriginStar) (k : Fin 2) : Bool :=
  decide ((Sum.inr (f,k) : StarCharge (D:=D)) ∈ inside P i j ∧
    D.centralBoundary.vertex (selectedSite P i j (.inr (f,k)))=other f.val k)

private theorem rim_endpoint {s e : Fin D.centralBoundary.size}
    (h : e=previous D.centralBoundary s ∨ e=s) :
    D.centralBoundary.vertex s=D.centralBoundary.vertex e ∨
      D.centralBoundary.vertex s=D.centralBoundary.vertex (finRotate D.centralBoundary.size e) := by
  rcases h with rfl | rfl
  · exact Or.inr (congrArg D.centralBoundary.vertex (next_previous D.centralBoundary s).symm)
  · exact Or.inl rfl

private theorem selected_normal_endpoint (hpos : ∀ k,0<D.fanLength k)
    (i j : Fin D.centralBoundary.size) (f : NormalFace D D.chosenOriginStar)
    (hc : (Sum.inl f : StarCharge (D:=D)) ∈ inside P i j) :
    ∃ k : Fin 2,D.centralBoundary.vertex (selectedSite P i j (.inl f))=other f.val k := by
  have hg := group_edge P hpos _ (.inl f) (selectedSite_group P i j (.inl f) hc)
  have hr := rim_endpoint hg
  have hop := normal_opposite D D.chosenOriginStar f.val f.property
  have hmem : D.centralBoundary.vertex (selectedSite P i j (.inl f)) =
      (opposite D D.chosenOriginStar f.val).1 ∨
    D.centralBoundary.vertex (selectedSite P i j (.inl f)) =
      (opposite D D.chosenOriginStar f.val).2 := by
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

private theorem selected_port_role (hpos : ∀ k,0<D.fanLength k)
    (i j : Fin D.centralBoundary.size) (f : PatchFace D D.chosenOriginStar) (k : Fin 2)
    (hc : (Sum.inr (f,k) : StarCharge (D:=D)) ∈ inside P i j) :
    D.centralBoundary.vertex (selectedSite P i j (.inr (f,k)))=other f.val k ∨
      D.centralBoundary.vertex (selectedSite P i j (.inr (f,k)))=earVertex D D.chosenOriginStar f := by
  have hg := group_edge P hpos _ (.inr (f,k)) (selectedSite_group P i j (.inr (f,k)) hc)
  have hr := rim_endpoint hg
  have hs := r1_all_patches_short D D.chosenOriginStar P.boundary P.shell_card P.deep P.outside f
  rcases short_patch_port_endpoints D D.chosenOriginStar (shell P) f hs k with h | h
  · rcases hr with h' | h'
    · exact Or.inl (h'.trans h.1.symm)
    · exact Or.inr (h'.trans h.2.symm)
  · rcases hr with h' | h'
    · exact Or.inr (h'.trans h.1.symm)
    · exact Or.inl (h'.trans h.2.symm)

theorem normal_value (hpos : ∀ k,0<D.fanLength k)
    (i j : Fin D.centralBoundary.size) (f : NormalFace D D.chosenOriginStar) :
    edgeView D D.chosenOriginStar f.val-(16367/200000 : ℝ)*edgePhase D D.chosenOriginStar f.val ≤
      value P i j (.inl f) := by
  by_cases hc : (Sum.inl f : StarCharge (D:=D)) ∈ inside P i j
  · obtain ⟨k,hk⟩ := selected_normal_endpoint P hpos i j f hc
    have hh : edgeView D D.chosenOriginStar f.val-(16367/200000 : ℝ)*edgePhase D D.chosenOriginStar f.val ≤
        (8273/10000 : ℝ)*pricedEnvelope .E U (64143/1000000) (arc P (.inl f))+
          (1727/10000 : ℝ)*(67179/100000 : ℝ)*radial P i j (.inl f) := by
      fin_cases k
      · exact original_normal_endpoint D D.chosenOriginStar (shell P) f _ 0 1 (by decide) hk
      · exact original_normal_endpoint D D.chosenOriginStar (shell P) f _ 1 0 (by decide) hk
    simpa only [value,ite_eq_left hc] using hh
  · have hh := normal_phase_shadow_at D D.chosenOriginStar f
      (D.physical_arc _) (D.owner_radius_lower _) (by norm_num : (16367/200000 : ℝ) ∈ Set.Icc (0:ℝ) (3/10))
    simpa only [value,ite_eq_right hc,arc,owner,chargeOwner,chargeEdge] using hh

theorem port_value (hpos : ∀ k,0<D.fanLength k)
    (i j : Fin D.centralBoundary.size) (f : PatchFace D D.chosenOriginStar) (k : Fin 2) :
    originalPort D D.chosenOriginStar (shell P) f k ≤ value P i j (.inr (f,k))-
      (if endpointMark P i j f k then (27/1000 : ℝ) else 4/125)*
        (1-Real.sin (Real.pi*edgePhase D D.chosenOriginStar f.val))-
      (if endpointMark P i j f k then (1/250 : ℝ) else 0) := by
  have hs := r1_all_patches_short D D.chosenOriginStar P.boundary P.shell_card P.deep P.outside f
  by_cases hc : (Sum.inr (f,k) : StarCharge (D:=D)) ∈ inside P i j
  · by_cases he : D.centralBoundary.vertex (selectedSite P i j (.inr (f,k)))=other f.val k
    · have hh := original_port_endpoint D D.chosenOriginStar (shell P) f hs k _ he
      simpa only [value,ite_true,endpointMark,hc,he,and_self,decide_true,
        ite_true,arc,owner,chargeOwner,chargeEdge,portArc,radial] using hh
    · have ht := (selected_port_role P hpos i j f k hc).resolve_left he
      have hh := original_port_tip D D.chosenOriginStar (shell P) f hs k _ ht
      simpa only [value,ite_true,endpointMark,hc,he,and_false,decide_false,Bool.false_eq_true,
        ite_false,sub_zero,arc,owner,chargeOwner,chargeEdge,portArc,radial] using hh
  · have hh := original_port_ordinary D D.chosenOriginStar (shell P) f hs k
    simpa only [value,ite_false,endpointMark,hc,false_and,decide_false,Bool.false_eq_true,
      ite_false,sub_zero,arc,owner,chargeOwner,chargeEdge,portArc] using hh

theorem demand (hd : D.rootDegree=6) (hpos : ∀ k,0<D.fanLength k)
    (i j : Fin D.centralBoundary.size) :
    1 ≤ (∑ c : StarCharge (D:=D),value P i j c)+(16367/200000 : ℝ)+
      2*(16367/200000 : ℝ)^2/((96/5)*(8/125)) := by
  have hn := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (NormalFace D D.chosenOriginStar))) =>
    normal_value P hpos i j f)
  have hp := DiskCovering.N23.Lower.Geometry.SixTwoLongPort.two_ears_phase (face_counts P hd).2
    (fun f : PatchFace D D.chosenOriginStar => edgePhase D D.chosenOriginStar f.val)
    (originalPort D D.chosenOriginStar (shell P))
    (fun f k => value P i j (.inr (f,k))) (endpointMark P i j)
    (fun f => edgePhase_mem D D.chosenOriginStar f.val) (port_value P hpos i j)
  have hv := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (PatchFace D D.chosenOriginStar))) =>
    original_ear_view D D.chosenOriginStar (shell P) f)
  have hview := edgeView_demand D D.chosenOriginStar (shell P)
  have hphase := edgePhase_budget D D.chosenOriginStar
  rw [sum_faces D D.chosenOriginStar] at hview hphase
  have hphase' := mul_le_mul_of_nonneg_left hphase (by norm_num : (0:ℝ) ≤ 16367/200000)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at hn hp hv
  nlinarith only [hn,hp,hv,hview,hphase']

theorem price (i j : Fin D.centralBoundary.size) (c : StarCharge (D:=D)) :
    value P i j c+(13567/20000 : ℝ)*arc P c+
      (if c∈inside P i j then (59129/100000 : ℝ)*DiskCovering.N23.Lower.Geometry.FanFootprint.turn (radial P i j c)
       else (59129/50000 : ℝ)*arc P c) ≤
      DiskCovering.N23.Lower.Geometry.TwoFanBudget.cost (inside P i j) (normalSet (D:=D)) c := by
  have ha : arc P c ∈ physicalDomain U := D.physical_arc _
  have hx : radial P i j c ∈ DiskCovering.N23.Lower.Geometry.FanFootprint.turnDomain := D.fan_radial_angle_mem _
  by_cases hc : c∈inside P i j
  · cases c with
    | inl f =>
      have h₀ := DiskCovering.N23.Lower.Geometry.SixTwoLongPrice.inside_normal ha
      have h₁ := DiskCovering.N23.Lower.Geometry.SixTwoLongPrice.fan_normal hx
      simp only [value,ite_eq_left hc,DiskCovering.N23.Lower.Geometry.TwoFanBudget.cost,normalSet,
        Finset.mem_filter,Finset.mem_univ,and_self,ite_true]
      nlinarith only [h₀,h₁]
    | inr p =>
      have h₀ := DiskCovering.N23.Lower.Geometry.SixTwoLongPrice.inside_port ha
      have h₁ := DiskCovering.N23.Lower.Geometry.SixTwoLongPrice.fan_port hx
      simp only [value,ite_eq_left hc,DiskCovering.N23.Lower.Geometry.TwoFanBudget.cost,normalSet,
        Finset.mem_filter,Finset.mem_univ,and_false,ite_false]
      nlinarith only [h₀,h₁]
  · cases c with
    | inl f =>
      have h := DiskCovering.N23.Lower.Geometry.SixTwoLongPrice.outside_normal ha
      simp only [value,ite_eq_right hc,DiskCovering.N23.Lower.Geometry.TwoFanBudget.cost,normalSet,
        Finset.mem_filter,Finset.mem_univ,and_self,ite_true]
      nlinarith only [h]
    | inr p =>
      have h := DiskCovering.N23.Lower.Geometry.SixTwoLongPrice.outside_port ha
      simp only [value,ite_eq_right hc,DiskCovering.N23.Lower.Geometry.TwoFanBudget.cost,normalSet,
        Finset.mem_filter,Finset.mem_univ,and_false,ite_false]
      nlinarith only [h]

include P in
theorem excludes (hd : D.rootDegree=6) (hpos : ∀ k,0<D.fanLength k)
    (i j : Fin D.centralBoundary.size) (hne : i≠j)
    (hi : D.fanLength i=3) (hj : D.fanLength j=3) : False := by
  apply DiskCovering.N23.Lower.Geometry.TwoFanBudget.excludes (inside P i j) (normalSet (D:=D))
    P.full_charge (inside_card P hpos i j hne hi hj) (normalSet_card P hd)
    (arc P) (value P i j)
    (fun c => DiskCovering.N23.Lower.Geometry.FanFootprint.turn (radial P i j c))
    (DiskCovering.N23.Lower.Geometry.FanFootprint.turn (D.fanRadialAngle i))
    (DiskCovering.N23.Lower.Geometry.FanFootprint.turn (D.fanRadialAngle j))
  · exact selected_sum P hpos i j hne hi hj
      (fun k => DiskCovering.N23.Lower.Geometry.FanFootprint.turn (D.fanRadialAngle k))
  · exact all_arc_resource P hpos
  · exact fan_arc_resource P hpos i j hne hi hj
  · exact demand P hd hpos i j
  · exact price P i j

end
end DiskCovering.N23.Lower.Residual.R1.SixTwoLong
