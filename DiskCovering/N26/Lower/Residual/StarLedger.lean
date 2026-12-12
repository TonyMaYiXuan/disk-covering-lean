module

public import DiskCovering.N26.Lower.Residual.StarCapPrice
public import DiskCovering.N26.Lower.Residual.StarIntegral
public import DiskCovering.N26.Lower.Residual.StarUncapped

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star
open DiskCovering.N26.Lower.Exact (workingUpper_lt_half workingUpper)
open Geometry.Basic (cross dot)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Minimality Minimality.EarRows
open Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.FiniteComplex.FiniteLinkEuler Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.UnitDiskVoronoi.VoronoiStarArea
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {c : Fin n → Point} {ρ : ℝ} {C : BoundaryCycle c}

def ownerSide (c : Fin n → Point) (e : Fin n×Fin n) : Prop :=
  e.1∈unitBoundaryCells c ∧ e.2∈unitBoundaryCells c

def sidePotential (c : Fin n → Point) (e : Fin n×Fin n) : ℝ :=
  if ownerSide c e then cross (c e.1) (c e.2)/(2*workingUpper^2)-
    (circlePrice:ℝ)*Geometry.Basic.SignedAngle.value (c e.1) (c e.2) else 0

def sidePayment (f : VoronoiFace c) (e : Fin n×Fin n) : ℝ :=
  if ownerSide c e then (taxT:ℝ)/2+
    (if f.val⊆unitBoundaryCells c then 0 else
      (taxT:ℝ)+sidePotential c e-area f/workingUpper^2) else 0

private theorem ownerSide_swap (e : Fin n×Fin n) : ownerSide c e.swap ↔ ownerSide c e :=
  and_comm

private theorem common_half (h : NormalizedCover c ρ) (hr : ρ<1/2)
    (f : VoronoiFace c) {i : Fin n} (hf : i∈f.val) (ho : i∈unitBoundaryCells c) :
    0<dot f.witness (c i) := by
  have lower := boundary_center_far h.covering ho
  exact Geometry.Basic.SignedAngle.dot_pos_of_common_disk h.covering.1 (by linarith)
    (cell_distance_le h.covering (f.witness_mem h.no_three_collinear _ hf))

theorem sidePotential_swap (h : NormalizedCover c ρ) (hr : ρ<1/2) (f : VoronoiFace c)
    {e : Fin n×Fin n} (he : e∈directedEdges (positiveTriangle f)) :
    sidePotential c e+sidePotential c e.swap=0 := by
  rcases e with ⟨a,b⟩
  obtain ⟨_,_,ha,hb,_,_,_,_⟩ := directed_edge_owners h f he
  by_cases ho : ownerSide c (a,b)
  · have anti := Geometry.Basic.SignedAngle.value_antisymm_of_halfPlane
      (common_half h hr f ha ho.1) (common_half h hr f hb ho.2)
    have ho' : ownerSide c (b,a) := (ownerSide_swap (a,b)).2 ho
    simp only [sidePotential,Prod.swap,ite_eq_left ho,ite_eq_left ho',anti]
    dsimp [cross]
    ring
  · simp only [sidePotential,ownerSide_swap,ite_eq_right ho,zero_add]

private theorem any_face_price (C : BoundaryCycle c) (h : NormalizedCover c ρ)
    (hρ : ρ≤workingUpper) (hB : C.count≤17) (f : VoronoiFace c) {e : Fin n×Fin n}
    (he : e∈directedEdges (positiveTriangle f)) (ho : ownerSide c e) :
    0≤2*(taxT:ℝ)+sidePotential c e-area f/workingUpper^2 := by
  rcases e with ⟨a,b⟩
  obtain ⟨i,hi⟩ := (C.owner_range _).1 ho.1
  obtain ⟨j,hj⟩ := (C.owner_range _).1 ho.2
  obtain ⟨z,hz,ha,hb,hab,hbz,haz,_⟩ := directed_edge_owners h f he
  let k : Geometry.UnitDiskVoronoi.VoronoiStarBudget.IncidentFace c z := ⟨f,hz⟩
  have same := opposite_sq_of_labels k haz hbz hab
    (face_vertices_of_three h f haz.symm hbz.symm hab hz ha hb)
  have H := internal_owner_face_of_le C h hρ hB i j k (by simpa only [hi,hj] using same)
  rw [hi,hj] at H
  simp only [sidePotential,ite_eq_left ho]
  change (circlePrice:ℝ)*Geometry.Basic.SignedAngle.value (c a) (c b)-2*(taxT:ℝ) ≤
    cross (c a) (c b)/(2*workingUpper^2)-area f/workingUpper^2 at H
  linarith only [H]

theorem interior_payment_of_le (C : BoundaryCycle c) (h : NormalizedCover c ρ)
    (hρ : ρ≤workingUpper) (hB : C.count≤17) (f g : VoronoiFace c) (e : Fin n×Fin n)
    (he : e∈directedEdges (positiveTriangle f)) (hg : e.swap∈directedEdges (positiveTriangle g)) :
    0≤sidePayment f e+sidePayment g e.swap := by
  by_cases ho : ownerSide c e
  · have ho' := (ownerSide_swap e).2 ho
    have H := sidePotential_swap h (hρ.trans_lt workingUpper_lt_half) f he
    have K := any_face_price C h hρ hB f he ho
    have L := any_face_price C h hρ hB g hg ho'
    have X := Minimality.RawRows.face_cost h hρ f
    have Y := Minimality.RawRows.face_cost h hρ g
    have Z := area_bounds.2
    by_cases hf : f.val⊆unitBoundaryCells c <;> by_cases hh : g.val⊆unitBoundaryCells c <;>
      simp [sidePayment,ho,ho',hf,hh] <;>
      norm_num [taxT] at * <;> linarith only [H,K,L,X,Y,Z]
  · simp only [sidePayment,ownerSide_swap,ite_eq_right ho,add_zero,le_refl]

theorem interior_payment (C : BoundaryCycle c) (h : NormalizedCover c ρ)
    (hρ : ρ≤workingUpper) (hB : C.count=17) (f g : VoronoiFace c) (e : Fin n×Fin n)
    (he : e∈directedEdges (positiveTriangle f)) (hg : e.swap∈directedEdges (positiveTriangle g)) :
    0≤sidePayment f e+sidePayment g e.swap :=
  interior_payment_of_le C h hρ hB.le f g e he hg

theorem outer_payment (C : BoundaryCycle c) (h : NormalizedCover c ρ)
    (hρ : ρ≤workingUpper) (f : VoronoiFace c) (e : Fin n×Fin n)
    (he : e∈directedEdges (positiveTriangle f))
    (hb : e∈boundaryEdges Finset.univ (fun g : VoronoiFace c => directedEdges (positiveTriangle g))) :
    (taxT:ℝ)/2≤sidePayment f e := by
  let hh := hρ.trans_lt workingUpper_lt_half
  rw [Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer C h hh] at hb
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
  have eq := directed_edge_unique h f (outerFace C h hh i) _ he (edge_in_outerFace C h hh i)
  subst f
  have owns (j : Fin C.count) := (C.owner_range _).2 (show ∃ k,C.owner k=C.owner j from ⟨j,rfl⟩)
  have ho : ownerSide c (C.owner i,C.owner (C.next i)) := ⟨owns _,owns _⟩
  have H := boundary_face_support C h hρ hh i
  simp only [sidePayment,ite_eq_left ho,sidePotential]
  split_ifs <;> dsimp only [Minimality.EarRows.θ,Minimality.EarRows.W] at H <;> linarith

theorem two_owners_outside_pool (A : Frame c ρ C) {f : VoronoiFace c} {a b : Fin n}
    (ha : a∈f.val) (hb : b∈f.val) (hab : a≠b)
    (oa : a∈unitBoundaryCells c) (ob : b∈unitBoundaryCells c) : f∉pool A := by
  have ni (k : Fin A.rim.size) : A.rim.vertex k∉unitBoundaryCells c :=
    mem_interiorSites.mp ((originalBlock_subset A.root) (Finset.mem_inter.mp (A.rim.vertex_mem k)).1)
  intro bad
  rcases Finset.mem_union.mp bad with hf|hf
  · obtain ⟨p,_,hp⟩ := Finset.mem_image.mp hf
    have aa : a∈p.val.val := hp.symm ▸ ha
    exact (mem_interiorSites.mp ((originalBlock_subset A.root) (p.property aa))) oa
  · obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hf
    have unique {x : Fin n} (hx : x∈f.val) (ox : x∈unitBoundaryCells c) : x=A.rim.support k := by
      rw [←hk,A.rim.outside_vertices] at hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      exact (hx.resolve_left (fun e => ni k (e ▸ ox))).resolve_left (fun e => ni _ (e ▸ ox))
    exact hab ((unique ha oa).trans (unique hb ob).symm)

private theorem three_side_sum (h : NormalizedCover c ρ) (f : VoronoiFace c)
    (s : Fin n×Fin n → ℝ) :
    let t := positiveTriangle f
    (∑ e∈directedEdges t,s e)=s (t.a,t.b)+s (t.b,t.c)+s (t.c,t.a) := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid h f
  have ab : (t.a,t.b)≠(t.b,t.c) := fun he => ht.1.1 (congrArg Prod.fst he)
  have ac : (t.a,t.b)≠(t.c,t.a) := fun he => ht.2.2.1 (congrArg Prod.fst he).symm
  have bc : (t.b,t.c)≠(t.c,t.a) := fun he => ht.2.1.1 (congrArg Prod.fst he)
  change (∑ e∈directedEdges t,s e)=s (t.a,t.b)+s (t.b,t.c)+s (t.c,t.a)
  simp [directedEdges,ab,ac,bc,add_assoc]

theorem face_balance (A : Frame c ρ C) (hr : ρ<1/2) (hfull : originalBlock A.root=interiorSites c)
    (f : VoronoiFace c) :
    (∑ e∈directedEdges (positiveTriangle f),sidePayment f e)=
      (∑ e∈directedEdges (positiveTriangle f),sidePotential c e)+
      (if f∈pool A then 0 else 3*(taxT:ℝ)/2-area f/workingUpper^2) := by
  let t := positiveTriangle f
  let h := A.diagram.normalized
  have eq : f.val={t.a,t.b,t.c} := (positiveTriangle_vertices f).symm
  have a : t.a∈f.val := by rw [eq]; simp
  have b : t.b∈f.val := by rw [eq]; simp
  have d : t.c∈f.val := by rw [eq]; simp
  have hval := positiveTriangle_valid h f
  have ab : t.a≠t.b := hval.1.1
  have bd : t.b≠t.c := hval.2.1.1
  have da : t.c≠t.a := hval.2.2.1
  have pure : f.val⊆unitBoundaryCells c ↔
      t.a∈unitBoundaryCells c ∧ t.b∈unitBoundaryCells c ∧ t.c∈unitBoundaryCells c := by
    rw [eq]
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
  have ringArea : area f=(cross (c t.a) (c t.b)+cross (c t.b) (c t.c)+cross (c t.c) (c t.a))/2 := by
    unfold area
    rw [three_side_sum h]
  rw [three_side_sum h,three_side_sum h]
  change sidePayment f (t.a,t.b)+sidePayment f (t.b,t.c)+sidePayment f (t.c,t.a)=
    (sidePotential c (t.a,t.b)+sidePotential c (t.b,t.c)+sidePotential c (t.c,t.a))+_
  by_cases oa : t.a∈unitBoundaryCells c <;>
    by_cases ob : t.b∈unitBoundaryCells c <;> by_cases od : t.c∈unitBoundaryCells c
  · have outside := two_owners_outside_pool A a b ab oa ob
    have phase := Geometry.Basic.SignedAngle.triangle_zero_of_halfPlane
      (common_half h hr f a oa) (common_half h hr f b ob) (common_half h hr f d od)
    have xsum : cross (c t.a) (c t.b)/(2*workingUpper^2)+
        cross (c t.b) (c t.c)/(2*workingUpper^2)+cross (c t.c) (c t.a)/(2*workingUpper^2)=
        area f/workingUpper^2 := by
      rw [ringArea,←add_div,←add_div,div_div]
    simp [sidePayment,sidePotential,ownerSide,pure,oa,ob,od,outside]
    have weighted := congrArg (fun v : ℝ => (circlePrice:ℝ)*v) phase
    norm_num [circlePrice] at weighted
    linarith only [xsum,weighted]
  all_goals
    first
    | have loc := two_owners_outside_pool A a b ab oa ob
    | have loc := two_owners_outside_pool A b d bd ob od
    | have loc := two_owners_outside_pool A d a da od oa
    | have loc := pool_contains_two A hfull a b ab oa ob
    | have loc := pool_contains_two A hfull b d bd ob od
    | have loc := pool_contains_two A hfull d a da od oa
  all_goals simp [sidePayment,sidePotential,ownerSide,pure,oa,ob,od,loc]
  all_goals ring

end
end DiskCovering.N26.Lower.Residual.Star
