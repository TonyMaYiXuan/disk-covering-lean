module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.Minimality.FanArea16
public import DiskCovering.N28.Lower.B17.MarkedChart
meta import DiskCovering.N28.Lower.Minimality.FanArea16
meta import DiskCovering.N28.Lower.B17.MarkedChart

@[expose] public section

namespace DiskCovering.N28.Lower.B17.MarkedBase
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length sqNorm)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Basic.OrthogonalPhase DiskCovering.N28.Lower.Energy.Area.Network
open Classification.AnnularReading
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt cycle)
open Minimality.TwoSideCapacity Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {hQ : originalBlock A.root=interiorSites d} {E : OwnerFace d} {w : Word}

theorem reflected_norm (rev : Bool) (p : Point) :
    sqNorm (reflected rev p) = sqNorm p := by
  cases rev <;> simp [reflected, reflect_norm]

theorem boundary_winding {N : Nat} [NeZero N] {rev : Bool} (O : Reading N C.count rev) (z : Site → Point)
    (anchor : ∀ i : Fin N,z (siteAt i.val)=reflected rev (C.switch (O.edge i)))
    (hc : NormalizedCover d upperRadius) : OrderedWinding (cycle 0 N) z := by
  let e := finCongr (show (cycle 0 N).length=N by simp [cycle])
  let M := O.map
  let g (i : Fin N) := 2*Real.pi*((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) (if rev then M (finRotate N i) else C.next (M i)))
  have dom (i) : 0≤g i ∧ g i≤2*Real.arcsin (U:ℝ) := by
    let v := if rev then M (finRotate N i) else C.next (M i)
    have hl := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_pos C) v
    have hu := ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) hc (by norm_num [upperRadius,upperRadiusQ]) hc.covering v).2
    change _≤Real.arcsin upperRadius/Real.pi at hu
    have he := (le_div_iff₀ Real.pi_pos).mp hu
    change 0≤2*Real.pi*(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) v ∧ 2*Real.pi*(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) v≤2*Real.arcsin upperRadius
    constructor
    · positivity
    · linarith only [he]
  have tot : (∑ i,g i)=2*Real.pi := by
    simp only [g,←Finset.mul_sum]
    have s : ∑ i,(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) (if rev then M (finRotate N i) else C.next (M i))=1 := by
      cases h : rev
      · simp only [Bool.false_eq_true,ite_false,(boundary_next_eq_finRotate C)]
        exact ((M.trans (finRotate C.count)).sum_comp (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C)).trans (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_sum C)
      · simp only [ite_true]; exact (((finRotate N).trans M).sum_comp (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C)).trans (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_sum C)
    rw [s,mul_one]
  have step (i : Fin N) :
      let a := reflected rev (C.switch (O.edge i))
      let b := reflected rev (C.switch (O.edge (finRotate N i)))
      cross a b=Real.sin (g i) ∧ sqDist a b=2*(1-Real.cos (g i)) := by
    dsimp only
    have h1 := O.step i
    have h2 := O.step (finRotate N i)
    by_cases hr : rev = true
    · simp only [Classification.AnnularReading.Reading.edge,reflected,g,M,hr,ite_true] at h2 ⊢
      have h := switch_step C (O.map (finRotate N (finRotate N i)))
      rw [(boundary_next_eq_finRotate C),h2] at h
      rw [reflect_cross,reflect_distance,sqDist_swap]
      exact ⟨by dsimp [cross] at h ⊢; linarith only [h.1],h.2⟩
    · simp only [Classification.AnnularReading.Reading.edge,reflected,g,M,hr] at h1 ⊢
      rw [h1,← (boundary_next_eq_finRotate C)]
      exact switch_step C _
  refine ⟨fun i => g (e i),fun i => dom _,(e.sum_comp g).trans tot,?_⟩
  intro i
  have hi : (e i).val = i.val := rfl
  simp only [cycle,List.getElem_ofFn,Int.cast_one,one_mul,zero_add]
  rw [←hi,←Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val (e i),anchor,anchor]
  exact step (e i)

private def rimEdges : List (Fin 17 × Fin 17) := List.ofFn (fun i : Fin 17=>(i,finRotate 17 i))
private def clipEdges (tip : Fin 17) : List (Fin 17 × Fin 17) := List.ofFn (fun i : Fin 16=>(keep tip i,keep tip (finRotate 16 i)))
private theorem split_edges : ∀ t : Fin 17,
    ((clipEdges t)++[(t-1,t),(t,t+1),(t+1,t-1)]).Perm ((rimEdges)++[(t-1,t+1),(t+1,t-1)]) := by native_decide

private theorem polygon_cut (p : Fin 17 → Point) (t : Fin 17) :
    (∑ i : Fin 16,cross (p (keep t i)) (p (keep t (finRotate 16 i))))/2=
      (∑ i : Fin 17,cross (p i) (p (finRotate 17 i)))/2-
      (cross (p (t-1)) (p t)+cross (p t) (p (t+1))+cross (p (t+1)) (p (t-1)))/2 := by
  let v (e : Fin 17 × Fin 17):=cross (p e.1) (p e.2)
  have h:=((split_edges t).map v).sum_eq
  simp only [rimEdges,clipEdges,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.map_ofFn,List.sum_ofFn,List.sum_cons,List.sum_nil,add_zero,v,Function.comp_apply] at h
  have opp : cross (p (t-1)) (p (t+1))+cross (p (t+1)) (p (t-1))=0 := by unfold cross; ring
  linarith only [h,opp]

theorem signed_triangle (hn : NormalizedCover d σ) (f : VoronoiFace d) (a b c : Fin 28)
    (edge : (a,b)∈sides f) (hc : c∈f.val) (ca : c≠a) (cb : c≠b) :
    Geometry.UnitDiskVoronoi.VoronoiStarArea.area f=(cross (d a) (d b)+cross (d b) (d c)+cross (d c) (d a))/2 := by
  obtain ⟨k,H⟩:=corner_of_edge hn f edge
  rw [H.vertices] at hc
  have ck : c=k:=Finset.mem_singleton.mp ((Finset.mem_insert.mp ((Finset.mem_insert.mp hc).resolve_left ca)).resolve_left cb)
  change area2 f/2=_
  rw [H.area,←ck]

namespace Chart

variable (L : Chart A hQ E w)

def witness (f : Face) : VoronoiFace d := if h : f∈faces w then (L.real_face f h).choose else E.val

def point (a : Site) : Point := reflected L.reverse (if h:a.val<17 then C.switch (L.ownerMap.edge ⟨a.val,h⟩)
  else if a.val<43 then d (L.label a.val) else (L.witness ((faces w).getD (a.val-43) Face.ear)).witness)

theorem anchor (i : Fin 17) : L.point (siteAt i.val)=reflected L.reverse (C.switch (L.ownerMap.edge i)) := by
  simp [point,siteAt,Fin.ofNat,Nat.mod_eq_of_lt (show i.val<86 by omega),i.isLt]

theorem center {i : Nat} (low : 17 ≤ i) (high : i<43) : L.point (siteAt i)=reflected L.reverse (d (L.label i)) := by
  simp [point,siteAt,Fin.ofNat,Nat.mod_eq_of_lt (show i<86 by omega),Nat.not_lt.mpr low,high]

theorem owner_point (i : Fin 17) : L.point (siteAt (owner i))=reflected L.reverse (d (C.owner (L.ownerMap.map i))) := by
  rw [L.center (by dsimp [owner]; omega) (by dsimp [owner]; omega),L.owner_label]

theorem shell_point (i : Fin 9) : L.point (siteAt (shell i))=reflected L.reverse (d (A.rim.vertex (L.shellMap.map i))) := by
  rw [L.center (by dsimp [shell]; omega) (by dsimp [shell]; omega),L.shell_label]

theorem vertex_bounds (f : Face) {i : Nat} (hi : i∈vertices w f) : 17 ≤ i ∧ i<43 := by
  cases f <;> simp only [vertices,List.mem_cons,List.not_mem_nil,or_false] at hi
  all_goals rcases hi with rfl|rfl|rfl <;> dsimp only [owner,shell] <;> omega

theorem index (i : Site) : siteAt i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem leg_paid (hc : NormalizedCover d upperRadius) {a b : Site} (h : leg w a.val b.val=true) :
    sqDist (L.point a) (L.point b)≤upperRadius^2 := by
  by_cases small : a.val<17
  · let i:Fin 17:=⟨a.val,small⟩
    have key : b.val=17+a.val ∨ b.val=17+(a.val+1)%17 := of_decide_eq_true (by simpa only [leg,ite_eq_left small] using h)
    have left : sqDist (C.switch (L.ownerMap.edge i)) (d (C.owner (L.ownerMap.map i)))≤upperRadius^2 ∧
        sqDist (C.switch (L.ownerMap.edge i)) (d (C.owner (L.ownerMap.map (finRotate 17 i))))≤upperRadius^2 := by
      have s:=L.ownerMap.step i
      have p := C.switch_cells (L.ownerMap.edge i)
      have u := cell_distance_le hc.covering p.1
      have v := cell_distance_le hc.covering p.2
      rw [(boundary_next_eq_finRotate C)] at v
      by_cases rev : L.reverse = true
      · simp only [Classification.AnnularReading.Reading.edge,rev,ite_true] at s u v ⊢
        exact ⟨s ▸ v,u⟩
      · simp only [Classification.AnnularReading.Reading.edge,rev] at s u v ⊢
        exact ⟨u,s.symm ▸ v⟩
    have beginAt : a=siteAt i.val := (index a).symm
    rw [beginAt,L.anchor]
    rcases key with e|e
    · have eq : b=siteAt (owner i) := (index b).symm.trans (congrArg siteAt e)
      rw [eq,L.owner_point,reflected_distance]; exact left.1
    · have eq : b=siteAt (owner (finRotate 17 i)) := by
        rw [←index b]; apply congrArg siteAt; simpa only [owner,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,i] using e
      rw [eq,L.owner_point,reflected_distance]; exact left.2
  · by_cases lifted : 43≤a.val
    · have hh := h
      simp only [leg,ite_eq_right small,ite_eq_left lifted] at hh
      cases Erow : (faces w)[a.val-43]? with
      | none => simp [Erow] at hh
      | some f =>
        have hmem := List.mem_of_getElem? Erow
        have hv : b.val∈vertices w f := by simpa only [Erow,decide_eq_true_eq] using hh
        have hb:=vertex_bounds f hv
        have wb : L.label b.val∈(L.witness f).val := by
          rw [witness,dite_eq_left hmem]; exact (L.real_face f hmem).choose_spec b.val hv
        have pa : L.point a=reflected L.reverse (L.witness f).witness := by
          simp [point,small,Nat.not_lt.mpr lifted,List.getD_eq_getElem?_getD,Erow]
        rw [pa,←index b,L.center hb.1 hb.2,reflected_distance]
        exact cell_distance_le hc.covering ((L.witness f).witness_mem hc.no_three_collinear _ wb)
    · simp [leg,small,lifted] at h

theorem ordered (hc : NormalizedCover d upperRadius) : Ordered (cycle 0 17) L.point := by
  obtain ⟨g,H,G,h⟩:=boundary_winding L.ownerMap L.point L.anchor hc
  exact ⟨g,H,G,fun i=>(h i).1⟩

theorem owners : DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 17 17) L.point=DiskCovering.N28.Lower.B17.TwoDeep.ownerPolygon C := by
  rw [B16.LowDegree.UnmarkedRing.Layout.cycle_points L.point _ L.owner_point,
    area_read L.ownerMap (fun j => d (C.owner j))]
  change (∑ i,cross (d (C.owner i)) (d (C.owner (finRotate _ i))))/2=_
  simp only [DiskCovering.N28.Lower.B17.TwoDeep.ownerPolygon,(boundary_next_eq_finRotate C)]

theorem shell_area : DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 34 9) L.point=B16.LowDegree.DeepPayment.outerArea A := by
  rw [B16.LowDegree.UnmarkedRing.Layout.cycle_points L.point _ L.shell_point,
    area_read L.shellMap (fun j => d (A.rim.vertex j))]
  rfl
private theorem ear_area :
    let t:=tip w
    let p i:=reflected L.reverse (d (C.owner (L.ownerMap.map i)))
    Geometry.UnitDiskVoronoi.VoronoiStarArea.area E.val=(cross (p (t-1)) (p t)+cross (p t) (p (t+1))+cross (p (t+1)) (p (t-1)))/2 := by
  let t:=tip w
  let o (i : Fin 17):=C.owner (L.ownerMap.map i)
  have hset:E.val.val={o (t-1),o t,o (t+1)}:=L.cut
  have atF (i : Fin 17) (e : i=t-1 ∨ i=t ∨ i=t+1) : o i∈E.val.val := by
    rcases e with rfl|rfl|rfl <;> simp [hset]
  have sep (i : Fin 17) : i-1≠i ∧ i+1≠i ∧ i+1≠i-1 := by revert i; decide
  have inj : Function.Injective o:=C.owner_injective.comp L.ownerMap.map.injective
  have u:=atF (t-1) (Or.inl rfl)
  have v:=atF t (Or.inr (Or.inl rfl))
  have z:=atF (t+1) (Or.inr (Or.inr rfl))
  have step (i : Fin 17) := L.ownerMap.step i
  by_cases rev:L.reverse=true
  · have move : C.next (L.ownerMap.map (t+1))=L.ownerMap.map t := by
      simpa only [rev,ite_true,(boundary_next_eq_finRotate C),finRotate_apply] using step t
    have dir:=boundary_face_directed C A.diagram.normalized A.diagram.radius_lt_half (L.ownerMap.map (t+1)) E.val z (by rw [move]; exact v)
    rw [move] at dir
    have h:=signed_triangle A.diagram.normalized E.val (o (t+1)) (o t) (o (t-1)) dir u (inj.ne (sep t).2.2.symm) (inj.ne (sep t).1)
    change Geometry.UnitDiskVoronoi.VoronoiStarArea.area E.val=(cross (reflected L.reverse (d (o (t-1)))) (reflected L.reverse (d (o t)))+
      cross (reflected L.reverse (d (o t))) (reflected L.reverse (d (o (t+1))))+
      cross (reflected L.reverse (d (o (t+1)))) (reflected L.reverse (d (o (t-1)))))/2
    simp only [rev,reflected,ite_true,reflect_cross]
    unfold cross at h ⊢; linarith only [h]
  · have move : C.next (L.ownerMap.map (t-1))=L.ownerMap.map t := by
      have h:=step (t-1)
      rw [ite_eq_right rev,finRotate_apply,sub_add_cancel] at h
      simpa only [(boundary_next_eq_finRotate C)] using h.symm
    have dir:=boundary_face_directed C A.diagram.normalized A.diagram.radius_lt_half (L.ownerMap.map (t-1)) E.val u (by rw [move]; exact v)
    rw [move] at dir
    have h:=signed_triangle A.diagram.normalized E.val (o (t-1)) (o t) (o (t+1)) dir z (inj.ne (sep t).2.2) (inj.ne (sep t).2.1)
    simpa only [reflected,ite_eq_right rev] using h

theorem clipped_area : DiskCovering.N28.Lower.Energy.Area.Network.area (retained (tip w)) L.point=DiskCovering.N28.Lower.B17.TwoDeep.clippedPolygon C E := by
  let p i:=reflected L.reverse (d (C.owner (L.ownerMap.map i)))
  have own:=L.owners
  rw [B16.LowDegree.UnmarkedRing.Layout.cycle_points L.point _ L.owner_point] at own
  have cut:=polygon_cut p (tip w)
  change (∑ i : Fin 16,cross (p (keep (tip w) i)) (p (keep (tip w) (finRotate 16 i))))/2=_ at cut
  change (∑ i : Fin 17,cross (p i) (p (finRotate 17 i)))/2=DiskCovering.N28.Lower.B17.TwoDeep.ownerPolygon C at own
  rw [own,←L.ear_area] at cut
  unfold retained area
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,Int.cast_one,one_mul,L.owner_point]
  exact cut

theorem physical (hc : NormalizedCover d upperRadius) (r : Row)
    (P : DiskCovering.N28.Lower.B17.TwoDeep.clippedPolygon C E≤(capAt r 0:ℝ)*upperRadius^2)
    (S : B16.LowDegree.DeepPayment.outerArea A≤(capAt r 1:ℝ)*upperRadius^2)
    (q : Charge) (hq : shape w r q=true) : q.Physical L.point := by
  have radiusEq : (U:ℝ) = upperRadius := by norm_num [U,DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal,upperRadius,upperRadiusQ]
  cases q with
  | rod a b p l =>
    obtain ⟨h,ok⟩:=Bool.and_eq_true_iff.mp hq
    have eq:l=1:=of_decide_eq_true h
    simpa only [DiskCovering.N28.Lower.Energy.Area.Network.Charge.Physical,DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized,eq,Rat.cast_one,one_mul,radiusEq] using L.leg_paid hc ok
  | diagonal a _ =>
    have h:=of_decide_eq_true (p:=a.val<17) hq
    let i:Fin 17:=⟨a.val,h⟩
    change sqNorm (L.point a)=1
    rw [←index a,L.anchor i,reflected_norm]; exact C.switch_unit _
  | upperArea arcs _ c =>
    rcases of_decide_eq_true hq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa only [DiskCovering.N28.Lower.Energy.Area.Network.Charge.Physical,DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized,L.clipped_area,radiusEq] using P
    · simpa only [DiskCovering.N28.Lower.Energy.Area.Network.Charge.Physical,DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized,L.shell_area,radiusEq] using S
  | lowerArea arcs _ c =>
    have eq : arcs=cycle 0 17:=of_decide_eq_true hq
    subst arcs; exact L.ordered hc
  | _ => simp [shape] at hq

end Chart
end
end DiskCovering.N28.Lower.B17.MarkedBase
