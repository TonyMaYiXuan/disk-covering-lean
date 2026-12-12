module

public import DiskCovering.N25.Lower.Classification.BoundarySteps
public import DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.Lift
public import DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.FourSteps
public import DiskCovering.N25.Lower.Classification.Annulus.ShortFan
public import DiskCovering.N25.Lower.Classification.B14FaceBudget

@[expose] public section

/-! The word of the true fourteen-owner annulus. Its increments use the
positive owner orientation after interchanging the endpoints when needed.
A common shell vertex sees every intervening owner. Each unit step is one
positively oriented original Voronoi face. -/

namespace DiskCovering.N25.Lower.Classification.B14AnnularWord
open Root (radius_lt_quarter)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.Rod (orient)

open B15.K9.Exterior.SupportOrder.NineExterior DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock) [NeZero D.size]
abbrev Lifted := B15.K9.Exterior.SupportOrder.NineExterior.Lift.CyclicLift (C.centralSupporter D)

def first (L : Lifted C D) (j : Fin D.size) : Fin C.boundary.count :=
  if L.reverse then C.centralSupporter D (finRotate D.size j) else C.centralSupporter D j

def last (L : Lifted C D) (j : Fin D.size) : Fin C.boundary.count :=
  if L.reverse then C.centralSupporter D j else C.centralSupporter D (finRotate D.size j)

theorem ends (L : Lifted C D) (j : Fin D.size) :
    DiskCovering.N25.Lower.Classification.Annulus.Endpoints C D (finRotate D.size j) (first C D L j) (last C D L j) := by
  cases h : L.reverse <;>
    simp [DiskCovering.N25.Lower.Classification.Annulus.Endpoints,first,last,h,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous]

theorem gap (L : Lifted C D) (j : Fin D.size) :
    L.increment j=B15.K9.Exterior.SupportOrder.NineExterior.Arc.position (first C D L j) (last C D L j) := by
  rw [L.increment_eq_position (B15.K9.Exterior.SupportOrder.NineExterior.Lift.nonconstant C D)]
  cases h : L.reverse <;> simp only [first,last,h,Bool.false_eq_true,ite_false,ite_true]

theorem gap_bound (hB : C.boundary.count=14) (L : Lifted C D) (j : Fin D.size) :
    L.increment j ≤ 3 := by
  let q := if L.reverse then C.centralSupporter D j else C.centralSupporter D (finRotate D.size j)
  have shortComp : L.increment j < C.boundary.count-4 := by
    by_contra h
    apply outside_four_steps C D q
    intro i
    have c := L.complement_arc_bound j i
    have cq : B15.K9.Exterior.SupportOrder.NineExterior.Arc.position q (C.centralSupporter D i)≤C.boundary.count-L.increment j := by
      cases hr : L.reverse <;> simpa only [q,hr,Bool.false_eq_true,ite_false,ite_true] using c
    omega
  have hh := DiskCovering.N25.Lower.Classification.Annulus.endpoints_on C D (finRotate D.size j) (ends C D L j)
  have span := DiskCovering.N25.Lower.Classification.Annulus.common_span C D (finRotate D.size j) hh.1 hh.2
  let a := first C D L j
  let b := last C D L j
  have ha := a.isLt
  have hb := b.isLt
  have hg : L.increment j=B15.K9.Exterior.SupportOrder.NineExterior.Arc.position a b := gap C D L j
  change min ((a.val-b.val)+(b.val-a.val)) (C.boundary.count-((a.val-b.val)+(b.val-a.val))) ≤ C.boundary.count-11 at span
  rw [B15.K9.Exterior.SupportOrder.NineExterior.Lift.position_linear] at hg
  split_ifs at hg <;> omega

private theorem coord (hB : C.boundary.count=14) (a : Fin C.boundary.count) {d : Nat} (hd : d≤3) :
    DiskCovering.N25.Lower.Classification.Annulus.coordinate a (B15.K9.Exterior.SupportOrder.NineExterior.Arc.point a d)=(d:ℤ) := by
  have ha := a.isLt
  simp only [hB] at ha
  simp only [DiskCovering.N25.Lower.Classification.Annulus.coordinate,B15.K9.Exterior.SupportOrder.NineExterior.Arc.point,Fin.val_mk,hB]
  split_ifs <;> omega

private theorem span_of_adj (hB : C.boundary.count=14) (noChord : DiskCovering.N25.Lower.Classification.B14FaceBudget.NoChord C)
    (a b : Fin C.boundary.count) (h : VoronoiAdjacent C.center (C.boundary.owner a) (C.boundary.owner b)) :
    DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan a b≤1 := by
  have ha := a.isLt
  have hb := b.isLt
  rcases noChord a b h with h | h
  all_goals
    have he := congrArg Fin.val h
    simp only [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next,Fin.val_mk,hB] at he
    simp only [DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan,hB]
    omega

theorem on_run (hB : C.boundary.count=14) (full : C.centralBlock=interiorSites C.center)
    (noChord : DiskCovering.N25.Lower.Classification.B14FaceBudget.NoChord C) (L : Lifted C D) (j : Fin D.size) (t : Nat)
    (ht : t≤L.increment j) :
    DiskCovering.N25.Lower.Classification.Annulus.OnFan C D (finRotate D.size j) (B15.K9.Exterior.SupportOrder.NineExterior.Arc.point (first C D L j) t) := by
  have ep := ends C D L j
  have both := DiskCovering.N25.Lower.Classification.Annulus.endpoints_on C D (finRotate D.size j) ep
  have hg := gap_bound C D hB L j
  have endAt : B15.K9.Exterior.SupportOrder.NineExterior.Arc.point (first C D L j) (L.increment j)=last C D L j := by
    rw [gap C D L j,B15.K9.Exterior.SupportOrder.NineExterior.Arc.point_position]
  by_cases h0 : t=0
  · simpa only [h0,B15.K9.Exterior.SupportOrder.NineExterior.Arc.point_zero] using both.1
  by_cases he : t=L.increment j
  · simpa only [he,endAt] using both.2
  apply DiskCovering.N25.Lower.Classification.Annulus.intermediate C D (finRotate D.size j) full (by omega) (by omega) ep
  · rw [coord C hB _ (by omega)]; omega
  · rw [coord C hB _ (by omega),←endAt,coord C hB _ hg]; omega
  · intro a b _ _ hab
    exact span_of_adj C hB noChord a b hab

theorem original_face (hB : C.boundary.count=14) (full : C.centralBlock=interiorSites C.center)
    (noChord : DiskCovering.N25.Lower.Classification.B14FaceBudget.NoChord C) (L : Lifted C D) (j : Fin D.size) (t : Nat)
    (ht : t<L.increment j) :
    let a := B15.K9.Exterior.SupportOrder.NineExterior.Arc.point (first C D L j) t
    let b := B15.K9.Exterior.SupportOrder.NineExterior.Arc.point (first C D L j) (t+1)
    let shell := D.vertex (finRotate D.size j)
    ({C.boundary.owner a,C.boundary.owner b,shell} : Finset (Fin C.m))∈voronoiFaces C.center ∧
      0<orient (C.center (C.boundary.owner a)) (C.center (C.boundary.owner b)) (C.center shell) := by
  let a := B15.K9.Exterior.SupportOrder.NineExterior.Arc.point (first C D L j) t
  let b := B15.K9.Exterior.SupportOrder.NineExterior.Arc.point (first C D L j) (t+1)
  let shell := D.vertex (finRotate D.size j)
  have nb : C.boundary.next a=b := by rw [C.boundary_next_eq_rotate]; exact (B15.K9.Exterior.SupportOrder.NineExterior.Arc.point_succ _ _).symm
  have oo := C.boundary_step_adjacent a
  rw [nb] at oo
  have sa := on_run C D hB full noChord L j t ht.le
  have sb := on_run C D hB full noChord L j (t+1) (by omega)
  have hm := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces
    C.normalizedCover C.private_points oo sb sa.symm
  have hr : ρ < 1/2 := C.radius_lt.trans (radius_lt_quarter.trans (by norm_num))
  let f : VoronoiFace C.center := ⟨_,hm⟩
  have firstM : C.boundary.owner a ∈ f.val := by simp [f]
  have lastM : C.boundary.owner (C.boundary.next a)∈f.val := by rw [nb]; simp [f]
  have h := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_third_left C.boundary C.normalizedCover hr a f
    firstM lastM (show shell∈f.val by simp [f,shell]) sa.1.symm (by rw [nb]; exact sb.1.symm)
  exact ⟨hm,by simpa only [nb] using h⟩

omit [NeZero D.size] in
private theorem rim_orientation (j : Fin D.size) :
    0<orient (C.center (D.vertex j)) (C.center (D.support j)) (C.center (D.vertex (finRotate D.size j))) := by
  obtain ⟨v,hv,_,_,_,ha,hb,hp⟩ := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners
    C.normalizedCover (D.outsideFace j) (D.outside_edge j)
  rw [D.outside_vertices] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  have eq : v=D.support j := hv.elim (fun h => False.elim (ha h.symm))
    (fun h => h.elim (fun t => False.elim (hb t.symm)) id)
  rw [eq] at hp
  rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.orient_rotate (C.center (D.vertex (finRotate D.size j)))
    (C.center (D.vertex j)) (C.center (D.support j))]
  exact hp

omit [NeZero D.size] in
theorem owner_ne_vertex (i : Fin C.boundary.count) (j : Fin D.size) : C.boundary.owner i≠D.vertex j := by
  have hi : C.boundary.owner i∈unitBoundaryCells C.center :=
    (C.boundary.owner_range _).mpr ⟨i,rfl⟩
  have hj := mem_interiorSites.mp (C.centralCutData.interior (Finset.mem_inter.mp (D.vertex_mem j)).1)
  intro h
  exact hj (h ▸ hi)

/-- A backwards lifted fan would put two distinct original triangles on the
same oriented shell-to-owner halfedge. This rules out reflection of the
physical outer polygon independently of any numerical certificate. -/
theorem forward (hB : C.boundary.count=14) (full : C.centralBlock=interiorSites C.center)
    (noChord : DiskCovering.N25.Lower.Classification.B14FaceBudget.NoChord C) (L : Lifted C D) : L.reverse=false := by
  by_contra h
  have rev : L.reverse=true := by cases he : L.reverse <;> simp [he] at *
  obtain ⟨j,hj⟩ : ∃ j,0<L.increment j := by
    by_contra! hn
    have zero (j : Fin D.size) : L.increment j=0 := Nat.eq_zero_of_le_zero (hn j)
    have tot := L.increment_sum
    simp only [zero,Finset.sum_const_zero,hB] at tot
    omega
  let j₁ := finRotate D.size j
  let j₂ := finRotate D.size j₁
  let s := C.centralSupporter D j₁
  let n := C.boundary.next s
  let x := D.vertex j₁
  let u := C.boundary.owner s
  let v := C.boundary.owner n
  let k := D.vertex j₂
  have point0 : B15.K9.Exterior.SupportOrder.NineExterior.Arc.point (first C D L j) 0 = s := by
    simp only [B15.K9.Exterior.SupportOrder.NineExterior.Arc.point_zero, first, rev, ite_true, s, j₁]
  have point1 : B15.K9.Exterior.SupportOrder.NineExterior.Arc.point (first C D L j) (0+1)=n := by
    rw [B15.K9.Exterior.SupportOrder.NineExterior.Arc.point_succ,B15.K9.Exterior.SupportOrder.NineExterior.Arc.point_zero]
    simp only [first,rev,ite_true,n,s,j₁,C.boundary_next_eq_rotate]
  have p := original_face C D hB full noChord L j 0 hj
  dsimp only at p
  rw [point0,point1] at p
  have face : ({u,v,x} : Finset (Fin C.m))∈voronoiFaces C.center := p.1
  have pos : 0<orient (C.center u) (C.center v) (C.center x) := p.2
  have huo : u=D.support j₁ := C.centralSupporter_owner D j₁
  have rim : ({x,u,k} : Finset (Fin C.m))∈voronoiFaces C.center := by
    have hh := (D.outsideFace j₁).property
    rw [D.outside_vertices] at hh
    rw [huo]
    convert hh using 1
    ext a
    simp only [x,k,j₂,Finset.mem_insert,Finset.mem_singleton]
    tauto
  have rup : 0<orient (C.center x) (C.center u) (C.center k) := by
    rw [huo]
    exact rim_orientation C D j₁
  have hvx : v≠x := owner_ne_vertex C D n j₁
  have hux : u≠x := owner_ne_vertex C D s j₁
  have huv : u≠v := C.boundary.neighbor_labels_ne (by omega) s
  have hxk : x≠k := D.consecutive_ne C.normalizedCover j₁
  have huk : u≠k := owner_ne_vertex C D s j₂
  have hvk : v≠k := owner_ne_vertex C D n j₂
  have p₀ : 0<orient (C.center x) (C.center u) (C.center v) := by
    rw [←DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.orient_rotate]; exact pos
  have contra := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.orient_other_face C.normalizedCover hux.symm hvx.symm huv hxk huk hvk
    (by
      convert face using 1
      ext a
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto) rim p₀
  have opp : orient (C.center u) (C.center x) (C.center k)= -orient (C.center x) (C.center u) (C.center k) := by
    simp only [orient,cross,vsub]; ring
  rw [opp] at contra
  linarith

structure Physical (L : Lifted C D) : Prop where
  positive_order : L.reverse=false
  total : (∑ j,L.increment j)=14
  small : ∀ j,L.increment j≤3
  face : ∀ j t,t<L.increment j →
    let a := B15.K9.Exterior.SupportOrder.NineExterior.Arc.point (C.centralSupporter D j) t
    let b := B15.K9.Exterior.SupportOrder.NineExterior.Arc.point (C.centralSupporter D j) (t+1)
    let x := D.vertex (finRotate D.size j)
    ({C.boundary.owner a,C.boundary.owner b,x} : Finset (Fin C.m))∈voronoiFaces C.center ∧
      0<orient (C.center (C.boundary.owner a)) (C.center (C.boundary.owner b)) (C.center x)
  support_face : ∀ j,({D.vertex j,D.support j,D.vertex (finRotate D.size j)} : Finset (Fin C.m))∈
    voronoiFaces C.center ∧ 0<orient (C.center (D.vertex j)) (C.center (D.support j))
      (C.center (D.vertex (finRotate D.size j)))

theorem physical (hB : C.boundary.count=14) (full : C.centralBlock=interiorSites C.center)
    (noChord : DiskCovering.N25.Lower.Classification.B14FaceBudget.NoChord C) : ∃ L : Lifted C D,Physical C D L := by
  obtain ⟨L⟩ := B15.K9.Exterior.SupportOrder.NineExterior.Lift.actual_lift C D
  have hrev := forward C D hB full noChord L
  refine ⟨L,hrev,L.increment_sum.trans hB,gap_bound C D hB L,?_,?_⟩
  · intro j t ht
    simpa only [first,hrev,Bool.false_eq_true,ite_false] using original_face C D hB full noChord L j t ht
  · intro j
    have hf := (D.outsideFace j).property
    rw [D.outside_vertices] at hf
    refine ⟨?_, rim_orientation C D j⟩
    convert hf using 1
    ext a
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto

end
end DiskCovering.N25.Lower.Classification.B14AnnularWord
