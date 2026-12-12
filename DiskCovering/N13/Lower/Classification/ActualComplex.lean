module

public import DiskCovering.N13.Lower.Classification.Stellar
public import DiskCovering.N13.Lower.Combinatorics.RootFace
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink
public import DiskCovering.Geometry.UnitDiskVoronoi.ActualLinks

@[expose] public section

namespace DiskCovering.N13.Lower.Classification.Reduction
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.Rod.UnitDiskVoronoi
open scoped Classical

def WitnessFace.vertices {m : ℕ} (f : WitnessFace m) : Finset (Fin m) := {f.a,f.b,f.c}

def faceSets {m b : ℕ} {r : ℝ} (M : RodMesh m b r) : DiskCovering.N13.Lower.Combinatorics.Orbit.RootFace.Complex (Fin m) :=
  (M.faces.map WitnessFace.vertices).toFinset

def WitnessFace.distinct {m : ℕ} (f : WitnessFace m) : Prop :=
  f.a ≠ f.b ∧ f.b ≠ f.c ∧ f.a ≠ f.c

noncomputable def realFace {R : ℝ} (D : RadialStrictVoronoiCover 13 R)
    (f : D.Face) : WitnessFace D.m := ⟨f.labels 0, f.labels 1, f.labels 2, D.witness f⟩

private theorem actual_list {R : ℝ} (D : RadialStrictVoronoiCover 13 R) :
    (actualMesh D).faces = List.ofFn (fun i => realFace D ((Fintype.equivFin D.Face).symm i)) := rfl

theorem actual_members {R : ℝ} (D : RadialStrictVoronoiCover 13 R) (f : WitnessFace D.m) :
    f ∈ (actualMesh D).faces ↔ ∃ t : D.Face, realFace D t = f := by
  rw [actual_list, List.mem_ofFn]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, hi⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(Fintype.equivFin D.Face) t, by simp⟩

private theorem vertices_realFace {R : ℝ} (D : RadialStrictVoronoiCover 13 R) (t : D.Face) :
    (realFace D t).vertices = t.val := t.linkTriangle_vertices

theorem actual_faceSets {R : ℝ} (D : RadialStrictVoronoiCover 13 R) :
    faceSets (actualMesh D) = D.faces := by
  ext S
  simp only [faceSets, List.mem_toFinset, List.mem_map, actual_members]
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    rw [vertices_realFace]
    exact f.property
  · intro h
    let f : D.Face := ⟨S,h⟩
    exact ⟨realFace D f, ⟨f,rfl⟩, vertices_realFace D f⟩

theorem actual_regular_edge {R : ℝ} (D : RadialStrictVoronoiCover 13 R)
    {e : Finset (Fin D.m)} (he : e ∈ voronoiEdges D.center) :
    (DiskCovering.N13.Lower.Combinatorics.Orbit.RootFace.cofaces (faceSets (actualMesh D)) e).card =
      if e ∈ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.boundary) then 1 else 2 := by
  rw [actual_faceSets]
  exact (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.face_incidence D.boundary) D.normalizedCover D.rho_half e he

theorem actual_euler {R : ℝ} (D : RadialStrictVoronoiCover 13 R) :
    D.m + (faceSets (actualMesh D)).card = (voronoiEdges D.center).card + 1 := by
  rw [actual_faceSets]
  have h := D.actual_euler
  omega

private noncomputable def model {R : ℝ} (D : RadialStrictVoronoiCover 13 R) :
    RadialDiagram D.center D.rho := ⟨D.normalizedCover, D.rho_half, D.boundary⟩

/-- The edge relation used here is defined only from the listed face incidences. -/
def faceAdj {m : ℕ} (fs : List (WitnessFace m)) (u v : Fin m) : Prop :=
  u ≠ v ∧ ∃ f ∈ fs, u ∈ f.vertices ∧ v ∈ f.vertices

def linkAdj {m : ℕ} (fs : List (WitnessFace m)) (v i j : Fin m) : Prop :=
  i ≠ j ∧ i ≠ v ∧ j ≠ v ∧ ∃ f ∈ fs, v ∈ f.vertices ∧ i ∈ f.vertices ∧ j ∈ f.vertices

private theorem adj_actual {R : ℝ} (D : RadialStrictVoronoiCover 13 R) (u v : Fin D.m) :
    faceAdj (actualMesh D).faces u v ↔ (actualLinkSkeleton D.center).Adj u v := by
  constructor
  · rintro ⟨huv, f, hf, hu, hv⟩
    obtain ⟨t, rfl⟩ := (actual_members D f).mp hf
    rw [vertices_realFace] at hu hv
    have hed := (t.linkTriangle_edge u v).mpr ⟨huv,hu,hv⟩
    exact (t.linkTriangle.valid_iff_edges_subset _).mp
      (t.linkTriangle_valid D.normalizedCover.no_three_collinear) _ hed
  · intro h
    have gp := D.normalizedCover
    obtain ⟨f, h₁, h₂⟩ := (model D).actualLink_edge_has_face gp.no_three_collinear
      gp.no_four_cocircular gp.no_boundary_circumcenter u v h
    exact ⟨h.1, realFace D f, (actual_members D _).mpr ⟨f,rfl⟩, h₁, h₂⟩

theorem actual_connected {R : ℝ} (D : RadialStrictVoronoiCover 13 R) (u v : Fin D.m) :
    Relation.ReflTransGen (faceAdj (actualMesh D).faces) u v := by
  let : NeZero D.m := ⟨D.positive.ne'⟩
  have hp := voronoiDualGraph_reachable D.center (model D).centers_in_disk u v
  induction hp with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail ((adj_actual D _ _).mpr he)

theorem actual_link_connected {R : ℝ} (D : RadialStrictVoronoiCover 13 R)
    (u i j : Fin D.m) (hi : faceAdj (actualMesh D).faces u i)
    (hj : faceAdj (actualMesh D).faces u j) :
    Relation.ReflTransGen (linkAdj (actualMesh D).faces u) i j := by
  have gp := D.normalizedCover
  have hp := (model D).actualLink_connected gp.no_three_collinear gp.no_four_cocircular
    gp.no_boundary_circumcenter u i j ((adj_actual D _ _).mp hi) ((adj_actual D _ _).mp hj)
  rw [SimpleGraph.reachable_iff_reflTransGen] at hp
  clear hi hj
  induction hp with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨h₁,h₂,h₃,f,hv,hx,hy⟩ := he
    exact ih.tail ⟨h₁,h₂,h₃,realFace D f,(actual_members D _).mpr ⟨f,rfl⟩,hv,hx,hy⟩

/-- The unpadded diagram orders the actual incident faces, cyclically at
an interior site and linearly between the two original rim neighbors at an owner. -/
theorem actual_interior_link {R : ℝ} (D : RadialStrictVoronoiCover 13 R)
    (v : Fin D.m) (hv : v ∉ D.boundaryOwners) :
    ∃ xs : List (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor D.center v), xs.Nodup ∧ 3 ≤ xs.length ∧
      (∀ x, x ∈ xs) ∧ (∀ x y, (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink D.center v).Adj x y ↔
        s(x,y) ∈ (Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map (fun ab => s(ab.1,ab.2))) := by
  obtain ⟨xs, hn, hl, hall, hedge, _⟩ :=
    Geometry.UnitDiskVoronoi.VoronoiInteriorLink.exists_ordered_internal_link D.normalizedCover hv
  exact ⟨xs,hn,hl,hall,hedge⟩

theorem actual_boundary_link {R : ℝ} (D : RadialStrictVoronoiCover 13 R) (k : Fin D.B) :
    ∃ xs : List (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor D.center (D.boundary.owner k)),
      xs.Nodup ∧ 2 ≤ xs.length ∧
      xs.head? = some (Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.nextNeighbor D.boundary D.normalizedCover D.rho_half k) ∧
      xs.getLast? = some (Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prevNeighbor D.boundary D.normalizedCover D.rho_half k) ∧
      (∀ x, x ∈ xs) ∧ (∀ x y, (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.activeLink D.center (D.boundary.owner k)).Adj x y ↔
        s(x,y) ∈ (xs.zip xs.tail).map (fun ab => s(ab.1,ab.2))) := by
  obtain ⟨xs,hn,hl,hh,ht,ha,he,_⟩ :=
    Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.exists_ordered_boundary_link D.boundary D.normalizedCover D.rho_half k
  exact ⟨xs,hn,hl,hh,ht,ha,he⟩

theorem actual_distinct {R : ℝ} (D : RadialStrictVoronoiCover 13 R)
    (f : WitnessFace D.m) (hf : f ∈ (actualMesh D).faces) : f.distinct := by
  obtain ⟨t, rfl⟩ := (actual_members D f).mp hf
  exact ⟨t.labels.injective.ne (by decide : (0 : Fin 3) ≠ 1),
    t.labels.injective.ne (by decide : (1 : Fin 3) ≠ 2),
    t.labels.injective.ne (by decide : (0 : Fin 3) ≠ 2)⟩

private theorem old_ne_new {m : ℕ} (i : Fin m) : i.castSucc ≠ Fin.last m := by
  intro h
  have hv := congrArg Fin.val h
  exact i.isLt.ne hv

private theorem old_eq_old {m : ℕ} (i j : Fin m) : i.castSucc = j.castSucc ↔ i = j :=
  Fin.castSucc_inj

@[simp] theorem lift_mem_vertices {m : ℕ} (f : WitnessFace m) (i : Fin m) :
    i.castSucc ∈ f.lift.vertices ↔ i ∈ f.vertices := by
  simp [WitnessFace.lift, WitnessFace.vertices]

@[simp] theorem last_not_mem_lift {m : ℕ} (f : WitnessFace m) :
    Fin.last m ∉ f.lift.vertices := by
  simp [WitnessFace.lift, WitnessFace.vertices, Ne.symm (old_ne_new _)]

def edgeMultiplicity {m : ℕ} (fs : List (WitnessFace m)) (x y : Fin m) : ℕ :=
  (fs.map (fun f => if x ∈ f.vertices ∧ y ∈ f.vertices then 1 else 0)).sum

theorem multiplicity_lift {m : ℕ} (fs : List (WitnessFace m)) (x y : Fin m) :
    edgeMultiplicity (fs.map WitnessFace.lift) x.castSucc y.castSucc = edgeMultiplicity fs x y := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simpa only [edgeMultiplicity, List.map_cons, List.sum_cons, lift_mem_vertices] using
      congrArg ((if x ∈ f.vertices ∧ y ∈ f.vertices then 1 else 0) + ·) ih

theorem multiplicity_lift_last {m : ℕ} (fs : List (WitnessFace m)) (x : Fin (m+1)) :
    edgeMultiplicity (fs.map WitnessFace.lift) x (Fin.last m) = 0 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change (if x ∈ f.lift.vertices ∧ Fin.last m ∈ f.lift.vertices then 1 else 0) +
      edgeMultiplicity (fs.map WitnessFace.lift) x (Fin.last m) = 0
    simp [ih]

set_option maxHeartbeats 2000000 in
private theorem star_old_count {m : ℕ} (f : WitnessFace m) (fs : List (WitnessFace m))
    (hd : f.distinct) (u v : Fin m) (hne : u ≠ v) :
    edgeMultiplicity (starFaces f fs) u.castSucc v.castSucc = edgeMultiplicity (f::fs) u v := by
  obtain ⟨hab,hbc,hac⟩ := hd
  have htail := multiplicity_lift fs u v
  simp only [edgeMultiplicity] at htail ⊢
  simp only [starFaces,List.map_cons,List.sum_cons,htail]
  simp only [WitnessFace.vertices, Finset.mem_insert, Finset.mem_singleton, old_eq_old, old_ne_new]
  by_cases u₁ : u = f.a <;> by_cases u₂ : u = f.b <;> by_cases u₃ : u = f.c <;>
    by_cases v₁ : v = f.a <;> by_cases v₂ : v = f.b <;> by_cases v₃ : v = f.c <;>
    simp_all

private theorem star_new_count {m : ℕ} (f : WitnessFace m) (fs : List (WitnessFace m))
    (hd : f.distinct) (u : Fin m) :
    edgeMultiplicity (starFaces f fs) u.castSucc (Fin.last m) =
      if u ∈ f.vertices then 2 else 0 := by
  obtain ⟨hab,hbc,hac⟩ := hd
  have htail := multiplicity_lift_last fs u.castSucc
  simp only [edgeMultiplicity] at htail ⊢
  simp only [starFaces,List.map_cons,List.sum_cons,htail]
  simp only [WitnessFace.vertices, Finset.mem_insert, Finset.mem_singleton, old_eq_old, old_ne_new,
    or_true, and_true]
  by_cases h₁ : u = f.a <;> by_cases h₂ : u = f.b <;> by_cases h₃ : u = f.c <;> simp_all

theorem stellar_distinct {m b : ℕ} {r : ℝ} {M : RodMesh m b r} {N : RodMesh (m+1) b r}
    (step : StellarStep M N) (hd : ∀ f ∈ M.faces, f.distinct) :
    ∀ g ∈ N.faces, g.distinct := by
  obtain ⟨f,fs,hm,hn,_⟩ := step.replacement
  have hf := hd f (by simp [hm])
  obtain ⟨hab,hbc,hac⟩ := hf
  intro g hg
  simp only [hn, starFaces, List.mem_cons, List.mem_map] at hg
  rcases hg with rfl | rfl | rfl | ⟨g,hg,rfl⟩
  · exact ⟨(old_eq_old _ _).not.mpr hab, old_ne_new _, old_ne_new _⟩
  · exact ⟨(old_eq_old _ _).not.mpr hbc, old_ne_new _, old_ne_new _⟩
  · exact ⟨(old_eq_old _ _).not.mpr hac.symm, old_ne_new _, old_ne_new _⟩
  · obtain ⟨h₁,h₂,h₃⟩ := hd g (by simp [hm,hg])
    exact ⟨(old_eq_old _ _).not.mpr h₁,(old_eq_old _ _).not.mpr h₂,(old_eq_old _ _).not.mpr h₃⟩

theorem history_distinct {R : ℝ} {D : RadialStrictVoronoiCover 13 R} {m : ℕ}
    {N : RodMesh m D.B D.rho} (h : StellarHistory (actualMesh D) N) :
    ∀ g ∈ N.faces, g.distinct := by
  induction h with
  | start => exact actual_distinct D
  | step _ hstep ih => exact stellar_distinct hstep ih

/-- Subdividing a triangle preserves each original edge incidence. Exactly
three new spokes occur, each with two incident faces. -/
theorem stellar_edge_counts {m b : ℕ} {r : ℝ} {M : RodMesh m b r} {N : RodMesh (m+1) b r}
    (step : StellarStep M N) (hd : ∀ f ∈ M.faces, f.distinct) :
    (∀ x y : Fin m, x ≠ y → edgeMultiplicity N.faces x.castSucc y.castSucc =
      edgeMultiplicity M.faces x y) ∧
    ∃ f ∈ M.faces, ∀ x : Fin m, edgeMultiplicity N.faces x.castSucc (Fin.last m) =
      if x ∈ f.vertices then 2 else 0 := by
  obtain ⟨f,fs,hm,hn,_⟩ := step.replacement
  have hf : f ∈ M.faces := by simp [hm]
  exact ⟨fun x y hxy => by simpa only [hm,hn] using star_old_count f fs (hd f hf) x y hxy,
    f,hf,fun x => by simpa only [hn] using star_new_count f fs (hd f hf) x⟩

theorem multiplicity_pos {m : ℕ} (fs : List (WitnessFace m)) (x y : Fin m) :
    0 < edgeMultiplicity fs x y ↔ ∃ f ∈ fs, x ∈ f.vertices ∧ y ∈ f.vertices := by
  induction fs with
  | nil => simp [edgeMultiplicity]
  | cons f fs ih =>
    change 0 < (if x ∈ f.vertices ∧ y ∈ f.vertices then 1 else 0) + edgeMultiplicity fs x y ↔ _
    by_cases h : x ∈ f.vertices ∧ y ∈ f.vertices
    · exact iff_of_true (by simp [h]) ⟨f,by simp,h⟩
    · rw [ite_eq_right h, zero_add, ih]
      constructor
      · rintro ⟨g,hg,hx,hy⟩
        exact ⟨g,by simp [hg],hx,hy⟩
      · rintro ⟨g,hg,hx,hy⟩
        rcases List.mem_cons.mp hg with rfl | hg
        · exact (h ⟨hx,hy⟩).elim
        · exact ⟨g,hg,hx,hy⟩

private theorem adj_comm {m : ℕ} (fs : List (WitnessFace m)) {i j : Fin m}
    (h : faceAdj fs i j) : faceAdj fs j i := by
  obtain ⟨hne,f,hf,hi,hj⟩ := h
  exact ⟨hne.symm,f,hf,hj,hi⟩

theorem stellar_connected {m b : ℕ} {r : ℝ} {M : RodMesh m b r} {N : RodMesh (m+1) b r}
    (step : StellarStep M N) (hd : ∀ f ∈ M.faces, f.distinct)
    (hc : ∀ u v, Relation.ReflTransGen (faceAdj M.faces) u v) :
    ∀ u v, Relation.ReflTransGen (faceAdj N.faces) u v := by
  obtain ⟨hold,f,_,hnew⟩ := stellar_edge_counts step hd
  have lift (a b' : Fin m) : Relation.ReflTransGen (faceAdj N.faces) a.castSucc b'.castSucc := by
    have hp := hc a b'
    induction hp with
    | refl => exact .refl
    | tail _ he ih =>
      apply ih.tail
      refine ⟨(old_eq_old _ _).not.mpr he.1, (multiplicity_pos _ _ _).mp ?_⟩
      rw [hold _ _ he.1]
      exact (multiplicity_pos _ _ _).mpr he.2
  have spoke : faceAdj N.faces f.a.castSucc (Fin.last m) := by
    refine ⟨old_ne_new _, (multiplicity_pos _ _ _).mp ?_⟩
    simp [hnew, WitnessFace.vertices]
  intro u v
  refine Fin.lastCases ?_ (fun a => ?_) u
  · refine Fin.lastCases Relation.ReflTransGen.refl (fun b' => ?_) v
    exact (Relation.ReflTransGen.single (adj_comm N.faces spoke)).trans (lift f.a b')
  · refine Fin.lastCases ?_ (fun b' => lift a b') v
    exact (lift a f.a).tail spoke

theorem history_connected {R : ℝ} {D : RadialStrictVoronoiCover 13 R} {m : ℕ}
    {N : RodMesh m D.B D.rho} (h : StellarHistory (actualMesh D) N) :
    ∀ u v, Relation.ReflTransGen (faceAdj N.faces) u v := by
  induction h with
  | start => exact actual_connected D
  | step hprev hstep ih => exact stellar_connected hstep (history_distinct hprev) ih

private theorem child_pair {m : ℕ} (f : WitnessFace m) (fs : List (WitnessFace m))
    {a b : Fin m} (hab : a ≠ b) (ha : a ∈ f.vertices) (hb : b ∈ f.vertices) :
    ∃ g ∈ starFaces f fs, a.castSucc ∈ g.vertices ∧ b.castSucc ∈ g.vertices ∧
      Fin.last m ∈ g.vertices := by
  let child (u v : Fin m) : WitnessFace (m+1) :=
    ⟨u.castSucc, v.castSucc, Fin.last m, f.witness⟩
  have pair (u v : Fin m) :
      u.castSucc ∈ (child u v).vertices ∧ v.castSucc ∈ (child u v).vertices ∧
        Fin.last m ∈ (child u v).vertices := by
    simp [child, WitnessFace.vertices]
  have h₁ : child f.a f.b ∈ starFaces f fs := List.mem_cons_self
  have h₂ : child f.b f.c ∈ starFaces f fs := List.mem_cons_of_mem _ List.mem_cons_self
  have h₃ : child f.c f.a ∈ starFaces f fs :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have ordered (u v : Fin m) (hg : child u v ∈ starFaces f fs) :
      ∃ g ∈ starFaces f fs, u.castSucc ∈ g.vertices ∧ v.castSucc ∈ g.vertices ∧
        Fin.last m ∈ g.vertices := ⟨_, hg, pair u v⟩
  have swapped (u v : Fin m) (hg : child u v ∈ starFaces f fs) :
      ∃ g ∈ starFaces f fs, v.castSucc ∈ g.vertices ∧ u.castSucc ∈ g.vertices ∧
        Fin.last m ∈ g.vertices :=
    ⟨_, hg, (pair u v).2.1, (pair u v).1, (pair u v).2.2⟩
  simp only [WitnessFace.vertices, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals first
    | exact (hab rfl).elim
    | exact ordered _ _ h₁
    | exact ordered _ _ h₂
    | exact ordered _ _ h₃
    | exact swapped _ _ h₁
    | exact swapped _ _ h₂
    | exact swapped _ _ h₃

private theorem old_link_path {m : ℕ} (f : WitnessFace m) (fs : List (WitnessFace m))
    {v i j : Fin m} (h : linkAdj (f::fs) v i j) :
    Relation.ReflTransGen (linkAdj (starFaces f fs) v.castSucc) i.castSucc j.castSucc := by
  obtain ⟨hij,hiv,hjv,g,hg,hv,hi,hj⟩ := h
  rcases List.mem_cons.mp hg with hgf | hg
  · subst g
    obtain ⟨p,hp,hv',hi',hn⟩ := child_pair f fs hiv.symm hv hi
    obtain ⟨q,hq,hv'',hj',hn'⟩ := child_pair f fs hjv.symm hv hj
    have h₁ : linkAdj (starFaces f fs) v.castSucc i.castSucc (Fin.last m) :=
      ⟨old_ne_new _, (old_eq_old _ _).not.mpr hiv, (old_ne_new _).symm,
        p,hp,hv',hi',hn⟩
    have h₂ : linkAdj (starFaces f fs) v.castSucc (Fin.last m) j.castSucc :=
      ⟨(old_ne_new _).symm,(old_ne_new _).symm,(old_eq_old _ _).not.mpr hjv,
        q,hq,hv'',hn',hj'⟩
    exact (Relation.ReflTransGen.single h₁).tail h₂
  · refine Relation.ReflTransGen.single ⟨(old_eq_old _ _).not.mpr hij,
      (old_eq_old _ _).not.mpr hiv,(old_eq_old _ _).not.mpr hjv,g.lift,?_,?_,?_,?_⟩
    · simp only [starFaces,List.mem_cons,List.mem_map]
      exact Or.inr (Or.inr (Or.inr ⟨g,hg,rfl⟩))
    · simpa using hv
    · simpa using hi
    · simpa using hj

private theorem link_comm {m : ℕ} (fs : List (WitnessFace m)) {v i j : Fin m}
    (h : linkAdj fs v i j) : linkAdj fs v j i := by
  obtain ⟨hne,hi,hj,f,hf,hv,ha,hb⟩ := h
  exact ⟨hne.symm,hj,hi,f,hf,hv,hb,ha⟩

def LinksConnected {m : ℕ} (fs : List (WitnessFace m)) : Prop :=
  ∀ v i j, faceAdj fs v i → faceAdj fs v j → Relation.ReflTransGen (linkAdj fs v) i j

theorem stellar_links {m b : ℕ} {r : ℝ} {M : RodMesh m b r} {N : RodMesh (m+1) b r}
    (step : StellarStep M N) (hd : ∀ f ∈ M.faces, f.distinct) (hc : LinksConnected M.faces) :
    LinksConnected N.faces := by
  obtain ⟨f,fs,hm,hn,_⟩ := step.replacement
  have hf := hd f (by simp [hm])
  have old (v i : Fin m) (h : faceAdj N.faces v.castSucc i.castSucc) : faceAdj M.faces v i := by
    have hne : v ≠ i := fun hh => h.1 (congrArg Fin.castSucc hh)
    refine ⟨hne,(multiplicity_pos _ _ _).mp ?_⟩
    rw [← (stellar_edge_counts step hd).1 _ _ hne]
    exact (multiplicity_pos _ _ _).mpr h.2
  have newMem (v : Fin m) (h : faceAdj N.faces v.castSucc (Fin.last m)) : v ∈ f.vertices := by
    have hp := (multiplicity_pos _ _ _).mpr h.2
    rw [hn,star_new_count f fs hf] at hp
    by_contra hnot
    simp [hnot] at hp
  have paths (v i j : Fin m) (hi : faceAdj M.faces v i) (hj : faceAdj M.faces v j) :
      Relation.ReflTransGen (linkAdj N.faces v.castSucc) i.castSucc j.castSucc := by
    have hh := hc v i j hi hj
    rw [hm] at hh
    rw [hn]
    clear hi hj
    induction hh with
    | refl => exact .refl
    | tail _ he ih => exact ih.trans (old_link_path f fs he)
  have splice (v : Fin m) (hv : v ∈ f.vertices) :
      ∃ k : Fin m, faceAdj M.faces v k ∧ linkAdj N.faces v.castSucc k.castSucc (Fin.last m) := by
    have hex : ∃ k ∈ f.vertices, v ≠ k := by
      by_cases h : v = f.a
      · exact ⟨f.b,by simp [WitnessFace.vertices],h ▸ hf.1⟩
      · exact ⟨f.a,by simp [WitnessFace.vertices],h⟩
    obtain ⟨k,hk,hvk⟩ := hex
    obtain ⟨g,hg,h₁,h₂,h₃⟩ := child_pair f fs hvk hv hk
    exact ⟨k,⟨hvk,f,by simp [hm],hv,hk⟩,old_ne_new _,(old_eq_old _ _).not.mpr hvk.symm,
      (old_ne_new _).symm,g,(by simpa only [hn] using hg),h₁,h₂,h₃⟩
  intro v
  refine Fin.lastCases ?_ (fun a => ?_) v
  · intro i
    refine Fin.lastCases (fun _ hi _ => (hi.1 rfl).elim) (fun x => ?_) i
    intro j
    refine Fin.lastCases (fun _ hj => (hj.1 rfl).elim) (fun y => ?_) j
    intro hx hy
    by_cases hxy : x = y
    · subst y; exact .refl
    obtain ⟨g,hg,h₁,h₂,hv⟩ := child_pair f fs hxy
      (newMem x (adj_comm _ hx)) (newMem y (adj_comm _ hy))
    exact .single ⟨(old_eq_old _ _).not.mpr hxy,old_ne_new _,old_ne_new _,g,(by simpa only [hn] using hg),hv,h₁,h₂⟩
  · intro i
    refine Fin.lastCases ?_ (fun x => ?_) i
    · intro j
      refine Fin.lastCases (fun _ _ => Relation.ReflTransGen.refl) (fun y => ?_) j
      intro ha hy
      obtain ⟨k,hk,hs⟩ := splice a (newMem a ha)
      exact (Relation.ReflTransGen.single (link_comm _ hs)).trans (paths a k y hk (old a y hy))
    · intro j
      refine Fin.lastCases ?_ (fun y hx hy => paths a x y (old a x hx) (old a y hy)) j
      intro hx ha
      obtain ⟨k,hk,hs⟩ := splice a (newMem a ha)
      exact (paths a x k (old a x hx) hk).tail hs

theorem history_links {R : ℝ} {D : RadialStrictVoronoiCover 13 R} {m : ℕ}
    {N : RodMesh m D.B D.rho} (h : StellarHistory (actualMesh D) N) :
    LinksConnected N.faces := by
  induction h with
  | start => exact actual_link_connected D
  | step hprev hstep ih => exact stellar_links hstep (history_distinct hprev) ih

noncomputable def orderedEdges {m : ℕ} (fs : List (WitnessFace m)) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ faceAdj fs p.1 p.2)

private theorem ordered_mem {m : ℕ} {fs : List (WitnessFace m)} {i j : Fin m} :
    (i,j) ∈ orderedEdges fs ↔ i < j ∧ faceAdj fs i j := by simp [orderedEdges]

theorem actual_edge_card {R : ℝ} (D : RadialStrictVoronoiCover 13 R) :
    (orderedEdges (actualMesh D).faces).card = (voronoiEdges D.center).card := by
  refine Finset.card_bij (fun p _ => ({p.1,p.2} : Finset (Fin D.m))) ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    exact (pair_mem_voronoiEdges_iff D.center i j).mpr ((adj_actual D i j).mp
      (ordered_mem.mp h).2)
  · rintro ⟨i,j⟩ h₁ ⟨a,b⟩ h₂ he
    change ({i,j} : Finset (Fin D.m)) = {a,b} at he
    have hi : i = a ∨ i = b := by
      have hm : i ∈ ({a,b} : Finset (Fin D.m)) := he ▸ (show i ∈ ({i,j} : Finset _) by simp)
      simpa using hm
    have hj : j = a ∨ j = b := by
      have hm : j ∈ ({a,b} : Finset (Fin D.m)) := he ▸ (show j ∈ ({i,j} : Finset _) by simp)
      simpa using hm
    have hij := (ordered_mem.mp h₁).1
    have hab := (ordered_mem.mp h₂).1
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | rfl | omega
  · intro e he
    obtain ⟨i,j,hne,rfl⟩ := Finset.card_eq_two.mp ((mem_voronoiEdges_iff D.center e).mp he).1
    have ha := (adj_actual D i j).mpr ((pair_mem_voronoiEdges_iff D.center i j).mp he)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(i,j),ordered_mem.mpr ⟨h,ha⟩,rfl⟩
    · exact ⟨(j,i),ordered_mem.mpr ⟨h,adj_comm _ ha⟩,Finset.pair_comm _ _⟩

private def liftPair {m : ℕ} (p : Fin m × Fin m) : Fin (m+1) × Fin (m+1) :=
  (p.1.castSucc,p.2.castSucc)

private def spokePair {m : ℕ} (v : Fin m) : Fin (m+1) × Fin (m+1) :=
  (v.castSucc, Fin.last m)

theorem stellar_edge_card {m b : ℕ} {r : ℝ} {M : RodMesh m b r} {N : RodMesh (m+1) b r}
    (step : StellarStep M N) (hd : ∀ f ∈ M.faces, f.distinct) :
    (orderedEdges N.faces).card = (orderedEdges M.faces).card + 3 := by
  obtain ⟨ho,f,hf,hn⟩ := stellar_edge_counts step hd
  let A := (orderedEdges M.faces).image liftPair
  let S := f.vertices.image spokePair
  have ha (x y : Fin m) : faceAdj N.faces x.castSucc y.castSucc ↔ faceAdj M.faces x y := by
    by_cases h : x = y
    · subst y; simp [faceAdj]
    · simp only [faceAdj,old_eq_old,ne_eq,h,not_false_eq_true,true_and,
        ← multiplicity_pos, ho x y h]
  have hs (x : Fin m) : faceAdj N.faces x.castSucc (Fin.last m) ↔ x ∈ f.vertices := by
    simp only [faceAdj,← multiplicity_pos,hn]
    by_cases h : x ∈ f.vertices <;> simp [h]
  have eq : orderedEdges N.faces = A ∪ S := by
    ext p
    rcases p with ⟨u,v⟩
    constructor
    · intro he
      obtain ⟨hlt,hadj⟩ := ordered_mem.mp he
      obtain ⟨x,hx⟩ : ∃ x : Fin m, x.castSucc = u := by
        refine ⟨⟨u.val, by have := v.isLt; change u.val < v.val at hlt; omega⟩,Fin.ext rfl⟩
      subst u
      refine Fin.lastCases (motive := fun v => x.castSucc < v → faceAdj N.faces x.castSucc v →
        (x.castSucc,v) ∈ A ∪ S) ?_ ?_ v hlt hadj
      · intro _ hv
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,(hs x).mp hv,rfl⟩)
      · intro y hxy hy
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(x,y),ordered_mem.mpr ⟨hxy,(ha x y).mp hy⟩,rfl⟩)
    · intro he
      rcases Finset.mem_union.mp he with hold | hnew
      · obtain ⟨⟨x,y⟩,hxy,h⟩ := Finset.mem_image.mp hold
        rw [← h]
        exact ordered_mem.mpr ⟨(ordered_mem.mp hxy).1,(ha x y).mpr (ordered_mem.mp hxy).2⟩
      · obtain ⟨x,hx,h⟩ := Finset.mem_image.mp hnew
        rw [← h]
        exact ordered_mem.mpr ⟨x.isLt,(hs x).mpr hx⟩
  have disj : Disjoint A S := by
    apply Finset.disjoint_left.mpr
    intro p hp hs'
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v,_,he⟩ := Finset.mem_image.mp hs'
    exact old_ne_new q.2 (congrArg Prod.snd he.symm)
  have liftInjective : Function.Injective (liftPair (m := m)) := by
    intro p q h
    exact Prod.ext ((old_eq_old _ _).mp (congrArg Prod.fst h))
      ((old_eq_old _ _).mp (congrArg Prod.snd h))
  have spokeInjective : Function.Injective (spokePair (m := m)) :=
    fun x y h => (old_eq_old x y).mp (congrArg Prod.fst h)
  obtain ⟨hab,hbc,hac⟩ := hd f hf
  rw [eq,Finset.card_union_of_disjoint disj,
    show A.card = _ from Finset.card_image_of_injective _ liftInjective,
    show S.card = _ from Finset.card_image_of_injective _ spokeInjective]
  simp [WitnessFace.vertices,hab,hbc,hac]

theorem history_euler {R : ℝ} {D : RadialStrictVoronoiCover 13 R} {m : ℕ}
    {N : RodMesh m D.B D.rho} (h : StellarHistory (actualMesh D) N) :
    m + N.faces.length = (orderedEdges N.faces).card + 1 := by
  induction h with
  | start =>
    rw [actual_edge_card,actual_list,List.length_ofFn,Fintype.card_coe]
    let e := (voronoiEdges D.base.center).card
    let f := (voronoiFaces D.base.center).card
    change D.m + f = e + 1
    have he : (D.m : ℤ) - (e : ℤ) + (f : ℤ) = 1 := D.actual_euler
    omega
  | step hprev hstep ih =>
    rw [stellar_edge_card hstep (history_distinct hprev)]
    obtain ⟨f,fs,h₁,h₂,_⟩ := hstep.replacement
    rw [h₁,List.length_cons] at ih
    rw [h₁]
    simp only [h₂,starFaces,List.length_cons,List.length_map]
    omega

def rimPair {m b : ℕ} {r : ℝ} (M : RodMesh m b r) (x y : Fin m) : Prop :=
  ∃ k, (M.boundary k = x ∧ M.boundary (M.next k) = y) ∨
    (M.boundary k = y ∧ M.boundary (M.next k) = x)

private theorem rim_actual {R : ℝ} (D : RadialStrictVoronoiCover 13 R) (x y : Fin D.m) :
    ({x,y} : Finset (Fin D.m)) ∈ (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges D.boundary) ↔ rimPair (actualMesh D) x y := by
  constructor
  · intro he
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp he
    have heq : s(D.boundary.owner k,D.boundary.owner (D.boundary.next k)) = s(x,y) := by
      apply sym2SiteSet_injective
      simpa only [Sym2.toFinset_mk_eq, Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge] using hk
    exact ⟨k,Sym2.eq_iff.mp heq⟩
  · rintro ⟨k,hk⟩
    refine Finset.mem_image.mpr ⟨k,Finset.mem_univ _,?_⟩
    change ({D.boundary.owner k,D.boundary.owner (D.boundary.next k)} : Finset _) = {x,y}
    change (D.boundary.owner k = x ∧ D.boundary.owner (D.boundary.next k) = y) ∨
      (D.boundary.owner k = y ∧ D.boundary.owner (D.boundary.next k) = x) at hk
    rcases hk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact Finset.pair_comm _ _

private theorem multiplicity_ofFn {m : ℕ} (x y : Fin m) {n : ℕ}
    (g : Fin n → WitnessFace m) : edgeMultiplicity (List.ofFn g) x y =
      ∑ i, if x ∈ (g i).vertices ∧ y ∈ (g i).vertices then 1 else 0 := by
  induction n with
  | zero => simp [edgeMultiplicity]
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    change _ + edgeMultiplicity (List.ofFn (fun i => g i.succ)) x y = _
    rw [ih]

def RegularEdges {m b : ℕ} {r : ℝ} (M : RodMesh m b r) : Prop :=
  ∀ x y, faceAdj M.faces x y → edgeMultiplicity M.faces x y = if rimPair M x y then 1 else 2

theorem actual_regular {R : ℝ} (D : RadialStrictVoronoiCover 13 R) : RegularEdges (actualMesh D) := by
  intro x y hadj
  have gp := D.normalizedCover
  have hc := (model D).actualLink_pair_incidence gp.no_three_collinear gp.no_four_cocircular
    gp.no_boundary_circumcenter x y ((adj_actual D _ _).mp hadj)
  rw [actual_list, multiplicity_ofFn]
  let t (f : D.Face) : ℕ := if x ∈ (realFace D f).vertices ∧ y ∈ (realFace D f).vertices then 1 else 0
  change (∑ i, t ((Fintype.equivFin D.Face).symm i)) = _
  rw [Equiv.sum_comp (Fintype.equivFin D.Face).symm t]
  rw [Finset.card_filter] at hc
  have hne : x ≠ y := hadj.1
  simp only [model, Geometry.UnitDiskVoronoi.VoronoiFace.linkTriangle_edge, rim_actual] at hc
  rw [← hc]
  apply Finset.sum_congr rfl
  intro f _
  simp [t, vertices_realFace, hne]

private theorem multiplicity_comm {m : ℕ} (fs : List (WitnessFace m)) (x y : Fin m) :
    edgeMultiplicity fs x y = edgeMultiplicity fs y x := by
  simp only [edgeMultiplicity,and_comm]

private theorem regular_step {m b : ℕ} {r : ℝ} {M : RodMesh m b r} {N : RodMesh (m+1) b r}
    (step : StellarStep M N) (hd : ∀ f ∈ M.faces, f.distinct) (hr : RegularEdges M) : RegularEdges N := by
  have rim (x y : Fin m) : rimPair N x.castSucc y.castSucc ↔ rimPair M x y := by
    simp only [rimPair,step.boundarySites,step.successor,old_eq_old]
  have nr (x : Fin m) : ¬ rimPair N x.castSucc (Fin.last m) := by
    simp [rimPair,step.boundarySites]
  have nr' (x : Fin m) : ¬ rimPair N (Fin.last m) x.castSucc := by
    simp [rimPair,step.boundarySites]
  obtain ⟨hold,f,_,hnew⟩ := stellar_edge_counts step hd
  have fresh (x : Fin m) (ha : faceAdj N.faces x.castSucc (Fin.last m)) :
      edgeMultiplicity N.faces x.castSucc (Fin.last m) = 2 := by
    have hp := (multiplicity_pos _ _ _).mpr ha.2
    rw [hnew] at hp ⊢
    by_cases hm : x ∈ f.vertices
    · simp [hm]
    · simp [hm] at hp
  intro x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · intro y
    refine Fin.lastCases (fun h => (h.1 rfl).elim) (fun j => ?_) y
    intro h
    rw [multiplicity_comm, fresh j (adj_comm _ h), ite_eq_right (nr' j)]
  · intro y
    refine Fin.lastCases ?_ (fun j => ?_) y
    · intro h
      rw [fresh i h,ite_eq_right (nr i)]
    · intro h
      have hij : i ≠ j := fun e => h.1 (congrArg Fin.castSucc e)
      have hpos := (multiplicity_pos _ _ _).mpr h.2
      rw [hold _ _ hij] at hpos ⊢
      simpa only [rim] using hr i j ⟨hij,(multiplicity_pos _ _ _).mp hpos⟩

theorem history_regular {R : ℝ} {D : RadialStrictVoronoiCover 13 R} {m : ℕ}
    {N : RodMesh m D.B D.rho} (h : StellarHistory (actualMesh D) N) : RegularEdges N := by
  induction h with
  | start => exact actual_regular D
  | step hprev hstep ih => exact regular_step hstep (history_distinct hprev) ih

/-- The given cyclic boundary label is the initial segment of a bijective
enumeration of all the sites. -/
theorem boundary_enumeration {m b : ℕ} {r : ℝ} (M : RodMesh m b r) :
    ∃ e : Fin m ≃ Fin m, ∀ i : Fin b, ∃ h : i.val < m, e ⟨i.val,h⟩ = M.boundary i := by
  have hb : b ≤ m := by simpa using Fintype.card_le_of_injective M.boundary M.injective
  obtain ⟨site,hs,hbdy⟩ := exists_surjective_site_map hb (le_refl m) M.boundary M.injective
    (fun i : Fin (m-m) => False.elim (by have := i.isLt; omega))
  exact ⟨Equiv.ofBijective site ⟨Finite.injective_iff_surjective.mpr hs,hs⟩,
    fun i => ⟨lt_of_lt_of_le i.isLt hb,hbdy i⟩⟩

def AllSites {m : ℕ} (fs : List (WitnessFace m)) : Prop := ∀ i, ∃ f ∈ fs, i ∈ f.vertices

theorem actual_allSites {R : ℝ} (D : RadialStrictVoronoiCover 13 R) : AllSites (actualMesh D).faces := by
  have hm : 2 ≤ D.m := by
    have hb : 7 ≤ D.B := (model D).boundary_count_lower
    have hi := D.boundary_count_lt_sites
    omega
  intro i
  have gp := D.normalizedCover
  obtain ⟨f,hi⟩ := (model D).actualLink_vertex_has_face hm gp.no_three_collinear
    gp.no_four_cocircular gp.no_boundary_circumcenter i
  exact ⟨realFace D f,(actual_members D _).mpr ⟨f,rfl⟩,hi⟩

private theorem allSites_step {m b : ℕ} {r : ℝ} {M : RodMesh m b r} {N : RodMesh (m+1) b r}
    (step : StellarStep M N) (hs : AllSites M.faces) : AllSites N.faces := by
  obtain ⟨f,fs,hm,hn,_⟩ := step.replacement
  intro v
  rw [hn]
  refine Fin.lastCases ?_ (fun x => ?_) v
  · exact ⟨_,List.mem_cons_self,by simp [WitnessFace.vertices]⟩
  · obtain ⟨g,hg,hx⟩ := hs x
    rw [hm] at hg
    rcases List.mem_cons.mp hg with he | hg
    · subst g
      simp only [WitnessFace.vertices,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨_,List.mem_cons_self,by simp [WitnessFace.vertices]⟩
      · exact ⟨_,List.mem_cons_self,by simp [WitnessFace.vertices]⟩
      · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,by simp [WitnessFace.vertices]⟩
    · refine ⟨g.lift,?_,(lift_mem_vertices g x).mpr hx⟩
      simp only [starFaces,List.mem_cons,List.mem_map]
      exact Or.inr (Or.inr (Or.inr ⟨g,hg,rfl⟩))

theorem history_allSites {R : ℝ} {D : RadialStrictVoronoiCover 13 R} {m : ℕ}
    {N : RodMesh m D.B D.rho} (h : StellarHistory (actualMesh D) N) : AllSites N.faces := by
  induction h with
  | start => exact actual_allSites D
  | step _ hs ih => exact allSites_step hs ih

private theorem nodup_keys_ofFn {m n : ℕ} (row : Fin n → WitnessFace m)
    (hi : Function.Injective (fun i => (row i).vertices)) :
    ((List.ofFn row).map WitnessFace.vertices).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.map_cons,List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨f,hf,hkey⟩ := List.mem_map.mp hm
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
      have e : i.succ = 0 := hi hkey
      have he : i.val+1 = 0 := congrArg Fin.val e
      omega
    · apply ih
      intro i j h
      exact Fin.ext (by have := congrArg Fin.val (hi h); simpa using this)

def FaceKeysNodup {m : ℕ} (fs : List (WitnessFace m)) : Prop :=
  (fs.map WitnessFace.vertices).Nodup

theorem actual_faceKeysNodup {R : ℝ} (D : RadialStrictVoronoiCover 13 R) :
    FaceKeysNodup (actualMesh D).faces := by
  rw [FaceKeysNodup,actual_list]
  apply nodup_keys_ofFn
  intro i j h
  apply (Fintype.equivFin D.Face).symm.injective
  apply Subtype.ext
  simpa only [vertices_realFace] using h

private theorem lift_key_inj {m : ℕ} {f g : WitnessFace m} (h : f.lift.vertices = g.lift.vertices) :
    f.vertices = g.vertices := by
  ext i
  simpa only [lift_mem_vertices] using (show i.castSucc ∈ f.lift.vertices ↔ i.castSucc ∈ g.lift.vertices by rw [h])

private theorem liftedKeysNodup {m : ℕ} (fs : List (WitnessFace m)) (hs : FaceKeysNodup fs) :
    FaceKeysNodup (fs.map WitnessFace.lift) := by
  induction fs with
  | nil => simp [FaceKeysNodup]
  | cons a fs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hs
    apply List.nodup_cons.mpr
    refine ⟨?_,ih ht⟩
    intro hm
    obtain ⟨g,hg,hkey⟩ := List.mem_map.mp hm
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hg
    exact ha (List.mem_map.mpr ⟨t,ht,lift_key_inj hkey⟩)

private theorem marked_in_front {m : ℕ} (fs : List (WitnessFace m)) {S : Finset (Fin (m+1))}
    (hv : Fin.last m ∈ S) : S ∉ (fs.map WitnessFace.lift).map WitnessFace.vertices := by
  intro h
  obtain ⟨g,hg,hk⟩ := List.mem_map.mp h
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hg
  exact last_not_mem_lift f (hk.symm ▸ hv)

private theorem stellar_faceKeysNodup {m b : ℕ} {r : ℝ} {M : RodMesh m b r} {N : RodMesh (m+1) b r}
    (step : StellarStep M N) (hd : ∀ f ∈ M.faces, f.distinct)
    (hs : FaceKeysNodup M.faces) : FaceKeysNodup N.faces := by
  obtain ⟨f,fs,hm,hn,_⟩ := step.replacement
  have hf := hd f (by simp [hm])
  rw [FaceKeysNodup,hm,List.map_cons,List.nodup_cons] at hs
  have ht := liftedKeysNodup fs hs.2
  let S (a b : Fin m) : Finset (Fin (m+1)) := {a.castSucc,b.castSucc,Fin.last m}
  have notTail (a b : Fin m) := marked_in_front fs (S := S a b) (by simp [S])
  have left (a b c : Fin m) (h : a ≠ b) (h' : a ≠ c) : S a b ≠ S b c := by
    intro he
    have ha : a.castSucc ∈ S b c := he ▸ (show a.castSucc ∈ S a b by simp [S])
    simp [S,h,h'] at ha
  obtain ⟨hab,hbc,hac⟩ := hf
  have h₁ := left f.a f.b f.c hab hac
  have h₂ := left f.b f.c f.a hbc hab.symm
  have h₃ := left f.c f.a f.b hac.symm hbc.symm
  rw [hn]
  change (S f.a f.b :: S f.b f.c :: S f.c f.a ::
    (fs.map WitnessFace.lift).map WitnessFace.vertices).Nodup
  simp only [List.nodup_cons,List.mem_cons,not_or]
  exact ⟨⟨h₁,h₃.symm,notTail _ _⟩,⟨h₂,notTail _ _⟩,notTail _ _,ht⟩

theorem history_faceKeysNodup {R : ℝ} {D : RadialStrictVoronoiCover 13 R} {m : ℕ}
    {N : RodMesh m D.B D.rho} (h : StellarHistory (actualMesh D) N) : FaceKeysNodup N.faces := by
  induction h with
  | start => exact actual_faceKeysNodup D
  | step hprev hs ih => exact stellar_faceKeysNodup hs (history_distinct hprev) ih

theorem history_rim_adj {R : ℝ} {D : RadialStrictVoronoiCover 13 R} {m : ℕ}
    {N : RodMesh m D.B D.rho} (h : StellarHistory (actualMesh D) N) (k : Fin D.B) :
    faceAdj N.faces (N.boundary k) (N.boundary (N.next k)) := by
  induction h with
  | start => exact (adj_actual D _ _).mpr ((model D).boundaryCycleIndex_step_edge k)
  | step hprev hs ih =>
    rw [hs.boundarySites,hs.successor,hs.boundarySites]
    refine ⟨(old_eq_old _ _).not.mpr ih.1,(multiplicity_pos _ _ _).mp ?_⟩
    rw [(stellar_edge_counts hs (history_distinct hprev)).1 _ _ ih.1]
    exact (multiplicity_pos _ _ _).mpr ih.2

theorem history_rim_count {R : ℝ} {D : RadialStrictVoronoiCover 13 R} {m : ℕ}
    {N : RodMesh m D.B D.rho} (h : StellarHistory (actualMesh D) N) (k : Fin D.B) :
    edgeMultiplicity N.faces (N.boundary k) (N.boundary (N.next k)) = 1 := by
  rw [history_regular h _ _ (history_rim_adj h k),ite_eq_left]
  exact ⟨k,Or.inl ⟨rfl,rfl⟩⟩

end DiskCovering.N13.Lower.Classification.Reduction
