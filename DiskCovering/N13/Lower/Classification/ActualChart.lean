module

public import DiskCovering.N13.Lower.Classification.ActualComplex
public import DiskCovering.N13.Lower.Energy.Physical

@[expose] public section

namespace DiskCovering.N13.Lower.Classification.ActualChart
open Geometry.Basic (length length_vsub_swap vsub)
open Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N13.Lower.Classification.Reduction DiskCovering.N13.Lower.Energy.Metric Geometry.UnitDiskVoronoi Geometry.Rod.UnitDiskVoronoi
open scoped Classical

def zeroIndex (D : RadialStrictVoronoiCover 13 radius) : Fin D.B := ⟨0,D.boundary.count_pos⟩

noncomputable def base (D : RadialStrictVoronoiCover 13 radius) : ℝ :=
  D.boundary.turns (zeroIndex D).succ

/-- The ith switch is the right endpoint of owner i. In particular the
first lifted increment is owner one's span, and the last is owner zero's. -/
noncomputable def turn (D : RadialStrictVoronoiCover 13 radius) (i : Nat) : ℝ :=
  if h : i < D.B then D.boundary.turns (⟨i,h⟩ : Fin D.B).succ-base D else 1

theorem turn_zero (D : RadialStrictVoronoiCover 13 radius) : turn D 0 = 0 := by
  simp [turn,base,zeroIndex,D.boundary.count_pos]

theorem turn_close (D : RadialStrictVoronoiCover 13 radius) : turn D D.B = turn D 0 + 1 := by
  rw [turn_zero]
  simp [turn]

theorem turn_gap (D : RadialStrictVoronoiCover 13 radius) (i : Nat) (hi : i < D.B) :
    ∃ k : Fin D.B, turn D (i+1)-turn D i = (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) k := by
  by_cases hs : i+1 < D.B
  · refine ⟨⟨i+1,hs⟩,?_⟩
    have he : (⟨i,hi⟩ : Fin D.B).succ = (⟨i+1,hs⟩ : Fin D.B).castSucc := Fin.ext rfl
    simp only [turn,hs,hi,dite_true,DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc,he]
    ring
  · refine ⟨zeroIndex D,?_⟩
    have he : (⟨i,hi⟩ : Fin D.B).succ = Fin.last D.B := Fin.ext (by dsimp; omega)
    have hz : (zeroIndex D).castSucc = (0 : Fin (D.B+1)) := Fin.ext rfl
    have hperiod : D.boundary.turns (Fin.last D.B) = D.boundary.turns 0 + 1 := by
      have hzero : (⟨0,Nat.zero_lt_succ D.B⟩ : Fin (D.B+1)) = 0 := Fin.ext rfl
      simpa only [hzero] using D.boundary.period
    simp only [turn,hs,hi,dite_false,dite_true,he,hperiod,
      DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc,base,hz]
    ring

theorem turn_order (D : RadialStrictVoronoiCover 13 radius) (i j : Nat) (h : i ≤ j) (hj : j ≤ D.B) :
    turn D i ≤ turn D j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    rw [hi]
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    · obtain ⟨k,hk⟩ := turn_gap D j (by omega)
      exact (ih (by omega) (by omega)).trans (by linarith [(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) k])

theorem turned_switch (D : RadialStrictVoronoiCover 13 radius) (i : Fin D.B) :
    rotatePoint (-base D) (D.boundary.switch i) = boundaryPoint (turn D i.val) := by
  rw [Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch,Geometry.Radial.BoundaryPhase.rotate_to_origin]
  simp [turn,i.isLt]

def orderedTriple (a b c : Nat) : Triple :=
  if a ≤ b then
    if b ≤ c then (a,b,c) else if a ≤ c then (a,c,b) else (c,a,b)
  else if a ≤ c then (b,a,c) else if b ≤ c then (b,c,a) else (c,b,a)

theorem ordered_mem (a b c x : Nat) :
    x ∈ vertices (orderedTriple a b c) ↔ x = a ∨ x = b ∨ x = c := by
  unfold orderedTriple
  split_ifs <;> simp only [vertices,List.mem_cons] <;> tauto

theorem ordered_increasing {a b c : Nat} (h₁ : a ≠ b) (h₂ : b ≠ c) (h₃ : a ≠ c) :
    let f := orderedTriple a b c
    f.1 < f.2.1 ∧ f.2.1 < f.2.2 := by
  unfold orderedTriple
  split_ifs <;> dsimp only <;> omega

def key (e : Fin 13 ≃ Fin 13) (f : WitnessFace 13) : Triple :=
  orderedTriple (e.symm f.a).val (e.symm f.b).val (e.symm f.c).val

theorem key_mem (e : Fin 13 ≃ Fin 13) (f : WitnessFace 13) (i : Fin 13) :
    i.val ∈ vertices (key e f) ↔ e i ∈ f.vertices := by
  rw [key,ordered_mem]
  simp only [Reduction.WitnessFace.vertices,Finset.mem_insert,Finset.mem_singleton]
  have he (v : Fin 13) : i.val = (e.symm v).val ↔ e i = v := by
    constructor
    · intro h
      simpa using congrArg e (Fin.ext h : i = e.symm v)
    · intro h
      simp [← h]
  simp only [he]

theorem key_increasing (e : Fin 13 ≃ Fin 13) {f : WitnessFace 13} (hd : f.distinct) :
    (key e f).1 < (key e f).2.1 ∧ (key e f).2.1 < (key e f).2.2 := by
  apply ordered_increasing
  · exact fun h => hd.1 (e.symm.injective (Fin.ext h))
  · exact fun h => hd.2.1 (e.symm.injective (Fin.ext h))
  · exact fun h => hd.2.2 (e.symm.injective (Fin.ext h))

theorem key_in_range (e : Fin 13 ≃ Fin 13) (f : WitnessFace 13) {x : Nat}
    (hx : x ∈ vertices (key e f)) : x < 13 := by
  rcases (ordered_mem _ _ _ x).mp hx with rfl | rfl | rfl <;> exact Fin.isLt _

def cofaceCount (fs : List Triple) (a b : Nat) : Nat :=
  (fs.map (fun f => if a ∈ vertices f ∧ b ∈ vertices f then 1 else 0)).sum

theorem cofaceCount_map (e : Fin 13 ≃ Fin 13) (fs : List (WitnessFace 13)) (a b : Fin 13) :
    cofaceCount (fs.map (key e)) a.val b.val = edgeMultiplicity fs (e a) (e b) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change (if a.val ∈ vertices (key e f) ∧ b.val ∈ vertices (key e f) then 1 else 0) +
        cofaceCount (fs.map (key e)) a.val b.val =
      (if e a ∈ f.vertices ∧ e b ∈ f.vertices then 1 else 0) + edgeMultiplicity fs (e a) (e b)
    simp only [key_mem, ih]

noncomputable def originalWitness (e : Fin 13 ≃ Fin 13) (fs : List (WitnessFace 13))
    (s : Triple) : Point :=
  if h : ∃ f ∈ fs, key e f = s then (Classical.choose h).witness else (0,0)

private theorem witness_length {b : Nat} {rho : ℝ} (M : RodMesh 13 b rho) (hr : 0 ≤ rho)
    (e : Fin 13 ≃ Fin 13) (s : Triple) (hs : s ∈ M.faces.map (key e)) (i : Fin 13)
    (hi : i.val ∈ vertices s) :
    length (vsub (M.center (e i)) (originalWitness e M.faces s)) ≤ rho := by
  have he : ∃ f ∈ M.faces, key e f = s := List.mem_map.mp hs
  let f := Classical.choose he
  have hspec : f ∈ M.faces ∧ key e f = s := Classical.choose_spec he
  have hw : originalWitness e M.faces s = f.witness := by simp only [originalWitness,he,dite_true,f]
  have hm := (key_mem e f i).mp (hspec.2.symm ▸ hi)
  have hd := M.faceValid f hspec.1
  rw [hw,length_vsub_swap]
  apply Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le hr
  simp only [Reduction.WitnessFace.vertices,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with h | h | h
  · simpa only [h] using hd.1
  · simpa only [h] using hd.2.1
  · simpa only [h] using hd.2.2

noncomputable def site (e : Fin 13 ≃ Fin 13) (i : Nat) : Fin 13 :=
  e ⟨i%13,Nat.mod_lt _ (by decide)⟩

private theorem site_val (e : Fin 13 ≃ Fin 13) (i : Fin 13) : site e i.val = e i := by
  simp [site,Nat.mod_eq_of_lt i.isLt]

/-- The full metric chart for the actual thirteen-vertex triangulation,
including subdivisions performed before the labeling. -/
noncomputable def physical (D : RadialStrictVoronoiCover 13 radius)
    (M : RodMesh 13 D.B D.rho) (ha : M.anchor = D.boundary.switch) (hn : M.next = D.boundary.next)
    (e : Fin 13 ≃ Fin 13)
    (he : ∀ i : Fin D.B, ∃ h : i.val < 13, e ⟨i.val,h⟩ = M.boundary i) :
    Physical D.B (M.faces.map (key e)) where
  rho := D.rho
  small := D.rho_lt.trans_le radius_le_limit
  turn := turn D
  zero := turn_zero D
  close := turn_close D
  monotone := turn_order D
  gapCap := by
    intro i hi
    obtain ⟨k,hk⟩ := turn_gap D i hi
    exact hk.symm ▸ (actual_arc_cap D radius_le_limit k).le
  center := fun i => rotatePoint (-base D) (M.center (site e i))
  witness := fun f => rotatePoint (-base D) (originalWitness e M.faces f)
  boundaryRod := by
    intro i hi j hj
    let k : Fin D.B := ⟨i,hi⟩
    have atSite (v : Fin D.B) : site e v.val = M.boundary v := by
      obtain ⟨hv,hh⟩ := he v
      exact (site_val e ⟨v.val,hv⟩).trans hh
    rw [← turned_switch D k,Geometry.Radial.BoundaryPhase.length_vsub_eq_of_sqDist_eq
      (Geometry.Radial.BoundaryPhase.sqDist_rotatePoint _ _ _)]
    have hs := M.switches k
    rw [← ha]
    apply Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le D.radius_nonneg
    rcases hj with rfl | rfl
    · exact (atSite k).symm ▸ hs.1
    · have hk : (M.next k).val = (i+1)%D.B := by rw [hn]; rfl
      rw [← hk,atSite]
      exact hs.2
  witnessRod := by
    intro s hs j hj
    obtain ⟨f,hf,h⟩ := List.mem_map.mp hs
    have hlt := key_in_range e f (h.symm ▸ hj)
    let i : Fin 13 := ⟨j,hlt⟩
    rw [Geometry.Radial.BoundaryPhase.length_vsub_eq_of_sqDist_eq (Geometry.Radial.BoundaryPhase.sqDist_rotatePoint _ _ _)]
    change length (vsub (M.center (site e i.val)) _) ≤ D.rho
    rw [site_val]
    exact witness_length M D.radius_nonneg e s hs i hj

theorem actual_chart {R : ℝ} {c : Fin 13 → Point} (hcover : covers 13 c R) (hR : R < radius) :
    ∃ (D : RadialStrictVoronoiCover 13 radius) (M : RodMesh 13 D.B D.rho) (e : Fin 13 ≃ Fin 13)
      (P : Physical D.B (M.faces.map (key e))),
      R < P.rho ∧ P.rho = D.rho ∧ (D.B = 9 ∨ D.B = 10 ∨ D.B = 11 ∨ D.B = 12) ∧
      (M.faces.map (key e)).length = 24-D.B ∧ StellarHistory (actualMesh D) M ∧
      (∀ s ∈ M.faces.map (key e), s.1 < s.2.1 ∧ s.2.1 < s.2.2) ∧
      (∀ i : Fin D.B, cofaceCount (M.faces.map (key e)) i.val ((i.val+1)%D.B) = 1) := by
  obtain ⟨D,M,hr,hb,ha,hn,hsize,hh⟩ := thirteen_site_realization hcover hR
  obtain ⟨e,he⟩ := boundary_enumeration M
  refine ⟨D,M,e,physical D M ha hn e he,hr,rfl,hb,by simpa using hsize,hh,?_,?_⟩
  · intro s hs
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hs
    exact key_increasing e (history_distinct hh f hf)
  · intro i
    obtain ⟨h₁,he₁⟩ := he i
    obtain ⟨h₂,he₂⟩ := he (M.next i)
    have hnext : (M.next i).val = (i.val+1)%D.B := by rw [hn]; rfl
    rw [← hnext, cofaceCount_map e M.faces ⟨i.val,h₁⟩ ⟨(M.next i).val,h₂⟩,
      he₁,he₂,history_rim_count hh]

def adjacent (fs : List Triple) (i j : Fin 13) : Prop :=
  i ≠ j ∧ ∃ f ∈ fs, i.val ∈ vertices f ∧ j.val ∈ vertices f

def linkEdge (fs : List Triple) (v i j : Fin 13) : Prop :=
  i ≠ j ∧ i ≠ v ∧ j ≠ v ∧ ∃ f ∈ fs,
    v.val ∈ vertices f ∧ i.val ∈ vertices f ∧ j.val ∈ vertices f

def rim (b : Nat) (x y : Fin 13) : Prop :=
  ∃ k : Fin b, (k.val = x.val ∧ (k.val+1)%b = y.val) ∨
    (k.val = y.val ∧ (k.val+1)%b = x.val)

private theorem adj_iff (e : Fin 13 ≃ Fin 13) (fs : List (WitnessFace 13)) (u v : Fin 13) :
    adjacent (fs.map (key e)) u v ↔ faceAdj fs (e u) (e v) := by
  constructor
  · rintro ⟨hne,s,hs,hu,hv⟩
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hs
    exact ⟨fun h => hne (e.injective h),f,hf,(key_mem e f _).mp hu,(key_mem e f _).mp hv⟩
  · rintro ⟨hne,f,hf,hu,hv⟩
    exact ⟨fun h => hne (congrArg e h),key e f,List.mem_map.mpr ⟨f,hf,rfl⟩,
      (key_mem e f _).mpr hu,(key_mem e f _).mpr hv⟩

private theorem link_iff (e : Fin 13 ≃ Fin 13) (fs : List (WitnessFace 13)) (v i j : Fin 13) :
    linkEdge (fs.map (key e)) v i j ↔ linkAdj fs (e v) (e i) (e j) := by
  constructor
  · rintro ⟨hij,hiv,hjv,s,hs,hv,hi,hj⟩
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hs
    exact ⟨fun he => hij (e.injective he),fun he => hiv (e.injective he),
      fun he => hjv (e.injective he),f,hf,(key_mem e f _).mp hv,
      (key_mem e f _).mp hi,(key_mem e f _).mp hj⟩
  · rintro ⟨hij,hiv,hjv,f,hf,hv,hi,hj⟩
    exact ⟨fun he => hij (congrArg e he),fun he => hiv (congrArg e he),
      fun he => hjv (congrArg e he),key e f,List.mem_map.mpr ⟨f,hf,rfl⟩,
      (key_mem e f _).mpr hv,(key_mem e f _).mpr hi,(key_mem e f _).mpr hj⟩

private theorem standard_rim (D : RadialStrictVoronoiCover 13 radius)
    (M : RodMesh 13 D.B D.rho) (hn : M.next = D.boundary.next) (e : Fin 13 ≃ Fin 13)
    (he : ∀ i : Fin D.B, ∃ h : i.val < 13, e ⟨i.val,h⟩ = M.boundary i) (x y : Fin 13) :
    rimPair M (e x) (e y) ↔ rim D.B x y := by
  have eqv (k : Fin D.B) (j : Fin 13) : M.boundary k = e j ↔ k.val = j.val := by
    obtain ⟨h,hk⟩ := he k
    rw [← hk,e.injective.eq_iff]
    exact ⟨fun he => congrArg (fun k : Fin 13 => k.val) he, fun hv => Fin.ext hv⟩
  have nextVal (k : Fin D.B) : (M.next k).val = (k.val+1)%D.B := by rw [hn]; rfl
  simp only [rimPair,rim,eqv,nextVal]

theorem key_injective_on_vertices (e : Fin 13 ≃ Fin 13) {f g : WitnessFace 13}
    (h : key e f = key e g) : f.vertices = g.vertices := by
  ext x
  have hx : (e.symm x).val ∈ vertices (key e f) ↔ (e.symm x).val ∈ vertices (key e g) := by rw [h]
  simpa only [key_mem,e.apply_symm_apply] using hx

private theorem key_nodup (e : Fin 13 ≃ Fin 13) (fs : List (WitnessFace 13)) (h : FaceKeysNodup fs) :
    (fs.map (key e)).Nodup := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨hf,ht⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_,ih ht⟩
    intro hm
    obtain ⟨g,hg,hk⟩ := List.mem_map.mp hm
    exact hf (List.mem_map.mpr ⟨g,hg,key_injective_on_vertices e hk⟩)

/-- All premises here are statements on ordinary sorted triples of standard
vertex numbers; physical witnesses and signed orientations play no part in
the combinatorial incidence tests. -/
structure StandardComplex (b : Nat) (fs : List Triple) : Prop where
  faceCount : fs.length = 24-b
  nodup : fs.Nodup
  sorted : ∀ f ∈ fs, f.1 < f.2.1 ∧ f.2.1 < f.2.2
  bounded : ∀ f ∈ fs, ∀ i ∈ vertices f, i < 13
  uses : ∀ i : Fin 13, ∃ f ∈ fs, i.val ∈ vertices f
  connected : ∀ x y, Relation.ReflTransGen (adjacent fs) x y
  links : ∀ v x y, adjacent fs v x → adjacent fs v y → Relation.ReflTransGen (linkEdge fs v) x y
  rimCount : ∀ i : Fin b, cofaceCount fs i.val ((i.val+1)%b) = 1
  regular : ∀ x y, adjacent fs x y → cofaceCount fs x.val y.val = if rim b x y then 1 else 2

theorem standard (D : RadialStrictVoronoiCover 13 radius) (M : RodMesh 13 D.B D.rho)
    (hist : StellarHistory (actualMesh D) M) (hn : M.next = D.boundary.next)
    (e : Fin 13 ≃ Fin 13) (he : ∀ i : Fin D.B, ∃ h : i.val < 13, e ⟨i.val,h⟩ = M.boundary i) :
    StandardComplex D.B (M.faces.map (key e)) := by
  refine ⟨by have := M.faceCount; rw [List.length_map]; omega,
    key_nodup e _ (history_faceKeysNodup hist),?_,?_,?_,?_,?_,?_,?_⟩
  · intro s hs
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hs
    exact key_increasing e (history_distinct hist f hf)
  · intro s hs i hi
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hs
    exact key_in_range e f hi
  · intro i
    obtain ⟨f,hf,hi⟩ := history_allSites hist (e i)
    exact ⟨_,List.mem_map.mpr ⟨f,hf,rfl⟩,(key_mem e f _).mpr hi⟩
  · intro x y
    have pull (u w : Fin 13) (h : Relation.ReflTransGen (faceAdj M.faces) u w) :
        Relation.ReflTransGen (adjacent (M.faces.map (key e))) (e.symm u) (e.symm w) := by
      induction h with
      | refl => exact .refl
      | tail _ ha ih => exact ih.tail ((adj_iff e _ _ _).mpr (by simpa using ha))
    simpa using pull _ _ (history_connected hist (e x) (e y))
  · intro v x y hx hy
    have pull (u w : Fin 13) (h : Relation.ReflTransGen (linkAdj M.faces (e v)) u w) :
        Relation.ReflTransGen (linkEdge (M.faces.map (key e)) v) (e.symm u) (e.symm w) := by
      induction h with
      | refl => exact .refl
      | tail _ ha ih => exact ih.tail ((link_iff e _ _ _ _).mpr (by simpa using ha))
    simpa using pull _ _ (history_links hist (e v) (e x) (e y) ((adj_iff e _ _ _).mp hx)
      ((adj_iff e _ _ _).mp hy))
  · intro i
    obtain ⟨h₁,he₁⟩ := he i
    obtain ⟨h₂,he₂⟩ := he (M.next i)
    have hnext : (M.next i).val = (i.val+1)%D.B := by rw [hn]; rfl
    rw [← hnext,cofaceCount_map e M.faces ⟨i.val,h₁⟩ ⟨(M.next i).val,h₂⟩,
      he₁,he₂,history_rim_count hist]
  · intro x y h
    rw [cofaceCount_map,history_regular hist _ _ ((adj_iff e _ _ _).mp h),standard_rim D M hn e he]

theorem actual_standard_chart {R : ℝ} {c : Fin 13 → Point} (hcover : covers 13 c R) (hR : R < radius) :
    ∃ (b : Nat) (fs : List Triple) (P : Physical b fs), R < P.rho ∧ P.rho < radius ∧
      (b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12) ∧ StandardComplex b fs := by
  obtain ⟨D,M,hr,hb,ha,hn,_,hist⟩ := thirteen_site_realization hcover hR
  obtain ⟨e,he⟩ := boundary_enumeration M
  exact ⟨D.B,_,physical D M ha hn e he,hr,D.rho_lt,hb,standard D M hist hn e he⟩

end DiskCovering.N13.Lower.Classification.ActualChart
