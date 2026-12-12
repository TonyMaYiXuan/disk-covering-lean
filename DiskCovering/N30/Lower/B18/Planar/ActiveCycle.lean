module

public import DiskCovering.N30.Lower.B18.K10.Dss
public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.N30.Lower.B18.K10.Dss

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle

open B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

section Finite

def between {n : ℕ} (i j k : Fin n) := 0<(k-i).val ∧ (k-i).val<(j-i).val
instance {n : ℕ} (i j k : Fin n) : Decidable (between i j k) := by unfold between; infer_instance

private theorem relative_test10 : ∀ i j v : Fin 10,
    (j-i=1 → ¬between i j v) ∧ (j-i= -1 → ¬between j i v) ∧
    (between i j v → v-i∈K10.B18Actual.TenCuts.middle (j-i)) ∧
    (between j i v → v-i∈K10.B18Actual.TenCuts.after (j-i)) := by native_decide

private theorem relative_test11 : ∀ i j v : Fin 11,
    (j-i=1 → ¬between i j v) ∧ (j-i= -1 → ¬between j i v) ∧
    (between i j v → v-i∈K10.B18Actual.TenCuts.middle (j-i)) ∧
    (between j i v → v-i∈K10.B18Actual.TenCuts.after (j-i)) := by native_decide

variable {n : ℕ} [NeZero n]

def clear (A : Finset (Fin n)) (i j : Fin n) := ∀ k∈A, ¬between i j k
instance (A : Finset (Fin n)) (i j : Fin n) : Decidable (clear A i j) := by unfold clear; infer_instance

def pairs (A : Finset (Fin n)) := A.biUnion fun i =>
  ((A.filter fun j => i≠j ∧ clear A i j).image (fun j => ({i,j}:Finset (Fin n))))

omit [NeZero n] in
theorem from_clear {A : Finset (Fin n)} {i j : Fin n} (ai : i∈A) (aj : j∈A) (ne : i≠j)
    (h : clear A i j ∨ clear A j i) : ({i,j}:Finset _)∈pairs A := by
  rcases h with h|h
  · exact Finset.mem_biUnion.mpr ⟨i,ai,Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨aj,ne,h⟩,rfl⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨j,aj,Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨ai,ne.symm,h⟩,
      Finset.pair_comm j i⟩⟩

omit [NeZero n] in
theorem pair_members {A : Finset (Fin n)} {s : Finset (Fin n)} (h : s∈pairs A) :
    ∃ i∈A, ∃ j∈A, i≠j ∧ s={i,j} := by
  obtain ⟨i,ia,inside⟩ := Finset.mem_biUnion.mp h
  obtain ⟨j,jh,eq⟩ := Finset.mem_image.mp inside
  obtain ⟨ja,ne,_⟩ := Finset.mem_filter.mp jh
  exact ⟨i,ia,j,ja,ne,eq.symm⟩

private theorem cardinal_test (size : n=10 ∨ n=11) : (Finset.univ : Finset (Fin n)).powerset.checkAll
    (fun A => decide (3≤A.card → (pairs A).card=A.card)) = true := by
  rcases size with rfl|rfl <;> native_decide

theorem pair_count (size : n=10 ∨ n=11) (A : Finset (Fin n)) (many : 3≤A.card) :
    (pairs A).card=A.card :=
  of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp (cardinal_test size) A
    (Finset.mem_powerset.mpr (Finset.subset_univ _))) many

private theorem relative_test (size : n=10 ∨ n=11) : ∀ i j v : Fin n,
    (j-i=1 → ¬between i j v) ∧ (j-i= -1 → ¬between j i v) ∧
    (between i j v → v-i∈K10.B18Actual.TenCuts.middle (j-i)) ∧
    (between j i v → v-i∈K10.B18Actual.TenCuts.after (j-i)) := by
  rcases size with rfl|rfl
  · exact relative_test10
  · exact relative_test11

end Finite

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
local notation "Z" => deepSites M.diagram.center
variable {n : ℕ} [NeZero n] (hk : P.size=n)

def labels (x y : Fin M.diagram.m) := Finset.univ.filter (fun i : Fin n => K10.B18Actual.TenCuts.site M P hk i∈K10.B18Actual.TenDss.active M x y)

theorem active_many {x y : Fin M.diagram.m} (pair : Z={x,y}) :
    3≤(K10.B18Actual.TenDss.active M x y).card := by
  have dx : x∈Z := by rw [pair]; simp
  let X := neighbors M.diagram.center x
  have inter : X∩Z⊆{y} := by
    intro i h
    obtain ⟨ix,iz⟩ := Finset.mem_inter.mp h
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at iz
    rcases iz with rfl|rfl
    · exact ((mem_neighbors.mp ix).1 rfl).elim
    · exact Finset.mem_singleton_self _
  have cnt := Finset.card_le_card inter
  rw [Finset.card_singleton] at cnt
  have total := Finset.card_sdiff_add_card_inter X Z
  have sub : X\Z⊆K10.B18Actual.TenDss.active M x y := by
    intro i h
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩
  have bound := Finset.card_le_card sub
  have degree := interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points x
    (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1)
  change 4≤X.card at degree
  omega

omit [NeZero n] in
private theorem site_inj : Function.Injective (K10.B18Actual.TenCuts.site M P hk) :=
  fun _ _ h=>Fin.ext (congrArg (Fin.val : Fin P.size → ℕ) (P.vertex.injective h))

omit [NeZero n] in
theorem active_image (whole : originalBlock M.root=Q D) {x y : Fin M.diagram.m} (pair : Z={x,y}) :
    (labels M P hk x y).image (K10.B18Actual.TenCuts.site M P hk)=K10.B18Actual.TenDss.active M x y := by
  ext z
  constructor
  · intro h
    obtain ⟨i,inA,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp inA).2
  · intro h
    obtain ⟨near,no⟩ := Finset.mem_sdiff.mp h
    have interior {c : Fin M.diagram.m} (dc : c∈Z) (zc : z∈neighbors M.diagram.center c) : z∈Q D :=
      deep_neighbor_interior (Finset.mem_sdiff.mp dc).1 (Finset.mem_sdiff.mp dc).2 (mem_neighbors.mp zc)
    have inside : z∈Q D := (Finset.mem_union.mp near).elim
      (interior (show x∈Z by rw [pair]; simp)) (interior (show y∈Z by rw [pair]; simp))
    have shell : z∈shellSites M.diagram.center := by by_contra missing; exact no (Finset.mem_sdiff.mpr ⟨inside,missing⟩)
    have on := Finset.mem_inter.mpr ⟨whole.symm ▸ inside,shell⟩
    rw [←P.vertex_image] at on
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp on
    have name : K10.B18Actual.TenCuts.site M P hk (i.cast hk)=z := by simpa [K10.B18Actual.TenCuts.site] using e
    exact Finset.mem_image.mpr ⟨i.cast hk,Finset.mem_filter.mpr ⟨Finset.mem_univ _,name.symm ▸ h⟩,name⟩

omit [NeZero n] in
theorem active_labels_count (whole : originalBlock M.root=Q D) {x y : Fin M.diagram.m} (pair : Z={x,y}) :
    (labels M P hk x y).card=(K10.B18Actual.TenDss.active M x y).card := by
  rw [←active_image M P hk whole pair,Finset.card_image_of_injective _ (site_inj M P hk)]

/-- A genuine shell chord between two active vertices cannot skip any other active
shell on both of its sides. The argument keeps the original orientation at the seam. -/
theorem active_bond (size : n=10 ∨ n=11) (hm : M.diagram.m=30) (hb : M.diagram.B=17 ∨ M.diagram.B=18)
    (span : Classification.ShortCaps.MixedSpan D) (whole : originalBlock M.root=Q D)
    {x y : Fin M.diagram.m} (pair : Z={x,y}) (i j : Fin n)
    (ai : i∈labels M P hk x y) (aj : j∈labels M P hk x y)
    (bond : VoronoiAdjacent M.diagram.center (K10.B18Actual.TenCuts.site M P hk i) (K10.B18Actual.TenCuts.site M P hk j)) :
    ({i,j}:Finset (Fin n))∈pairs (labels M P hk x y) := by
  have ne : i≠j := fun e=>bond.1 (congrArg (K10.B18Actual.TenCuts.site M P hk) e)
  apply from_clear ai aj ne
  let k := j-i
  by_cases one : k=1
  · exact Or.inl (fun v _ => (relative_test size i j v).1 one)
  by_cases rev : k= -1
  · exact Or.inr (fun v _ => (relative_test size i j v).2.1 rev)
  have proper : K10.B18Actual.TenCuts.ProperChord k := ⟨fun e=>ne (sub_eq_zero.mp e).symm,one,rev⟩
  have recover (v : Fin n) : K10.B18Actual.TenCuts.vertex M P hk i (v-i)=K10.B18Actual.TenCuts.site M P hk v :=
    congrArg (K10.B18Actual.TenCuts.site M P hk) (by abel)
  have edge : VoronoiAdjacent M.diagram.center (K10.B18Actual.TenCuts.vertex M P hk i 0) (K10.B18Actual.TenCuts.vertex M P hk i k) := by
    change VoronoiAdjacent M.diagram.center (K10.B18Actual.TenCuts.site M P hk (i+0)) (K10.B18Actual.TenCuts.vertex M P hk i (j-i))
    rw [add_zero,recover j]
    exact bond
  obtain ⟨W,_,short,inactive⟩ := K10.B18Actual.TenCuts.actual_chord M P hk i size hm hb span whole k proper edge
  let A := Finset.univ.filter (fun t => K10.B18Actual.TenCuts.vertex M P hk i t∈Classification.ThreeEdge.insideSites D W.C)
  have off (v : Fin n) (av : v∈labels M P hk x y) (small : v-i∈A) : False := by
    have cannot := inactive (v-i) (Finset.mem_filter.mp small).2
    rw [recover] at cannot
    have rod := (Finset.mem_sdiff.mp (Finset.mem_filter.mp av).2).1
    rcases Finset.mem_union.mp rod with l|r
    · exact cannot x (by rw [pair]; simp) (mem_neighbors.mp l).symm
    · exact cannot y (by rw [pair]; simp) (mem_neighbors.mp r).symm
  rcases short with ⟨_,forward⟩|⟨_,back⟩
  · exact Or.inl (fun v av between => off v av (by have hm := (relative_test size i j v).2.2.1 between; dsimp only [k] at forward; rw [← forward] at hm; simpa only [A,Finset.mem_filter,Finset.mem_univ,true_and] using hm))
  · exact Or.inr (fun v av between => off v av (by have hm := (relative_test size i j v).2.2.2 between; dsimp only [k] at back; rw [← back] at hm; simpa only [A,Finset.mem_filter,Finset.mem_univ,true_and] using hm))

/-- The DSS bases are exactly all consecutive active pairs on the original shell circle.
Each base has exactly one real DSS, without first choosing or assuming any deep-fan atlas. -/
theorem all_bases (size : n=10 ∨ n=11) (hm : M.diagram.m=30) (hb : M.diagram.B=17 ∨ M.diagram.B=18)
    (span : Classification.ShortCaps.MixedSpan D) (whole : originalBlock M.root=Q D)
    {x y : Fin M.diagram.m} (pair : Z={x,y}) (edge : VoronoiAdjacent M.diagram.center x y) :
    (Finset.univ.image (K10.B18Actual.TenDss.base M))=
      (pairs (labels M P hk x y)).image (Finset.image (K10.B18Actual.TenCuts.site M P hk)) := by
  let A := labels M P hk x y
  have sites := active_image M P hk whole pair
  apply Finset.eq_of_subset_of_card_le
  · intro b mem
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨p,q,pq,eq⟩ := Finset.card_eq_two.mp (K10.B18Actual.TenDss.base_card M f)
    have bf (u : Fin M.diagram.m) (u0 : u=p ∨ u=q) : u∈K10.B18Actual.TenDss.base M f := by
      rw [eq,Finset.mem_insert,Finset.mem_singleton]; exact u0
    have pf := bf p (Or.inl rfl)
    have qf := bf q (Or.inr rfl)
    obtain ⟨i,ai,pi⟩ := Finset.mem_image.mp (sites.symm ▸ K10.B18Actual.TenDss.base_active M pair f pf)
    obtain ⟨j,aj,qj⟩ := Finset.mem_image.mp (sites.symm ▸ K10.B18Actual.TenDss.base_active M pair f qf)
    have bond := Classification.ShortCaps.original_pair D pq (Finset.mem_sdiff.mp pf).1 (Finset.mem_sdiff.mp qf).1
    rw [←pi,←qj] at bond
    exact Finset.mem_image.mpr ⟨{i,j},active_bond M P hk size hm hb span whole pair i j ai aj bond,
      by rw [Finset.image_insert,Finset.image_singleton,pi,qj,eq]⟩
  · have ca := active_labels_count M P hk whole pair
    have three : 3≤A.card := ca.symm ▸ active_many M pair
    rw [Finset.card_image_of_injective _ (Finset.image_injective (site_inj M P hk)),
      Finset.card_image_of_injective _ (K10.B18Actual.TenDss.base_injective_of_edge M pair edge),Finset.card_univ,
      Fintype.card_coe,pair_count size A three,ca,(K10.B18Actual.TenDss.census_of_edge M pair edge).1]

theorem unique_source (size : n=10 ∨ n=11) (hm : M.diagram.m=30) (hb : M.diagram.B=17 ∨ M.diagram.B=18)
    (span : Classification.ShortCaps.MixedSpan D) (whole : originalBlock M.root=Q D)
    {x y : Fin M.diagram.m} (pair : Z={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    {s : Finset (Fin n)} (h : s∈pairs (labels M P hk x y)) :
    ∃! f : ↥(K10.B18Actual.TenDss.dss M),K10.B18Actual.TenDss.base M f=s.image (K10.B18Actual.TenCuts.site M P hk) := by
  have mem := Finset.mem_image_of_mem (Finset.image (K10.B18Actual.TenCuts.site M P hk)) h
  rw [←all_bases M P hk size hm hb span whole pair edge] at mem
  obtain ⟨f,_,eq⟩ := Finset.mem_image.mp mem
  exact ⟨f,eq,fun g same=>K10.B18Actual.TenDss.base_injective_of_edge M pair edge (same.trans eq.symm)⟩

/-- Exactly one of the two actual deep sites is adjacent to both endpoints of every
bare boundary edge. The original DSS on that edge supplies existence, and no-four-clique
supplies uniqueness. -/
theorem edge_colour (size : n=10 ∨ n=11) (hm : M.diagram.m=30) (hb : M.diagram.B=17 ∨ M.diagram.B=18)
    (span : Classification.ShortCaps.MixedSpan D) (whole : originalBlock M.root=Q D)
    {x y : Fin M.diagram.m} (pair : Z={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    {s : Finset (Fin n)} (h : s∈pairs (labels M P hk x y)) :
    ∃! a : Fin M.diagram.m, a∈Z ∧ ∀i∈s, VoronoiAdjacent M.diagram.center a (K10.B18Actual.TenCuts.site M P hk i) := by
  obtain ⟨f,row,_⟩ := unique_source M P hk size hm hb span whole pair edge h
  obtain ⟨a,az,raw⟩ := K10.B18Actual.TenDss.source M f
  have af : a∈f.val.val := raw.symm ▸ Finset.mem_insert_self _ _
  have vertex {i : Fin n} (si : i∈s) : K10.B18Actual.TenCuts.site M P hk i∈K10.B18Actual.TenDss.base M f :=
    row.symm ▸ Finset.mem_image_of_mem (K10.B18Actual.TenCuts.site M P hk) si
  have rods (i : Fin n) (si : i∈s) : VoronoiAdjacent M.diagram.center a (K10.B18Actual.TenCuts.site M P hk i) :=
    Classification.ShortCaps.original_pair D
      (fun same=>(Finset.mem_sdiff.mp (vertex si)).2 (same ▸ az)) af (Finset.mem_sdiff.mp (vertex si)).1
  refine ⟨a,⟨az,rods⟩,?_⟩
  rintro b ⟨bz,brods⟩
  by_contra different
  have ab : VoronoiAdjacent M.diagram.center a b := by
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at az bz
    rcases az with rfl|rfl <;> rcases bz with rfl|rfl
    · exact (different rfl).elim
    · exact edge
    · exact edge.symm
    · exact (different rfl).elim
  obtain ⟨i,_,j,_,ij,shape⟩ := pair_members h
  have si : i∈s := by rw [shape];simp
  have sj : j∈s := by rw [shape];simp
  have last := Classification.ShortCaps.original_pair D ((site_inj M P hk).ne ij)
    (Finset.mem_sdiff.mp (vertex si)).1 (Finset.mem_sdiff.mp (vertex sj)).1
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent M.diagram.normalizedCover M.diagram.prepared.private_points
    ab (rods i si) (rods j sj) (brods i si) (brods j sj) last

end
end DiskCovering.N30.Lower.B18.Planar.B18Actual.ActiveCycle
