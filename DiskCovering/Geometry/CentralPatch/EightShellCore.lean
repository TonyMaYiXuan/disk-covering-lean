module

public import DiskCovering.Geometry.CentralPatch.CentralPatchEuler
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget

@[expose] public section

/-!
The actual central patch on ten sites with an eight-vertex, chordless rim.
Any shell-shell edge in this patch follows the rim, so Euler's formula leaves
exactly two faces off the rim. Those faces are the two sides of the edge
between the original deep sites.
-/

namespace DiskCovering.Geometry.CentralPatch.EightShellCore

open DiskCovering.Geometry.UnitDiskVoronoi Radial.RadialNormalization Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open UnitDiskVoronoi.VoronoiFaceOrientation UnitDiskVoronoi.VoronoiCycleFilling UnitDiskVoronoi.VoronoiStarBudget
open scoped Classical
noncomputable section

variable {n : ℕ} {c : Fin n → Point} {r : ℝ} {root : InteriorVertex c}
variable (D : Data c (originalBlock root)) (h : NormalizedCover c r)

/-- Original faces incident to the rim edges, viewed inside the block. -/
def rimFaces := Finset.univ.image D.insideFace

private theorem rim_edge_mem (i : Fin D.size) :
    (D.vertex i, D.vertex (finRotate D.size i)) ∈ rim c (originalBlock root) := by
  rw [D.rim_complete]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private theorem shell_labels {a : Fin n} (ha : a ∈ originalBlock root) (hs : a ∈ shellSites c) :
    ∃ i, a = D.vertex i := by
  have hm : a ∈ originalBlock root ∩ shellSites c := Finset.mem_inter.mpr ⟨ha,hs⟩
  rw [←D.vertex_image] at hm
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
  exact ⟨i,rfl⟩

include h in
private theorem face_adj {f : VoronoiFace c} {a b : Fin n} (hne : a ≠ b)
    (ha : a ∈ f.val) (hb : b ∈ f.val) : VoronoiAdjacent c a b :=
  ⟨hne,f.witness,f.witness_mem h.no_three_collinear _ ha,
    f.witness_mem h.no_three_collinear _ hb⟩

section Chordless

variable (short : ∀ {i j : Fin D.size}, VoronoiAdjacent c (D.vertex i) (D.vertex j) →
  j = finRotate D.size i ∨ i = finRotate D.size j)

include short h in
private theorem shell_face_consecutive
    (f : VoronoiFace c) {i j : Fin D.size} (hne : i ≠ j)
    (hi : D.vertex i ∈ f.val) (hj : D.vertex j ∈ f.val) :
    j = finRotate D.size i ∨ i = finRotate D.size j :=
  short (face_adj h (D.vertex.injective.ne hne) hi hj)

include h in
private theorem rim_face_at (f : VoronoiFace c) (hf : f.val ⊆ originalBlock root)
    (i : Fin D.size) (ha : D.vertex i ∈ f.val)
    (hb : D.vertex (finRotate D.size i) ∈ f.val) :
    f = D.insideFace i := by
  have hc := pair_card_one_of_rim h (rim_edge_mem D i)
  obtain ⟨_,_,h₁,h₂,_,_,_,_⟩ := directed_edge_owners h _ (D.inside_edge i)
  exact Finset.card_le_one.mp hc.le _ (mem_pairFaces.mpr ⟨hf,ha,hb⟩)
    _ (mem_pairFaces.mpr ⟨D.inside_subset i,h₁,h₂⟩)

private theorem no_shell_triangle : ∀ i j k : Fin 8,
    (j = finRotate 8 i ∨ i = finRotate 8 j) →
    (k = finRotate 8 i ∨ i = finRotate 8 k) →
    (k = finRotate 8 j ∨ j = finRotate 8 k) → False := by decide +kernel

private theorem cast_rotate {m k : ℕ} (e : m = k) (i : Fin m) :
    Fin.cast e (finRotate m i) = finRotate k (Fin.cast e i) := by
  subst k
  rfl

include h short in
/-- A central face on a chordless octagonal rim contains a deep site. -/
theorem no_shell_face (h8 : D.size = 8)
    (f : VoronoiFace c) (hf : f.val ⊆ originalBlock root) : ¬ f.val ⊆ shellSites c := by
  intro hs
  obtain ⟨a,b,d,hab,had,hbd,hval⟩ := Finset.card_eq_three.mp f.card
  have hm (x : Fin n) (hx : x ∈ ({a,b,d} : Finset (Fin n))) :
      ∃ i, x = D.vertex i := shell_labels D (hf (hval.symm ▸ hx)) (hs (hval.symm ▸ hx))
  obtain ⟨i,rfl⟩ := hm a (by simp)
  obtain ⟨j,rfl⟩ := hm b (by simp)
  obtain ⟨k,rfl⟩ := hm d (by simp)
  have read {u v : Fin D.size} (hne : D.vertex u ≠ D.vertex v)
      (hu : D.vertex u ∈ f.val) (hv : D.vertex v ∈ f.val) :
      Fin.cast h8 v = finRotate 8 (Fin.cast h8 u) ∨ Fin.cast h8 u = finRotate 8 (Fin.cast h8 v) := by
    rcases shell_face_consecutive D h short f (fun e => hne (congrArg D.vertex e)) hu hv with e | e
    · exact Or.inl ((congrArg (Fin.cast h8) e).trans (cast_rotate h8 u))
    · exact Or.inr ((congrArg (Fin.cast h8) e).trans (cast_rotate h8 v))
  exact no_shell_triangle (Fin.cast h8 i) (Fin.cast h8 j) (Fin.cast h8 k)
    (read hab (by simp [hval]) (by simp [hval]))
    (read had (by simp [hval]) (by simp [hval]))
    (read hbd (by simp [hval]) (by simp [hval]))

include h short in
private theorem shell_card_le (h8 : D.size = 8)
    (f : VoronoiFace c) (hf : f.val ⊆ originalBlock root) :
    (f.val ∩ shellSites c).card ≤ 2 := by
  by_contra! he
  have hs : f.val ∩ shellSites c = f.val :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [f.card]; omega)
  exact no_shell_face D h short h8 f hf (hs ▸ Finset.inter_subset_right)

include h short in
private theorem rim_shell_pair (h8 : D.size = 8)
    (i : Fin D.size) :
    (D.insideFace i).val ∩ shellSites c =
      {D.vertex i,D.vertex (finRotate D.size i)} := by
  let f := D.insideFace i
  obtain ⟨_,_,h₁,h₂,hn,_,_,_⟩ := directed_edge_owners h _ (D.inside_edge i)
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨Finset.mem_inter.mpr ⟨h₁,(Finset.mem_inter.mp (D.vertex_mem i)).2⟩,
      Finset.mem_inter.mpr ⟨h₂,(Finset.mem_inter.mp (D.vertex_mem _)).2⟩⟩
  · rw [Finset.card_pair hn]
    exact shell_card_le D h short h8 f (D.inside_subset i)

include short h in
private theorem inside_injective (h8 : D.size = 8) : Function.Injective D.insideFace := by
  intro i j e
  have he := congrArg (fun f : VoronoiFace c => f.val ∩ shellSites c) e
  rw [rim_shell_pair D h short h8 i, rim_shell_pair D h short h8 j] at he
  exact D.vertex.injective (rim_order_of_edge_eq h (rim_edge_mem D i) (rim_edge_mem D j)
    (Subtype.ext he)).1

variable (hroot : root.val ∉ shellSites c) (deep : deepSites c ⊆ originalBlock root)
variable (ten : (originalBlock root).card = 10)

include h hroot deep ten in
private theorem central_card (h8 : D.size = 8) : (faces c (originalBlock root)).card = 10 := by
  let e : ↑(faces c (originalBlock root)) ≃ DiskCovering.Geometry.CentralPatch.CentralPatchEuler.PatchFace c (originalBlock root) :=
    ⟨fun f => ⟨f.val, (Finset.mem_filter.mp f.property).2⟩,
      fun f => ⟨f.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.property⟩⟩,
      fun _ => rfl, fun _ => rfl⟩
  have he := Fintype.card_congr e
  rw [Fintype.card_coe, DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_card] at he
  have hf := DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count h root hroot deep (by omega) D
  omega

theorem rimFaces_subset : rimFaces D ⊆ faces c (originalBlock root) := by
  intro f hf
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.inside_subset i⟩

include h short in
private theorem rimFaces_card (h8 : D.size = 8) :
    (rimFaces D).card = 8 := by
  rw [rimFaces,Finset.card_image_of_injective _ (inside_injective D h short h8)]
  simp [h8]

include h short hroot deep ten in
private theorem central_partition_card (h8 : D.size = 8) :
    (faces c (originalBlock root) \ rimFaces D).card = 2 := by
  rw [Finset.card_sdiff_of_subset (rimFaces_subset D),central_card D h hroot deep ten h8,rimFaces_card D h short h8]

include h short in
private theorem two_shell_on_rimFaces
    {f : VoronoiFace c} (hf : f.val ⊆ originalBlock root) {a b : Fin n}
    (hab : a ≠ b) (ha : a ∈ f.val ∩ shellSites c) (hb : b ∈ f.val ∩ shellSites c) :
    f ∈ rimFaces D := by
  obtain ⟨i,rfl⟩ := shell_labels D (hf (Finset.mem_inter.mp ha).1) (Finset.mem_inter.mp ha).2
  obtain ⟨j,rfl⟩ := shell_labels D (hf (Finset.mem_inter.mp hb).1) (Finset.mem_inter.mp hb).2
  have hi := (Finset.mem_inter.mp ha).1
  have hj := (Finset.mem_inter.mp hb).1
  rcases shell_face_consecutive D h short f (fun e => hab (congrArg D.vertex e)) hi hj with e | e
  · refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
    exact (rim_face_at D h f hf i hi (e ▸ hj)).symm
  · refine Finset.mem_image.mpr ⟨j,Finset.mem_univ _,?_⟩
    exact (rim_face_at D h f hf j hj (e ▸ hi)).symm

include deep ten in
private theorem deep_card (h8 : D.size = 8) : (deepSites c).card = 2 := by
  have e : originalBlock root \ shellSites c = deepSites c := by
    ext i
    simp only [deepSites, Finset.mem_sdiff]
    exact ⟨fun q => ⟨originalBlock_subset root q.1, q.2⟩,
      fun q => ⟨deep (Finset.mem_sdiff.mpr q), q.2⟩⟩
  have counts := Finset.card_sdiff_add_card_inter (originalBlock root) (shellSites c)
  rw [e, ← D.size_eq_shell_card, h8, ten] at counts
  omega

private theorem deep_split {f : VoronoiFace c} (hf : f.val ⊆ originalBlock root) :
    (f.val ∩ deepSites c).card + (f.val ∩ shellSites c).card = 3 := by
  have e : f.val \ shellSites c = f.val ∩ deepSites c := by
    ext x
    simp only [deepSites,Finset.mem_sdiff,Finset.mem_inter]
    exact ⟨fun h => ⟨h.1,originalBlock_subset root (hf h.1),h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [← e,Finset.card_sdiff_add_card_inter,f.card]

include h short hroot deep ten in
/-- All eight original rim-edge faces have one deep vertex. The two other
actual central faces each contain both deep vertices. -/
theorem central_partition (h8 : D.size = 8) :
    (rimFaces D).card = 8 ∧ (faces c (originalBlock root) \ rimFaces D).card = 2 ∧
    (∀ f ∈ rimFaces D, (f.val ∩ deepSites c).card = 1) ∧
    ∀ f ∈ faces c (originalBlock root) \ rimFaces D, deepSites c ⊆ f.val := by
  refine ⟨rimFaces_card D h short h8,central_partition_card D h short hroot deep ten h8,?_,?_⟩
  · intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    have hm := deep_split (D.inside_subset i)
    rw [rim_shell_pair D h short h8 i,Finset.card_pair (D.consecutive_ne h i)] at hm
    omega
  · intro f hf
    obtain ⟨hf,hn⟩ := Finset.mem_sdiff.mp hf
    have hs := (Finset.mem_filter.mp hf).2
    have hS : (f.val ∩ shellSites c).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      by_contra hab
      exact hn (two_shell_on_rimFaces D h short hs hab ha hb)
    have hD : (deepSites c).card ≤ (f.val ∩ deepSites c).card := by
      have h := deep_split hs
      rw [deep_card D deep ten h8]
      omega
    have e : f.val ∩ deepSites c = deepSites c :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right hD
    rw [←e]
    exact Finset.inter_subset_left

include h short hroot deep ten in
/-- The original two deep labels are adjacent, and the two sides of that
same edge are precisely the two central faces off the eight rim edges. -/
theorem deep_edge (h8 : D.size = 8) :
    ∃ a b, a ≠ b ∧ deepSites c = {a,b} ∧ VoronoiAdjacent c a b ∧
      pairFaces c (originalBlock root) a b = faces c (originalBlock root) \ rimFaces D := by
  obtain ⟨a,b,hn,hab⟩ := Finset.card_eq_two.mp (deep_card D deep ten h8)
  obtain ⟨_,ht,_hper,hc⟩ := central_partition D h short hroot deep ten h8
  have mem : (faces c (originalBlock root) \ rimFaces D).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨f,hf⟩ := mem
  have ha : a ∈ deepSites c := by simp [hab]
  have hb : b ∈ deepSites c := by simp [hab]
  refine ⟨a,b,hn,hab,face_adj h hn (hc f hf ha) (hc f hf hb),?_⟩
  ext g
  constructor
  · intro hg
    obtain ⟨hsub,ha',hb'⟩ := mem_pairFaces.mp hg
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsub⟩,?_⟩
    intro hP
    have hpc := _hper g hP
    have hs : ({a,b} : Finset (Fin n)) ⊆ g.val ∩ deepSites c := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨Finset.mem_inter.mpr ⟨ha',ha⟩,Finset.mem_inter.mpr ⟨hb',hb⟩⟩
    have hd := Finset.card_le_card hs
    rw [Finset.card_pair hn,hpc] at hd
    omega
  · intro hg
    exact mem_pairFaces.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hg).1).2,
      hc g hg ha,hc g hg hb⟩

include h short hroot deep ten in
private theorem one_deep_iff (h8 : D.size = 8) {a b : Fin n} (hab : a ≠ b)
    (hd : deepSites c = {a, b}) {f : VoronoiFace c} (hf : f ∈ rimFaces D) :
    a ∈ f.val ↔ b ∉ f.val := by
  have hc := (central_partition D h short hroot deep ten h8).2.2.1 f hf
  rw [hd, Finset.inter_comm] at hc
  have he : ({a,b} : Finset (Fin n)) ∩ f.val = ({a,b} : Finset (Fin n)).filter (· ∈ f.val) :=
    Finset.ext fun _ => by simp only [Finset.mem_inter, Finset.mem_filter]
  rw [he] at hc
  by_cases ha' : a ∈ f.val <;> by_cases hb' : b ∈ f.val <;>
    simp_all [Finset.filter_insert, Finset.filter_singleton]

include h short hroot deep ten in
/-- Consecutive rim faces switch deep sites exactly at a shell label
of a DDS face. -/
theorem switch_iff (h8 : D.size = 8) {a b : Fin n} (hab : a ≠ b)
    (hd : deepSites c = {a, b}) (i : Fin D.size) :
    (¬ (a ∈ (D.insideFace i).val ↔ a ∈ (D.insideFace (finRotate D.size i)).val)) ↔
      ∃ f ∈ faces c (originalBlock root) \ rimFaces D, D.vertex (finRotate D.size i) ∈ f.val := by
  obtain ⟨_, _, _, hboth⟩ := central_partition D h short hroot deep ten h8
  let j := finRotate D.size i
  let v := D.vertex j
  let f := D.insideFace i
  let g := D.insideFace j
  have hfne : f ≠ g :=
    (inside_injective D h short h8).ne (fun hij => D.consecutive_ne h i (congrArg D.vertex hij))
  have hvS : v ∈ shellSites c := (Finset.mem_inter.mp (D.vertex_mem j)).2
  obtain ⟨_, _, _, hfV, _, _, _, _⟩ := directed_edge_owners h _ (D.inside_edge i)
  obtain ⟨_, _, hgV, _, _, _, _, _⟩ := directed_edge_owners h _ (D.inside_edge j)
  have hfR : f ∈ rimFaces D := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hgR : g ∈ rimFaces D := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have rim_at {u : VoronoiFace c} (hu : u ∈ rimFaces D) (huV : v ∈ u.val) : u = f ∨ u = g := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
    have hv : v ∈ (D.insideFace k).val ∩ shellSites c := Finset.mem_inter.mpr ⟨huV, hvS⟩
    rw [rim_shell_pair D h short h8 k] at hv
    rcases Finset.mem_insert.mp hv with e | e
    · exact Or.inr (congrArg D.insideFace (D.vertex.injective e).symm)
    · have ej : j = finRotate D.size k := D.vertex.injective (Finset.mem_singleton.mp e)
      exact Or.inl (congrArg D.insideFace ((finRotate D.size).injective ej).symm)
  have ha : a ∈ deepSites c := by simp [hd]
  have hb : b ∈ deepSites c := by simp [hd]
  change (¬ (a ∈ f.val ↔ a ∈ g.val)) ↔
    ∃ u ∈ faces c (originalBlock root) \ rimFaces D, v ∈ u.val
  constructor
  · intro hswitch
    by_contra! hnone
    let P := pairFaces c (originalBlock root) a v
    have hex : P.Nonempty := by
      by_cases hfA : a ∈ f.val
      · exact ⟨f, mem_pairFaces.mpr ⟨D.inside_subset i, hfA, hfV⟩⟩
      · have hgA : a ∈ g.val := by tauto
        exact ⟨g, mem_pairFaces.mpr ⟨D.inside_subset j, hgA, hgV⟩⟩
    have haN := (Finset.mem_sdiff.mp ha).2
    have hav : a ≠ v := fun e => haN (e.symm ▸ hvS)
    have hbound := pair_card h hav hex
    have hnrim : ¬ ((a,v) ∈ rim c (originalBlock root) ∨ (v,a) ∈ rim c (originalBlock root)) := by
      intro e
      obtain ⟨k, hk | hk⟩ := (D.rim_pair_iff_cycle a v).mp e
      · exact haN (hk.1 ▸ (Finset.mem_inter.mp (D.vertex_mem k)).2)
      · exact haN (hk.2 ▸ (Finset.mem_inter.mp (D.vertex_mem (finRotate D.size k))).2)
    rw [ite_eq_right hnrim] at hbound
    change P.card = 2 at hbound
    have hmem {u : VoronoiFace c} (hu : u ∈ P) : u = f ∨ u = g := by
      obtain ⟨huQ, _, huV⟩ := mem_pairFaces.mp hu
      have huR : u ∈ rimFaces D := by
        by_contra hn
        exact hnone u (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huQ⟩, hn⟩) huV
      exact rim_at huR huV
    have hle : P.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro u hu w hw
      rcases hmem hu with rfl | rfl <;> rcases hmem hw with rfl | rfl
      · rfl
      · exact False.elim (hswitch (iff_of_true (mem_pairFaces.mp hu).2.1 (mem_pairFaces.mp hw).2.1))
      · exact False.elim (hswitch (iff_of_true (mem_pairFaces.mp hw).2.1 (mem_pairFaces.mp hu).2.1))
      · rfl
    omega
  · rintro ⟨u, hu, huV⟩
    have huQ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
    have huf : u ≠ f := fun e => (Finset.mem_sdiff.mp hu).2 (e.symm ▸ hfR)
    have hug : u ≠ g := fun e => (Finset.mem_sdiff.mp hu).2 (e.symm ▸ hgR)
    have not_both {x : Fin n} (hx : x ∈ deepSites c) (hfX : x ∈ f.val) (hgX : x ∈ g.val) : False := by
      have hne : x ≠ v := fun e => (Finset.mem_sdiff.mp hx).2 (e.symm ▸ hvS)
      have hthree : ({u, f, g} : Finset (VoronoiFace c)) ⊆ pairFaces c (originalBlock root) x v := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨mem_pairFaces.mpr ⟨huQ, hboth u hu hx, huV⟩,
          mem_pairFaces.mpr ⟨D.inside_subset i, hfX, hfV⟩,
          mem_pairFaces.mpr ⟨D.inside_subset j, hgX, hgV⟩⟩
      have hcard := Finset.card_le_card hthree
      have htwo := pair_card_le_two h (originalBlock root) hne
      rw [Finset.card_insert_of_notMem (by simp [huf, hug]), Finset.card_pair hfne] at hcard
      omega
    intro he
    by_cases hfA : a ∈ f.val
    · exact not_both ha hfA (he.mp hfA)
    · have hfB : b ∈ f.val := by by_contra hfB; exact hfA ((one_deep_iff D h short hroot deep ten h8 hab hd hfR).mpr hfB)
      have hgB : b ∈ g.val := by by_contra hgB; exact hfA (he.mpr ((one_deep_iff D h short hroot deep ten h8 hab hd hgR).mpr hgB))
      exact not_both hb hfB hgB

include h deep in
private theorem degree_faces {a : Fin n} (ha : a ∈ deepSites c) :
    (UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c a).card =
      ((faces c (originalBlock root)).filter fun f => a ∈ f.val).card := by
  have hi := Finset.mem_sdiff.mp ha
  let S := (faces c (originalBlock root)).filter fun f => a ∈ f.val
  let e : IncidentFace c a ≃ ↑S :=
    ⟨fun f => ⟨f.val,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,DiskCovering.Geometry.CentralPatch.CentralPatchLink.deep_face_subset
        h root (deep ha) hi.2 f.val f.property⟩,f.property⟩⟩,
      fun f => ⟨f.val,(Finset.mem_filter.mp f.property).2⟩,fun _ => rfl,fun _ => rfl⟩
  have he := Fintype.card_congr e
  rw [incident_card_eq_neighbor_card h (mem_interiorSites.mp hi.1),
    Fintype.card_coe] at he
  exact he

include h short hroot deep ten in
/-- Each deep site has the two shared DDS faces and exactly those DSS
faces whose original rim edge it supports. -/
theorem degree_eq_rim_count (h8 : D.size = 8) {a : Fin n} (ha : a ∈ deepSites c) :
    (UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c a).card =
      ((Finset.univ : Finset (Fin D.size)).filter fun i => a ∈ (D.insideFace i).val).card + 2 := by
  obtain ⟨_, hrest, _, hboth⟩ := central_partition D h short hroot deep ten h8
  let P := (faces c (originalBlock root)).filter fun f => a ∈ f.val
  let R := (rimFaces D).filter fun f => a ∈ f.val
  let S := (Finset.univ : Finset (Fin D.size)).filter fun i => a ∈ (D.insideFace i).val
  have hsplit : P \ R = faces c (originalBlock root) \ rimFaces D := by
    ext f
    simp only [P, R, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hf, ha'⟩, hn⟩
      exact ⟨hf, fun hr => hn ⟨hr, ha'⟩⟩
    · rintro ⟨hf, hn⟩
      exact ⟨⟨hf, hboth f (Finset.mem_sdiff.mpr ⟨hf, hn⟩) ha⟩, fun hr => hn hr.1⟩
  have himage : S.image D.insideFace = R := by simp [S, R, rimFaces, Finset.filter_image]
  have hRP : R ⊆ P := Finset.filter_subset_filter _ (rimFaces_subset D)
  have hc := Finset.card_sdiff_of_subset hRP
  rw [hsplit, hrest, ← himage,
    Finset.card_image_of_injective _ (inside_injective D h short h8)] at hc
  have hle := Finset.card_le_card hRP
  rw [← himage, Finset.card_image_of_injective _ (inside_injective D h short h8)] at hle
  rw [degree_faces h deep ha]
  change P.card = S.card + 2
  omega

private theorem octagon_runs :
    ∀ p : Fin 8 → Bool,
      (Finset.univ.filter fun i => p i = true).card = 4 →
      (Finset.univ.filter fun i => p i ≠ p (finRotate 8 i)).card ≤ 2 →
      ∃ start : Fin 8, ∀ k : Fin 8, p (start + k) = decide (k.val < 4) := by
  decide +kernel

include h short hroot deep ten in
/-- At degree six, the actual DSS faces of one deep site form one
four-edge arc, followed by the four-edge arc of the other deep site. -/
theorem six_rim_arc (h8 : D.size = 8) {a b : Fin n} (hab : a ≠ b)
    (hd : deepSites c = {a, b}) (ha6 : (UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c a).card = 6) :
    ∃ start : Fin 8, ∀ k : Fin 8,
      a ∈ (D.insideFace (Fin.cast h8.symm (start + k))).val ↔ k.val < 4 := by
  let label := finCongr h8.symm
  let p (i : Fin 8) := decide (a ∈ (D.insideFace (label i)).val)
  let C := Finset.univ.filter fun i => p i ≠ p (finRotate 8 i)
  let T := faces c (originalBlock root) \ rimFaces D
  have ha : a ∈ deepSites c := by simp [hd]
  have hb : b ∈ deepSites c := by simp [hd]
  have h4 := degree_eq_rim_count D h short hroot deep ten h8 ha
  have hc : (Finset.univ.filter fun i => p i = true).card = 4 := by
    have himage :
        (Finset.univ.filter fun i => p i = true).image label =
          Finset.univ.filter fun i => a ∈ (D.insideFace i).val := by
      ext i
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        p, decide_eq_true_eq]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro hi
        exact ⟨label.symm i, by simpa, label.apply_symm_apply i⟩
    have he := Finset.card_image_of_injective (Finset.univ.filter fun i => p i = true)
      label.injective
    rw [himage] at he
    omega
  have next (i : Fin 8) : label (finRotate 8 i) = finRotate D.size (label i) :=
    cast_rotate h8.symm i
  have witness (i : Fin 8) (hi : i ∈ C) :
      ∃ f ∈ T, D.vertex (label (finRotate 8 i)) ∈ f.val := by
    rw [next]
    apply (switch_iff D h short hroot deep ten h8 hab hd (label i)).mp
    intro he
    rw [Finset.mem_filter] at hi
    apply hi.2
    unfold p
    rw [next]
    exact decide_eq_decide.mpr he
  let hit (i : Fin 8) :=
    if hi : i ∈ C then Classical.choose (witness i hi) else D.insideFace (label i)
  have hit_spec {i} (hi : i ∈ C) :
      hit i ∈ T ∧ D.vertex (label (finRotate 8 i)) ∈ (hit i).val := by
    simpa only [hit, dite_eq_left hi] using Classical.choose_spec (witness i hi)
  obtain ⟨_, hT, _, hboth⟩ := central_partition D h short hroot deep ten h8
  have hle : C.card ≤ 2 := by
    refine (Finset.card_le_card_of_injOn hit (fun i hi => (hit_spec hi).1) ?_).trans (by
      change T.card ≤ 2
      exact hT.le)
    intro i hi j hj hij
    apply (finRotate 8).injective
    apply label.injective
    apply D.vertex.injective
    let v := D.vertex (label (finRotate 8 i))
    let w := D.vertex (label (finRotate 8 j))
    have hvs : v ∈ shellSites c := (Finset.mem_inter.mp (D.vertex_mem _)).2
    have hws : w ∈ shellSites c := (Finset.mem_inter.mp (D.vertex_mem _)).2
    have hsa := (Finset.mem_sdiff.mp ha).2
    have hsb := (Finset.mem_sdiff.mp hb).2
    have hmembers := hboth (hit i) (hit_spec hi).1
    have hface : (hit i).val = {v, a, b} := face_vertices_of_three h _
      (fun e => hsa (e ▸ hvs)) (fun e => hsb (e ▸ hvs)) hab
      (hit_spec hi).2 (hmembers ha) (hmembers hb)
    have hw : w ∈ (hit i).val := hij.symm ▸ (hit_spec hj).2
    rw [hface] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton,
      show w ≠ a from fun e => hsa (e ▸ hws),
      show w ≠ b from fun e => hsb (e ▸ hws), or_false] at hw
    exact hw.symm
  obtain ⟨start, hs⟩ := octagon_runs p hc hle
  refine ⟨start, fun k => ?_⟩
  exact decide_eq_decide.mp (hs k)

include h short hroot deep ten in
/-- The same two actual deep stars have twelve incident face occurrences:
eight from the distinct original rim faces and four from the two sides
of the common deep edge. -/
theorem degree_sum (h8 : D.size = 8)
    {a b : Fin n} (hab : a ≠ b) (hd : deepSites c = {a,b}) :
    (UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c a).card +
      (UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c b).card = 12 := by
  have ha : a ∈ deepSites c := by simp [hd]
  have hb : b ∈ deepSites c := by simp [hd]
  let I := Finset.univ.filter fun i => a ∈ (D.insideFace i).val
  let J := Finset.univ.filter fun i => b ∈ (D.insideFace i).val
  have hcomp : Finset.univ \ J = I := by
    ext i
    have hi : D.insideFace i ∈ rimFaces D := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp only [I, J, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (one_deep_iff D h short hroot deep ten h8 hab hd hi).symm
  have hcount := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin D.size)) J
  rw [hcomp, Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at hcount
  rw [degree_eq_rim_count D h short hroot deep ten h8 ha,
    degree_eq_rim_count D h short hroot deep ten h8 hb]
  change I.card + 2 + (J.card + 2) = 12
  omega

end Chordless
end
end DiskCovering.Geometry.CentralPatch.EightShellCore
