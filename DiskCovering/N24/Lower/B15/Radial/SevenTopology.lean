module

public import DiskCovering.Geometry.CentralPatch.CentralPatchEuler
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget

@[expose] public section

/-!
The actual central patch on nine sites with a seven-vertex, chordless rim.
Any shell-shell edge in this patch follows the rim, so Euler's formula leaves
exactly two faces off the rim. Those faces are the two sides of the edge
between the original deep sites.
-/

namespace DiskCovering.N24.Lower.B15.Radial.SevenTopology

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralPatchIncidence Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.UnitDiskVoronoi.VoronoiCycleFilling Geometry.UnitDiskVoronoi.VoronoiStarBudget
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

private theorem no_shell_triangle : ∀ i j k : Fin 7,
    (j = finRotate 7 i ∨ i = finRotate 7 j) →
    (k = finRotate 7 i ∨ i = finRotate 7 k) →
    (k = finRotate 7 j ∨ j = finRotate 7 k) → False := by decide +kernel

private theorem cast_rotate {m k : ℕ} (e : m = k) (i : Fin m) :
    Fin.cast e (finRotate m i) = finRotate k (Fin.cast e i) := by
  subst k
  rfl

include h short in
/-- A central face on a chordless heptagonal rim contains a deep site. -/
theorem no_shell_face (h7 : D.size = 7)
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
      Fin.cast h7 v = finRotate 7 (Fin.cast h7 u) ∨ Fin.cast h7 u = finRotate 7 (Fin.cast h7 v) := by
    rcases shell_face_consecutive D h short f (fun e => hne (congrArg D.vertex e)) hu hv with e | e
    · exact Or.inl ((congrArg (Fin.cast h7) e).trans (cast_rotate h7 u))
    · exact Or.inr ((congrArg (Fin.cast h7) e).trans (cast_rotate h7 v))
  exact no_shell_triangle (Fin.cast h7 i) (Fin.cast h7 j) (Fin.cast h7 k)
    (read hab (by simp [hval]) (by simp [hval]))
    (read had (by simp [hval]) (by simp [hval]))
    (read hbd (by simp [hval]) (by simp [hval]))

include h short in
private theorem shell_card_le (h7 : D.size = 7)
    (f : VoronoiFace c) (hf : f.val ⊆ originalBlock root) :
    (f.val ∩ shellSites c).card ≤ 2 := by
  by_contra! he
  have hs : f.val ∩ shellSites c = f.val :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [f.card]; omega)
  exact no_shell_face D h short h7 f hf (hs ▸ Finset.inter_subset_right)

include h short in
private theorem rim_shell_pair (h7 : D.size = 7)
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
    exact shell_card_le D h short h7 f (D.inside_subset i)

include short h in
private theorem inside_injective (h7 : D.size = 7) : Function.Injective D.insideFace := by
  intro i j e
  have he := congrArg (fun f : VoronoiFace c => f.val ∩ shellSites c) e
  rw [rim_shell_pair D h short h7 i, rim_shell_pair D h short h7 j] at he
  exact D.vertex.injective (rim_order_of_edge_eq h (rim_edge_mem D i) (rim_edge_mem D j)
    (Subtype.ext he)).1

variable (hroot : root.val ∉ shellSites c) (deep : deepSites c ⊆ originalBlock root)
variable (nine : (originalBlock root).card = 9)

include h hroot deep nine in
private theorem central_card (h7 : D.size = 7) : (faces c (originalBlock root)).card = 9 := by
  let e : ↑(faces c (originalBlock root)) ≃ Geometry.CentralPatch.CentralPatchEuler.PatchFace c (originalBlock root) :=
    ⟨fun f => ⟨f.val, (Finset.mem_filter.mp f.property).2⟩,
      fun f => ⟨f.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.property⟩⟩,
      fun _ => rfl, fun _ => rfl⟩
  have he := Fintype.card_congr e
  rw [Fintype.card_coe, Geometry.CentralPatch.CentralPatchEuler.face_card] at he
  have hf := Geometry.CentralPatch.CentralPatchEuler.face_count h root hroot deep (by omega) D
  omega

theorem rimFaces_subset : rimFaces D ⊆ faces c (originalBlock root) := by
  intro f hf
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.inside_subset i⟩

include h short in
private theorem rimFaces_card (h7 : D.size = 7) :
    (rimFaces D).card = 7 := by
  rw [rimFaces,Finset.card_image_of_injective _ (inside_injective D h short h7)]
  simp [h7]

include h short hroot deep nine in
private theorem central_partition_card (h7 : D.size = 7) :
    (faces c (originalBlock root) \ rimFaces D).card = 2 := by
  rw [Finset.card_sdiff_of_subset (rimFaces_subset D),central_card D h hroot deep nine h7,rimFaces_card D h short h7]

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

include deep nine in
private theorem deep_card (h7 : D.size = 7) : (deepSites c).card = 2 := by
  have e : originalBlock root \ shellSites c = deepSites c := by
    ext i
    simp only [deepSites, Finset.mem_sdiff]
    exact ⟨fun q => ⟨originalBlock_subset root q.1, q.2⟩,
      fun q => ⟨deep (Finset.mem_sdiff.mpr q), q.2⟩⟩
  have counts := Finset.card_sdiff_add_card_inter (originalBlock root) (shellSites c)
  rw [e, ← D.size_eq_shell_card, h7, nine] at counts
  omega

private theorem deep_split {f : VoronoiFace c} (hf : f.val ⊆ originalBlock root) :
    (f.val ∩ deepSites c).card + (f.val ∩ shellSites c).card = 3 := by
  have e : f.val \ shellSites c = f.val ∩ deepSites c := by
    ext x
    simp only [deepSites,Finset.mem_sdiff,Finset.mem_inter]
    exact ⟨fun h => ⟨h.1,originalBlock_subset root (hf h.1),h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [← e,Finset.card_sdiff_add_card_inter,f.card]

include h short hroot deep nine in
/-- All seven original rim-edge faces have one deep vertex. The two other
actual central faces each contain both deep vertices. -/
theorem central_partition (h7 : D.size = 7) :
    (rimFaces D).card = 7 ∧ (faces c (originalBlock root) \ rimFaces D).card = 2 ∧
    (∀ f ∈ rimFaces D, (f.val ∩ deepSites c).card = 1) ∧
    ∀ f ∈ faces c (originalBlock root) \ rimFaces D, deepSites c ⊆ f.val := by
  refine ⟨rimFaces_card D h short h7,central_partition_card D h short hroot deep nine h7,?_,?_⟩
  · intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    have hm := deep_split (D.inside_subset i)
    rw [rim_shell_pair D h short h7 i,Finset.card_pair (D.consecutive_ne h i)] at hm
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
      rw [deep_card D deep nine h7]
      omega
    have e : f.val ∩ deepSites c = deepSites c :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right hD
    rw [←e]
    exact Finset.inter_subset_left

include h short hroot deep nine in
private theorem one_deep_iff (h7 : D.size = 7) {a b : Fin n} (hab : a ≠ b)
    (hd : deepSites c = {a, b}) {f : VoronoiFace c} (hf : f ∈ rimFaces D) :
    a ∈ f.val ↔ b ∉ f.val := by
  have hc := (central_partition D h short hroot deep nine h7).2.2.1 f hf
  rw [hd, Finset.inter_comm] at hc
  have he : ({a,b} : Finset (Fin n)) ∩ f.val = ({a,b} : Finset (Fin n)).filter (· ∈ f.val) :=
    Finset.ext fun _ => by simp only [Finset.mem_inter, Finset.mem_filter]
  rw [he] at hc
  by_cases ha' : a ∈ f.val <;> by_cases hb' : b ∈ f.val <;>
    simp_all [Finset.filter_insert, Finset.filter_singleton]

include h short hroot deep nine in
/-- Consecutive rim faces switch deep sites exactly at a shell label
of a DDS face. -/
theorem switch_iff (h7 : D.size = 7) {a b : Fin n} (hab : a ≠ b)
    (hd : deepSites c = {a, b}) (i : Fin D.size) :
    (¬ (a ∈ (D.insideFace i).val ↔ a ∈ (D.insideFace (finRotate D.size i)).val)) ↔
      ∃ f ∈ faces c (originalBlock root) \ rimFaces D, D.vertex (finRotate D.size i) ∈ f.val := by
  obtain ⟨_, _, _, hboth⟩ := central_partition D h short hroot deep nine h7
  let j := finRotate D.size i
  let v := D.vertex j
  let f := D.insideFace i
  let g := D.insideFace j
  have hfne : f ≠ g :=
    (inside_injective D h short h7).ne (fun hij => D.consecutive_ne h i (congrArg D.vertex hij))
  have hvS : v ∈ shellSites c := (Finset.mem_inter.mp (D.vertex_mem j)).2
  obtain ⟨_, _, _, hfV, _, _, _, _⟩ := directed_edge_owners h _ (D.inside_edge i)
  obtain ⟨_, _, hgV, _, _, _, _, _⟩ := directed_edge_owners h _ (D.inside_edge j)
  have hfR : f ∈ rimFaces D := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hgR : g ∈ rimFaces D := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have rim_at {u : VoronoiFace c} (hu : u ∈ rimFaces D) (huV : v ∈ u.val) : u = f ∨ u = g := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
    have hv : v ∈ (D.insideFace k).val ∩ shellSites c := Finset.mem_inter.mpr ⟨huV, hvS⟩
    rw [rim_shell_pair D h short h7 k] at hv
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
    · have hfB : b ∈ f.val := by by_contra hfB; exact hfA ((one_deep_iff D h short hroot deep nine h7 hab hd hfR).mpr hfB)
      have hgB : b ∈ g.val := by by_contra hgB; exact hfA (he.mpr ((one_deep_iff D h short hroot deep nine h7 hab hd hgR).mpr hgB))
      exact not_both hb hfB hgB

private theorem four_equal :
    ∀ p : Fin 7 → Bool, (Finset.univ.filter fun i => p i ≠ p (finRotate 7 i)).card ≤ 2 →
      ∃ start : Fin 7, ∀ k : Fin 7, k.val<4 → p (start+k)=p start := by decide +kernel

include h short hroot deep nine in
/-- One of the original deep sites occurs in four consecutive original rim
faces. A switch injects into a face containing both actual deep sites. -/
theorem four_at_two (h7 : D.size = 7) :
    ∃ owner ∈ deepSites c, ∃ start : Fin 7, ∀ k : Fin 7, k.val < 4 →
      owner ∈ (D.insideFace (Fin.cast h7.symm (start+k))).val := by
  obtain ⟨a,b,hab,hd⟩ := Finset.card_eq_two.mp (deep_card D deep nine h7)
  let label := finCongr h7.symm
  let p (i : Fin 7) := decide (a ∈ (D.insideFace (label i)).val)
  let C := Finset.univ.filter fun i => p i ≠ p (finRotate 7 i)
  let T := faces c (originalBlock root) \ rimFaces D
  have ha : a ∈ deepSites c := by simp [hd]
  have hb : b ∈ deepSites c := by simp [hd]
  have next (i : Fin 7) : label (finRotate 7 i) = finRotate D.size (label i) :=
    cast_rotate h7.symm i
  have witness (i : Fin 7) (hi : i ∈ C) :
      ∃ f ∈ T, D.vertex (label (finRotate 7 i)) ∈ f.val := by
    rw [next]
    apply (switch_iff D h short hroot deep nine h7 hab hd (label i)).mp
    intro he
    rw [Finset.mem_filter] at hi
    apply hi.2
    unfold p
    rw [next]
    exact decide_eq_decide.mpr he
  let hit (i : Fin 7) :=
    if hi : i ∈ C then Classical.choose (witness i hi) else D.insideFace (label i)
  have hit_spec {i} (hi : i ∈ C) :
      hit i ∈ T ∧ D.vertex (label (finRotate 7 i)) ∈ (hit i).val := by
    simpa only [hit, dite_eq_left hi] using Classical.choose_spec (witness i hi)
  obtain ⟨_, hT, _, hboth⟩ := central_partition D h short hroot deep nine h7
  have hle : C.card ≤ 2 := by
    refine (Finset.card_le_card_of_injOn hit (fun i hi => (hit_spec hi).1) ?_).trans (by
      change T.card ≤ 2
      exact hT.le)
    intro i hi j hj hij
    apply (finRotate 7).injective
    apply label.injective
    apply D.vertex.injective
    let v := D.vertex (label (finRotate 7 i))
    let w := D.vertex (label (finRotate 7 j))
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
  obtain ⟨start, hs⟩ := four_equal p hle
  cases hP : p start with
  | true =>
    refine ⟨a,ha,start,fun k hk => ?_⟩
    exact of_decide_eq_true ((hs k hk).trans hP)
  | false =>
    refine ⟨b,hb,start,fun k hk => ?_⟩
    have hn : a ∉ (D.insideFace (label (start+k))).val :=
      of_decide_eq_false ((hs k hk).trans hP)
    have hr : D.insideFace (label (start+k)) ∈ rimFaces D :=
      Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    by_contra hn'
    exact hn ((one_deep_iff D h short hroot deep nine h7 hab hd hr).mpr hn')

include h short in
/-- With one deep site the same owner belongs to every true rim face. -/
theorem four_at_one (h7 : D.size=7) {a : Fin n} (hd : deepSites c={a}) :
    ∃ owner ∈ deepSites c, ∃ start : Fin 7, ∀ k : Fin 7, k.val < 4 →
      owner ∈ (D.insideFace (Fin.cast h7.symm (start+k))).val := by
  refine ⟨a,by simp [hd],0,fun k _ => ?_⟩
  let i := Fin.cast h7.symm (0+k)
  have hc := deep_split (D.inside_subset i)
  rw [rim_shell_pair D h short h7 i,Finset.card_pair (D.consecutive_ne h i)] at hc
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0<((D.insideFace i).val ∩ deepSites c).card)
  obtain ⟨hv,hva⟩ := Finset.mem_inter.mp hv
  rw [hd,Finset.mem_singleton] at hva
  exact hva ▸ hv

end Chordless
end
end DiskCovering.N24.Lower.B15.Radial.SevenTopology
