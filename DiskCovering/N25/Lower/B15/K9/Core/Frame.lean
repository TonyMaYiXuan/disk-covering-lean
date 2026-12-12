module

public import DiskCovering.N25.Lower.B15.K9.Core.Enumeration

@[expose] public section

/-! The dihedral action is proved once on the ten original vertex labels and
their unordered pairs. Incidence and degree are then transported for any graph. -/

namespace DiskCovering.N25.Lower.B15.K9.Core.NineCore

abbrev Frame := Fin 9 × Bool

namespace Frame

def turn (p : Frame) (i : Nat) : Nat :=
  if i < 9 then (if p.2 then (p.1.val+9-i)%9 else (p.1.val+i)%9) else i

def inv (p : Frame) : Frame :=
  (if p.2 then p.1 else ⟨(9-p.1.val)%9,by omega⟩,p.2)

def vertex (p : Frame) (a : Vertex) : Vertex := ⟨turn p a.val,by
  have h := a.isLt
  simp only [turn]
  split_ifs <;> omega⟩

def edge (p : Frame) (e : Edge) : Edge := sortedEdge (turn p e.1) (turn p e.2)

private theorem turn_inverse_finite :
    ∀ p : Frame, ∀ i : Shell, turn (inv p) (turn p i.val) = i.val := by decide +kernel

theorem turn_inverse (p : Frame) (i : Nat) : turn (inv p) (turn p i) = i := by
  by_cases h : i < 9
  · exact turn_inverse_finite p ⟨i,h⟩
  · simp [turn,h]

theorem turn_injective (p : Frame) : Function.Injective (turn p) :=
  fun a b h => (turn_inverse p a).symm.trans ((congrArg (turn (inv p)) h).trans (turn_inverse p b))

theorem vertex_injective (p : Frame) : Function.Injective (vertex p) :=
  fun _ _ h => Fin.ext (turn_injective p (congrArg Fin.val h))

private theorem vertex_right : ∀ (p : Frame) (i : Vertex), vertex p (vertex (inv p) i) = i := by
  decide +kernel

private theorem rim : ∀ (p : Frame) (a b : Vertex),
    rimEdge (vertex p a) (vertex p b) ↔ rimEdge a b := by decide +kernel

private theorem sorted_image (p : Frame) (a b : Nat) :
    edge p (sortedEdge a b) = sortedEdge (turn p a) (turn p b) := by
  rcases le_total a b with h | h
  · simp [edge,sortedEdge,min_eq_left h,max_eq_right h]
  · simp [edge,sortedEdge,min_eq_right h,max_eq_left h,min_comm,max_comm]

theorem edge_inverse (p : Frame) {e : Edge} (h : e.1 ≤ e.2) : edge (inv p) (edge p e) = e := by
  change edge (inv p) (sortedEdge (turn p e.1) (turn p e.2)) = e
  rw [sorted_image,turn_inverse,turn_inverse]
  simp [sortedEdge,min_eq_left h,max_eq_right h]

theorem edge_injective (p : Frame) {e f : Edge} (he : e.1 ≤ e.2) (hf : f.1 ≤ f.2)
    (h : edge p e = edge p f) : e = f :=
  (edge_inverse p he).symm.trans ((congrArg (edge (inv p)) h).trans (edge_inverse p hf))

private theorem rim_image : ∀ p : Frame, rimEdges.image (edge p) = rimEdges := by decide +kernel
private theorem pool_image : ∀ p : Frame, chordPool.image (edge p) = chordPool := by decide +kernel
private theorem shell_image : ∀ p : Frame, (Finset.range 9).image (turn p) = Finset.range 9 := by
  decide +kernel
private theorem spoke_image : ∀ (p : Frame) (i : Shell), edge p (i.val,9) = (turn p i.val,9) := by
  decide +kernel

theorem chords_subset (p : Frame) {M : Finset Edge} (hm : M ⊆ chordPool) :
    M.image (edge p) ⊆ chordPool := by
  rw [← pool_image p]
  exact Finset.image_subset_image hm

theorem neighbors_subset (p : Frame) {N : Finset Nat} (hn : N ⊆ Finset.range 9) :
    N.image (turn p) ⊆ Finset.range 9 := by
  rw [← shell_image p]
  exact Finset.image_subset_image hn

theorem map_edges (p : Frame) (M : Finset Edge) {N : Finset Nat} (hn : N ⊆ Finset.range 9) :
    (edges M N).image (edge p) = edges (M.image (edge p)) (N.image (turn p)) := by
  simp only [edges,Finset.image_union,rim_image,Finset.image_image]
  congr 1
  exact Finset.image_congr (fun i hi => spoke_image p ⟨i,Finset.mem_range.mp (hn hi)⟩)

theorem adj_iff (p : Frame) {M : Finset Edge} {N : Finset Nat}
    (hm : M ⊆ chordPool) (hn : N ⊆ Finset.range 9) (a b : Vertex) :
    Adj (M.image (edge p)) (N.image (turn p)) (vertex p a) (vertex p b) ↔ Adj M N a b := by
  change sortedEdge (turn p a.val) (turn p b.val) ∈ _ ↔ _
  rw [←map_edges p M hn,←sorted_image]
  constructor
  · intro h
    obtain ⟨e,he,hh⟩ := Finset.mem_image.mp h
    have hs : (sortedEdge a.val b.val).1 ≤ (sortedEdge a.val b.val).2 :=
      le_trans (min_le_left _ _) (le_max_left _ _)
    change sortedEdge a.val b.val ∈ edges M N
    rwa [← edge_injective p (edges_bounds hm hn he).1.le hs hh]
  · exact fun h => Finset.mem_image.mpr ⟨_,h,rfl⟩

theorem incidence (p : Frame) {M : Finset Edge} {N : Finset Nat} (hm : M ⊆ chordPool)
    (hn : N ⊆ Finset.range 9) (hg : GraphIncidences M N) :
    GraphIncidences (M.image (edge p)) (N.image (turn p)) := by
  intro a b
  obtain ⟨a,rfl⟩ : ∃ w, vertex p w = a := ⟨_,vertex_right p a⟩
  obtain ⟨b,rfl⟩ : ∃ w, vertex p w = b := ⟨_,vertex_right p b⟩
  intro hab
  have hreal := hg a b ((adj_iff p hm hn _ _).mp hab)
  have he : commonNeighbors (M.image (edge p)) (N.image (turn p)) (vertex p a) (vertex p b) =
      (commonNeighbors M N a b).image (vertex p) := by
    ext w
    obtain ⟨w,rfl⟩ : ∃ z, vertex p z = w := ⟨_,vertex_right p w⟩
    constructor
    · intro h
      obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp h
      exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (adj_iff p hm hn _ _).mp ha,(adj_iff p hm hn _ _).mp hb⟩,rfl⟩
    · intro h
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
      obtain rfl := vertex_injective p he
      obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(adj_iff p hm hn _ _).mpr ha,
        (adj_iff p hm hn _ _).mpr hb⟩
  simp only [he, Finset.card_image_of_injective _ (vertex_injective p), rim p a b]
  exact hreal

private theorem turn_right : ∀ (p : Frame) (i : Shell), turn p (turn (inv p) i.val) = i.val := by
  decide +kernel

theorem shell_degree (p : Frame) {M : Finset Edge} (hm : M ⊆ chordPool) (hd : ShellDegree M) :
    ShellDegree (M.image (edge p)) := by
  intro j hj
  let i := turn (inv p) j
  have hi : i ∈ Finset.range 9 := neighbors_subset (inv p) (fun _ h => h)
    (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
  have hij : turn p i = j := turn_right p ⟨j,Finset.mem_range.mp hj⟩
  have ha (a b : Shell) :
      sortedEdge (turn p a.val) (turn p b.val) ∈ rimEdges ∪ M.image (edge p) ↔
      sortedEdge a.val b.val ∈ rimEdges ∪ M := by
    let u : Shell := ⟨turn p a.val,Finset.mem_range.mp (neighbors_subset p (fun _ h => h)
      (Finset.mem_image.mpr ⟨a.val,Finset.mem_range.mpr a.isLt,rfl⟩))⟩
    let v : Shell := ⟨turn p b.val,Finset.mem_range.mp (neighbors_subset p (fun _ h => h)
      (Finset.mem_image.mpr ⟨b.val,Finset.mem_range.mpr b.isLt,rfl⟩))⟩
    have ht := adj_iff p hm (Finset.empty_subset (Finset.range 9)) (shellVertex a) (shellVertex b)
    exact (adjacency_shell _ _ u v).symm.trans (ht.trans (adjacency_shell _ _ a b))
  have he : shellNeighbors (M.image (edge p)) j = (shellNeighbors M i).image (turn p) := by
    ext t
    constructor
    · intro ht
      obtain ⟨ht,htj,het⟩ := Finset.mem_filter.mp ht
      let k := turn (inv p) t
      have hk : k ∈ Finset.range 9 := neighbors_subset (inv p) (fun _ h => h)
        (Finset.mem_image.mpr ⟨t,ht,rfl⟩)
      have hkt : turn p k = t := turn_right p ⟨t,Finset.mem_range.mp ht⟩
      refine Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨hk,fun h => htj ?_,?_⟩,hkt⟩
      · rw [←hkt,←hij,h]
      · apply (ha ⟨i,Finset.mem_range.mp hi⟩ ⟨k,Finset.mem_range.mp hk⟩).mp
        simpa only [hkt,hij] using het
    · intro ht
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hk,hki,het⟩ := Finset.mem_filter.mp hk
      refine Finset.mem_filter.mpr ⟨neighbors_subset p (fun _ h => h)
        (Finset.mem_image.mpr ⟨k,hk,rfl⟩),?_,?_⟩
      · exact fun he => hki (turn_injective p (he.trans hij.symm))
      · rw [←hij]
        exact (ha ⟨i,Finset.mem_range.mp hi⟩ ⟨k,Finset.mem_range.mp hk⟩).mpr het
  rw [he,Finset.card_image_of_injective _ (turn_injective p)]
  exact hd i hi

theorem count (p : Frame) {M : Finset Edge} {N : Finset Nat} (hm : M ⊆ chordPool)
    (h : M.card+N.card=9) : (M.image (edge p)).card + (N.image (turn p)).card = 9 := by
  have hinj : Set.InjOn (edge p) M := fun _ he _ hf =>
    edge_injective p (chord_bounds (hm he)).1.le (chord_bounds (hm hf)).1.le
  rwa [Finset.card_image_of_injOn hinj,Finset.card_image_of_injective _ (turn_injective p)]

end Frame

end DiskCovering.N25.Lower.B15.K9.Core.NineCore
