module

public import DiskCovering.N29.Lower.Residual.SpokeCore
meta import DiskCovering.N29.Lower.Residual.SpokeCore

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped BigOperators Classical
noncomputable section

private theorem five_ne : ∀ i : Fin 5,i≠i+1 ∧ i-1≠i+1 ∧ (i-1)+1=i := by decide

/-- A five-cycle already present in an interior vertex link is its entire
link. The connectedness and degree two are supplied by the normalized
realization on the same physical edge and face labels. -/
theorem degree_at_most_five {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {x : Fin n} (inner : x∉positiveOwners d)
    (v : Fin 5 ↪ Fin n) (faces : ∀ j,({x,v j,v (j+1)}:Finset (Fin n))∈D.labels.1) :
    shellDegree D.labels x≤5 := by
  obtain ⟨_,_,_,e,C,ha,small,hF,_⟩ := D.incidences.recurs 1 zero_lt_one
  have hi : x∉unitBoundaryCells e := by rwa [ha.boundary_labels]
  have incident (j : Fin 5) : VoronoiAdjacent e x (v j) := by
    have hf := faces j
    rw [←hF] at hf
    obtain ⟨sz,p,hp⟩ := (mem_voronoiFaces_iff e _).mp hf
    have hne : x≠v j := by
      intro eq
      rw [eq,Finset.insert_idem] at sz
      simp [v.injective.ne (five_ne j).1] at sz
    exact ⟨hne,p,hp _ (by simp),hp _ (by simp)⟩
  let V : Fin 5→Neighbor e x := fun i => ⟨v i,incident i⟩
  let G := activeLink e x
  have VI : Function.Injective V := fun i j h => v.injective (congrArg Subtype.val h)
  have step (i : Fin 5) : G.Adj (V i) (V (i+1)) := by
    apply (activeLink_adj_iff _ _).mpr
    have hf := faces i
    rw [←hF] at hf
    exact ⟨VI.ne (five_ne i).1,⟨_,hf⟩,by simp,by simp [V],by simp [V]⟩
  let covered := Finset.univ.image V
  have closed {u w : Neighbor e x} (hu : u∈covered) (adj : G.Adj u w) : w∈covered := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    have pair : ({V (i-1),V (i+1)}:Finset (Neighbor e x))=G.neighborFinset (V i) := by
      apply Finset.eq_of_subset_of_card_le
      · apply Finset.insert_subset_iff.mpr
        refine ⟨(G.mem_neighborFinset (V i) (V (i-1))).mpr ?_,Finset.singleton_subset_iff.mpr
          ((G.mem_neighborFinset (V i) (V (i+1))).mpr (step i))⟩
        simpa only [(five_ne i).2.2] using (step (i-1)).symm
      · rw [G.card_neighborFinset_eq_degree,activeLink_degree_two ha.normalized hi (V i)]
        simp [VI.ne (five_ne i).2.1]
    have mem : w∈({V (i-1),V (i+1)}:Finset (Neighbor e x)) := pair.symm ▸ (G.mem_neighborFinset (V i) w).mpr adj
    rcases Finset.mem_insert.mp mem with left | right
    · exact Finset.mem_image.mpr ⟨i-1,Finset.mem_univ _,left.symm⟩
    · exact Finset.mem_image.mpr ⟨i+1,Finset.mem_univ _,(Finset.mem_singleton.mp right).symm⟩
  have allV (b : Neighbor e x) : b∈covered := by
    have reach := (activeLink_connected ha.normalized hi).preconnected (V 0) b
    rw [SimpleGraph.reachable_iff_reflTransGen] at reach
    induction reach with
    | refl => exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
    | tail _ h ih => exact closed ih h
  have sub : Finset.univ.filter (fun i : Fin n => i≠x ∧ ({x,i}:Finset (Fin n))∈diskEdges D.labels.1) ⊆
      Finset.univ.image v := by
    intro j hj
    have E := (Finset.mem_filter.mp hj).2.2
    rw [←hF,normalized_edges C ha.normalized small] at E
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp (allV ⟨j,(pair_mem_voronoiEdges_iff e x j).mp E⟩)
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,congrArg Subtype.val eq⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ v.injective] at count
  simpa [shellDegree] using count

def fiveRing (j : Fin 9) (t : I) : Fin 5→Site :=
  ![shell (j-1),deep (j.val/3),shell (j+1),ownerSlot (next t),ownerSlot t]
private theorem fi : ∀ j t,Function.Injective (fiveRing j t) := by
  change ∀ j t (a b : Fin 5),fiveRing j t a=fiveRing j t b → a=b
  native_decide

def triple (j : Fin 9) (o : Site) := ({shell j,shell (j+1),o} : Finset Site)
private theorem wheel_faces : ∀ j t,j.val%3≠0 → ∀ k : Fin 5,
    ({shell j,fiveRing j t k,fiveRing j t (k+1)} : Finset Site)∈fixedCore ∨
    ({shell j,fiveRing j t k,fiveRing j t (k+1)} : Finset Site)=triple (j-1) (ownerSlot t) ∨
    ({shell j,fiveRing j t k,fiveRing j t (k+1)} : Finset Site)=triple j (ownerSlot (next t)) ∨
    ({shell j,fiveRing j t k,fiveRing j t (k+1)} : Finset Site)=side (shell j) t := by native_decide

private theorem pred_at : ∀ j : Fin 9,j.val%3≠0 → (j-1).succ=j.castSucc := by decide
private theorem pred_next : ∀ j : Fin 9,(j-1)+1=j := by decide
private theorem no_inner_owner : ∀ j : Fin 9,∀ t : I,shell j≠ownerSlot t := by decide
private theorem outer_next (k : ℕ) : outer (k+1)=ownerSlot (next ⟨k%17,Nat.mod_lt _ (by decide)⟩) := by
  apply Fin.ext
  simp [outer,ownerSlot,next,Fin.add_def,Nat.mod_add_mod]

theorem face_pair {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (l : Site ≃ Fin n) (a b : Site) (ne : a≠b) (f : Finset Site) (F : f.image l∈D.labels.1)
      (ha : a∈f) (hb : b∈f) : ({l a,l b}:Finset (Fin n))∈diskEdges D.labels.1 := by
    refine Finset.mem_biUnion.mpr ⟨_,F,Finset.mem_powersetCard.mpr ⟨?_,by simp [l.injective.ne ne]⟩⟩
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using
      And.intro (Finset.mem_image.mpr ⟨a,ha,rfl⟩ : l a∈f.image l) (Finset.mem_image.mpr ⟨b,hb,rfl⟩ : l b∈f.image l)

theorem central_faces_of_raw_support {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (l : Site ≃ Fin n)
    (deepEdges : ∀ edge∈deepLinks,edge.image l∈diskEdges D.labels.1)
    (s : Fin 9→Site) (outside : ∀ j,(triple j (s j)).image l∈D.labels.1)
    (f : Finset Site) (hf : f∈fixedCore) : f.image l∈D.labels.1 := by
    have link (edge : Finset Site) (he : edge∈deepLinks∪shellLinks) : edge.image l∈diskEdges D.labels.1 := by
      rcases Finset.mem_union.mp he with de | sh
      · exact deepEdges _ de
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp sh
        simpa only [Finset.image_insert,Finset.image_singleton] using
          face_pair D l _ _ (shell_distinct j) _ (outside j) (by simp [triple]) (by simp [triple])
    obtain ⟨a,b,c,hf,ab,bc,ca⟩ := from_links (⟨f,hf⟩ : ↥fixedCore)
    change f = {a,b,c} at hf
    rw [hf]
    have A := link _ ab
    have B := link _ bc
    have C := link _ ca
    simp only [Finset.image_insert,Finset.image_singleton] at A B C ⊢
    exact clique_face D A B C

/-- Once the actual supporters have been given in positive cyclic order,
their angular spacings need no multiplicity quota. A one-side ordinary
fan would close a five-cycle in the true shell-site link. -/
theorem physical_of_ordered_support {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (l : Site ≃ Fin n) (rim : D.labels.2=mappedRim l)
    (noOOO : ∀ f∈D.labels.1,¬ f⊆positiveOwners d)
    (deepEdges : ∀ edge∈deepLinks,edge.image l∈diskEdges D.labels.1)
    (c : Fin 10→ℕ) (start : c 0=0) (finish : c 9=17)
    (ordered : ∀ j : Fin 9,c j.castSucc<c j.succ)
    (outside : ∀ j : Fin 9,(triple j (outer (c j.succ))).image l∈D.labels.1)
    (six : ∀ j : Fin 9,j.val%3≠0 → 6≤shellDegree D.labels (l (shell j))) :
    Nonempty (PhysicalCollar D.labels l.toEmbedding) := by
  have owners := owner_labels D l rim
  have coreF := central_faces_of_raw_support D l deepEdges (fun j => outer (c j.succ)) outside
  apply physical_of_support_cuts D l rim noOOO deepEdges c start finish _ outside
  intro j
  have pos := ordered j
  by_cases port : j.val%3=0
  · simp [baseline,port]; omega
  by_contra! lt
  have gap : c j.succ=c j.castSucc+1 := by simp [baseline,port] at lt; omega
  let t : I := ⟨c j.castSucc%17,Nat.mod_lt _ (by decide)⟩
  have L : (triple (j-1) (ownerSlot t)).image l∈D.labels.1 := by
    simpa only [pred_at j port,outer,t] using outside (j-1)
  have R : (triple j (ownerSlot (next t))).image l∈D.labels.1 := by
    simpa only [gap,outer_next,t] using outside j
  have OL := face_pair D l _ _ (no_inner_owner j t) _ L
    (by simp [triple]) (by simp [triple])
  have OR := face_pair D l _ _ (no_inner_owner j (next t)).symm _ R
    (by simp [triple]) (by simp [triple])
  have rimE : (rimEdge t).image l∈rimEdges D.labels.2 := by
    rw [rim,rim_id]; exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩
  have nO : (positiveOwners d).card=17 := by
    have oi : Function.Injective (fun i : I => l (ownerSlot i)) := by
      intro u v eq
      apply Fin.ext; have H := congrArg Fin.val (l.injective eq)
      change 12+u.val=12+v.val at H; omega
    rw [←owners,Finset.card_image_of_injective _ oi]
    simp
  have OO := (D.incidences.recurs.filled_labels (by omega : 2≤(positiveOwners d).card)).rim_subset rimE
  simp only [rimEdge,Finset.image_insert,Finset.image_singleton] at OO
  have middle : (side (shell j) t).image l∈D.labels.1 := by
    simpa [side,rimEdge] using clique_face D OL OO OR
  have inner : l (shell j)∉positiveOwners d := by
    rw [←owners]
    intro mem
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp mem
    exact no_inner_owner j i (l.injective hi.symm)
  let v : Fin 5 ↪ Fin n := ⟨fun k => l (fiveRing j t k),l.injective.comp (fi j t)⟩
  have valids (k : Fin 5) : ({l (shell j),v k,v (k+1)} : Finset (Fin n))∈D.labels.1 := by
    have hx : ({shell j,fiveRing j t k,fiveRing j t (k+1)}:Finset Site).image l∈D.labels.1 := by
      rcases wheel_faces j t port k with f | h | h | h
      · exact coreF _ f
      · rwa [h]
      · rwa [h]
      · rwa [h]
    simpa [v] using hx
  have := degree_at_most_five D inner v valids
  have := six j port
  omega

end
end DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
