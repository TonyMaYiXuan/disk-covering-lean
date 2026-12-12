module

public import DiskCovering.N29.Lower.Residual.Bridge.Windows
meta import DiskCovering.N29.Lower.Residual.Bridge.Windows

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped Classical
noncomputable section

abbrev Slot := Fin 17
def capSpan (wide : Bool) : ℕ := if wide then 6 else 5
def compatible (wide : Bool) (i j : Slot) :=
  steps i j≤capSpan wide ∨ steps j i≤capSpan wide
instance (w : Bool) (i j : Slot) : Decidable (compatible w i j) := by unfold compatible; infer_instance

def nearbySlot (w : Bool) (a j : Slot) : Fin (capSpan w+1) :=
  let u := steps a j
  let k := capSpan w
  ⟨(if u≤k then u else u-(16-k))%(k+1),Nat.mod_lt _ (by omega)⟩
private theorem paired : ∀ w a i j,compatible w a i → compatible w a j → compatible w i j →
    nearbySlot w a i=nearbySlot w a j → i=j := by native_decide

private theorem expose : ∀ w i j,¬ compatible w i j →
    ∃ a b : Slot,(i=a ∨ i+1=a) ∧ (j=b ∨ j+1=b) ∧
      (if w then 8≤steps a b ∧ steps a b≤9 else 7≤steps a b ∧ steps a b≤10) := by native_decide

private theorem cardinal (s : Finset Slot) (w : Bool) (H : ∀ i∈s,∀ j∈s,compatible w i j) :
    s.card≤capSpan w+1 := by
  by_cases ex : s.Nonempty
  · obtain ⟨a,ha⟩ := ex
    have inj : Set.InjOn (nearbySlot w a) s := fun i hi j hj eq => paired _ _ _ _ (H _ ha _ hi) (H _ ha _ hj) (H _ hi _ hj) eq
    calc
      _ = (s.image (nearbySlot w a)).card := (Finset.card_image_iff.mpr inj).symm
      _ ≤ Fintype.card (Fin (capSpan w+1)) := Finset.card_le_univ _
      _ = _ := Fintype.card_fin _
  · simp [Finset.not_nonempty_iff_eq_empty.mp ex]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def ownerAt (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (i : Slot) :=
  D.owner (finCongr hb.symm i)

def ownerSlots (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (x : Fin n) :=
  Finset.univ.filter (fun i : Slot => ownerAt D hb i∈neighbors D.labels.1 x)

private theorem two_handoffs (hb : (positiveOwners d).card=17) {x : Fin n} {i a : Slot}
    (h : i∈ownerSlots D hb x) (offset : i=a ∨ i+1=a) : reaches D x (finCongr hb.symm a) := by
  have N := (Finset.mem_filter.mp h).2
  rcases offset with rfl | rfl
  · exact Or.inl N
  · refine Or.inr ⟨finCongr hb.symm i,?_,N⟩
    apply Fin.ext
    change (i.val+1)%(positiveOwners d).card=(i+1).val
    rw [hb]
    rfl

theorem compatible_owners (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) (w : Bool) {x y : Fin n}
    (edge : if w then y∈neighbors D.labels.1 x else x=y)
    {i j : Slot} (hi : i∈ownerSlots D hb x) (hj : j∈ownerSlots D hb y) : compatible w i j := by
  by_contra miss
  obtain ⟨a,b,oa,ob,span⟩ := expose w i j miss
  apply forbidden_span D hc hu hb w edge (two_handoffs hb hi oa) (two_handoffs hb hj ob)
  have cast_step {m : ℕ} (e : 17=m) : steps (finCongr e a) (finCongr e b)=steps a b := by subst m; rfl
  rwa [cast_step]

theorem original_image (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (x : Fin n) :
    (ownerSlots D hb x).image (ownerAt D hb)=(positiveOwners d).filter (fun j => j∈neighbors D.labels.1 x) := by
  ext j
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨D.listed.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (Finset.mem_filter.mp hi).2⟩
  · intro h
    obtain ⟨jo,near⟩ := Finset.mem_filter.mp h
    rw [←D.listed.2.1] at jo
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp jo
    let i := (finCongr hb.symm).symm k
    have actual : ownerAt D hb i=j := (congrArg D.owner ((finCongr hb.symm).apply_symm_apply k)).trans eq
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,actual.symm ▸ near⟩,actual⟩

private def signedStep (a i : Slot) : ℤ :=
  if steps a i≤5 then (steps a i : ℤ) else (steps a i : ℤ)-17

private theorem short_cluster : ∀ a i j : Slot,compatible false a i → compatible false a j →
    compatible false i j → signedStep a i≤signedStep a j → steps i j≤5 := by native_decide

/-- All true owner neighbors of a single site lie on one directed
six-slot interval of the original owner cycle. -/
theorem six_consecutive (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) (x : Fin n) :
    ∃ a : Slot,∀ j∈ownerSlots D hb x,steps a j≤5 := by
  let s := ownerSlots D hb x
  by_cases hit : s.Nonempty
  · obtain ⟨p,hp⟩ := hit
    obtain ⟨a,ha,least⟩ := s.exists_min_image (signedStep p) ⟨p,hp⟩
    have ok (i) (hi : i∈s) (j) (hj : j∈s) :=
      compatible_owners D hb hc hu false (x:=x) (y:=x) rfl hi hj
    exact ⟨a,fun j hj => short_cluster p a j (ok p hp a ha) (ok p hp j hj) (ok a ha j hj) (least j hj)⟩
  · exact ⟨0,fun j hj => False.elim (hit ⟨j,hj⟩)⟩

/-- Whole B17 domain: at most six true owner neighbors of any one site. -/
theorem six_owner_neighbors (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) (x : Fin n) :
    ((positiveOwners d).filter (fun j => j∈neighbors D.labels.1 x)).card≤6 := by
  rw [←original_image D hb x]
  exact Finset.card_image_le.trans (cardinal (ownerSlots D hb x) false (fun _ hi _ hj =>
    compatible_owners D hb hc hu false (x:=x) (y:=x) rfl hi hj))

/-- Whole B17 domain: at most seven distinct real owner neighbors of
two adjacent physical sites taken together. -/
theorem seven_joint_neighbors (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) {x y : Fin n} (adj : y∈neighbors D.labels.1 x) :
    ((positiveOwners d).filter (fun j => j∈neighbors D.labels.1 x ∨ j∈neighbors D.labels.1 y)).card≤7 := by
  let X := ownerSlots D hb x
  let Y := ownerSlots D hb y
  have stronger {i j : Slot} (h : compatible false i j) : compatible true i j := by
    rcases h with h|h
    · exact Or.inl (h.trans (by decide))
    · exact Or.inr (h.trans (by decide))
  have ok (i) (hi : i∈X∪Y) (j) (hj : j∈X∪Y) : compatible true i j := by
    rcases Finset.mem_union.mp hi with ix|iy <;> rcases Finset.mem_union.mp hj with jx|jy
    · exact stronger (compatible_owners D hb hc hu false (x:=x) (y:=x) rfl ix jx)
    · exact compatible_owners D hb hc hu true adj ix jy
    · exact compatible_owners D hb hc hu true (neighbor_symm adj) iy jx
    · exact stronger (compatible_owners D hb hc hu false (x:=y) (y:=y) rfl iy jy)
  have eq : (X∪Y).image (ownerAt D hb)=(positiveOwners d).filter
      (fun j => j∈neighbors D.labels.1 x ∨ j∈neighbors D.labels.1 y) := by
    change (ownerSlots D hb x ∪ ownerSlots D hb y).image _=_
    rw [Finset.image_union,original_image,original_image]; ext j; simp only [Finset.mem_filter,Finset.mem_union]; tauto
  rw [←eq]
  exact Finset.card_image_le.trans (cardinal _ true ok)

/-- The sole outside nonowner of a B17 eleven-site block has original
degree at most seven, before any owner-chord or ear test. -/
theorem leaf_degree_seven (A : Autonomous d mark r D.labels Q)
    (hb : (positiveOwners d).card=17) (hc : covers n d r) (hu : r≤(Root.cap:ℝ))
    {x : Fin n} (alone : rest (positiveOwners d) Q={x}) : (neighbors D.labels.1 x).card≤7 := by
  let N := neighbors D.labels.1 x
  let S := (positiveOwners d).filter (fun j => j∈N)
  let B := Q.filter (fun j => j∈N)
  have six : S.card≤6 := six_owner_neighbors D hb hc hu x
  have one : B.card≤1 := unique_attachment A (alone.symm ▸ Finset.mem_singleton_self x)
  have all : N⊆B∪S := by
    intro j hj
    rcases site_cases x alone j with jq|jo|rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨jq,hj⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨jo,hj⟩)
    · exact (not_self _ _ hj).elim
  have c := (Finset.card_le_card all).trans (Finset.card_union_le _ _)
  change N.card≤7; omega

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf
