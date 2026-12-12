module

public import DiskCovering.N29.Lower.Residual.TopologyData
public import DiskCovering.N29.Lower.Residual.Orbit00Geometry
meta import DiskCovering.N29.Lower.Residual.TopologyData
meta import DiskCovering.N29.Lower.Residual.Orbit00Geometry

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver
open DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Classification
open scoped BigOperators Classical

def physicalNode (m : Mark) := (nodeIDs.get m).get
def physicalRod (m : Mark) := (rodIDs.get m).get
def handIndex (m : Mark) (i : Anchor) : Anchor :=
  if reversed.get m then offset.get m - i else offset.get m + i

/-- The reflection maps a vertex using i↦c-i and moves its *following*
edge to the edge ending at c-i. The finite identities check all 151 rods. -/
theorem transport_rods : ∀ m e,
    (physicalNode m (edgeOfFaces (table (representative m)) e).1,
     physicalNode m (edgeOfFaces (table (representative m)) e).2) =
    edgeOfFaces (table m) (physicalRod m e) := by native_decide

theorem transport_hands : ∀ m i,physicalNode m (anchor i) = anchor (handIndex m i) := by native_decide

theorem hand_edges : ∀ m i, if reversed.get m then
    next (handIndex m (next i)) = handIndex m i else handIndex m (next i) = next (handIndex m i) := by
  native_decide

theorem hand_bijective (m : Mark) : Function.Bijective (handIndex m) := by
  have h : ∀ k : Mark, (∀ i j,handIndex k i=handIndex k j → i=j) ∧
      (∀ j,∃ i,handIndex k i=j) := by native_decide
  exact h m

/-- Neither a source rod nor a physical vertex is identified by reversing
the order. In particular distinct centers and witness slots are preserved. -/
theorem transport_bijective (m : Mark) : Function.Bijective (physicalNode m) ∧
    Function.Bijective (physicalRod m) := by
  have h : ∀ k : Mark, ((∀ i j,physicalNode k i=physicalNode k j → i=j) ∧ (∀ j,∃ i,physicalNode k i=j)) ∧
    ((∀ i j,physicalRod k i=physicalRod k j → i=j) ∧ (∀ j,∃ i,physicalRod k i=j)) := by native_decide
  exact h m

/-- The original finite choice is an unordered multiset of two shells.
These checks include both placements on a single shell. -/
theorem marking_domain : ∀ a b : Fin 9, a ≤ b → ∃ m, markedPairs.get m = (a,b) := by native_decide
theorem marking_injective : Function.Injective markedPairs.get := by
  have h : ∀ i j,markedPairs.get i=markedPairs.get j → i=j := by native_decide
  exact fun _ _ => h _ _

def baseline (s : Fin 9) : Nat := if s.val%3=0 then 1 else 2
def assigned (m : Mark) (s : Fin 9) : Nat := baseline s +
  (if (markedPairs.get m).1=s then 1 else 0) + (if (markedPairs.get m).2=s then 1 else 0)

theorem owner_face_counts : ∀ m s,
  ((table m).toArray.toList.countP fun f =>
    decide (f.1.val=s.val ∧ 12 ≤ f.2.1.val ∧ f.2.1.val < f.2.2.val)) = assigned m s := by
  native_decide

/-- Two integer surplus units force a genuinely indexed marking even
before a physical slot is named. No pair or multiplicities are guessed. -/
theorem exists_mark_of_two {m : Fin 9 → ℕ} (hbase : ∀ j,baseline j ≤ m j)
    (htotal : ∑ j,m j = 17) : ∃ k,∀ j,m j = assigned k j := by
  classical
  let d (j : Fin 9) := m j-baseline j
  have h₀ : (∑ j : Fin 9,baseline j) = 15 := by decide +kernel
  have he (j) : m j = baseline j+d j := by dsimp [d]; have := hbase j; omega
  have h₂ : (∑ j,d j) = 2 := by
    have hh : (∑ j, m j) = (∑ j, (baseline j + d j)) := Finset.sum_congr rfl (fun j _ => he j)
    rw [Finset.sum_add_distrib,h₀,htotal] at hh
    omega
  have pos : ∃ a,0<d a := by
    by_contra! hn
    have hz j : d j=0 := by have := hn j; omega
    simp [hz] at h₂
  obtain ⟨a,ha⟩ := pos
  let d' j := d j - (if j=a then 1 else 0)
  have hs j : d j = (if j=a then 1 else 0) + d' j := by
    by_cases hj : j=a
    · subst j; simp [d']; omega
    · simp [d',hj]
  have hh : ∑ j,d j = ∑ j,((if j=a then 1 else 0) + d' j) :=
    Finset.sum_congr rfl (fun j _ => hs j)
  rw [Finset.sum_add_distrib] at hh
  have hone : (∑ j : Fin 9, if j=a then (1 : ℕ) else 0) = 1 := by simp
  rw [hone,h₂] at hh
  have h₁ : ∑ j,d' j = 1 := by omega
  have hb : ∃ b,0<d' b := by
    by_contra! hn
    have hz j : d' j = 0 := by have := hn j; omega
    simp [hz] at h₁
  obtain ⟨b,hb⟩ := hb
  have honly j : d' j = if j=b then 1 else 0 := by
    have hpart := Finset.sum_erase_add (Finset.univ : Finset (Fin 9)) d' (Finset.mem_univ b)
    rw [h₁] at hpart
    by_cases hj : j=b
    · subst j; simp; omega
    · have hm : j ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩
      have hjl := Finset.single_le_sum (f := d') (fun k _ => Nat.zero_le (d' k)) hm
      simp [hj]; omega
  obtain ⟨k,hk⟩ := marking_domain (min a b) (max a b) (min_le_max)
  refine ⟨k,fun j => ?_⟩
  rw [he j,hs,honly]
  unfold assigned
  rw [hk]
  rcases le_total a b with hab | hba
  · simp [min_eq_left hab,max_eq_right hab,eq_comm,Nat.add_assoc]
  · simp [min_eq_right hba,max_eq_left hba,eq_comm,Nat.add_assoc,Nat.add_comm]

end DiskCovering.N29.Lower.Residual.Receiver
