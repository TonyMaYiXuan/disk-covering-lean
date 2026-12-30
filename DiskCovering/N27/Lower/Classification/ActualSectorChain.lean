module

public import DiskCovering.N27.Lower.Classification.SectorFaceCorrespondence
meta import DiskCovering.N27.Lower.Classification.SectorFaceCorrespondence

@[expose] public section


/-! Evaluation of the explicit original owner walk plus its two original
OI spokes. The local labels give exactly the complete closed polygon
boundary, so the selected original face table passes the F₂ finite gate. -/
namespace DiskCovering.N27.Lower.Classification.ActualSectorChain

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N27.Lower.Classification.AnnularCutFilling DiskCovering.N27.Lower.Classification.SupportRunOrder
open DiskCovering.N27.Lower.Classification.ActualSectorFilling DiskCovering.N27.Lower.Classification.SectorFaceCorrespondence
open scoped Classical BigOperators
set_option maxHeartbeats 0

def Pair (a b u v : ℕ) : Prop := (a=u ∧ b=v) ∨ (a=v ∧ b=u)
instance (a b u v : ℕ) : Decidable (Pair a b u v) := inferInstanceAs (Decidable (_ ∨ _))

def coefficient (d u v : ℕ) : ZMod 2 :=
  (if Pair 0 1 u v then 1 else 0) +
    (∑ t ∈ Finset.range d, if Pair (t+1) (t+2) u v then 1 else 0) +
    (if Pair 0 (d+1) u v then 1 else 0)

def coefficientCheck : Bool := decide (∀ d : Fin 6, 0 < d.val →
  ∀ u v : Fin (1+(d.val+1)), u < v →
    coefficient d.val u.val v.val =
      if u.val+1=v.val ∨ (u.val=0 ∧ v.val=d.val+1) then 1 else 0)

theorem coefficient_check : coefficientCheck = true := by native_decide

theorem coefficient_eq_boundary (d : ℕ) (hd0 : 0 < d) (hd5 : d ≤ 5)
    (u v : Fin (1+(d+1))) (huv : u < v) :
    coefficient d u.val v.val =
      if u.val+1=v.val ∨ (u.val=0 ∧ v.val=d+1) then 1 else 0 :=
  (of_decide_eq_true coefficient_check) ⟨d,by omega⟩ hd0 u v huv

noncomputable section

theorem walkChain_append {n : ℕ} {c : Fin n → Point} {x y z : Fin n}
    (p : (siteGraph c).Walk x y) (q : (siteGraph c).Walk y z) :
    walkChain (p.append q) = walkChain p + walkChain q := by
  induction p with
  | nil => simp only [SimpleGraph.Walk.nil_append,walkChain_nil,zero_add]
  | cons h p ih =>
    change atom (edgeOfAdjacent h) + walkChain (p.append q) =
      (atom (edgeOfAdjacent h) + walkChain p) + walkChain q
    rw [ih,add_assoc]

variable {R : ℝ} (C : ActualCompetitor R)

theorem atom_on_labels {n : ℕ} (φ : Fin n → Fin C.siteCount) (hφ : Function.Injective φ)
    (a b u v : Fin n)
    (hab : VoronoiAdjacent C.centers (φ a) (φ b))
    (huv : VoronoiAdjacent C.centers (φ u) (φ v)) :
    atom (edgeOfAdjacent hab) (edgeOfAdjacent huv) =
      if Pair a.val b.val u.val v.val then 1 else 0 := by
  have hh : edgeOfAdjacent huv = edgeOfAdjacent hab ↔ Pair a.val b.val u.val v.val := by
    constructor
    · intro he
      have hp : ({φ a,φ b} : Finset _) = {φ u,φ v} := (congrArg Subtype.val he).symm
      have ha : a=u ∨ a=v := by
        have hm : φ a ∈ ({φ u,φ v} : Finset _) := by rw [←hp]; simp
        simpa only [Finset.mem_insert,Finset.mem_singleton,hφ.eq_iff] using hm
      have hb : b=u ∨ b=v := by
        have hm : φ b ∈ ({φ u,φ v} : Finset _) := by rw [←hp]; simp
        simpa only [Finset.mem_insert,Finset.mem_singleton,hφ.eq_iff] using hm
      have hne : a ≠ b := fun he => hab.1 (congrArg φ he)
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact False.elim (hne (ha.trans hb.symm))
      · exact Or.inl ⟨congrArg Fin.val ha,congrArg Fin.val hb⟩
      · exact Or.inr ⟨congrArg Fin.val ha,congrArg Fin.val hb⟩
      · exact False.elim (hne (ha.trans hb.symm))
    · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
      · have ha' : a=u := Fin.ext ha
        have hb' : b=v := Fin.ext hb
        apply Subtype.ext
        simp only [edgeOfAdjacent,ha',hb']
      · have ha' : a=v := Fin.ext ha
        have hb' : b=u := Fin.ext hb
        apply Subtype.ext
        simp only [edgeOfAdjacent,ha',hb',Finset.pair_comm]
  simp only [atom,hh]

theorem owner_walk_chain (s : Fin C.ownerCycle.count) (d : ℕ) (e : Edge C.centers) :
    walkChain (ownerWalk C s d) e =
      ∑ t ∈ Finset.range d, atom (edgeOfAdjacent (owner_step C s t)) e := by
  induction d with
  | zero => simp only [ownerWalk,walkChain_nil,Pi.zero_apply,Finset.range_zero,Finset.sum_empty]
  | succ d ih =>
    change walkChain ((ownerWalk C s d).append (.cons (owner_step C s d) .nil)) e = _
    rw [walkChain_append]
    simp only [Pi.add_apply,walkChain_cons,walkChain_nil,add_zero,
      Finset.sum_range_succ,ih]

variable (D : Data C.centers C.block) (L : ActualSupportLift C D) (j : Fin D.size)

theorem chain_local_coefficient (e : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Edge (N C D L j))
    (hadj : VoronoiAdjacent C.centers (label C D L j e.1) (label C D L j e.2)) :
    chain C D L j (edgeOfAdjacent hadj) =
      coefficient (width C D L j) e.1.val e.2.val := by
  let d := width C D L j
  let z : Fin (N C D L j) := (0 : Fin 1).castAdd (d+1)
  let first : Fin (N C D L j) := Fin.natAdd 1 (⟨0,by omega⟩ : Fin (d+1))
  let last : Fin (N C D L j) := Fin.natAdd 1 (⟨d,by omega⟩ : Fin (d+1))
  have hz : label C D L j z = D.vertex j := DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_shell C D L j 0
  have hfirst_val : label C D L j first = ownerPoint C (start C D L j) 0 :=
    DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_owner C D L j ⟨0,by omega⟩
  have hlast_val : label C D L j last = ownerPoint C (start C D L j) (width C D L j) :=
    DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_owner C D L j ⟨width C D L j,by omega⟩
  have hfirst : VoronoiAdjacent C.centers (label C D L j z) (label C D L j first) := by
    rw [hz,hfirst_val]
    exact left_adjacent C D L j
  have hlast : VoronoiAdjacent C.centers (label C D L j z) (label C D L j last) := by
    rw [hz,hlast_val]
    exact right_adjacent C D L j
  have hfirstEval := atom_on_labels C (label C D L j)
    (DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_injective C D L j) z first e.1 e.2 hfirst hadj
  have hlastEval := atom_on_labels C (label C D L j)
    (DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_injective C D L j) z last e.1 e.2 hlast hadj
  have hwalk : walkChain (walk C D L j) (edgeOfAdjacent hadj) =
      ∑ t ∈ Finset.range d, if Pair (t+1) (t+2) e.1.val e.2.val then (1 : ZMod 2) else 0 := by
    rw [walk,owner_walk_chain]
    apply Finset.sum_congr rfl
    intro t ht
    have ht' := Finset.mem_range.mp ht
    let a : Fin (N C D L j) := Fin.natAdd 1 (⟨t,by omega⟩ : Fin (d+1))
    let b : Fin (N C D L j) := Fin.natAdd 1 (⟨t+1,by omega⟩ : Fin (d+1))
    have hab : VoronoiAdjacent C.centers (label C D L j a) (label C D L j b) := by
      simpa only [a,b,DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_owner] using owner_step C (start C D L j) t
    have hh := atom_on_labels C (label C D L j) (DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_injective C D L j)
      a b e.1 e.2 hab hadj
    simpa only [a,b,DiskCovering.N27.Lower.Classification.ActualSectorLabels.site_owner,Fin.val_natAdd,
      show 1+t=t+1 by omega,show 1+(t+1)=t+2 by omega] using hh
  have hzval : z.val = 0 := by simp [z]
  have hF : atom (edgeOfAdjacent (left_adjacent C D L j)) (edgeOfAdjacent hadj) =
      if Pair 0 1 e.1.val e.2.val then (1 : ZMod 2) else 0 := by
    have heF : edgeOfAdjacent (left_adjacent C D L j) = edgeOfAdjacent hfirst :=
      Subtype.ext (by simp only [edgeOfAdjacent,hz,hfirst_val])
    have hfval : first.val = 1 := by simp [first]
    rw [heF,hfirstEval]
    simp only [hzval,hfval]
  have hL : atom (edgeOfAdjacent (right_adjacent C D L j)) (edgeOfAdjacent hadj) =
      if Pair 0 (d+1) e.1.val e.2.val then (1 : ZMod 2) else 0 := by
    have heL : edgeOfAdjacent (right_adjacent C D L j) = edgeOfAdjacent hlast :=
      Subtype.ext (by simp only [edgeOfAdjacent,hz,hlast_val])
    have hlval : last.val = d+1 := by simp [last]; omega
    rw [heL,hlastEval]
    simp only [hzval,hlval]
  change ((0 + atom (edgeOfAdjacent (left_adjacent C D L j)) (edgeOfAdjacent hadj)) +
    walkChain (walk C D L j) (edgeOfAdjacent hadj)) +
      atom (edgeOfAdjacent (right_adjacent C D L j)) (edgeOfAdjacent hadj) = _
  rw [zero_add,hF,hwalk,hL]
  rfl

theorem chain_boundary_value
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (hw : 0 < width C D L j) (e : DiskCovering.N27.Lower.Classification.OuterFanGrammar.Edge (N C D L j)) (he : e.1 < e.2)
    (hadj : VoronoiAdjacent C.centers (label C D L j e.1) (label C D L j e.2)) :
    chain C D L j (edgeOfAdjacent hadj) =
      if e ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.boundary (N C D L j) then 1 else 0 := by
  have hb := DiskCovering.N27.Lower.Classification.ActualSectorLabels.count_bounds C D L j hp hw
  have hd : width C D L j ≤ 5 := by
    have hb' := hb.2
    change 1+(width C D L j+1) ≤ 7 at hb'
    omega
  rw [chain_local_coefficient C D L j e hadj,
    coefficient_eq_boundary (width C D L j) hw hd e.1 e.2 he]
  have hside : e ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.boundary (N C D L j) ↔
      e.1.val+1=e.2.val ∨ (e.1.val=0 ∧ e.2.val=width C D L j+1) := by
    simp only [DiskCovering.N27.Lower.Classification.OuterFanGrammar.boundary,Finset.mem_filter,Finset.mem_univ,true_and,he]
    have hN : N C D L j = 1 + (width C D L j + 1) := rfl
    omega
  simp only [hside]

theorem mod_two_of_cast (k : ℕ) (hk : k ≤ 2) (b : Bool)
    (he : (k : ZMod 2) = if b then 1 else 0) :
    k % 2 = if b then 1 else 0 := by
  interval_cases k <;> cases b <;> revert he <;> decide

theorem selected_fills
    (hp : DiskCovering.N27.Lower.Classification.SupportPatternBounds.Parent C.owners.card D.size)
    (ha : C.outsideBlock.card = 0) (hdeep : deepSites C.centers ⊆ C.block)
    (hw : 0 < width C D L j) : DiskCovering.N27.Lower.Classification.OuterFanGrammar.fills (selected C D L j) = true := by
  refine (Finset.checkAll_eq_true _ _).mpr (fun e he => decide_eq_true ?_)
  have horder : e.1 < e.2 := (Finset.mem_filter.mp he).2
  by_cases hG : e ∈ graph C D L j
  · have hadj := graph_edge_real C D L j e hG
    have hc := (selected_boundary_coefficient C D L j hp ha hdeep e horder hadj).trans
      (chain_boundary_value C D L j hp hw e horder hadj)
    have hle : DiskCovering.N27.Lower.Classification.OuterFanGrammar.count (selected C D L j) e ≤ 2 := by
      have hs : (selected C D L j).filter (fun t => e ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.triangleEdges t) ⊆
          (triangles C D L j).filter (fun t => e ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.triangleEdges t) := by
        intro t ht
        exact Finset.mem_filter.mpr ⟨selected_subset C D L j (Finset.mem_filter.mp ht).1,
          (Finset.mem_filter.mp ht).2⟩
      exact (Finset.card_le_card hs).trans (triangle_pair_bound C D L j e he)
    have hh := mod_two_of_cast (DiskCovering.N27.Lower.Classification.OuterFanGrammar.count (selected C D L j) e) hle
      (decide (e ∈ DiskCovering.N27.Lower.Classification.OuterFanGrammar.boundary (N C D L j))) (by simpa using hc)
    simpa using hh
  · have hn : e ∉ DiskCovering.N27.Lower.Classification.OuterFanGrammar.boundary (N C D L j) :=
      fun hh => hG (DiskCovering.N27.Lower.Classification.ActualSectorLabels.boundary_subset_actualGraph C D L j hh)
    have hz : DiskCovering.N27.Lower.Classification.OuterFanGrammar.count (selected C D L j) e = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hT := selected_subset C D L j (Finset.mem_filter.mp ht).1
      exact hG (((Finset.mem_filter.mp hT).2).2.2 (Finset.mem_filter.mp ht).2)
    simp only [hz,hn,ite_false,Nat.zero_mod]


end
end DiskCovering.N27.Lower.Classification.ActualSectorChain
