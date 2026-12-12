module

public import DiskCovering.N23.Lower.Classification.AllShortPatchFullCharge
public import DiskCovering.N23.Lower.Classification.RepeatedRimTurn
public import DiskCovering.N23.Lower.Classification.R1SixChargeRepeatedNP

@[expose] public section

/-! In the actual seven-charge R1 parent, the unique repeated owner
must touch its unique long patch. Every other patch is genuinely short,
so its signed root turn is replaced by its two original rim turns.
If both repeated charge occurrences avoid the long patch, their actual
adjacent rim turns merge at the same physical owner. Exactly four E
lines and the long patch's two unchanged half-J lines remain. The old
fixed prices give a strict contradiction.

The long patch is never replaced by two E terms. This closes NP-short
and PP-short/short collisions without assuming an N/P cyclic ordering.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (U gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity DiskCovering.N23.Lower.Geometry.SixChargeShortEarPrice
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

def chargeOnPatch (L : PatchFace D S) : Charge D S→Prop
  | .inl _ => False
  | .inr p => p.1=L

private def longTurnValue (hz : ShellNeighbors D S) (L : PatchFace D S) : Charge D S→ℝ
  | .inl n => rimTurn D (normalIndex D S n.val n.property)
  | .inr p => if p.1=L then
      J U (pairedArc D S hz (p.1.val,p.2)) (edgePhase D S p.1.val)/2
    else rimTurn D (portEdge D S hz p.1.val p.2)

private def longTurnBase (L : PatchFace D S) : Charge D S→ℝ
  | .inl _ => normalCost
  | .inr p => if p.1=L then patchCost else normalCost

private def longTurnCost (hz : ShellNeighbors D S) (L : PatchFace D S)
    (c : Charge D S) : ℝ :=
  longTurnBase D S L c+price*ownerDeficit D (chargeOwner D S hz c)

private theorem off_long_value (hz : ShellNeighbors D S) (L : PatchFace D S)
    (c : Charge D S) (hc : ¬chargeOnPatch D S L c) :
    longTurnValue D S hz L c=rimTurn D (chargeEdge D S hz c) := by
  cases c with
  | inl n => rfl
  | inr p =>
    change p.1≠L at hc
    simp only [longTurnValue,ite_eq_right hc,chargeEdge]

private theorem off_long_base (L : PatchFace D S) (c : Charge D S)
    (hc : ¬chargeOnPatch D S L c) : longTurnBase D S L c=normalCost := by
  cases c with
  | inl n => rfl
  | inr p =>
    change p.1≠L at hc
    simp only [longTurnBase,ite_eq_right hc]

private theorem long_value_demand (hz : ShellNeighbors D S) (L : PatchFace D S)
    (hshort : ∀ f : PatchFace D S,f≠L→ShortPatch D S hz f) :
    1≤∑ c : Charge D S,longTurnValue D S hz L c := by
  have hn : (∑ n : NormalFace D S,edgeTurn D S n.val)=
      ∑ n : NormalFace D S,longTurnValue D S hz L (.inl n) := by
    apply Finset.sum_congr rfl
    intro n _
    exact normal_edgeTurn_eq_rimTurn D S n
  have hp (f : PatchFace D S) :
      edgeTurn D S f.val≤∑ j : Fin 2,longTurnValue D S hz L (.inr (f,j)) := by
    by_cases hf : f=L
    · subst f
      have hv:=paired_patch_capacity D S hz L.val
      change edgeView D S L.val≤
        (J U (pairedArc D S hz (L.val,0)) (edgePhase D S L.val)+
          J U (pairedArc D S hz (L.val,1)) (edgePhase D S L.val))/2 at hv
      have ht:=edgeTurn_le_edgeView D S L.val
      simp only [longTurnValue,ite_true,Fin.sum_univ_two]
      linarith only [hv,ht]
    · rw [short_patch_edgeTurn_sum D S hz f (hshort f hf)]
      simp only [longTurnValue,ite_eq_right hf,le_refl]
  have hpsum:=Finset.sum_le_sum (s:=(Finset.univ : Finset (PatchFace D S)))
    (fun f _=>hp f)
  have hd:=edgeTurn_sum D S hz
  rw [sum_faces D S,hn] at hd
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  linarith only [hd,hpsum]

private theorem long_value_le_cost (hz : ShellNeighbors D S) (L : PatchFace D S)
    (c : Charge D S) : longTurnValue D S hz L c≤longTurnCost D S hz L c := by
  cases c with
  | inl n =>
    have hrim:=rimTurn_le_normal_envelope D S (normalIndex D S n.val n.property)
    have hline:=normal_envelope_bound (D.physical_arc
      (D.supportOwner (normalIndex D S n.val n.property)))
    exact hrim.trans hline
  | inr p =>
    by_cases hf : p.1=L
    · have h:=half_patch_bound (portArc_mem D S hz (p.1.val,p.2))
        (pairedArc_mem D S hz (p.1.val,p.2)) (le_max_left _ _)
        (edgePhase_mem D S p.1.val)
      simpa only [longTurnValue,longTurnCost,longTurnBase,ite_eq_left hf,
        ownerDeficit,chargeOwner,chargeEdge,portArc] using h
    · have hrim:=rimTurn_le_normal_envelope D S (portEdge D S hz p.1.val p.2)
      have hline:=normal_envelope_bound
        (D.physical_arc (D.supportOwner (portEdge D S hz p.1.val p.2)))
      simpa only [longTurnValue,longTurnCost,longTurnBase,ite_eq_right hf,
        ownerDeficit,chargeOwner,chargeEdge] using hrim.trans hline

private theorem long_base_sum (L : PatchFace D S)
    (hc : Fintype.card (Charge D S)=7) :
    (∑ c : Charge D S,longTurnBase D S L c)=5*normalCost+2*patchCost := by
  let b : PatchFace D S→ℝ:=fun f=>if f=L then patchCost else normalCost
  have hbL : b L=patchCost:=by simp only [b,ite_eq_left rfl]
  have he : (∑ f∈(Finset.univ : Finset (PatchFace D S)).erase L,b f)=
      ∑ f∈(Finset.univ : Finset (PatchFace D S)).erase L,normalCost := by
    apply Finset.sum_congr rfl
    intro f hf
    exact ite_eq_right (Finset.mem_erase.mp hf).1
  have hb:=Finset.sum_erase_add (Finset.univ : Finset (PatchFace D S)) b
    (Finset.mem_univ L)
  have hn:=Finset.sum_erase_add (Finset.univ : Finset (PatchFace D S))
    (fun _=>normalCost) (Finset.mem_univ L)
  rw [he,hbL] at hb
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hb hn
  have hpatch : (∑ f : PatchFace D S,b f)+normalCost=
      (Fintype.card (PatchFace D S) : ℝ)*normalCost+patchCost := by
    linarith only [hb,hn]
  have hsum : (∑ c : Charge D S,longTurnBase D S L c)=
      (Fintype.card (NormalFace D S) : ℝ)*normalCost+
        2*(∑ f : PatchFace D S,b f) := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [longTurnBase,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [Fin.sum_univ_two]
    change b f + b f = 2 * b f
    ring
  have hcount : (Fintype.card (NormalFace D S) : ℝ)+
      2*(Fintype.card (PatchFace D S) : ℝ)=7 := by
    exact_mod_cast (show Fintype.card (NormalFace D S)+
      2*Fintype.card (PatchFace D S)=7 by simpa only [charge_card D S] using hc)
  rw [hsum]
  linear_combination (2 : ℝ) * hpatch + normalCost * hcount

private theorem sum_bound_drop_pair {α : Type*} [Fintype α] [DecidableEq α]
    (v b : α→ℝ) (i j : α) (hij : i≠j) {ε : ℝ}
    (hrest : ∀ k,k≠i→k≠j→v k≤b k)
    (hpair : v i+v j≤b i+ε) :
    (∑ k : α,v k)≤(∑ k : α,b k)-b j+ε := by
  have hj : j∈(Finset.univ : Finset α).erase i:=
    Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have hvi:=Finset.sum_erase_add (Finset.univ : Finset α) v (Finset.mem_univ i)
  have hvj:=Finset.sum_erase_add ((Finset.univ : Finset α).erase i) v hj
  have hbi:=Finset.sum_erase_add (Finset.univ : Finset α) b (Finset.mem_univ i)
  have hbj:=Finset.sum_erase_add ((Finset.univ : Finset α).erase i) b hj
  have hsum:=Finset.sum_le_sum (s:=((Finset.univ : Finset α).erase i).erase j)
    (fun k hk=>hrest k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1)
  linarith only [hvi,hvj,hbi,hbj,hsum,hpair]

/-- The real collision chooses its actual rim direction. If neither
occurrence belongs to the long patch, both values are original rim turns
and merge before pricing. The surviving arc is the first specified owner.
-/
private theorem off_long_pair_price (hz : ShellNeighbors D S)
    (hB : D.B=14) (hq : D.outsideCentral.card=0) (L : PatchFace D S)
    (c d : Charge D S) (hne : c≠d)
    (he : chargeOwner D S hz c=chargeOwner D S hz d)
    (hc : ¬chargeOnPatch D S L c) (hd : ¬chargeOnPatch D S L d) :
    longTurnValue D S hz L c+longTurnValue D S hz L d≤
      longTurnCost D S hz L c+1/15 := by
  rw [off_long_value D S hz L c hc,off_long_value D S hz L d hd,
    longTurnCost,off_long_base D S L c hc,ownerDeficit]
  change D.supportOwner (chargeEdge D S hz c)=D.supportOwner (chargeEdge D S hz d) at he
  rcases selected_collision_zero_b14 D S hz hB hq hne he with h | h
  · have hs : D.supportOwner (chargeEdge D S hz c)=
        D.supportOwner (finRotate D.centralBoundary.size (chargeEdge D S hz c)) := by
      rw [←h.2]
      exact he
    have hb:=repeated_rim_turn_coarse D (chargeEdge D S hz c) hs
    rw [←h.2] at hb
    exact hb
  · have hs : D.supportOwner (chargeEdge D S hz d)=
        D.supportOwner (finRotate D.centralBoundary.size (chargeEdge D S hz d)) := by
      rw [←h.2]
      exact he.symm
    have hb:=repeated_rim_turn_coarse D (chargeEdge D S hz d) hs
    rw [←h.2,←he] at hb
    change _ ≤ normalCost + price *
      ((gapCap : ℝ) - (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (D.supportOwner (chargeEdge D S hz c))) + 1/15
    simpa only [add_comm (rimTurn D (chargeEdge D S hz d)) (rimTurn D (chargeEdge D S hz c))]
      using hb

/-- A collision disjoint from the designated actual long patch is
impossible. All other patches are proved short; the designated patch
keeps both original paired-J terms throughout the proof.
-/
theorem b14_seven_charge_off_long_collision_impossible
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hz : ShellNeighbors D S)
    (hc : Fintype.card (Charge D S)=7) (L : PatchFace D S)
    (hshort : ∀ f : PatchFace D S,f≠L→ShortPatch D S hz f)
    (c d : Charge D S) (hne : c≠d)
    (he : chargeOwner D S hz c=chargeOwner D S hz d)
    (hcl : ¬chargeOnPatch D S L c) (hdl : ¬chargeOnPatch D S L d) : False := by
  have hdemand:=long_value_demand D S hz L hshort
  have hpair:=off_long_pair_price D S hz hB hq L c d hne he hcl hdl
  have hsum:=sum_bound_drop_pair (longTurnValue D S hz L) (longTurnCost D S hz L)
    c d hne (fun k _ _=>long_value_le_cost D S hz L k) hpair
  have h : 1≤(∑ e : Charge D S,longTurnCost D S hz L e)-
      longTurnCost D S hz L d+1/15 := hdemand.trans hsum
  have hrepeat:=selectedRepeatDeficit_eq_of_collision D S hz
    (b14_selected_repeat_count_le_one D S hB hs hq hz) c d hne he
  have hp:=mul_le_mul_of_nonneg_left (selected_deficit_bound D S hz) price_nonneg
  rw [hB,hrepeat] at hp
  norm_num only [Nat.cast_ofNat] at hp
  simp only [longTurnCost,Finset.sum_add_distrib,←Finset.mul_sum] at h
  rw [long_base_sum D S L hc,off_long_base D S L d hdl] at h
  have hbudget : 1≤4*normalCost+2*patchCost+
      price*(14*(gapCap : ℝ)-1)+1/15 := by
    nlinarith only [h,hp]
  have hstrict : 4*normalCost+2*patchCost+
      price*(14*(gapCap : ℝ)-1)+1/15<1 := by
    norm_num [normalCost,patchCost,price,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.normalCost3,
      DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.patchCost3,DiskCovering.N23.Lower.Geometry.EarSevenPriceInput.price3,gapCap]
  exact (not_lt_of_ge hbudget) hstrict

theorem b14_seven_charge_collision_hits_long
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hz : ShellNeighbors D S)
    (hc : Fintype.card (Charge D S)=7) (L : PatchFace D S)
    (hshort : ∀ f : PatchFace D S,f≠L→ShortPatch D S hz f)
    (c d : Charge D S) (hne : c≠d)
    (he : chargeOwner D S hz c=chargeOwner D S hz d) :
    chargeOnPatch D S L c ∨ chargeOnPatch D S L d := by
  by_contra hnot
  exact b14_seven_charge_off_long_collision_impossible D S hB hs hq hz hc L hshort
    c d hne he (not_or.mp hnot).1 (not_or.mp hnot).2

/-- The original incomplete R1 parent has one actual long patch and
its unique repeated owner uses an actual port of that same patch.
Every other physical patch is short. No selected owner or face is
introduced by an abstract count argument.
-/
theorem r1_seven_charge_unique_long_repeated
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hc : Fintype.card (Charge D S)=7) :
    ∃ L : PatchFace D S,
      ¬ShortPatch D S (single_deep_shell_neighbors D S hd) L ∧
      (∀ f : PatchFace D S,f≠L→ShortPatch D S (single_deep_shell_neighbors D S hd) f) ∧
      ∃ j : Fin 2,∃ d : Charge D S,
        (.inr (L,j) : Charge D S)≠d ∧
        chargeOwner D S (single_deep_shell_neighbors D S hd) (.inr (L,j))=
          chargeOwner D S (single_deep_shell_neighbors D S hd) d := by
  let hz:=single_deep_shell_neighbors D S hd
  obtain ⟨L,hL,hunique⟩:=eight_rim_seven_charge_unique_long D S hz hd hs hc
  have hshort : ∀ f : PatchFace D S,f≠L→ShortPatch D S hz f := by
    intro f hf
    by_contra hnot
    exact hf (hunique f hnot)
  obtain ⟨f,j,d,hne,he⟩:=r1_incomplete_repeated_patch_exists D S hB hs hd hq (by omega)
  refine ⟨L,hL,hshort,?_⟩
  rcases b14_seven_charge_collision_hits_long D S hB hs hq hz hc L hshort
    (.inr (f,j)) d hne he with h | h
  · change f=L at h
    subst f
    exact ⟨j,d,hne,he⟩
  · cases d with
    | inl n => exact h.elim
    | inr p =>
      rcases p with ⟨g,k⟩
      change g=L at h
      subst g
      exact ⟨k,.inr (f,j),hne.symm,he.symm⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
