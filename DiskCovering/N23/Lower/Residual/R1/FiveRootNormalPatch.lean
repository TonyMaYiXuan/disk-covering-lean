module

public import DiskCovering.N23.Lower.Residual.R1.FiveRoot
public import DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionPrice
public import DiskCovering.N23.Lower.Classification.SharedEarCollisionGeometry

@[expose] public section

/-! Complete exclusion of an actual N/P collision in the five-root
B14 parent. The one repeated original owner is charged once. Every
other original face keeps its ordinary shared-ear price. -/

namespace DiskCovering.N23.Lower.Residual.R1.Classification.StrictVoronoiCover.OriginEarStar
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar (Charge NormalFace PatchFace ShellNeighbors ShortPatch b14_selected_repeat_count_le_one chargeEdge chargeOwner edgeTurn edgeTurn_le_edgeView edgeTurn_sum ownerDeficit portArc portArc_mem r1_all_patches_short r1_charge_count_eq_eight selectedRepeatDeficit_eq_of_collision selected_deficit_bound shared_normal_shadow shared_short_patch_shadow single_deep_shell_neighbors sum_faces)
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover (OriginStar centralDeep centralShell outsideCentral physical_arc rootDegree)
open Root (gapCap)
open DiskCovering.N23.Lower.Classification (StrictVoronoiCover)

open DiskCovering.Energy.SupportCapacity DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionData
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

namespace FiveRootNormalPatch

def cost (hz : ShellNeighbors D S) (c : Charge D S) : ℝ :=
  (match c with
    | .inl _ => (DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionData.normal.intercept : ℝ)
    | .inr _ => (portCeiling : ℝ))-(price : ℝ)*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c)

private theorem drop_one {α : Type*} [Fintype α] [DecidableEq α]
    (v b : α → ℝ) (i : α) (hrest : ∀ k, k ≠ i → v k ≤ b k) :
    (∑ k : α,v k)-v i ≤ (∑ k : α,b k)-b i := by
  have hv := Finset.sum_erase_add (Finset.univ : Finset α) v (Finset.mem_univ i)
  have hb := Finset.sum_erase_add (Finset.univ : Finset α) b (Finset.mem_univ i)
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset α).erase i)
    (fun k hk => hrest k (Finset.mem_erase.mp hk).1)
  linarith only [hv,hb,h]

theorem normal_turn (hz : ShellNeighbors D S) (n : NormalFace D S) :
    edgeTurn D S n.val ≤ cost D S hz (.inl n) := by
  have h := (edgeTurn_le_edgeView D S n.val).trans (shared_normal_shadow D S n)
  change edgeTurn D S n.val ≤ DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal
    ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inl n))) at h
  have hp := DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionPrice.normal_price (D.physical_arc
    (chargeOwner D S hz (.inl n)))
  change edgeTurn D S n.val ≤ (DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionData.normal.intercept : ℝ)-
    (price : ℝ)*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inl n))
  linarith only [h,hp]

theorem patch_turn (hz : ShellNeighbors D S) (f : PatchFace D S)
    (hf : ShortPatch D S hz f) :
    edgeTurn D S f.val ≤ ∑ j : Fin 2,cost D S hz (.inr (f,j)) := by
  have h := (edgeTurn_le_edgeView D S f.val).trans (shared_short_patch_shadow D S hz f hf)
  have hp0 := DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionPrice.port_price (portArc_mem D S hz (f.val,0))
  have hp1 := DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionPrice.port_price (portArc_mem D S hz (f.val,1))
  simp only [Fin.sum_univ_two]
  change edgeTurn D S f.val ≤
    ((portCeiling : ℝ)-(price : ℝ)*portArc D S hz (f.val,0))+
    ((portCeiling : ℝ)-(price : ℝ)*portArc D S hz (f.val,1))
  linarith only [h,hp0,hp1]

theorem demand (hz : ShellNeighbors D S)
    (hB : D.B=14) (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hshort : ∀ g : PatchFace D S,ShortPatch D S hz g)
    (n : NormalFace D S) (f : PatchFace D S) (j k : Fin 2) (hjk : j ≠ k)
    (he : chargeOwner D S hz (.inl n)=chargeOwner D S hz (.inr (f,j))) :
    1 ≤ (∑ c : Charge D S,cost D S hz c)-(DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionData.normal.intercept : ℝ)-
      2*(portCeiling : ℝ)+(pairCeiling : ℝ)+
      (price : ℝ)*portArc D S hz (f.val,j) := by
  have hn := drop_one (fun g : NormalFace D S => edgeTurn D S g.val)
    (fun g : NormalFace D S => cost D S hz (.inl g)) n
    (fun g _ => normal_turn D S hz g)
  have hp := drop_one (fun g : PatchFace D S => edgeTurn D S g.val)
    (fun g : PatchFace D S => ∑ l : Fin 2,cost D S hz (.inr (g,l))) f
    (fun g _ => patch_turn D S hz g (hshort g))
  have hpair := (DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedEarSource.normal_patch_collision_bound D S hz hB hd hq
    n f (hshort f) j k hjk he)
  have hprice := DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionPrice.pair_price
    (portArc_mem D S hz (f.val,j)) (portArc_mem D S hz (f.val,k))
  have hnCost : cost D S hz (.inl n)=(DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionData.normal.intercept : ℝ)-
      (price : ℝ)*portArc D S hz (f.val,j) := by
    unfold cost
    rw [he]
    rfl
  have hpCost : (∑ l : Fin 2,cost D S hz (.inr (f,l)))=
      2*(portCeiling : ℝ)-(price : ℝ)*
        (portArc D S hz (f.val,j)+portArc D S hz (f.val,k)) := by
    fin_cases j <;> fin_cases k
    · exact (hjk rfl).elim
    · rw [Fin.sum_univ_two]
      change cost D S hz (.inr (f,0)) + cost D S hz (.inr (f,1)) = 2*(portCeiling : ℝ)-(price : ℝ)*(portArc D S hz (f.val,0)+portArc D S hz (f.val,1))
      simp only [cost,chargeOwner,chargeEdge,portArc]
      ring
    · rw [Fin.sum_univ_two]
      change cost D S hz (.inr (f,0)) + cost D S hz (.inr (f,1)) = 2*(portCeiling : ℝ)-(price : ℝ)*(portArc D S hz (f.val,1)+portArc D S hz (f.val,0))
      simp only [cost,chargeOwner,chargeEdge,portArc]
      ring
    · exact (hjk rfl).elim
  have hturn := edgeTurn_sum D S hz
  rw [sum_faces D S] at hturn
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  rw [hnCost] at hn
  rw [hpCost] at hp
  linarith only [hn,hp,hpair,hprice,hturn]

end FiveRootNormalPatch

theorem r1_five_root_normal_patch_excludes
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hm : D.rootDegree=5) (n : NormalFace D S) (f : PatchFace D S) (j : Fin 2)
    (he : chargeOwner D S (single_deep_shell_neighbors D S hd) (.inl n)=
      chargeOwner D S (single_deep_shell_neighbors D S hd) (.inr (f,j))) : False := by
  let hz := single_deep_shell_neighbors D S hd
  have hshort := r1_all_patches_short D S hB hs hd hq
  let k : Fin 2 := if j=0 then 1 else 0
  have hjk : j ≠ k := by
    fin_cases j <;> norm_num [k]
  have h := FiveRootNormalPatch.demand D S hz hB hd hq hshort n f j k hjk he
  obtain ⟨hn,hp⟩ := r1_five_root_face_counts D S hB hs hd hq hm
  have hc := r1_charge_count_eq_eight D S hB hs hd hq
  have hne : (Sum.inl n : Charge D S) ≠ .inr (f,j) := by
    intro hbad
    cases hbad
  have hrepeat := selectedRepeatDeficit_eq_of_collision D S hz
    (b14_selected_repeat_count_le_one D S hB hs hq hz)
    (.inl n) (.inr (f,j)) hne he
  have ha := selected_deficit_bound D S hz
  rw [hB,hrepeat] at ha
  simp only [ownerDeficit,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,hc,Nat.cast_ofNat] at ha
  have hconst : (∑ c : Charge D S,match c with
      | .inl _ => (DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionData.normal.intercept : ℝ)
      | .inr _ => (portCeiling : ℝ))=
      2*(DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionData.normal.intercept : ℝ)+6*(portCeiling : ℝ) := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hn,hp,
      Fintype.card_fin,Nat.cast_ofNat]
    ring
  simp only [FiveRootNormalPatch.cost,Finset.sum_sub_distrib,←Finset.mul_sum] at h
  rw [hconst] at h
  have hp0 : (0 : ℝ) < (price : ℝ) := by norm_num [price]
  have hnumeric := DiskCovering.N23.Lower.Residual.R1.FiveRootCollisionPrice.numerical_budget
  change 8*(gapCap : ℝ)-∑ c : Charge D S,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c) ≤
    14*(gapCap : ℝ)-1+((gapCap : ℝ)-portArc D S hz (f.val,j)) at ha
  have hresource := mul_le_mul_of_nonneg_left ha hp0.le
  nlinarith only [h,ha,hnumeric,hresource]

theorem r1_five_root_normal_patch_owner_ne
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hm : D.rootDegree=5) (n : NormalFace D S) (f : PatchFace D S) (j : Fin 2) :
    chargeOwner D S (single_deep_shell_neighbors D S hd) (.inl n) ≠
      chargeOwner D S (single_deep_shell_neighbors D S hd) (.inr (f,j)) := by
  intro he
  exact r1_five_root_normal_patch_excludes D S hB hs hd hq hm n f j he

end
end DiskCovering.N23.Lower.Residual.R1.Classification.StrictVoronoiCover.OriginEarStar
