module

public import DiskCovering.N23.Lower.Residual.R1.FiveRoot
public import DiskCovering.N23.Lower.Classification.SharedEarPatchPairGeometry

@[expose] public section

/-! The resource identity for the genuine repeated P/P pair. The
four removed ports contain the shared original arc twice; the selected
deficit correction removes exactly one copy of that same arc. -/

namespace DiskCovering.N23.Lower.Residual.R1.Classification.StrictVoronoiCover.OriginEarStar
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar (Charge NormalFace PatchFace SharedPatchPair ShellNeighbors ShortPatch b14_selected_repeat_count_le_one chargeOwner edgeTurn edgeTurn_le_edgeView edgeTurn_sum normal ownerDeficit portArc portArc_mem priced_demand r1_all_patches_short r1_charge_count_eq_eight selectedRepeatDeficit_eq_of_collision selected_deficit_bound shared_normal_shadow shared_short_patch_shadow sum_faces)
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover (OriginStar centralDeep centralShell outsideCentral physical_arc rootDegree)
open Root (U gapCap)
open DiskCovering.N23.Lower.Classification (StrictVoronoiCover)

open DiskCovering.Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

namespace SharedPatchPair
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SharedPatchPair (arc distinct left leftArc leftPort otherPort repeated right rightArc rightPort)
variable {D S} {hz : ShellNeighbors D S} (P : SharedPatchPair D S hz)

private theorem drop_two {α : Type*} [Fintype α] [DecidableEq α]
    (v b : α → ℝ) (i j : α) (hij : i ≠ j)
    (hrest : ∀ k, k ≠ i → k ≠ j → v k ≤ b k) :
    (∑ k : α,v k)-v i-v j ≤ (∑ k : α,b k)-b i-b j := by
  have hj : j ∈ (Finset.univ : Finset α).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩
  have hvi := Finset.sum_erase_add (Finset.univ : Finset α) v (Finset.mem_univ i)
  have hvj := Finset.sum_erase_add ((Finset.univ : Finset α).erase i) v hj
  have hbi := Finset.sum_erase_add (Finset.univ : Finset α) b (Finset.mem_univ i)
  have hbj := Finset.sum_erase_add ((Finset.univ : Finset α).erase i) b hj
  have h := Finset.sum_le_sum (s := ((Finset.univ : Finset α).erase i).erase j)
    (fun k hk => hrest k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      (Finset.mem_erase.mp hk).1)
  linarith only [hvi,hvj,hbi,hbj,h]

theorem port_arc_sum (f : PatchFace D S) (j : Fin 2) :
    (∑ k : Fin 2,portArc D S hz (f.val,k))=
      portArc D S hz (f.val,j)+portArc D S hz (f.val,otherPort j) := by
  fin_cases j
  · rw [Fin.sum_univ_two]
    rfl
  · simp [Fin.sum_univ_two,otherPort,add_comm]

theorem right_shared_arc : portArc D S hz (P.right.val,P.rightPort)=P.arc := by
  have h := congrArg (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) P.repeated
  exact h.symm

theorem priced_demand
    (hB : D.B=14) (hs : D.centralShell.card=8) (hd : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hm : D.rootDegree=5)
    {price normalCost portCost : ℝ} (hprice : 0 ≤ price)
    (hN : ∀ a ∈ physicalDomain U,DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal a+price*a ≤ normalCost)
    (hP : ∀ a ∈ physicalDomain U,DiskCovering.N23.Lower.Geometry.SharedEarShadow.port a+price*a ≤ portCost) :
    1 ≤ 2*normalCost+2*portCost-price*(1-7*(gapCap : ℝ))+
      price*(P.arc+P.leftArc+P.rightArc)+edgeTurn D S P.left.val+edgeTurn D S P.right.val := by
  let cost : Charge D S → ℝ := fun c =>
    (match c with | .inl _ => normalCost | .inr _ => portCost)-
      price*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c)
  have hshort : ∀ f : PatchFace D S,ShortPatch D S hz f := by
    exact r1_all_patches_short D S hB hs hd hq
  have hnormal (n : NormalFace D S) : edgeTurn D S n.val ≤ cost (.inl n) := by
    have h := (edgeTurn_le_edgeView D S n.val).trans (shared_normal_shadow D S n)
    change edgeTurn D S n.val ≤ DiskCovering.N23.Lower.Geometry.SharedEarShadow.normal
      ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inl n))) at h
    have hp := hN ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inl n)))
      (D.physical_arc (chargeOwner D S hz (.inl n)))
    change edgeTurn D S n.val ≤ normalCost-price*(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz (.inl n))
    linarith only [h,hp]
  have hpatch (f : PatchFace D S) :
      edgeTurn D S f.val ≤ ∑ j : Fin 2,cost (.inr (f,j)) := by
    have h := (edgeTurn_le_edgeView D S f.val).trans (shared_short_patch_shadow D S hz f (hshort f))
    have h₀ := hP _ (portArc_mem D S hz (f.val,0))
    have h₁ := hP _ (portArc_mem D S hz (f.val,1))
    simp only [Fin.sum_univ_two]
    change edgeTurn D S f.val ≤
      (portCost-price*portArc D S hz (f.val,0))+(portCost-price*portArc D S hz (f.val,1))
    linarith only [h,h₀,h₁]
  have hn := Finset.sum_le_sum (s := (Finset.univ : Finset (NormalFace D S)))
    (fun n _ => hnormal n)
  have hp := drop_two (fun f : PatchFace D S => edgeTurn D S f.val)
    (fun f : PatchFace D S => ∑ j : Fin 2,cost (.inr (f,j)))
    P.left P.right P.distinct (fun f _ _ => hpatch f)
  have hcost (f : PatchFace D S) (j : Fin 2) :
      (∑ k : Fin 2,cost (.inr (f,k)))=
        2*portCost-price*(portArc D S hz (f.val,j)+portArc D S hz (f.val,otherPort j)) := by
    change (∑ k : Fin 2, (portCost-price*portArc D S hz (f.val,k)))=_
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,port_arc_sum f j]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [hcost P.left P.leftPort,hcost P.right P.rightPort,(right_shared_arc P)] at hp
  have hturn := edgeTurn_sum D S hz
  rw [sum_faces D S] at hturn
  have hne : (Sum.inr (P.left,P.leftPort) : Charge D S) ≠ .inr (P.right,P.rightPort) := by
    intro hbad
    exact P.distinct (congrArg Prod.fst (Sum.inr.inj hbad))
  have hrepeat := selectedRepeatDeficit_eq_of_collision D S hz
    (b14_selected_repeat_count_le_one D S hB hs hq hz)
    (.inr (P.left,P.leftPort)) (.inr (P.right,P.rightPort)) hne P.repeated
  have hres := selected_deficit_bound D S hz
  rw [hB,hrepeat,←P.repeated] at hres
  have hcard := r1_charge_count_eq_eight D S hB hs hd hq
  simp only [ownerDeficit,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,hcard,Nat.cast_ofNat] at hres
  change 8*(gapCap : ℝ)-(∑ c : Charge D S,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c)) ≤
    14*(gapCap : ℝ)-1+((gapCap : ℝ)-P.arc) at hres
  have hscaled := mul_le_mul_of_nonneg_left hres hprice
  obtain ⟨hNcard,hPcard⟩ := r1_five_root_face_counts D S hB hs hd hq hm
  have hcostSum : (∑ c : Charge D S,cost c)=
      2*normalCost+6*portCost-price*∑ c : Charge D S,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c) := by
    dsimp only [cost]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    have hconst : (∑ c : Charge D S,match c with
        | .inl _ => normalCost | .inr _ => portCost)=2*normalCost+6*portCost := by
      rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hNcard,hPcard,
        Fintype.card_fin,Nat.cast_ofNat]
      ring
    rw [hconst]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at hcostSum
  change (∑ f : PatchFace D S,edgeTurn D S f.val)-edgeTurn D S P.left.val-
    edgeTurn D S P.right.val ≤
    (∑ f : PatchFace D S,∑ j : Fin 2,cost (.inr (f,j)))-
      (2*portCost-price*(P.arc+P.leftArc))-
      (2*portCost-price*(P.arc+P.rightArc)) at hp
  nlinarith only [hn,hp,hturn,hcostSum,hscaled]

end SharedPatchPair
end
end DiskCovering.N23.Lower.Residual.R1.Classification.StrictVoronoiCover.OriginEarStar
