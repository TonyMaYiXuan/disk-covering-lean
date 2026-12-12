module

public import DiskCovering.N28.Lower.Classification.SupportPrice

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.SupportPrice
open Root (upperRadius upperRadiusQ)
open DiskCovering.N28.Lower.Classification.ActualCentral Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Radial.BoundaryCenterWinding Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

def single := (Finset.univ.filter (fun a => A.multiplicity a=1)).card
def multiple := (Finset.univ.filter (fun a => 2≤A.multiplicity a)).card
def unused := (Finset.univ.filter (fun a => A.multiplicity a=0)).card

theorem count_sum {α R : Type*} [Fintype α] [Semiring R]
    (p : α → Prop) [DecidablePred p] (x : R) :
    (∑ a, if p a then x else 0) = ((Finset.univ.filter p).card:R)*x := by
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul]

theorem used_count : single A + multiple A =
    (Finset.univ.filter (fun a => 0 < A.multiplicity a)).card := by
  have h (a : Fin C.count) : (if A.multiplicity a = 1 then 1 else 0) +
      (if 2 ≤ A.multiplicity a then 1 else 0) = (if 0 < A.multiplicity a then 1 else 0) := by
    split_ifs <;> omega
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun a _ => h a)
  simpa only [Finset.sum_add_distrib, count_sum, mul_one, Nat.cast_id, single, multiple] using hs

private theorem classes : single A + multiple A + unused A = C.count := by
  rw [used_count]
  have h := (Finset.univ : Finset (Fin C.count)).card_filter_add_card_filter_not
    (fun a => A.multiplicity a = 0)
  simpa only [Nat.pos_iff_ne_zero, unused, add_comm, Finset.card_univ, Fintype.card_fin] using h

theorem shell_count : (∑ a, A.multiplicity a) = A.rim.size := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin A.rim.size)))
    (t := (Finset.univ : Finset (Fin C.count))) (f:=A.supportOwner) (by simp)
  simpa only [Finset.card_univ,Fintype.card_fin,ActualCentral.Frame.multiplicity,ActualCentral.Frame.fiber] using h.symm

private theorem incidence : single A + 2*multiple A ≤ A.rim.size ∧
    (multiple A=0 → single A=A.rim.size) := by
  have h (a : Fin C.count) : (if A.multiplicity a=1 then 1 else 0) +
      (if 2≤A.multiplicity a then 2 else 0) ≤ A.multiplicity a := by split_ifs <;> omega
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => h a)
  rw [Finset.sum_add_distrib,count_sum,count_sum,shell_count] at hs
  change single A*1 + multiple A*2 ≤ _ at hs
  refine ⟨by omega,?_⟩
  intro hv
  have hno (a : Fin C.count) : ¬ 2≤A.multiplicity a := by
    intro ha
    have hmem : a ∈ Finset.univ.filter (fun j => 2≤A.multiplicity j) := by simp [ha]
    have hb : 0<multiple A := Finset.card_pos.mpr ⟨_,hmem⟩
    omega
  have hval (a : Fin C.count) : (if A.multiplicity a=1 then 1 else 0)=A.multiplicity a := by
    have := hno a
    split_ifs <;> omega
  have hsum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun a _ => hval a)
  simpa only [count_sum,mul_one,shell_count,single,Nat.cast_id] using hsum

theorem boundary_angle (hn : NormalizedCover d upperRadius) :
    Real.pi ≤ ∑ a, Energy.SupportCapacity.UnitCircleFootprint.halfAngle upperRadius (d (C.owner a)) := by
  have up : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have uh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  let f := DiskCovering.N28.Lower.Classification.OwnerJensen.footprint upperRadius C
  let e : Fin C.count ≃ Fin C.count := Equiv.ofBijective C.next
    ⟨C.next_injective,Finite.surjective_of_injective C.next_injective⟩
  have perm : (∑ i,f (C.next i))=∑ i,f i := e.sum_comp f
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => DiskCovering.N28.Lower.Classification.OwnerJensen.edge_le_mean C hn up uh i)
  change (∑ i, DiskCovering.N28.Lower.Classification.OwnerJensen.edgeTurn C i) ≤ ∑ i,(f i+f (C.next i))/2 at h
  have hw : (∑ i, DiskCovering.N28.Lower.Classification.OwnerJensen.edgeTurn C i) = 1 := boundary_centers_turn_one C hn uh
  rw [hw,←Finset.sum_div,Finset.sum_add_distrib,perm] at h
  have hf : 1 ≤ ∑ i,f i := by linarith
  change 1 ≤ ∑ i, Energy.SupportCapacity.UnitCircleFootprint.halfAngle upperRadius (d (C.owner i))/Real.pi at hf
  rw [←Finset.sum_div] at hf
  simpa only [one_mul] using (le_div_iff₀ Real.pi_pos).mp hf

def admissible (b k u v : Nat) : Prop :=
  u+2*v≤k ∧ (v=0 → u=k) ∧ u+v≤b ∧ ∀ t ∈ prices,
    (1+t.1)*(31415926/10000000:ℚ) ≤ (u:ℚ)*t.2.1+(v:ℚ)*t.2.2.1+((b-u-v:Nat):ℚ)*t.2.2.2

instance (b k u v : Nat) : Decidable (admissible b k u v) := by unfold admissible; infer_instance

theorem actual_prices (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) :
    admissible C.count A.rim.size (single A) (multiple A) := by
  obtain ⟨hi,hv⟩ := incidence A
  have hc := classes A
  refine ⟨hi,hv,by omega,?_⟩
  intro t ht
  have hp : 0≤(t.1:ℝ) := by
    have h := checked_price_nonneg t ht
    exact_mod_cast h
  let w (a : Fin C.count) : ℝ := if A.multiplicity a=0 then (t.2.2.2:ℝ)
    else if A.multiplicity a=1 then (t.2.1:ℝ) else (t.2.2.1:ℝ)
  have hw (a : Fin C.count) : w a = (if A.multiplicity a=1 then (t.2.1:ℝ) else 0) +
      (if 2≤A.multiplicity a then (t.2.2.1:ℝ) else 0) +
      (if A.multiplicity a=0 then (t.2.2.2:ℝ) else 0) := by
    unfold w
    split_ifs <;> first | omega | simp_all
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => local_cost A hn a t ht)
  change (∑ a, (A.halfWidth a + (t.1:ℝ) *
      Energy.SupportCapacity.UnitCircleFootprint.halfAngle upperRadius (d (C.owner a)))) ≤
    (∑ a, w a) at hsum
  have hcost : (∑ a, w a) =
      ∑ a : Fin C.count, ((if A.multiplicity a=1 then (t.2.1:ℝ) else 0) +
        (if 2≤A.multiplicity a then (t.2.2.1:ℝ) else 0) +
        (if A.multiplicity a=0 then (t.2.2.2:ℝ) else 0)) :=
    Finset.sum_congr rfl (fun a _ => hw a)
  rw [hcost,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_add_distrib,
    Finset.sum_add_distrib,count_sum,count_sum,count_sum] at hsum
  change _ ≤ (single A:ℝ)*(t.2.1:ℝ)+(multiple A:ℝ)*(t.2.2.1:ℝ)+(unused A:ℝ)*(t.2.2.2:ℝ) at hsum
  have hz : unused A=C.count-single A-multiple A := by omega
  rw [hz] at hsum
  have h1 := A.capacity hu hn
  have h2 := mul_le_mul_of_nonneg_left (boundary_angle (C := C) hn) hp
  have hpi : (31415926/10000000:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d20]
  have h3 := mul_le_mul_of_nonneg_left hpi (by linarith : 0≤1+(t.1:ℝ))
  have hreal : (1+(t.1:ℝ))*(31415926/10000000:ℝ) ≤ (single A:ℝ)*(t.2.1:ℝ)+(multiple A:ℝ)*(t.2.2.1:ℝ)+
      ((C.count-single A-multiple A:Nat):ℝ)*(t.2.2.2:ℝ) := h3.trans (by linarith only [h1,h2,hsum])
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact hreal

end
end DiskCovering.N28.Lower.Classification.SupportPrice
