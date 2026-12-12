module

public import DiskCovering.N28.Lower.B18.OwnerCaps.Multiple

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OwnerCaps
open Root (upperRadius)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Minimality.OwnerEdgeTax
open Classification.ActualCentral B16.Classification.ActualCentral
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d}
variable (h : C.count=18) (a : Fin C.count) (hn : NormalizedCover d upperRadius)

def ahead (i : I) (j : Nat):=i+4+Fin.ofNat 18 j
def behind (i : I) (j : Nat):=i-Fin.ofNat 18 j
private def fronts (i : I):Finset I:=Finset.univ.image (fun j:Fin 7=>ahead i j.val)
private def backs (i : I):Finset I:=Finset.univ.image (fun j:Fin 7=>behind i (j.val+1))
private theorem seven :
    (∀ i:I, i≠i+2 ∧ Disjoint (fronts i) (backs i) ∧
      ordinary {i,i+2}=fronts i∪backs i ∧
      Function.Injective (fun j:Fin 7=>ahead i j.val) ∧ Function.Injective (fun j:Fin 7=>behind i (j.val+1))) ∧
    (∀ (i:I) (j:Fin 7),ahead i (j.val+1)=ahead i j.val+1 ∧ behind i j.val=behind i (j.val+1)+1) :=by decide +kernel

private theorem sum_pair (i : I) (v : I→ℝ) :
    (∑ x∈ordinary {i,i+2},v x)=(∑ k∈Finset.range 7,v (ahead i k))+(∑ k∈Finset.range 7,v (behind i (k+1))) :=by
  obtain ⟨_,dis,patch,f,b⟩:=seven.1 i
  rw [patch,Finset.sum_union dis]
  unfold fronts backs
  rw [Finset.sum_image (fun x _ y _ e=>f e),Finset.sum_image (fun x _ y _ e=>b e)]
  exact congrArg₂ (· + ·)
    (Fin.sum_univ_eq_sum_range (fun k => v (ahead i k)) 7)
    (Fin.sum_univ_eq_sum_range (fun k => v (behind i (k+1))) 7)

private theorem sym_edge (i j : B17.OneEar.Cell) : Price.edge Price.sharedSlope i j=Price.edge Price.sharedSlope j i :=by
  have w:B17.OneEar.width i j=B17.OneEar.width j i:=add_comm _ _
  have u:B17.OneEar.distance i j=B17.OneEar.distance j i:=max_comm _ _
  have g:B17.OneEar.gap i j=B17.OneEar.gap j i:=by unfold B17.OneEar.gap;rw [w,u];ring
  have k:B17.OneEar.tangent i j=B17.OneEar.tangent j i:=by
    apply Fin.ext
    change min 149 ((50 * B17.OneEar.gap i j + 1/2).floor.toNat - 1) =
      min 149 ((50 * B17.OneEar.gap j i + 1/2).floor.toNat - 1)
    rw [g]
  unfold Price.edge K8.EightShell.Price.edgeBox
  rw [w,k,max_comm (B17.OneEar.R i-B17.OneEar.r j),mul_comm (B17.OneEar.r i) (B17.OneEar.r j)]
  ring_nf

theorem end_paths (i : I) :
    let q:=Price.sharedSlope
    let v:=cell h a hn
    (Price.V 7 (v (i+4)):ℝ)+Price.V 7 (v i)
      ≤∑ j∈ordinary {i,i+2},revenue h a hn q j :=by
  let v:=cell h a hn
  let q:=Price.sharedSlope
  let E:=Price.edge q
  let rev:=revenue h a hn q
  have L:=Price.path (by decide:7≤7) (fun k=>v (ahead i k))
  have R:=Price.path (by decide:7≤7) (fun k=>v (behind i k))
  have left : (Price.V 7 (v (i+4)):ℝ)≤∑ k∈Finset.range 7,(E (v (ahead i k)) (v (ahead i (k+1))):ℝ):=by
    have b:ahead i 0=i+4:=by simp [ahead]
    rw [b] at L
    exact_mod_cast L
  have right : (Price.V 7 (v i):ℝ)≤∑ k∈Finset.range 7,(E (v (behind i k)) (v (behind i (k+1))):ℝ):=by
    have b:behind i 0=i:=by simp [behind]
    rw [b] at R
    exact_mod_cast R
  have l (k : Nat) (mem : k∈Finset.range 7):
      (E (v (ahead i k)) (v (ahead i (k+1))):ℝ)≤rev (ahead i k):=by
    rw [(seven.2 i ⟨k,Finset.mem_range.mp mem⟩).1]
    exact regular h a hn q _
  have r (k : Nat) (mem : k∈Finset.range 7):
      (E (v (behind i k)) (v (behind i (k+1))):ℝ)≤rev (behind i (k+1)):=by
    change (Price.edge Price.sharedSlope _ _:ℝ)≤_
    rw [sym_edge,(seven.2 i ⟨k,Finset.mem_range.mp mem⟩).2]
    exact regular h a hn q _
  change (Price.V 7 (v (i+4)) : ℝ) + Price.V 7 (v i) ≤ ∑ j ∈ ordinary {i,i+2}, rev j
  rw [sum_pair]
  exact add_le_add (left.trans (Finset.sum_le_sum l)) (right.trans (Finset.sum_le_sum r))

include h a hn in
theorem at_most_one : Fintype.card (OwnerFace d)≤1 :=by
  by_contra! many
  let M:=marks h a
  have two : M.card = 2 := by
    have hi : M.card ≤ 2 := at_most_two h a hn
    have eq : M.card = Fintype.card (OwnerFace d) := mark_count h a hn
    omega
  obtain ⟨i,mi,mi2⟩:=neighboring h a hn two
  have neq: i≠i+2:=(seven.1 i).1
  have id : ({i,i+2} : Finset I) = M := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨mi, Finset.singleton_subset_iff.mpr mi2⟩)
    (by rw [two,Finset.card_pair_eq_two_iff.mpr neq])
  have left:=(priced_cut h a hn i mi).2.2.2
  have right:=(priced_cut h a hn (i+2) mi2).2.2.1
  rw [show i+2+2=i+4 by rw [add_assoc]; rfl] at right
  have paths:=end_paths h a hn i
  norm_num [Price.sharedSlope] at left right
  have exactCap:=capacity h a hn
  change (∑ j∈ordinary M,cost h a hn j)+(∑ j∈M,cutCost h a hn j)≤(36-(M.card:ℝ))*A at exactCap
  rw [two,←id,Finset.sum_pair neq] at exactCap
  have turns:=angles h a hn
  change (∑ j∈ordinary M,angle h a j)+(∑ j∈M,double h a j)=2*Real.pi at turns
  rw [←id,Finset.sum_pair neq] at turns
  simp only [revenue,Finset.sum_sub_distrib,←Finset.mul_sum] at paths
  norm_num [Price.sharedSlope] at paths exactCap
  linarith only [left,right,paths,exactCap,turns]

end
end DiskCovering.N28.Lower.B18.OwnerCaps
