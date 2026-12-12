module

public import DiskCovering.N23.Lower.Classification.R1SevenChargeExclusion
public import DiskCovering.N23.Lower.Geometry.EightPatchPortPriceInput

@[expose] public section

/-! Complete exclusion of the C8, four-patch, zero-repeat parent.
Each whole original patch is merged once with the true rim selected by
each of its two original mates. The sum of the left sides is exactly
three: twice the original root-star turn plus the full original rim.
The mate permutation and the within-face flip preserve the same eight
physical arc sum. No N/P word, ear fan sum or cap arrangement is chosen.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open Root (gapCap)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

namespace AllPatchPorts

theorem not_normal (hn : Fintype.card (NormalFace D S)=0) (f : Face D S) :
    ¬normal D S f := by
  intro hf
  have hc:=Finset.card_pos.mpr
    (show (Finset.univ : Finset (NormalFace D S)).Nonempty from
      ⟨⟨f,hf⟩,Finset.mem_univ _⟩)
  have hb : (0 : ℕ)<0 := by simpa only [Finset.card_univ,hn] using hc
  omega

/-- Original subtype labels only; no geometric points are moved. -/
def faceEquiv (hn : Fintype.card (NormalFace D S)=0) : PatchFace D S≃Face D S where
  toFun:=Subtype.val
  invFun:=fun f=>⟨f,not_normal D S hn f⟩
  left_inv:=by intro f;apply Subtype.ext;rfl
  right_inv:=by intro f;rfl

def portEquiv (hn : Fintype.card (NormalFace D S)=0) :
    (PatchFace D S×Fin 2)≃Port D S:=
  Equiv.prodCongr (faceEquiv D S hn) (Equiv.refl (Fin 2))

def flip : Fin 2≃Fin 2:=Equiv.swap 0 1

theorem flip_ne (j : Fin 2) : j≠flip j := by
  fin_cases j <;> decide

theorem mate_sum (hn : Fintype.card (NormalFace D S)=0) (w : Port D S→ℝ) :
    (∑ p : PatchFace D S×Fin 2,w (mate D S (p.1.val,p.2)))=
      ∑ p : PatchFace D S×Fin 2,w (p.1.val,p.2) := by
  calc
    _=∑ q : Port D S,w (mate D S q) :=
      Equiv.sum_comp (portEquiv D S hn) (fun q=>w (mate D S q))
    _=∑ q : Port D S,w q:=Equiv.sum_comp (mate D S) w
    _=_:=(Equiv.sum_comp (portEquiv D S hn) w).symm

theorem flip_sum (w : Port D S→ℝ) :
    (∑ p : PatchFace D S×Fin 2,w (p.1.val,flip p.2))=
      ∑ p : PatchFace D S×Fin 2,w (p.1.val,p.2) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f _
  simp only [Fin.sum_univ_two,show flip 0=1 by decide,show flip 1=0 by decide]
  ring

theorem charge_sum (hn : Fintype.card (NormalFace D S)=0) (w : Charge D S→ℝ) :
    (∑ c : Charge D S,w c)=∑ p : PatchFace D S×Fin 2,w (.inr p) := by
  rw [Fintype.sum_sum_type]
  have hz : (∑ n : NormalFace D S,w (.inl n))=0 := by
    apply Finset.sum_eq_zero
    intro n _
    exact (not_normal D S hn n.val n.property).elim
  rw [hz,zero_add]

theorem patch_turn_sum (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=0) :
    (∑ f : PatchFace D S,edgeTurn D S f.val)=1 :=
  (Equiv.sum_comp (faceEquiv D S hn) (edgeTurn D S)).trans (edgeTurn_sum D S hz)

theorem patch_rim_turn_sum (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=0)
    (hshort : ∀ f : PatchFace D S,ShortPatch D S hz f) :
    (∑ p : PatchFace D S×Fin 2,rimTurn D (portEdge D S hz p.1.val p.2))=1 := by
  rw [Fintype.sum_prod_type]
  have he : (∑ f : PatchFace D S,∑ j : Fin 2,rimTurn D (portEdge D S hz f.val j))=
      ∑ f : PatchFace D S,edgeTurn D S f.val := by
    apply Finset.sum_congr rfl
    intro f _
    exact (short_patch_edgeTurn_sum D S hz f (hshort f)).symm
  exact he.trans (patch_turn_sum D S hz hn)

/-- The original signed demand is three, before any angle is replaced
by an unsigned capacity. Both original endpoints of every P are used.
-/
theorem capacity_demand (hz : ShellNeighbors D S)
    (hn : Fintype.card (NormalFace D S)=0)
    (hshort : ∀ f : PatchFace D S,ShortPatch D S hz f) :
    3≤∑ p : PatchFace D S×Fin 2,
      DiskCovering.N23.Lower.Geometry.RimPatchTurnGeometry.capacity (portArc D S hz (mate D S (p.1.val,p.2)))
        (pairedArc D S hz (p.1.val,flip p.2)) := by
  have h:=Finset.sum_le_sum (s:=(Finset.univ : Finset (PatchFace D S×Fin 2)))
    (fun p _=>patch_mate_rim_turn_bound D S hz p.1 p.2 (flip p.2) (flip_ne p.2))
  rw [Finset.sum_add_distrib] at h
  have hp : (∑ p : PatchFace D S×Fin 2,edgeTurn D S p.1.val)=2 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [←Finset.mul_sum,patch_turn_sum D S hz hn]
    norm_num
  have hr : (∑ p : PatchFace D S×Fin 2,
      rimTurn D (portEdge D S hz (mate D S (p.1.val,p.2)).1
        (mate D S (p.1.val,p.2)).2))=1 := by
    rw [mate_sum D S hn (fun q=>rimTurn D (portEdge D S hz q.1 q.2))]
    exact patch_rim_turn_sum D S hz hn hshort
  rw [hp,hr] at h
  simpa only [show (2 : ℝ)+1=3 by norm_num] using h

theorem raw_arc_resource (hz : ShellNeighbors D S)
    (hB : D.B=14) (hn : Fintype.card (NormalFace D S)=0)
    (hc : Fintype.card (Charge D S)=8) (hinj : Function.Injective D.supportOwner) :
    1-6*(gapCap : ℝ)≤∑ p : PatchFace D S×Fin 2,portArc D S hz (p.1.val,p.2) := by
  have h:=charged_deficit D S hz hinj
  rw [hB] at h
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,hc,
    nsmul_eq_mul,Nat.cast_ofNat] at h
  rw [charge_sum D S hn (fun c=>(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c))] at h
  change 8*(gapCap : ℝ)-(∑ p : PatchFace D S×Fin 2,portArc D S hz (p.1.val,p.2))≤
    14*(gapCap : ℝ)-1 at h
  linarith only [h]

/-- Actual mate and flip permutation identities preserve both resource
sums. A paired endpoint can only increase the second sum.
-/
theorem paired_resources (hz : ShellNeighbors D S)
    (hB : D.B=14) (hn : Fintype.card (NormalFace D S)=0)
    (hc : Fintype.card (Charge D S)=8) (hinj : Function.Injective D.supportOwner) :
    (1-6*(gapCap : ℝ)≤∑ p : PatchFace D S×Fin 2,
      portArc D S hz (mate D S (p.1.val,p.2))) ∧
    (1-6*(gapCap : ℝ)≤∑ p : PatchFace D S×Fin 2,
      pairedArc D S hz (p.1.val,flip p.2)) := by
  have hraw:=raw_arc_resource D S hz hB hn hc hinj
  constructor
  · simpa only [mate_sum D S hn (portArc D S hz)] using hraw
  · have hsum:=Finset.sum_le_sum (s:=(Finset.univ : Finset (PatchFace D S×Fin 2)))
      (fun p _=>show portArc D S hz (p.1.val,flip p.2)≤
        pairedArc D S hz (p.1.val,flip p.2) from le_max_left _ _)
    rw [flip_sum D S (portArc D S hz)] at hsum
    exact hraw.trans hsum

end AllPatchPorts

/-- Entire four-patch, zero-repeat R1 domain, with any allowed cap
count and any actual original fan lengths. The C8/all-short properties
are produced internally from the same original strict cover.
-/
theorem r1_four_patch_zero_repeat_impossible
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hr : D.centralAngularCycle.repeatedOwners.card=0)
    (hp : Fintype.card (PatchFace D S)=4) : False := by
  let hz:=single_deep_shell_neighbors D S hd
  have hc:=r1_charge_count_eq_eight D S hB hs hd hq
  have hn : Fintype.card (NormalFace D S)=0 := by
    have hh:=charge_card D S
    omega
  have hports : Fintype.card (PatchFace D S×Fin 2)=8 := by
    rw [Fintype.card_prod,Fintype.card_fin,hp]
  have hinj:=D.b14_support_injective_of_repeat_zero hB hq hr
  have hresource:=AllPatchPorts.paired_resources D S hz hB hn hc hinj
  have hbound:=DiskCovering.N23.Lower.Geometry.EightPatchPortPriceInput.sum_strict hports
    (fun p : PatchFace D S×Fin 2=>portArc D S hz (mate D S (p.1.val,p.2)))
    (fun p : PatchFace D S×Fin 2=>pairedArc D S hz (p.1.val,AllPatchPorts.flip p.2))
    (fun p=>portArc_mem D S hz _) (fun p=>pairedArc_mem D S hz _)
    hresource.1 hresource.2
  have hdemand:=AllPatchPorts.capacity_demand D S hz hn
    (r1_all_patches_short D S hB hs hd hq)
  exact (not_lt_of_ge hdemand) hbound

theorem r1_zero_repeat_patch_count_le_three
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hr : D.centralAngularCycle.repeatedOwners.card=0) :
    Fintype.card (PatchFace D S)≤3 := by
  have hc:=r1_charge_count_eq_eight D S hB hs hd hq
  have hcount:=charge_card D S
  by_contra hnot
  have hp : Fintype.card (PatchFace D S)=4:=by omega
  exact r1_four_patch_zero_repeat_impossible D S hB hs hd hq hr hp

include S in
theorem r1_zero_repeat_root_degree_ge_five
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hd : D.centralDeep.card=1) (hq : D.outsideCentral.card=0)
    (hr : D.centralAngularCycle.repeatedOwners.card=0) : 5≤D.rootDegree := by
  have hp:=r1_zero_repeat_patch_count_le_three D S hB hs hd hq hr
  have hc:=r1_charge_count_eq_eight D S hB hs hd hq
  have hm:=r1_full_charge_degree_patch_identity D S hd hc
  omega

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
