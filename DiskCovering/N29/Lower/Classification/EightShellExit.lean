module

public import DiskCovering.N29.Lower.Classification.EightShellFootprint
public import DiskCovering.N29.Lower.Classification.EightShellPrice
public import DiskCovering.N29.Lower.Classification.EightShellFace
public import DiskCovering.N29.Lower.Classification.HighestOwners

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open scoped Classical BigOperators
noncomputable section
namespace EightPrice
open DiskCovering.N29.Lower.Classification.TenInnerRadial

/-- Sum the same eight scalar estimates on the ten original faces. The
eleven unassigned owners appear exactly once outside the injection image. -/
theorem exclude_ring {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {S : Finset (Fin n)} {D : PhysicalDiagram d mark r} {v o : Fin 8 → Fin n} {a : DiskCovering.N29.Lower.Classification.EightShellCone.AngleBox 8}
    (M : CappedMinimum 29 n r d) (hu : r ≤ (Root.cap:ℝ))
    (hb : (positiveOwners d).card=19)
    (H : DiskCovering.N29.Lower.Classification.EightShellCone.Proper S (positiveOwners d) D.labels.1 v o)
    (G : DiskCovering.N29.Lower.Classification.EightShellCone.Geometry d r v a) : False := by
  let O := positiveOwners d
  let used := Finset.univ.image o
  let δ := fun i => (a i).val
  let area := fun i => radial d (v i)*radial d (v (finRotate 8 i))*Real.sin (δ i)
  have hq : 0 ≤ (q:ℝ) := by norm_num [q]
  have hqr : (q:ℝ)*r ≤ 1 := by norm_num [Root.cap] at hu; norm_num [q]; linarith
  have hloc (i : Fin 8) :
      footprint d (o i)+(gain:ℝ)*δ i-(eta:ℝ)/2*area i ≤ (cap:ℝ) := by
    obtain ⟨x,W,hx,xx,hw,_,hface⟩ := DiskCovering.N29.Lower.Classification.EightShellFace.original (D:=D) H G M.covering i hq hqr
    have h := per_edge (x:=x) (W:=W) (δ:=δ i) (owner_domain M hqr (H.2.2.2.1 i))
      ⟨by linarith [G.2.2.1 i],by linarith [G.2.2.2.1 i]⟩ ⟨hx,hw,hface⟩
    change beta q (radial d (o i))+(gain:ℝ)*δ i-(eta:ℝ)/2*x^2*Real.sin (δ i)<(cap:ℝ) at h
    rw [xx] at h
    dsimp [area,radial,footprint,δ] at *
    linarith only [h]
  have usedSub : used ⊆ O := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact H.2.2.2.1 j
  have hcard : used.card=8 := by
    change (Finset.univ.image o).card=8
    rw [Finset.card_image_of_injective _ H.2.1]
    decide
  have hleft : (O \ used).card=11 := by
    rw [Finset.card_sdiff_of_subset usedSub,hb,hcard]
  have hcost := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hloc i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hcost
  have huSum : (∑ i ∈ used,footprint d i) = ∑ j,footprint d (o j) :=
    Finset.sum_image (fun _ _ _ _ he => H.2.1 he)
  have leftover : (∑ i ∈ O \ used,footprint d i) ≤ 11*(2236/10000:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ O \ used,(2236/10000:ℝ) :=
        Finset.sum_le_sum (fun i hi => other_cap M hqr (Finset.mem_sdiff.mp hi).1)
      _ = _ := by simp [hleft,nsmul_eq_mul]
  have hpartition : (∑ i ∈ O \ used,footprint d i)+(∑ i ∈ used,footprint d i)
      = ∑ i ∈ O,footprint d i := Finset.sum_sdiff usedSub
  have ha : ∑ i,area i ≤ 26 := G.scaled_area (mul_nonneg hq M.covering.1) hqr
  have hang : ∑ i,δ i=2*Real.pi := G.1
  rw [hang] at hcost
  have target := target_sum M hqr
  change Real.pi ≤ ∑ i ∈ O,footprint d i at target
  rw [huSum] at hpartition
  norm_num [gain,eta,cap] at hcost
  linarith only [target,hpartition,leftover,hcost,ha,Real.pi_gt_d4]

end EightPrice

theorem exclude_29_19 {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {Q : Finset (Fin n)} {D : PhysicalDiagram d mark r} (A : Autonomous d mark r D.labels Q)
    (W : CountWindow d r) (M : CappedMinimum 29 n r d) (hu : r ≤ (Root.cap:ℝ))
    (hn : n=29) (hb : (positiveOwners d).card=19) : False := by
  obtain ⟨hQ,hS,hsize,_⟩ := A.highest_identity (D:=D) W M.covering hu (Or.inr ⟨hn,hb⟩)
  have h := A.ten
  have budget := A.attachment_budget.1
  have hq : Q.card=10 := by omega
  obtain ⟨v,o,a,hL,hG⟩ := EightShellCone.original A hu (by omega) (by rw [hS,hsize]) hq
  exact EightPrice.exclude_ring (D:=D) M hu hb hL hG

end
end DiskCovering.N29.Lower.Classification
