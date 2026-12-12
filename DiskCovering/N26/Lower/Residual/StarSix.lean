module

public import DiskCovering.N26.Lower.Residual.StarSixBudget
public import DiskCovering.N26.Lower.Residual.StarSixData

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.Six
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Basic (length length_nonneg length_sq)
open Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Minimality Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.Basic.VectorAngle DiskCovering.N26.Lower.Residual.ShellTurns DiskCovering.N26.Lower.Residual.Star.Envelope
open scoped Classical BigOperators
noncomputable section

variable {D : RadialStrictVoronoiCover 26 workingUpper} (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

private theorem limit_sum (r : Row) {z : Fin D.m} {m : Finset (Fin C.cycle.length)}
    (bind : m.image C.cycle.vertex=neighbors D.center z) (six : m.card=6)
    (eight : C.cycle.length=8) :
    (∑ i,(r.limit (nearFlag C z i):ℝ))=6*(r.near:ℝ)+2*(r.far:ℝ) := by
  have test (i : Fin C.cycle.length) : C.cycle.vertex i∈neighbors D.center z ↔ i∈m := by
    rw [←bind]
    constructor
    · intro hf
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hf
      exact C.cycle.vertex_injective he ▸ hj
    · exact Finset.mem_image_of_mem _
  have h1 : (∑ i∈m,(r.limit (nearFlag C z i):ℝ))=6*(r.near:ℝ) := by
    calc
      _=∑ _i∈m,(r.near:ℝ) := Finset.sum_congr rfl (fun i hi => by simp [nearFlag,test i,hi,Row.limit])
      _=_ := by simp [six]
  have rest : (Finset.univ \ m).card=2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ m),Finset.card_univ,Fintype.card_fin]
    omega
  have h2 : (∑ i∈Finset.univ \ m,(r.limit (nearFlag C z i):ℝ))=2*(r.far:ℝ) := by
    calc
      _=∑ _i∈Finset.univ \ m,(r.far:ℝ) := Finset.sum_congr rfl
        (fun i hi => by simp [nearFlag,test i,(Finset.mem_sdiff.mp hi).2,Row.limit])
      _=_ := by simp [rest]
  have s := Finset.sum_sdiff (f:=fun i => (r.limit (nearFlag C z i):ℝ)) (Finset.subset_univ m)
  linarith only [s,h1,h2]

private theorem ordinary_sources {r : Row} {z : Fin D.m} (hz : deepSites D.center={z})
    (hx : length (scaledSite D.center z)∈Set.Icc (r.lo:ℝ) (r.hi:ℝ))
    (bounds : ∀ a : Association,a.X∈Set.Icc (r.lo:ℝ) (r.hi:ℝ) → r.value a≤(r.limit a.near:ℝ))
    (i : Fin C.cycle.length) (d : Bool) :
    let j := shellSlot C i d
    angle (witness C i) (site C j)+r.charge C z j+r.owner (ownerRadius (D:=D) (ownerLabel C i))
      ≤(r.limit (nearFlag C z j):ℝ) := by
  have row := bounds (originalAssociation C hz i d) hx
  dsimp only [Row.value,Row.star,originalAssociation,Row.charge,Row.mass,deepDist,shellRadius,nearFlag] at row ⊢
  rw [length_sq] at row
  simpa only [decide_eq_true_eq,add_assoc] using row

theorem six_distinct_impossible (hm : D.m=26) (hb : D.B=17) {z : Fin D.m}
    (hz : deepSites D.center={z}) (shell : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (six : (neighbors D.center z).card=6) (distinct : (used (ownerLabel C)).card=8) : False := by
  have eight := ((shell_cases C hm).2.2.2 hb).1
  obtain ⟨m,bind,_,_,_⟩ := seventeen_deep_mask D le_rfl C z eight hz shell
  have card : m.card=6 := by rw [←bind,Finset.card_image_of_injective _ C.cycle.vertex_injective] at six; exact six
  have near : neighbors D.center z⊆Finset.univ.image C.cycle.vertex := by
    rw [←bind]; exact Finset.image_subset_image (Finset.subset_univ m)
  let X := length (scaledSite D.center z)
  have hX : X≤(E:ℝ) := (deep_radius D le_rfl hz).trans (by norm_num [E,workingUpper])
  obtain ⟨j,hx⟩ := Data.slice (length_nonneg _) hX
  let r := Data.row j
  obtain ⟨hp,gap,unused,bounds⟩ := r.local_bounds (Data.accepted j)
  let O := ownerLabel C
  let pc := fun o : Fin D.B => r.owner (ownerRadius (D:=D) o)
  let H := fun i : Fin C.cycle.length => (r.limit (nearFlag C z i):ℝ)
  have total := all_lower C r hp hz shell near hx
  have L := limit_sum C r bind card eight
  have mult (o : Fin D.B) (ho : o∈used O) : multiplicity O o=1 := by
    have rest := Finset.sum_le_sum (s:=(used O).erase o) (fun a ha =>
      Nat.succ_le_of_lt (mult_pos O (Finset.mem_of_mem_erase ha)))
    have eq := Finset.sum_erase_add (s:=used O) (multiplicity O) ho
    rw [summed_mult, Fintype.card_fin] at eq
    have c : (used O).card=8 := distinct
    have count : ((used O).erase o).card=7 := by rw [Finset.card_erase_of_mem ho,c]
    have lo : 7≤∑ a∈(used O).erase o,multiplicity O a := by
      calc
        7 = ∑ _a∈(used O).erase o,(1:ℕ) := by simp [count]
        _ ≤ _ := rest
    have pos := mult_pos O ho
    omega
  have own : (∑ i,pc (O i))=∑ o∈used O,pc o := by
    rw [group O]
    exact Finset.sum_congr rfl (fun o ho => by rw [mult o ho,one_nsmul])
  have each (i : Fin C.cycle.length) :
      (angle (witness C i) (site C i)+angle (witness C i) (site C (finRotate _ i)))+
      (r.charge C z i+r.charge C z (finRotate _ i))+2*pc (O i)≤H i+H (finRotate _ i) := by
    have l := ordinary_sources C hz hx bounds i false
    have h := ordinary_sources C hz hx bounds i true
    simp only [shellSlot,Bool.false_eq_true,ite_false,ite_true] at l h
    dsimp only [H,pc,O]
    linarith only [l,h]
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Equiv.sum_comp,own] at sum
  have fund := endpoint_winding C
  rw [Finset.sum_add_distrib] at fund
  change (∑ i,H i)=_ at L
  rw [L] at sum
  have un : (∑ o∈Finset.univ \ used O,pc o)≤9*(r.unused:ℝ) := by
    calc
      _≤∑ _o∈Finset.univ \ used O,(r.unused:ℝ) :=
        Finset.sum_le_sum (fun o _ => unused _ (original_owner_range (D:=D) o))
      _=_ := by simp [Finset.card_sdiff_of_subset (Finset.subset_univ (used O)),O,distinct,hb]
  have os := Finset.sum_sdiff (f:=pc) (Finset.subset_univ (used O))
  change _≤(∑ o,pc o)+_ at total
  have rpos : (0:ℝ)≤∑ i,(r.w i:ℝ) := Finset.sum_nonneg (fun i _ => by exact_mod_cast hp.2.2.2.2.2.2.1 i)
  have ppos : (0:ℝ)≤r.p := by exact_mod_cast hp.2.2.2.2.1
  have mpos : (0:ℝ)≤r.μ := by exact_mod_cast hp.2.2.2.2.2.1
  have tpos : (0:ℝ)≤r.total := by unfold Row.total; push_cast; linarith
  have raw : 6*(r.near:ℝ)+2*(r.far:ℝ)+9*(r.unused:ℝ)<(Row.piLo:ℝ)*(r.total:ℝ) := by exact_mod_cast gap
  have final := raw.trans_le (mul_le_mul_of_nonneg_right
    (show (Row.piLo:ℝ)≤Real.pi by norm_num [Row.piLo]; linarith only [Real.pi_gt_d20]) tpos)
  unfold Row.total at final
  push_cast at final
  nlinarith only [fund,sum,un,os,total,final]

end
end DiskCovering.N26.Lower.Residual.Star.Six
