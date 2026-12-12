module

public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts.Assignments

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeFan.Prices
open DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Charts (CaseAccepted action chartList charts_checked cover moveData raw selected ticket tickets valid_moves)
open Geometry.Basic (length)
open TwoFan.Prices
open scoped BigOperators
noncomputable section

private theorem encode (b : Fin 9→Bool) :
    ∃ m : Fin 512,∀ i,m.val.testBit i.val=b i := by
  let x:=BitVec.ofBoolListLE (List.ofFn b)
  have bound : x.toNat<512 := by simpa only [List.length_ofFn] using x.isLt
  refine ⟨⟨x.toNat,bound⟩,?_⟩
  intro i
  change x.toNat.testBit i.val=b i
  rw [BitVec.testBit_toNat]
  change (BitVec.ofBoolListLE (List.ofFn b)).getLsbD i.val = b i
  have hi : i.val < (List.ofFn b).length := by simpa only [List.length_ofFn] using i.isLt
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_ofFn hi

private theorem budget (S : DiskCovering.N30.Lower.Classification.ThreeFan.Metric) : (required S.r:ℝ)≤∑ i,S.a i := by
  have h:=S.total
  have pi:=Energy.Analytic.GapSimplex.pi_bounds.1
  by_cases hr : S.r=0 <;>
    norm_num [required,hr,TwoFan.Prices.Radial.apertureCap] at h ⊢ <;> linarith only [h,pi]

private theorem raw_distinct (m : Fin 512) :
    raw ⟨m.val,by omega⟩=⟨0,m⟩ := by simp [raw,m.isLt]

private theorem raw_repeat (r : Fin 10) (hr : r≠0) :
    raw ⟨511+r.val,by omega⟩=⟨r,0⟩ := by
  have nz : r.val≠0 := by intro h;apply hr;exact Fin.ext h
  have h : ¬511+r.val<512 := by omega
  simp [raw,h]

private theorem index_inside (S : DiskCovering.N30.Lower.Classification.ThreeFan.Metric) : ∃ k,Inside S (raw k) := by
  classical
  by_cases hr : S.r=0
  · obtain ⟨m,bits⟩:=encode (fun i=>decide ((3/25:ℝ)≤S.a i))
    let B : Box := ⟨0,m⟩
    have ranges (i : Fin 9) : (low B i:ℝ)≤S.a i ∧ S.a i≤(high B i:ℝ) := by
      have ha:=S.bounds i
      have cap : S.a i≤(TwoFan.Prices.Radial.apertureCap:ℝ) := by
        simpa [hr,TwoFan.Prices.Radial.usableCap,TwoFan.Prices.Radial.active,TwoFan.Prices.Radial.group] using ha.2
      by_cases yes : (3/25:ℝ)≤S.a i
      · have bit : m.val.testBit i.val=true := by simpa [yes] using bits i
        simpa [B,low,high,bit] using And.intro yes cap
      · have bit : m.val.testBit i.val=false := by simpa [yes] using bits i
        simpa [B,low,high,bit] using And.intro ha.1 (le_of_not_ge yes)
    refine ⟨⟨m.val,by omega⟩,?_⟩
    rw [raw_distinct]
    refine ⟨hr,ranges,by simpa [hr] using budget S,?_⟩
    intro i
    have square (j : Fin 9) : (low B j:ℝ)^2≤(S.a j)^2 := by
      apply pow_le_pow_left₀ _ (ranges j).1 2
      by_cases b : m.val.testBit j.val=true <;> norm_num [B,low,b]
    have hp := S.angle_price i
    simp only [hr,TwoFan.Prices.Radial.group,ne_self_iff_false,false_and,ite_false] at hp
    change S.g i≤(gapCap B i:ℝ)
    simp only [gapCap,show B.role=0 from rfl,ne_self_iff_false,false_and,ite_false]
    push_cast
    nlinarith only [hp,square i,square (TwoFan.Prices.Radial.next i)]
  · refine ⟨⟨511+S.r.val,by omega⟩,?_⟩
    rw [raw_repeat S.r hr]
    refine ⟨rfl,?_,budget S,?_⟩
    · intro i
      simpa [low,high,hr] using S.bounds i
    · intro i
      have cap:=S.gap_cap i
      by_cases edge : i=TwoFan.Prices.Radial.repeated S.r <;>
        norm_num [gapCap,low,TwoFan.Prices.Radial.gapCap,TwoFan.Prices.cap,hr,edge] at cap ⊢ <;>
          linarith only [cap]

attribute [local irreducible] tickets

/-- Every metric on the 34 original vertices would overpay its 57 unit rods. -/
theorem excluded (S : DiskCovering.N30.Lower.Classification.ThreeFan.Metric) : False := by
  obtain ⟨k,inside⟩:=index_inside S
  have pass : CaseAccepted k := cover k
  by_cases hz : ticket k=0
  · have impossible : (∑ j,high (raw k) j)<required (raw k).role := by
      simpa only [CaseAccepted, ite_eq_left hz] using pass
    have upper:=Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (inside.2.1 j).2)
    have h : (∑ j,(high (raw k) j:ℝ))<(required (raw k).role:ℝ) := by exact_mod_cast impossible
    exact (not_lt_of_ge (inside.2.2.1.trans upper)) h
  · obtain ⟨he,hg,hc,hp⟩:=charts_checked (selected k)
    apply transported S (raw k) inside (moveData (action k)) (valid_moves _)
      (chartList (selected k)) _ _ hc hp
    · rw [he]
      simpa only [CaseAccepted, ite_eq_right hz] using pass
    · rwa [he]

end
end DiskCovering.N30.Lower.Classification.ThreeFan.Prices
