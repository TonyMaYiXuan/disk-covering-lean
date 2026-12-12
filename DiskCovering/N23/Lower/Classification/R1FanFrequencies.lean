module

public import DiskCovering.N23.Lower.Classification.R1ThreeFanCount
public import DiskCovering.N23.Lower.Classification.R1OneCapUnitBase

@[expose] public section

/-! Frequency triples for actual positive B14 eight-fan annuli.
The sums count the original shallow vertices.  The no-cap proof consumes
the actual three-cluster exclusion; the one-cap proof consumes the actual
full-wheel positivity theorem.  Neither proof enumerates cyclic words or
asserts that a listed frequency triple is geometrically realizable.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

private theorem fan_frequency_equations
    (hsize : D.centralBoundary.size=8)
    (hpos : ∀ i,0<D.fanLength i) (hle : ∀ i,D.fanLength i≤3) :
    let n₁ := ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=1)).card
    let n₂ := ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=2)).card
    let n₃ := ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=3)).card
    n₁+n₂+n₃=8 ∧ n₁+2*n₂+3*n₃=∑ i,D.fanLength i := by
  dsimp only
  have hpart (i : Fin D.centralBoundary.size) :
      (if D.fanLength i=1 then 1 else 0)+(if D.fanLength i=2 then 1 else 0)+
        (if D.fanLength i=3 then 1 else 0)=1 := by
    have hp:=hpos i
    have hb:=hle i
    split_ifs <;> omega
  have hvalue (i : Fin D.centralBoundary.size) :
      (if D.fanLength i=1 then 1 else 0)+2*(if D.fanLength i=2 then 1 else 0)+
        3*(if D.fanLength i=3 then 1 else 0)=D.fanLength i := by
    have hp:=hpos i
    have hb:=hle i
    split_ifs <;> omega
  have hrefl : Finset.univ = (Finset.univ : Finset (Fin D.centralBoundary.size)) := rfl
  have hp := Finset.sum_congr hrefl (fun i _ => hpart i)
  have hv := Finset.sum_congr hrefl (fun i _ => hvalue i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite,
    Finset.sum_const,nsmul_eq_mul,mul_one,
    Finset.card_univ,Fintype.card_fin,hsize] at hp hv
  exact ⟨hp,hv⟩

/-- No root degree is assumed here.  Positivity is retained explicitly,
so the no-cap result is not silently applied to a repeated-owner fan.
-/
theorem b14_eight_positive_fan_frequencies
    (hB : D.B=14) (hs : D.centralShell.card=8)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (hpos : ∀ i,0<D.fanLength i) :
    let n₁ := ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=1)).card
    let n₂ := ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=2)).card
    let n₃ := ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=3)).card
    (n₁=2 ∧ n₂=6 ∧ n₃=0) ∨
      (n₁=3 ∧ n₂=4 ∧ n₃=1) ∨
      (n₁=4 ∧ n₂=2 ∧ n₃=2) := by
  dsimp only
  have hsize : D.centralBoundary.size=8:=D.centralBoundary_size.trans hs
  have hle (i : Fin D.centralBoundary.size) : D.fanLength i≤3 := by
    have h:=D.fanLength_bound hq i
    simpa only [hB] using h
  obtain ⟨hp,hv⟩:=D.fan_frequency_equations hsize hpos hle
  have hsum:=D.fanLength_sum hq hc
  rw [hB] at hsum
  have hthree:=D.b14_positive_at_most_two_three_fans hB hq hc hpos
  omega

namespace OriginEarStar
variable (S : OriginStar D)
include S

theorem r1_one_cap_eight_wheel_fan_frequencies (C : D.B14Ear)
    (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hd : D.rootDegree=8) :
    let n₁ := ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=1)).card
    let n₂ := ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=2)).card
    let n₃ := ((Finset.univ : Finset (Fin D.centralBoundary.size)).filter
      (fun i=>D.fanLength i=3)).card
    (n₁=3 ∧ n₂=5 ∧ n₃=0) ∨
      (n₁=4 ∧ n₂=3 ∧ n₃=1) ∨
      (n₁=5 ∧ n₂=1 ∧ n₃=2) := by
  dsimp only
  have hsize : D.centralBoundary.size=8:=D.centralBoundary_size.trans hs
  have hpos:=r1_one_cap_eight_wheel_fans_positive D S C hs hz hq hd
  have hle (i : Fin D.centralBoundary.size) : D.fanLength i≤3 := by
    have h:=D.fanLength_bound hq i
    simpa only [C.boundary] using h
  obtain ⟨hp,hv⟩:=D.fan_frequency_equations hsize hpos hle
  have hsum:=C.fanLength_sum hq
  omega

end OriginEarStar

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
