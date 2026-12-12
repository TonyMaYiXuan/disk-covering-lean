module

public import DiskCovering.N30.Lower.Classification.B17Profile.Switch.Sound
meta import DiskCovering.N30.Lower.Classification.B17Profile.Switch.Sound

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Switch.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (chordCapacity flux physical)
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length vsub)

open scoped BigOperators
noncomputable section

private theorem complete : check (t:=seventeen) 22 true ⟨0,2048,0,2048⟩=true := by native_decide

theorem affine_at_check (fine : Bool) (t : Tariff) (weight : 0≤t.angle) (rate : 0<t.m) {k : ℕ}
    (ok : checkAt (fine:=fine) (t:=t) k true ⟨0,Grid.ticks fine,0,Grid.ticks fine⟩=true) {d g A : ℝ} (D : Domain d g A) :
    (t.m:ℝ)*g-(t.b:ℝ)≤A-chordCapacity (t.angle:ℝ) d := by
  let result:= (t.m:ℝ)*g-(t.b:ℝ)≤A-chordCapacity (t.angle:ℝ) d
  let F:=fun r : Strip t fine => Fits r D.a D.b → result
  have localProof (r : Strip t fine) (h : r.ok) : F r:=fun fit => accepted D weight rate r fit h
  have split1 (r : Strip t fine) (l : F {r with A:=smallerA r}) (u : F {r with a:=smallerA r}) : F r := by
    intro fit
    have m : smallerA r≤Grid.ticks fine:=by have h:=fit.a0; have k:=fit.a1; dsimp only [smallerA]; omega
    rcases le_total D.a (Grid.radAt fine (smallerA r):ℝ) with c|c
    · exact l ⟨fit.a0,m,fit.b0,fit.b1,fit.al,c,fit.bl,fit.bu⟩
    · exact u ⟨m,fit.a1,fit.b0,fit.b1,c,fit.au,fit.bl,fit.bu⟩
  have split2 (r : Strip t fine) (l : F {r with B:=smallerB r}) (u : F {r with b:=smallerB r}) : F r := by
    intro fit
    have m : smallerB r≤Grid.ticks fine:=by have h:=fit.b0; have k:=fit.b1; dsimp only [smallerB]; omega
    rcases le_total D.b (Grid.radAt fine (smallerB r):ℝ) with c|c
    · exact l ⟨fit.a0,fit.a1,fit.b0,m,fit.al,fit.au,fit.bl,c⟩
    · exact u ⟨fit.a0,fit.a1,m,fit.b1,fit.al,fit.au,c,fit.bu⟩
  apply descend localProof split1 split2 true _ ok
  constructor
  · exact Nat.zero_le _
  · exact le_rfl
  · exact Nat.zero_le _
  · exact le_rfl
  · simpa [Grid.radAt] using D.a_range.1
  · cases fine <;> norm_num [Grid.radAt,Grid.ticks] <;> linarith only [D.a_range.2,Real.pi_lt_d6]
  · simpa [Grid.radAt] using D.b_range.1
  · cases fine <;> norm_num [Grid.radAt,Grid.ticks] <;> linarith only [D.b_range.2,Real.pi_lt_d6]

theorem affine_of_check (t : Tariff) (weight : 0≤t.angle) (rate : 0<t.m) {k : ℕ}
    (ok : check (t:=t) k true ⟨0,2048,0,2048⟩=true) {d g A : ℝ} (D : Domain d g A) :
    (t.m:ℝ)*g-(t.b:ℝ)≤A-chordCapacity (t.angle:ℝ) d := affine_at_check false t weight rate ok D

theorem affine {d g A : ℝ} (D : Domain d g A) :
    (slope:ℝ)*g-(offset:ℝ)≤A-chordCapacity (1/2) d := by
  simpa [seventeen] using affine_of_check seventeen (by norm_num [seventeen]) (by norm_num [seventeen,slope]) complete D

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def chord (i : Fin D.B) := length (vsub (D.center (D.boundary.owner (D.boundary.next i)))
  (D.center (D.boundary.owner i)))/(2*upperRadius)

theorem boundary_price_at (t : Tariff) (weight : 0≤t.angle) (rate : 0<t.m) {k : ℕ}
    (cert : check (t:=t) k true ⟨0,2048,0,2048⟩=true) (hU : D.rho<upperRadius) :
    (t.m:ℝ)*(2*Real.pi)-(D.B:ℝ)*(t.b:ℝ) ≤
      DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux D/(2*upperRadius^2)-(∑ i,chordCapacity (t.angle:ℝ) (chord D i)) := by
  let p:=fun i => D.center (D.boundary.owner i)
  let g:=fun i => DiskCovering.Geometry.Basic.SignedAngle.value (p i) (p (D.boundary.next i))
  have angle:=DiskCovering.Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one D.boundary D.normalizedCover D.rho_half
  change (∑ i,g i/(2*Real.pi))=1 at angle
  rw [←Finset.sum_div] at angle
  have total : (∑ i,g i)=2*Real.pi:=by
    simpa only [one_mul] using (div_eq_iff (by positivity : 2*Real.pi≠0)).mp angle
  have each (i : Fin D.B) := affine_of_check t weight rate cert (physical D i hU).some
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  change (∑ i,((t.m:ℝ)*g i-(t.b:ℝ))) ≤ ∑ i,(cross (p i) (p (D.boundary.next i))/(2*upperRadius^2)-
    chordCapacity (t.angle:ℝ) (chord D i)) at sum
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,total,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.sum_div] at sum
  exact sum

theorem boundary_price (hU : D.rho<upperRadius) :
    (slope:ℝ)*(2*Real.pi)-(D.B:ℝ)*(offset:ℝ) ≤
      DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux D/(2*upperRadius^2)-(∑ i,chordCapacity (1/2) (chord D i)) := by
  simpa [seventeen] using boundary_price_at D seventeen (by norm_num [seventeen]) (by norm_num [seventeen,slope]) complete hU

end
end DiskCovering.N30.Lower.Classification.B17Profile.Switch.SeventeenProfile
