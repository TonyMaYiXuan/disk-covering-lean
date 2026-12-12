module

public import DiskCovering.N30.Lower.B18.Planar.ProtectedPair
public import DiskCovering.N30.Lower.B18.Lenses.Offer

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Planar.Deep.B18Actual.DeepAngles
open Root (radius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (dot dot_le_length_mul length vsub)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi Lenses.B18Actual.PairLens Lenses.Pair.B18Actual.PairLens Lenses.B18Actual.LensGrid Lenses.Grid.B18Actual.LensGrid DiskCovering.N30.Lower.B18.Planar.B18Actual.ProtectedPair

def cap (near : Bool) := if near then nearRadius else farRadius
def projection (a : Nat) := (allowance a 500 3).lower-2*upperRadiusQ
def cosineBound (k : Nat) := ((sample (2*k)).cosHi:ℚ)/unit
def check (a : Nat) (near : Bool) (w : Nat) :=
  decide (a≤226) && checked (allowance a 500 3) && decide
    (w=501 ∨ (0<projection a ∧ (if w=0 then cap near<projection a else
      w≤250 ∧ (w=250 ∨ (0≤cosineBound w ∧ cosineBound w*cap near<projection a)))))

noncomputable section
private theorem projection_eq (m : ℝ) (z : Point) :
    (localPoint m z).1=dot (boundaryPoint m) z := by
  dsimp [localPoint,rotatePoint,boundaryPoint,dot]
  rw [mul_neg,Real.cos_neg,Real.sin_neg];ring

/-- The axial projection is bought once from the actual three-leg lens.
The additional two legs lead to the same original deep site. -/
theorem axial {a : Nat} (small : a≤226) (ok : checked (allowance a 500 3)=true)
    (s z : Point) (m t : ℝ) (atShell : At s m t (3*upperRadius))
    (lo : (turn a:ℝ)≤t) (hi : t≤1/4) (dist : length (vsub s z)≤2*upperRadius) :
    (projection a:ℝ)≤dot (boundaryPoint m) z := by
  let c:=quotation a 500 3
  have actual : Inside (localPoint m s).1 (localPoint m s).2 (cosine t) (sine t) c.probe.radius:=by
    have r : (c.probe.radius:ℝ)=3*upperRadius:=by norm_num [c,quotation,allowance,rad,unit,upperRadius,upperRadiusQ]
    rw [r];exact atShell
  have quarter : (c.direction:ℝ)=1/4:=by norm_num [c,quotation,turn]
  have h:=c.sound (Lenses.B18Actual.LensGrid.valid a 500 3 (by omega) (by decide) ok) lo hi quarter.le le_rfl actual
  have pi : 2*Real.pi*(1/4:ℝ)=Real.pi/2:=by ring
  simp only [sine,cosine,pi,Real.sin_pi_div_two,Real.cos_pi_div_two,one_mul,zero_mul,add_zero,projection_eq] at h
  have hprod:=dot_le_length_mul (boundaryPoint m) (vsub s z)
  have unitLen : length (boundaryPoint m)=1:=by rw [length,boundaryPoint_sqNorm,Real.sqrt_one]
  rw [unitLen,one_mul] at hprod
  have diff : dot (boundaryPoint m) (vsub s z)=dot (boundaryPoint m) s-dot (boundaryPoint m) z:=by dsimp [dot,vsub];ring
  rw [diff] at hprod
  change (((allowance a 500 3).lower-2*upperRadiusQ:ℚ):ℝ)≤_
  push_cast
  change ((allowance a 500 3).lower:ℝ)≤_ at h
  change length (vsub s z)≤2*(upperRadiusQ:ℝ) at dist
  linarith only [h,hprod,dist]

private theorem max_bound {w : Nat} (limit : w≤250) :
    Real.cos (2*Real.pi*((w:ℝ)/1000))≤(cosineBound w:ℝ) := by
  have q:=of_decide_eq_true (Lenses.Grid.B18Actual.LensGrid.paid ⟨2*w,by omega⟩)
  have pos : (0:ℚ)≤turn (2*w):=by unfold turn;positivity
  have ceil : turn (2*w)≤(1:ℚ):=by unfold turn;have v : (w:ℚ)≤250:=(by exact_mod_cast limit);push_cast;linarith
  have c:=Exact.Interval.RationalTrig.cosTurn_enclosed (turn (2*w)) ⟨pos,ceil⟩
  have l : min 1 ((Exact.Interval.RationalTrig.cosTurnBounds (turn (2*w))).2:ℝ)≤(cosineBound w:ℝ):=by exact_mod_cast q.2.2
  have t : ((turn (2*w):ℚ):ℝ)=(w:ℝ)/1000:=by unfold turn;push_cast;ring
  rw [←t];exact (le_min (Real.cos_le_one _) c.2).trans l

private theorem choose_turn (d : ℝ) : ∃n : Int,|d-n|≤1/2 ∧
    Real.cos (2*Real.pi*|d-n|)=Real.cos (2*Real.pi*d) := by
  let n : Int:=⌊d+1/2⌋
  have x : (n:ℝ)≤d+1/2:=Int.floor_le _
  have y : d+1/2<(n:ℝ)+1:=Int.lt_floor_add_one _
  refine ⟨n,abs_le.mpr ⟨by linarith only [x],by linarith only [y]⟩,?_⟩
  rw [show 2*Real.pi*|d-n|=|2*Real.pi*(d-n)| by rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)],
    Real.cos_abs,show 2*Real.pi*(d-n)=2*Real.pi*d+((-n:Int):ℝ)*(2*Real.pi) by push_cast;ring,
    Real.cos_add_int_mul_two_pi]

theorem direction {a w : Nat} {near : Bool} (ok : check a near w=true) (active : w≠501)
    (z : Point) (m : ℝ) (bound : length z≤(cap near:ℝ))
    (recv : (projection a:ℝ)≤dot (boundaryPoint m) z) :
    0<w ∧ ∃k : Int,|m-DiskCovering.Geometry.CentralPatch.DiskRayCone.center z-k|≤(w:ℝ)/1000 ∧ |m-DiskCovering.Geometry.CentralPatch.DiskRayCone.center z-k|<1/4 := by
  obtain ⟨_,h⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨positive,info⟩:=(of_decide_eq_true h).resolve_left active
  have pos : (0:ℝ)<projection a:=by exact_mod_cast positive
  have unitLen : length (boundaryPoint m)=1:=by rw [length,boundaryPoint_sqNorm,Real.sqrt_one]
  have atMost:=dot_le_length_mul (boundaryPoint m) z
  rw [unitLen,one_mul] at atMost
  have zpos:=pos.trans_le (recv.trans atMost)
  by_cases zero : w=0
  · rw [ite_eq_left zero] at info
    have dead : (cap near:ℝ)<(projection a:ℝ):=by exact_mod_cast info
    exact (not_lt_of_ge (recv.trans (atMost.trans bound)) dead).elim
  rw [ite_eq_right zero] at info
  obtain ⟨lim,pay⟩:=info
  have view : boundaryPoint m=DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint 1 (2*Real.pi*m):=by simp [DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint,boundaryPoint]
  have phi : 2*Real.pi*DiskCovering.Geometry.CentralPatch.DiskRayCone.center z=DiskCovering.Geometry.CentralPatch.DiskRayCone.phase z:=by unfold DiskCovering.Geometry.CentralPatch.DiskRayCone.center;field_simp
  have dotValue : dot (boundaryPoint m) z=length z*Real.cos (2*Real.pi*(m-DiskCovering.Geometry.CentralPatch.DiskRayCone.center z)):=by
    conv_lhs => rw [view,DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_rep z zpos,DiskCovering.Geometry.Wheel.PolarChordDistance.dot_polarPoint]
    rw [mul_sub,phi,one_mul,←Real.cos_neg,neg_sub]
  let d:=m-DiskCovering.Geometry.CentralPatch.DiskRayCone.center z
  obtain ⟨k,half,cosEq⟩:=choose_turn d
  change Real.cos (2*Real.pi*|d-k|)=Real.cos (2*Real.pi*d) at cosEq
  have forced : (projection a:ℝ)≤length z*Real.cos (2*Real.pi*|d-k|):=by rw [cosEq];exact recv.trans_eq dotValue
  have quarter : |d-k|<1/4:=by
    by_contra! far
    have monotone:=Exact.Interval.UnitTurnCosine.antitone_half (by norm_num : (0:ℝ)≤1/4) far half
    rw [show 2*Real.pi*(1/4:ℝ)=Real.pi/2 by ring,Real.cos_pi_div_two] at monotone
    exact (not_lt_of_ge (forced.trans (mul_nonpos_of_nonneg_of_nonpos zpos.le monotone)) pos)
  refine ⟨Nat.pos_of_ne_zero zero,k,?_,quarter⟩
  rcases pay with same|⟨sign,signed⟩
  · subst w;norm_num;linarith only [quarter]
  · by_contra! wide
    have mono:=Exact.Interval.UnitTurnCosine.antitone_half (show 0≤(w:ℝ)/1000 by positivity) wide.le half
    have c:=mul_le_mul_of_nonneg_left (mono.trans (max_bound lim)) zpos.le
    have nn : (0:ℝ)≤cosineBound w:=by exact_mod_cast sign
    have e:=mul_le_mul_of_nonneg_right bound nn
    have strict : (cosineBound w:ℝ)*(cap near:ℝ)<(projection a:ℝ):=by exact_mod_cast signed
    linarith only [c,e,strict,forced]

/-- The representative differences of any two rays in a common cone can
miss an open interval, even if the chosen ordered pair crosses the seam. -/
theorem pair_gap {a b s t x : ℝ} {i j : Int}
    (A : |a-x-i|≤s) (B : |b-x-j|≤t) (lo : s+t<b-a) (hi : b-a<1-s-t) : False := by
  obtain ⟨al,ah⟩:=abs_le.mp A;obtain ⟨bl,bh⟩:=abs_le.mp B
  have first : (0:ℝ)<(j:ℝ)-i:=by linarith only [lo,ah,bl,al,bh]
  have second : (j:ℝ)-i<1:=by linarith only [hi,ah,bl,al,bh]
  have l : (0:Int)<j-i:=by exact_mod_cast first
  have r : j-i<1:=by exact_mod_cast second
  omega

theorem triple_gap {a b c x : ℝ} {i j k : Int}
    (A : |a-x-i|<1/4) (B : |b-x-j|<1/4) (C : |c-x-k|<1/4)
    (ab : b-a<1/2) (bc : c-b<1/2) (ca : a+1-c<1/2) : False := by
  obtain ⟨al,ah⟩:=abs_lt.mp A;obtain ⟨bl,bh⟩:=abs_lt.mp B;obtain ⟨cl,ch⟩:=abs_lt.mp C
  have I : (j:ℝ)-i<1:=by linarith only [ab,bl,ah]
  have J : (k:ℝ)-j<1:=by linarith only [bc,cl,bh]
  have K : (i:ℝ)-k<0:=by linarith only [ca,al,ch]
  have u : j-i<1:=by exact_mod_cast I
  have v : k-j<1:=by exact_mod_cast J
  have w : i-k<0:=by exact_mod_cast K
  omega

end
end DiskCovering.N30.Lower.B18.Planar.Deep.B18Actual.DeepAngles
