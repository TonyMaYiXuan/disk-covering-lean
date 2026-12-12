module

public import DiskCovering.N30.Lower.Classification.B17Profile.Annulus

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Switch.SeventeenProfile
open Root (upperRadiusQ)
open DiskCovering.Geometry.Basic (cross dot sqNorm)
open DiskCovering.Geometry.Rod (orient)

noncomputable section

def q : ℚ := 1/upperRadiusQ

/-- The two free angles are the half-chord arcsine and the unsigned
inclination of its perpendicular at the original outer switch. -/
structure Domain (d g area : ℝ) where
  a : ℝ
  b : ℝ
  h : ℝ
  product : ℝ
  a_range : a∈Set.Icc 0 (Real.pi/2)
  b_range : b∈Set.Icc 0 (Real.pi/2)
  g_range : g∈Set.Icc 0 (1/2)
  d_eq : d=Real.sin a
  h_nonneg : 0≤h
  h_upper : h≤(q:ℝ)*Real.cos b
  h_lower : (q:ℝ)*Real.cos b-Real.cos a≤h
  wall_quadratic : 4*d*(d+(q:ℝ)*Real.sin b)≤((q:ℝ)*Real.cos b)^2
  wall_linear : d*(d+(q:ℝ)*Real.sin b)≤((q:ℝ)*Real.cos b)*Real.cos a
  product_pos : 0<product
  sine : product*Real.sin g=2*d*h
  cosine : product*Real.cos g=h^2+((q:ℝ)*Real.sin b)^2-d^2
  area_eq : area=d*h

private theorem acute_polar {w C Q : ℝ} (w0 : 0≤w) (c0 : 0≤C) (q0 : 0<Q)
    (unit : w^2+C^2=Q^2) :
    ∃ b∈Set.Icc 0 (Real.pi/2),w=Q*Real.sin b ∧ C=Q*Real.cos b := by
  have wq : w≤Q := by nlinarith only [unit,sq_nonneg C,w0,q0]
  let b:=Real.arcsin (w/Q)
  have b0 : 0≤b:=Real.arcsin_nonneg.mpr (div_nonneg w0 q0.le)
  have bc : b≤Real.pi/2:=Real.arcsin_le_pi_div_two _
  have sin : Real.sin b=w/Q:=Real.sin_arcsin
    (by have := div_nonneg w0 q0.le; linarith) ((div_le_one q0).mpr wq)
  have we : w=Q*Real.sin b:=by rw [sin]; field_simp
  have csign : 0≤Q*Real.cos b:=mul_nonneg q0.le (Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos],bc⟩)
  refine ⟨b,⟨b0,bc⟩,we,?_⟩
  apply (sq_eq_sq₀ c0 csign).mp
  rw [we] at unit
  linear_combination unit-Q^2*(Real.sin_sq_add_cos_sq b)

def Domain.floorRadius {d g A : ℝ} (S : Domain d g A) := S.h^2+((q:ℝ)*Real.sin S.b-d)^2

def Domain.peakRadius {d g A : ℝ} (S : Domain d g A) := S.h^2+((q:ℝ)*Real.sin S.b+d)^2

theorem located_pair_axis (a b s : Point) (g L d : ℝ)
    (align : b.1-a.1=2*d) (same : b.2=a.2) (dp : 0<d)
    (wallA : sqNorm a+sqDist s a≤(q:ℝ)^2) (wallB : sqNorm b+sqDist s a≤(q:ℝ)^2)
    (rod : sqDist s a≤1) (equid : sqDist s a=sqDist s b)
    (norm : sqNorm s=(q:ℝ)^2) (sy : s.2<0) (pos : 0<cross a b)
    (hL : 0<L) (hs : L*Real.sin g=cross a b) (hc : L*Real.cos g=dot a b)
    (hg : g∈Set.Icc 0 (1/2)) : ∃ S : Domain d g (cross a b/2),S.floorRadius≤sqNorm a ∧ S.floorRadius≤sqNorm b ∧
      ((S.floorRadius=sqNorm a ∧ S.peakRadius=sqNorm b) ∨ (S.floorRadius=sqNorm b ∧ S.peakRadius=sqNorm a)) := by
  let x:=s.1
  let h:=-a.2
  let C:=-s.2
  let t:=C-h
  let w:=|x|
  have mid : s.1=(a.1+b.1)/2 := by
    dsimp only [sqDist] at equid
    rw [same] at equid
    have E : (b.1-a.1)*(2*s.1-a.1-b.1)=0 := by
      linarith only [equid]
    have F:=(mul_eq_zero.mp E).resolve_left (by linarith)
    linarith
  have p₁ : a.1=x-d:=by dsimp only [x]; linarith
  have p₂ : b.1=x+d:=by dsimp only [x]; linarith
  have orient : cross a b=2*d*h:=by
    dsimp only [cross,h]; rw [p₁,p₂,same]; ring
  have gram : dot a b=h^2+w^2-d^2:=by
    dsimp only [dot,h,w]; rw [p₁,p₂,same,sq_abs]; ring
  have normP : w^2+C^2=(q:ℝ)^2:=by simpa [w,x,C,sqNorm,sq_abs] using norm
  have dist : sqDist s a=t^2+d^2:=by
    change (x-a.1)^2+(s.2-a.2)^2=_
    rw [p₁]; dsimp only [t,C,h]; ring
  have wa : h^2+(x-d)^2+(t^2+d^2)≤(q:ℝ)^2 := by
    rw [←dist]; dsimp only [sqNorm] at wallA
    rw [p₁] at wallA; dsimp only [h]; linarith only [wallA]
  have wb : h^2+(x+d)^2+(t^2+d^2)≤(q:ℝ)^2 := by
    rw [←dist]; dsimp only [sqNorm] at wallB
    rw [p₂,same] at wallB; dsimp only [h]; linarith only [wallB]
  have hpos : 0<h:=by rw [orient] at pos; exact pos_of_mul_pos_right pos (by positivity)
  have budget : d*(d+w)≤h*t:=by
    change |x|^2+C^2=(q:ℝ)^2 at normP
    rw [sq_abs] at normP
    dsimp only [t] at wa wb ⊢
    by_cases sign : 0≤x
    · dsimp only [w]; rw [abs_of_nonneg sign]; linarith only [wb,normP]
    · dsimp only [w]; rw [abs_of_neg (lt_of_not_ge sign)]; linarith only [wa,normP]
  have ne : 0≤d*(d+w):=mul_nonneg dp.le (add_nonneg dp.le (abs_nonneg _))
  have t0 : 0≤t:=nonneg_of_mul_nonneg_right (ne.trans budget) hpos
  have c0 : 0≤C:=by dsimp only [C]; linarith
  obtain ⟨β,hβ,sw,cw⟩:=acute_polar (abs_nonneg _) c0 (by norm_num [q,upperRadiusQ]) normP
  have sum : t+h=C:=by dsimp only [t]; ring
  rw [dist] at rod
  have d1 : d≤1:=by nlinarith only [rod,sq_nonneg t,dp]
  let α:=Real.arcsin d
  have hα : α∈Set.Icc 0 (Real.pi/2):=⟨Real.arcsin_nonneg.mpr dp.le,Real.arcsin_le_pi_div_two _⟩
  have dsin : Real.sin α=d:=Real.sin_arcsin (by linarith) d1
  have t1 : t≤Real.cos α:=by
    have cα:=Real.cos_nonneg_of_mem_Icc (show α∈Set.Icc (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [hα.1,Real.pi_pos],hα.2⟩)
    have circ:=Real.sin_sq_add_cos_sq α
    rw [dsin] at circ
    apply (sq_le_sq₀ t0 cα).mp
    linarith only [circ,rod]
  let S : Domain d g (cross a b/2):=by
    refine ⟨α,β,h,L,hα,hβ,hg,dsin.symm,hpos.le,?_,?_,?_,?_,hL,hs.trans orient,?_,?_⟩
    · rw [←cw]; linarith
    · rw [←cw]; linarith
    · rw [←cw,←sw,←sum]; linarith only [budget,sq_nonneg (t-h)]
    · rw [←cw,←sw]; exact budget.trans (mul_le_mul (by linarith) t1 t0 c0)
    · rw [←sw]; exact hc.trans gram
    · rw [orient]; ring
  refine ⟨S,?_,?_,?_⟩
  · change h^2+((q:ℝ)*Real.sin β-d)^2≤a.1^2+a.2^2
    rw [←sw]
    rw [p₁]
    dsimp only [h]
    by_cases sign : 0≤x
    · rw [abs_of_nonneg sign]; exact le_of_eq (by ring)
    · rw [abs_of_neg (lt_of_not_ge sign)]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge sign) dp.le]
  · change h^2+((q:ℝ)*Real.sin β-d)^2≤b.1^2+b.2^2
    rw [←sw]
    rw [p₂,same]
    dsimp only [h]
    by_cases sign : 0≤x
    · rw [abs_of_nonneg sign]
      nlinarith only [mul_nonneg sign dp.le]
    · rw [abs_of_neg (lt_of_not_ge sign)]; exact le_of_eq (by ring)

  · change (h^2+((q:ℝ)*Real.sin β-d)^2=a.1^2+a.2^2 ∧ h^2+((q:ℝ)*Real.sin β+d)^2=b.1^2+b.2^2) ∨
      (h^2+((q:ℝ)*Real.sin β-d)^2=b.1^2+b.2^2 ∧ h^2+((q:ℝ)*Real.sin β+d)^2=a.1^2+a.2^2)
    rw [←sw,p₁,p₂,same]
    dsimp only [w,h]
    by_cases sign : 0≤x
    · rw [abs_of_nonneg sign];left;constructor <;> ring
    · rw [abs_of_neg (lt_of_not_ge sign)];right;constructor <;> ring

theorem located_axis (a b s : Point) (g L d : ℝ)
    (align : b.1-a.1=2*d) (same : b.2=a.2) (dp : 0<d)
    (wallA : sqNorm a+sqDist s a≤(q:ℝ)^2) (wallB : sqNorm b+sqDist s a≤(q:ℝ)^2)
    (rod : sqDist s a≤1) (equid : sqDist s a=sqDist s b)
    (norm : sqNorm s=(q:ℝ)^2) (sy : s.2<0) (pos : 0<cross a b)
    (hL : 0<L) (hs : L*Real.sin g=cross a b) (hc : L*Real.cos g=dot a b)
    (hg : g∈Set.Icc 0 (1/2)) : ∃ S : Domain d g (cross a b/2),S.floorRadius≤sqNorm a ∧ S.floorRadius≤sqNorm b :=
  let ⟨S,left,right,_⟩:=located_pair_axis a b s g L d align same dp wallA wallB rod equid norm sy pos hL hs hc hg
  ⟨S,left,right⟩

theorem of_axis (a b s : Point) (g L d : ℝ)
    (align : b.1-a.1=2*d) (same : b.2=a.2) (dp : 0<d)
    (wallA : sqNorm a+sqDist s a≤(q:ℝ)^2) (wallB : sqNorm b+sqDist s a≤(q:ℝ)^2)
    (rod : sqDist s a≤1) (equid : sqDist s a=sqDist s b)
    (norm : sqNorm s=(q:ℝ)^2) (sy : s.2<0) (pos : 0<cross a b)
    (hL : 0<L) (hs : L*Real.sin g=cross a b) (hc : L*Real.cos g=dot a b)
    (hg : g∈Set.Icc 0 (1/2)) : Nonempty (Domain d g (cross a b/2)) :=
  let ⟨S,_,_⟩:=located_axis a b s g L d align same dp wallA wallB rod equid norm sy pos hL hs hc hg
  ⟨S⟩

end
end DiskCovering.N30.Lower.Classification.B17Profile.Switch.SeventeenProfile
