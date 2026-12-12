module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSoft
public import DiskCovering.Exact.Root.RationalCover
meta import DiskCovering.Exact.Root.RationalCover
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSoft

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBareShape
open DiskCovering.Geometry.Basic (dot)
open B16.Individual.ReflectedSlack Exact.Root.RationalCover Leaves.K9.LeafNineTariff

/-- Normal coordinates for the two real, tied owner legs and the opposing real SOO site. -/
theorem coordinates {r L F : ℝ} (hp : 0<r) (A : Shape r L F) :
    ∃h t:ℝ,0≤h ∧ h≤1 ∧ 0≤t ∧ t≤h ∧ r*(2-h^2)/2≤t ∧
      L=r^2*(1-h^2+t^2) ∧ F≤L+2*r^2*(h-t)*(h+1):=by
  obtain ⟨d,x,s,y,x0,leg,op,wall,y0,yt,lx,fx⟩:=A
  let b:=Real.sqrt (r^2-d^2)
  have bx:b^2=r^2-d^2:=Real.sq_sqrt (by nlinarith only [leg,sq_nonneg x])
  have bp:0≤b:=Real.sqrt_nonneg _
  have xb:x≤b:=(sq_le_sq₀ x0 bp).mp (by linarith only [leg,bx])
  have sb:s≤b:=(le_abs_self s).trans ((sq_le_sq₀ (abs_nonneg s) bp).mp (by rw [sq_abs];linarith only [op,bx]))
  have br:b≤r:=(sq_le_sq₀ bp hp.le).mp (by linarith only [bx,sq_nonneg d])
  have pay: (s-x)*y≤(b-x)*(b+r):=
    (mul_le_mul_of_nonneg_right (sub_le_sub_right sb x) y0).trans
      (mul_le_mul_of_nonneg_left (yt.trans (add_le_add sb (le_refl r))) (sub_nonneg.mpr xb))
  refine ⟨b/r,x/r,div_nonneg bp hp.le,(div_le_one hp).mpr br,div_nonneg x0 hp.le,
    div_le_div_of_nonneg_right xb hp.le,?_,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ hp).mp
    rw [div_mul_cancel₀ _ hp.ne',show r*(2-(b/r)^2)/2*r=(2*r^2-b^2)/2 by field_simp [hp.ne']]
    nlinarith only [wall,bx,sq_nonneg x]
  · have eq:r^2*(1-(b/r)^2+(x/r)^2)=r^2-b^2+x^2:=by field_simp [hp.ne']
    rw [lx,eq,bx];ring
  · rw [fx,lx]
    have eq : r^2*(b/r-x/r)*(b/r+1)=(b-x)*(b+r):=by field_simp [hp.ne']
    linarith only [pay,eq]

def slab (n j : ℕ) : Interval:=⟨(j:ℚ)/n,(j+1:ℕ)/n⟩
def rslab (j : ℕ) : Interval:=⟨(j:ℚ)*U/16,(j+1:ℕ)*U/16⟩
private theorem radii : chainCheck rslab 0 U (List.range 16)=true:=by native_decide
private theorem heights : chainCheck (slab 128) 0 1 (List.range 128)=true:=by native_decide

/-- Upper price in a closed radial slab and a closed height slab. Ratios at either
endpoint, including the unit height and the maximum radius, are included. -/
def price (j i : ℕ) (w x : ℚ) : ℚ:=
  let R:=rslab j
  let H:=slab 128 i
  let t:=R.lower*(2-H.upper^2)/2
  let e:=if x≤w then H.lower else H.upper
  R.upper^2*((w+x)+max 0 (H.upper-t)*max 0 ((x-w)*e+2*x-(w+x)*t))

def sufficient (w x charge : ℚ) : Bool:=
  decide (0≤w ∧ 0≤x) &&
  (List.range 16).all (fun j=>(List.range 128).all (fun i=>decide (price j i w x≤charge*U^2)))

theorem sound {r L F : ℝ} (hp : 0<r) (hu : r≤(U:ℝ)) (A : Shape r L F)
    {w x charge : ℚ} (checked : sufficient w x charge=true) :
    (w:ℝ)*L+(x:ℝ)*F≤(charge:ℝ)*(U:ℝ)^2:=by
  obtain ⟨pos,tree⟩:=Bool.and_eq_true_iff.mp checked
  have nonneg : 0≤w ∧ 0≤x:=of_decide_eq_true pos
  have wp:0≤(w:ℝ):=Rat.cast_nonneg.mpr nonneg.1
  have xp:0≤(x:ℝ):=Rat.cast_nonneg.mpr nonneg.2
  obtain ⟨h,t,h0,h1,t0,th,wall,leg,reflection⟩:=coordinates hp A
  obtain ⟨j,jm,rad⟩:=chain_sound rslab (List.range 16) 0 U radii ⟨by simpa using hp.le,hu⟩
  obtain ⟨i,im,cut⟩:=chain_sound (slab 128) (List.range 128) 0 1 heights (by simpa using And.intro h0 h1)
  let R:=rslab j;let H:=slab 128 i
  have rect : 0≤R.lower ∧ 0≤H.lower ∧ H.upper≤1:=by
    have ij:=List.mem_range.mp im
    have jj:=List.mem_range.mp jm
    dsimp only [R,H,slab,rslab,U];push_cast
    constructor
    · positivity
    constructor
    · positivity
    · have b:(i:ℚ)+1≤128:=by exact_mod_cast (show i+1≤128 by omega)
      linarith only [b]
  obtain ⟨rl,rh⟩:=rad
  obtain ⟨hl,hh⟩:=cut
  change (R.lower:ℝ)≤r at rl;change r≤(R.upper:ℝ) at rh
  change (H.lower:ℝ)≤h at hl;change h≤(H.upper:ℝ) at hh
  let tau:=R.lower*(2-H.upper^2)/2
  have high:(H.upper:ℝ)≤1:=by
    simpa only [Rat.cast_one] using
      (Rat.cast_le.mpr rect.2.2 : (H.upper:ℝ)≤((1:ℚ):ℝ))
  have Hsq:=pow_le_pow_left₀ h0 hh 2
  have Hcap:=pow_le_pow_left₀ (h0.trans hh) high 2
  have tmin:(tau:ℝ)≤t:=by
    have dot:=mul_le_mul rl (sub_le_sub_left Hsq 2) (by nlinarith only [Hcap] : 0≤2-(H.upper:ℝ)^2) hp.le
    dsimp only [tau];push_cast;linarith only [dot,wall]
  let endH:=if x≤w then H.lower else H.upper
  have extremum:((x:ℝ)-w)*h≤((x:ℝ)-w)*(endH:ℝ):=by
    dsimp only [endH]
    split
    next q=>exact mul_le_mul_of_nonpos_left hl (sub_nonpos.mpr (Rat.cast_le.mpr q))
    next q=>exact mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (Rat.cast_le.mpr (le_of_not_ge q)))
  let line:=((x:ℝ)-w)*h+2*x-(w+x)*t
  let peak:=(x-w)*endH+2*x-(w+x)*tau
  have step: line≤(peak:ℝ):=by
    have c:=mul_le_mul_of_nonneg_left tmin (add_nonneg wp xp)
    dsimp only [line,peak];push_cast;linarith only [extremum,c]
  have bnd : (h-t)*line≤(max 0 ((H.upper:ℝ)-(tau:ℝ)))*(max 0 (peak:ℝ)) :=
    (mul_le_mul_of_nonneg_left (step.trans (le_max_right _ _)) (sub_nonneg.mpr th)).trans
      (mul_le_mul_of_nonneg_right ((sub_le_sub hh tmin).trans (le_max_right _ _)) (le_max_left _ _))
  let U0:ℝ:=w+x+(max 0 ((H.upper:ℝ)-(tau:ℝ)))*(max 0 (peak:ℝ))
  have prod:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le rh 2)
    (show 0≤U0 from add_nonneg (add_nonneg wp xp) (mul_nonneg (le_max_left _ _) (le_max_left _ _)))
  have pre : (w:ℝ)*L+x*F≤r^2*((w:ℝ)+x+(h-t)*line):=by
    have dif:=mul_le_mul_of_nonneg_left reflection xp
    rw [leg] at dif ⊢
    dsimp only [line];nlinarith only [dif]
  have val : (w:ℝ)*L+x*F≤(price j i w x:ℝ):=by
    apply pre.trans
    have est:=mul_le_mul_of_nonneg_left (add_le_add (le_refl ((w:ℝ)+x)) bnd) (sq_nonneg r)
    apply est.trans
    simpa only [price,U0,peak,endH,tau,H,R,Rat.cast_mul,Rat.cast_pow,Rat.cast_add,Rat.cast_max,
      Rat.cast_sub,Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat] using prod
  have fee:=of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp tree j jm) i im)
  exact val.trans (by exact_mod_cast (show price j i w x≤charge*U^2 from fee))

end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBareShape
