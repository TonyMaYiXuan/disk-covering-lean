module

public import DiskCovering.N28.Lower.B15.BoundaryBand
public import DiskCovering.N28.Lower.Energy.Annulus
public import DiskCovering.N28.Lower.Classification.AnnularRodRows

@[expose] public section

/-! Exact supports for one or two marked sides of one equal-radius face.
A rational completion of three complex squares gives the two-edge supports
without differentiating an angle or making a floating-point eigenvalue test. -/
namespace DiskCovering.N28.Lower.B16.LowDegree.TangentTriangle
open Geometry.Basic (cross sqNorm vsub)
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak B15.BoundaryBand
open scoped BigOperators

def intercept : Fin 3 → ℚ := ![27/40,16/15,108/65]
def slope : Fin 3 → ℚ := ![9/8,1/3,-9/20]
private def alpha : Fin 3 → ℚ := ![3/16,1/3,3/5]
private def beta : Fin 3 → ℚ := ![3/125,3/10,63/100]
def cap (i : Fin 3) (two : Bool) := if two then 2*intercept i-triangleCap else intercept i
private def u (i : Fin 3) (two : Bool) := if two then beta i else alpha i
private def v (i : Fin 3) (two : Bool) := if two then cap i true-2*u i true else u i false
private def t (i : Fin 3) (two : Bool) := cap i two-u i two-v i two

private def pivot (x y r : ℚ) := x*y-r^2-1
private def lastPivot (x y z r s : ℚ) :=
  pivot x y r*(x*z-1)-((x*s+1)^2+(x+r)^2)

private theorem signs (i : Fin 3) (two : Bool) :
    let b:=slope i
    let c:=if two then b else 0
    let x:=4*u i two+b
    let y:=4*v i two+b+c
    let z:=4*t i two+c
    0≤cap i two ∧ 0<x ∧ 0<pivot x y (-b) ∧ 0≤lastPivot x y z (-b) (-c) := by
  fin_cases i <;> cases two <;> norm_num [cap,u,v,t,alpha,beta,intercept,slope,triangleCap,pivot,lastPivot]

private theorem gram (x y z r s : ℝ) (a b c : Point)
    (hx : 0<x) (hp : 0<x*y-r^2-1)
    (hq : 0≤(x*y-r^2-1)*(x*z-1)-((x*s+1)^2+(x+r)^2)) :
    0≤x*sqNorm a+y*sqNorm b+z*sqNorm c+
      2*r*(a.1*b.1+a.2*b.2)+2*s*(b.1*c.1+b.2*c.2)-
      2*(cross a b+cross b c+cross c a) := by
  let p := x*y-r^2-1
  let m := x*s+1
  let n := x+r
  let f := (x*a.1+r*b.1-b.2+c.2)^2+(x*a.2+r*b.2+b.1-c.1)^2
  let g := (p*b.1+m*c.1-n*c.2)^2+(p*b.2+m*c.2+n*c.1)^2
  have eq : (x*p)*(x*sqNorm a+y*sqNorm b+z*sqNorm c+2*r*(a.1*b.1+a.2*b.2)+
      2*s*(b.1*c.1+b.2*c.2)-2*(cross a b+cross b c+cross c a))=
      p*f+g+(p*(x*z-1)-(m^2+n^2))*sqNorm c := by
    dsimp [p,m,n,f,g,cross,sqNorm]; ring
  have hp' : 0<p := hp
  apply nonneg_of_mul_nonneg_right (a:=x*p) _ (mul_pos hx hp')
  rw [eq]
  have h : 0≤p*(x*z-1)-(m^2+n^2) := hq
  dsimp only [f,g,sqNorm]
  positivity

theorem face (i : Fin 3) (two : Bool) (a b c w : Point) {R : ℝ}
    (hab : sqDist w a=sqDist w b) (hac : sqDist w a=sqDist w c)
    (ha : sqDist w a≤R^2) :
    shoelace a b c-(slope i:ℝ)/4*(sqDist a b+(if two then sqDist b c else 0)) ≤
      (cap i two:ℝ)*R^2 := by
  let x := 4*u i two+slope i
  let g : ℚ := if two then slope i else 0
  let y := 4*v i two+slope i+g
  let z := 4*t i two+g
  obtain ⟨hs,hx,hp,hq⟩ := signs i two
  change 0<pivot x y (-(slope i)) at hp
  change 0≤lastPivot x y z (-(slope i)) (-g) at hq
  dsimp only [lastPivot,pivot] at hp hq
  have X : 0<(x:ℝ) := by exact_mod_cast hx
  have P : 0<(x:ℝ)*(y:ℝ)-(-(slope i:ℝ))^2-1 := by exact_mod_cast hp
  have Q : 0≤((x:ℝ)*(y:ℝ)-(-(slope i:ℝ))^2-1)*((x:ℝ)*(z:ℝ)-1)-
      (((x:ℝ)*(-(g:ℝ))+1)^2+((x:ℝ)+(-(slope i:ℝ)))^2) := by exact_mod_cast hq
  have h := gram x y z (-(slope i:ℝ)) (-(g:ℝ)) (vsub a w) (vsub b w) (vsub c w) X P Q
  have e (p : Point) : sqNorm (vsub p w)=sqDist w p := by dsimp [sqNorm,sqDist,vsub]; ring
  have bound := mul_le_mul_of_nonneg_left ha (show 0≤(cap i two:ℝ) by exact_mod_cast hs)
  have ueq : (u i two:ℝ)+(v i two:ℝ)+(t i two:ℝ)=(cap i two:ℝ) := by simp [t]
  have vw := congrArg (fun q : ℝ => 4*(v i two:ℝ)*q) hab
  have tw := congrArg (fun q : ℝ => 4*(t i two:ℝ)*q) hac
  have cw := congrArg (fun q : ℝ => 4*q*sqDist w a) ueq
  dsimp only [x,y,z] at h
  push_cast at h
  cases two <;> simp only [g,ite_true,Bool.false_eq_true,ite_false,Rat.cast_zero,add_zero] at *
  all_goals dsimp only [shoelace,sqNorm,sqDist,cross,vsub] at h bound vw tw cw ⊢
  all_goals nlinarith only [h,bound,vw,tw,cw]

/-- One selected original edge. -/
theorem one (i : Fin 3) (a b c w : Point) {R : ℝ}
    (hab : sqDist w a=sqDist w b) (hac : sqDist w a=sqDist w c) (ha : sqDist w a≤R^2) :
    shoelace a b c-(slope i:ℝ)/4*sqDist a b ≤ (intercept i:ℝ)*R^2 := by
  simpa [cap] using face i false a b c w hab hac ha

/-- Two selected original edges in the same face share their price allowance. -/
theorem two (i : Fin 3) (a b c w : Point) {R : ℝ}
    (hab : sqDist w a=sqDist w b) (hac : sqDist w a=sqDist w c) (ha : sqDist w a≤R^2) :
    shoelace a b c-(slope i:ℝ)/4*(sqDist a b+sqDist b c) ≤
      (2*(intercept i:ℝ)-(triangleCap:ℝ))*R^2 := by
  simpa [cap] using face i true a b c w hab hac ha

end DiskCovering.N28.Lower.B16.LowDegree.TangentTriangle
