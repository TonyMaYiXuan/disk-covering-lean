module

public import DiskCovering.N29.Lower.B16.Sole.LowestPrices

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
open Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.TenInnerRadial
open B17.Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter Exact.Interval
open scoped Classical BigOperators
noncomputable section

def cone {K : Type*} [Field K] (R u : K) := (R^2+u^2-1)/(2*R*u)

theorem cone_radius {R q u : ℝ} (uq : u≤q) (qr : q≤R) (up : 0<u) : cone q u≤cone R u := by
  have qp:=up.trans_le uq;have rp:=qp.trans_le qr
  have expand : cone R u-cone q u=(R-q)*(R*q-u^2+1)/(2*q*R*u):=by unfold cone;field_simp [qp.ne',rp.ne',up.ne'];ring
  have square:=mul_le_mul (uq.trans qr) uq up.le rp.le
  rw [←sub_nonneg,expand];exact div_nonneg (mul_nonneg (sub_nonneg.mpr qr) (by nlinarith only [square])) (by positivity)

theorem cone_decreasing {q u v : ℝ} (up : 0<u) (uv : u≤v) (circle : 0<q) (range : v^2≤q^2-1) : cone q v≤cone q u:=by
  have vp:=up.trans_le uv
  have e : cone q u-cone q v=(v-u)*(q^2-1-u*v)/(2*q*u*v):=by unfold cone;field_simp [circle.ne',up.ne',vp.ne'];ring
  rw [←sub_nonneg,e]
  apply div_nonneg _ (by positivity)
  exact mul_nonneg (sub_nonneg.mpr uv) (by nlinarith only [range,mul_le_mul_of_nonneg_right uv vp.le])

theorem cone_global {R u z : ℝ} (up : 0<u) (base : (q:ℝ)≤R) (_z0 : 0≤z)
    (z1 : z^2≤1-1/(q:ℝ)^2) : z≤cone R u := by
  have qp : (0:ℝ)<q:=by norm_num [q]
  have rp:=qp.trans_le base
  have zq : (q:ℝ)^2*z^2≤(q:ℝ)^2-1:=by
    norm_num [q] at z1 ⊢;linarith only [z1]
  have below : z^2≤1 := by
    have h : (0:ℝ)≤1/(q:ℝ)^2 := by positivity
    linarith only [z1,h]
  have pad:=mul_nonneg (show 0≤R^2-(q:ℝ)^2 from sub_nonneg.mpr (pow_le_pow_left₀ qp.le base 2)) (sub_nonneg.mpr below)
  unfold cone;apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [sq_nonneg (u-R*z),pad,zq]

/-- The two actual-radius bounds in the written fan computation. The first
uses the fact that every physical owner radius is at most the target radius. -/
theorem beta_bounds {R u : ℝ} {U : Bounds} (base : (q:ℝ)≤R) (owner : u≤R) (cell : Contains U u)
    (lo : 0<(U.lo:ℝ)) {global : ℝ} (g0 : 0≤global) (g : global^2≤1-1/(q:ℝ)^2) :
    beta R u≤Real.arccos (1-1/(2*(U.lo:ℝ)^2)) ∧ beta R u≤Real.arccos global ∧
    ((U.hi:ℝ)^2≤(q:ℝ)^2-1 → beta R u≤Real.arccos (cone (q:ℝ) (U.hi:ℝ))) := by
  have up:=lo.trans_le cell.1
  have high:=up.trans_le cell.2
  have qp : (0:ℝ)<q:=by norm_num [q]
  have lowCos : 1-1/(2*(U.lo:ℝ)^2)≤cone u u:=by
    have sq:=pow_le_pow_left₀ lo.le cell.1 2
    have inv:=div_le_div_of_nonneg_left (show (0:ℝ)≤1 by norm_num) (show 0<2*(U.lo:ℝ)^2 by positivity)
      (show 2*(U.lo:ℝ)^2≤2*u^2 by linarith)
    have eq : cone u u=1-1/(2*u^2):=by unfold cone;field_simp [up.ne'];ring
    rw [eq];linarith
  refine ⟨Real.arccos_le_arccos (lowCos.trans (cone_radius le_rfl owner up)),Real.arccos_le_arccos (cone_global up base g0 g),?_⟩
  intro h
  have uq : u≤(q:ℝ):=cell.2.trans ((sq_le_sq₀ high.le qp.le).mp (by linarith only [h]))
  exact Real.arccos_le_arccos ((cone_decreasing up cell.2 qp h).trans (cone_radius uq base up))

structure Scalar (s u v a b : ℝ) : Prop where
  outer : a∈Set.Icc (0:ℝ) (61/100)
  inner : b∈Set.Icc (0:ℝ) Real.pi
  chord : v∈Set.Icc (0:ℝ) 2
  abscissa : u*Real.cos a-s=v*Real.cos b
  ordinate : u*Real.sin a=v*Real.sin b
  distance : v^2=(u-s)^2+2*u*s*(1-Real.cos a)

def endpointValue (lam nu s u a b : ℝ) :=
  (213/20-lam)*a+(13/20-nu)*b-s*u*Real.sin a/2

theorem scalar_of_point {Y : Point} {s : ℝ} (sp : 0<s) (far : (q:ℝ)-1≤length Y)
    (rod : length (vsub Y (s,0))≤2) :
    ∃ a b : ℝ,Scalar s (length Y) (length (vsub Y (s,0))) a b ∧
      ∀ lam nu,|offset s lam nu Y|=|endpointValue lam nu s (length Y) a b| := by
  have sq:=pow_le_pow_left₀ (length_nonneg _) rod 2
  rw [length_sq] at sq
  have sameQ : (q : ℝ) = 3609/800 := by norm_num [q]
  rw [sameQ] at far
  have distance : sqDist Y (s,0) ≤ 4 := by
    change sqNorm (vsub Y (s,0)) ≤ 4
    simpa only [show (2:ℝ)^2=4 by norm_num] using sq
  obtain ⟨a,b,A,B,V,X,H,L,P⟩:=B17.Fan.B17Unit22.FanOuter.polar s Y sp far distance
  refine ⟨a,b,⟨A,B,V,X,H,L⟩,?_⟩
  intro lam nu
  have v:=P (213/20-lam) (13/20-nu)
  unfold offset endpointValue
  calc
    _ = |-(s*Y.2/2-(13/20-nu)*az (vsub Y (s,0))-(213/20-lam)*az Y)|:=by congr 1;ring
    _ = |s*length Y*Real.sin a/2-(13/20-nu)*b-(213/20-lam)*a|:=by rw [abs_neg];exact v
    _ = _:=by rw [←abs_neg ((213/20-lam)*a+(13/20-nu)*b-s*length Y*Real.sin a/2)];congr 1;ring

end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice
