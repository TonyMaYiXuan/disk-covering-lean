module

public import DiskCovering.N28.Lower.B16.LowDegree.FourStep.Data
public import DiskCovering.N28.Lower.B16.OwnerCaps.RadialGeometry
meta import DiskCovering.N28.Lower.B16.LowDegree.FourStep.Data
meta import DiskCovering.N28.Lower.B16.OwnerCaps.RadialGeometry

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.FourStep
open Root (upperRadius upperRadiusQ)
open OwnerCaps.Radial.Grid Minimality.ThreeFan
open Minimality.OwnerEdgeTax
open Minimality.FiveStar
open Minimality.TwoSideCapacity (ownerCost)
open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization DiskCovering.N28.Lower.Classification.OwnerJensen
open scoped BigOperators

def allValues:=read Data.values
def endValues:=read Data.ends
attribute [irreducible] allValues endValues

def slope16 : ℚ:=21
def edge16 (i j : Cell) :=
  let s:=ang i+ang j
  min 0 (r i*r j*(s-s^3/6)/2-slope16*s)

def pathValue (n : Nat) (i : Cell) := num allValues (n*256+i.val)
def outerValue (m : Bin) := num endValues m.val
def lhs16 (m : Bin) (a : Angle) := prod m*sinLo a/2+outerValue m+2*(3141592/10^6)*slope16-34*upperA-1-slope16*T a
def test16 (m : Bin) (a : Angle) := 16<chord m a ∨
    (0<lhs16 m a ∧ ((chord m a≤8 ∧ 2<lhs16 m a) ∨
      (8<chord m a ∧ chord m a*(16-chord m a)<16*(lhs16 m a)^2)))
instance (m : Bin) (a : Angle) : Decidable (test16 m a) := by unfold test16; infer_instance

theorem first16 : ∀ i : Cell,pathValue 0 i=0 := by native_decide
theorem transitions16 (k : Fin 6) : ∀ i j : Cell,pathValue (k.val+1) i≤edge16 i j+pathValue k.val j := by
  revert k; native_decide
theorem ends16 : ∀ i j : Cell,outerValue (band i j)≤pathValue 6 i+pathValue 6 j := by native_decide

private def boxes16 (l : Nat) := (List.range 16).all fun j=>
  if h:l+j<511 then decide (∀ a : Angle,test16 ⟨l+j,h⟩ a) else true

private theorem pieces16 (i : Fin 32) : boxes16 (16*i.val)=true := by revert i; native_decide

theorem lens16 (m : Bin) (a : Angle) : test16 m a := by
  let i : Fin 32:=⟨m.val/16,by have:=m.isLt; omega⟩
  let j:=m.val%16
  have hm : 16*i.val+j=m.val := by dsimp [i,j]; omega
  have cell:=List.all_eq_true.mp (pieces16 i) j (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have all : ∀ a : Angle,test16 m a := by simpa only [hm,dite_eq_left m.isLt,decide_eq_true_eq] using cell
  exact all a

noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d}

theorem edge_cost (hn : NormalizedCover d upperRadius) (a : Fin C.count) (i j : Cell)
    (ri : (r i:ℝ)≤OwnerCaps.Radial.rad C a) (rj : (r j:ℝ)≤OwnerCaps.Radial.rad C (C.next a))
    (h : delta C a≤(ang i:ℝ)+(ang j:ℝ)) :
    (edge16 i j:ℝ)≤ownerCost C a-(slope16:ℝ)*delta C a := by
  let x:=delta C a
  let s:ℝ:=(ang i:ℝ)+(ang j:ℝ)
  let m:ℝ:=(r i:ℝ)*(r j:ℝ)
  have x0 : 0≤x:=mul_nonneg (by positivity) (DiskCovering.N28.Lower.Classification.OwnerPositive.turn_pos C hn (by norm_num [upperRadius,upperRadiusQ]) a).le
  have s1 : s≤1/2:=by
    have l : (ang i:ℝ)<1/4:=by
      have castAngle : (ang i : ℝ) < ((1/4 : ℚ) : ℝ) := by exact_mod_cast (radii_ok i).2.2.2.2
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using castAngle
    have r : (ang j:ℝ)<1/4:=by
      have castAngle : (ang j : ℝ) < ((1/4 : ℚ) : ℝ) := by exact_mod_cast (radii_ok j).2.2.2.2
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using castAngle
    dsimp [s];linarith
  have ri0 : 0≤(r i:ℝ):=by exact_mod_cast (radii_ok i).1.le
  have rj0 : 0≤(r j:ℝ):=by exact_mod_cast (radii_ok j).1.le
  have prod:=mul_le_mul ri rj rj0 (ri0.trans ri)
  have pos : 0≤m:=mul_nonneg ri0 rj0
  have sn : 0≤Real.sin x:=Real.sin_nonneg_of_mem_Icc ⟨x0,by linarith only [h,s1,Real.pi_gt_three]⟩
  obtain ⟨u,p,q⟩:=OwnerCaps.Radial.polar_edge hn a
  obtain ⟨crossEq,_⟩:=OwnerCaps.Radial.pair_polar p q
  have cc : ownerCost C a=OwnerCaps.Radial.rad C a*OwnerCaps.Radial.rad C (C.next a)*Real.sin x/2:=congrArg (·/2) crossEq
  have lhs : m*(x-x^3/6)/2≤ownerCost C a := by
    rw [cc]; nlinarith only [mul_le_mul_of_nonneg_right prod sn,mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube x0) pos]
  have bot : min 0 (s*(m/2-21-m/12*s^2))≤x*(m/2-21-m/12*x^2) := by
    have sq:=pow_le_pow_left₀ x0 h 2
    have c := mul_le_mul_of_nonneg_left sq (show 0≤m/12 by positivity)
    have tmp:=mul_le_mul_of_nonneg_left (by linarith only [c] : m/2-21-m/12*s^2≤m/2-21-m/12*x^2) x0
    apply le_trans _ tmp
    by_cases t : 0≤m/2-21-m/12*s^2
    · exact (min_le_left ..).trans (mul_nonneg x0 t)
    · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_right h (le_of_not_ge t))
  have eq : (edge16 i j:ℝ)=min 0 (s*(m/2-21-m/12*s^2)):=by
    unfold edge16 slope16
    push_cast
    dsimp [s,m]; congr 1; ring
  have slope : (slope16 : ℝ)=21 := by norm_num [slope16]
  rw [eq, slope]
  change _≤ownerCost C a-21*x
  nlinarith only [bot,lhs]

theorem path6 (v : Nat → Cell) (f : Nat → ℝ) (steps : ∀ j<6,(edge16 (v j) (v (j+1)):ℝ)≤f j) :
    (pathValue 6 (v 0):ℝ)≤∑ j∈Finset.range 6,f j := by
  have H (n : Nat) (n6 : n≤6) : ∀ start, start+n≤6 →
      (pathValue n (v start):ℝ) ≤ ∑ j∈Finset.range n,f (start+j) := by
    induction n with
    | zero => intro a _; simp [first16]
    | succ n ih =>
      intro a ha
      have edge := steps a (by omega)
      have next := ih (by omega) (a+1) (by omega)
      have key : (pathValue (n+1) (v a):ℝ) ≤ (edge16 (v a) (v (a+1)):ℝ)+(pathValue n (v (a+1)):ℝ) := by
        exact_mod_cast transitions16 ⟨n,by omega⟩ (v a) (v (a+1))
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have shift_sum : (∑ j ∈ Finset.range n, f (a + (j + 1))) =
          ∑ j ∈ Finset.range n, f (a + 1 + j) := by
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        omega
      rw [shift_sum]
      linarith only [key,edge,next]
  simpa using H 6 le_rfl 0 (by omega)

theorem cut16 {x M Z sag : ℝ} (i j : Cell) (x0 : 0≤x) (x1 : x≤5/4)
    (mass : (r i:ℝ)*(r j:ℝ)≤M) (ch : 4*M*(Real.sin (x/2))^2≤Z)
    (zh : Z≤16) (sagSq : 16*sag^2≤Z*(16-Z)) :
    34*A+1 < (pathValue 6 i:ℝ)+(pathValue 6 j:ℝ)+(slope16:ℝ)*(2*Real.pi-x)+M*Real.sin x/2-sag := by
  obtain ⟨a,lo,hi⟩:=OwnerCaps.Radial.slice x x0 x1
  have we:=ends16 i j
  obtain ⟨p0,pu⟩:=end_cells i j
  let m:=band i j
  have pp :(0:ℝ)≤(prod m:ℝ) := by exact_mod_cast p0
  have pm :(prod m:ℝ)≤M := le_trans (by exact_mod_cast pu) mass
  obtain ⟨s0,su,h0,hu⟩:=sine_ok a
  have as0 : (0:ℝ)≤(t a:ℝ) := by unfold t; positivity
  have sn := (show (sinLo a:ℝ)≤(Minimality.ThreeFan.L (t a):ℝ) by exact_mod_cast su).trans
    (Minimality.ThreeFan.sine_at as0 lo x1)
  have hs:= (show (halfLo a:ℝ)≤(Minimality.ThreeFan.L (t a/2):ℝ) by exact_mod_cast hu).trans
    (Minimality.ThreeFan.sine_at (a := t a/2) (v := x/2) (by push_cast; linarith only [as0]) (by push_cast; linarith only [lo]) (by linarith only [x0,x1]))
  have sh0 : (0:ℝ)≤(halfLo a:ℝ) := by exact_mod_cast h0
  have s00 : (0:ℝ)≤(sinLo a:ℝ) := by exact_mod_cast s0
  have zlo : (chord m a:ℝ)≤Z := by
    have h:=mul_le_mul pm (pow_le_pow_left₀ sh0 hs 2) (sq_nonneg _) (pp.trans pm)
    unfold chord; push_cast; linarith only [h,ch]
  have strict : sag<(lhs16 m a:ℝ) := by
    rcases lens16 m a with empty|⟨pos,h|h⟩
    · have hEmpty : (16 : ℝ) < (chord m a : ℝ) := by exact_mod_cast empty
      linarith only [hEmpty,zlo,zh]
    · have mid : (2:ℝ)<(lhs16 m a:ℝ) := by exact_mod_cast h.2
      apply lt_of_le_of_lt _ mid
      by_contra! big
      have h:=mul_pos (sub_pos.mpr big) (by linarith only [big] : 0<sag+2)
      nlinarith only [h,sagSq,sq_nonneg (Z-8)]
    · have hl : (0:ℝ)<(lhs16 m a:ℝ) := by exact_mod_cast pos
      have e : (8:ℝ)<(chord m a:ℝ) := by exact_mod_cast h.1
      have h2 : (chord m a:ℝ)*(16-(chord m a:ℝ))<16*(lhs16 m a:ℝ)^2 := by exact_mod_cast h.2
      have z := mul_nonneg (sub_nonneg.mpr zlo) (by linarith only [e,zlo] : 0≤Z+(chord m a:ℝ)-16)
      by_contra! le
      nlinarith only [sagSq,h2,z,pow_le_pow_left₀ hl.le le 2]
  have money : (outerValue m:ℝ)≤(pathValue 6 i:ℝ)+(pathValue 6 j:ℝ) := by exact_mod_cast we
  have gain:=mul_le_mul pm sn s00 (pp.trans pm)
  unfold lhs16 at strict
  push_cast at strict
  norm_num [slope16] at strict ⊢
  have upper : A≤(upperA:ℝ):=by
    have t:=Real.sqrt_le_iff.mpr (show (0:ℝ)≤1732051/1000000 ∧ (3:ℝ)≤(1732051/1000000)^2 by norm_num)
    unfold A upperA;push_cast;linarith only [t]
  linarith only [strict,hi,gain,money,upper,Real.pi_gt_d6]

end
end DiskCovering.N28.Lower.B16.LowDegree.FourStep
