module

public import DiskCovering.N28.Lower.B17.FourCutPrice
public import DiskCovering.N28.Lower.B17.FanLedger

@[expose] public section

namespace DiskCovering.N28.Lower.B17.FourCut
open Root (upperRadius upperRadiusQ)
open B16.OwnerCaps.Radial.Grid (Cell Bin r R ang c b diff index lowerA chordMax radii_ok tangent_ok band)
open B16.OwnerCaps.Radial (rad polar_edge pair_polar)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Classification.OwnerJensen
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.Radial.BoundaryFaceOrientation Geometry.Radial.BoundaryCenterWinding
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d}

private theorem cubic {x s l b c : ℝ} (hx : 0≤x) (hs : x≤s) (hb : 0≤b) (hc : 0≤c) :
    min 0 (s*(l-b*s-c*s^2))≤x*(l-b*x-c*x^2) := by
  have one := mul_le_mul_of_nonneg_left hs hb
  have two := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hs 2) hc
  have h := mul_le_mul_of_nonneg_left (by linarith only [one,two] : l-b*s-c*s^2≤l-b*x-c*x^2) hx
  apply le_trans _ h
  by_cases hz : 0≤l-b*s-c*s^2
  · exact (min_le_left ..).trans (mul_nonneg hx hz)
  · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_right hs (le_of_not_ge hz))

/-- An oriented ordinary edge uses its two physical radii and one charged
face. The lower cubic is concave between zero and the sum of their footprints. -/
theorem ordinary_bound (i j : Cell) {δ prod gap score face : ℝ} (d0 : 0≤δ)
    (d1 : δ≤(ang i:ℝ)+(ang j:ℝ)) (mass : (r i:ℝ)*(r j:ℝ)≤prod)
    (area : score=prod*Real.sin δ/2) (sq : gap≤(diff i j:ℝ)^2+(R i:ℝ)*(R j:ℝ)*δ^2)
    (hf : face≤(c (index i j):ℝ)+(b (index i j):ℝ)*gap) :
    (ordinary i j:ℝ)≤score+A-face-(price:ℝ)*δ := by
  let B:ℝ:=b (index i j)
  let a:ℝ:=(r i:ℝ)*(r j:ℝ)
  let z:ℝ:=(diff i j:ℝ)^2
  let h:ℝ:=(R i:ℝ)*(R j:ℝ)
  let s:ℝ:=(ang i:ℝ)+(ang j:ℝ)
  have ri : 0<(r i:ℝ) := by exact_mod_cast (radii_ok i).1
  have rj : 0<(r j:ℝ) := by exact_mod_cast (radii_ok j).1
  have hi : 0<(R i:ℝ) := ri.trans_le (by exact_mod_cast (radii_ok i).2.1)
  have hj : 0<(R j:ℝ) := rj.trans_le (by exact_mod_cast (radii_ok j).2.1)
  have b0 : 0≤B := by
    change (0 : ℝ) ≤ (b (index i j) : ℝ)
    exact_mod_cast (tangent_ok (index i j)).2.2.1
  have ss : δ≤1/2 := by
    have ai:(ang i:ℝ)<1/4:=by
      have bound := (Rat.cast_lt (K := ℝ)).2 (radii_ok i).2.2.2.2
      push_cast at bound
      exact bound
    have aj:(ang j:ℝ)<1/4:=by
      have bound := (Rat.cast_lt (K := ℝ)).2 (radii_ok j).2.2.2.2
      push_cast at bound
      exact bound
    linarith only [d1,ai,aj]
  have sine : 0≤Real.sin δ := Real.sin_nonneg_of_mem_Icc ⟨d0,by linarith only [ss,Real.pi_gt_three]⟩
  have low := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube d0) (mul_pos ri rj).le
  have gain := mul_le_mul_of_nonneg_right mass sine
  have q := mul_le_mul_of_nonneg_left sq b0
  have curve:=cubic (l:=a/2-(price:ℝ)) (b:=B*h) (c:=a/12) d0 d1
    (mul_nonneg b0 (mul_pos hi hj).le) (div_nonneg (mul_pos ri rj).le (by norm_num))
  have cmp : (ordinary i j:ℝ)=(lowerA:ℝ)-(c (index i j):ℝ)-B*z+
      min 0 (s*(a/2-(price:ℝ)-B*h*s-a/12*s^2)) := by
    have shift (t x : ℝ) : min t (t+x)=t+min 0 x := by
      by_cases hx : 0≤x
      · rw [min_eq_left hx,min_eq_left (by linarith : t≤t+x),add_zero]
      · have hx' := le_of_not_ge hx
        rw [min_eq_right hx',min_eq_right (by linarith : t+x≤t)]
    unfold ordinary chordMax
    push_cast
    change (lowerA:ℝ)-(c (index i j):ℝ)+min (-B*z)
      (a*(s-s^3/6)/2-(price:ℝ)*s-B*(z+h*s^2))=_
    rw [show a*(s-s^3/6)/2-(price:ℝ)*s-B*(z+h*s^2)=
      -B*z+s*(a/2-(price:ℝ)-B*h*s-a/12*s^2) by ring,shift]
    ring
  rw [cmp,area]
  dsimp only [B,h,a,z,s] at curve q hf ⊢
  have lower : (lowerA : ℝ) ≤ A := B18.PortArea.lower_area
  nlinarith only [curve, low, gain, q, hf, lower]

theorem cost_of_edge (hn : NormalizedCover d upperRadius) (a : Fin C.count) (F : VoronoiFace d)
    (edge : (C.owner a,C.owner (C.next a))∈sides F) (i j : Cell)
    (ri : (r i:ℝ)≤rad C a ∧ rad C a≤(R i:ℝ)) (rj : (r j:ℝ)≤rad C (C.next a) ∧ rad C (C.next a)≤(R j:ℝ))
    (h : delta C a≤(ang i:ℝ)+(ang j:ℝ)) :
    (ordinary i j:ℝ)≤ownerCost C a+A-Minimality.TwoSideCapacity.value F-(price:ℝ)*delta C a := by
  let δ:=delta C a
  have dz : 0≤δ := mul_nonneg (by positivity) (Classification.OwnerPositive.turn_pos C hn (by norm_num [upperRadius,upperRadiusQ]) a).le
  obtain ⟨u,up,uq⟩:=polar_edge hn a
  obtain ⟨crossEq,sqEq⟩:=pair_polar up uq
  have ri0 : (0:ℝ)≤(r i:ℝ) := (by exact_mod_cast (radii_ok i).1.le)
  have rj0 : (0:ℝ)≤(r j:ℝ) := (by exact_mod_cast (radii_ok j).1.le)
  have mass:=mul_le_mul ri.1 rj.1 rj0 (ri0.trans ri.1)
  have high:=mul_le_mul ri.2 rj.2 (rj0.trans rj.1) ((ri0.trans ri.1).trans ri.2)
  obtain ⟨x,y,hz,_,hx,hy,hface⟩:=side_data hn edge
  refine ordinary_bound i j dz h mass (by exact congrArg (·/2) crossEq) ?_
    (hface.le.trans (B16.OwnerCaps.Radial.side_cap (index i j) hz hx hy))
  rw [sqEq]
  have a0 : ((R i:ℝ)-(r j:ℝ))≤(diff i j:ℝ) := by exact_mod_cast (le_max_left (R i-r j) (R j-r i))
  have b0 : ((R j:ℝ)-(r i:ℝ))≤(diff i j:ℝ) := by exact_mod_cast (le_max_right (R i-r j) (R j-r i))
  have abs : |rad C a-rad C (C.next a)|≤(diff i j:ℝ) := by
    exact abs_le.mpr ⟨by linarith only [ri.1,rj.2,b0],by linarith only [ri.2,rj.1,a0]⟩
  have gap:=pow_le_pow_left₀ (abs_nonneg _) abs 2
  rw [sq_abs] at gap
  have half : 0≤δ/2 := by linarith only [dz]
  have dh : δ/2≤Real.pi := by
    have hi : (ang i:ℝ)<1/4 := by
      have bound := (Rat.cast_lt (K := ℝ)).2 (radii_ok i).2.2.2.2
      push_cast at bound
      exact bound
    have hj : (ang j:ℝ)<1/4 := by
      have bound := (Rat.cast_lt (K := ℝ)).2 (radii_ok j).2.2.2.2
      push_cast at bound
      exact bound
    dsimp [δ]; linarith only [hi,hj,h,Real.pi_gt_three]
  have sh := pow_le_pow_left₀ (Real.sin_nonneg_of_mem_Icc ⟨half,dh⟩) (Real.sin_le half) 2
  have mult:=mul_le_mul high sh (sq_nonneg _) (mul_nonneg ((ri0.trans ri.1).trans ri.2) ((rj0.trans rj.1).trans rj.2))
  dsimp only [δ] at mult
  linarith only [gap,mult]

theorem plain_edge (hn : NormalizedCover d upperRadius) (k : Fin C.count) (i j : Cell)
    (ri : (r i:ℝ)≤rad C k) (rj : (r j:ℝ)≤rad C (C.next k))
    (cap : delta C k≤(ang i:ℝ)+(ang j:ℝ)) :
    (plain i j:ℝ)≤ownerCost C k-(price:ℝ)*delta C k := by
  let x:=delta C k
  let v:ℝ:=(r i:ℝ)*(r j:ℝ)
  have pos:= (DiskCovering.N28.Lower.B17.FanSpan.gap hn k).1
  have a:(0:ℝ)≤r i:=by exact_mod_cast (radii_ok i).1.le
  have b:(0:ℝ)≤r j:=by exact_mod_cast (radii_ok j).1.le
  have v0:0≤v:=mul_nonneg a b
  have m:=mul_le_mul ri rj b (a.trans ri)
  have ai:(ang i:ℝ)<1/4:=by
      have bound := (Rat.cast_lt (K := ℝ)).2 (radii_ok i).2.2.2.2
      push_cast at bound
      exact bound
  have aj:(ang j:ℝ)<1/4:=by
      have bound := (Rat.cast_lt (K := ℝ)).2 (radii_ok j).2.2.2.2
      push_cast at bound
      exact bound
  have sin0:=Real.sin_nonneg_of_mem_Icc ⟨pos,by linarith only [cap,ai,aj,Real.pi_gt_three]⟩
  have actual:=(mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube pos) v0).trans (mul_le_mul_of_nonneg_right m sin0)
  have h:=cubic (l:=v/2-(price:ℝ)) (b:=0) (c:=v/12) pos cap le_rfl (by linarith only [v0])
  have eq : (plain i j:ℝ)=min 0 (((ang i:ℝ)+(ang j:ℝ))*
      (v/2-(price:ℝ)-0*((ang i:ℝ)+(ang j:ℝ))-(v/12)*((ang i:ℝ)+(ang j:ℝ))^2)) := by
    unfold plain; push_cast; apply congrArg (min 0); dsimp only [v]; ring
  obtain ⟨_,l,r'⟩:=polar_edge hn k
  have cr:=(pair_polar l r').1
  rw [eq,ownerCost,cr]
  nlinarith only [h,actual]

/-- Lower value of a path with at most one uncharged edge. The Boolean flag
records whether that one exception is still available to the remaining path. -/
theorem path (n : Nat) (hn : n≤7) (v : Nat → Cell) (score : Nat → ℝ) (hole : Nat → Bool)
    (allow : Bool) (legal : ∀k<n,hole k=true → allow=true)
    (unique : ∀i<n,∀j<n,hole i=true → hole j=true → i=j)
    (step : ∀k<n,((if hole k then plain (v k) (v (k+1)) else ordinary (v k) (v (k+1))):ℝ)≤score k) :
    (value n allow (v 0):ℝ)≤∑j∈Finset.range n,score j := by
  induction n generalizing v score hole allow with
  | zero => cases allow <;> simp [(base _).1,(base _).2]
  | succ n ih =>
    let rest (j:Nat):=hole (j+1)
    let avail:=allow && !(hole 0)
    have hh (k) (hk:k<n) (h : rest k=true) : avail=true := by
      have yes:=legal (k+1) (by omega) h
      have no:hole 0=false := by
        cases hz:hole 0 <;> try rfl
        have bad:=unique 0 (by omega) (k+1) (by omega) hz h
        omega
      simp [avail,no,yes]
    have small:=ih (by omega) (fun k=>v (k+1)) (fun k=>score (k+1)) rest avail hh
      (fun i hi j hj u z=>by have h:=unique (i+1) (by omega) (j+1) (by omega) u z; omega)
      (fun k hk=>step (k+1) (by omega))
    obtain ⟨a,b,c⟩:=transitions ⟨n,by omega⟩ (v 0) (v 1)
    have price' : (value (n+1) allow (v 0):ℝ)≤
        ((if hole 0 then plain (v 0) (v 1) else ordinary (v 0) (v 1)):ℝ)+(value n avail (v 1):ℝ) := by
      cases h0:hole 0
      · cases allow
        · simpa only [avail, h0, Bool.false_eq_true, ite_false, Bool.false_and, Rat.cast_add]
            using (Rat.cast_le (K := ℝ)).2 a
        · simpa only [avail, h0, Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and, Rat.cast_add]
            using (Rat.cast_le (K := ℝ)).2 b
      · have ok := legal 0 (by omega) h0
        simpa only [avail, h0, ok, Bool.not_true, Bool.true_and, ite_true, Rat.cast_add]
          using (Rat.cast_le (K := ℝ)).2 c
    have first:=step 0 (by omega)
    rw [Finset.sum_range_succ']
    linarith only [price',first,small]

end
end DiskCovering.N28.Lower.B17.FourCut
