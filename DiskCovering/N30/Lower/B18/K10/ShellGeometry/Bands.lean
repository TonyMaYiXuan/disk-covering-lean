module

public import DiskCovering.N30.Lower.B18.K10.ShellGeometry.Shadow
public import DiskCovering.N30.Lower.B18.K10.ShellGeometry.Arc
public import DiskCovering.N30.Lower.B18.K10.Ears.Directed

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBands
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile K9.Shell.Ears.NinePath K9.Shell.Ears.TwoEars.Fan TwoEars.Fan
open Bare.Circles.B18Actual.TenBareCircleBounds Ears.B18Actual.TenEarRadius Ears.B18Actual.TenEarVariance Ears.B18Actual.TenEarBox Ears.B18Actual.TenEarDirected K9.Shell.Ears.NinePath.Ring

abbrev Band:=Fin 71
def lowRad (j : Band) : Nat:=if j=0 then 1586 else 1745+5*j.val
def highRad (j : Band) : Nat:=1750+5*j.val
def witness (j : Band) : ℚ:=unit (highRad j)+1
def credit (j : Band) : ℚ:=
  max 0 ((Bare.Circles.B18Actual.TenBareCircleData.single.map fun (t,w)=>(w:ℚ)/1000000*quote t (lowRad j) (highRad j)).sum-1/5000)
def minHeight (cut : Bool) (j : Band) : ℚ:=
  let w:=witness j
  if cut then ((Classification.B17Profile.Switch.SeventeenProfile.q-1)^2-1-w^2)/(2*w) else (Classification.B17Profile.Switch.SeventeenProfile.q-w)/2
def chordMax (cut : Bool) (j : Band) :=1-(minHeight cut j)^2
def trim (cut : Bool) (j : Band) (B : K9.Shell.Ears.TwoEars.Fan.Double.Box) :=
  {B with T:=min (min B.T (footCap cut B)) (DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellShadow.upper (witness j) B.x+DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellShadow.upper (witness j) B.y)}
def leaf (cut : Bool) (j : Band) (i k : Nat) (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) :=
  let A:=image r
  let B:=trim cut j A
  let z:=chordMax cut j
  let E:=demand cut i k r+credit j
  decide (0≤r.x ∧ r.X≤2 ∧ 0≤r.y ∧ r.Y≤2 ∧ 0<B.x ∧ 0<B.y ∧ B.X≤Classification.B17Profile.Switch.SeventeenProfile.q ∧ B.Y≤Classification.B17Profile.Switch.SeventeenProfile.q ∧
    0≤B.t ∧ B.T≤0.566) &&
    (decide (B.T<B.t ∨ B.X<B.x ∨ B.Y<B.y ∨ witness j+1<B.x ∨ witness j+1<B.y ∨
      81/100<gapSq B ∨ z<K9.Shell.Ears.NinePath.Ring.Boundary.near B ∨ (cut=false ∧ E≤ -1.65146)) ||
     DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellArc.tree (K9.Shell.Ears.NinePath.Ring.Boundary.near B) (min (farSq B) z) (-E-K9.Shell.Ears.NinePath.Ring.Boundary.amount curve B) 18 0 1.571)
def search (cut : Bool) (j : Band) (i k : Nat) : Nat→K9.Shell.Ears.TwoEars.Fan.Double.Box→Bool
  | 0,r=>leaf cut j i k r
  | t+1,r=>leaf cut j i k r || (search cut j i k t (r.children (axis r)).1 &&
    search cut j i k t (r.children (axis r)).2)

abbrev Book (cut : Bool) (j : Band) :=∀i k : Fin 79,search cut j i.val k.val 48 (box cut i.val k.val)=true

noncomputable section
def mass (s : ℝ) :=
  (Bare.Circles.B18Actual.TenBareCircleData.single.map fun (t,w)=>(w:ℝ)/1000000*Bare.B18Actual.TenBareCircles.arc (unit t) s).sum

theorem gain (j : Band) {s : ℝ} (s0 : 0≤s) (l : (unit (lowRad j):ℝ)≤s) (h:s≤(unit (highRad j):ℝ)) :
    mass s≤(credit j:ℝ)+1/5000:=by
  have whole : mass s≤(((Bare.Circles.B18Actual.TenBareCircleData.single.map fun (t,w)=>(w:ℚ)/1000000*quote t (lowRad j) (highRad j)).sum:ℚ):ℝ):=by
    unfold mass Bare.Circles.B18Actual.TenBareCircleData.single
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.cast_add,Rat.cast_mul,Rat.cast_div,
      Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_zero]
    linarith only [quoted 900 _ _ s0 l h,quoted 950 _ _ s0 l h,quoted 1000 _ _ s0 l h,
      quoted 1050 _ _ s0 l h,quoted 1100 _ _ s0 l h]
  have ok:=le_max_right (0:ℚ)
    ((Bare.Circles.B18Actual.TenBareCircleData.single.map fun (t,w)=>(w:ℚ)/1000000*quote t (lowRad j) (highRad j)).sum-1/5000)
  change _≤credit j at ok
  let bill:ℚ:=(Bare.Circles.B18Actual.TenBareCircleData.single.map fun (t,w)=>(w:ℚ)/1000000*quote t (lowRad j) (highRad j)).sum
  have t : ((bill-1/5000:ℚ):ℝ)≤(credit j:ℝ):=by exact_mod_cast ok
  change mass s≤(bill:ℝ) at whole
  push_cast at t
  linarith only [whole,t]

structure Actual (cut : Bool) (j : Band) (g V d x y area : ℝ) : Prop where
  left : x≤(witness j:ℝ)+1
  right : y≤(witness j:ℝ)+1
  gap : g≤Proof.Obstruction.TwoCircleObstruction.halfAngle (witness j) x+Proof.Obstruction.TwoCircleObstruction.halfAngle (witness j) y
  chord : d≤(chordMax cut j:ℝ)
  apex : area≤Ears.B18Actual.TenEarChord.fee (9/20) (Real.arcsin (Real.sqrt d))
  ordinary : cut=false → 7.85*g-1.65146≤V-area

theorem local_price {cut : Bool} {g a b V d x y area : ℝ} (e : Edge cut g a b V d x y) (j : Band)
    (physical : Actual cut j g V d x y area) (v : (x-y)^2≤81/100)
    (F : ∃t u : ℝ,Foot x t ∧ Foot y u ∧ g≤t+u+(if cut then 0.44 else 0))
    (i k : Nat) (ix : ⌊50*coordinate x⌋₊=i) (iy : ⌊50*coordinate y⌋₊=k)
    (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) (fit : K9.Shell.Ears.TwoEars.Fan.Double.Fits r (coordinate x) (coordinate y) g) (ok : leaf cut j i k r=true) (dir : Fin 3) :
    7.85*g+ask cut dir x y+(credit j:ℝ)≤V-area:=by
  let E:=demand cut i k r+credit j
  let A:=image r
  let B:=trim cut j A
  obtain ⟨s,yes⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨x0,X,y0,Y,lx,ly,ux,uy,gl,gu⟩:=of_decide_eq_true s
  have measured:=Ears.B18Actual.TenEarBox.measured e r fit x0 X y0 Y
  have fp:=foot_bound A measured lx ux ly uy F
  have shadow:=physical.gap.trans (add_le_add (DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellShadow.bound measured.1.1) (DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellShadow.bound measured.2.1.1))
  have atB : K9.Shell.Ears.TwoEars.Fan.Double.Fits B x y g:=by
    refine ⟨measured.1,measured.2.1,measured.2.2.1,?_⟩
    change g≤((min (min A.T (footCap cut A)) (_+_):ℚ):ℝ)
    rw [Rat.cast_min,Rat.cast_min,Rat.cast_add]
    exact le_min (le_min measured.2.2.2 fp) shadow
  have tight:=tighter e B atB lx ly gl gu v
  obtain ⟨near,_,wedge⟩:=K9.Shell.Ears.NinePath.Ring.Boundary.box_bounds e B atB lx ly gl gu
  have p:=posted (cut := cut) r fit i k ix iy dir
  have total : ask cut dir x y+(credit j:ℝ)≤(E:ℝ):=by
    dsimp only [E];rw [Rat.cast_add];linarith only [p]
  rcases Bool.or_eq_true_iff.mp yes with dead|paid
  · rcases of_decide_eq_true dead with gbad|xbad|ybad|farX|farY|diff|large|⟨c,baseline⟩
    · exact False.elim ((not_lt_of_ge (atB.2.2.1.trans atB.2.2.2)) (Rat.cast_lt.mpr gbad))
    · exact False.elim ((not_lt_of_ge (atB.1.1.trans atB.1.2)) (Rat.cast_lt.mpr xbad))
    · exact False.elim ((not_lt_of_ge (atB.2.1.1.trans atB.2.1.2)) (Rat.cast_lt.mpr ybad))
    · have imp : (witness j:ℝ)+1<(B.x:ℝ):=by exact_mod_cast farX
      exact False.elim ((not_lt_of_ge (atB.1.1.trans physical.left)) imp)
    · have imp : (witness j:ℝ)+1<(B.y:ℝ):=by exact_mod_cast farY
      exact False.elim ((not_lt_of_ge (atB.2.1.1.trans physical.right)) imp)
    · have imp : 81/100<(gapSq B:ℝ):=by
        have h := Rat.cast_lt (K := ℝ).mpr diff
        push_cast at h
        exact h
      exact False.elim ((not_lt_of_ge tight.1) imp)
    · exact False.elim ((not_lt_of_ge (near.trans physical.chord)) (Rat.cast_lt.mpr large))
    · have low : (E:ℝ)≤ -1.65146:=by
        have h := Rat.cast_le (K := ℝ).mpr baseline
        push_cast at h; dsimp only [E]; push_cast; norm_num at h ⊢; exact h
      linarith only [total,low,physical.ordinary c]
  · obtain ⟨z,_,_,sq,_⟩:=e.located
    have d0 : 0≤d:=by linarith only [sq,sq_nonneg z.rod]
    have d1 : d≤1:=by linarith only [sq,pow_le_pow_left₀ z.rod_pos.le z.rod_hi 2]
    have rs:=Real.sq_sqrt d0
    have rt : Real.sqrt d≤1:=(sq_le_sq₀ (Real.sqrt_nonneg d) zero_le_one).mp (by simpa [rs] using d1)
    let t:=Real.arcsin (Real.sqrt d)
    have sin2 : (Real.sin t)^2=d:=by rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg d]) rt,rs]
    have price:=DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellArc.payment 18 0 1.571 paid (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg d))
      (Real.arcsin_le_pi_div_two _) (by rw [sin2];exact near) (by rw [sin2,Rat.cast_min];exact le_min tight.2 physical.chord)
      (by norm_num) (by simp)
      (by norm_num;linarith only [Real.arcsin_le_pi_div_two (Real.sqrt d),Real.pi_lt_d6])
    have turn:=wedge curve
    have hcs : (curve.slope : ℝ) = 7.85 := by norm_num [curve]
    have hcl : (curve.last : ℝ) = 0 := by norm_num [curve]
    have hcd : (curve.side : ℝ) = 0 := by norm_num [curve]
    rw [hcs, hcl, hcd] at turn
    simp only [add_zero, zero_mul, sub_zero] at turn
    dsimp only [Ears.B18Actual.TenEarArcPrice.price] at price
    push_cast at price
    dsimp only [B, A] at turn
    dsimp only [E] at total
    push_cast at total
    linarith only [total,turn,price,physical.apex]

theorem sound {cut : Bool} {g a b V d x y area : ℝ} (e : Edge cut g a b V d x y) (j : Band)
    (physical : Actual cut j g V d x y area) (v : (x-y)^2≤81/100)
    (F : ∃t u : ℝ,Foot x t ∧ Foot y u ∧ g≤t+u+(if cut then 0.44 else 0))
    (i k : Nat) (ix : ⌊50*coordinate x⌋₊=i) (iy : ⌊50*coordinate y⌋₊=k)
    (n : Nat) (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) (fit : K9.Shell.Ears.TwoEars.Fan.Double.Fits r (coordinate x) (coordinate y) g)
    (ok : search cut j i k n r=true) (dir : Fin 3) : 7.85*g+ask cut dir x y+(credit j:ℝ)≤V-area:=by
  induction n generalizing r with
  | zero=>exact local_price e j physical v F i k ix iy r fit ok dir
  | succ n ih=>
    rcases Bool.or_eq_true_iff.mp ok with paid|kids
    · exact local_price e j physical v F i k ix iy r fit paid dir
    · obtain ⟨l,h⟩:=Bool.and_eq_true_iff.mp kids
      rcases K9.Shell.Ears.TwoEars.Fan.Double.choose_half r (axis r) fit with left|right
      · exact ih _ left l
      · exact ih _ right h

theorem root {cut : Bool} {g a b V d x y area : ℝ} (e : Edge cut g a b V d x y) (j : Band)
    (physical : Actual cut j g V d x y area) (variance : (x-y)^2≤81/100)
    (feet : ∃t u : ℝ,Foot x t ∧ Foot y u ∧ g≤t+u+(if cut then 0.44 else 0))
    (cert : Book cut j) (dir : Fin 3) : 7.85*g+ask cut dir x y+(credit j:ℝ)≤V-area:=by
  have locate (z : ℝ) (h : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤z ∧ z≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)) :
      ∃i : Fin 79,⌊50*coordinate z⌋₊=i.val ∧ (i.val:ℝ)/50≤coordinate z ∧ coordinate z≤(i.val+1)/50:=by
    have bounds:=Ears.B18Actual.TenEarRadius.original h.1 h.2
    let v:=⌊50*coordinate z⌋₊
    have L : (v:ℝ)≤50*coordinate z:=Nat.floor_le (mul_nonneg (by norm_num) bounds.1)
    have H : 50*coordinate z<(v:ℝ)+1:=Nat.lt_floor_add_one _
    have num : (v:ℝ)<79:=by linarith only [L,bounds.2.1,Real.pi_lt_d6]
    exact ⟨⟨v,by exact_mod_cast num⟩,rfl,by linarith only [L],by linarith only [H]⟩
  obtain ⟨i,ix,L,H⟩:=locate x e.xrange
  obtain ⟨k,iy,A,B⟩:=locate y e.yrange
  obtain ⟨s,_,_,_,_⟩:=e.located
  have fit : K9.Shell.Ears.TwoEars.Fan.Double.Fits (box cut i.val k.val) (coordinate x) (coordinate y) g:=by
    dsimp only [box,K9.Shell.Ears.TwoEars.Fan.Double.Fits];push_cast
    exact ⟨⟨L,H⟩,⟨A,B⟩,s.tx.le,by cases cut <;> simpa using e.short⟩
  exact sound e j physical variance feet i k ix iy 48 _ fit (cert i k) dir

theorem band_or_empty {s : ℝ} (lo : 1.586≤s) :
    (∃j : Band,(unit (lowRad j):ℝ)≤s ∧ s≤(unit (highRad j):ℝ)) ∨ mass s=0:=by
  by_cases near:s≤2.10
  · apply Or.inl
    by_cases low:s≤1.750
    · exact ⟨0,by unfold lowRad unit;norm_num at lo ⊢;exact lo,by unfold highRad unit;norm_num at low ⊢;exact low⟩
    · let m:=min 69 ⌊200*(s-1.750)⌋₊
      have le:m≤69:=min_le_left _ _
      let j : Band:=⟨m+1,by omega⟩
      have nonzero : j≠0:=by intro z;have h:=congrArg Fin.val z;change m+1=0 at h;omega
      have L:=Nat.floor_le (by linarith only [low] : 0≤200*(s-1.750))
      have H:=Nat.lt_floor_add_one (200*(s-1.750))
      have minLeft:(m:ℝ)≤(⌊200*(s-1.750)⌋₊:ℕ):=by exact_mod_cast min_le_right 69 _
      refine ⟨j,?_,?_⟩
      · rw [lowRad,ite_eq_right nonzero];dsimp only [j,unit];push_cast
        linarith only [minLeft,L]
      · by_cases cap:⌊200*(s-1.750)⌋₊≤69
        · dsimp only [j,m,highRad,unit];rw [min_eq_right cap];push_cast;linarith only [H]
        · dsimp only [j,m,highRad,unit];rw [min_eq_left (by omega)]
          convert near using 1; norm_num
  · apply Or.inr
    have unused (t : Nat) (p: 0<t) (h : t≤1100) : Bare.B18Actual.TenBareCircles.arc (unit t) s=0:=by
      apply Bare.B18Actual.TenBareCircles.empty
      · dsimp [unit];push_cast;positivity
      · dsimp [unit];push_cast
        have t' : (t:ℝ)≤1100:=by exact_mod_cast h
        linarith only [near,t']
    unfold mass Bare.Circles.B18Actual.TenBareCircleData.single
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      unused 900 (by decide) (by decide),unused 950 (by decide) (by decide),
      unused 1000 (by decide) (by decide),unused 1050 (by decide) (by decide),
      unused 1100 (by decide) (by decide),mul_zero,zero_add]

end
end DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellBands
