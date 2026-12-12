module

public import DiskCovering.N30.Lower.B18.TwoEarsZeroPhysical
meta import DiskCovering.N30.Lower.B18.TwoEarsZeroPhysical

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq length_vsub_swap vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators
noncomputable section

def faceLeaf (p w k μ fee l u a b : ℚ) : Bool:=
  let X:=hiSin l u
  let Y:=hiSin a b
  let Z:=hiSin (l+a) (u+b)
  decide (3.141593<l+a ∨ (|mid l u|≤7 ∧ |mid a b|≤7 ∧ |mid (l+a) (u+b)|≤7 ∧
    2*X*Y*Z+p*u+max (w*a) (w*b)+4*k*X^2+4*μ*Z^2≤fee))

def faceTree (p w v μ fee : ℚ) : ℕ→Bool→ℚ→ℚ→ℚ→ℚ→Bool
  | 0,_,l,u,a,b=>faceLeaf p w v μ fee l u a b
  | k+1,s,l,u,a,b=>if faceLeaf p w v μ fee l u a b then true else
      if s then faceTree p w v μ fee k false l (mid l u) a b && faceTree p w v μ fee k false (mid l u) u a b
      else faceTree p w v μ fee k true l u a (mid a b) && faceTree p w v μ fee k true l u (mid a b) b

theorem face_checked : faceTree (1/2) 1.25 (1/3) 0 4.49 23 true 0 3.1416 0 3.1416=true:=by native_decide

theorem supported (p w v μ fee : ℚ) {depth : ℕ} (p0 : 0≤p) (v0 : 0≤v) (μ0 : 0≤μ)
    (accepted : faceTree p w v μ fee depth true 0 3.1416 0 3.1416=true) {x y : ℝ} (pos : 0≤x) (py : 0≤y) (total : x+y≤Real.pi) :
    2*Real.sin x*Real.sin y*Real.sin (x+y)+(p:ℝ)*x+(w:ℝ)*y+4*(v:ℝ)*(Real.sin x)^2+4*(μ:ℝ)*(Real.sin (x+y))^2≤(fee:ℝ):=by
  let goal:=2*Real.sin x*Real.sin y*Real.sin (x+y)+(p:ℝ)*x+(w:ℝ)*y+4*(v:ℝ)*(Real.sin x)^2+4*(μ:ℝ)*(Real.sin (x+y))^2≤(fee:ℝ)
  have sx:=Real.sin_nonneg_of_nonneg_of_le_pi pos (by linarith only [total,py])
  have sy:=Real.sin_nonneg_of_nonneg_of_le_pi py (by linarith only [total,pos])
  have sz:=Real.sin_nonneg_of_nonneg_of_le_pi (add_nonneg pos py) total
  have leaf (l u a b : ℚ) (xl : (l:ℝ)≤x) (xr : x≤(u:ℝ)) (yl : (a:ℝ)≤y) (yr : y≤(b:ℝ)) (yes : faceLeaf p w v μ fee l u a b=true) : goal:=by
    dsimp only [faceLeaf] at yes
    rcases of_decide_eq_true yes with no|⟨ax,ay,az,paid⟩
    · have bad : (3.141593:ℝ)<(l:ℝ)+(a:ℝ):=by
        have c:=Rat.cast_lt (K:=ℝ).mpr no
        push_cast at c
        norm_num at c ⊢
        exact c
      linarith only [bad,total,xl,yl,Real.pi_lt_d6]
    let A:=hiSin l u;let B:=hiSin a b;let C:=hiSin (l+a) (u+b)
    have bx : Real.sin x≤(A:ℝ):=(enclosure l u ax xl xr sx).2
    have q : Real.sin y≤(B:ℝ):=(enclosure a b ay yl yr sy).2
    have r : Real.sin (x+y)≤(C:ℝ):=(enclosure (l+a) (u+b) az (by push_cast;linarith only [xl,yl])
      (by push_cast;linarith only [xr,yr]) sz).2
    have product:=mul_le_mul (mul_le_mul bx q sy (sx.trans bx)) r sz (mul_nonneg (sx.trans bx) (sy.trans q))
    have bound : 2*(A:ℝ)*(B:ℝ)*(C:ℝ)+(p:ℝ)*(u:ℝ)+max ((w:ℝ)*(a:ℝ)) ((w:ℝ)*(b:ℝ))+4*(v:ℝ)*(A:ℝ)^2+4*(μ:ℝ)*(C:ℝ)^2≤(fee:ℝ):=by exact_mod_cast paid
    have rat0 : (0:ℝ)≤(v:ℝ):=Rat.cast_nonneg.mpr v0
    have sector : (w:ℝ)*y≤max ((w:ℝ)*(a:ℝ)) ((w:ℝ)*(b:ℝ)):=by
      rcases le_total 0 (w:ℝ) with plus|minus
      · exact (mul_le_mul_of_nonneg_left yr plus).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left yl minus).trans (le_max_left _ _)
    dsimp only [goal]
    linarith only [product,bound,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sx bx 2) rat0,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sz r 2) (Rat.cast_nonneg.mpr μ0),mul_le_mul_of_nonneg_left xr (Rat.cast_nonneg.mpr p0),sector]
  have all (k : ℕ) (s : Bool) (l u a b : ℚ) (xl : (l:ℝ)≤x) (xr : x≤(u:ℝ)) (yl : (a:ℝ)≤y) (yr : y≤(b:ℝ))
      (yes : faceTree p w v μ fee k s l u a b=true) : goal:=by
    induction k generalizing s l u a b with
    | zero=>exact leaf l u a b xl xr yl yr yes
    | succ k ih=>
      by_cases ok : faceLeaf p w v μ fee l u a b=true
      · exact leaf l u a b xl xr yl yr ok
      cases s
      · simp only [faceTree,ok,ite_false,Bool.false_eq_true,Bool.and_eq_true] at yes
        rcases le_total y (mid a b:ℝ) with l|r
        · exact ih true _ _ _ _ xl xr yl l yes.1
        · exact ih true _ _ _ _ xl xr r yr yes.2
      · simp only [faceTree,ok,Bool.false_eq_true,ite_false,ite_true,Bool.and_eq_true] at yes
        rcases le_total x (mid l u:ℝ) with l|r
        · exact ih false _ _ _ _ xl l yl yr yes.1
        · exact ih false _ _ _ _ r xr yl yr yes.2
  apply all depth true 0 3.1416 0 3.1416 _ _ _ _ accepted
  · simpa using pos
  · norm_num;linarith only [total,py,Real.pi_lt_d6]
  · simpa using py
  · norm_num;linarith only [total,pos,Real.pi_lt_d6]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def sideSq (a b : Fin D.m):=(length (vsub (D.center a) (D.center b))/upperRadius)^2

/-- All three sine-law rods and the determinant use the same physical circumradius. -/
theorem circle_data (hU : D.rho<upperRadius) (g : D.Face) {s C B : Fin D.m}
    (sm : s∈g.val) (cm : C∈g.val) (bm : B∈g.val) (sc : s≠C) (sb : s≠B) (ne : C≠B) :
    let x:=angleAt s g;let y:=angleAt C g;let z:=angleAt B g
    ∃R : ℝ,0≤R ∧ R≤1 ∧ x+y+z=Real.pi ∧
      area g upperRadius=2*R^2*Real.sin x*Real.sin y*Real.sin z ∧
      sideSq D B C=4*R^2*(Real.sin x)^2 ∧ sideSq D s B=4*R^2*(Real.sin y)^2 ∧
      sideSq D C s=4*R^2*(Real.sin z)^2:=by
  let p:=D.center s;let q:=D.center C;let d:=D.center B
  let o:=D.witness g;let rad:=length (vsub p o)
  let x:=vertexAngle p q d;let y:=vertexAngle q d p;let z:=vertexAngle d p q
  have ax : angleAt s g=x:=named_angle sm cm bm sc sb ne
  have ay : angleAt C g=y:=named_angle cm bm sm ne sc.symm sb.symm
  have az : angleAt B g=z:=named_angle bm sm cm sb.symm ne.symm sc
  have ar:=named_area (r:=upperRadius) sm cm bm sc sb ne
  have pos : orient p q d≠0:=D.normalizedCover.no_three_collinear _ _ _ sc ne sb
  have cq : sqDist q o=rad^2:=by
    have hs:=D.witness_nearest g sm
    have hq:=D.witness_nearest g cm
    have eqd:=le_antisymm (hq.2 s) (hs.2 C)
    calc
      _=sqDist o q:=sqDist_swap _ _
      _=sqDist o p:=eqd
      _=rad^2:=by dsimp only [rad]; rw [length_sq];exact sqDist_swap _ _
  have cd : sqDist d o=rad^2:=by
    have hs:=D.witness_nearest g sm
    have hd:=D.witness_nearest g bm
    have eqd:=le_antisymm (hd.2 s) (hs.2 B)
    calc
      _=sqDist o d:=sqDist_swap _ _
      _=sqDist o p:=eqd
      _=rad^2:=by dsimp only [rad]; rw [length_sq];exact sqDist_swap _ _
  have cp : sqDist p o=rad^2:=by dsimp only [rad];rw [length_sq];rfl
  have rad0 : 0≤rad:=length_nonneg _
  have rad1 : rad≤upperRadius:=by
    apply (sq_le_sq₀ rad0 (by norm_num [upperRadius,upperRadiusQ])).mp
    rw [←cp,sqDist_swap]
    exact (D.witness_rods g sm).trans (pow_le_pow_left₀ D.radius_nonneg hU.le 2)
  have bar:=DiskCovering.Geometry.Basic.TriangleChordAngles.actual_sine rad0 cp cq cd pos
  have first:=DiskCovering.Geometry.Basic.TriangleChordAngles.actual_sine rad0 cq cd cp (show orient q d p≠0 by rwa [orient_rotate p q d])
  have last:=DiskCovering.Geometry.Basic.TriangleChordAngles.actual_sine rad0 cd cp cq (show orient d p q≠0 by rwa [orient_rotate q d p,orient_rotate p q d])
  change length (vsub q d)=2*rad*Real.sin x at bar
  change length (vsub d p)=2*rad*Real.sin y at first
  change length (vsub p q)=2*rad*Real.sin z at last
  rw [length_vsub_swap p q] at last
  have tri : x+y+z=Real.pi:=DiskCovering.Geometry.Basic.TriangleChordAngles.triangle_angle_sum pos
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  refine ⟨rad/upperRadius,div_nonneg rad0 ur.le,(div_le_one ur).mpr rad1,?_,?_,?_,?_,?_⟩
  · simpa only [ax,ay,az] using tri
  · rw [ax,ay,az,ar]
    change |cross (vsub q p) (vsub d p)|/(2*upperRadius^2)=_
    rw [abs_cross,last,first]
    change _*_*Real.sin x/(2*upperRadius^2)=_
    ring
  · rw [ax];change (length (vsub d q)/upperRadius)^2=_
    rw [length_vsub_swap d q,bar];ring
  · rw [ay];change (length (vsub p d)/upperRadius)^2=_
    rw [length_vsub_swap p d,first];ring
  · rw [az];change (length (vsub q p)/upperRadius)^2=_
    rw [last];ring

theorem original_legs (p w b μ fee : ℝ) (b0 : 0≤b) (μ0 : 0≤μ)
    (analytic : ∀ x y : ℝ,0≤x → 0≤y → x+y≤Real.pi →
       2*Real.sin x*Real.sin y*Real.sin (x+y)+p*x+w*y+4*b*(Real.sin x)^2+4*μ*(Real.sin (x+y))^2≤fee)
    (hU : D.rho<upperRadius) {f : Subscribers D} {c j : Fin D.B} {s : Fin D.m} (shell : f.val.val∩Q D={s})
    (ne : O D c≠O D j) (cm : O D c∈f.val.val) (bm : O D j∈f.val.val) :
    area f.val upperRadius+p*sector D (Q D) f.val+w*angleAt (O D c) f.val+
      b*sideSq D (O D j) (O D c)+μ*sideSq D (O D c) s≤fee:=by
  let g:=f.val
  let C:=O D c;let B:=O D j
  have eq:=shell
  have hit : s∈g.val∩Q D:=by rw [show g.val∩Q D={s} from eq];simp
  obtain ⟨sm,inner⟩:=Finset.mem_inter.mp hit
  have sc : s≠C:=fun e=>by dsimp only [C] at e;exact out D c (e ▸ inner)
  have sb : s≠B:=fun e=>by dsimp only [B] at e;exact out D j (e ▸ inner)
  have sec : sector D (Q D) g=angleAt s g:=by rw [sector_on,eq,Finset.sum_singleton]
  obtain ⟨r,r0,r1,tri,areaR,rodX,_,rodZ⟩:=circle_data D hU g sm cm bm sc sb ne
  let x:=angleAt s g;let y:=angleAt C g;let z:=angleAt B g
  have sx:=angle_domain sm;have sy:=angle_domain cm;have sz:=angle_domain bm
  have sine : Real.sin (x+y)=Real.sin z:=by rw [show x+y=Real.pi-z by linarith only [tri],Real.sin_pi_sub]
  have bill:=analytic x y sx.1 sy.1 (by linarith only [tri,sz.1])
  rw [sine] at bill
  have product:=mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi sx.1 sx.2)
    (Real.sin_nonneg_of_nonneg_of_le_pi sy.1 sy.2)) (Real.sin_nonneg_of_nonneg_of_le_pi sz.1 sz.2)
  have r2 : r^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ r0 r1 2
  have A:=mul_le_mul_of_nonneg_right r2 product
  have Bx:=mul_le_mul_of_nonneg_right r2 (mul_nonneg b0 (sq_nonneg (Real.sin x)))
  have Bz:=mul_le_mul_of_nonneg_right r2 (mul_nonneg μ0 (sq_nonneg (Real.sin z)))
  change area g upperRadius+p*sector D (Q D) g+w*y+b*sideSq D B C+μ*sideSq D C s≤fee
  rw [sec,areaR,rodX,rodZ]
  linarith only [bill,A,Bx,Bz]

theorem original_with (w b fee : ℝ) (b0 : 0≤b)
    (analytic : ∀ x y : ℝ,0≤x → 0≤y → x+y≤Real.pi →
       2*Real.sin x*Real.sin y*Real.sin (x+y)+x/2+w*y+4*b*(Real.sin x)^2≤fee)
    (hU : D.rho<upperRadius) {f : Subscribers D} {c j : Fin D.B}
    (ne : O D c≠O D j) (cm : O D c∈f.val.val) (bm : O D j∈f.val.val) :
    area f.val upperRadius+(1/2)*sector D (Q D) f.val+w*angleAt (O D c) f.val+
      b*(length (vsub (D.center (O D j)) (D.center (O D c)))/upperRadius)^2≤fee:=by
  obtain ⟨s,eq⟩:=Finset.card_eq_one.mp (Finset.mem_filter.mp f.property).2
  have pay:=original_legs D (1/2) w b 0 fee b0 le_rfl (fun x y hx hy ht=>by linarith only [analytic x y hx hy ht])
    hU (f:=f) eq ne cm bm
  simpa only [zero_mul,add_zero,sideSq] using pay

theorem original (hU : D.rho<upperRadius) {f : Subscribers D} {c b : Fin D.B}
    (ne : O D c≠O D b) (cm : O D c∈f.val.val) (bm : O D b∈f.val.val) :
    area f.val upperRadius+(1/2)*sector D (Q D) f.val+1.25*angleAt (O D c) f.val+
      (length (vsub (D.center (O D b)) (D.center (O D c)))/upperRadius)^2/3≤4.49:=by
  have a:=original_with D 1.25 (1/3) 4.49 (by norm_num) (fun x y hx hy ht=>by
    have z:=supported (1/2) 1.25 (1/3) 0 4.49 (by norm_num) (by norm_num) (by norm_num) face_checked hx hy ht
    norm_num only [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_zero] at z
    linarith only [z]) hU (f:=f) ne cm bm
  linarith only [a]

end
end DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero
