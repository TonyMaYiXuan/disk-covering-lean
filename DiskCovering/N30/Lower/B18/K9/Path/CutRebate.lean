module

public import DiskCovering.N30.Lower.B18.K9.Path.Rebate
meta import DiskCovering.N30.Lower.B18.K9.Path.Rebate

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Path.NinePath.Rebate
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.OriginalEars
noncomputable section

def line (i : Fin 3) : ChordBill :=
  ⟨0,(i.val:ℚ),1/2,if i=0 then 1.874 else if i=1 then 2.825 else 3.811⟩

def pay (i : Fin 3) (l u : ℚ) : Prop :=
  let r:=line i
  let s:=Classification.ThreeEdge.Price.sine l
  let w:=s*Classification.ThreeEdge.Price.cosine u+r.quad*s^2
  let v:=r.cap+9.6*u-3.26
  let L:=q-1
  let c:=0.168*(3.807^2-L^2)
  v≤w*L^2+2*c ∧ v≤w*L*3.807+c ∧ v≤w*3.807^2

instance (i : Fin 3) (l u : ℚ) : Decidable (pay i l u):=by unfold pay;infer_instance

def tree : ℕ→ℚ→ℚ→Bool
  | 0,l,u=>decide (∃i,pay i l u)
  | k+1,l,u=>if ∃i,pay i l u then true else tree k l ((l+u)/2) && tree k ((l+u)/2) u

theorem cut_checked : tree 18 0 0.5654=true:=by native_decide
theorem lines_checked : ∀i,cutTree (line i) 15 0 32768=true:=by native_decide

theorem geometry {a b : Point} {t d : ℝ} (G : EarGeometry a b t d)
    {s v k : ℝ} (s0 : 0≤s) (v0 : 0≤v) (r0 : 0≤k) (sl : s≤Real.sin (t/2)) (vl : v≤Real.cos (t/2)) :
    ((q:ℝ)*length a)*((q:ℝ)*length b)*(s*v+k*s^2)≤cross a b/(2*upperRadius^2)+k*d^2:=by
  let x:=(q:ℝ)*length a;let y:=(q:ℝ)*length b
  let A:=cross a b/(2*upperRadius^2)
  let U:=upperRadius
  let h:=Real.sqrt (length a*length b)
  have Upos : 0<U:=by norm_num [U,upperRadius,upperRadiusQ]
  have qi : (q:ℝ)*U=1:=by norm_num [q,U,upperRadius,upperRadiusQ]
  have eq : x*y*U^2=h^2:=by
    rw [show x*y*U^2=((q:ℝ)*U)^2*(length a*length b) by dsimp only [x,y];ring,qi,
      show h^2=length a*length b from Real.sq_sqrt (mul_nonneg (length_nonneg _) (length_nonneg _))]
    ring
  have xy0 : 0≤x*y:=by
    have q0 : 0≤(q:ℝ):=by norm_num [q,upperRadiusQ]
    exact mul_nonneg (mul_nonneg q0 (length_nonneg _)) (mul_nonneg q0 (length_nonneg _))
  have area : A=x*y*(Real.sin (t/2)*Real.cos (t/2)):=by
    apply mul_right_cancel₀ (sq_pos_of_pos Upos).ne'
    have p:=(eq_div_iff (sq_pos_of_pos Upos).ne').mp G.area
    change A*U^2=h^2*(Real.sin (t/2)*Real.cos (t/2)) at p
    rw [←eq] at p
    linarith only [p]
  have crossBound:=mul_le_mul_of_nonneg_left (mul_le_mul sl vl v0 (s0.trans sl)) xy0
  rw [←area] at crossBound
  have h0 : 0≤h:=Real.sqrt_nonneg _
  have rod:=pow_le_pow_left₀ (mul_nonneg h0 (s0.trans sl)) G.rod 2
  have scaled : (x*y*(Real.sin (t/2))^2)*U^2≤d^2*U^2:=by
    change (h*Real.sin (t/2))^2≤(U*d)^2 at rod
    rw [mul_pow,←eq] at rod
    nlinarith only [rod]
  have d2:=le_of_mul_le_mul_right scaled (sq_pos_of_pos Upos)
  have inc:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0 sl 2) xy0
  have part:=mul_le_mul_of_nonneg_left (inc.trans d2) r0

  change x*y*(s*v+k*s^2)≤A+k*d^2
  nlinarith only [crossBound,part]

theorem priced {a b : Point} {t d : ℝ} (G : EarGeometry a b t d)
    (lowA : (q:ℝ)-1≤(q:ℝ)*length a) (lowB : (q:ℝ)-1≤(q:ℝ)*length b) :
    9.6*t-3.26-bill (((q:ℝ)*length a)^2)-bill (((q:ℝ)*length b)^2)≤
      cross a b/(2*upperRadius^2)-chordCapacity (1/2) d:=by
  let x:=(q:ℝ)*length a;let y:=(q:ℝ)*length b
  let A:=cross a b/(2*upperRadius^2)
  let goal:=9.6*t-3.26-bill (x^2)-bill (y^2)≤A-chordCapacity (1/2) d
  have leaf (l u : ℚ) (lo : 0≤l) (hi : u≤2) (left : (l:ℝ)≤t) (right : t≤(u:ℝ))
      (ok : ∃i,pay i l u) : goal:=by
    obtain ⟨i,aa,ab,bb⟩:=ok
    let r:=line i
    let s:=Classification.ThreeEdge.Price.sine l;let v:=Classification.ThreeEdge.Price.cosine u
    let k:=s*v+r.quad*s^2
    have k0 : 0≤r.quad:=by change 0≤(i.val:ℚ);positivity
    have r0:=(Rat.cast_nonneg (K:=ℝ)).mpr k0
    have tariff:=chord_support r ⟨le_rfl,k0⟩ (lines_checked i) G.d0 G.d1
    have hlin : (r.lin:ℝ)=0:=by simp [r,line]
    have hang : (r.angle:ℝ)=1/2:=by simp [r,line]
    rw [hlin,hang] at tariff
    have s0 : 0≤(s:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
    have v0 : 0≤(v:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
    have positive : 0≤(k:ℝ):=by dsimp only [k];push_cast;positivity
    have recv:=corners (h:=(r.cap:ℝ)+9.6*(u:ℝ)-3.26) positive lowA lowB
      (by have h:=Rat.cast_le (K:=ℝ).mpr aa;dsimp only [r,k,s,v];push_cast at h ⊢;exact h)
      (by have h:=Rat.cast_le (K:=ℝ).mpr ab;dsimp only [r,k,s,v];push_cast at h ⊢;exact h)
      (by have h:=Rat.cast_le (K:=ℝ).mpr bb;dsimp only [r,k,s,v];push_cast at h ⊢;exact h)
    obtain ⟨sl,vl⟩:=Classification.ThreeEdge.Price.half_angles lo hi left right
    have cost:=geometry G s0 v0 r0 sl vl
    dsimp only [goal,k] at recv ⊢
    push_cast at recv
    nlinarith only [recv,cost,tariff,right]
  have descend (k : ℕ) (l u : ℚ) (lo : 0≤l) (hi : u≤2) (left : (l:ℝ)≤t) (right : t≤(u:ℝ))
      (h : tree k l u=true) : goal:=by
    induction k generalizing l u with
    | zero=>exact leaf l u lo hi left right (of_decide_eq_true h)
    | succ k ih=>
      by_cases good : ∃i,pay i l u
      · exact leaf l u lo hi left right good
      simp only [tree,ite_eq_right good,Bool.and_eq_true] at h
      have order:=Rat.cast_le.mp (left.trans right)
      rcases le_total t (((l+u)/2:ℚ):ℝ) with first|second
      · exact ih l _ lo (by linarith only [hi,order]) left first h.1
      · exact ih _ u (by linarith only [lo,order]) hi second right h.2
  exact descend 18 0 0.5654 (by norm_num) (by norm_num) (by simpa using G.t0) (by exact_mod_cast G.t1) cut_checked

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem ear (hU : D.rho<upperRadius) {f : D.Face} {i : Fin D.B} (hf : f∈layer D (Q D) 1) (link : Ear D f i) :
    9.6*(Classification.ShortCaps.edgeTurn D i+Classification.ShortCaps.edgeTurn D (N D i))-3.26-value D i-value D (N D (N D i))≤
    cross (D.center (O D i)) (D.center (O D (N D (N D i))))/(2*upperRadius^2)-
      chordCapacity (1/2) (normalizedChord D upperRadius (Q D) f):=by
  have floor (z : Fin D.B) : (q:ℝ)-1≤(q:ℝ)*length (D.center (O D z)):=by
    have far:=(sub_le_sub_left hU.le 1).trans (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary z))
    have pay:=mul_le_mul_of_nonneg_left far (by norm_num [q,upperRadiusQ] : 0≤(q:ℝ))
    have qi : (q:ℝ)*upperRadius=1:=by norm_num [q,upperRadiusQ,upperRadius]
    linarith only [pay,qi]
  simpa only [value,mul_pow,length_sq,Classification.OwnerTriangle.g,Classification.OwnerTriangle.p,Classification.ShortCaps.edgeTurn] using priced (ear_geometry D hU hf link) (floor i) (floor (N D (N D i)))

end
end DiskCovering.N30.Lower.B18.K9.Path.NinePath.Rebate
