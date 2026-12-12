module

public import DiskCovering.N24.Lower.B14.SharedCurvature
public import DiskCovering.N24.Lower.B13.OriginalTriangle
public import DiskCovering.N24.Lower.B14.M23Face

@[expose] public section

namespace DiskCovering.N24.Lower.B14.SharedEdge
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq length_vsub_swap sqDist_pos)
open DiskCovering.Geometry.Radial (sqDist_swap)
open Set B13.OriginalTriangle DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.Basic.VectorAngle
noncomputable section

/-- t is the fraction of the total endpoint angle at the first endpoint.
Both original endpoint prices stay attached to their original labels. -/
def single (v t p q u x : ℝ) : ℝ :=
  v^2*fixedHeight |2*t-1| x+p*(t*x)+q*((1-t)*x)+u*(Real.pi-x)

theorem single_convex {v t p q u : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    ConvexOn ℝ (Ioo 0 Real.pi) (single v t p q u) := by
  have k : |2*t-1|∈Icc (0:ℝ) 1 := ⟨abs_nonneg _,abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩⟩
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have curv := (fixedHeight_convex k).2 hx hy ha hb hab
  simp only [smul_eq_mul] at curv ⊢
  have H := mul_le_mul_of_nonneg_left curv (sq_nonneg v)
  have C := congrArg (fun s : ℝ => u*Real.pi*s) hab
  dsimp only [single] at *
  nlinarith only [H,C]

private theorem endpoint {f : ℝ→ℝ} (h : ConvexOn ℝ (Ioo 0 Real.pi) f)
    {a b x : ℝ} (ha : a∈Ioo (0:ℝ) Real.pi) (hb : b∈Ioo (0:ℝ) Real.pi)
    (hx : x∈Icc a b) : f x ≤ max (f a) (f b) := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with eq|lt
  · have ex : x=a := le_antisymm (hx.2.trans_eq eq.symm) hx.1
    rw [ex]; exact le_max_left _ _
  let s := (x-a)/(b-a)
  have hs : 0≤s := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr lt.le)
  have h1 : s≤1 := (div_le_one (sub_pos.mpr lt)).mpr (by linarith only [hx.2])
  have s1 := sub_nonneg.mpr h1
  have hblend : (1-s)*a+s*b=x := by
    have z : s*(b-a)=x-a := div_mul_cancel₀ _ (sub_ne_zero.mpr lt.ne')
    linarith only [z]
  have H := h.2 ha hb s1 hs (show 1-s+s=1 by ring)
  simp only [smul_eq_mul,hblend] at H
  have U := mul_le_mul_of_nonneg_left (le_max_left (f a) (f b)) s1
  have V := mul_le_mul_of_nonneg_left (le_max_right (f a) (f b)) hs
  linarith only [H,U,V]

theorem single_corners {a x y v t s p q u w B : ℝ}
    (hpos : 0<a) (hhalf : a≤Real.pi/2) (hx : x∈Icc a (Real.pi-a))
    (hy : y∈Icc a (Real.pi-a)) (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1)
    (hAA : single v t p q u a + single v s p q w a ≤ B)
    (hAO : single v t p q u a + single v s p q w (Real.pi-a) ≤ B)
    (hOA : single v t p q u (Real.pi-a) + single v s p q w a ≤ B)
    (hOO : single v t p q u (Real.pi-a) + single v s p q w (Real.pi-a) ≤ B) :
    single v t p q u x+single v s p q w y≤B := by
  have ea : a∈Ioo (0:ℝ) Real.pi := ⟨hpos,by linarith [Real.pi_pos]⟩
  have eb : Real.pi-a∈Ioo (0:ℝ) Real.pi := ⟨by linarith only [ea.2],by linarith only [hpos]⟩
  have ex := endpoint (single_convex (v:=v) (p:=p) (q:=q) (u:=u) ht) ea eb hx
  have ey := endpoint (single_convex (v:=v) (p:=p) (q:=q) (u:=w) hs) ea eb hy
  rcases le_total (single v t p q u a) (single v t p q u (Real.pi-a)) with ax|ax <;>
    rcases le_total (single v s p q w a) (single v s p q w (Real.pi-a)) with ay|ay <;>
    simp only [max_eq_left,max_eq_right,ax,ay] at ex ey <;>
    first | linarith only [ex,ey,hAA] | linarith only [ex,ey,hAO] |
      linarith only [ex,ey,hOA] | linarith only [ex,ey,hOO]

theorem trig_repr {t x : ℝ} :
    Real.cos (|2*t-1| * x)-Real.cos x=2*Real.sin (t*x)*Real.sin ((1-t)*x) := by
  have hcos : Real.cos (|2*t-1| * x)=Real.cos ((2*t-1)*x) := by
    rcases le_total 0 (2*t-1) with hp|hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn,neg_mul,Real.cos_neg]
  rw [hcos,show (2*t-1)*x=t*x-(1-t)*x by ring,Real.cos_sub]
  conv_lhs => rhs; rw [show x=t*x+(1-t)*x by ring,Real.cos_add]
  ring

theorem equal_corner {v t s p q u w x K : ℝ} (hx : x∈Ioo (0:ℝ) Real.pi)
    (hv : v=Real.sin x) (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1)
    (cap : ∀ A B C : ℝ, 0≤A → 0≤B → 0≤C → A+B+C=Real.pi →
       DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice.area A B C+p*A+q*B+((u+w)/2)*C≤K) :
    single v t p q u x+single v s p q w x ≤ 2*K := by
  have ds : Real.sin x≠0 := (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  have raw (T : ℝ) :
      v^2*fixedHeight |2*T-1| x=DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice.area (T*x) ((1-T)*x) (Real.pi-x) := by
    rw [hv,fixedHeight,trig_repr,DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice.area,Real.sin_pi_sub]
    field_simp [ds]
  have price (T : ℝ) (hT : T∈Icc (0:ℝ) 1) := cap (T*x) ((1-T)*x) (Real.pi-x)
    (mul_nonneg hT.1 hx.1.le) (mul_nonneg (sub_nonneg.mpr hT.2) hx.1.le)
    (sub_nonneg.mpr hx.2.le) (by ring)
  dsimp [single]; rw [raw,raw]
  linarith only [price t ht,price s hs]

private theorem others {n : ℕ} {d : Fin n→Point} {a b c : Fin n}
    (s : IncidentFace d a) (hf : s.val.val={a,b,c}) :
    (other s 0=b ∧ other s 1=c) ∨ (other s 0=c ∧ other s 1=b) := by
  have each (i : Fin 2) : other s i=b ∨ other s i=c := by
    have H := other_mem s i
    rw [hf] at H
    simp only [Finset.mem_insert,Finset.mem_singleton] at H
    exact H.resolve_left (other_ne s i)
  rcases each 0 with z|z <;> rcases each 1 with w|w
  · exact (other_distinct s (z.trans w.symm)).elim
  · exact Or.inl ⟨z,w⟩
  · exact Or.inr ⟨z,w⟩
  · exact (other_distinct s (z.trans w.symm)).elim

private theorem opposite {n : ℕ} {d : Fin n→Point} {a b c : Fin n}
    (f : IncidentFace d a) (hf : f.val.val={a,b,c}) :
    oppositeLength f=length (DiskCovering.Geometry.Basic.vsub (d b) (d c)) := by
  rcases others f hf with ⟨h,k⟩|⟨h,k⟩
  · rw [oppositeLength,h,k]
  · rw [oppositeLength,h,k,length_vsub_swap]

private theorem same_radius {n : ℕ} {d : Fin n→Point} {ρ : ℝ} (h : NormalizedCover d ρ)
    (f : VoronoiFace d) {a b : Fin n} (ha : a∈f.val) (hb : b∈f.val) :
    faceRadius (⟨f,ha⟩:IncidentFace d a)=faceRadius (⟨f,hb⟩:IncidentFace d b) := by
  have A := f.witness_mem h.no_three_collinear a ha
  have B := f.witness_mem h.no_three_collinear b hb
  have eq := le_antisymm (A.2 b) (B.2 a)
  apply (sq_eq_sq₀ (length_nonneg _) (length_nonneg _)).mp
  rw [length_sq,length_sq]
  exact (sqDist_swap _ _).trans (eq.trans (sqDist_swap _ _))

theorem original_area {n : ℕ} {d : Fin n→Point} {ρ : ℝ} (h : NormalizedCover d ρ)
    (f : VoronoiFace d) {a b c : Fin n} (hf : f.val={a,b,c}) (hc : c∈f.val) :
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f ≤ (faceRadius (⟨f,hc⟩:IncidentFace d c))^2*
      DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice.area (corner f a) (corner f b) (corner f c) := by
  have ha : a∈f.val := by rw [hf]; simp
  have hb : b∈f.val := by rw [hf]; simp
  let S : IncidentFace d c := ⟨f,hc⟩
  have E0 : f.val={c,a,b} := by rw [hf]; ext j; simp; tauto
  have E1 : f.val={a,c,b} := by rw [hf]; ext j; simp; tauto
  have E2 : f.val={b,c,a} := by rw [hf]; ext j; simp; tauto
  have law (j k l : Fin n) (hj : j∈f.val) (H : f.val={j,k,l}) :
      length (DiskCovering.Geometry.Basic.vsub (d k) (d l))=2*faceRadius S*Real.sin (corner f j) := by
    let F : IncidentFace d j := ⟨f,hj⟩
    rw [←opposite F H,opposite_sine h F,corner,dite_eq_left hj,same_radius h f hj hc]
  have B := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area_at_site h S
  have hx : |cross (ray₀ S) (ray₁ S)|=length (ray₀ S)*length (ray₁ S)*Real.sin (faceAngle S) := by
    by_cases z : 0≤cross (ray₀ S) (ray₁ S)
    · rw [abs_of_nonneg z]; exact cross_eq_of_nonneg z
    · rw [abs_of_neg (lt_of_not_ge z),cross_eq_of_nonpos (le_of_not_ge z),neg_neg]; rfl
  have l : length (ray₀ S)*length (ray₁ S)=length (DiskCovering.Geometry.Basic.vsub (d c) (d a))*length (DiskCovering.Geometry.Basic.vsub (d c) (d b)) := by
    rcases others S E0 with ⟨h,k⟩|⟨h,k⟩ <;>
      simp only [ray₀,ray₁,h,k,length_vsub_swap (d a) (d c),length_vsub_swap (d b) (d c)]
    ring
  rw [hx,l,law a c b ha E1,law b c a hb E2] at B
  dsimp only [DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice.area]
  change DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f≤_*((2*Real.sin (corner f a))*Real.sin (corner f b)*Real.sin (corner f c))
  have eq : faceAngle S=corner f c := by simp [corner, hc, S]
  rw [eq] at B
  nlinarith only [B]

/-- Complete continuous coordinates for one original face about a fixed
physical side. Two faces with the same a,b have exactly the same v. -/
theorem actual_single {n : ℕ} {d : Fin n→Point} {r U : ℝ} (h : NormalizedCover d r)
    (hu : 0<U) (hr : r≤U) (f : VoronoiFace d) {a b c : Fin n}
    (hf : f.val={a,b,c}) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    let v := length (DiskCovering.Geometry.Basic.vsub (d a) (d b))/(2*U)
    let α := Real.arcsin v
    0<α ∧ α≤Real.pi/2 ∧ Real.sin α=v ∧ ∃ t x : ℝ,
      t∈Icc (0:ℝ) 1 ∧ x∈Icc α (Real.pi-α) ∧
      ∀ p q u : ℝ, DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f/U^2+p*corner f a+q*corner f b+u*corner f c≤
        single v t p q u x := by
  dsimp only
  let v := length (DiskCovering.Geometry.Basic.vsub (d a) (d b))/(2*U)
  let g := corner f c
  let x := Real.pi-g
  let t := corner f a / x
  have hc : c∈f.val := by rw [hf]; simp
  let S : IncidentFace d c := ⟨f,hc⟩
  have ec : faceAngle S=g := by simp [g, corner, hc, S]
  have hγ := angle_pos_lt_pi_of_cross_ne (face_cross_ne h S)
  change 0<faceAngle S ∧ faceAngle S<Real.pi at hγ
  rw [ec] at hγ
  have hx : x∈Ioo (0:ℝ) Real.pi := ⟨sub_pos.mpr hγ.2,sub_lt_self _ hγ.1⟩
  have HS := sum_angles h hf hab hac hbc
  have ca := (corner_mem f a).1
  have cb := (corner_mem f b).1
  have tx : t*x=corner f a := div_mul_cancel₀ _ hx.1.ne'
  have ux : (1-t)*x=corner f b := by dsimp [x] at tx ⊢; nlinarith only [tx,HS]
  have ht : t∈Icc (0:ℝ) 1 := ⟨div_nonneg ca hx.1.le,(div_le_one hx.1).mpr (by dsimp [x,g]; linarith only [HS,cb])⟩
  have E : f.val={c,a,b} := by rw [hf]; ext j; simp; tauto
  have O := opposite S E
  have law := opposite_sine h S
  rw [O,ec] at law
  have hl : 0<v := div_pos (Real.sqrt_pos.mpr (sqDist_pos (h.distinct.ne hab))) (by positivity)
  have V := chord_ratio_le_sine h hu hr S
  rw [O,ec] at V
  change v≤Real.sin g at V
  have v1 := V.trans (Real.sin_le_one _)
  have onset : Real.sin (Real.arcsin v)=v := Real.sin_arcsin (by linarith only [hl]) v1
  have pa : 0<Real.arcsin v := by
    by_contra! k
    have H := Real.sin_le_sin_of_le_of_le_pi_div_two (Real.neg_pi_div_two_le_arcsin _)
      (show (0:ℝ)≤Real.pi/2 by positivity) k
    rw [onset,Real.sin_zero] at H; linarith
  have low (j : ℝ) (Hj : j∈Ioo (0:ℝ) Real.pi) (H : v≤Real.sin j) : Real.arcsin v≤j := by
    by_cases u : j≤Real.pi/2
    · have m := Real.arcsin_le_arcsin H
      rwa [Real.arcsin_sin (by linarith [Hj.1,Real.pi_pos]) u] at m
    · exact (Real.arcsin_le_pi_div_two _).trans (le_of_not_ge u)
  have sinx : Real.sin x=Real.sin g := Real.sin_pi_sub g
  have ha := low g hγ V
  have hb := low x hx (sinx.symm ▸ V)
  refine ⟨pa,Real.arcsin_le_pi_div_two _,onset,t,x,ht,⟨hb,by dsimp only [x]; linarith⟩,?_⟩
  intro p q u
  have HP := original_area h f hf hc
  have sn : Real.sin x≠0 := (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  have vv : v=faceRadius S*Real.sin x/U := by
    change length (DiskCovering.Geometry.Basic.vsub (d a) (d b))/(2*U)=_
    rw [law,sinx]; ring
  have G : ((faceRadius S)^2*DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice.area (corner f a) (corner f b) (corner f c))/U^2 =
      v^2*fixedHeight |2*t-1| x := by
    rw [vv,fixedHeight,trig_repr,tx,ux,DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice.area]
    change _*(_*Real.sin _*Real.sin _*Real.sin g)/U^2=_
    rw [←sinx]; field_simp [sn,hu.ne']
  have H := div_le_div_of_nonneg_right HP (sq_nonneg U)
  rw [G] at H
  dsimp only [single]
  rw [tx,ux,show Real.pi-x=g by dsimp [x]; ring]
  linarith only [H]

end
end DiskCovering.N24.Lower.B14.SharedEdge
