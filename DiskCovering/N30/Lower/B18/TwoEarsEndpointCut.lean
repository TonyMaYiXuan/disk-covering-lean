module

public import DiskCovering.N30.Lower.B18.TwoEarsEndpoints
public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.N30.Lower.B18.TwoEarsEndpoints
meta import DiskCovering.Exact.Certificate.FastFin

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars.Endpoints
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq sqNorm)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile
open DiskCovering.N30.Lower.B18.OriginalEars Classification.BoundaryFacePrices
open scoped BigOperators
noncomputable section

def low : Fin 8→ℚ:=![q-1,3.61,3.64,3.67,3.70,3.73,3.76,3.79]
def high : Fin 8→ℚ:=![3.61,3.64,3.67,3.70,3.73,3.76,3.79,5]
def allowance (i : Fin 8) := rat thresholds ((high i)^2)

theorem range {x : ℝ} (lo : (q:ℝ)-1≤x) (hi : x≤5) : ∃i : Fin 8,(low i:ℝ)≤x ∧ x≤(high i:ℝ):=by
  by_cases h0 : x≤3.61
  · exact ⟨0,by norm_num [low,high,q,upperRadiusQ] at lo h0 ⊢;exact ⟨lo,h0⟩⟩
  by_cases h1 : x≤3.64
  · exact ⟨1,by norm_num [low,high] at h0 h1 ⊢;exact ⟨h0.le,h1⟩⟩
  by_cases h2 : x≤3.67
  · exact ⟨2,by norm_num [low,high] at h1 h2 ⊢;exact ⟨h1.le,h2⟩⟩
  by_cases h3 : x≤3.70
  · exact ⟨3,by norm_num [low,high] at h2 h3 ⊢;exact ⟨h2.le,h3⟩⟩
  by_cases h4 : x≤3.73
  · exact ⟨4,by norm_num [low,high] at h3 h4 ⊢;exact ⟨h3.le,h4⟩⟩
  by_cases h5 : x≤3.76
  · exact ⟨5,by norm_num [low,high] at h4 h5 ⊢;exact ⟨h4.le,h5⟩⟩
  by_cases h6 : x≤3.79
  · exact ⟨6,by norm_num [low,high] at h5 h6 ⊢;exact ⟨h5.le,h6⟩⟩
  exact ⟨7,by norm_num [low,high] at h6 hi ⊢;exact ⟨h6.le,hi⟩⟩

theorem low_nonneg (i : Fin 8) : 0≤low i:=by fin_cases i <;> norm_num [low,q,upperRadiusQ]

def cheap (p c l u : ℚ) : Prop:=2.825+9.5*u-c≤p*(Classification.ThreeEdge.Price.sine l*Classification.ThreeEdge.Price.cosine u+(Classification.ThreeEdge.Price.sine l)^2)
instance (p c l u : ℚ) : Decidable (cheap p c l u):=by unfold cheap;infer_instance

def cut (p c : ℚ) : ℕ→ℚ→ℚ→Bool
  | 0,l,u=>decide (cheap p c l u)
  | k+1,l,u=>if cheap p c l u then true else cut p c k l ((l+u)/2) && cut p c k ((l+u)/2) u

def charge (i j : Fin 8) := 3.28+(allowance i+allowance j)
private theorem sorted : ∀ i j : Fin 8,i≤j → cut (low i*low j) (charge i j) 18 0 0.5654=true:=by native_decide

theorem cut_checked (i j : Fin 8) : cut (low i*low j) (charge i j) 18 0 0.5654=true:=by
  rcases le_total i j with a|b
  · exact sorted i j a
  · simpa only [charge,mul_comm (low j),add_comm (allowance j)] using sorted j i b

def chordLine : ChordBill:=⟨0,1,1/2,2.825⟩
private theorem line_checked : cutTree chordLine 15 0 32768=true:=by native_decide

theorem cut_bill {a b : Point} {t d : ℝ} (G : EarGeometry a b t d) (i j : Fin 8)
    (floor : (low i:ℝ)*(low j:ℝ)*upperRadius^2≤length a*length b) :
    9.5*t-(charge i j:ℝ)≤cross a b/(2*upperRadius^2)-chordCapacity (1/2) d:=by
  let P:=low i*low j
  let c:=charge i j
  let h:=Real.sqrt (length a*length b)
  have hh : h^2=length a*length b:=Real.sq_sqrt (mul_nonneg (length_nonneg _) (length_nonneg _))
  have h0 : 0≤h:=Real.sqrt_nonneg _
  have U0 : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have lo : (P:ℝ)*upperRadius^2≤h^2:=by rw [hh];simpa [P] using floor
  have chord:=chord_support chordLine ⟨by decide,by decide⟩ line_checked G.d0 G.d1
  norm_num [chordLine] at chord
  let goal:=9.5*t-(c:ℝ)≤cross a b/(2*upperRadius^2)-chordCapacity (1/2) d
  have leaf (l u : ℚ) (l0 : 0≤l) (u2 : u≤2) (left : (l:ℝ)≤t) (right : t≤(u:ℝ)) (pass : cheap P c l u) : goal:=by
    let s:=Classification.ThreeEdge.Price.sine l
    let v:=Classification.ThreeEdge.Price.cosine u
    have s0 : 0≤(s:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
    have v0 : 0≤(v:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
    obtain ⟨sl,vl⟩:=Classification.ThreeEdge.Price.half_angles l0 u2 left right
    have first:=mul_le_mul lo (mul_le_mul sl vl v0 (s0.trans sl)) (mul_nonneg s0 v0) (sq_nonneg h)
    have second:=mul_le_mul lo (pow_le_pow_left₀ s0 sl 2) (sq_nonneg (s:ℝ)) (sq_nonneg h)
    have rod:=pow_le_pow_left₀ (mul_nonneg h0 (s0.trans sl)) G.rod 2
    have area:=(eq_div_iff (by positivity : upperRadius^2≠0)).mp G.area
    change cross a b/(2*upperRadius^2)*upperRadius^2=h^2*_ at area
    change 2.825+9.5*u-c≤P*(s*v+s^2) at pass
    have bound : (2.825:ℝ)+9.5*(u:ℝ)-(c:ℝ)≤(P:ℝ)*((s:ℝ)*(v:ℝ)+(s:ℝ)^2):=by
      have hc := (Rat.cast_le (K:=ℝ)).mpr pass
      push_cast at hc
      exact hc
    have weighted:=mul_le_mul_of_nonneg_right bound (sq_nonneg upperRadius)
    have total : (2.825+9.5*(u:ℝ)-(c:ℝ))*upperRadius^2≤
        (cross a b/(2*upperRadius^2)+d^2)*upperRadius^2:=by
      nlinarith only [weighted,first,second,rod,area]
    have take:=le_of_mul_le_mul_right total (sq_pos_of_pos U0)
    dsimp only [goal]
    linarith only [chord,take,right]
  have verify (k : ℕ) (l u : ℚ) (l0 : 0≤l) (u2 : u≤2) (left : (l:ℝ)≤t) (right : t≤(u:ℝ))
      (yes : cut P c k l u=true) : goal:=by
    induction k generalizing l u with
    | zero=>exact leaf l u l0 u2 left right (of_decide_eq_true yes)
    | succ k ih=>
      by_cases ok : cheap P c l u
      · exact leaf l u l0 u2 left right ok
      simp only [cut,ite_eq_right ok,Bool.and_eq_true] at yes
      have lu:=Rat.cast_le.mp (left.trans right)
      by_cases middle : t≤(((l+u)/2:ℚ):ℝ)
      · exact ih l _ l0 (by linarith only [lu,u2]) left middle yes.1
      · exact ih _ u (by linarith only [l0,lu]) u2 (le_of_not_ge middle) right yes.2
  exact verify 18 0 0.5654 le_rfl (by norm_num) (by simpa using G.t0) (by exact_mod_cast G.t1) (cut_checked i j)

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem ear (hU : D.rho<upperRadius) {f : D.Face} {i : Fin D.B} (hf : f∈layer D (Q D) 1) (link : Ear D f i) :
    9.5*(edgeTurn D i+edgeTurn D (N D i))-3.28-value D i-value D (N D (N D i))≤
    cross (D.center (O D i)) (D.center (O D (N D (N D i))))/(2*upperRadius^2)-
      chordCapacity (1/2) (normalizedChord D upperRadius (Q D) f):=by
  let r:=fun z : Fin D.B=>(q:ℝ)*length (D.center (O D z))
  have U0 : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have q0 : 0<(q:ℝ):=by norm_num [q,upperRadiusQ]
  have qi : (q:ℝ)*upperRadius=1:=by norm_num [q,upperRadiusQ,upperRadius]
  have classOf (z : Fin D.B) : ∃k : Fin 8,(low k:ℝ)*upperRadius≤length (D.center (O D z)) ∧
      (allowance k:ℝ)≤value D z:=by
    have floor:=(sub_le_sub_left hU.le 1).trans (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary z))
    have small:=mul_le_mul_of_nonneg_left floor q0.le
    have norm : length (D.center (O D z))≤1:=(sq_le_sq₀ (length_nonneg _) (by norm_num)).mp (by
      rw [length_sq];nlinarith only [D.radial_wall (O D z),sq_nonneg D.rho])
    have large:=mul_le_mul_of_nonneg_left norm q0.le
    have bound : (q:ℝ)≤5:=by norm_num [q,upperRadiusQ]
    obtain ⟨k,kl,ku⟩:=range (x:=r z) (by dsimp only [r];linarith only [small,qi]) (by dsimp only [r];linarith only [large,bound])
    have lower:=mul_le_mul_of_nonneg_right kl U0.le
    have hi:=pow_le_pow_left₀ (mul_nonneg q0.le (length_nonneg _)) ku 2
    have sq : (r z)^2=(q:ℝ)^2*sqNorm (D.center (O D z)):=by dsimp only [r];rw [mul_pow,length_sq]
    rw [sq] at hi
    have pay:=antitone thresholds hi
    have cv : credit thresholds ((high k:ℝ)^2)=(allowance k:ℝ):=by simp only [←Rat.cast_pow,embed,allowance]
    refine ⟨k,?_,cv ▸ pay⟩
    calc _ ≤ r z*upperRadius:=lower
         _ = ((q:ℝ)*upperRadius)*length (D.center (O D z)):=by dsimp only [r];ring
         _ = _:=by rw [qi,one_mul]
  obtain ⟨k,kl,kp⟩:=classOf i
  obtain ⟨j,jl,jp⟩:=classOf (N D (N D i))
  have both:=mul_le_mul kl jl (mul_nonneg (Rat.cast_nonneg.mpr (low_nonneg j)) U0.le) (length_nonneg _)
  have cost:=cut_bill (ear_geometry D hU hf link) k j (by convert both using 1; ring)
  dsimp only [charge] at cost
  rw [Rat.cast_add,Rat.cast_add] at cost
  have h328 : ((3.28 : ℚ) : ℝ) = 3.28 := by norm_num
  rw [h328] at cost
  dsimp only [Classification.ShortCaps.edgeTurn]
  dsimp only [Classification.OwnerTriangle.g,Classification.OwnerTriangle.p] at cost
  linarith only [kp,jp,cost]

end
end DiskCovering.N30.Lower.B18.TwoEars.Endpoints
