module

public import DiskCovering.N30.Lower.Classification.ShortCapsMaximal
meta import DiskCovering.N30.Lower.Classification.ShortCapsMaximal

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps.MaxPrice
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq sqDist_eq)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.N30.Lower.Classification.BoundaryFacePrices DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def tau : ℚ := -4*coefficient 1.99 8.53
def chord : ℚ := (tau-1/tau)/4
def loss : ℚ := 0.773
def row (central : Bool) : DiskCovering.N30.Lower.Classification.OwnerChordPrice.Row :=
  ⟨if central then 1.434 else 0.8592,if central then 0.28542 else 0.06518,coefficient 1.612 1.363⟩

private theorem ordinary :
    DiskCovering.N30.Lower.Classification.OwnerChordPrice.check (row true) 19 0 (1/2)=true ∧
    DiskCovering.N30.Lower.Classification.OwnerChordPrice.check (row false) 19 0 (1/2)=true := by native_decide

def tilt (d g : ℚ) := max (max 0 (d/2-0.44)) (max 0 (g-0.22))
def kernel (d : ℚ) := DiskCovering.N30.Lower.Classification.ShortCaps.Price.sineFloor d + 2*chord*max 0 (1-(Exact.Interval.RationalTrig.cosRadianBounds d).2)
def test (l u a b : ℚ) : Bool :=
  let c := (Exact.Interval.RationalTrig.cosRadianBounds (tilt l a)).2
  let k := DiskCovering.N30.Lower.Classification.AngleSupport.lowerRoot c 21 0 c
  decide (c^2<1-upperRadiusQ^2 ∨ (0≤k ∧ k≤c ∧ 2*c*k<k^2+1-upperRadiusQ^2 ∧
    1.434*u+2*(1.434-0.8592)*b<k^2*kernel l+loss))

def check : ℕ → ℚ → ℚ → ℚ → ℚ → Bool
  | 0,l,u,a,b => test l u a b
  | d+1,l,u,a,b => test l u a b || (if b-a≤u-l then
      check d l ((l+u)/2) a b && check d ((l+u)/2) u a b else
      check d l u a ((a+b)/2) && check d l u ((a+b)/2) b)

private theorem accepted : check 20 0.567 1.2 0 0.44=true := by native_decide

def Geo (z d g : ℝ) := z^2+1-upperRadius^2 ≤
    2*z*Real.cos (max (max 0 (d/2-0.44)) (max 0 (g-0.22)))

private theorem leaf_sound {l u a b : ℚ} {z d g : ℝ} (h : test l u a b=true)
    (dl : (l:ℝ)≤d) (du : d≤(u:ℝ)) (al : (a:ℝ)≤g) (bu : g≤(b:ℝ))
    (l0 : 0≤l) (dh : d≤6/5) (gh : g≤0.44) (zp : 0≤z) (geo : Geo z d g) :
    1.434*d+2*(1.434-0.8592)*g < z^2*(Real.sin d+2*(chord:ℝ)*(1-Real.cos d))+(loss:ℝ) := by
  let t := tilt l a
  let c := (Exact.Interval.RationalTrig.cosRadianBounds t).2
  let k := DiskCovering.N30.Lower.Classification.AngleSupport.lowerRoot c 21 0 c
  let T := max (max 0 (d/2-0.44)) (max 0 (g-0.22))
  have kt : 0≤chord := by norm_num [chord,tau,coefficient]
  have cp : (0 : ℝ) ≤ (chord : ℝ) := Rat.cast_nonneg.mpr kt
  have tl : 0≤t := (le_max_left (0:ℚ) _).trans (le_max_left _ _)
  have tu : (t:ℝ)≤T := by
    dsimp [t,tilt,T]; push_cast
    exact max_le_max (max_le_max_left _ (by linarith only [dl])) (max_le_max_left _ (by linarith only [al]))
  have Tnon : 0≤T := (Rat.cast_nonneg.mpr tl).trans tu
  have Tp : T≤6/5 := max_le (max_le (by norm_num) (by linarith only [dh])) (max_le (by norm_num) (by linarith only [gh]))
  have ht7 : |t|≤7 := by rw [abs_of_nonneg tl]; exact_mod_cast (show (t:ℝ)≤7 by linarith)
  have hl7 : |l|≤7 := by rw [abs_of_nonneg l0]; exact_mod_cast (show (l:ℝ)≤7 by linarith)
  have bound := (Real.cos_le_cos_of_nonneg_of_le_pi (Rat.cast_nonneg.mpr tl) (by linarith [Real.pi_gt_d2]) tu).trans
    (Exact.Interval.RationalTrig.cosRadian_enclosed t ht7).2
  change z^2+1-upperRadius^2≤2*z*Real.cos T at geo
  have geom := geo.trans (mul_le_mul_of_nonneg_left bound (show 0≤2*z by linarith))
  change z^2+1-(upperRadiusQ:ℝ)^2≤2*z*(c:ℝ) at geom
  have H : c^2<1-upperRadiusQ^2 ∨ (0≤k ∧ k≤c ∧ 2*c*k<k^2+1-upperRadiusQ^2 ∧
      1.434*u+2*(1.434-0.8592)*b<k^2*kernel l+loss) := of_decide_eq_true h
  rcases H with impossible|⟨k0,kc,kr,price⟩
  · have hn : (c:ℝ)^2<1-(upperRadiusQ:ℝ)^2 := by exact_mod_cast impossible
    nlinarith only [hn,geom,sq_nonneg (z-(c:ℝ))]
  have kr' : 2*(c:ℝ)*(k:ℝ)<(k:ℝ)^2+1-(upperRadiusQ:ℝ)^2 := by exact_mod_cast kr
  have kz : (k:ℝ)≤z := by
    by_contra! bad
    have kc' : (k : ℝ) ≤ (c : ℝ) := Rat.cast_le.mpr kc
    nlinarith only [geom,kr',mul_nonneg (sub_nonneg.mpr bad.le) (show 0≤2*(c:ℝ)-z-(k:ℝ) by linarith)]
  have s := (Exact.Interval.RationalTrig.sinRadian_enclosed l hl7).1.trans (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by have : (0 : ℝ) ≤ (l : ℝ) := Rat.cast_nonneg.mpr l0; linarith [Real.pi_pos]) (by linarith [Real.pi_gt_d2]) dl)
  have cs := (Real.cos_le_cos_of_nonneg_of_le_pi (Rat.cast_nonneg.mpr l0)
    (by linarith [Real.pi_gt_d2]) dl).trans (Exact.Interval.RationalTrig.cosRadian_enclosed l hl7).2
  have lsp : (DiskCovering.N30.Lower.Classification.ShortCaps.Price.sineFloor l:ℝ)≤Real.sin d := by
    dsimp [DiskCovering.N30.Lower.Classification.ShortCaps.Price.sineFloor]; push_cast
    exact max_le (Real.sin_nonneg_of_nonneg_of_le_pi ((Rat.cast_nonneg.mpr l0).trans dl)
      (by linarith [Real.pi_gt_d2])) s
  have csp : ((max 0 (1-(Exact.Interval.RationalTrig.cosRadianBounds l).2):ℚ):ℝ)≤1-Real.cos d := by
    push_cast; exact max_le (sub_nonneg.mpr (Real.cos_le_one _)) (by linarith only [cs])
  have ker : (kernel l:ℝ)≤Real.sin d+2*(chord:ℝ)*(1-Real.cos d) := by
    have H := add_le_add lsp (mul_le_mul_of_nonneg_left csp (show 0≤2*(chord:ℝ) by linarith))
    simpa [kernel] using H
  have ker0 : 0≤kernel l := add_nonneg (le_max_left _ _) (mul_nonneg (mul_nonneg (by decide) kt) (le_max_left _ _))
  have paid := mul_le_mul (pow_le_pow_left₀ (Rat.cast_nonneg.mpr k0) kz 2) ker
    (Rat.cast_nonneg.mpr ker0) (sq_nonneg z)
  have strict : 1.434*(u:ℝ)+2*(1.434-0.8592)*(b:ℝ)<(k:ℝ)^2*(kernel l:ℝ)+(loss:ℝ) := by
    have hq : ((1.434 * u + 2 * (1.434 - 0.8592) * b : ℚ) : ℝ) <
        ((k ^ 2 * kernel l + loss : ℚ) : ℝ) := Rat.cast_lt.mpr price
    push_cast at hq
    norm_num at hq ⊢
    exact hq
  linarith only [strict,du,bu,paid]

private theorem check_sound {l u a b : ℚ} {z d g : ℝ} (depth : ℕ) (h : check depth l u a b=true)
    (dl : (l:ℝ)≤d) (du : d≤(u:ℝ)) (al : (a:ℝ)≤g) (bu : g≤(b:ℝ)) (l0 : 0≤l)
    (dh : d≤6/5) (gh : g≤0.44) (zp : 0≤z) (geo : Geo z d g) :
    1.434*d+2*(1.434-0.8592)*g < z^2*(Real.sin d+2*(chord:ℝ)*(1-Real.cos d))+(loss:ℝ) := by
  induction depth generalizing l u a b with
  | zero => exact leaf_sound h dl du al bu l0 dh gh zp geo
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp h with ok|sub
    · exact leaf_sound ok dl du al bu l0 dh gh zp geo
    by_cases width : b-a≤u-l
    · rw [ite_eq_left width] at sub
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp sub
      by_cases e : d≤(((l+u)/2:ℚ):ℝ)
      · exact ih h₁ dl e al bu l0
      · have hlu := Rat.cast_le.mp (dl.trans du)
        exact ih h₂ (le_of_not_ge e) du al bu (by linarith)
    · rw [ite_eq_right width] at sub
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp sub
      by_cases e : g≤(((a+b)/2:ℚ):ℝ)
      · exact ih h₁ dl du al e l0
      · exact ih h₂ dl du (le_of_not_ge e) bu l0

def turn (i : Fin D.B) (j : ℕ) := DiskCovering.Geometry.Basic.SignedAngle.value (point D i j) (point D i (j+1))
def nearby (i : Fin D.B) := (turn D i 15+turn D i 3)/2

theorem priced_endpoint {i : Fin D.B} (P : Bridge D i (path D i 3)) (h16 : D.B=16)
    (hU : D.rho<upperRadius) :
    let a:=point D i 0
    let b:=point D i 3
    1.434*DiskCovering.Geometry.Basic.SignedAngle.value a b+2*(1.434-0.8592)*nearby D i <
      cross a b+(chord:ℝ)*sqDist a b+(loss:ℝ) := by
  let a := point D i 0
  let b := point D i 3
  let d := DiskCovering.Geometry.Basic.SignedAngle.value a b
  let g := nearby D i
  let z := Real.sqrt (length a*length b)
  have wrap : point D i 16=a := by
    have e : path D i 16=i := by
      apply Fin.ext
      rw [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,←h16,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
    exact congrArg (fun j=>D.center (D.boundary.owner j)) e
  have tb (t : ℕ) : 0≤turn D i t ∧ turn D i t≤0.43964 := by
    simp only [turn,point,path_step]
    exact ⟨(DiskCovering.N30.Lower.Classification.OwnerEdgeGeometry.edge_bounds D hU _).1,(le_abs_self _).trans (outer_gap D hU _)⟩
  have cg : 0≤g ∧ g≤0.44 := by
    have A := tb 15; have B := tb 3; dsimp [g,nearby]; constructor <;> linarith
  have bounds := Finset.sum_le_sum (s:=Finset.range 13) (fun j _=>(tb (3+j)).2)
  change arcTurn D i 3 13≤∑ _∈Finset.range 13,(0.43964:ℝ) at bounds
  rw [remaining_turn D P (by omega : 3+13=D.B) (by decide) hU] at bounds
  norm_num at bounds
  have dh := (abs_lt.mp (endpoint_angle D P hU)).2.le
  change d≤6/5 at dh
  have dl : (0.567:ℝ)≤d := by
    dsimp only [d]
    linarith only [bounds,Real.pi_gt_d6]
  have hinner := footprint D P (Or.inr rfl) hU
  change z^2+1-upperRadius^2≤2*z*Real.cos (max 0 (d/2-((3-1:ℕ):ℝ)*(11/50))) at hinner
  rw [show ((3-1:ℕ):ℝ)*(11/50)=0.44 by norm_num] at hinner
  obtain ⟨α,β,hg₁,_,ha,hα,hβ,_,Ra⟩ := chart D i 15 hU
  obtain ⟨γ,δ,hg₂,hb,_,hγ,hδ,Rb,_⟩ := chart D i 3 hU
  rw [wrap] at ha Ra
  have hm := mean_radius_budget ha hb (hβ.trans (by norm_num)) (hγ.trans (by norm_num)) Ra Rb
  have shift : max 0 (g-0.22)≤|(γ-β)/2| := max_le (abs_nonneg _) (by
    change turn D i 15=β-α at hg₁
    change turn D i 3=δ-γ at hg₂
    dsimp only [g,nearby]
    linarith only [hg₁,hg₂,(abs_le.mp hα).1,(abs_le.mp hδ).2,neg_le_abs ((γ-β)/2)])
  have cr := Real.cos_le_cos_of_nonneg_of_le_pi (le_max_left 0 (g-0.22))
    (by apply abs_le.mpr; constructor <;> linarith [(abs_le.mp hγ).1,(abs_le.mp hγ).2,
      (abs_le.mp hβ).1,(abs_le.mp hβ).2,Real.pi_gt_three]) shift
  rw [show Real.cos |(γ-β)/2|=Real.cos ((γ-β)/2) from Real.cos_abs _] at cr
  have hE := hm.trans (mul_le_mul_of_nonneg_left cr (show 0≤2*z by dsimp [z]; positivity))
  have geom : Geo z d g := by
    unfold Geo
    rcases le_total (max 0 (d/2-0.44)) (max 0 (g-0.22)) with le|le
    · rw [max_eq_right le]; exact hE
    · rw [max_eq_left le]; exact hinner
  have Z := check_sound 20 accepted (by norm_num; linarith only [dl]) (by norm_num; linarith only [dh])
    (by norm_num; linarith only [cg.1]) (by norm_num; linarith only [cg.2]) (by norm_num) dh cg.2 (Real.sqrt_nonneg _) geom
  have zs : z^2=length a*length b := Real.sq_sqrt (mul_nonneg (length_nonneg _) (length_nonneg _))
  have ds := sqDist_eq a b
  rw [DiskCovering.Geometry.Basic.SignedAngle.gram_value,←length_sq,←length_sq] at ds
  have hcs : 2*z^2*(1-Real.cos d)≤sqDist a b := by
    rw [zs]; dsimp [d]; nlinarith only [ds,sq_nonneg (length a-length b)]
  have hc : 0≤(chord:ℝ) := by norm_num [chord,tau,coefficient]
  have he : cross a b=z^2*Real.sin d := by rw [zs,DiskCovering.Geometry.Basic.SignedAngle.cross_value]
  change 1.434*d+2*(1.434-0.8592)*g<cross a b+(chord:ℝ)*sqDist a b+(loss:ℝ)
  linarith only [Z,he,mul_le_mul_of_nonneg_left hcs hc]

/-- The same selected boundary face pays its named chord and its contribution to the
outer shoelace integral. The two endpoint-adjacent edges use a different slope. -/
theorem outer_edge (i : Fin D.B) (central : Bool) (hU : D.rho<upperRadius) :
    let w := row central
    (w.m:ℝ)*edgeTurn D i-(w.q:ℝ)≤edgeCross D i-faceAmount D (face D i)+
      2*(intercept 1.612 1.363:ℝ)*upperRadius^2 := by
  have chk : DiskCovering.N30.Lower.Classification.OwnerChordPrice.check (row central) 19 0 (1/2)=true := by cases central <;> first | exact ordinary.1 | exact ordinary.2
  have E := DiskCovering.N30.Lower.Classification.OwnerChordPrice.physical D hU (row central) chk (by cases central <;> norm_num [row])
    (by norm_num [row,coefficient]) i
  obtain ⟨_,_,ha,hb,ab,_⟩ := directed_edge_owners D.normalizedCover _ (directed D i)
  have H := named_tangent D (s:=1.612) (u:=1.363) (by norm_num) (by norm_num) (face D i) ab ha hb hU
  change _ * edgeTurn D i - _ ≤ edgeCross D i - 2 * (coefficient 1.612 1.363 : ℝ) * _ at E
  linarith only [E,H]

end
end DiskCovering.N30.Lower.Classification.ShortCaps.MaxPrice
