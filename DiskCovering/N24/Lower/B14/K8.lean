module

public import DiskCovering.N24.Lower.Minimality.SevenAreaGrid
public import DiskCovering.Energy.Analytic.TrigonometricQuartic
meta import DiskCovering.N24.Lower.Minimality.SevenAreaGrid
meta import DiskCovering.Energy.Analytic.TrigonometricQuartic

@[expose] public section

namespace DiskCovering.N24.Lower.B14.EightAreaGrid

open Minimality.SevenAreaGrid (Box full q₀ pl pu offer first second Inside Physical envelope radical_upper)

def trim (q : ℚ) : ℚ := (⌊q*10000000⌋:ℚ)/10000000

def sinPoly {K : Type*} [Field K] (x : K) : K :=
  x - x^3/6 + x^5/120 - x^7/5040 - x^8/40320

def cosPoly {K : Type*} [Field K] (x : K) : K :=
  1 - x^2/2 + x^4/24 - x^6/720 - x^8/40320

def sinLo (l _h : ℚ) := max 0 (trim (sinPoly l))
def cosLo (h : ℚ) := max 0 (trim (cosPoly h))

def sa (b : Box) := sinLo (pl*b.al) (pu*b.ah)
def ca (b : Box) := cosLo (pu*b.ah)
def aRad (b : Box) := 1-(q₀*sa b)^2
def rwLo (b : Box) := q₀*ca b-offer (aRad b)-1

def su (b : Box) := sinLo (b.gl/2) (b.gh/2)
def cu (b : Box) := cosLo (b.gh/2)
def gRad (b : Box) := 1-(rwLo b*su b)^2
def zLo (b : Box) := rwLo b*cu b-offer (gRad b)
def sg (b : Box) := sinLo b.gl b.gh
inductive Charge where
  | unique
  | single
  | double
  deriving DecidableEq

def planeFor {K : Type*} [Field K] (charge : Charge) (a δ : K) : K :=
  match charge with
  | .unique => (2149/50)*a+(9287/2000)*δ-26007/5000
  | .single => (6548/100)*a+(849/100)*δ-9815/1000
  | .double => (1502/100)*a+(179/100)*δ-1325/1000

def plane {K : Type*} [Field K] (a δ : K) : K := planeFor .unique a δ

def leaf (charge : Charge) (b : Box) : Bool := decide (
  0≤b.al ∧ b.al≤b.ah ∧ b.ah≤79/1000 ∧ 0≤b.gl ∧ b.gl≤b.gh ∧ b.gh≤21/20 ∧
  (planeFor charge b.ah b.gh≤0 ∨ 1<q₀*sa b ∨
   (0≤offer (aRad b) ∧ aRad b≤(offer (aRad b))^2 ∧ 0≤rwLo b ∧
    (1<rwLo b*su b ∨
      (0≤offer (gRad b) ∧ gRad b≤(offer (gRad b))^2 ∧ 0≤zLo b ∧
       planeFor charge b.ah b.gh≤(zLo b)^2*sg b/2)))))

def tree (charge : Charge) : ℕ → Bool → Box → Bool
  | 0,_,b => leaf charge b
  | k+1,g,b => leaf charge b || (tree charge k (!g) (first g b) && tree charge k (!g) (second g b))


private theorem trim_le (q : ℚ) : trim q ≤ q := by
  unfold trim
  have h := Int.floor_le (q*10000000)
  linarith

private theorem trig {l h : ℚ} {x : ℝ} (lo : 0≤l) (hi : h≤3/2)
    (hx : (l:ℝ)≤x ∧ x≤(h:ℝ)) :
    0≤(sinLo l h : ℝ) ∧ (sinLo l h : ℝ)≤Real.sin x ∧ (cosLo h : ℝ)≤Real.cos x := by
  have l0 : (0:ℝ)≤l := by exact_mod_cast lo
  have half : ((3 / 2 : ℚ) : ℝ) = 3 / 2 := by norm_num
  have h1 := (Rat.cast_le (K := ℝ)).mpr hi
  rw [half] at h1
  have x0 := l0.trans hx.1
  have h0 := x0.trans hx.2
  have hpi : (h:ℝ)≤Real.pi/2 := by linarith only [h1,Real.pi_gt_d20]
  have xp := hx.2.trans hpi
  have sinM := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2)≤(l:ℝ)) xp hx.1
  have cosM := Real.antitoneOn_cos ⟨x0,by linarith [Real.pi_pos]⟩ ⟨h0,by linarith [Real.pi_pos]⟩ hx.2
  have sinB := (abs_le.mp (Energy.Analytic.TrigonometricQuartic.seventh_error (Real.pi/2) (-(l:ℝ)))).1
  rw [←sub_eq_add_neg,Real.cos_pi_div_two_sub] at sinB
  simp only [Energy.Analytic.TrigonometricQuartic.cosineSeventh,Real.cos_pi_div_two,Real.sin_pi_div_two,
    zero_mul,one_mul,abs_neg,abs_of_nonneg l0] at sinB
  have cosB := (abs_le.mp (Energy.Analytic.TrigonometricQuartic.seventh_error 0 (h:ℝ))).1
  simp only [Energy.Analytic.TrigonometricQuartic.cosineSeventh,zero_add,Real.cos_zero,Real.sin_zero,
    zero_mul,one_mul,sub_zero,abs_of_nonneg h0] at cosB
  have st : (trim (sinPoly l):ℝ)≤((sinPoly l:ℚ):ℝ) := by exact_mod_cast trim_le (sinPoly l)
  have ct : (trim (cosPoly h):ℝ)≤((cosPoly h:ℚ):ℝ) := by exact_mod_cast trim_le (cosPoly h)
  dsimp [sinPoly,cosPoly] at st ct
  push_cast at st ct
  unfold sinLo cosLo
  push_cast
  exact ⟨le_max_left _ _,max_le (Real.sin_nonneg_of_nonneg_of_le_pi x0 (by linarith [Real.pi_pos]))
      (by dsimp only [sinPoly]; nlinarith only [st,sinB,sinM]),
    max_le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],xp⟩)
      (by dsimp only [cosPoly]; nlinarith only [ct,cosB,cosM])⟩

theorem leaf_sound {charge : Charge} {b : Box} {a δ w z : ℝ} (h : leaf charge b=true) (hI : Inside b a δ)
    (P : Physical a δ w z) : planeFor charge a δ≤z^2*Real.sin δ/2 := by
  rcases of_decide_eq_true h with ⟨al,aa,ah,gl,gg,gh,hs⟩
  rcases hI with ⟨a₁,a₂,g₁,g₂⟩
  have cap : (0:ℝ)≤(b.al:ℝ) := by exact_mod_cast al
  have ha0 := cap.trans a₁
  have hπl : (pl:ℝ)≤Real.pi := by norm_num [pl]; linarith only [Real.pi_gt_d20]
  have hπu : Real.pi≤(pu:ℝ) := by norm_num [pu]; linarith only [Real.pi_lt_d20]
  have xa : ((pl*b.al:ℚ):ℝ)≤Real.pi*a := by
    push_cast; exact mul_le_mul hπl a₁ cap Real.pi_pos.le
  have xb : Real.pi*a≤((pu*b.ah:ℚ):ℝ) := by
    push_cast; exact mul_le_mul hπu a₂ ha0 (by norm_num [pu])
  have ha := trig (l:=pl*b.al) (h:=pu*b.ah) (mul_nonneg (by norm_num [pl]) al)
    (by dsimp [pu]; linarith only [ah]) ⟨xa,xb⟩
  have hu := trig (x := δ / 2) (l := b.gl / 2) (h := b.gh / 2)
    (by linarith only [gl]) (by linarith only [gh])
    ⟨by simpa only [Rat.cast_div, Rat.cast_ofNat] using div_le_div_of_nonneg_right g₁ (by norm_num : (0 : ℝ) ≤ 2),
     by simpa only [Rat.cast_div, Rat.cast_ofNat] using div_le_div_of_nonneg_right g₂ (by norm_num : (0 : ℝ) ≤ 2)⟩
  have hd := trig gl (by linarith only [gh]) ⟨g₁,g₂⟩
  change 0≤(sa b:ℝ) ∧ _ at ha
  change 0≤(su b:ℝ) ∧ _ at hu
  change 0≤(sg b:ℝ) ∧ _ at hd
  have pe : planeFor charge a δ≤((planeFor charge b.ah b.gh:ℚ):ℝ) := by
    cases charge <;> simp only [planeFor] <;> push_cast <;> linarith
  have qpos : 0≤(q₀:ℝ) := by norm_num [q₀]
  have env := envelope qpos ha.1 le_rfl ha.2.1 P.owner_possible
  rcases hs with trivial | impossible | ⟨a0,asq,rl,hrest⟩
  · have ez : ((planeFor charge b.ah b.gh:ℚ):ℝ)≤0 := by exact_mod_cast trivial
    exact (pe.trans ez).trans (div_nonneg (mul_nonneg (sq_nonneg z) (hd.1.trans hd.2.1)) (by norm_num))
  · have ei : (1:ℝ)<(q₀:ℝ)*(sa b:ℝ) := by exact_mod_cast impossible
    linarith only [ei,env.1]
  have asqr : 1-((q₀:ℝ)*(sa b:ℝ))^2≤(offer (aRad b):ℝ)^2 := by exact_mod_cast asq
  have aq : Real.sqrt (1-((q₀:ℝ)*Real.sin (Real.pi*a))^2)≤(offer (aRad b):ℝ) :=
    radical_upper P.owner_possible (by exact_mod_cast a0) (env.2.trans asqr)
  have wc : (rwLo b:ℝ)≤w := by
    unfold rwLo; push_cast
    have hc : (ca b : ℝ) ≤ Real.cos (Real.pi * a) := ha.2.2
    linarith only [P.owner_radius, aq, mul_le_mul_of_nonneg_left hc qpos]
  have w0 : 0≤(rwLo b:ℝ) := by exact_mod_cast rl
  have env' := envelope w0 hu.1 wc hu.2.1 P.face_possible
  rcases hrest with imp | ⟨s0,ssq,z0,zarea⟩
  · have ei : (1:ℝ)<(rwLo b:ℝ)*(su b:ℝ) := by exact_mod_cast imp
    linarith only [ei,env'.1]
  have ssqr : 1-((rwLo b:ℝ)*(su b:ℝ))^2≤(offer (gRad b):ℝ)^2 := by exact_mod_cast ssq
  have sqb := radical_upper P.face_possible (show 0≤(offer (gRad b):ℝ) by exact_mod_cast s0) (env'.2.trans ssqr)
  have ch : (0:ℝ)≤(cu b:ℝ) := by
    exact_mod_cast (le_max_left 0 (trim (cosPoly (b.gh/2))))
  have zl : (zLo b:ℝ)≤z := by
    unfold zLo; push_cast
    have hc : (cu b : ℝ) ≤ Real.cos (δ / 2) := hu.2.2
    linarith only [P.face_radius, sqb, mul_le_mul wc hc ch P.w_nonneg]
  have zn : 0≤(zLo b:ℝ) := by exact_mod_cast z0
  have area : ((planeFor charge b.ah b.gh:ℚ):ℝ)≤(zLo b:ℝ)^2*(sg b:ℝ)/2 := by exact_mod_cast zarea
  exact (pe.trans area).trans (div_le_div_of_nonneg_right
    (mul_le_mul ((sq_le_sq₀ zn P.z_nonneg).mpr zl) hd.2.1 hd.1 (sq_nonneg z)) (by norm_num))

theorem tree_sound {charge k g b} (h : tree charge k g b=true) {a δ w z : ℝ} (hI : Inside b a δ)
    (P : Physical a δ w z) : planeFor charge a δ≤z^2*Real.sin δ/2 := by
  induction k generalizing b g with
  | zero => exact leaf_sound h hI P
  | succ k ih =>
    simp only [tree,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with ha | pair
    · exact leaf_sound ha hI P
    · obtain ⟨hl,hr⟩ := pair
      obtain ⟨a₁,a₂,d₁,d₂⟩ := hI
      cases g
      · by_cases hmid : a≤(((b.al+b.ah)/2:ℚ):ℝ)
        · exact ih hl ⟨a₁,hmid,d₁,d₂⟩
        · exact ih hr ⟨le_of_not_ge hmid,a₂,d₁,d₂⟩
      · by_cases hmid : δ≤(((b.gl+b.gh)/2:ℚ):ℝ)
        · exact ih hl ⟨a₁,a₂,d₁,hmid⟩
        · exact ih hr ⟨a₁,a₂,le_of_not_ge hmid,d₂⟩

set_option maxRecDepth 4096 in
/-- The two bisections cover the full closed domain. Every accepted
rectangle encloses the complete radial and face square roots. -/
theorem accepted : tree .unique 28 true full = true := by native_decide

set_option maxRecDepth 4096 in
theorem single_accepted : tree .single 28 true full = true := by native_decide

set_option maxRecDepth 4096 in
theorem double_accepted : tree .double 28 true full = true := by native_decide

end DiskCovering.N24.Lower.B14.EightAreaGrid
