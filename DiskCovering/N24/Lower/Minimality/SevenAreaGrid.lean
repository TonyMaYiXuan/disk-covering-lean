module

public import DiskCovering.N24.Lower.Minimality.SevenLens
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace DiskCovering.N24.Lower.Minimality.SevenAreaGrid

structure Box where
  al : ℚ
  ah : ℚ
  gl : ℚ
  gh : ℚ

def full : Box := ⟨0,79/1000,0,21/20⟩
def q₀ : ℚ := 1019/250
def pl : ℚ := 314159/100000
def pu : ℚ := 314160/100000
def sinLo (l h : ℚ) := l*(1-h^2/6)
def cosLo (h : ℚ) := 1-h^2/2
def offer (t : ℚ) : ℚ := ((Nat.sqrt ((⌈t*1000000000000⌉ : ℤ).toNat)+1 : ℕ) : ℚ)/1000000

def sa (b : Box) := sinLo (pl*b.al) (pu*b.ah)
def ca (b : Box) := cosLo (pu*b.ah)
def aRad (b : Box) := 1-(q₀*sa b)^2
def rwLo (b : Box) := q₀*ca b-offer (aRad b)-1

def su (b : Box) := sinLo (b.gl/2) (b.gh/2)
def cu (b : Box) := cosLo (b.gh/2)
def gRad (b : Box) := 1-(rwLo b*su b)^2
def zLo (b : Box) := rwLo b*cu b-offer (gRad b)
def sg (b : Box) := sinLo b.gl b.gh
def plane {K : Type*} [Field K] (a δ : K) : K := (1073/20)*a+(54/5)*δ-1118/100

def leaf (b : Box) : Bool := decide (
  0≤b.al ∧ b.al≤b.ah ∧ b.ah≤79/1000 ∧ 0≤b.gl ∧ b.gl≤b.gh ∧ b.gh≤21/20 ∧
  (plane b.ah b.gh≤0 ∨ 1<q₀*sa b ∨
   (0≤offer (aRad b) ∧ aRad b≤(offer (aRad b))^2 ∧ 0≤rwLo b ∧
    (1<rwLo b*su b ∨
      (0≤offer (gRad b) ∧ gRad b≤(offer (gRad b))^2 ∧ 0≤zLo b ∧
       plane b.ah b.gh≤(zLo b)^2*sg b/2)))))

def first (splitGap : Bool) (b : Box) : Box := if splitGap then {b with gh := (b.gl+b.gh)/2}
  else {b with ah := (b.al+b.ah)/2}
def second (splitGap : Bool) (b : Box) : Box := if splitGap then {b with gl := (b.gl+b.gh)/2}
  else {b with al := (b.al+b.ah)/2}

def tree : ℕ → Bool → Box → Bool
  | 0,_,b => leaf b
  | k+1,g,b => leaf b || (tree k (!g) (first g b) && tree k (!g) (second g b))

def Inside (b : Box) (a δ : ℝ) : Prop :=
  (b.al:ℝ)≤a ∧ a≤(b.ah:ℝ) ∧ (b.gl:ℝ)≤δ ∧ δ≤(b.gh:ℝ)

/-- The original boundary disk supplies the first radial constraint. The second
is the two-endpoint product estimate in the same actual shell-face witness disk. -/
structure Physical (a δ w z : ℝ) : Prop where
  w_nonneg : 0≤w
  z_nonneg : 0≤z
  owner_possible : 0≤1-((q₀:ℝ)*Real.sin (Real.pi*a))^2
  owner_radius : (q₀:ℝ)*Real.cos (Real.pi*a)-Real.sqrt (1-((q₀:ℝ)*Real.sin (Real.pi*a))^2)≤w+1
  face_possible : 0≤1-(w*Real.sin (δ/2))^2
  face_radius : w*Real.cos (δ/2)-Real.sqrt (1-(w*Real.sin (δ/2))^2)≤z

private theorem trig {l h : ℚ} {x : ℝ} (lo : 0≤l) (hi : h≤3/2)
    (hx : (l:ℝ)≤x ∧ x≤(h:ℝ)) :
    0≤(sinLo l h : ℝ) ∧ (sinLo l h : ℝ)≤Real.sin x ∧ (cosLo h : ℝ)≤Real.cos x := by
  have l0 : (0:ℝ)≤l := by exact_mod_cast lo
  have half : ((3 / 2 : ℚ) : ℝ) = 3 / 2 := by norm_num
  have h1 := (Rat.cast_le (K := ℝ)).mpr hi
  rw [half] at h1
  have x0 := l0.trans hx.1
  have h0 := x0.trans hx.2
  have hsq := mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg h0 x0)
  have hfac : 0≤1-(h:ℝ)^2/6 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (add_nonneg (by norm_num : (0:ℝ)≤3/2) h0)]
  unfold sinLo cosLo
  push_cast
  refine ⟨mul_nonneg l0 hfac,?_,?_⟩
  · have ll := mul_le_mul_of_nonneg_right hx.1 hfac
    nlinarith only [Real.sin_ge_sub_cube x0,ll,mul_nonneg x0 (show 0≤(h:ℝ)^2-x^2 by nlinarith only [hsq])]
  · nlinarith only [hsq,Real.one_sub_sq_div_two_le_cos (x:=x)]

theorem envelope {l s r v : ℝ} (hl : 0≤l) (hs : 0≤s) (hr : l≤r) (hv : s≤v)
    (h : 0≤1-(r*v)^2) : l*s≤1 ∧ 1-(r*v)^2≤1-(l*s)^2 := by
  have hrr := mul_le_mul hr hv hs (hl.trans hr)
  have hp := mul_nonneg hl hs
  have hsq := (sq_le_sq₀ hp (hp.trans hrr)).mpr hrr
  constructor
  · by_contra! hn
    nlinarith only [h,hsq,mul_pos (sub_pos.mpr hn) (by linarith : 0<l*s+1)]
  · linarith

theorem radical_upper {rad cap : ℝ} (h : 0≤rad) (hc : 0≤cap) (hu : rad≤cap^2) :
    Real.sqrt rad≤cap := (sq_le_sq₀ (Real.sqrt_nonneg _) hc).mp (by rw [Real.sq_sqrt h]; exact hu)

theorem leaf_sound {b : Box} {a δ w z : ℝ} (h : leaf b=true) (hI : Inside b a δ)
    (P : Physical a δ w z) : plane a δ≤z^2*Real.sin δ/2 := by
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
  have pe : plane a δ≤((plane b.ah b.gh:ℚ):ℝ) := by unfold plane; push_cast; linarith
  have qpos : 0≤(q₀:ℝ) := by norm_num [q₀]
  have env := envelope qpos ha.1 le_rfl ha.2.1 P.owner_possible
  rcases hs with trivial | impossible | ⟨a0,asq,rl,hrest⟩
  · have ez : ((plane b.ah b.gh:ℚ):ℝ)≤0 := by exact_mod_cast trivial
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
    have g0 : 0≤b.gh := gl.trans gg
    have hh : (b.gh/2)^2≤(21/40:ℚ)^2 := (sq_le_sq₀ (by linarith) (by norm_num)).mpr (by linarith)
    exact_mod_cast (show 0≤cu b by unfold cu cosLo; linarith)
  have zl : (zLo b:ℝ)≤z := by
    unfold zLo; push_cast
    have hc : (cu b : ℝ) ≤ Real.cos (δ / 2) := hu.2.2
    linarith only [P.face_radius, sqb, mul_le_mul wc hc ch P.w_nonneg]
  have zn : 0≤(zLo b:ℝ) := by exact_mod_cast z0
  have area : ((plane b.ah b.gh:ℚ):ℝ)≤(zLo b:ℝ)^2*(sg b:ℝ)/2 := by exact_mod_cast zarea
  exact (pe.trans area).trans (div_le_div_of_nonneg_right
    (mul_le_mul ((sq_le_sq₀ zn P.z_nonneg).mpr zl) hd.2.1 hd.1 (sq_nonneg z)) (by norm_num))

theorem tree_sound {k g b} (h : tree k g b=true) {a δ w z : ℝ} (hI : Inside b a δ)
    (P : Physical a δ w z) : plane a δ≤z^2*Real.sin δ/2 := by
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

end DiskCovering.N24.Lower.Minimality.SevenAreaGrid
