module

public import DiskCovering.N22.Lower.Residual.Compact.RectangleGate

@[expose] public section

/-! Complete adaptive rectangles for ordinary actual endpoint angles.
Both the angular contact and the paired circular resource use the same
second point.  The parameter `minimum` is an actual radial lower bound;
the infinite radial tail has its own sine certificate. -/

namespace DiskCovering.N22.Lower.Residual.EndpointRectangleCertificate
open Geometry.Basic (length)

open Compact.RectanglePrimitives Compact.RectangleGate DiskCovering.N22.Lower.Residual.MarkedCalculus DiskCovering.N22.Lower.Residual.RadialFootprint
noncomputable section

structure Parameters where
  minimum : ℚ
  price : ℚ
  radialPrice : ℚ
  intercept : ℚ
  deriving DecidableEq, Repr

def parametersCheck (p : Parameters) : Bool := decide
  (1≤p.minimum ∧ p.minimum≤21/10 ∧ 0≤p.price ∧ 0≤p.radialPrice)

structure Leaf where
  radial : RadialLower
  empty : Bool
  angle : BallCap
  resource : ResourceCap

def leafCheck (p : Parameters) (tail : Bool) (aLo aHi dLo dHi : ℚ) (c : Leaf) : Bool :=
  radialCheck aLo c.radial && decide
    (0≤aLo ∧ aLo≤aHi ∧ aHi≤DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap ∧
      p.minimum≤dLo ∧ dLo≤dHi ∧ dHi≤21/10 ∧ 11/4≤c.radial.lower) &&
    if c.empty then decide (tail=false ∧ dHi<c.radial.lower-2)
    else ballCheck (c.radial.lower-1) 1 dHi c.angle &&
      (if tail then decide (c.angle.useSine=true ∧
        c.angle.upper+p.price*aHi≤p.intercept)
      else resourceCheck true dLo c.resource && decide
        (c.angle.upper+p.price*aHi+p.radialPrice*resourceUpper true c.resource≤p.intercept))

inductive Tree where
  | leaf : Leaf → Tree
  | splitArc : ℚ → Tree → Tree → Tree
  | splitRadius : ℚ → Tree → Tree → Tree

def checkTree (p : Parameters) (tail : Bool) (aLo aHi dLo dHi : ℚ) : Tree → Bool
  | .leaf c => leafCheck p tail aLo aHi dLo dHi c
  | .splitArc m l r => decide (aLo≤m ∧ m≤aHi) &&
      checkTree p tail aLo m dLo dHi l && checkTree p tail m aHi dLo dHi r
  | .splitRadius m l r => decide (tail=false ∧ dLo≤m ∧ m≤dHi) &&
      checkTree p tail aLo aHi dLo m l && checkTree p tail aLo aHi m dHi r

def check (p : Parameters) (main tail : Tree) : Bool := parametersCheck p &&
  checkTree p false 0 DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap p.minimum (21/10) main &&
  checkTree p true 0 DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap (21/10) (21/10) tail

theorem leaf_sound (p : Parameters) (hp : parametersCheck p=true)
    (tail : Bool) (aLo aHi dLo dHi : ℚ) (c : Leaf)
    (hc : leafCheck p tail aLo aHi dLo dHi c=true)
    {a d : ℝ} (ha : a∈physical U) (hal : (aLo:ℝ)≤a) (hah : a≤(aHi:ℝ))
    (hdl : (dLo:ℝ)≤d) (hdh : tail=false → d≤(dHi:ℝ))
    (htail : tail=true → (21/10:ℝ)≤d) (g : Geometry .ordinary a d) :
    g.angle+(p.price:ℝ)*a+(p.radialPrice:ℝ)*paired d≤(p.intercept:ℝ) := by
  unfold parametersCheck at hp
  have hp' := of_decide_eq_true hp
  rcases hp' with ⟨hmin,hmax,hp0,«hλ0»⟩
  have hpR : (0:ℝ)≤p.price := by exact_mod_cast hp0
  have «hλR» : (0:ℝ)≤p.radialPrice := by exact_mod_cast «hλ0»
  have hh := hc
  simp only [leafCheck,Bool.and_eq_true,decide_eq_true_eq] at hh
  rcases hh with ⟨⟨hrad,hbox⟩,hdata⟩
  rcases hbox with ⟨ha0,haa,ha1,hd0,hdd,hd1,hT⟩
  have hTa : (c.radial.lower:ℝ)≤DiskCovering.N22.Lower.Residual.RadialCalculus.radial U a :=
    radialCheck_sound_after aLo c.radial hrad ha hal
  have hfirst : ((c.radial.lower-1:ℚ):ℝ)≤length g.first := by
    have hg := g.first_lower
    simp only [offset,Rat.cast_one] at hg
    push_cast
    linarith
  cases he : c.empty
  · simp only [he,Bool.false_eq_true,ite_false,Bool.and_eq_true] at hdata
    rcases hdata with ⟨hball,hrest⟩
    have hcap : g.angle≤(c.angle.upper:ℝ) := by
      apply ballCheck_sound _ _ _ _ hball hfirst g.second_pos
      · intro hs
        rw [g.second_radius]
        cases ht : tail
        · exact hdh ht
        · simp only [ht,ite_true,decide_eq_true_eq] at hrest
          simp [hs] at hrest
      · simpa only [ballRadius,Rat.cast_one,one_pow] using g.contact
    have hprice := mul_le_mul_of_nonneg_left hah hpR
    cases ht : tail
    · simp only [ht,Bool.false_eq_true,ite_false,Bool.and_eq_true,decide_eq_true_eq] at hrest
      have hres := resourceCheck_sound true dLo c.resource hrest.1 hdl
      change paired d≤(resourceUpper true c.resource:ℝ) at hres
      have hres' := mul_le_mul_of_nonneg_left hres «hλR»
      have hbudget : (c.angle.upper:ℝ)+(p.price:ℝ)*(aHi:ℝ)+
          (p.radialPrice:ℝ)*(resourceUpper true c.resource:ℝ)≤(p.intercept:ℝ) := by
        exact_mod_cast hrest.2
      linarith
    · simp only [ht,ite_true,decide_eq_true_eq] at hrest
      have hz := resource_tail (d := d) true (by norm_num [tailCut] at ⊢; exact htail ht)
      change paired d=0 at hz
      have hbudget : (c.angle.upper:ℝ)+(p.price:ℝ)*(aHi:ℝ)≤(p.intercept:ℝ) := by
        exact_mod_cast hrest.2
      rw [hz]
      linarith
  · simp only [he,ite_true,decide_eq_true_eq] at hdata
    have hdh' := hdh hdata.1
    have hlow := DiskCovering.N22.Lower.Residual.BallEndpoint.endpoint_radius_lower (by norm_num : (0:ℝ)≤1)
      hfirst (by simpa only [ballRadius,Rat.cast_one,one_pow] using g.contact)
    rw [g.second_radius] at hlow
    have hempty : (dHi:ℝ)<(c.radial.lower:ℝ)-2 := by exact_mod_cast hdata.2
    push_cast at hlow
    linarith

theorem tree_sound (p : Parameters) (hp : parametersCheck p=true)
    (tree : Tree) : ∀ tail : Bool, ∀ aLo aHi dLo dHi : ℚ,
      checkTree p tail aLo aHi dLo dHi tree=true →
      ∀ a d : ℝ,a∈physical U → (aLo:ℝ)≤a → a≤(aHi:ℝ) →
      (dLo:ℝ)≤d → (tail=false → d≤(dHi:ℝ)) →
      (tail=true → (21/10:ℝ)≤d) → ∀ g : Geometry .ordinary a d,
      g.angle+(p.price:ℝ)*a+(p.radialPrice:ℝ)*paired d≤(p.intercept:ℝ) := by
  induction tree with
  | leaf c =>
      intro tail aLo aHi dLo dHi hc a d ha hal hah hdl hdh htail g
      exact leaf_sound p hp tail aLo aHi dLo dHi c hc ha hal hah hdl hdh htail g
  | splitArc m l r ihl ihr =>
      intro tail aLo aHi dLo dHi hc a d ha hal hah hdl hdh htail g
      have hh := hc
      simp only [checkTree,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hh
      rcases hh with ⟨hcut1,hcut2,hl,hr⟩
      rcases le_total a (m:ℝ) with hm | hm
      · exact ihl tail aLo m dLo dHi hl a d ha hal hm hdl hdh htail g
      · exact ihr tail m aHi dLo dHi hr a d ha hm hah hdl hdh htail g
  | splitRadius m l r ihl ihr =>
      intro tail aLo aHi dLo dHi hc a d ha hal hah hdl hdh htail g
      have hh := hc
      simp only [checkTree,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hh
      rcases hh with ⟨hfalse,hcut1,hcut2,hl,hr⟩
      rcases le_total d (m:ℝ) with hm | hm
      · exact ihl tail aLo aHi dLo m hl a d ha hal hah hdl (fun _ => hm) htail g
      · exact ihr tail aLo aHi m dHi hr a d ha hal hah hm hdh htail g

theorem check_sound (p : Parameters) (main tail : Tree) (hc : check p main tail=true)
    {a d : ℝ} (ha : a∈physical U) (hd : (p.minimum:ℝ)≤d)
    (g : Geometry .ordinary a d) :
    g.angle+(p.price:ℝ)*a+(p.radialPrice:ℝ)*paired d≤(p.intercept:ℝ) := by
  have hh := hc
  simp only [check,Bool.and_eq_true,and_assoc] at hh
  rcases hh with ⟨hp,hmain,htail⟩
  have hah : a≤(DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap:ℝ) := ha.2.trans
    (by simpa [DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap,arcCap] using DiskCovering.N22.Lower.Residual.ScalarPointCertificate.cap_bound)
  by_cases hdtail : (21/10:ℝ)≤d
  · exact tree_sound p hp tail true 0 DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap (21/10) (21/10)
      htail a d ha (by simpa using ha.1) hah (by simpa using hdtail)
      (by simp) (fun _ => hdtail) g
  · exact tree_sound p hp main false 0 DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap p.minimum (21/10)
      hmain a d ha (by simpa using ha.1) hah hd (fun _ => by norm_num at ⊢; exact (lt_of_not_ge hdtail).le)
      (by simp) g


end
end DiskCovering.N22.Lower.Residual.EndpointRectangleCertificate
