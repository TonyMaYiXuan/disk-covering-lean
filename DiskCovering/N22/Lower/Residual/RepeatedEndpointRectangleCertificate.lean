module

public import DiskCovering.N22.Lower.Residual.EndpointRectangleCertificate

@[expose] public section

/-! The two ends of a consecutive repeated-owner block, including the
actual deleted middle vertex.  Each endpoint pays one half of its own
paired footprint and one half of the same middle footprint.  Closed
rectangles cover the whole arc domain and an explicit infinite radial
tail.  No concavity or external numerical verification is a premise. -/

namespace DiskCovering.N22.Lower.Residual.RepeatedEndpointRectangleCertificate
open DiskCovering.Geometry.Basic (length)

open Compact.RectanglePrimitives Compact.RectangleGate DiskCovering.N22.Lower.Residual.MarkedCalculus DiskCovering.N22.Lower.Residual.RadialFootprint
noncomputable section

abbrev Parameters := DiskCovering.N22.Lower.Residual.EndpointRectangleCertificate.Parameters
abbrev parametersCheck := DiskCovering.N22.Lower.Residual.EndpointRectangleCertificate.parametersCheck

structure Geometry (a d m : ℝ) where
  first : Point
  second : Point
  first_lower : ownerDistance a≤length first
  second_pos : 0<length second
  second_radius : length second=d
  contact : sqDist first second≤4
  middle_minimum : 1≤m
  middle_lower : ownerDistance a-2≤m

def Geometry.angle {a d m : ℝ} (g : Geometry a d m) : ℝ :=
  DiskCovering.Geometry.Basic.VectorAngle.angle g.first g.second/Real.pi

structure Leaf where
  radial : RadialLower
  empty : Bool
  angle : BallCap
  resource : ResourceCap
  middleResource : ResourceCap

def middleFloor (c : Leaf) : ℚ := max 1 (c.radial.lower-2)

def leafCheck (p : Parameters) (tail : Bool) (aLo aHi dLo dHi : ℚ) (c : Leaf) : Bool :=
  radialCheck aLo c.radial && decide
    (0≤aLo ∧ aLo≤aHi ∧ aHi≤DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap ∧
      p.minimum≤dLo ∧ dLo≤dHi ∧ dHi≤21/10 ∧ 11/4≤c.radial.lower) &&
    if c.empty then decide (tail=false ∧ dHi<c.radial.lower-2)
    else ballCheck c.radial.lower 2 dHi c.angle &&
      resourceCheck true (middleFloor c) c.middleResource &&
      (if tail then decide (c.angle.useSine=true ∧
        c.angle.upper+p.price*aHi+
          p.radialPrice*resourceUpper true c.middleResource≤p.intercept)
      else resourceCheck true dLo c.resource && decide
        (c.angle.upper+p.price*aHi+p.radialPrice*
          (resourceUpper true c.resource+resourceUpper true c.middleResource)≤p.intercept))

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
    {a d m : ℝ} (ha : a∈physical U) (hal : (aLo:ℝ)≤a) (hah : a≤(aHi:ℝ))
    (hdl : (dLo:ℝ)≤d) (hdh : tail=false → d≤(dHi:ℝ))
    (htail : tail=true → (21/10:ℝ)≤d) (g : Geometry a d m) :
    g.angle+(p.price:ℝ)*a+(p.radialPrice:ℝ)*(paired d+paired m)≤(p.intercept:ℝ) := by
  unfold parametersCheck at hp
  have hp' := of_decide_eq_true hp
  rcases hp' with ⟨hmin,hmax,hp0,«hλ0»⟩
  have hpR : (0:ℝ)≤p.price := by exact_mod_cast hp0
  have «hλR» : (0:ℝ)≤p.radialPrice := by exact_mod_cast «hλ0»
  have hh := hc
  simp only [leafCheck,Bool.and_eq_true,decide_eq_true_eq] at hh
  rcases hh with ⟨⟨hrad,hbox⟩,hdata⟩
  have hTa : (c.radial.lower:ℝ)≤ownerDistance a :=
    radialCheck_sound_after aLo c.radial hrad ha hal
  have hfirst : (c.radial.lower:ℝ)≤length g.first := hTa.trans g.first_lower
  have hm : (middleFloor c:ℝ)≤m := by
    rw [middleFloor,Rat.cast_max]
    apply max_le
    · simpa using g.middle_minimum
    · push_cast
      linarith [g.middle_lower]
  cases he : c.empty
  · simp only [he,Bool.false_eq_true,ite_false,Bool.and_eq_true] at hdata
    rcases hdata with ⟨⟨hball,hmid⟩,hrest⟩
    have hcap : g.angle≤(c.angle.upper:ℝ) := by
      apply ballCheck_sound _ _ _ _ hball hfirst g.second_pos
      · intro hs
        rw [g.second_radius]
        cases ht : tail
        · exact hdh ht
        · simp only [ht,ite_true,decide_eq_true_eq] at hrest
          simp [hs] at hrest
      · norm_num at ⊢; exact g.contact
    have hmiddle := resourceCheck_sound true (middleFloor c) c.middleResource hmid hm
    change paired m≤(resourceUpper true c.middleResource:ℝ) at hmiddle
    have hprice := mul_le_mul_of_nonneg_left hah hpR
    cases ht : tail
    · simp only [ht,Bool.false_eq_true,ite_false,Bool.and_eq_true,decide_eq_true_eq] at hrest
      have hres := resourceCheck_sound true dLo c.resource hrest.1 hdl
      change paired d≤(resourceUpper true c.resource:ℝ) at hres
      have hres' := mul_le_mul_of_nonneg_left (add_le_add hres hmiddle) «hλR»
      have hbudget : (c.angle.upper:ℝ)+(p.price:ℝ)*(aHi:ℝ)+(p.radialPrice:ℝ)*
          ((resourceUpper true c.resource:ℝ)+(resourceUpper true c.middleResource:ℝ))≤
          (p.intercept:ℝ) := by exact_mod_cast hrest.2
      linarith
    · simp only [ht,ite_true,decide_eq_true_eq] at hrest
      have hz := resource_tail (d := d) true (by norm_num [tailCut] at ⊢; exact htail ht)
      change paired d=0 at hz
      have hm' := mul_le_mul_of_nonneg_left hmiddle «hλR»
      have hbudget : (c.angle.upper:ℝ)+(p.price:ℝ)*(aHi:ℝ)+
          (p.radialPrice:ℝ)*(resourceUpper true c.middleResource:ℝ)≤(p.intercept:ℝ) := by
        exact_mod_cast hrest.2
      rw [hz]
      linarith
  · simp only [he,ite_true,decide_eq_true_eq] at hdata
    have hdh' := hdh hdata.1
    have hlow := DiskCovering.N22.Lower.Residual.BallEndpoint.endpoint_radius_lower (by norm_num : (0:ℝ)≤2)
      hfirst (by norm_num at ⊢; exact g.contact)
    rw [g.second_radius] at hlow
    have hempty : (dHi:ℝ)<(c.radial.lower:ℝ)-2 := by exact_mod_cast hdata.2
    linarith

theorem tree_sound (p : Parameters) (hp : parametersCheck p=true)
    (tree : Tree) : ∀ tail : Bool, ∀ aLo aHi dLo dHi : ℚ,
      checkTree p tail aLo aHi dLo dHi tree=true →
      ∀ a d m : ℝ,a∈physical U → (aLo:ℝ)≤a → a≤(aHi:ℝ) →
      (dLo:ℝ)≤d → (tail=false → d≤(dHi:ℝ)) →
      (tail=true → (21/10:ℝ)≤d) → ∀ g : Geometry a d m,
      g.angle+(p.price:ℝ)*a+(p.radialPrice:ℝ)*(paired d+paired m)≤(p.intercept:ℝ) := by
  induction tree with
  | leaf c =>
      intro tail aLo aHi dLo dHi hc a d m ha hal hah hdl hdh htail g
      exact leaf_sound p hp tail aLo aHi dLo dHi c hc ha hal hah hdl hdh htail g
  | splitArc cut l r ihl ihr =>
      intro tail aLo aHi dLo dHi hc a d m ha hal hah hdl hdh htail g
      have hh := hc
      simp only [checkTree,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hh
      rcases hh with ⟨hcut1,hcut2,hl,hr⟩
      rcases le_total a (cut:ℝ) with hm | hm
      · exact ihl tail aLo cut dLo dHi hl a d m ha hal hm hdl hdh htail g
      · exact ihr tail cut aHi dLo dHi hr a d m ha hm hah hdl hdh htail g
  | splitRadius cut l r ihl ihr =>
      intro tail aLo aHi dLo dHi hc a d m ha hal hah hdl hdh htail g
      have hh := hc
      simp only [checkTree,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hh
      rcases hh with ⟨hfalse,hcut1,hcut2,hl,hr⟩
      rcases le_total d (cut:ℝ) with hm | hm
      · exact ihl tail aLo aHi dLo cut hl a d m ha hal hah hdl (fun _ => hm) htail g
      · exact ihr tail aLo aHi cut dHi hr a d m ha hal hah hm hdh htail g

theorem check_sound (p : Parameters) (main tail : Tree) (hc : check p main tail=true)
    {a d m : ℝ} (ha : a∈physical U) (hd : (p.minimum:ℝ)≤d)
    (g : Geometry a d m) :
    g.angle+(p.price:ℝ)*a+(p.radialPrice:ℝ)*(paired d+paired m)≤(p.intercept:ℝ) := by
  have hh := hc
  simp only [check,Bool.and_eq_true,and_assoc] at hh
  rcases hh with ⟨hp,hmain,htail⟩
  have hah : a≤(DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap:ℝ) := ha.2.trans
    (by simpa [DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap,arcCap] using DiskCovering.N22.Lower.Residual.ScalarPointCertificate.cap_bound)
  by_cases hdtail : (21/10:ℝ)≤d
  · exact tree_sound p hp tail true 0 DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap (21/10) (21/10)
      htail a d m ha (by simpa using ha.1) hah (by simpa using hdtail)
      (by simp) (fun _ => hdtail) g
  · exact tree_sound p hp main false 0 DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap p.minimum (21/10)
      hmain a d m ha (by simpa using ha.1) hah hd (fun _ => by norm_num at ⊢; exact (lt_of_not_ge hdtail).le)
      (by simp) g


end
end DiskCovering.N22.Lower.Residual.RepeatedEndpointRectangleCertificate
