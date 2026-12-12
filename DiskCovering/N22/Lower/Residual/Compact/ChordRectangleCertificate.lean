module

public import DiskCovering.N22.Lower.Residual.Compact.RectanglePrimitives
public import DiskCovering.N22.Lower.Geometry.ChordAngleCone

@[expose] public section

/-!
Exact rectangular support certificates for actual outer chord angles.

Every leaf certifies its whole rectangle by a radial lower bound, monotone
sine/cosine endpoint bounds, and the actual midpoint half-angle inequality.
The binary tree covers the whole closed physical arc/chord domain. All
leaf data and checks are rational. No concavity, maximum, or energy lower
bound is supplied as a premise.
-/

namespace DiskCovering.N22.Lower.Residual.Compact.ChordRectangleCertificate
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N22.Lower.Residual.Compact.RectanglePrimitives Exact.Interval DiskCovering.N22.Lower.Geometry.ChordAngleCone DiskCovering.N22.Lower.Residual.MarkedCalculus

structure Parameters where
  edgeWeight : ℚ
  ownerWeight : ℚ
  arcPrice : ℚ
  chordPrice : ℚ
  intercept : ℚ
  deriving DecidableEq, Repr

def parametersCheck (p : Parameters) : Bool := decide
  (0<p.edgeWeight ∧ 0≤p.ownerWeight ∧ 0≤p.arcPrice ∧ 0≤p.chordPrice)

structure Leaf where
  radial : RadialLower
  ownerCap : ℚ

def edgeCap (p : Parameters) (aHi uLo : ℚ) (c : Leaf) : ℚ :=
  (p.intercept-p.arcPrice*aHi+p.chordPrice*uLo-p.ownerWeight*c.ownerCap)/p.edgeWeight

def leafCheck (p : Parameters) (aLo aHi uLo uHi : ℚ) (c : Leaf) : Bool :=
  radialCheck aLo c.radial && decide
    (0≤aLo ∧ aLo≤aHi ∧ aHi≤DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap ∧
      0≤uLo ∧ uLo≤uHi ∧ uHi≤1/2 ∧
      5/2≤c.radial.lower ∧ 0≤c.ownerCap ∧ c.ownerCap≤1/2 ∧
      2/c.radial.lower≤(sine c.ownerCap).lo ∧
      (1/4≤edgeCap p aHi uLo c ∨
        (0≤edgeCap p aHi uLo c ∧ edgeCap p aHi uLo c≤1/4 ∧
          0≤(sine (edgeCap p aHi uLo c)).lo ∧
          0≤c.radial.lower-1-(cosine uLo).hi ∧
          (sine uHi).hi*(cosine (edgeCap p aHi uLo c)).hi≤
            (c.radial.lower-1-(cosine uLo).hi)*(sine (edgeCap p aHi uLo c)).lo)))

inductive Tree where
  | leaf : Leaf → Tree
  | splitArc : ℚ → Tree → Tree → Tree
  | splitChord : ℚ → Tree → Tree → Tree

def checkTree (p : Parameters) (aLo aHi uLo uHi : ℚ) : Tree → Bool
  | .leaf c => leafCheck p aLo aHi uLo uHi c
  | .splitArc m l r => decide (aLo≤m ∧ m≤aHi) &&
      checkTree p aLo m uLo uHi l && checkTree p m aHi uLo uHi r
  | .splitChord m l r => decide (uLo≤m ∧ m≤uHi) &&
      checkTree p aLo aHi uLo m l && checkTree p aLo aHi m uHi r

def check (p : Parameters) (t : Tree) : Bool :=
  parametersCheck p && checkTree p 0 DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap 0 (1/2) t

theorem leaf_sound (p : Parameters) (hp : parametersCheck p=true)
    (aLo aHi uLo uHi : ℚ) (c : Leaf) (hc : leafCheck p aLo aHi uLo uHi c=true)
    {a : ℝ} (ha : a∈physical U) (hal : (aLo:ℝ)≤a) (hah : a≤(aHi:ℝ))
    {x y w : Point} (hx : sqDist x w≤1) (hy : sqDist y w≤1)
    (hw : ownerDistance a-1≤length w)
    (hul : (uLo:ℝ)≤turn x y) (huh : turn x y≤(uHi:ℝ)) :
    (p.edgeWeight:ℝ)*(DiskCovering.Geometry.Basic.VectorAngle.angle x y/(2*Real.pi))+
      (p.ownerWeight:ℝ)*capacity .repeated a+(p.arcPrice:ℝ)*a-
        (p.chordPrice:ℝ)*turn x y≤(p.intercept:ℝ) := by
  unfold parametersCheck at hp
  have hpar := of_decide_eq_true hp
  rcases hpar with ⟨he,ho,hpA,hpU⟩
  have heR : (0:ℝ)<p.edgeWeight := by exact_mod_cast he
  have hoR : (0:ℝ)≤p.ownerWeight := by exact_mod_cast ho
  have hpAR : (0:ℝ)≤p.arcPrice := by exact_mod_cast hpA
  have hpUR : (0:ℝ)≤p.chordPrice := by exact_mod_cast hpU
  have hraw := hc
  simp only [leafCheck,Bool.and_eq_true,decide_eq_true_eq] at hraw
  rcases hraw with ⟨hrad,_,_,_,hu0,huu,hu1,hT,hG0,hG1,hG,hcap⟩
  have hradR : (c.radial.lower:ℝ)≤ownerDistance a :=
    radialCheck_sound_after aLo c.radial hrad ha hal
  have hTreal : (5/2:ℝ)≤c.radial.lower := by
    have hh := Rat.cast_le (K := ℝ).mpr (hT)
    norm_num at hh ⊢
    exact hh
  have hTpos : (0:ℝ)<c.radial.lower := by linarith
  have hactualT : 0<ownerDistance a := hTpos.trans_le hradR
  have hR : (1:ℝ)<(c.radial.lower:ℝ)-1 := by linarith
  have hw' : (c.radial.lower:ℝ)-1≤length w := by linarith
  have howner : capacity .repeated a≤(c.ownerCap:ℝ) := by
    apply asin_upper ⟨hG0,hG1⟩
    · constructor
      · exact (by linarith : (-1:ℝ)≤0).trans (div_nonneg (by norm_num) hactualT.le)
      · apply (div_le_one hactualT).mpr
        linarith
    · have hratio : 2/ownerDistance a≤2/(c.radial.lower:ℝ) := by
        apply (div_le_div_iff₀ hactualT hTpos).mpr
        nlinarith
      have hcG : (2:ℝ)/(c.radial.lower:ℝ)≤((sine c.ownerCap).lo:ℝ) := by
        exact_mod_cast hG
      exact hratio.trans hcG
  have hangle : DiskCovering.Geometry.Basic.VectorAngle.angle x y/(2*Real.pi)≤(edgeCap p aHi uLo c:ℝ) := by
    rcases hcap with hlarge | ⟨hc0,hc1,hs0,hd,htan⟩
    · have hlargeR : (1/4:ℝ)≤edgeCap p aHi uLo c := by
        have hh := Rat.cast_le (K := ℝ).mpr (hlarge)
        norm_num at hh ⊢
        exact hh
      have hsmall := angle_lt_pi_div_two_of_far_disk hx hy (by linarith : 3/2≤length w)
      have hquarter : DiskCovering.Geometry.Basic.VectorAngle.angle x y/(2*Real.pi)≤(1/4:ℝ) := by
        apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
        linarith
      exact hquarter.trans hlargeR
    · have hu0R : (0:ℝ)≤uLo := by exact_mod_cast hu0
      have hu1R : (uHi:ℝ)≤1/2 := by
        have hh := Rat.cast_le (K := ℝ).mpr (hu1)
        norm_num at hh ⊢
        exact hh
      have hc0R : (0:ℝ)≤edgeCap p aHi uLo c := by exact_mod_cast hc0
      have hc1R : (edgeCap p aHi uLo c:ℝ)≤1/4 := by
        have hh := Rat.cast_le (K := ℝ).mpr (hc1)
        norm_num at hh ⊢
        exact hh
      have hsin := (sine_sound uHi ⟨by linarith,by linarith⟩).2
      have hcos := (cosine_sound uLo ⟨hu0,by linarith⟩).2
      have hcosCap := (cosine_sound (edgeCap p aHi uLo c) ⟨hc0,by linarith⟩).2
      have hsinCap := (sine_sound (edgeCap p aHi uLo c) ⟨hc0,by linarith⟩).1
      apply angle_le_of_rectangle hx hy hR hw' hu0R hu1R hul huh hc0R hc1R
        hsin hcos hcosCap hsinCap
      · exact_mod_cast hs0
      · exact_mod_cast hd
      · exact_mod_cast htan
  have h1 := mul_le_mul_of_nonneg_left hangle heR.le
  have h2 := mul_le_mul_of_nonneg_left howner hoR
  have h3 := mul_le_mul_of_nonneg_left hah hpAR
  have h4 := mul_le_mul_of_nonneg_left hul hpUR
  have hid : (p.edgeWeight:ℝ)*(edgeCap p aHi uLo c:ℝ)+
      (p.ownerWeight:ℝ)*(c.ownerCap:ℝ)+(p.arcPrice:ℝ)*(aHi:ℝ)-
        (p.chordPrice:ℝ)*(uLo:ℝ)=(p.intercept:ℝ) := by
    dsimp [edgeCap]
    push_cast
    field_simp [heR.ne']
    ring
  linarith

theorem tree_sound (p : Parameters) (hp : parametersCheck p=true)
    (t : Tree) : ∀ aLo aHi uLo uHi : ℚ,
      checkTree p aLo aHi uLo uHi t=true →
      ∀ a : ℝ, a∈physical U → (aLo:ℝ)≤a → a≤(aHi:ℝ) →
      ∀ x y w : Point, sqDist x w≤1 → sqDist y w≤1 → ownerDistance a-1≤length w →
      (uLo:ℝ)≤turn x y → turn x y≤(uHi:ℝ) →
      (p.edgeWeight:ℝ)*(DiskCovering.Geometry.Basic.VectorAngle.angle x y/(2*Real.pi))+
        (p.ownerWeight:ℝ)*capacity .repeated a+(p.arcPrice:ℝ)*a-
          (p.chordPrice:ℝ)*turn x y≤(p.intercept:ℝ) := by
  induction t with
  | leaf c =>
      intro aLo aHi uLo uHi hc a ha hal hah x y w hx hy hw hul huh
      exact leaf_sound p hp aLo aHi uLo uHi c hc ha hal hah hx hy hw hul huh
  | splitArc m _ _ ihl ihr =>
      intro aLo aHi uLo uHi hc a ha hal hah x y w hx hy hw hul huh
      have hh := hc
      simp only [checkTree,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hh
      rcases hh with ⟨_,_,hl,hr⟩
      rcases le_total a (m:ℝ) with hm | hm
      · exact ihl aLo m uLo uHi hl a ha hal hm x y w hx hy hw hul huh
      · exact ihr m aHi uLo uHi hr a ha hm hah x y w hx hy hw hul huh
  | splitChord m _ _ ihl ihr =>
      intro aLo aHi uLo uHi hc a ha hal hah x y w hx hy hw hul huh
      have hh := hc
      simp only [checkTree,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hh
      rcases hh with ⟨_,_,hl,hr⟩
      rcases le_total (turn x y) (m:ℝ) with hm | hm
      · exact ihl aLo aHi uLo m hl a ha hal hah x y w hx hy hw hul hm
      · exact ihr aLo aHi m uHi hr a ha hal hah x y w hx hy hw hm huh

theorem check_sound (p : Parameters) (t : Tree) (hc : check p t=true)
    {a : ℝ} (ha : a∈physical U) {x y w : Point}
    (hx : sqDist x w≤1) (hy : sqDist y w≤1) (hw : ownerDistance a-1≤length w) :
    (p.edgeWeight:ℝ)*(DiskCovering.Geometry.Basic.VectorAngle.angle x y/(2*Real.pi))+
      (p.ownerWeight:ℝ)*capacity .repeated a+(p.arcPrice:ℝ)*a-
        (p.chordPrice:ℝ)*turn x y≤(p.intercept:ℝ) := by
  have hh := Bool.and_eq_true_iff.mp hc
  have hcap : Real.arcsin U/Real.pi≤(DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap:ℝ) := by
    have hh := DiskCovering.N22.Lower.Residual.ScalarPointCertificate.cap_bound
    norm_num [arcCap,DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap] at hh ⊢
    exact hh
  have hah : a≤(DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap:ℝ) := ha.2.trans hcap
  exact tree_sound p hh.1 t 0 DiskCovering.N22.Lower.Residual.ScalarPointCertificate.rationalCap 0 (1/2) hh.2
    a ha (by simpa only [Rat.cast_zero] using ha.1) hah x y w hx hy hw
    (by simpa only [Rat.cast_zero] using (turn_mem x y).1)
    (by norm_num at ⊢; exact (turn_mem x y).2)


end DiskCovering.N22.Lower.Residual.Compact.ChordRectangleCertificate
