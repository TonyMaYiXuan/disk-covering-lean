module

public import DiskCovering.N29.Lower.B17.Bridge.EndpointBin
public import DiskCovering.N29.Lower.B16.Leaf.MarketCheck

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Endpoint
open Geometry.Basic (cross length length_sq length_vsub_swap length_vsub_triangle vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.AnnularPrice DiskCovering.N29.Lower.Classification.AnnularPrice.Band
open B17.Bridge.Classification.SeventeenBridgeCorner (Metric omega)

noncomputable section
theorem front_sound {P A Z B : Point} (M : Metric P A Z B) {k : ℚ} (hp : 0≤k) (b : Band) (ok : valid b=true)
    (dp : 0<length (vsub A B)) (front : omega P A Z B≤Real.pi)
    (hit : (4*loSq b:ℚ)≤sqDist A B ∧ sqDist A B≤(4*hiSq b:ℚ)) :
    orient P A B/2+(k:ℝ)*omega P A Z B≤(frontCap k b:ℝ) := by
  let d:=length (vsub A B);let t:=Real.arcsin (d/4)
  have h : d≤length (vsub A P)+length (vsub B P) := by simpa only [length_vsub_swap P B] using length_vsub_triangle A P B
  have maxD : d≤4 := by linarith only [h,M.leftRod,M.rightRod]
  have dx : d^2=sqDist A B := length_sq _
  have span : (loSq b:ℝ)≤(d/2)^2 ∧ (d/2)^2≤(hiSq b:ℝ) := by
    obtain ⟨a,c⟩:=hit;push_cast at a c;constructor <;> nlinarith only [a,c,dx]
  have en:=band_enclosure ok (d:=d/2) (by dsimp [d];linarith only [dp]) (by linarith only [maxD]) span
  rw [show d/2/2=d/4 by ring] at en
  obtain ⟨du,_,cosU,_,angU⟩:=en
  have t0 : 0<t := Real.arcsin_pos.mpr (by dsimp [d];linarith only [dp])
  have top : t≤Real.pi/2 := Real.arcsin_le_pi_div_two _
  have sx : Real.sin t=d/4 := Real.sin_arcsin (by dsimp [d];linarith only [dp]) (by linarith only [maxD])
  have cx : 0≤Real.cos t := Real.cos_arcsin_nonneg _
  have kr : 0≤(k:ℝ) := by exact_mod_cast hp
  have bound:=B17.Bridge.Classification.SeventeenBridgeCorner.Price.positive_cap (d:=d) (a:=length (vsub A P)) (b:=length (vsub B P)) (T:=orient P A B/2)
    dp t0 top sx cx ⟨M.bounds.1,front⟩ kr (by rw [M.area];ring) (by rw [dx];exact M.lower) (by rw [dx];exact M.lens)
  have cross:=mul_le_mul (show d≤2*(cu b:ℝ) by linarith only [du]) cosU cx (by dsimp [d] at du ⊢;linarith only [du,dp])
  have left:=add_le_add cross (mul_le_mul_of_nonneg_left (show 2*t≤2*(Aᵤ b:ℝ) by linarith only [angU]) kr)
  have right:=mul_le_mul_of_nonneg_left (show Real.pi≤(3927/1250:ℝ) by linarith only [Real.pi_lt_d6]) kr
  exact bound.trans (by simpa [frontCap] using max_le_max left right)
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Surgery.Endpoint
