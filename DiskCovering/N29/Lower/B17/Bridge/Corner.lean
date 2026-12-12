module

public import DiskCovering.N29.Lower.B17.Bridge.Orient

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot length length_nonneg length_sq sqNorm vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K10.Classification.SeventeenTen.BridgeChain K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven
open Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}

/-- The two positive angles are taken at one original bridge parent P,
through the real leaf Z, with the first and last owner rays in their
original order. The sum retains its reflex branch. -/
def omega (P A Z B : Point) :=
  angle (vsub A P) (vsub Z P)+angle (vsub Z P) (vsub B P)

structure Metric (P A Z B : Point) : Prop where
  left : 0<orient P A Z
  right : 0<orient P Z B
  leftRod : length (vsub A P)≤2
  rightRod : length (vsub B P)≤2
  bounds : 0<omega P A Z B ∧ omega P A Z B<2*Real.pi
  area : length (vsub A P)*length (vsub B P)*Real.sin (omega P A Z B)=orient P A B
  chord : sqDist A B=(length (vsub A P))^2+(length (vsub B P))^2-
    2*length (vsub A P)*length (vsub B P)*Real.cos (omega P A Z B)
  lens : 16*(orient P A B/2)^2≤sqDist A B*(16-sqDist A B)
  upper : sqDist A B≤max 4 (8*(1-Real.cos (omega P A Z B)))
  lower : 2*length (vsub A P)*length (vsub B P)*(1-Real.cos (omega P A Z B))≤sqDist A B

theorem of_turns {P A Z B : Point} (h₁ : 0<orient P A Z) (h₂ : 0<orient P Z B)
    (la : length (vsub A P)≤2) (lb : length (vsub B P)≤2) : Metric P A Z B := by
  let u := vsub A P
  let v := vsub Z P
  let w := vsub B P
  let a := length u
  let b := length w
  let c := Real.cos (omega P A Z B)
  have l : 0<cross u v := h₁
  have r : 0<cross v w := h₂
  have l0 := angle_pos_lt_pi_of_cross_pos l
  have r0 := angle_pos_lt_pi_of_cross_pos r
  have si := sin_sum_scaled l r
  have co := cos_sum_scaled l r
  change a*b*c=dot u w at co
  have D : sqDist A B=a^2+b^2-2*a*b*c := by
    have red : sqDist A B=sqNorm u+sqNorm w-2*dot u w := by dsimp [u,w,sqDist,sqNorm,dot,vsub];ring
    rw [red,←length_sq,←length_sq,←co];dsimp only [a,b];ring
  have ua : sqDist P A≤4 := by
    have t := pow_le_pow_left₀ (length_nonneg _) la 2
    rw [sqDist_swap P A];simpa only [length_sq,sqDist,sqNorm,vsub,show (2:ℝ)^2=4 by norm_num] using t
  have ub : sqDist P B≤4 := by
    have t := pow_le_pow_left₀ (length_nonneg _) lb 2
    rw [sqDist_swap P B];simpa only [length_sq,sqDist,sqNorm,vsub,show (2:ℝ)^2=4 by norm_num] using t
  have a0 : 0≤a := length_nonneg _
  have b0 : 0≤b := length_nonneg _
  let m := max (4:ℝ) (8*(1-c))
  have lo : 0≤m := (by norm_num : (0:ℝ)≤4).trans (le_max_left _ _)
  have af : a≤2 := la
  have bf : b≤2 := lb
  have c₀ := mul_nonneg (mul_nonneg (sub_nonneg.mpr af) (sub_nonneg.mpr bf)) lo
  have c₁ := mul_nonneg (mul_nonneg a0 (sub_nonneg.mpr bf)) (sub_nonneg.mpr (show 4≤m from le_max_left _ _))
  have c₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr af) b0) (sub_nonneg.mpr (show 4≤m from le_max_left _ _))
  have c₃ := mul_nonneg (mul_nonneg a0 b0) (sub_nonneg.mpr (show 8*(1-c)≤m from le_max_right _ _))
  refine ⟨h₁,h₂,la,lb,⟨add_pos l0.1 r0.1,?_⟩,si,D,DiskCovering.N29.Lower.B17.Classification.SeventeenFivePrice.leg_area ua ub,?_,?_⟩
  · change angle u v+angle v w<_;linarith only [l0.2,r0.2]
  · change sqDist A B≤m
    nlinarith only [D,c₀,c₁,c₂,c₃,mul_nonneg a0 (sub_nonneg.mpr af),mul_nonneg b0 (sub_nonneg.mpr bf)]
  · change 2*a*b*(1-c)≤sqDist A B
    nlinarith only [D,sq_nonneg (a-b)]

def ChartWith (extra : Point→Point→Point→Point→Prop) (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (z p : Fin n) : Prop :=
  ∃ a : Slot,∃ t : Fin 6,t.val≤3 ∧ Fits (ownerSlots D hb z) a t ∧
    sideFaces D.labels.1 (positiveOwners d) z=(sides (ownerSlots D hb z)).image (siteFace D hb z) ∧
    ({z,p,ownerAt D hb a}:Finset (Fin n))∈D.labels.1 ∧
    ({z,p,ownerAt D hb (finish a t)}:Finset (Fin n))∈D.labels.1 ∧
    extra (scaled d p) (scaled d (ownerAt D hb a)) (scaled d z) (scaled d (ownerAt D hb (finish a t)))

theorem original (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) {z p : Fin n}
    (zo : z∉positiveOwners d) (po : p∉positiveOwners d) (zp : z≠p)
    (T : DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Exit.ShortChart D hb z p) : ChartWith Metric D hb z p := by
  obtain ⟨a,t,small,fit,actual,left,right⟩ := T
  obtain ⟨l,r⟩ := positive_flanks D hb M zo po zp small fit actual left right
  have scale {x y v : Fin n} (h : 0<orient (d x) (d y) (d v)) :
      0<orient (scaled d x) (scaled d y) (scaled d v) := by
    change 0<orient (DiskCovering.N29.Lower.Classification.OriginalArea.p d x) (DiskCovering.N29.Lower.Classification.OriginalArea.p d y) (DiskCovering.N29.Lower.Classification.OriginalArea.p d v)
    simp only [DiskCovering.N29.Lower.Classification.OriginalArea.p,DiskCovering.N29.Lower.Classification.OriginalArea.scaled_orient]
    exact mul_pos (by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]) h
  have leg (i : Slot) (f : ({z,p,ownerAt D hb i}:Finset (Fin n))∈D.labels.1) :
      length (vsub (scaled d (ownerAt D hb i)) (scaled d p))≤2 := by
    have own := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem (ownerAt D hb) (Finset.mem_univ i)
    exact edge_legs D M.covering cap (adjacent_of_face f (fun eq => po (eq ▸ own)) (by simp) (by simp))
  exact ⟨a,t,small,fit,actual,left,right,of_turns (scale l) (scale r) (leg a left) (leg _ right)⟩

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
