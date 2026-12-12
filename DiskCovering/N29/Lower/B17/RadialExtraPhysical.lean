module

public import DiskCovering.N29.Lower.B17.RadialExtraProbe
public import DiskCovering.N29.Lower.B17.Fan.Census
meta import DiskCovering.N29.Lower.B17.RadialExtraProbe
meta import DiskCovering.N29.Lower.B17.Fan.Census

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra.Box Exact.Interval Geometry.Rod.TwoLayerBoundaryCount
noncomputable section

theorem all_boxes : run ⟨cutoff,2+eccentricity⟩ ⟨cutoff-eccentricity,2⟩ 22=true := by native_decide

/-- Only the physically realized DD edge and its common circumdisk enter the
two-dimensional domain. X and Y are the same original sites in both terms. -/
theorem on_near_edge {X Y : Point} (near : length X≤DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.E) (far : DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.A≤length Y)
    (dd : length (vsub Y X)≤2) :
    supply (length Y) (length (vsub Y X)) (sqNorm X)≤(cap:ℝ) := by
  let t := length Y
  let s := length (vsub Y X)
  let x := length X
  have fw := length_vsub_triangle Y X (0,0)
  rw [length_vsub_zero,length_vsub_zero] at fw
  have bw := length_vsub_triangle Y (0,0) X
  rw [length_vsub_zero,length_zero_vsub] at bw
  change t≤s+x at fw
  change s≤t+x at bw
  have hE : x≤(eccentricity:ℝ) := by simpa only [eccentricity,Rat.cast_div,Rat.cast_ofNat] using near
  have hc : (cutoff:ℝ)≤t := le_trans (by norm_num [cutoff] : (cutoff:ℝ)≤DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.A) far
  have span : |t-s|≤x := _root_.abs_le.mpr ⟨by linarith only [bw],by linarith only [fw]⟩
  apply run_sound all_boxes (t:=t) (s:=s)
  · constructor
    · exact hc
    · change t≤((2+eccentricity:ℚ):ℝ);push_cast;change s≤2 at dd;linarith only [dd,fw,hE]
  · constructor
    · change ((cutoff-eccentricity:ℚ):ℝ)≤s;push_cast;linarith only [hc,fw,hE]
    · exact dd
  · rw [←length_sq];exact pow_le_pow_left₀ (length_nonneg X) hE 2
  · rw [←length_sq];simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) span 2
  · exact span.trans hE

theorem on_pair {X Y : Point} (near : length X≤DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.E) (far : DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.A<length Y)
    (dd : length (vsub Y X)≤2) :
    supply (length Y) (length (vsub Y X)) (sqNorm X)≤(cap:ℝ) := on_near_edge near far.le dd

theorem original_supply {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} {i : Nat}
    (freq : Recurs d mark r K) (cover : covers n d r) (hu : r≤(Root.cap:ℝ))
    (_hit : words[i]?=some w) (special : Fan.B17Unit22.FanFine.isRadial w i=true) (out : DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.outlier d label)
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1) :
    let z := DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.pairAt d label
    ∃ a b : Fin 2,a≠b ∧ length (z a)≤DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.E ∧ DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.A<length (z b) ∧ length (z b)≤2+DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.E ∧
      supply (length (z b)) (length (vsub (z b) (z a))) (sqNorm (z a))≤(cap:ℝ) := by
  have radialCases : Fan.B17Unit22.FanFine.radialWords.all (fun row => validFaces row.word)=true := by native_decide
  obtain ⟨row,member,match_⟩ := List.any_eq_true.mp special
  obtain ⟨_,eq,_⟩ := of_decide_eq_true match_
  have vf := List.all_eq_true.mp radialCases row member
  rw [eq] at vf
  let z := DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.pairAt d label
  let p := scaled d label
  have D := from_original w freq cover hu H vf real
  obtain ⟨o,center⟩ := D.common 33
  have shape : fs w 33=[20,27,28] := by rfl
  have hd (j : Nat) (hj : j∈[20,27,28]) : length (vsub (p j) o)≤1 := by
    apply length_le_radius_of_sqDist_le (by norm_num : (0:ℝ)≤1)
    exact (by simpa only [one_pow] using center j (by change j∈fs w 33;rw [shape];exact hj))
  have dd : length (vsub (z 1) (z 0))≤2 := by
    have tr := length_vsub_triangle (p 28) o (p 27)
    rw [length_vsub_swap o (p 27)] at tr
    have scale : (Classification.B17Unit22.OrdinaryFoot.q:ℝ)=DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.Q := by norm_num [Classification.B17Unit22.OrdinaryFoot.q,DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.Q]
    have left : z 0=p 27 := by simp [z,p,DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.pairAt,scaled,scale]
    have right : z 1=p 28 := by simp [z,p,DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.pairAt,scaled,scale]
    rw [left,right]
    linarith only [hd 28 (by decide),hd 27 (by decide),tr]
  have upper (x y : Point) (n : length x≤DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.E) (span : length (vsub y x)≤2) : length y≤2+DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.E := by
    have tr := length_vsub_triangle y x (0,0)
    rw [length_vsub_zero,length_vsub_zero] at tr
    linarith only [tr,n,span]
  obtain ⟨small,large⟩ := out
  change min (length (z 0)) (length (z 1))≤_ at small
  change _<max (length (z 0)) (length (z 1)) at large
  rcases le_total (length (z 0)) (length (z 1)) with left|right
  · rw [min_eq_left left] at small
    rw [max_eq_right left] at large
    exact ⟨0,1,by decide,small,large,upper _ _ small dd,on_pair small large dd⟩
  · rw [min_eq_right right] at small
    rw [max_eq_left right] at large
    rw [length_vsub_swap] at dd
    exact ⟨1,0,by decide,small,large,upper _ _ small dd,on_pair small large dd⟩

end
end DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra
