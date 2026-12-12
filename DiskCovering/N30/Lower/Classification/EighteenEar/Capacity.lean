module

public import DiskCovering.N30.Lower.Classification.EighteenEar.Blocks.Block000
public import DiskCovering.N30.Lower.Classification.EighteenEar.Blocks.Block001
public import DiskCovering.N30.Lower.Classification.EighteenEar.Blocks.Block002
public import DiskCovering.N30.Lower.Classification.EighteenEar.Blocks.Block003

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenEar.Rows
open DiskCovering.N30.Lower.Classification.EighteenEar.Blocks.Rows
open scoped BigOperators
noncomputable section

private theorem tangent_domain {a : ℝ} (h : 0 ≤ a ∧ a ≤ 0.219806) :
    ((0 : ℚ) : ℝ) ≤ a ∧ a ≤ ((0.219806 : ℚ) : ℝ) := by
  have upper : ((0.219806 : ℚ) : ℝ) = (0.219806 : ℝ) := by norm_num
  simpa only [Rat.cast_zero, upper] using h

theorem nine_distinct (a : Fin 9→ℝ) (dom : ∀ i,0≤a i ∧ a i≤0.219806)
    (funds : Real.pi-9*0.219806≤∑ i,a i)
    (geom : 2*Real.pi≤0+(218209/1000000)*halfChord 2 1 (a 0)+(1218209/1000000)*halfChord 1 1 (a 1)+(781791/1000000)*halfChord 1 2 (a 1)+2*halfChord 1 1 (a 2)+2*halfChord 1 1 (a 3)+2*halfChord 1 1 (a 4)+2*halfChord 1 1 (a 5)+2*halfChord 1 1 (a 6)+(1218209/1000000)*halfChord 1 1 (a 7)+(781791/1000000)*halfChord 1 2 (a 7)+(218209/1000000)*halfChord 2 1 (a 8)) : False := by
  have h0_0:=sound line0 14 valid0 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line0,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_0
  have v0 : (218209/1000000)*halfChord 2 1 (a 0)+(28179/40000)*a 0≤(1256506993057/5000000000000):=by
    linarith only [h0_0,(dom 0).1]
  have h1_1:=sound line1 11 valid1 (a:=a 1) (tangent_domain (dom 1))
  norm_num only [line1,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h1_1
  have h1_2:=sound line2 12 valid2 (a:=a 1) (tangent_domain (dom 1))
  norm_num only [line2,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h1_2
  have v1 : (1218209/1000000)*halfChord 1 1 (a 1)+(781791/1000000)*halfChord 1 2 (a 1)+(28179/40000)*a 1≤(12012428954461/10000000000000):=by
    linarith only [h1_1,h1_2,(dom 1).1]
  have h2_3:=sound line3 11 valid3 (a:=a 2) (tangent_domain (dom 2))
  norm_num only [line3,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h2_3
  have v2 : 2*halfChord 1 1 (a 2)+(28179/40000)*a 2≤(838309/1000000):=by
    linarith only [h2_3,(dom 2).1]
  have h3_3:=sound line3 11 valid3 (a:=a 3) (tangent_domain (dom 3))
  norm_num only [line3,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h3_3
  have v3 : 2*halfChord 1 1 (a 3)+(28179/40000)*a 3≤(838309/1000000):=by
    linarith only [h3_3,(dom 3).1]
  have h4_3:=sound line3 11 valid3 (a:=a 4) (tangent_domain (dom 4))
  norm_num only [line3,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h4_3
  have v4 : 2*halfChord 1 1 (a 4)+(28179/40000)*a 4≤(838309/1000000):=by
    linarith only [h4_3,(dom 4).1]
  have h5_3:=sound line3 11 valid3 (a:=a 5) (tangent_domain (dom 5))
  norm_num only [line3,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h5_3
  have v5 : 2*halfChord 1 1 (a 5)+(28179/40000)*a 5≤(838309/1000000):=by
    linarith only [h5_3,(dom 5).1]
  have h6_3:=sound line3 11 valid3 (a:=a 6) (tangent_domain (dom 6))
  norm_num only [line3,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h6_3
  have v6 : 2*halfChord 1 1 (a 6)+(28179/40000)*a 6≤(838309/1000000):=by
    linarith only [h6_3,(dom 6).1]
  have h7_1:=sound line1 11 valid1 (a:=a 7) (tangent_domain (dom 7))
  norm_num only [line1,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h7_1
  have h7_2:=sound line2 12 valid2 (a:=a 7) (tangent_domain (dom 7))
  norm_num only [line2,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h7_2
  have v7 : (1218209/1000000)*halfChord 1 1 (a 7)+(781791/1000000)*halfChord 1 2 (a 7)+(28179/40000)*a 7≤(12012428954461/10000000000000):=by
    linarith only [h7_1,h7_2,(dom 7).1]
  have h8_0:=sound line0 14 valid0 (a:=a 8) (tangent_domain (dom 8))
  norm_num only [line0,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h8_0
  have v8 : (218209/1000000)*halfChord 2 1 (a 8)+(28179/40000)*a 8≤(1256506993057/5000000000000):=by
    linarith only [h8_0,(dom 8).1]
  simp only [Fin.sum_univ_succ] at funds
  norm_num [Fin.succ] at funds
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,v8,geom,funds,Real.pi_gt_d6]

theorem chain_repeat_0 (a : Fin 6→ℝ) (dom : ∀ i,0≤a i ∧ a i≤0.219806)
    (funds : Real.pi-12*0.219806≤∑ i,a i)
    (geom : 2*Real.pi≤0+2*halfChord 0 1 (a 0)+1*halfChord 1 1 (a 0)+1*halfChord 1 2 (a 0)+2*halfChord 1 1 (a 1)+2*halfChord 1 1 (a 2)+2*halfChord 1 1 (a 3)+2*halfChord 1 1 (a 4)+1*halfChord 1 1 (a 5)+1*halfChord 1 2 (a 5)) : False := by
  have h0_4:=sound line4 9 valid4 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line4,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_4
  have h0_5:=sound line5 10 valid5 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line5,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_5
  have h0_6:=sound line6 11 valid6 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line6,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_6
  have v0 : 2*halfChord 0 1 (a 0)+1*halfChord 1 1 (a 0)+1*halfChord 1 2 (a 0)+(290093/500000)*a 0≤(9296001/5000000):=by
    linarith only [h0_4,h0_5,h0_6,(dom 0).1]
  have h1_7:=sound line7 11 valid7 (a:=a 1) (tangent_domain (dom 1))
  norm_num only [line7,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h1_7
  have v1 : 2*halfChord 1 1 (a 1)+(290093/500000)*a 1≤(4122911/5000000):=by
    linarith only [h1_7,(dom 1).1]
  have h2_7:=sound line7 11 valid7 (a:=a 2) (tangent_domain (dom 2))
  norm_num only [line7,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h2_7
  have v2 : 2*halfChord 1 1 (a 2)+(290093/500000)*a 2≤(4122911/5000000):=by
    linarith only [h2_7,(dom 2).1]
  have h3_7:=sound line7 11 valid7 (a:=a 3) (tangent_domain (dom 3))
  norm_num only [line7,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h3_7
  have v3 : 2*halfChord 1 1 (a 3)+(290093/500000)*a 3≤(4122911/5000000):=by
    linarith only [h3_7,(dom 3).1]
  have h4_7:=sound line7 11 valid7 (a:=a 4) (tangent_domain (dom 4))
  norm_num only [line7,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h4_7
  have v4 : 2*halfChord 1 1 (a 4)+(290093/500000)*a 4≤(4122911/5000000):=by
    linarith only [h4_7,(dom 4).1]
  have h5_8:=sound line8 10 valid8 (a:=a 5) (tangent_domain (dom 5))
  norm_num only [line8,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h5_8
  have h5_9:=sound line9 12 valid9 (a:=a 5) (tangent_domain (dom 5))
  norm_num only [line9,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h5_9
  have v5 : 1*halfChord 1 1 (a 5)+1*halfChord 1 2 (a 5)+(290093/500000)*a 5≤(1621499/1250000):=by
    linarith only [h5_8,h5_9,(dom 5).1]
  simp only [Fin.sum_univ_succ] at funds
  norm_num [Fin.succ] at funds
  linarith only [v0,v1,v2,v3,v4,v5,geom,funds,Real.pi_gt_d6]

theorem chain_repeat_1 (a : Fin 6→ℝ) (dom : ∀ i,0≤a i ∧ a i≤0.219806)
    (funds : Real.pi-12*0.219806≤∑ i,a i)
    (geom : 2*Real.pi≤0+2*halfChord 0 1 (a 0)+2*halfChord 1 1 (a 0)+1*halfChord 1 1 (a 1)+1*halfChord 1 2 (a 1)+2*halfChord 1 1 (a 2)+2*halfChord 1 1 (a 3)+2*halfChord 1 1 (a 4)+1*halfChord 1 1 (a 5)+1*halfChord 1 2 (a 5)) : False := by
  have h0_10:=sound line10 10 valid10 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line10,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_10
  have h0_11:=sound line11 11 valid11 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line11,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_11
  have v0 : 2*halfChord 0 1 (a 0)+2*halfChord 1 1 (a 0)+(606893/1000000)*a 0≤(6909821/5000000):=by
    linarith only [h0_10,h0_11,(dom 0).1]
  have h1_12:=sound line12 10 valid12 (a:=a 1) (tangent_domain (dom 1))
  norm_num only [line12,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h1_12
  have h1_13:=sound line13 12 valid13 (a:=a 1) (tangent_domain (dom 1))
  norm_num only [line13,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h1_13
  have v1 : 1*halfChord 1 1 (a 1)+1*halfChord 1 2 (a 1)+(606893/1000000)*a 1≤(6493529/5000000):=by
    linarith only [h1_12,h1_13,(dom 1).1]
  have h2_14:=sound line14 11 valid14 (a:=a 2) (tangent_domain (dom 2))
  norm_num only [line14,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h2_14
  have v2 : 2*halfChord 1 1 (a 2)+(606893/1000000)*a 2≤(1034181/1250000):=by
    linarith only [h2_14,(dom 2).1]
  have h3_14:=sound line14 11 valid14 (a:=a 3) (tangent_domain (dom 3))
  norm_num only [line14,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h3_14
  have v3 : 2*halfChord 1 1 (a 3)+(606893/1000000)*a 3≤(1034181/1250000):=by
    linarith only [h3_14,(dom 3).1]
  have h4_14:=sound line14 11 valid14 (a:=a 4) (tangent_domain (dom 4))
  norm_num only [line14,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h4_14
  have v4 : 2*halfChord 1 1 (a 4)+(606893/1000000)*a 4≤(1034181/1250000):=by
    linarith only [h4_14,(dom 4).1]
  have h5_12:=sound line12 10 valid12 (a:=a 5) (tangent_domain (dom 5))
  norm_num only [line12,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h5_12
  have h5_13:=sound line13 12 valid13 (a:=a 5) (tangent_domain (dom 5))
  norm_num only [line13,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h5_13
  have v5 : 1*halfChord 1 1 (a 5)+1*halfChord 1 2 (a 5)+(606893/1000000)*a 5≤(6493529/5000000):=by
    linarith only [h5_12,h5_13,(dom 5).1]
  simp only [Fin.sum_univ_succ] at funds
  norm_num [Fin.succ] at funds
  linarith only [v0,v1,v2,v3,v4,v5,geom,funds,Real.pi_gt_d6]

theorem chain_repeat_2 (a : Fin 6→ℝ) (dom : ∀ i,0≤a i ∧ a i≤0.219806)
    (funds : Real.pi-12*0.219806≤∑ i,a i)
    (geom : 2*Real.pi≤0+2*halfChord 0 1 (a 0)+2*halfChord 1 1 (a 0)+1*halfChord 1 1 (a 1)+1*halfChord 1 2 (a 1)+2*halfChord 1 1 (a 2)+2*halfChord 1 1 (a 3)+2*halfChord 1 1 (a 4)+1*halfChord 1 1 (a 5)+1*halfChord 1 2 (a 5)) : False := by
  have h0_15:=sound line15 10 valid15 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line15,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_15
  have h0_16:=sound line16 11 valid16 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line16,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_16
  have v0 : 2*halfChord 0 1 (a 0)+2*halfChord 1 1 (a 0)+(30389/50000)*a 0≤(1382029/1000000):=by
    linarith only [h0_15,h0_16,(dom 0).1]
  have h1_17:=sound line17 10 valid17 (a:=a 1) (tangent_domain (dom 1))
  norm_num only [line17,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h1_17
  have h1_18:=sound line18 12 valid18 (a:=a 1) (tangent_domain (dom 1))
  norm_num only [line18,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h1_18
  have v1 : 1*halfChord 1 1 (a 1)+1*halfChord 1 2 (a 1)+(30389/50000)*a 1≤(1298757/1000000):=by
    linarith only [h1_17,h1_18,(dom 1).1]
  have h2_19:=sound line19 11 valid19 (a:=a 2) (tangent_domain (dom 2))
  norm_num only [line19,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h2_19
  have v2 : 2*halfChord 1 1 (a 2)+(30389/50000)*a 2≤(4137191/5000000):=by
    linarith only [h2_19,(dom 2).1]
  have h3_19:=sound line19 11 valid19 (a:=a 3) (tangent_domain (dom 3))
  norm_num only [line19,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h3_19
  have v3 : 2*halfChord 1 1 (a 3)+(30389/50000)*a 3≤(4137191/5000000):=by
    linarith only [h3_19,(dom 3).1]
  have h4_19:=sound line19 11 valid19 (a:=a 4) (tangent_domain (dom 4))
  norm_num only [line19,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h4_19
  have v4 : 2*halfChord 1 1 (a 4)+(30389/50000)*a 4≤(4137191/5000000):=by
    linarith only [h4_19,(dom 4).1]
  have h5_17:=sound line17 10 valid17 (a:=a 5) (tangent_domain (dom 5))
  norm_num only [line17,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h5_17
  have h5_18:=sound line18 12 valid18 (a:=a 5) (tangent_domain (dom 5))
  norm_num only [line18,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h5_18
  have v5 : 1*halfChord 1 1 (a 5)+1*halfChord 1 2 (a 5)+(30389/50000)*a 5≤(1298757/1000000):=by
    linarith only [h5_17,h5_18,(dom 5).1]
  simp only [Fin.sum_univ_succ] at funds
  norm_num [Fin.succ] at funds
  linarith only [v0,v1,v2,v3,v4,v5,geom,funds,Real.pi_gt_d6]

theorem chain_repeat_3 (a : Fin 6→ℝ) (dom : ∀ i,0≤a i ∧ a i≤0.219806)
    (funds : Real.pi-12*0.219806≤∑ i,a i)
    (geom : 2*Real.pi≤0+2*halfChord 0 1 (a 0)+2*halfChord 1 1 (a 0)+1*halfChord 1 1 (a 1)+1*halfChord 1 2 (a 1)+2*halfChord 1 1 (a 2)+2*halfChord 1 1 (a 3)+2*halfChord 1 1 (a 4)+1*halfChord 1 1 (a 5)+1*halfChord 1 2 (a 5)) : False := by
  have h0_15:=sound line15 10 valid15 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line15,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_15
  have h0_16:=sound line16 11 valid16 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line16,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_16
  have v0 : 2*halfChord 0 1 (a 0)+2*halfChord 1 1 (a 0)+(30389/50000)*a 0≤(1382029/1000000):=by
    linarith only [h0_15,h0_16,(dom 0).1]
  have h1_17:=sound line17 10 valid17 (a:=a 1) (tangent_domain (dom 1))
  norm_num only [line17,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h1_17
  have h1_18:=sound line18 12 valid18 (a:=a 1) (tangent_domain (dom 1))
  norm_num only [line18,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h1_18
  have v1 : 1*halfChord 1 1 (a 1)+1*halfChord 1 2 (a 1)+(30389/50000)*a 1≤(1298757/1000000):=by
    linarith only [h1_17,h1_18,(dom 1).1]
  have h2_19:=sound line19 11 valid19 (a:=a 2) (tangent_domain (dom 2))
  norm_num only [line19,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h2_19
  have v2 : 2*halfChord 1 1 (a 2)+(30389/50000)*a 2≤(4137191/5000000):=by
    linarith only [h2_19,(dom 2).1]
  have h3_19:=sound line19 11 valid19 (a:=a 3) (tangent_domain (dom 3))
  norm_num only [line19,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h3_19
  have v3 : 2*halfChord 1 1 (a 3)+(30389/50000)*a 3≤(4137191/5000000):=by
    linarith only [h3_19,(dom 3).1]
  have h4_19:=sound line19 11 valid19 (a:=a 4) (tangent_domain (dom 4))
  norm_num only [line19,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h4_19
  have v4 : 2*halfChord 1 1 (a 4)+(30389/50000)*a 4≤(4137191/5000000):=by
    linarith only [h4_19,(dom 4).1]
  have h5_17:=sound line17 10 valid17 (a:=a 5) (tangent_domain (dom 5))
  norm_num only [line17,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h5_17
  have h5_18:=sound line18 12 valid18 (a:=a 5) (tangent_domain (dom 5))
  norm_num only [line18,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h5_18
  have v5 : 1*halfChord 1 1 (a 5)+1*halfChord 1 2 (a 5)+(30389/50000)*a 5≤(1298757/1000000):=by
    linarith only [h5_17,h5_18,(dom 5).1]
  simp only [Fin.sum_univ_succ] at funds
  norm_num [Fin.succ] at funds
  linarith only [v0,v1,v2,v3,v4,v5,geom,funds,Real.pi_gt_d6]

theorem chain_repeat_4 (a : Fin 6→ℝ) (dom : ∀ i,0≤a i ∧ a i≤0.219806)
    (funds : Real.pi-12*0.219806≤∑ i,a i)
    (geom : 2*Real.pi≤0+2*halfChord 0 1 (a 0)+2*halfChord 1 1 (a 0)+1*halfChord 1 1 (a 1)+1*halfChord 1 2 (a 1)+2*halfChord 1 1 (a 2)+2*halfChord 1 1 (a 3)+2*halfChord 1 1 (a 4)+1*halfChord 1 1 (a 5)+1*halfChord 1 2 (a 5)) : False := by
  have h0_10:=sound line10 10 valid10 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line10,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_10
  have h0_11:=sound line11 11 valid11 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line11,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_11
  have v0 : 2*halfChord 0 1 (a 0)+2*halfChord 1 1 (a 0)+(606893/1000000)*a 0≤(6909821/5000000):=by
    linarith only [h0_10,h0_11,(dom 0).1]
  have h1_12:=sound line12 10 valid12 (a:=a 1) (tangent_domain (dom 1))
  norm_num only [line12,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h1_12
  have h1_13:=sound line13 12 valid13 (a:=a 1) (tangent_domain (dom 1))
  norm_num only [line13,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h1_13
  have v1 : 1*halfChord 1 1 (a 1)+1*halfChord 1 2 (a 1)+(606893/1000000)*a 1≤(6493529/5000000):=by
    linarith only [h1_12,h1_13,(dom 1).1]
  have h2_14:=sound line14 11 valid14 (a:=a 2) (tangent_domain (dom 2))
  norm_num only [line14,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h2_14
  have v2 : 2*halfChord 1 1 (a 2)+(606893/1000000)*a 2≤(1034181/1250000):=by
    linarith only [h2_14,(dom 2).1]
  have h3_14:=sound line14 11 valid14 (a:=a 3) (tangent_domain (dom 3))
  norm_num only [line14,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h3_14
  have v3 : 2*halfChord 1 1 (a 3)+(606893/1000000)*a 3≤(1034181/1250000):=by
    linarith only [h3_14,(dom 3).1]
  have h4_14:=sound line14 11 valid14 (a:=a 4) (tangent_domain (dom 4))
  norm_num only [line14,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h4_14
  have v4 : 2*halfChord 1 1 (a 4)+(606893/1000000)*a 4≤(1034181/1250000):=by
    linarith only [h4_14,(dom 4).1]
  have h5_12:=sound line12 10 valid12 (a:=a 5) (tangent_domain (dom 5))
  norm_num only [line12,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h5_12
  have h5_13:=sound line13 12 valid13 (a:=a 5) (tangent_domain (dom 5))
  norm_num only [line13,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h5_13
  have v5 : 1*halfChord 1 1 (a 5)+1*halfChord 1 2 (a 5)+(606893/1000000)*a 5≤(6493529/5000000):=by
    linarith only [h5_12,h5_13,(dom 5).1]
  simp only [Fin.sum_univ_succ] at funds
  norm_num [Fin.succ] at funds
  linarith only [v0,v1,v2,v3,v4,v5,geom,funds,Real.pi_gt_d6]

theorem chain_repeat_5 (a : Fin 6→ℝ) (dom : ∀ i,0≤a i ∧ a i≤0.219806)
    (funds : Real.pi-12*0.219806≤∑ i,a i)
    (geom : 2*Real.pi≤0+2*halfChord 0 1 (a 0)+1*halfChord 1 1 (a 0)+1*halfChord 1 2 (a 0)+1*halfChord 1 1 (a 1)+1*halfChord 1 2 (a 1)+2*halfChord 1 1 (a 2)+2*halfChord 1 1 (a 3)+2*halfChord 1 1 (a 4)+2*halfChord 1 1 (a 5)) : False := by
  have h0_4:=sound line4 9 valid4 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line4,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_4
  have h0_5:=sound line5 10 valid5 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line5,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_5
  have h0_6:=sound line6 11 valid6 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line6,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_6
  have v0 : 2*halfChord 0 1 (a 0)+1*halfChord 1 1 (a 0)+1*halfChord 1 2 (a 0)+(290093/500000)*a 0≤(9296001/5000000):=by
    linarith only [h0_4,h0_5,h0_6,(dom 0).1]
  have h1_8:=sound line8 10 valid8 (a:=a 1) (tangent_domain (dom 1))
  norm_num only [line8,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h1_8
  have h1_9:=sound line9 12 valid9 (a:=a 1) (tangent_domain (dom 1))
  norm_num only [line9,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h1_9
  have v1 : 1*halfChord 1 1 (a 1)+1*halfChord 1 2 (a 1)+(290093/500000)*a 1≤(1621499/1250000):=by
    linarith only [h1_8,h1_9,(dom 1).1]
  have h2_7:=sound line7 11 valid7 (a:=a 2) (tangent_domain (dom 2))
  norm_num only [line7,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h2_7
  have v2 : 2*halfChord 1 1 (a 2)+(290093/500000)*a 2≤(4122911/5000000):=by
    linarith only [h2_7,(dom 2).1]
  have h3_7:=sound line7 11 valid7 (a:=a 3) (tangent_domain (dom 3))
  norm_num only [line7,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h3_7
  have v3 : 2*halfChord 1 1 (a 3)+(290093/500000)*a 3≤(4122911/5000000):=by
    linarith only [h3_7,(dom 3).1]
  have h4_7:=sound line7 11 valid7 (a:=a 4) (tangent_domain (dom 4))
  norm_num only [line7,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h4_7
  have v4 : 2*halfChord 1 1 (a 4)+(290093/500000)*a 4≤(4122911/5000000):=by
    linarith only [h4_7,(dom 4).1]
  have h5_7:=sound line7 11 valid7 (a:=a 5) (tangent_domain (dom 5))
  norm_num only [line7,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h5_7
  have v5 : 2*halfChord 1 1 (a 5)+(290093/500000)*a 5≤(4122911/5000000):=by
    linarith only [h5_7,(dom 5).1]
  simp only [Fin.sum_univ_succ] at funds
  norm_num [Fin.succ] at funds
  linarith only [v0,v1,v2,v3,v4,v5,geom,funds,Real.pi_gt_d6]

theorem ear_end_radial_large (a : Fin 7→ℝ) (dom : ∀ i,0≤a i ∧ a i≤0.219806)
    (funds : Real.pi-11*0.219806≤∑ i,a i)
    (geom : 2*Real.pi≤0+1*halfChord (49/50) 1 (a 0)+1*halfChord (49/50) 2 (a 0)+2*halfChord 1 1 (a 1)+2*halfChord 1 1 (a 2)+2*halfChord 1 1 (a 3)+2*halfChord 1 1 (a 4)+2*halfChord 1 1 (a 5)+1*halfChord 1 1 (a 6)+1*halfChord 1 2 (a 6)) : False := by
  have h0_20:=sound line20 10 valid20 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line20,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_20
  have h0_21:=sound line21 12 valid21 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line21,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_21
  have v0 : 1*halfChord (49/50) 1 (a 0)+1*halfChord (49/50) 2 (a 0)+(174491/250000)*a 0≤(646183/500000):=by
    linarith only [h0_20,h0_21,(dom 0).1]
  have h1_22:=sound line22 11 valid22 (a:=a 1) (tangent_domain (dom 1))
  norm_num only [line22,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h1_22
  have v1 : 2*halfChord 1 1 (a 1)+(174491/250000)*a 1≤(2093841/2500000):=by
    linarith only [h1_22,(dom 1).1]
  have h2_22:=sound line22 11 valid22 (a:=a 2) (tangent_domain (dom 2))
  norm_num only [line22,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h2_22
  have v2 : 2*halfChord 1 1 (a 2)+(174491/250000)*a 2≤(2093841/2500000):=by
    linarith only [h2_22,(dom 2).1]
  have h3_22:=sound line22 11 valid22 (a:=a 3) (tangent_domain (dom 3))
  norm_num only [line22,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h3_22
  have v3 : 2*halfChord 1 1 (a 3)+(174491/250000)*a 3≤(2093841/2500000):=by
    linarith only [h3_22,(dom 3).1]
  have h4_22:=sound line22 11 valid22 (a:=a 4) (tangent_domain (dom 4))
  norm_num only [line22,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h4_22
  have v4 : 2*halfChord 1 1 (a 4)+(174491/250000)*a 4≤(2093841/2500000):=by
    linarith only [h4_22,(dom 4).1]
  have h5_22:=sound line22 11 valid22 (a:=a 5) (tangent_domain (dom 5))
  norm_num only [line22,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h5_22
  have v5 : 2*halfChord 1 1 (a 5)+(174491/250000)*a 5≤(2093841/2500000):=by
    linarith only [h5_22,(dom 5).1]
  have h6_23:=sound line23 10 valid23 (a:=a 6) (tangent_domain (dom 6))
  norm_num only [line23,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h6_23
  have h6_24:=sound line24 12 valid24 (a:=a 6) (tangent_domain (dom 6))
  norm_num only [line24,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h6_24
  have v6 : 1*halfChord 1 1 (a 6)+1*halfChord 1 2 (a 6)+(174491/250000)*a 6≤(3260851/2500000):=by
    linarith only [h6_23,h6_24,(dom 6).1]
  simp only [Fin.sum_univ_succ] at funds
  norm_num [Fin.succ] at funds
  linarith only [v0,v1,v2,v3,v4,v5,v6,geom,funds,Real.pi_gt_d6]

theorem ear_end_radial_small (a : Fin 8→ℝ) (dom : ∀ i,0≤a i ∧ a i≤0.219806)
    (funds : Real.pi-10*0.219806≤∑ i,a i)
    (geom : 2*Real.pi≤(9984117/500000000)+(302549/1000000)*halfChord 0 (3/2) (a 0)+1*halfChord 1 1 (a 0)+(697451/1000000)*halfChord 1 2 (a 0)+2*halfChord 1 1 (a 1)+2*halfChord 1 1 (a 2)+2*halfChord 1 1 (a 3)+2*halfChord 1 1 (a 4)+2*halfChord 1 1 (a 5)+(1302549/1000000)*halfChord 1 1 (a 6)+(697451/1000000)*halfChord 1 2 (a 6)+(302549/1000000)*halfChord 1 1 (a 7)+(302549/1000000)*halfChord 1 (3/2) (a 7)) : False := by
  have h0_25:=sound line25 10 valid25 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line25,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_25
  have h0_26:=sound line26 11 valid26 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line26,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_26
  have h0_27:=sound line27 12 valid27 (a:=a 0) (tangent_domain (dom 0))
  norm_num only [line27,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h0_27
  have v0 : (302549/1000000)*halfChord 0 (3/2) (a 0)+1*halfChord 1 1 (a 0)+(697451/1000000)*halfChord 1 2 (a 0)+(87593/125000)*a 0≤(11720640252331/10000000000000):=by
    linarith only [h0_25,h0_26,h0_27,(dom 0).1]
  have h1_28:=sound line28 11 valid28 (a:=a 1) (tangent_domain (dom 1))
  norm_num only [line28,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h1_28
  have v1 : 2*halfChord 1 1 (a 1)+(87593/125000)*a 1≤(4189327/5000000):=by
    linarith only [h1_28,(dom 1).1]
  have h2_28:=sound line28 11 valid28 (a:=a 2) (tangent_domain (dom 2))
  norm_num only [line28,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h2_28
  have v2 : 2*halfChord 1 1 (a 2)+(87593/125000)*a 2≤(4189327/5000000):=by
    linarith only [h2_28,(dom 2).1]
  have h3_28:=sound line28 11 valid28 (a:=a 3) (tangent_domain (dom 3))
  norm_num only [line28,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h3_28
  have v3 : 2*halfChord 1 1 (a 3)+(87593/125000)*a 3≤(4189327/5000000):=by
    linarith only [h3_28,(dom 3).1]
  have h4_28:=sound line28 11 valid28 (a:=a 4) (tangent_domain (dom 4))
  norm_num only [line28,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h4_28
  have v4 : 2*halfChord 1 1 (a 4)+(87593/125000)*a 4≤(4189327/5000000):=by
    linarith only [h4_28,(dom 4).1]
  have h5_28:=sound line28 11 valid28 (a:=a 5) (tangent_domain (dom 5))
  norm_num only [line28,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h5_28
  have v5 : 2*halfChord 1 1 (a 5)+(87593/125000)*a 5≤(4189327/5000000):=by
    linarith only [h5_28,(dom 5).1]
  have h6_29:=sound line29 11 valid29 (a:=a 6) (tangent_domain (dom 6))
  norm_num only [line29,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h6_29
  have h6_30:=sound line30 12 valid30 (a:=a 6) (tangent_domain (dom 6))
  norm_num only [line30,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h6_30
  have v6 : (1302549/1000000)*halfChord 1 1 (a 6)+(697451/1000000)*halfChord 1 2 (a 6)+(87593/125000)*a 6≤(11611115524153/10000000000000):=by
    linarith only [h6_29,h6_30,(dom 6).1]
  have h7_31:=sound line31 13 valid31 (a:=a 7) (tangent_domain (dom 7))
  norm_num only [line31,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h7_31
  have h7_32:=sound line32 13 valid32 (a:=a 7) (tangent_domain (dom 7))
  norm_num only [line32,DiskCovering.N30.Lower.Classification.EighteenEar.Line.atR,Rat.cast_div,Rat.cast_ofNat] at h7_32
  have v7 : (302549/1000000)*halfChord 1 1 (a 7)+(302549/1000000)*halfChord 1 (3/2) (a 7)+(87593/125000)*a 7≤(788266913031/2000000000000):=by
    linarith only [h7_31,h7_32,(dom 7).1]
  simp only [Fin.sum_univ_succ] at funds
  norm_num [Fin.succ] at funds
  linarith only [v0,v1,v2,v3,v4,v5,v6,v7,geom,funds,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.Classification.EighteenEar.Rows
