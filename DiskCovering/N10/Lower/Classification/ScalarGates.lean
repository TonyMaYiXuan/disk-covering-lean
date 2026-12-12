module

public import DiskCovering.N10.Root.ExactRoot
public import DiskCovering.Exact.Interval.ScalarTrigInterval

@[expose] public section

/-! Generated exact rational interval proofs.
Every gate is tied to the imported exact radius and an explicit real
formula. A Python PASS does not establish Lean kernel acceptance. -/

namespace DiskCovering.N10.Lower.Classification.ScalarGates
open Root (lower radius radius_isolated upper)
open Exact.Interval
noncomputable section

def a : ℝ := (Real.arcsin radius)

def b : ℝ := (Real.arcsin (2 * radius))

def psi : ℝ := (((2 * Real.pi) - (2 * b)) - (6 * a))

def xi : ℝ := (((2 * Real.pi) - (2 * b)) - (4 * a))

def theta0 : ℝ := (Real.pi - (4 * a))

def pairRadial : ℝ := ((Real.cos (theta0 / 2)) - ((2 * (Real.sqrt ((radius ^ 2) - ((Real.sin (theta0 / 4)) ^ 2)))) * (Real.cos (theta0 / 4))))

def meanArcOne : ℝ := ((Real.pi - (1 * a)) / 8)

def arcEnvelopeDerivativeOne : ℝ := (((2 * ((Real.sin meanArcOne) ^ 2)) + ((Real.cos meanArcOne) * (Real.sqrt ((radius ^ 2) - ((Real.sin meanArcOne) ^ 2))))) - ((((Real.sin meanArcOne) ^ 2) * (Real.cos meanArcOne)) / (Real.sqrt ((radius ^ 2) - ((Real.sin meanArcOne) ^ 2)))))

def arcEnvelopeOne : ℝ := ((meanArcOne - ((Real.sin meanArcOne) * (Real.cos meanArcOne))) + ((Real.sin meanArcOne) * (Real.sqrt ((radius ^ 2) - ((Real.sin meanArcOne) ^ 2)))))

def earAreaOne : ℝ := ((((((8 * (radius ^ 2)) * (Real.sin ((2 * Real.pi) / 8))) + ((28557 / 12500) * (radius ^ 2))) + (7 * (radius ^ 2))) + (1 * (a - (radius * (Real.sqrt (1 - (radius ^ 2))))))) + (8 * arcEnvelopeOne))

def arcAnchor : ℝ := (13 / 40)

def arcAnchorDerivative : ℝ := (((2 * ((Real.sin arcAnchor) ^ 2)) + ((Real.cos arcAnchor) * (Real.sqrt ((radius ^ 2) - ((Real.sin arcAnchor) ^ 2))))) - ((((Real.sin arcAnchor) ^ 2) * (Real.cos arcAnchor)) / (Real.sqrt ((radius ^ 2) - ((Real.sin arcAnchor) ^ 2)))))

def arcAnchorEnvelope : ℝ := ((arcAnchor - ((Real.sin arcAnchor) * (Real.cos arcAnchor))) + ((Real.sin arcAnchor) * (Real.sqrt ((radius ^ 2) - ((Real.sin arcAnchor) ^ 2)))))

def coarseEarAreaTwo : ℝ := ((((((7 * (radius ^ 2)) * (Real.sin ((2 * Real.pi) / 7))) + ((28557 / 6250) * (radius ^ 2))) + (5 * (radius ^ 2))) + (2 * (a - (radius * (Real.sqrt (1 - (radius ^ 2))))))) + (7 / 10))

def coarseEarAreaThree : ℝ := ((((((6 * (radius ^ 2)) * (Real.sin ((2 * Real.pi) / 6))) + ((85671 / 12500) * (radius ^ 2))) + (3 * (radius ^ 2))) + (3 * (a - (radius * (Real.sqrt (1 - (radius ^ 2))))))) + (3 / 5))

def coarseEarAreaFour : ℝ := ((((((5 * (radius ^ 2)) * (Real.sin ((2 * Real.pi) / 5))) + ((28557 / 3125) * (radius ^ 2))) + (1 * (radius ^ 2))) + (4 * (a - (radius * (Real.sqrt (1 - (radius ^ 2))))))) + (1 / 2))

private def v0 : ℝ := radius
private def b0 : Bounds := ⟨(493663554543373 / 1250000000000000), (789861687269397 / 2000000000000000)⟩
private theorem h0 : Contains b0 v0 := by
  constructor
  · have h := radius_isolated.1.le
    norm_num [b0, v0, lower] at h ⊢
    exact h
  · have h := radius_isolated.2.le
    norm_num [b0, v0, upper] at h ⊢
    exact h

private def v1 : ℝ := Real.pi
private def b1 : Bounds := ⟨(157079632679489661923 / 50000000000000000000), (314159265358979323847 / 100000000000000000000)⟩
private theorem h1 : Contains b1 v1 := by
  have h := Exact.Interval.ScalarTrigInterval.pi_contains
  norm_num [Contains, b1, v1, Exact.Interval.ScalarTrigInterval.piBounds] at h ⊢
  exact h

private def v2 : ℝ := (Real.arcsin v0)
private def b2 : Bounds := ⟨(101498143599 / 250000000000), (405992574399 / 1000000000000)⟩
private theorem h2 : Contains b2 v2 := by
  exact Exact.Interval.ScalarTrigInterval.arcsin_contains
    (19746542181665643 / 50000000000000000) (394930843633312861 / 1000000000000000000)
    (3085397215906789 / 7812500000000000) (394930843636068993 / 1000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h0

private def v3 : ℝ := 2
private def b3 : Bounds := ⟨2, 2⟩
private theorem h3 : Contains b3 v3 := by
  norm_num [Contains, b3, v3]

private def v4 : ℝ := (v3 * v0)
private def b4 : Bounds := ⟨(789861687269 / 1000000000000), (78986168727 / 100000000000)⟩
private theorem h4 : Contains b4 v4 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b3 b0 b4) h3 h0

private def v5 : ℝ := (Real.arcsin v4)
private def b5 : Bounds := ⟨(227645859247 / 250000000000), (910583436993 / 1000000000000)⟩
private theorem h5 : Contains b5 v5 := by
  exact Exact.Interval.ScalarTrigInterval.arcsin_contains
    (394930843634043933 / 500000000000000000) (789861687268087867 / 1000000000000000000)
    (789861687271154291 / 1000000000000000000) (197465421817788573 / 250000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h4

private def v6 : ℝ := (v0 ^ 2)
private def b6 : Bounds := ⟨(77985185627 / 500000000000), (31194074251 / 200000000000)⟩
private theorem h6 : Contains b6 v6 := by
  simpa only [v6, pow_two] using
    (Exact.Interval.mul (by decide +kernel : CheckMul b0 b0 b6) h0 h0)

private def v7 : ℝ := (789 / 2000)
private def b7 : Bounds := ⟨(789 / 2000), (789 / 2000)⟩
private theorem h7 : Contains b7 v7 := by
  norm_num [Contains, b7, v7]

private def v8 : ℝ := (v0 - v7)
private def b8 : Bounds := ⟨(215421817 / 500000000000), (86168727 / 200000000000)⟩
private theorem h8 : Contains b8 v8 := by
  simpa only [v8, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b0 ⟨(-789 / 2000), (-789 / 2000)⟩ b8) h0
      (Exact.Interval.neg (by decide +kernel : CheckNeg b7 ⟨(-789 / 2000), (-789 / 2000)⟩) h7))

private def v9 : ℝ := (1 / 2)
private def b9 : Bounds := ⟨(1 / 2), (1 / 2)⟩
private theorem h9 : Contains b9 v9 := by
  norm_num [Contains, b9, v9]

private def v10 : ℝ := (v9 - v0)
private def b10 : Bounds := ⟨(21013831273 / 200000000000), (52534578183 / 500000000000)⟩
private theorem h10 : Contains b10 v10 := by
  simpa only [v10, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b9 ⟨(-789861687269397 / 2000000000000000), (-493663554543373 / 1250000000000000)⟩ b10) h9
      (Exact.Interval.neg (by decide +kernel : CheckNeg b0 ⟨(-789861687269397 / 2000000000000000), (-493663554543373 / 1250000000000000)⟩) h0))

private def v11 : ℝ := 8
private def b11 : Bounds := ⟨8, 8⟩
private theorem h11 : Contains b11 v11 := by
  norm_num [Contains, b11, v11]

private def v12 : ℝ := (v11 * v0)
private def b12 : Bounds := ⟨(3159446749077 / 1000000000000), (1579723374539 / 500000000000)⟩
private theorem h12 : Contains b12 v12 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b11 b0 b12) h11 h0

private def v13 : ℝ := (v6 - v12)
private def b13 : Bounds := ⟨(-93858636807 / 31250000000), (-1501738188911 / 500000000000)⟩
private theorem h13 : Contains b13 v13 := by
  simpa only [v13, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b6 ⟨(-1579723374539 / 500000000000), (-3159446749077 / 1000000000000)⟩ b13) h6
      (Exact.Interval.neg (by decide +kernel : CheckNeg b12 ⟨(-1579723374539 / 500000000000), (-3159446749077 / 1000000000000)⟩) h12))

private def v14 : ℝ := 3
private def b14 : Bounds := ⟨3, 3⟩
private theorem h14 : Contains b14 v14 := by
  norm_num [Contains, b14, v14]

private def v15 : ℝ := (v13 + v14)
private def b15 : Bounds := ⟨(-108636807 / 31250000000), (-1738188911 / 500000000000)⟩
private theorem h15 : Contains b15 v15 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b13 b14 b15) h13 h14

private def v16 : ℝ := (-v15)
private def b16 : Bounds := ⟨(1738188911 / 500000000000), (108636807 / 31250000000)⟩
private theorem h16 : Contains b16 v16 := by
  exact Exact.Interval.neg (by decide +kernel : CheckNeg b15 b16) h15

private def v17 : ℝ := 4
private def b17 : Bounds := ⟨4, 4⟩
private theorem h17 : Contains b17 v17 := by
  norm_num [Contains, b17, v17]

private def v18 : ℝ := (v16 / v17)
private def b18 : Bounds := ⟨(173818891 / 200000000000), (108636807 / 125000000000)⟩
private theorem h18 : Contains b18 v18 := by
  simpa only [v18, div_eq_mul_inv] using
    (Exact.Interval.mul (by decide +kernel : CheckMul b16 ⟨(1 / 4), (1 / 4)⟩ b18) h16
      (Exact.Interval.inv (by decide +kernel : CheckInv b17 ⟨(1 / 4), (1 / 4)⟩) h17))

private def v19 : ℝ := 7
private def b19 : Bounds := ⟨7, 7⟩
private theorem h19 : Contains b19 v19 := by
  norm_num [Contains, b19, v19]

private def v20 : ℝ := (v19 * v2)
private def b20 : Bounds := ⟨(710487005193 / 250000000000), (2841948020793 / 1000000000000)⟩
private theorem h20 : Contains b20 v20 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b19 b2 b20) h19 h2

private def v21 : ℝ := (v1 - v20)
private def b21 : Bounds := ⟨(74911158199 / 250000000000), (149822316409 / 500000000000)⟩
private theorem h21 : Contains b21 v21 := by
  simpa only [v21, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b1 ⟨(-2841948020793 / 1000000000000), (-710487005193 / 250000000000)⟩ b21) h1
      (Exact.Interval.neg (by decide +kernel : CheckNeg b20 ⟨(-2841948020793 / 1000000000000), (-710487005193 / 250000000000)⟩) h20))

private def v22 : ℝ := (v1 - v5)
private def b22 : Bounds := ⟨(557752304149 / 250000000000), (1115504608301 / 500000000000)⟩
private theorem h22 : Contains b22 v22 := by
  simpa only [v22, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b1 ⟨(-910583436993 / 1000000000000), (-227645859247 / 250000000000)⟩ b22) h1
      (Exact.Interval.neg (by decide +kernel : CheckNeg b5 ⟨(-910583436993 / 1000000000000), (-227645859247 / 250000000000)⟩) h5))

private def v23 : ℝ := 5
private def b23 : Bounds := ⟨5, 5⟩
private theorem h23 : Contains b23 v23 := by
  norm_num [Contains, b23, v23]

private def v24 : ℝ := (v23 * v2)
private def b24 : Bounds := ⟨(101498143599 / 50000000000), (405992574399 / 200000000000)⟩
private theorem h24 : Contains b24 v24 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b23 b2 b24) h23 h2

private def v25 : ℝ := (v22 - v24)
private def b25 : Bounds := ⟨(201046344601 / 1000000000000), (100523172311 / 500000000000)⟩
private theorem h25 : Contains b25 v25 := by
  simpa only [v25, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b22 ⟨(-405992574399 / 200000000000), (-101498143599 / 50000000000)⟩ b25) h22
      (Exact.Interval.neg (by decide +kernel : CheckNeg b24 ⟨(-405992574399 / 200000000000), (-101498143599 / 50000000000)⟩) h24))

private def v26 : ℝ := (v3 * v1)
private def b26 : Bounds := ⟨(6283185307179 / 1000000000000), (314159265359 / 50000000000)⟩
private theorem h26 : Contains b26 v26 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b3 b1 b26) h3 h1

private def v27 : ℝ := (v3 * v5)
private def b27 : Bounds := ⟨(227645859247 / 125000000000), (910583436993 / 500000000000)⟩
private theorem h27 : Contains b27 v27 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b3 b5 b27) h3 h5

private def v28 : ℝ := (v26 - v27)
private def b28 : Bounds := ⟨(4462018433193 / 1000000000000), (1115504608301 / 250000000000)⟩
private theorem h28 : Contains b28 v28 := by
  simpa only [v28, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b26 ⟨(-910583436993 / 500000000000), (-227645859247 / 125000000000)⟩ b28) h26
      (Exact.Interval.neg (by decide +kernel : CheckNeg b27 ⟨(-910583436993 / 500000000000), (-227645859247 / 125000000000)⟩) h27))

private def v29 : ℝ := 6
private def b29 : Bounds := ⟨6, 6⟩
private theorem h29 : Contains b29 v29 := by
  norm_num [Contains, b29, v29]

private def v30 : ℝ := (v29 * v2)
private def b30 : Bounds := ⟨(304494430797 / 125000000000), (1217977723197 / 500000000000)⟩
private theorem h30 : Contains b30 v30 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b29 b2 b30) h29 h2

private def v31 : ℝ := (v28 - v30)
private def b31 : Bounds := ⟨(2026062986799 / 1000000000000), (506515746707 / 250000000000)⟩
private theorem h31 : Contains b31 v31 := by
  simpa only [v31, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b28 ⟨(-1217977723197 / 500000000000), (-304494430797 / 125000000000)⟩ b31) h28
      (Exact.Interval.neg (by decide +kernel : CheckNeg b30 ⟨(-1217977723197 / 500000000000), (-304494430797 / 125000000000)⟩) h30))

private def v32 : ℝ := (v17 * v2)
private def b32 : Bounds := ⟨(101498143599 / 62500000000), (405992574399 / 250000000000)⟩
private theorem h32 : Contains b32 v32 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b17 b2 b32) h17 h2

private def v33 : ℝ := (v28 - v32)
private def b33 : Bounds := ⟨(2838048135597 / 1000000000000), (141902406781 / 50000000000)⟩
private theorem h33 : Contains b33 v33 := by
  simpa only [v33, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b28 ⟨(-405992574399 / 250000000000), (-101498143599 / 62500000000)⟩ b33) h28
      (Exact.Interval.neg (by decide +kernel : CheckNeg b32 ⟨(-405992574399 / 250000000000), (-101498143599 / 62500000000)⟩) h32))

private def v34 : ℝ := (v1 / v3)
private def b34 : Bounds := ⟨(785398163397 / 500000000000), (314159265359 / 200000000000)⟩
private theorem h34 : Contains b34 v34 := by
  simpa only [v34, div_eq_mul_inv] using
    (Exact.Interval.mul (by decide +kernel : CheckMul b1 ⟨(1 / 2), (1 / 2)⟩ b34) h1
      (Exact.Interval.inv (by decide +kernel : CheckInv b3 ⟨(1 / 2), (1 / 2)⟩) h3))

private def v35 : ℝ := (v31 - v34)
private def b35 : Bounds := ⟨(113816665001 / 250000000000), (227633330017 / 500000000000)⟩
private theorem h35 : Contains b35 v35 := by
  simpa only [v35, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b31 ⟨(-314159265359 / 200000000000), (-785398163397 / 500000000000)⟩ b35) h31
      (Exact.Interval.neg (by decide +kernel : CheckNeg b34 ⟨(-314159265359 / 200000000000), (-785398163397 / 500000000000)⟩) h34))

private def v36 : ℝ := (v33 - v34)
private def b36 : Bounds := ⟨(633625904401 / 500000000000), (633625904413 / 500000000000)⟩
private theorem h36 : Contains b36 v36 := by
  simpa only [v36, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b33 ⟨(-314159265359 / 200000000000), (-785398163397 / 500000000000)⟩ b36) h33
      (Exact.Interval.neg (by decide +kernel : CheckNeg b34 ⟨(-314159265359 / 200000000000), (-785398163397 / 500000000000)⟩) h34))

private def v37 : ℝ := (v1 - v33)
private def b37 : Bounds := ⟨(303544517969 / 1000000000000), (303544517993 / 1000000000000)⟩
private theorem h37 : Contains b37 v37 := by
  simpa only [v37, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b1 ⟨(-141902406781 / 50000000000), (-2838048135597 / 1000000000000)⟩ b37) h1
      (Exact.Interval.neg (by decide +kernel : CheckNeg b33 ⟨(-141902406781 / 50000000000), (-2838048135597 / 1000000000000)⟩) h33))

private def v38 : ℝ := (v1 - v27)
private def b38 : Bounds := ⟨(1320425779603 / 1000000000000), (660212889807 / 500000000000)⟩
private theorem h38 : Contains b38 v38 := by
  simpa only [v38, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b1 ⟨(-910583436993 / 500000000000), (-227645859247 / 125000000000)⟩ b38) h1
      (Exact.Interval.neg (by decide +kernel : CheckNeg b27 ⟨(-910583436993 / 500000000000), (-227645859247 / 125000000000)⟩) h27))

private def v39 : ℝ := (v3 * v2)
private def b39 : Bounds := ⟨(101498143599 / 125000000000), (405992574399 / 500000000000)⟩
private theorem h39 : Contains b39 v39 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b3 b2 b39) h3 h2

private def v40 : ℝ := (v38 - v39)
private def b40 : Bounds := ⟨(101688126161 / 200000000000), (254220315411 / 500000000000)⟩
private theorem h40 : Contains b40 v40 := by
  simpa only [v40, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b38 ⟨(-405992574399 / 500000000000), (-101498143599 / 125000000000)⟩ b40) h38
      (Exact.Interval.neg (by decide +kernel : CheckNeg b39 ⟨(-405992574399 / 500000000000), (-101498143599 / 125000000000)⟩) h39))

private def v41 : ℝ := (v1 - v32)
private def b41 : Bounds := ⟨(1517622355993 / 1000000000000), (758811178003 / 500000000000)⟩
private theorem h41 : Contains b41 v41 := by
  simpa only [v41, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b1 ⟨(-405992574399 / 250000000000), (-101498143599 / 62500000000)⟩ b41) h1
      (Exact.Interval.neg (by decide +kernel : CheckNeg b32 ⟨(-405992574399 / 250000000000), (-101498143599 / 62500000000)⟩) h32))

private def v42 : ℝ := (v32 - v41)
private def b42 : Bounds := ⟨(53173970789 / 500000000000), (106347941603 / 1000000000000)⟩
private theorem h42 : Contains b42 v42 := by
  simpa only [v42, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b32 ⟨(-758811178003 / 500000000000), (-1517622355993 / 1000000000000)⟩ b42) h32
      (Exact.Interval.neg (by decide +kernel : CheckNeg b41 ⟨(-758811178003 / 500000000000), (-1517622355993 / 1000000000000)⟩) h41))

private def v43 : ℝ := (v41 / v17)
private def b43 : Bounds := ⟨(189702794499 / 500000000000), (189702794501 / 500000000000)⟩
private theorem h43 : Contains b43 v43 := by
  simpa only [v43, div_eq_mul_inv] using
    (Exact.Interval.mul (by decide +kernel : CheckMul b41 ⟨(1 / 4), (1 / 4)⟩ b43) h41
      (Exact.Interval.inv (by decide +kernel : CheckInv b17 ⟨(1 / 4), (1 / 4)⟩) h17))

private def v44 : ℝ := (Real.sin v43)
private def b44 : Bounds := ⟨(370368395441 / 1000000000000), (185184197723 / 500000000000)⟩
private theorem h44 : Contains b44 v44 := by
  exact Exact.Interval.ScalarTrigInterval.sin_contains (379405589 / 1000000000) (1 / 500000000000)
    (370368395443160279 / 1000000000000000000) (9259209886079007 / 25000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h43

private def v45 : ℝ := (v44 ^ 2)
private def b45 : Bounds := ⟨(137172748341 / 1000000000000), (68586374173 / 500000000000)⟩
private theorem h45 : Contains b45 v45 := by
  simpa only [v45, pow_two] using
    (Exact.Interval.mul (by decide +kernel : CheckMul b44 b44 b45) h44 h44)

private def v46 : ℝ := (v6 - v45)
private def b46 : Bounds := ⟨(4699405727 / 250000000000), (9398811457 / 500000000000)⟩
private theorem h46 : Contains b46 v46 := by
  simpa only [v46, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b6 ⟨(-68586374173 / 500000000000), (-137172748341 / 1000000000000)⟩ b46) h6
      (Exact.Interval.neg (by decide +kernel : CheckNeg b45 ⟨(-68586374173 / 500000000000), (-137172748341 / 1000000000000)⟩) h45))

private def v47 : ℝ := (Real.sqrt v46)
private def b47 : Bounds := ⟨(137104423371 / 1000000000000), (68552211697 / 500000000000)⟩
private theorem h47 : Contains b47 v47 := by
  exact Exact.Interval.sqrt (by decide +kernel : CheckSqrt b46 b47) h46

private def v48 : ℝ := (v41 / v3)
private def b48 : Bounds := ⟨(189702794499 / 250000000000), (758811178003 / 1000000000000)⟩
private theorem h48 : Contains b48 v48 := by
  simpa only [v48, div_eq_mul_inv] using
    (Exact.Interval.mul (by decide +kernel : CheckMul b41 ⟨(1 / 2), (1 / 2)⟩ b48) h41
      (Exact.Interval.inv (by decide +kernel : CheckInv b3 ⟨(1 / 2), (1 / 2)⟩) h3))

private def v49 : ℝ := (Real.cos v48)
private def b49 : Bounds := ⟨(72565450331 / 100000000000), (362827251659 / 500000000000)⟩
private theorem h49 : Contains b49 v49 := by
  exact Exact.Interval.ScalarTrigInterval.cos_contains (1517622355999 / 2000000000000) (7 / 2000000000000)
    (181413625828515433 / 250000000000000000) (725654503314061733 / 1000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h48

private def v50 : ℝ := (v3 * v47)
private def b50 : Bounds := ⟨(137104423371 / 500000000000), (68552211697 / 250000000000)⟩
private theorem h50 : Contains b50 v50 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b3 b47 b50) h3 h47

private def v51 : ℝ := (Real.cos v43)
private def b51 : Bounds := ⟨(232221237677 / 250000000000), (928884950713 / 1000000000000)⟩
private theorem h51 : Contains b51 v51 := by
  exact Exact.Interval.ScalarTrigInterval.cos_contains (379405589 / 1000000000) (1 / 500000000000)
    (185776990142144229 / 200000000000000000) (464442475355360573 / 500000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h43

private def v52 : ℝ := (v50 * v51)
private def b52 : Bounds := ⟨(254708471089 / 1000000000000), (127354235567 / 500000000000)⟩
private theorem h52 : Contains b52 v52 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b50 b51 b52) h50 h51

private def v53 : ℝ := (v49 - v52)
private def b53 : Bounds := ⟨(29434127011 / 62500000000), (470946032229 / 1000000000000)⟩
private theorem h53 : Contains b53 v53 := by
  simpa only [v53, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b49 ⟨(-127354235567 / 500000000000), (-254708471089 / 1000000000000)⟩ b53) h49
      (Exact.Interval.neg (by decide +kernel : CheckNeg b52 ⟨(-127354235567 / 500000000000), (-254708471089 / 1000000000000)⟩) h52))

private def v54 : ℝ := (v3 * v53)
private def b54 : Bounds := ⟨(29434127011 / 31250000000), (470946032229 / 500000000000)⟩
private theorem h54 : Contains b54 v54 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b3 b53 b54) h3 h53

private def v55 : ℝ := (v31 / v3)
private def b55 : Bounds := ⟨(1013031493399 / 1000000000000), (506515746707 / 500000000000)⟩
private theorem h55 : Contains b55 v55 := by
  simpa only [v55, div_eq_mul_inv] using
    (Exact.Interval.mul (by decide +kernel : CheckMul b31 ⟨(1 / 2), (1 / 2)⟩ b55) h31
      (Exact.Interval.inv (by decide +kernel : CheckInv b3 ⟨(1 / 2), (1 / 2)⟩) h3))

private def v56 : ℝ := (Real.sin v55)
private def b56 : Bounds := ⟨(848440283241 / 1000000000000), (848440283257 / 1000000000000)⟩
private theorem h56 : Contains b56 v56 := by
  exact Exact.Interval.ScalarTrigInterval.sin_contains (2026062986813 / 2000000000000) (3 / 400000000000)
    (848440283249358297 / 1000000000000000000) (424220141624679149 / 500000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h55

private def v57 : ℝ := (v54 * v56)
private def b57 : Bounds := ⟨(799139169861 / 1000000000000), (799139169967 / 1000000000000)⟩
private theorem h57 : Contains b57 v57 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b54 b56 b57) h54 h56

private def v58 : ℝ := (v57 - v4)
private def b58 : Bounds := ⟨(9277482591 / 1000000000000), (4638741349 / 500000000000)⟩
private theorem h58 : Contains b58 v58 := by
  simpa only [v58, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b57 ⟨(-78986168727 / 100000000000), (-789861687269 / 1000000000000)⟩ b58) h57
      (Exact.Interval.neg (by decide +kernel : CheckNeg b4 ⟨(-78986168727 / 100000000000), (-789861687269 / 1000000000000)⟩) h4))

private def v59 : ℝ := (v33 / v3)
private def b59 : Bounds := ⟨(709512033899 / 500000000000), (141902406781 / 100000000000)⟩
private theorem h59 : Contains b59 v59 := by
  simpa only [v59, div_eq_mul_inv] using
    (Exact.Interval.mul (by decide +kernel : CheckMul b33 ⟨(1 / 2), (1 / 2)⟩ b59) h33
      (Exact.Interval.inv (by decide +kernel : CheckInv b3 ⟨(1 / 2), (1 / 2)⟩) h3))

private def v60 : ℝ := (Real.sin v59)
private def b60 : Bounds := ⟨(494252341089 / 500000000000), (988504682191 / 1000000000000)⟩
private theorem h60 : Contains b60 v60 := by
  exact Exact.Interval.ScalarTrigInterval.sin_contains (354756016951 / 250000000000) (3 / 500000000000)
    (494252341092368337 / 500000000000000000) (39540187287389467 / 40000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h59

private def v61 : ℝ := (v54 * v60)
private def b61 : Bounds := ⟨(465532357859 / 500000000000), (232766178959 / 250000000000)⟩
private theorem h61 : Contains b61 v61 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b54 b60 b61) h54 h60

private def v62 : ℝ := (v61 - v4)
private def b62 : Bounds := ⟨(4412594639 / 31250000000), (141203028567 / 1000000000000)⟩
private theorem h62 : Contains b62 v62 := by
  simpa only [v62, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b61 ⟨(-78986168727 / 100000000000), (-789861687269 / 1000000000000)⟩ b62) h61
      (Exact.Interval.neg (by decide +kernel : CheckNeg b4 ⟨(-78986168727 / 100000000000), (-789861687269 / 1000000000000)⟩) h4))

private def v63 : ℝ := 1
private def b63 : Bounds := ⟨1, 1⟩
private theorem h63 : Contains b63 v63 := by
  norm_num [Contains, b63, v63]

private def v64 : ℝ := (v63 * v2)
private def b64 : Bounds := ⟨(101498143599 / 250000000000), (405992574399 / 1000000000000)⟩
private theorem h64 : Contains b64 v64 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b63 b2 b64) h63 h2

private def v65 : ℝ := (v1 - v64)
private def b65 : Bounds := ⟨(273560007919 / 100000000000), (1367800039597 / 500000000000)⟩
private theorem h65 : Contains b65 v65 := by
  simpa only [v65, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b1 ⟨(-405992574399 / 1000000000000), (-101498143599 / 250000000000)⟩ b65) h1
      (Exact.Interval.neg (by decide +kernel : CheckNeg b64 ⟨(-405992574399 / 1000000000000), (-101498143599 / 250000000000)⟩) h64))

private def v66 : ℝ := (v65 / v11)
private def b66 : Bounds := ⟨(170975004949 / 500000000000), (3419500099 / 10000000000)⟩
private theorem h66 : Contains b66 v66 := by
  simpa only [v66, div_eq_mul_inv] using
    (Exact.Interval.mul (by decide +kernel : CheckMul b65 ⟨(1 / 8), (1 / 8)⟩ b66) h65
      (Exact.Interval.inv (by decide +kernel : CheckInv b11 ⟨(1 / 8), (1 / 8)⟩) h11))

private def v67 : ℝ := (v2 - v66)
private def b67 : Bounds := ⟨(4002660281 / 62500000000), (64042564501 / 1000000000000)⟩
private theorem h67 : Contains b67 v67 := by
  simpa only [v67, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b2 ⟨(-3419500099 / 10000000000), (-170975004949 / 500000000000)⟩ b67) h2
      (Exact.Interval.neg (by decide +kernel : CheckNeg b66 ⟨(-3419500099 / 10000000000), (-170975004949 / 500000000000)⟩) h66))

private def v68 : ℝ := (Real.sin v66)
private def b68 : Bounds := ⟨(10478901183 / 31250000000), (335324837859 / 1000000000000)⟩
private theorem h68 : Contains b68 v68 := by
  exact Exact.Interval.ScalarTrigInterval.sin_contains (341950009899 / 1000000000000) (1 / 1000000000000)
    (335324837857267233 / 1000000000000000000) (167662418928633617 / 500000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h66

private def v69 : ℝ := (Real.cos v66)
private def b69 : Bounds := ⟨(471051285189 / 500000000000), (942102570381 / 1000000000000)⟩
private theorem h69 : Contains b69 v69 := by
  exact Exact.Interval.ScalarTrigInterval.cos_contains (341950009899 / 1000000000000) (1 / 1000000000000)
    (94210257037967869 / 100000000000000000) (942102570379678691 / 1000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h66

private def v70 : ℝ := (v68 ^ 2)
private def b70 : Bounds := ⟨(112442746883 / 1000000000000), (56221373443 / 500000000000)⟩
private theorem h70 : Contains b70 v70 := by
  simpa only [v70, pow_two] using
    (Exact.Interval.mul (by decide +kernel : CheckMul b68 b68 b70) h68 h68)

private def v71 : ℝ := (v6 - v70)
private def b71 : Bounds := ⟨(2720476523 / 62500000000), (10881906093 / 250000000000)⟩
private theorem h71 : Contains b71 v71 := by
  simpa only [v71, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b6 ⟨(-56221373443 / 500000000000), (-112442746883 / 1000000000000)⟩ b71) h6
      (Exact.Interval.neg (by decide +kernel : CheckNeg b70 ⟨(-56221373443 / 500000000000), (-112442746883 / 1000000000000)⟩) h70))

private def v72 : ℝ := (Real.sqrt v71)
private def b72 : Bounds := ⟨(208632749989 / 1000000000000), (208632749999 / 1000000000000)⟩
private theorem h72 : Contains b72 v72 := by
  exact Exact.Interval.sqrt (by decide +kernel : CheckSqrt b71 b72) h71

private def v73 : ℝ := (v3 * v70)
private def b73 : Bounds := ⟨(112442746883 / 500000000000), (56221373443 / 250000000000)⟩
private theorem h73 : Contains b73 v73 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b3 b70 b73) h3 h70

private def v74 : ℝ := (v69 * v72)
private def b74 : Bounds := ⟨(196553450029 / 1000000000000), (4913836251 / 25000000000)⟩
private theorem h74 : Contains b74 v74 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b69 b72 b74) h69 h72

private def v75 : ℝ := (v73 + v74)
private def b75 : Bounds := ⟨(84287788759 / 200000000000), (105359735953 / 250000000000)⟩
private theorem h75 : Contains b75 v75 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b73 b74 b75) h73 h74

private def v76 : ℝ := (v70 * v69)
private def b76 : Bounds := ⟨(52966300429 / 500000000000), (105932600863 / 1000000000000)⟩
private theorem h76 : Contains b76 v76 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b70 b69 b76) h70 h69

private def v77 : ℝ := (v76 / v72)
private def b77 : Bounds := ⟨(50774675049 / 100000000000), (25387337527 / 50000000000)⟩
private theorem h77 : Contains b77 v77 := by
  simpa only [v77, div_eq_mul_inv] using
    (Exact.Interval.mul (by decide +kernel : CheckMul b76 ⟨(1198277835101 / 250000000000), (958622268127 / 200000000000)⟩ b77) h76
      (Exact.Interval.inv (by decide +kernel : CheckInv b72 ⟨(1198277835101 / 250000000000), (958622268127 / 200000000000)⟩) h72))

private def v78 : ℝ := (v75 - v77)
private def b78 : Bounds := ⟨(-17261561349 / 200000000000), (-43153903339 / 500000000000)⟩
private theorem h78 : Contains b78 v78 := by
  simpa only [v78, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b75 ⟨(-25387337527 / 50000000000), (-50774675049 / 100000000000)⟩ b78) h75
      (Exact.Interval.neg (by decide +kernel : CheckNeg b77 ⟨(-25387337527 / 50000000000), (-50774675049 / 100000000000)⟩) h77))

private def v79 : ℝ := (-v78)
private def b79 : Bounds := ⟨(43153903339 / 500000000000), (17261561349 / 200000000000)⟩
private theorem h79 : Contains b79 v79 := by
  exact Exact.Interval.neg (by decide +kernel : CheckNeg b78 b79) h78

private def v80 : ℝ := (v68 * v69)
private def b80 : Bounds := ⟨(63182078331 / 200000000000), (15795519583 / 50000000000)⟩
private theorem h80 : Contains b80 v80 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b68 b69 b80) h68 h69

private def v81 : ℝ := (v66 - v80)
private def b81 : Bounds := ⟨(13019809119 / 500000000000), (5207923649 / 200000000000)⟩
private theorem h81 : Contains b81 v81 := by
  simpa only [v81, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b66 ⟨(-15795519583 / 50000000000), (-63182078331 / 200000000000)⟩ b81) h66
      (Exact.Interval.neg (by decide +kernel : CheckNeg b80 ⟨(-15795519583 / 50000000000), (-63182078331 / 200000000000)⟩) h80))

private def v82 : ℝ := (v68 * v72)
private def b82 : Bounds := ⟨(69959743061 / 1000000000000), (34979871533 / 500000000000)⟩
private theorem h82 : Contains b82 v82 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b68 b72 b82) h68 h72

private def v83 : ℝ := (v81 + v82)
private def b83 : Bounds := ⟨(95999361299 / 1000000000000), (95999361311 / 1000000000000)⟩
private theorem h83 : Contains b83 v83 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b81 b82 b83) h81 h82

private def v84 : ℝ := (v11 * v6)
private def b84 : Bounds := ⟨(77985185627 / 62500000000), (31194074251 / 25000000000)⟩
private theorem h84 : Contains b84 v84 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b11 b6 b84) h11 h6

private def v85 : ℝ := (v26 / v11)
private def b85 : Bounds := ⟨(785398163397 / 1000000000000), (392699081699 / 500000000000)⟩
private theorem h85 : Contains b85 v85 := by
  simpa only [v85, div_eq_mul_inv] using
    (Exact.Interval.mul (by decide +kernel : CheckMul b26 ⟨(1 / 8), (1 / 8)⟩ b85) h26
      (Exact.Interval.inv (by decide +kernel : CheckInv b11 ⟨(1 / 8), (1 / 8)⟩) h11))

private def v86 : ℝ := (Real.sin v85)
private def b86 : Bounds := ⟨(353553390593 / 500000000000), (176776695297 / 250000000000)⟩
private theorem h86 : Contains b86 v86 := by
  exact Exact.Interval.ScalarTrigInterval.sin_contains (314159265359 / 400000000000) (1 / 2000000000000)
    (28284271247463363 / 40000000000000000) (176776695296646019 / 250000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h85

private def v87 : ℝ := (v84 * v86)
private def b87 : Bounds := ⟨(441150828711 / 500000000000), (882301657431 / 1000000000000)⟩
private theorem h87 : Contains b87 v87 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b84 b86 b87) h84 h86

private def v88 : ℝ := (28557 / 12500)
private def b88 : Bounds := ⟨(28557 / 12500), (28557 / 12500)⟩
private theorem h88 : Contains b88 v88 := by
  norm_num [Contains, b88, v88]

private def v89 : ℝ := (v88 * v6)
private def b89 : Bounds := ⟨(44540458919 / 125000000000), (71264734271 / 200000000000)⟩
private theorem h89 : Contains b89 v89 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b88 b6 b89) h88 h6

private def v90 : ℝ := (v19 * v6)
private def b90 : Bounds := ⟨(545896299389 / 500000000000), (218358519757 / 200000000000)⟩
private theorem h90 : Contains b90 v90 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b19 b6 b90) h19 h6

private def v91 : ℝ := (v63 - v6)
private def b91 : Bounds := ⟨(168805925749 / 200000000000), (422014814373 / 500000000000)⟩
private theorem h91 : Contains b91 v91 := by
  simpa only [v91, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b63 ⟨(-31194074251 / 200000000000), (-77985185627 / 500000000000)⟩ b91) h63
      (Exact.Interval.neg (by decide +kernel : CheckNeg b6 ⟨(-31194074251 / 200000000000), (-77985185627 / 500000000000)⟩) h6))

private def v92 : ℝ := (Real.sqrt v91)
private def b92 : Bounds := ⟨(114838856443 / 125000000000), (183742170309 / 200000000000)⟩
private theorem h92 : Contains b92 v92 := by
  exact Exact.Interval.sqrt (by decide +kernel : CheckSqrt b91 b92) h91

private def v93 : ℝ := (v0 * v92)
private def b93 : Bounds := ⟨(45353406457 / 125000000000), (181413625829 / 500000000000)⟩
private theorem h93 : Contains b93 v93 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b0 b92 b93) h0 h92

private def v94 : ℝ := (v2 - v93)
private def b94 : Bounds := ⟨(21582661369 / 500000000000), (43165322743 / 1000000000000)⟩
private theorem h94 : Contains b94 v94 := by
  simpa only [v94, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b2 ⟨(-181413625829 / 500000000000), (-45353406457 / 125000000000)⟩ b94) h2
      (Exact.Interval.neg (by decide +kernel : CheckNeg b93 ⟨(-181413625829 / 500000000000), (-45353406457 / 125000000000)⟩) h93))

private def v95 : ℝ := (v63 * v94)
private def b95 : Bounds := ⟨(21582661369 / 500000000000), (43165322743 / 1000000000000)⟩
private theorem h95 : Contains b95 v95 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b63 b94 b95) h63 h94

private def v96 : ℝ := (v87 + v89)
private def b96 : Bounds := ⟨(619312664387 / 500000000000), (619312664393 / 500000000000)⟩
private theorem h96 : Contains b96 v96 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b87 b89 b96) h87 h89

private def v97 : ℝ := (v96 + v90)
private def b97 : Bounds := ⟨(18206390059 / 7812500000), (2330417927571 / 1000000000000)⟩
private theorem h97 : Contains b97 v97 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b96 b90 b97) h96 h90

private def v98 : ℝ := (v97 + v95)
private def b98 : Bounds := ⟨(237358325029 / 100000000000), (1186791625157 / 500000000000)⟩
private theorem h98 : Contains b98 v98 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b97 b95 b98) h97 h95

private def v99 : ℝ := (v11 * v83)
private def b99 : Bounds := ⟨(95999361299 / 125000000000), (95999361311 / 125000000000)⟩
private theorem h99 : Contains b99 v99 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b11 b83 b99) h11 h83

private def v100 : ℝ := (v98 + v99)
private def b100 : Bounds := ⟨(1570789070341 / 500000000000), (1570789070401 / 500000000000)⟩
private theorem h100 : Contains b100 v100 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b98 b99 b100) h98 h99

private def v101 : ℝ := (v1 - v100)
private def b101 : Bounds := ⟨(14512787 / 1000000000000), (3628227 / 250000000000)⟩
private theorem h101 : Contains b101 v101 := by
  simpa only [v101, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b1 ⟨(-1570789070401 / 500000000000), (-1570789070341 / 500000000000)⟩ b101) h1
      (Exact.Interval.neg (by decide +kernel : CheckNeg b100 ⟨(-1570789070401 / 500000000000), (-1570789070341 / 500000000000)⟩) h100))

private def v102 : ℝ := (13 / 40)
private def b102 : Bounds := ⟨(13 / 40), (13 / 40)⟩
private theorem h102 : Contains b102 v102 := by
  norm_num [Contains, b102, v102]

private def v103 : ℝ := (Real.sin v102)
private def b103 : Bounds := ⟨(319308785857 / 1000000000000), (159654392929 / 500000000000)⟩
private theorem h103 : Contains b103 v103 := by
  exact Exact.Interval.ScalarTrigInterval.sin_contains (13 / 40) 0
    (319308785857000943 / 1000000000000000000) (19956799116062559 / 62500000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h102

private def v104 : ℝ := (Real.cos v102)
private def b104 : Bounds := ⟨(473825363207 / 500000000000), (189530145283 / 200000000000)⟩
private theorem h104 : Contains b104 v104 := by
  exact Exact.Interval.ScalarTrigInterval.cos_contains (13 / 40) 0
    (23691268160370393 / 25000000000000000) (947650726414815721 / 1000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h102

private def v105 : ℝ := (v103 ^ 2)
private def b105 : Bounds := ⟨(4078324029 / 40000000000), (101958100727 / 1000000000000)⟩
private theorem h105 : Contains b105 v105 := by
  simpa only [v105, pow_two] using
    (Exact.Interval.mul (by decide +kernel : CheckMul b103 b103 b105) h103 h103)

private def v106 : ℝ := (v6 - v105)
private def b106 : Bounds := ⟨(54012270527 / 1000000000000), (5401227053 / 100000000000)⟩
private theorem h106 : Contains b106 v106 := by
  simpa only [v106, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b6 ⟨(-101958100727 / 1000000000000), (-4078324029 / 40000000000)⟩ b106) h6
      (Exact.Interval.neg (by decide +kernel : CheckNeg b105 ⟨(-101958100727 / 1000000000000), (-4078324029 / 40000000000)⟩) h105))

private def v107 : ℝ := (Real.sqrt v106)
private def b107 : Bounds := ⟨(232405401243 / 1000000000000), (185924321 / 800000000)⟩
private theorem h107 : Contains b107 v107 := by
  exact Exact.Interval.sqrt (by decide +kernel : CheckSqrt b106 b107) h106

private def v108 : ℝ := (v3 * v105)
private def b108 : Bounds := ⟨(4078324029 / 20000000000), (101958100727 / 500000000000)⟩
private theorem h108 : Contains b108 v108 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b3 b105 b108) h3 h105

private def v109 : ℝ := (v104 * v107)
private def b109 : Bounds := ⟨(22023914731 / 100000000000), (110119573659 / 500000000000)⟩
private theorem h109 : Contains b109 v109 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b104 b107 b109) h104 h107

private def v110 : ℝ := (v108 + v109)
private def b110 : Bounds := ⟨(10603883719 / 25000000000), (106038837193 / 250000000000)⟩
private theorem h110 : Contains b110 v110 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b108 b109 b110) h108 h109

private def v111 : ℝ := (v105 * v104)
private def b111 : Bounds := ⟨(19324133643 / 200000000000), (48310334109 / 500000000000)⟩
private theorem h111 : Contains b111 v111 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b105 b104 b111) h105 h104

private def v112 : ℝ := (v111 / v107)
private def b112 : Bounds := ⟨(415741922069 / 1000000000000), (83148384419 / 200000000000)⟩
private theorem h112 : Contains b112 v112 := by
  simpa only [v112, div_eq_mul_inv] using
    (Exact.Interval.mul (by decide +kernel : CheckMul b111 ⟨(1075706496731 / 250000000000), (2151412993527 / 500000000000)⟩ b112) h111
      (Exact.Interval.inv (by decide +kernel : CheckInv b107 ⟨(1075706496731 / 250000000000), (2151412993527 / 500000000000)⟩) h107))

private def v113 : ℝ := (v110 - v112)
private def b113 : Bounds := ⟨(1682685333 / 200000000000), (8413426703 / 1000000000000)⟩
private theorem h113 : Contains b113 v113 := by
  simpa only [v113, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b110 ⟨(-83148384419 / 200000000000), (-415741922069 / 1000000000000)⟩ b113) h110
      (Exact.Interval.neg (by decide +kernel : CheckNeg b112 ⟨(-83148384419 / 200000000000), (-415741922069 / 1000000000000)⟩) h112))

private def v114 : ℝ := (v103 * v104)
private def b114 : Bounds := ⟨(302593202867 / 1000000000000), (30259320287 / 100000000000)⟩
private theorem h114 : Contains b114 v114 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b103 b104 b114) h103 h104

private def v115 : ℝ := (v102 - v114)
private def b115 : Bounds := ⟨(2240679713 / 100000000000), (22406797133 / 1000000000000)⟩
private theorem h115 : Contains b115 v115 := by
  simpa only [v115, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b102 ⟨(-30259320287 / 100000000000), (-302593202867 / 1000000000000)⟩ b115) h102
      (Exact.Interval.neg (by decide +kernel : CheckNeg b114 ⟨(-30259320287 / 100000000000), (-302593202867 / 1000000000000)⟩) h114))

private def v116 : ℝ := (v103 * v107)
private def b116 : Bounds := ⟨(74209086497 / 1000000000000), (148418173 / 2000000000)⟩
private theorem h116 : Contains b116 v116 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b103 b107 b116) h103 h107

private def v117 : ℝ := (v115 + v116)
private def b117 : Bounds := ⟨(96615883627 / 1000000000000), (96615883633 / 1000000000000)⟩
private theorem h117 : Contains b117 v117 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b115 b116 b117) h115 h116

private def v118 : ℝ := (v2 - v102)
private def b118 : Bounds := ⟨(20248143599 / 250000000000), (80992574399 / 1000000000000)⟩
private theorem h118 : Contains b118 v118 := by
  simpa only [v118, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b2 ⟨(-13 / 40), (-13 / 40)⟩ b118) h2
      (Exact.Interval.neg (by decide +kernel : CheckNeg b102 ⟨(-13 / 40), (-13 / 40)⟩) h102))

private def v119 : ℝ := (1 / 10)
private def b119 : Bounds := ⟨(1 / 10), (1 / 10)⟩
private theorem h119 : Contains b119 v119 := by
  norm_num [Contains, b119, v119]

private def v120 : ℝ := (v119 - v117)
private def b120 : Bounds := ⟨(3384116367 / 1000000000000), (3384116373 / 1000000000000)⟩
private theorem h120 : Contains b120 v120 := by
  simpa only [v120, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b119 ⟨(-96615883633 / 1000000000000), (-96615883627 / 1000000000000)⟩ b120) h119
      (Exact.Interval.neg (by decide +kernel : CheckNeg b117 ⟨(-96615883633 / 1000000000000), (-96615883627 / 1000000000000)⟩) h117))

private def v121 : ℝ := (v113 * v118)
private def b121 : Bounds := ⟨(136285017 / 200000000000), (681425089 / 1000000000000)⟩
private theorem h121 : Contains b121 v121 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b113 b118 b121) h113 h118

private def v122 : ℝ := (v120 - v121)
private def b122 : Bounds := ⟨(1351345639 / 500000000000), (337836411 / 125000000000)⟩
private theorem h122 : Contains b122 v122 := by
  simpa only [v122, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b120 ⟨(-681425089 / 1000000000000), (-136285017 / 200000000000)⟩ b122) h120
      (Exact.Interval.neg (by decide +kernel : CheckNeg b121 ⟨(-681425089 / 1000000000000), (-136285017 / 200000000000)⟩) h121))

private def v123 : ℝ := (v26 / v19)
private def b123 : Bounds := ⟨(28049934407 / 31250000000), (112199737629 / 125000000000)⟩
private theorem h123 : Contains b123 v123 := by
  simpa only [v123, div_eq_mul_inv] using
    (Exact.Interval.mul (by decide +kernel : CheckMul b26 ⟨(142857142857 / 1000000000000), (71428571429 / 500000000000)⟩ b123) h26
      (Exact.Interval.inv (by decide +kernel : CheckInv b19 ⟨(142857142857 / 1000000000000), (71428571429 / 500000000000)⟩) h19))

private def v124 : ℝ := (Real.sin v123)
private def b124 : Bounds := ⟨(156366296493 / 200000000000), (390915741237 / 500000000000)⟩
private theorem h124 : Contains b124 v124 := by
  exact Exact.Interval.ScalarTrigInterval.sin_contains (224399475257 / 250000000000) (1 / 250000000000)
    (9772893530868647 / 12500000000000000) (781831482469491761 / 1000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h123

private def v125 : ℝ := (v90 * v124)
private def b125 : Bounds := ⟨(426798913023 / 500000000000), (853597826063 / 1000000000000)⟩
private theorem h125 : Contains b125 v125 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b90 b124 b125) h90 h124

private def v126 : ℝ := (28557 / 6250)
private def b126 : Bounds := ⟨(28557 / 6250), (28557 / 6250)⟩
private theorem h126 : Contains b126 v126 := by
  norm_num [Contains, b126, v126]

private def v127 : ℝ := (v126 * v6)
private def b127 : Bounds := ⟨(44540458919 / 62500000000), (712647342709 / 1000000000000)⟩
private theorem h127 : Contains b127 v127 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b126 b6 b127) h126 h6

private def v128 : ℝ := (v23 * v6)
private def b128 : Bounds := ⟨(77985185627 / 100000000000), (31194074251 / 40000000000)⟩
private theorem h128 : Contains b128 v128 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b23 b6 b128) h23 h6

private def v129 : ℝ := (v3 * v94)
private def b129 : Bounds := ⟨(21582661369 / 250000000000), (43165322743 / 500000000000)⟩
private theorem h129 : Contains b129 v129 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b3 b94 b129) h3 h94

private def v130 : ℝ := (v125 + v127)
private def b130 : Bounds := ⟨(250599227 / 160000000), (391561292193 / 250000000000)⟩
private theorem h130 : Contains b130 v130 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b125 b127 b130) h125 h127

private def v131 : ℝ := (v130 + v128)
private def b131 : Bounds := ⟨(117304851251 / 50000000000), (2346097025047 / 1000000000000)⟩
private theorem h131 : Contains b131 v131 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b130 b128 b131) h130 h128

private def v132 : ℝ := (v131 + v129)
private def b132 : Bounds := ⟨(76013364703 / 31250000000), (2432427670533 / 1000000000000)⟩
private theorem h132 : Contains b132 v132 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b131 b129 b132) h131 h129

private def v133 : ℝ := (7 / 10)
private def b133 : Bounds := ⟨(7 / 10), (7 / 10)⟩
private theorem h133 : Contains b133 v133 := by
  norm_num [Contains, b133, v133]

private def v134 : ℝ := (v132 + v133)
private def b134 : Bounds := ⟨(97888364703 / 31250000000), (3132427670533 / 1000000000000)⟩
private theorem h134 : Contains b134 v134 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b132 b133 b134) h132 h133

private def v135 : ℝ := (v1 - v134)
private def b135 : Bounds := ⟨(572811441 / 62500000000), (4582491547 / 500000000000)⟩
private theorem h135 : Contains b135 v135 := by
  simpa only [v135, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b1 ⟨(-3132427670533 / 1000000000000), (-97888364703 / 31250000000)⟩ b135) h1
      (Exact.Interval.neg (by decide +kernel : CheckNeg b134 ⟨(-3132427670533 / 1000000000000), (-97888364703 / 31250000000)⟩) h134))

private def v136 : ℝ := (v29 * v6)
private def b136 : Bounds := ⟨(233955556881 / 250000000000), (93582222753 / 100000000000)⟩
private theorem h136 : Contains b136 v136 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b29 b6 b136) h29 h6

private def v137 : ℝ := (v26 / v29)
private def b137 : Bounds := ⟨(130899693899 / 125000000000), (1047197551199 / 1000000000000)⟩
private theorem h137 : Contains b137 v137 := by
  simpa only [v137, div_eq_mul_inv] using
    (Exact.Interval.mul (by decide +kernel : CheckMul b26 ⟨(83333333333 / 500000000000), (166666666667 / 1000000000000)⟩ b137) h26
      (Exact.Interval.inv (by decide +kernel : CheckInv b29 ⟨(83333333333 / 500000000000), (166666666667 / 1000000000000)⟩) h29))

private def v138 : ℝ := (Real.sin v137)
private def b138 : Bounds := ⟨(43301270189 / 50000000000), (216506350947 / 250000000000)⟩
private theorem h138 : Contains b138 v138 := by
  exact Exact.Interval.ScalarTrigInterval.sin_contains (2094395102391 / 2000000000000) (7 / 2000000000000)
    (866025403783889773 / 1000000000000000000) (433012701891944887 / 500000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h137

private def v139 : ℝ := (v136 * v138)
private def b139 : Bounds := ⟨(810445822457 / 1000000000000), (810445822471 / 1000000000000)⟩
private theorem h139 : Contains b139 v139 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b136 b138 b139) h136 h138

private def v140 : ℝ := (85671 / 12500)
private def b140 : Bounds := ⟨(85671 / 12500), (85671 / 12500)⟩
private theorem h140 : Contains b140 v140 := by
  norm_num [Contains, b140, v140]

private def v141 : ℝ := (v140 * v6)
private def b141 : Bounds := ⟨(133621376757 / 125000000000), (1068971014063 / 1000000000000)⟩
private theorem h141 : Contains b141 v141 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b140 b6 b141) h140 h6

private def v142 : ℝ := (v14 * v6)
private def b142 : Bounds := ⟨(233955556881 / 500000000000), (93582222753 / 200000000000)⟩
private theorem h142 : Contains b142 v142 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b14 b6 b142) h14 h6

private def v143 : ℝ := (v14 * v94)
private def b143 : Bounds := ⟨(64747984107 / 500000000000), (129495968229 / 1000000000000)⟩
private theorem h143 : Contains b143 v143 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b14 b94 b143) h14 h94

private def v144 : ℝ := (v139 + v141)
private def b144 : Bounds := ⟨(1879416836513 / 1000000000000), (939708418267 / 500000000000)⟩
private theorem h144 : Contains b144 v144 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b139 b141 b144) h139 h141

private def v145 : ℝ := (v144 + v142)
private def b145 : Bounds := ⟨(93893118011 / 40000000000), (2347327950299 / 1000000000000)⟩
private theorem h145 : Contains b145 v145 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b144 b142 b145) h144 h142

private def v146 : ℝ := (v145 + v143)
private def b146 : Bounds := ⟨(2476823918489 / 1000000000000), (38700373727 / 15625000000)⟩
private theorem h146 : Contains b146 v146 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b145 b143 b146) h145 h143

private def v147 : ℝ := (3 / 5)
private def b147 : Bounds := ⟨(3 / 5), (3 / 5)⟩
private theorem h147 : Contains b147 v147 := by
  norm_num [Contains, b147, v147]

private def v148 : ℝ := (v146 + v147)
private def b148 : Bounds := ⟨(3076823918489 / 1000000000000), (48075373727 / 15625000000)⟩
private theorem h148 : Contains b148 v148 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b146 b147 b148) h146 h147

private def v149 : ℝ := (v1 - v148)
private def b149 : Bounds := ⟨(64768735061 / 1000000000000), (64768735101 / 1000000000000)⟩
private theorem h149 : Contains b149 v149 := by
  simpa only [v149, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b1 ⟨(-48075373727 / 15625000000), (-3076823918489 / 1000000000000)⟩ b149) h1
      (Exact.Interval.neg (by decide +kernel : CheckNeg b148 ⟨(-48075373727 / 15625000000), (-3076823918489 / 1000000000000)⟩) h148))

private def v150 : ℝ := (v26 / v23)
private def b150 : Bounds := ⟨(251327412287 / 200000000000), (314159265359 / 250000000000)⟩
private theorem h150 : Contains b150 v150 := by
  simpa only [v150, div_eq_mul_inv] using
    (Exact.Interval.mul (by decide +kernel : CheckMul b26 ⟨(1 / 5), (1 / 5)⟩ b150) h26
      (Exact.Interval.inv (by decide +kernel : CheckInv b23 ⟨(1 / 5), (1 / 5)⟩) h23))

private def v151 : ℝ := (Real.sin v150)
private def b151 : Bounds := ⟨(475528258147 / 500000000000), (118882064537 / 125000000000)⟩
private theorem h151 : Contains b151 v151 := by
  exact Exact.Interval.ScalarTrigInterval.sin_contains (2513274122871 / 2000000000000) (1 / 2000000000000)
    (47552825814751231 / 50000000000000000) (951056516295024621 / 1000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    h150

private def v152 : ℝ := (v128 * v151)
private def b152 : Bounds := ⟨(741683189649 / 1000000000000), (92710398707 / 125000000000)⟩
private theorem h152 : Contains b152 v152 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b128 b151 b152) h128 h151

private def v153 : ℝ := (28557 / 3125)
private def b153 : Bounds := ⟨(28557 / 3125), (28557 / 3125)⟩
private theorem h153 : Contains b153 v153 := by
  norm_num [Contains, b153, v153]

private def v154 : ℝ := (v153 * v6)
private def b154 : Bounds := ⟨(44540458919 / 31250000000), (712647342709 / 500000000000)⟩
private theorem h154 : Contains b154 v154 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b153 b6 b154) h153 h6

private def v155 : ℝ := (v63 * v6)
private def b155 : Bounds := ⟨(77985185627 / 500000000000), (31194074251 / 200000000000)⟩
private theorem h155 : Contains b155 v155 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b63 b6 b155) h63 h6

private def v156 : ℝ := (v17 * v94)
private def b156 : Bounds := ⟨(21582661369 / 125000000000), (43165322743 / 250000000000)⟩
private theorem h156 : Contains b156 v156 := by
  exact Exact.Interval.mul (by decide +kernel : CheckMul b17 b94 b156) h17 h94

private def v157 : ℝ := (v152 + v154)
private def b157 : Bounds := ⟨(2166977875057 / 1000000000000), (1083488937537 / 500000000000)⟩
private theorem h157 : Contains b157 v157 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b152 b154 b157) h152 h154

private def v158 : ℝ := (v157 + v155)
private def b158 : Bounds := ⟨(2322948246311 / 1000000000000), (2322948246329 / 1000000000000)⟩
private theorem h158 : Contains b158 v158 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b157 b155 b158) h157 h155

private def v159 : ℝ := (v158 + v156)
private def b159 : Bounds := ⟨(2495609537263 / 1000000000000), (2495609537301 / 1000000000000)⟩
private theorem h159 : Contains b159 v159 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b158 b156 b159) h158 h156

private def v160 : ℝ := (v159 + v9)
private def b160 : Bounds := ⟨(2995609537263 / 1000000000000), (2995609537301 / 1000000000000)⟩
private theorem h160 : Contains b160 v160 := by
  exact Exact.Interval.add (by decide +kernel : CheckAdd b159 b9 b160) h159 h9

private def v161 : ℝ := (v1 - v160)
private def b161 : Bounds := ⟨(142561637 / 976562500), (145983116327 / 1000000000000)⟩
private theorem h161 : Contains b161 v161 := by
  simpa only [v161, sub_eq_add_neg] using
    (Exact.Interval.add (by decide +kernel : CheckAdd b1 ⟨(-2995609537301 / 1000000000000), (-2995609537263 / 1000000000000)⟩ b161) h1
      (Exact.Interval.neg (by decide +kernel : CheckNeg b160 ⟨(-2995609537301 / 1000000000000), (-2995609537263 / 1000000000000)⟩) h160))

/-- Actual strict scalar gate; rational lower margin is 215421817/500000000000. -/
theorem radius_gt_789_over_2000 : 0 < (radius - (789 / 2000)) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b8.lo) h8
  simpa only [v0, v7, v8, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 21013831273/200000000000. -/
theorem radius_lt_half : 0 < ((1 / 2) - radius) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b10.lo) h10
  simpa only [v0, v9, v10, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 173818891/200000000000. -/
theorem wheel_endpoint_derivative_negative : 0 < ((-(((radius ^ 2) - (8 * radius)) + 3)) / 4) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b18.lo) h18
  simpa only [v0, v6, v11, v12, v13, v14, v15, v16, v17, v18, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 74911158199/250000000000. -/
theorem seven_outer_impossible : 0 < (Real.pi - (7 * a)) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b21.lo) h21
  simpa only [v0, v1, v2, v19, v20, v21, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 201046344601/1000000000000. -/
theorem eight_outer_no_triple : 0 < ((Real.pi - b) - (5 * a)) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b25.lo) h25
  simpa only [v0, v1, v2, v3, v4, v5, v22, v23, v24, v25, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 113816665001/250000000000. -/
theorem psi_gt_half_pi : 0 < (psi - (Real.pi / 2)) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b35.lo) h35
  simpa only [v0, v1, v2, v3, v4, v5, v26, v27, v28, v29, v30, v31, v34, v35, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 633625904401/500000000000. -/
theorem xi_gt_half_pi : 0 < (xi - (Real.pi / 2)) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b36.lo) h36
  simpa only [v0, v1, v2, v3, v4, v5, v17, v26, v27, v28, v32, v33, v34, v36, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 303544517969/1000000000000. -/
theorem xi_lt_pi : 0 < (Real.pi - xi) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b37.lo) h37
  simpa only [v0, v1, v2, v3, v4, v5, v17, v26, v27, v28, v32, v33, v37, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 101688126161/200000000000. -/
theorem psi_upper_lt_pi : 0 < ((Real.pi - (2 * b)) - (2 * a)) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b40.lo) h40
  simpa only [v0, v1, v2, v3, v4, v5, v27, v38, v39, v40, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 1517622355993/1000000000000. -/
theorem pair_angle_positive : 0 < theta0 := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b41.lo) h41
  simpa only [v0, v1, v2, v17, v32, v41, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 53173970789/500000000000. -/
theorem pair_angle_below_four_asin_radius : 0 < ((4 * a) - theta0) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b42.lo) h42
  simpa only [v0, v1, v2, v17, v32, v41, v42, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 29434127011/62500000000. -/
theorem pair_radial_positive : 0 < pairRadial := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b53.lo) h53
  simpa only [v0, v1, v2, v3, v6, v17, v32, v41, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 9277482591/1000000000000. -/
theorem step3_distance_exceeds_diameter : 0 < (((2 * pairRadial) * (Real.sin (psi / 2))) - (2 * radius)) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b58.lo) h58
  simpa only [v0, v1, v2, v3, v4, v5, v6, v17, v26, v27, v28, v29, v30, v31, v32, v41, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 4412594639/31250000000. -/
theorem step4_distance_exceeds_diameter : 0 < (((2 * pairRadial) * (Real.sin (xi / 2))) - (2 * radius)) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b62.lo) h62
  simpa only [v0, v1, v2, v3, v4, v5, v6, v17, v26, v27, v28, v32, v33, v41, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v59, v60, v61, v62, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 170975004949/500000000000. -/
theorem earOne_mean_arc_positive : 0 < meanArcOne := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b66.lo) h66
  simpa only [v0, v1, v2, v11, v63, v64, v65, v66, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 4002660281/62500000000. -/
theorem earOne_mean_arc_below_asin_radius : 0 < (a - meanArcOne) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b67.lo) h67
  simpa only [v0, v1, v2, v11, v63, v64, v65, v66, v67, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 43153903339/500000000000. -/
theorem earOne_arc_envelope_derivative_negative : 0 < (-arcEnvelopeDerivativeOne) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b79.lo) h79
  simpa only [v0, v1, v2, v3, v6, v11, v63, v64, v65, v66, v68, v69, v70, v71, v72, v73, v74, v75, v76, v77, v78, v79, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 14512787/1000000000000. -/
theorem earOne_area_deficit : 0 < (Real.pi - earAreaOne) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b101.lo) h101
  simpa only [v0, v1, v2, v3, v6, v11, v19, v26, v63, v64, v65, v66, v68, v69, v70, v71, v72, v80, v81, v82, v83, v84, v85, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 20248143599/250000000000. -/
theorem arc_anchor_below_asin_radius : 0 < (a - arcAnchor) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b118.lo) h118
  simpa only [v0, v2, v102, v118, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 1682685333/200000000000. -/
theorem arc_anchor_derivative_positive : 0 < arcAnchorDerivative := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b113.lo) h113
  simpa only [v0, v3, v6, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 1351345639/500000000000. -/
theorem arc_uniform_envelope_below_tenth : 0 < (((1 / 10) - arcAnchorEnvelope) - (arcAnchorDerivative * (a - arcAnchor))) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b122.lo) h122
  simpa only [v0, v2, v3, v6, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, v114, v115, v116, v117, v118, v119, v120, v121, v122, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 572811441/62500000000. -/
theorem ear2_coarse_area_deficit : 0 < (Real.pi - coarseEarAreaTwo) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b135.lo) h135
  simpa only [v0, v1, v2, v3, v6, v19, v23, v26, v63, v90, v91, v92, v93, v94, v123, v124, v125, v126, v127, v128, v129, v130, v131, v132, v133, v134, v135, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 64768735061/1000000000000. -/
theorem ear3_coarse_area_deficit : 0 < (Real.pi - coarseEarAreaThree) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b149.lo) h149
  simpa only [v0, v1, v2, v3, v6, v14, v26, v29, v63, v91, v92, v93, v94, v136, v137, v138, v139, v140, v141, v142, v143, v144, v145, v146, v147, v148, v149, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

/-- Actual strict scalar gate; rational lower margin is 142561637/976562500. -/
theorem ear4_coarse_area_deficit : 0 < (Real.pi - coarseEarAreaFour) := by
  have h := Exact.Interval.ScalarTrigInterval.positive (by decide +kernel : 0 < b161.lo) h161
  simpa only [v0, v1, v2, v3, v6, v9, v17, v23, v26, v63, v91, v92, v93, v94, v128, v150, v151, v152, v153, v154, v155, v156, v157, v158, v159, v160, v161, a, b, psi, xi, theta0, pairRadial, meanArcOne, arcEnvelopeDerivativeOne, arcEnvelopeOne, earAreaOne, arcAnchor, arcAnchorDerivative, arcAnchorEnvelope, coarseEarAreaTwo, coarseEarAreaThree, coarseEarAreaFour] using h

end
end DiskCovering.N10.Lower.Classification.ScalarGates
