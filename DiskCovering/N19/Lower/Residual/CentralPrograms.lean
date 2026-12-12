module

public import DiskCovering.N19.Lower.Residual.RoundedProgram

@[expose] public section

/-! Generated finite programs for the actual central source expression.
The original variables and every arithmetic instruction remain explicit.
CentralRangeGeometry supplies their continuous geometric identity. -/
namespace DiskCovering.N19.Lower.Residual.Hexagon.CentralPrograms
open DiskCovering.N19.Lower.Residual.Hexagon.RoundedProgram

noncomputable def g0 (_r _s _c : ℝ) : ℝ := ((0 : ℚ) : ℝ)
noncomputable def g1 (_r _s _c : ℝ) : ℝ := ((1 : ℚ) : ℝ)
noncomputable def g2 (_r _s _c : ℝ) : ℝ := ((2 : ℚ) : ℝ)
noncomputable def g3 (_r _s _c : ℝ) : ℝ := ((4 : ℚ) : ℝ)
noncomputable def g4 (r _s _c : ℝ) : ℝ := (r) ^ 2
noncomputable def g5 (_r s _c : ℝ) : ℝ := (s) ^ 2
noncomputable def g6 (r s c : ℝ) : ℝ := (g4 r s c) + (g5 r s c)
noncomputable def g7 (r s _c : ℝ) : ℝ := (r) * (s)
noncomputable def g8 (r s c : ℝ) : ℝ := (g2 r s c) * (g7 r s c)
noncomputable def g9 (r s c : ℝ) : ℝ := (g8 r s c) * (c)
noncomputable def g10 (r s c : ℝ) : ℝ := -(g9 r s c)
noncomputable def g11 (r s c : ℝ) : ℝ := (g6 r s c) + (g10 r s c)
noncomputable def g12 (r s c : ℝ) : ℝ := (g11 r s c) / (g3 r s c)
noncomputable def g13 (r s c : ℝ) : ℝ := (g6 r s c) + (g9 r s c)
noncomputable def g14 (r s c : ℝ) : ℝ := (g13 r s c) / (g3 r s c)
noncomputable def g15 (_r _s c : ℝ) : ℝ := -(c)
noncomputable def g16 (r s c : ℝ) : ℝ := (g1 r s c) + (g15 r s c)
noncomputable def g17 (r s c : ℝ) : ℝ := (g7 r s c) * (g16 r s c)
noncomputable def g18 (r s c : ℝ) : ℝ := (g17 r s c) / (g2 r s c)
noncomputable def g19 (r s c : ℝ) : ℝ := max (g12 r s c) (g18 r s c)
noncomputable def g20 (r s c : ℝ) : ℝ := max (g0 r s c) (g19 r s c)
noncomputable def g21 (r s c : ℝ) : ℝ := min (g1 r s c) (g20 r s c)
noncomputable def g22 (r s c : ℝ) : ℝ := max (g0 r s c) (g14 r s c)
noncomputable def g23 (r s c : ℝ) : ℝ := Real.sqrt (g21 r s c)
noncomputable def g24 (r s c : ℝ) : ℝ := Real.sqrt (g22 r s c)
noncomputable def g25 (r s c : ℝ) : ℝ := (g22 r s c) + (g21 r s c)
noncomputable def g26 (r s c : ℝ) : ℝ := Real.sqrt (g25 r s c)
noncomputable def g27 (r s c : ℝ) : ℝ := (g23 r s c) / (g26 r s c)
noncomputable def g28 (r s c : ℝ) : ℝ := (g23 r s c) + (g27 r s c)
noncomputable def g29 (r s c : ℝ) : ℝ := min (g1 r s c) (g28 r s c)
noncomputable def g30 (r s c : ℝ) : ℝ := -(g23 r s c)
noncomputable def g31 (r s c : ℝ) : ℝ := (g29 r s c) + (g30 r s c)
noncomputable def g32 (r s c : ℝ) : ℝ := (g31 r s c) ^ 2
noncomputable def g33 (r s c : ℝ) : ℝ := -(g32 r s c)
noncomputable def g34 (r s c : ℝ) : ℝ := (g1 r s c) + (g33 r s c)
noncomputable def g35 (r s c : ℝ) : ℝ := max (g0 r s c) (g34 r s c)
noncomputable def g36 (r s c : ℝ) : ℝ := Real.sqrt (g35 r s c)
noncomputable def g37 (r s c : ℝ) : ℝ := (g29 r s c) * (g23 r s c)
noncomputable def g38 (r s c : ℝ) : ℝ := (g2 r s c) * (g37 r s c)
noncomputable def g39 (r s c : ℝ) : ℝ := (g24 r s c) * (g36 r s c)
noncomputable def g40 (r s c : ℝ) : ℝ := (g2 r s c) * (g39 r s c)
noncomputable def g41 (r s c : ℝ) : ℝ := -(g21 r s c)
noncomputable def g42 (r s c : ℝ) : ℝ := (g22 r s c) + (g1 r s c)
noncomputable def g43 (r s c : ℝ) : ℝ := (g42 r s c) + (g41 r s c)
noncomputable def g44 (r s c : ℝ) : ℝ := (g43 r s c) + (g38 r s c)
noncomputable def g45 (r s c : ℝ) : ℝ := (g44 r s c) + (g40 r s c)

def geometry : List Node := [
  .constant 0,
  .constant 1,
  .constant 2,
  .constant 4,
  .square 4,
  .square 6,
  .add 1 0,
  .mul 7 8,
  .mul 5 0,
  .mul 0 11,
  .neg 0,
  .add 4 0,
  .div 0 8,
  .add 6 3,
  .div 0 10,
  .neg 17,
  .add 14 0,
  .mul 9 0,
  .div 0 15,
  .max 6 0,
  .max 19 0,
  .min 19 0,
  .max 21 7,
  .sqrt 1,
  .sqrt 1,
  .add 2 3,
  .sqrt 0,
  .div 3 0,
  .add 4 0,
  .min 27 0,
  .neg 6,
  .add 1 0,
  .square 0,
  .neg 0,
  .add 32 0,
  .max 34 0,
  .sqrt 0,
  .mul 7 13,
  .mul 35 0,
  .mul 14 2,
  .mul 37 0,
  .neg 19,
  .add 19 40,
  .add 0 1,
  .add 0 5,
  .add 0 4]

def geometry_Q_index : ℕ := 0
theorem geometry_Q_binding (r s c : ℝ) :
    readReal (runReal geometry [r, s, c]) geometry_Q_index =
      g45 r s c := by rfl

def geometry_h_index : ℕ := 22
theorem geometry_h_binding (r s c : ℝ) :
    readReal (runReal geometry [r, s, c]) geometry_h_index =
      g23 r s c := by rfl

def geometry_m_index : ℕ := 21
theorem geometry_m_binding (r s c : ℝ) :
    readReal (runReal geometry [r, s, c]) geometry_m_index =
      g24 r s c := by rfl

def geometry_hhRaw_index : ℕ := 33
theorem geometry_hhRaw_binding (r s c : ℝ) :
    readReal (runReal geometry [r, s, c]) geometry_hhRaw_index =
      g12 r s c := by rfl

noncomputable def q0 (_m _h : ℝ) : ℝ := ((0 : ℚ) : ℝ)
noncomputable def q1 (_m _h : ℝ) : ℝ := ((1 : ℚ) : ℝ)
noncomputable def q2 (_m _h : ℝ) : ℝ := ((2 : ℚ) : ℝ)
noncomputable def q3 (m _h : ℝ) : ℝ := (m) ^ 2
noncomputable def q4 (_m h : ℝ) : ℝ := (h) ^ 2
noncomputable def q5 (m h : ℝ) : ℝ := (q3 m h) + (q4 m h)
noncomputable def q6 (m h : ℝ) : ℝ := Real.sqrt (q5 m h)
noncomputable def q7 (m h : ℝ) : ℝ := (h) / (q6 m h)
noncomputable def q8 (m h : ℝ) : ℝ := (h) + (q7 m h)
noncomputable def q9 (m h : ℝ) : ℝ := min (q1 m h) (q8 m h)
noncomputable def q10 (_m h : ℝ) : ℝ := -(h)
noncomputable def q11 (m h : ℝ) : ℝ := (q9 m h) + (q10 m h)
noncomputable def q12 (m h : ℝ) : ℝ := (q11 m h) ^ 2
noncomputable def q13 (m h : ℝ) : ℝ := -(q12 m h)
noncomputable def q14 (m h : ℝ) : ℝ := (q1 m h) + (q13 m h)
noncomputable def q15 (m h : ℝ) : ℝ := max (q0 m h) (q14 m h)
noncomputable def q16 (m h : ℝ) : ℝ := Real.sqrt (q15 m h)
noncomputable def q17 (m h : ℝ) : ℝ := (q9 m h) * (h)
noncomputable def q18 (m h : ℝ) : ℝ := (q2 m h) * (q17 m h)
noncomputable def q19 (m h : ℝ) : ℝ := (m) * (q16 m h)
noncomputable def q20 (m h : ℝ) : ℝ := (q2 m h) * (q19 m h)
noncomputable def q21 (m h : ℝ) : ℝ := -(q4 m h)
noncomputable def q22 (m h : ℝ) : ℝ := (q3 m h) + (q1 m h)
noncomputable def q23 (m h : ℝ) : ℝ := (q22 m h) + (q21 m h)
noncomputable def q24 (m h : ℝ) : ℝ := (q23 m h) + (q18 m h)
noncomputable def q25 (m h : ℝ) : ℝ := (q24 m h) + (q20 m h)

def pointQ : List Node := [
  .constant 0,
  .constant 1,
  .constant 2,
  .square 3,
  .square 5,
  .add 1 0,
  .sqrt 0,
  .div 8 0,
  .add 9 0,
  .min 7 0,
  .neg 11,
  .add 1 0,
  .square 0,
  .neg 0,
  .add 12 0,
  .max 14 0,
  .sqrt 0,
  .mul 7 18,
  .mul 15 0,
  .mul 19 2,
  .mul 17 0,
  .neg 16,
  .add 18 20,
  .add 0 1,
  .add 0 5,
  .add 0 4]

def pointQ_Q_index : ℕ := 0
theorem pointQ_Q_binding (m h : ℝ) :
    readReal (runReal pointQ [m, h]) pointQ_Q_index =
      q25 m h := by rfl

end DiskCovering.N19.Lower.Residual.Hexagon.CentralPrograms
