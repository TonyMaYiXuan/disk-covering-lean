module

public import DiskCovering.N12.Root.KKTSystem
public import DiskCovering.N12.Lower.Exact.BivariateDerivative

@[expose] public section

/-! Exact polynomials from the original three incidence equations, including
their two linear eliminants and the original `(F,F_a)` pair.  The derivative
identities below are ordinary polynomial identities.  They implement the
same two-parameter open-chart argument algebraically at the actual point. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N12.Root.RootBridge

open Lower.Exact.BivariatePolynomial
noncomputable section

def chartX (a R : ℝ) : ℝ := (R+a+1)/2
def chartT (a q R : ℝ) : ℝ := (chartX a R)^2+q^2/3

def f1 (a _b q R : ℝ) : ℝ :=
  3 * a ^ 2 + -6 * a * R + 6 * a + 4 * q ^ 2 + 3 * R ^ 2 + -6 * R + -9

def f2 (a b _q _R : ℝ) : ℝ :=
  a ^ 2 + -1 * a * b + a + b ^ 2 + -2 * b

def f3 (a b q R : ℝ) : ℝ :=
  3 * a ^ 2 * b ^ 2 + -3 * a ^ 2 * b * R + 3 * a ^ 2 * R ^ 2 + -3 * a ^ 2 + 6 * a * b ^ 2 * R + 6 * a * b ^ 2 + -12 * a * b * q * R + -6 * a * b * R ^ 2 + -6 * a * b * R + 6 * a * R ^ 3 + 6 * a * R ^ 2 + -6 * a * R + -6 * a + 4 * b ^ 2 * q ^ 2 + 3 * b ^ 2 * R ^ 2 + 6 * b ^ 2 * R + 3 * b ^ 2 + 4 * b * q ^ 2 * R + -12 * b * q * R ^ 2 + -12 * b * q * R + -3 * b * R ^ 3 + -6 * b * R ^ 2 + -3 * b * R + 4 * q ^ 2 * R ^ 2 + -4 * q ^ 2 + 3 * R ^ 4 + 6 * R ^ 3 + -6 * R + -3

def H1 (a b _q R : ℝ) : ℝ :=
  2 * a * b * R + 2 * b * R ^ 2 + 2 * b * R

def H0 (a b _q R : ℝ) : ℝ :=
  2 * a ^ 3 * R + -1 * a ^ 2 * b * R + 4 * a ^ 2 * R + 2 * a ^ 2 + -4 * a * b * R + -2 * a * b + -2 * a * R ^ 3 + 4 * a * R + 2 * a + b * R ^ 3 + -5 * b * R + -4 * b + -2 * R ^ 3 + -2 * R ^ 2 + 2 * R + 2

def h (a b q R : ℝ) : ℝ :=
  2 * a ^ 3 * R + -1 * a ^ 2 * b * R + 4 * a ^ 2 * R + 2 * a ^ 2 + 2 * a * b * q * R + -4 * a * b * R + -2 * a * b + -2 * a * R ^ 3 + 4 * a * R + 2 * a + 2 * b * q * R ^ 2 + 2 * b * q * R + b * R ^ 3 + -5 * b * R + -4 * b + -2 * R ^ 3 + -2 * R ^ 2 + 2 * R + 2

def L (a _b _q R : ℝ) : ℝ :=
  a ^ 4 * R ^ 2 + -2 * a ^ 4 * R + 3 * a ^ 3 * R ^ 2 + -5 * a ^ 3 * R + -1 * a ^ 3 + -2 * a ^ 2 * R ^ 4 + -3 * a ^ 2 * R ^ 3 + 4 * a ^ 2 * R ^ 2 + 3 * a ^ 2 * R + -6 * a * R ^ 4 + -11 * a * R ^ 3 + 6 * a * R ^ 2 + 17 * a * R + 6 * a + R ^ 6 + -1 * R ^ 5 + -8 * R ^ 4 + -6 * R ^ 3 + 7 * R ^ 2 + 11 * R + 4

def M (a _b _q R : ℝ) : ℝ :=
  -2 * a ^ 5 * R ^ 2 + a ^ 5 * R + -5 * a ^ 4 * R ^ 2 + -1 * a ^ 4 * R + a ^ 3 * R ^ 4 + 3 * a ^ 3 * R ^ 3 + -5 * a ^ 3 * R ^ 2 + -9 * a ^ 3 * R + -3 * a ^ 3 + 4 * a ^ 2 * R ^ 4 + 7 * a ^ 2 * R ^ 3 + -5 * a ^ 2 * R ^ 2 + -13 * a ^ 2 * R + -5 * a ^ 2 + a * R ^ 6 + 2 * a * R ^ 5 + a * R ^ 4 + -2 * a * R ^ 2 + -4 * a * R + -2 * a + R ^ 6 + 2 * R ^ 5 + -1 * R ^ 4 + -4 * R ^ 3 + -1 * R ^ 2 + 2 * R + 1

def k (a b _q R : ℝ) : ℝ :=
  -2 * a ^ 5 * R ^ 2 + a ^ 5 * R + a ^ 4 * b * R ^ 2 + -2 * a ^ 4 * b * R + -5 * a ^ 4 * R ^ 2 + -1 * a ^ 4 * R + 3 * a ^ 3 * b * R ^ 2 + -5 * a ^ 3 * b * R + -1 * a ^ 3 * b + a ^ 3 * R ^ 4 + 3 * a ^ 3 * R ^ 3 + -5 * a ^ 3 * R ^ 2 + -9 * a ^ 3 * R + -3 * a ^ 3 + -2 * a ^ 2 * b * R ^ 4 + -3 * a ^ 2 * b * R ^ 3 + 4 * a ^ 2 * b * R ^ 2 + 3 * a ^ 2 * b * R + 4 * a ^ 2 * R ^ 4 + 7 * a ^ 2 * R ^ 3 + -5 * a ^ 2 * R ^ 2 + -13 * a ^ 2 * R + -5 * a ^ 2 + -6 * a * b * R ^ 4 + -11 * a * b * R ^ 3 + 6 * a * b * R ^ 2 + 17 * a * b * R + 6 * a * b + a * R ^ 6 + 2 * a * R ^ 5 + a * R ^ 4 + -2 * a * R ^ 2 + -4 * a * R + -2 * a + b * R ^ 6 + -1 * b * R ^ 5 + -8 * b * R ^ 4 + -6 * b * R ^ 3 + 7 * b * R ^ 2 + 11 * b * R + 4 * b + R ^ 6 + 2 * R ^ 5 + -1 * R ^ 4 + -4 * R ^ 3 + -1 * R ^ 2 + 2 * R + 1

def F (a _b _q R : ℝ) : ℝ :=
  3 * a ^ 10 * R ^ 4 + -3 * a ^ 10 * R ^ 3 + 3 * a ^ 10 * R ^ 2 + 12 * a ^ 9 * R ^ 4 + 15 * a ^ 9 * R ^ 2 + 3 * a ^ 9 * R + -3 * a ^ 8 * R ^ 6 + -3 * a ^ 8 * R ^ 5 + 27 * a ^ 8 * R ^ 4 + 39 * a ^ 8 * R ^ 3 + 46 * a ^ 8 * R ^ 2 + 13 * a ^ 8 * R + a ^ 8 + -15 * a ^ 7 * R ^ 6 + 57 * a ^ 7 * R ^ 4 + 83 * a ^ 7 * R ^ 3 + 75 * a ^ 7 * R ^ 2 + 30 * a ^ 7 * R + 4 * a ^ 7 + -3 * a ^ 6 * R ^ 6 + 42 * a ^ 6 * R ^ 5 + 64 * a ^ 6 * R ^ 4 + 21 * a ^ 6 * R ^ 3 + 26 * a ^ 6 * R ^ 2 + 31 * a ^ 6 * R + 8 * a ^ 6 + 9 * a ^ 5 * R ^ 8 + 18 * a ^ 5 * R ^ 7 + 39 * a ^ 5 * R ^ 6 + 88 * a ^ 5 * R ^ 5 + 15 * a ^ 5 * R ^ 4 + -130 * a ^ 5 * R ^ 3 + -103 * a ^ 5 * R ^ 2 + -12 * a ^ 5 * R + 4 * a ^ 5 + -3 * a ^ 4 * R ^ 10 + 3 * a ^ 4 * R ^ 9 + 51 * a ^ 4 * R ^ 8 + 57 * a ^ 4 * R ^ 7 + -16 * a ^ 4 * R ^ 6 + 14 * a ^ 4 * R ^ 5 + 31 * a ^ 4 * R ^ 4 + -127 * a ^ 4 * R ^ 3 + -185 * a ^ 4 * R ^ 2 + -79 * a ^ 4 * R + -10 * a ^ 4 + -12 * a ^ 3 * R ^ 10 + -9 * a ^ 3 * R ^ 9 + 90 * a ^ 3 * R ^ 8 + 118 * a ^ 3 * R ^ 7 + -97 * a ^ 3 * R ^ 6 + -159 * a ^ 3 * R ^ 5 + 48 * a ^ 3 * R ^ 4 + 48 * a ^ 3 * R ^ 3 + -105 * a ^ 3 * R ^ 2 + -94 * a ^ 3 * R + -20 * a ^ 3 + 3 * a ^ 2 * R ^ 12 + 3 * a ^ 2 * R ^ 11 + -36 * a ^ 2 * R ^ 10 + -72 * a ^ 2 * R ^ 9 + 70 * a ^ 2 * R ^ 8 + 251 * a ^ 2 * R ^ 7 + 51 * a ^ 2 * R ^ 6 + -269 * a ^ 2 * R ^ 5 + -167 * a ^ 2 * R ^ 4 + 70 * a ^ 2 * R ^ 3 + 63 * a ^ 2 * R ^ 2 + -7 * a ^ 2 * R + -8 * a ^ 2 + 6 * a * R ^ 12 + 9 * a * R ^ 11 + -48 * a * R ^ 10 + -121 * a * R ^ 9 + 22 * a * R ^ 8 + 308 * a * R ^ 7 + 222 * a * R ^ 6 + -216 * a * R ^ 5 + -336 * a * R ^ 4 + -53 * a * R ^ 3 + 122 * a * R ^ 2 + 73 * a * R + 12 * a + 3 * R ^ 12 + 6 * R ^ 11 + -20 * R ^ 10 + -62 * R ^ 9 + -5 * R ^ 8 + 140 * R ^ 7 + 128 * R ^ 6 + -76 * R ^ 5 + -167 * R ^ 4 + -50 * R ^ 3 + 52 * R ^ 2 + 42 * R + 9

def Fa (a _b _q R : ℝ) : ℝ :=
  30 * a ^ 9 * R ^ 4 + -30 * a ^ 9 * R ^ 3 + 30 * a ^ 9 * R ^ 2 + 108 * a ^ 8 * R ^ 4 + 135 * a ^ 8 * R ^ 2 + 27 * a ^ 8 * R + -24 * a ^ 7 * R ^ 6 + -24 * a ^ 7 * R ^ 5 + 216 * a ^ 7 * R ^ 4 + 312 * a ^ 7 * R ^ 3 + 368 * a ^ 7 * R ^ 2 + 104 * a ^ 7 * R + 8 * a ^ 7 + -105 * a ^ 6 * R ^ 6 + 399 * a ^ 6 * R ^ 4 + 581 * a ^ 6 * R ^ 3 + 525 * a ^ 6 * R ^ 2 + 210 * a ^ 6 * R + 28 * a ^ 6 + -18 * a ^ 5 * R ^ 6 + 252 * a ^ 5 * R ^ 5 + 384 * a ^ 5 * R ^ 4 + 126 * a ^ 5 * R ^ 3 + 156 * a ^ 5 * R ^ 2 + 186 * a ^ 5 * R + 48 * a ^ 5 + 45 * a ^ 4 * R ^ 8 + 90 * a ^ 4 * R ^ 7 + 195 * a ^ 4 * R ^ 6 + 440 * a ^ 4 * R ^ 5 + 75 * a ^ 4 * R ^ 4 + -650 * a ^ 4 * R ^ 3 + -515 * a ^ 4 * R ^ 2 + -60 * a ^ 4 * R + 20 * a ^ 4 + -12 * a ^ 3 * R ^ 10 + 12 * a ^ 3 * R ^ 9 + 204 * a ^ 3 * R ^ 8 + 228 * a ^ 3 * R ^ 7 + -64 * a ^ 3 * R ^ 6 + 56 * a ^ 3 * R ^ 5 + 124 * a ^ 3 * R ^ 4 + -508 * a ^ 3 * R ^ 3 + -740 * a ^ 3 * R ^ 2 + -316 * a ^ 3 * R + -40 * a ^ 3 + -36 * a ^ 2 * R ^ 10 + -27 * a ^ 2 * R ^ 9 + 270 * a ^ 2 * R ^ 8 + 354 * a ^ 2 * R ^ 7 + -291 * a ^ 2 * R ^ 6 + -477 * a ^ 2 * R ^ 5 + 144 * a ^ 2 * R ^ 4 + 144 * a ^ 2 * R ^ 3 + -315 * a ^ 2 * R ^ 2 + -282 * a ^ 2 * R + -60 * a ^ 2 + 6 * a * R ^ 12 + 6 * a * R ^ 11 + -72 * a * R ^ 10 + -144 * a * R ^ 9 + 140 * a * R ^ 8 + 502 * a * R ^ 7 + 102 * a * R ^ 6 + -538 * a * R ^ 5 + -334 * a * R ^ 4 + 140 * a * R ^ 3 + 126 * a * R ^ 2 + -14 * a * R + -16 * a + 6 * R ^ 12 + 9 * R ^ 11 + -48 * R ^ 10 + -121 * R ^ 9 + 22 * R ^ 8 + 308 * R ^ 7 + 222 * R ^ 6 + -216 * R ^ 5 + -336 * R ^ 4 + -53 * R ^ 3 + 122 * R ^ 2 + 73 * R + 12

def U (_a b _q R : ℝ) : ℝ :=
  b ^ 2 + b * R + R ^ 2 + -1

def V (a _b _q R : ℝ) : ℝ :=
  12 * a * R + 12 * R + 12

def Jc (a _b _q R : ℝ) : ℝ :=
  16 * a ^ 4 * R ^ 2 + 80 * a ^ 3 * R ^ 2 + 16 * a ^ 3 * R + -32 * a ^ 2 * R ^ 4 + 128 * a ^ 2 * R ^ 2 + 96 * a ^ 2 * R + 16 * a ^ 2 + -80 * a * R ^ 4 + -112 * a * R ^ 3 + 112 * a * R ^ 2 + 208 * a * R + 64 * a + 16 * R ^ 6 + -112 * R ^ 4 + -128 * R ^ 3 + 64 * R ^ 2 + 160 * R + 64

def resq (a b _q R : ℝ) : ℝ :=
  16 * a ^ 6 * R ^ 2 + -16 * a ^ 5 * b * R ^ 2 + 64 * a ^ 5 * R ^ 2 + 32 * a ^ 5 * R + 16 * a ^ 4 * b ^ 2 * R ^ 2 + -96 * a ^ 4 * b * R ^ 2 + -48 * a ^ 4 * b * R + -32 * a ^ 4 * R ^ 4 + 128 * a ^ 4 * R ^ 2 + 96 * a ^ 4 * R + 16 * a ^ 4 + 80 * a ^ 3 * b ^ 2 * R ^ 2 + 16 * a ^ 3 * b ^ 2 * R + 32 * a ^ 3 * b * R ^ 4 + -240 * a ^ 3 * b * R ^ 2 + -208 * a ^ 3 * b * R + -32 * a ^ 3 * b + -96 * a ^ 3 * R ^ 4 + -64 * a ^ 3 * R ^ 3 + 160 * a ^ 3 * R ^ 2 + 160 * a ^ 3 * R + 32 * a ^ 3 + -32 * a ^ 2 * b ^ 2 * R ^ 4 + 128 * a ^ 2 * b ^ 2 * R ^ 2 + 96 * a ^ 2 * b ^ 2 * R + 16 * a ^ 2 * b ^ 2 + 112 * a ^ 2 * b * R ^ 4 + 64 * a ^ 2 * b * R ^ 3 + -304 * a ^ 2 * b * R ^ 2 + -352 * a ^ 2 * b * R + -96 * a ^ 2 * b + 16 * a ^ 2 * R ^ 6 + -128 * a ^ 2 * R ^ 4 + -128 * a ^ 2 * R ^ 3 + 96 * a ^ 2 * R ^ 2 + 160 * a ^ 2 * R + 48 * a ^ 2 + -80 * a * b ^ 2 * R ^ 4 + -112 * a * b ^ 2 * R ^ 3 + 112 * a * b ^ 2 * R ^ 2 + 208 * a * b ^ 2 * R + 64 * a * b ^ 2 + -16 * a * b * R ^ 6 + 176 * a * b * R ^ 4 + 176 * a * b * R ^ 3 + -192 * a * b * R ^ 2 + -304 * a * b * R + -96 * a * b + 32 * a * R ^ 6 + 32 * a * R ^ 5 + -96 * a * R ^ 4 + -128 * a * R ^ 3 + 32 * a * R ^ 2 + 96 * a * R + 32 * a + 16 * b ^ 2 * R ^ 6 + -112 * b ^ 2 * R ^ 4 + -128 * b ^ 2 * R ^ 3 + 64 * b ^ 2 * R ^ 2 + 160 * b ^ 2 * R + 64 * b ^ 2 + -16 * b * R ^ 6 + -16 * b * R ^ 5 + 96 * b * R ^ 4 + 160 * b * R ^ 3 + -16 * b * R ^ 2 + -144 * b * R + -64 * b + 16 * R ^ 6 + 32 * R ^ 5 + -16 * R ^ 4 + -64 * R ^ 3 + -16 * R ^ 2 + 32 * R + 16

def Kq (a b q R : ℝ) : ℝ :=
  -2 * a ^ 3 * R + a ^ 2 * b * R + -4 * a ^ 2 * R + -2 * a ^ 2 + 2 * a * b * q * R + 4 * a * b * R + 2 * a * b + 2 * a * R ^ 3 + -4 * a * R + -2 * a + 2 * b * q * R ^ 2 + 2 * b * q * R + -1 * b * R ^ 3 + 5 * b * R + 4 * b + 2 * R ^ 3 + 2 * R ^ 2 + -2 * R + -2

def K (a b _q R : ℝ) : ℝ :=
  a ^ 5 * R ^ 2 + a ^ 5 * R + a ^ 4 * b * R ^ 2 + -2 * a ^ 4 * b * R + 10 * a ^ 4 * R + a ^ 4 + 3 * a ^ 3 * b * R ^ 2 + -5 * a ^ 3 * b * R + -1 * a ^ 3 * b + a ^ 3 * R ^ 4 + -5 * a ^ 3 * R ^ 2 + 16 * a ^ 3 * R + 5 * a ^ 3 + -2 * a ^ 2 * b * R ^ 4 + -3 * a ^ 2 * b * R ^ 3 + 4 * a ^ 2 * b * R ^ 2 + 3 * a ^ 2 * b * R + 6 * a ^ 2 * R ^ 4 + 10 * a ^ 2 * R ^ 3 + -9 * a ^ 2 * R ^ 2 + -10 * a ^ 2 * R + -1 * a ^ 2 + -6 * a * b * R ^ 4 + -11 * a * b * R ^ 3 + 6 * a * b * R ^ 2 + 17 * a * b * R + 6 * a * b + -2 * a * R ^ 6 + -1 * a * R ^ 5 + 19 * a * R ^ 4 + 28 * a * R ^ 3 + -17 * a * R ^ 2 + -41 * a * R + -14 * a + b * R ^ 6 + -1 * b * R ^ 5 + -8 * b * R ^ 4 + -6 * b * R ^ 3 + 7 * b * R ^ 2 + 11 * b * R + 4 * b + -3 * R ^ 6 + 17 * R ^ 4 + 16 * R ^ 3 + -13 * R ^ 2 + -24 * R + -9

def jacobian (a b q R : ℝ) : ℝ :=
  96 * a ^ 3 * b * q + 72 * a ^ 3 * b * R + -48 * a ^ 3 * q * R + -48 * a ^ 2 * b ^ 2 * q + -144 * a ^ 2 * b ^ 2 * R + 120 * a ^ 2 * b * q * R + 240 * a ^ 2 * b * q + 288 * a ^ 2 * b * R + -192 * a ^ 2 * q ^ 2 * R + -96 * a ^ 2 * q * R ^ 2 + -120 * a ^ 2 * q * R + 192 * a * b ^ 2 * q * R + -96 * a * b ^ 2 * q + -288 * a * b ^ 2 * R + 128 * a * b * q ^ 3 + 144 * a * b * q * R ^ 2 + 48 * a * b * q * R + 192 * a * b * q + -72 * a * b * R ^ 3 + 360 * a * b * R + 64 * a * q ^ 3 * R + -192 * a * q ^ 2 * R ^ 2 + -288 * a * q ^ 2 * R + 48 * a * q * R ^ 3 + -144 * a * q * R ^ 2 + -192 * a * q * R + -192 * b ^ 3 * q * R + -64 * b ^ 2 * q ^ 3 + 192 * b ^ 2 * q ^ 2 * R + -48 * b ^ 2 * q * R ^ 2 + 288 * b ^ 2 * q * R + -48 * b ^ 2 * q + 144 * b ^ 2 * R ^ 3 + -144 * b ^ 2 * R + -32 * b * q ^ 3 * R + 64 * b * q ^ 3 + 96 * b * q ^ 2 * R ^ 2 + -96 * b * q ^ 2 * R + -168 * b * q * R ^ 3 + 96 * b * q * R ^ 2 + 120 * b * q * R + 48 * b * q + -144 * b * R ^ 3 + 144 * b * R + 32 * q ^ 3 * R + -96 * q ^ 2 * R ^ 2 + -96 * q ^ 2 * R + 168 * q * R ^ 3 + -48 * q * R ^ 2 + -216 * q * R

def stationarityCondition (a b q R : ℝ) : ℝ :=
  (-3 / 4) * a ^ 5 * b * q + (-9 / 16) * a ^ 5 * b * R + (3 / 8) * a ^ 5 * q * R + (3 / 8) * a ^ 4 * b ^ 2 * q + (9 / 8) * a ^ 4 * b ^ 2 * R + (-39 / 16) * a ^ 4 * b * q * R + (-27 / 8) * a ^ 4 * b * q + (-9 / 8) * a ^ 4 * b * R ^ 2 + (-27 / 8) * a ^ 4 * b * R + (3 / 2) * a ^ 4 * q ^ 2 * R + (3 / 2) * a ^ 4 * q * R ^ 2 + (27 / 16) * a ^ 4 * q * R + (3 / 2) * a ^ 3 * b ^ 2 * q + (9 / 4) * a ^ 3 * b ^ 2 * R ^ 2 + (9 / 2) * a ^ 3 * b ^ 2 * R + -2 * a ^ 3 * b * q ^ 3 + (-3 / 4) * a ^ 3 * b * q ^ 2 * R + (-9 / 2) * a ^ 3 * b * q * R ^ 2 + (-15 / 2) * a ^ 3 * b * q * R + -6 * a ^ 3 * b * q + (-45 / 8) * a ^ 3 * b * R ^ 2 + (-63 / 8) * a ^ 3 * b * R + (9 / 2) * a ^ 3 * q ^ 2 * R ^ 2 + (21 / 4) * a ^ 3 * q ^ 2 * R + (9 / 4) * a ^ 3 * q * R ^ 3 + (21 / 4) * a ^ 3 * q * R ^ 2 + 3 * a ^ 3 * q * R + a ^ 2 * b ^ 2 * q ^ 3 + (3 / 4) * a ^ 2 * b ^ 2 * q * R ^ 2 + (9 / 4) * a ^ 2 * b ^ 2 * q + (27 / 4) * a ^ 2 * b ^ 2 * R ^ 2 + (27 / 4) * a ^ 2 * b ^ 2 * R + -3 * a ^ 2 * b * q ^ 3 * R + -5 * a ^ 2 * b * q ^ 3 + (-15 / 4) * a ^ 2 * b * q ^ 2 * R ^ 2 + (-9 / 4) * a ^ 2 * b * q ^ 2 * R + (-39 / 8) * a ^ 2 * b * q * R ^ 3 + (-21 / 2) * a ^ 2 * b * q * R ^ 2 + (-63 / 8) * a ^ 2 * b * q * R + (-21 / 4) * a ^ 2 * b * q + (9 / 8) * a ^ 2 * b * R ^ 4 + (-81 / 8) * a ^ 2 * b * R ^ 2 + -9 * a ^ 2 * b * R + 2 * a ^ 2 * q ^ 4 * R + (9 / 2) * a ^ 2 * q ^ 2 * R ^ 3 + (45 / 4) * a ^ 2 * q ^ 2 * R ^ 2 + (27 / 4) * a ^ 2 * q ^ 2 * R + (3 / 2) * a ^ 2 * q * R ^ 4 + (45 / 8) * a ^ 2 * q * R ^ 3 + (27 / 4) * a ^ 2 * q * R ^ 2 + (21 / 8) * a ^ 2 * q * R + 2 * a * b ^ 2 * q ^ 3 + 3 * a * b ^ 2 * q ^ 2 * R ^ 2 + 3 * a * b ^ 2 * q * R ^ 3 + (3 / 2) * a * b ^ 2 * q * R ^ 2 + (3 / 2) * a * b ^ 2 * q + (-9 / 4) * a * b ^ 2 * R ^ 4 + (27 / 4) * a * b ^ 2 * R ^ 2 + (9 / 2) * a * b ^ 2 * R + (-4 / 3) * a * b * q ^ 5 + -1 * a * b * q ^ 3 * R ^ 2 + -3 * a * b * q ^ 3 * R + -4 * a * b * q ^ 3 + (-15 / 4) * a * b * q ^ 2 * R ^ 3 + -9 * a * b * q ^ 2 * R ^ 2 + (-9 / 4) * a * b * q ^ 2 * R + (-9 / 4) * a * b * q * R ^ 4 + -9 * a * b * q * R ^ 3 + (-15 / 2) * a * b * q * R ^ 2 + -3 * a * b * q * R + (-9 / 4) * a * b * q + (9 / 16) * a * b * R ^ 5 + (27 / 8) * a * b * R ^ 4 + (-63 / 8) * a * b * R ^ 2 + (-81 / 16) * a * b * R + (-2 / 3) * a * q ^ 5 * R + 2 * a * q ^ 4 * R ^ 2 + 3 * a * q ^ 4 * R + (3 / 2) * a * q ^ 2 * R ^ 4 + (27 / 4) * a * q ^ 2 * R ^ 3 + 9 * a * q ^ 2 * R ^ 2 + (15 / 4) * a * q ^ 2 * R + (3 / 8) * a * q * R ^ 5 + (9 / 4) * a * q * R ^ 4 + (9 / 2) * a * q * R ^ 3 + (15 / 4) * a * q * R ^ 2 + (9 / 8) * a * q * R + (2 / 3) * b ^ 2 * q ^ 5 + -2 * b ^ 2 * q ^ 4 * R + -1 * b ^ 2 * q ^ 3 * R ^ 2 + b ^ 2 * q ^ 3 + 3 * b ^ 2 * q ^ 2 * R ^ 3 + 3 * b ^ 2 * q ^ 2 * R ^ 2 + (15 / 8) * b ^ 2 * q * R ^ 4 + 3 * b ^ 2 * q * R ^ 3 + (3 / 4) * b ^ 2 * q * R ^ 2 + (3 / 8) * b ^ 2 * q + (-9 / 8) * b ^ 2 * R ^ 5 + (-9 / 4) * b ^ 2 * R ^ 4 + (9 / 4) * b ^ 2 * R ^ 2 + (9 / 8) * b ^ 2 * R + (1 / 3) * b * q ^ 5 * R + (-2 / 3) * b * q ^ 5 + -1 * b * q ^ 4 * R ^ 2 + b * q ^ 4 * R + b * q ^ 3 * R ^ 2 + -1 * b * q ^ 3 + (-3 / 4) * b * q ^ 2 * R ^ 4 + (-21 / 4) * b * q ^ 2 * R ^ 3 + (-21 / 4) * b * q ^ 2 * R ^ 2 + (-3 / 4) * b * q ^ 2 * R + (-3 / 16) * b * q * R ^ 5 + (-21 / 8) * b * q * R ^ 4 + (-33 / 8) * b * q * R ^ 3 + (-3 / 2) * b * q * R ^ 2 + (-3 / 16) * b * q * R + (-3 / 8) * b * q + (9 / 8) * b * R ^ 5 + (9 / 4) * b * R ^ 4 + (-9 / 4) * b * R ^ 2 + (-9 / 8) * b * R + (-1 / 3) * q ^ 5 * R + q ^ 4 * R ^ 2 + q ^ 4 * R + (3 / 4) * q ^ 2 * R ^ 4 + (9 / 4) * q ^ 2 * R ^ 3 + (9 / 4) * q ^ 2 * R ^ 2 + (3 / 4) * q ^ 2 * R + (3 / 16) * q * R ^ 5 + (3 / 4) * q * R ^ 4 + (9 / 8) * q * R ^ 3 + (3 / 4) * q * R ^ 2 + (3 / 16) * q * R

def f1_a (a _b _q R : ℝ) : ℝ :=
  6 * a + -6 * R + 6

def f1_b (_a _b _q _R : ℝ) : ℝ :=
  0

def f1_q (_a _b q _R : ℝ) : ℝ :=
  8 * q

def f2_a (a b _q _R : ℝ) : ℝ :=
  2 * a + -1 * b + 1

def f2_b (a b _q _R : ℝ) : ℝ :=
  -1 * a + 2 * b + -2

def f2_q (_a _b _q _R : ℝ) : ℝ :=
  0

def f3_a (a b q R : ℝ) : ℝ :=
  6 * a * b ^ 2 + -6 * a * b * R + 6 * a * R ^ 2 + -6 * a + 6 * b ^ 2 * R + 6 * b ^ 2 + -12 * b * q * R + -6 * b * R ^ 2 + -6 * b * R + 6 * R ^ 3 + 6 * R ^ 2 + -6 * R + -6

def f3_b (a b q R : ℝ) : ℝ :=
  6 * a ^ 2 * b + -3 * a ^ 2 * R + 12 * a * b * R + 12 * a * b + -12 * a * q * R + -6 * a * R ^ 2 + -6 * a * R + 8 * b * q ^ 2 + 6 * b * R ^ 2 + 12 * b * R + 6 * b + 4 * q ^ 2 * R + -12 * q * R ^ 2 + -12 * q * R + -3 * R ^ 3 + -6 * R ^ 2 + -3 * R

def f3_q (a b q R : ℝ) : ℝ :=
  -12 * a * b * R + 8 * b ^ 2 * q + 8 * b * q * R + -12 * b * R ^ 2 + -12 * b * R + 8 * q * R ^ 2 + -8 * q

def h_a (a b q R : ℝ) : ℝ :=
  6 * a ^ 2 * R + -2 * a * b * R + 8 * a * R + 4 * a + 2 * b * q * R + -4 * b * R + -2 * b + -2 * R ^ 3 + 4 * R + 2

def h_b (a _b q R : ℝ) : ℝ :=
  -1 * a ^ 2 * R + 2 * a * q * R + -4 * a * R + -2 * a + 2 * q * R ^ 2 + 2 * q * R + R ^ 3 + -5 * R + -4

def h_q (a b _q R : ℝ) : ℝ :=
  2 * a * b * R + 2 * b * R ^ 2 + 2 * b * R

def k_a (a b _q R : ℝ) : ℝ :=
  -10 * a ^ 4 * R ^ 2 + 5 * a ^ 4 * R + 4 * a ^ 3 * b * R ^ 2 + -8 * a ^ 3 * b * R + -20 * a ^ 3 * R ^ 2 + -4 * a ^ 3 * R + 9 * a ^ 2 * b * R ^ 2 + -15 * a ^ 2 * b * R + -3 * a ^ 2 * b + 3 * a ^ 2 * R ^ 4 + 9 * a ^ 2 * R ^ 3 + -15 * a ^ 2 * R ^ 2 + -27 * a ^ 2 * R + -9 * a ^ 2 + -4 * a * b * R ^ 4 + -6 * a * b * R ^ 3 + 8 * a * b * R ^ 2 + 6 * a * b * R + 8 * a * R ^ 4 + 14 * a * R ^ 3 + -10 * a * R ^ 2 + -26 * a * R + -10 * a + -6 * b * R ^ 4 + -11 * b * R ^ 3 + 6 * b * R ^ 2 + 17 * b * R + 6 * b + R ^ 6 + 2 * R ^ 5 + R ^ 4 + -2 * R ^ 2 + -4 * R + -2

def k_b (a _b _q R : ℝ) : ℝ :=
  a ^ 4 * R ^ 2 + -2 * a ^ 4 * R + 3 * a ^ 3 * R ^ 2 + -5 * a ^ 3 * R + -1 * a ^ 3 + -2 * a ^ 2 * R ^ 4 + -3 * a ^ 2 * R ^ 3 + 4 * a ^ 2 * R ^ 2 + 3 * a ^ 2 * R + -6 * a * R ^ 4 + -11 * a * R ^ 3 + 6 * a * R ^ 2 + 17 * a * R + 6 * a + R ^ 6 + -1 * R ^ 5 + -8 * R ^ 4 + -6 * R ^ 3 + 7 * R ^ 2 + 11 * R + 4

def k_q (_a _b _q _R : ℝ) : ℝ :=
  0

theorem incidence_elimination (a b q R : ℝ) :
    f3 a b q R = U a b q R*f1 a b q R + V a b q R*f2 a b q R - 6*h a b q R := by
  dsimp [f3, U, f1, V, f2, h]
  ring

theorem resultant_q_identity (a b q R : ℝ) :
    resq a b q R = (H1 a b q R)^2*f1 a b q R - 4*h a b q R*Kq a b q R := by
  dsimp [resq, H1, f1, h, Kq]
  ring

theorem resultant_q_division (a b q R : ℝ) :
    resq a b q R = Jc a b q R*f2 a b q R + 16*k a b q R := by
  dsimp [resq, Jc, f2, k]
  ring

theorem resultant_b_identity (a b q R : ℝ) :
    F a b q R = (L a b q R)^2*f2 a b q R - k a b q R*K a b q R := by
  dsimp [F, L, f2, k, K]
  ring

theorem linear_eliminants (a b q R : ℝ) :
    h a b q R = H1 a b q R*q + H0 a b q R ∧
    k a b q R = L a b q R*b + M a b q R := by
  constructor <;> dsimp [h,H1,H0,k,L,M] <;> ring

theorem h1_formula (a b q R : ℝ) : H1 a b q R = 2*R*b*(R+a+1) := by
  dsimp [H1]
  ring

theorem incidence_implies_eliminants {a b q R : ℝ}
    (h1 : f1 a b q R = 0) (h2 : f2 a b q R = 0) (h3 : f3 a b q R = 0) :
    h a b q R = 0 ∧ k a b q R = 0 ∧ F a b q R = 0 := by
  have hh : h a b q R = 0 := by
    have he := incidence_elimination a b q R
    rw [h1,h2,h3] at he
    linarith
  have hk : k a b q R = 0 := by
    have he := resultant_q_identity a b q R
    have hd := resultant_q_division a b q R
    rw [h1,hh] at he
    rw [h2] at hd
    nlinarith only [he,hd]
  refine ⟨hh,hk,?_⟩
  rw [resultant_b_identity, h2, hk]
  ring

theorem jacobian_stationarity_identity (a b q R : ℝ) :
    chartT a q R*jacobian a b q R + 32*stationarityCondition a b q R +
      8*R*(2*b-2-a)*q*f3 a b q R = 0 := by
  dsimp [chartT,chartX,jacobian,stationarityCondition,f3]
  ring

theorem jacobian_formula (a b q R : ℝ) : jacobian a b q R =
    f1_a a b q R*f2_b a b q R*f3_q a b q R +
      f1_q a b q R*(f2_a a b q R*f3_b a b q R-f2_b a b q R*f3_a a b q R) := by
  dsimp [jacobian,f1_a,f2_b,f3_q,f1_q,f2_a,f3_b,f3_a]
  ring

theorem gradient3_a {a b q R : ℝ}
    (h2 : f2 a b q R = 0) :
    f3_a a b q R - U a b q R*f1_a a b q R - V a b q R*f2_a a b q R + 6*h_a a b q R = 0 := by
  dsimp [f3_a, U, f1_a, V, f2_a, h_a, f2] at *
  linear_combination (12 * R) * h2

theorem gradient3_b {a b q R : ℝ}
    (h1 : f1 a b q R = 0) :
    f3_b a b q R - U a b q R*f1_b a b q R - V a b q R*f2_b a b q R + 6*h_b a b q R = 0 := by
  dsimp [f3_b, U, f1_b, V, f2_b, h_b, f1] at *
  linear_combination (2 * b + R) * h1

theorem gradient3_q {a b q R : ℝ} :
    f3_q a b q R - U a b q R*f1_q a b q R - V a b q R*f2_q a b q R + 6*h_q a b q R = 0 := by
  dsimp [f3_q, U, f1_q, V, f2_q, h_q] at *
  ring

theorem gradientk_a {a b q R : ℝ}
    (h1 : f1 a b q R = 0)
    (hh : h a b q R = 0)
    (h2 : f2 a b q R = 0) :
    16*k_a a b q R - (H1 a b q R)^2*f1_a a b q R + 4*Kq a b q R*h_a a b q R + Jc a b q R*f2_a a b q R = 0 := by
  dsimp [k_a, H1, f1_a, Kq, h_a, Jc, f2_a, f1, h, f2] at *
  linear_combination (8 * a * b ^ 2 * R ^ 2 + 8 * b ^ 2 * R ^ 3 + 8 * b ^ 2 * R ^ 2) * h1 + (24 * a ^ 2 * R + -8 * a * b * R + 32 * a * R + 16 * a + -8 * b * q * R + -16 * b * R + -8 * b + -8 * R ^ 3 + 16 * R + 8) * hh + (-64 * a ^ 3 * R ^ 2 + -240 * a ^ 2 * R ^ 2 + -48 * a ^ 2 * R + 64 * a * R ^ 4 + -256 * a * R ^ 2 + -192 * a * R + -32 * a + 80 * R ^ 4 + 112 * R ^ 3 + -112 * R ^ 2 + -208 * R + -64) * h2

theorem gradientk_b {a b q R : ℝ}
    (h1 : f1 a b q R = 0)
    (hh : h a b q R = 0) :
    16*k_b a b q R - (H1 a b q R)^2*f1_b a b q R + 4*Kq a b q R*h_b a b q R + Jc a b q R*f2_b a b q R = 0 := by
  dsimp [k_b, H1, f1_b, Kq, h_b, Jc, f2_b, f1, h] at *
  linear_combination (8 * a ^ 2 * b * R ^ 2 + 16 * a * b * R ^ 3 + 16 * a * b * R ^ 2 + 8 * b * R ^ 4 + 16 * b * R ^ 3 + 8 * b * R ^ 2) * h1 + (-4 * a ^ 2 * R + -8 * a * q * R + -16 * a * R + -8 * a + -8 * q * R ^ 2 + -8 * q * R + 4 * R ^ 3 + -20 * R + -16) * hh

theorem gradientk_q {a b q R : ℝ}
    (hh : h a b q R = 0) :
    16*k_q a b q R - (H1 a b q R)^2*f1_q a b q R + 4*Kq a b q R*h_q a b q R + Jc a b q R*f2_q a b q R = 0 := by
  dsimp [k_q, H1, f1_q, Kq, h_q, Jc, f2_q, h] at *
  linear_combination (-8 * a * b * R + -8 * b * R ^ 2 + -8 * b * R) * hh

theorem gradientF_a {a b q R : ℝ}
    (h2 : f2 a b q R = 0)
    (hk : k a b q R = 0) :
    Fa a b q R - (L a b q R)^2*f2_a a b q R + K a b q R*k_a a b q R = 0 := by
  dsimp [Fa, L, f2_a, K, k_a, f2, k] at *
  linear_combination (8 * a ^ 7 * R ^ 4 + -32 * a ^ 7 * R ^ 3 + 32 * a ^ 7 * R ^ 2 + 42 * a ^ 6 * R ^ 4 + -154 * a ^ 6 * R ^ 3 + 126 * a ^ 6 * R ^ 2 + 28 * a ^ 6 * R + -24 * a ^ 5 * R ^ 6 + 12 * a ^ 5 * R ^ 5 + 174 * a ^ 5 * R ^ 4 + -240 * a ^ 5 * R ^ 3 + 42 * a ^ 5 * R ^ 2 + 60 * a ^ 5 * R + 6 * a ^ 5 + -120 * a ^ 4 * R ^ 6 + 20 * a ^ 4 * R ^ 5 + 570 * a ^ 4 * R ^ 4 + -30 * a ^ 4 * R ^ 3 + -470 * a ^ 4 * R ^ 2 + -150 * a ^ 4 * R + 24 * a ^ 3 * R ^ 8 + 24 * a ^ 3 * R ^ 7 + -220 * a ^ 3 * R ^ 6 + -88 * a ^ 3 * R ^ 5 + 776 * a ^ 3 * R ^ 4 + 328 * a ^ 3 * R ^ 3 + -692 * a ^ 3 * R ^ 2 + -440 * a ^ 3 * R + -48 * a ^ 3 + 90 * a ^ 2 * R ^ 8 + 192 * a ^ 2 * R ^ 7 + -138 * a ^ 2 * R ^ 6 + -546 * a ^ 2 * R ^ 5 + -78 * a ^ 2 * R ^ 4 + 432 * a ^ 2 * R ^ 3 + 150 * a ^ 2 * R ^ 2 + -78 * a ^ 2 * R + -24 * a ^ 2 + -8 * a * R ^ 10 + -4 * a * R ^ 9 + 164 * a * R ^ 8 + 404 * a * R ^ 7 + -26 * a * R ^ 6 + -1036 * a * R ^ 5 + -944 * a * R ^ 4 + 356 * a * R ^ 3 + 918 * a * R ^ 2 + 456 * a * R + 72 * a + -12 * R ^ 10 + -10 * R ^ 9 + 130 * R ^ 8 + 270 * R ^ 7 + -70 * R ^ 6 + -642 * R ^ 5 + -506 * R ^ 4 + 210 * R ^ 3 + 506 * R ^ 2 + 268 * R + 48) * h2 + (-5 * a ^ 4 * R ^ 2 + -5 * a ^ 4 * R + -4 * a ^ 3 * b * R ^ 2 + 8 * a ^ 3 * b * R + -40 * a ^ 3 * R + -4 * a ^ 3 + -9 * a ^ 2 * b * R ^ 2 + 15 * a ^ 2 * b * R + 3 * a ^ 2 * b + -3 * a ^ 2 * R ^ 4 + 15 * a ^ 2 * R ^ 2 + -48 * a ^ 2 * R + -15 * a ^ 2 + 4 * a * b * R ^ 4 + 6 * a * b * R ^ 3 + -8 * a * b * R ^ 2 + -6 * a * b * R + -12 * a * R ^ 4 + -20 * a * R ^ 3 + 18 * a * R ^ 2 + 20 * a * R + 2 * a + 6 * b * R ^ 4 + 11 * b * R ^ 3 + -6 * b * R ^ 2 + -17 * b * R + -6 * b + 2 * R ^ 6 + R ^ 5 + -19 * R ^ 4 + -28 * R ^ 3 + 17 * R ^ 2 + 41 * R + 14) * hk

theorem gradientF_b {a b q R : ℝ}
    (hk : k a b q R = 0) :
    (0 : ℝ) - (L a b q R)^2*f2_b a b q R + K a b q R*k_b a b q R = 0 := by
  dsimp [L, f2_b, K, k_b, k] at *
  linear_combination (-1 * a ^ 4 * R ^ 2 + 2 * a ^ 4 * R + -3 * a ^ 3 * R ^ 2 + 5 * a ^ 3 * R + a ^ 3 + 2 * a ^ 2 * R ^ 4 + 3 * a ^ 2 * R ^ 3 + -4 * a ^ 2 * R ^ 2 + -3 * a ^ 2 * R + 6 * a * R ^ 4 + 11 * a * R ^ 3 + -6 * a * R ^ 2 + -17 * a * R + -6 * a + -1 * R ^ 6 + R ^ 5 + 8 * R ^ 4 + 6 * R ^ 3 + -7 * R ^ 2 + -11 * R + -4) * hk

theorem F_and_Fa_of_singular {a b q R : ℝ}
    (hf1 : f1 a b q R = 0) (hf2 : f2 a b q R = 0) (hf3 : f3 a b q R = 0)
    (hjac : jacobian a b q R = 0)
    (hL : L a b q R ≠ 0) (hH1 : H1 a b q R ≠ 0) :
    F a b q R = 0 ∧ Fa a b q R = 0 := by
  obtain ⟨hh,hk,hF⟩ := incidence_implies_eliminants hf1 hf2 hf3
  refine ⟨hF,?_⟩
  have g3a := gradient3_a (a:=a) (b:=b) (q:=q) (R:=R) hf2
  have g3b := gradient3_b (a:=a) (b:=b) (q:=q) (R:=R) hf1
  have g3q := gradient3_q (a:=a) (b:=b) (q:=q) (R:=R)
  have gka := gradientk_a (a:=a) (b:=b) (q:=q) (R:=R) hf1 hh hf2
  have gkb := gradientk_b (a:=a) (b:=b) (q:=q) (R:=R) hf1 hh
  have gkq := gradientk_q (a:=a) (b:=b) (q:=q) (R:=R) hh
  have gFa := gradientF_a (a:=a) (b:=b) (q:=q) (R:=R) hf2 hk
  have gFb := gradientF_b (a:=a) (b:=b) (q:=q) (R:=R) hk
  have hs : f1_b a b q R = 0 ∧ f2_q a b q R = 0 ∧
      k_b a b q R = L a b q R ∧ k_q a b q R = 0 ∧
      h_q a b q R = H1 a b q R := by
    dsimp [f1_b,f2_q,k_b,L,k_q,h_q,H1]
    constructor; rfl
    constructor; rfl
    constructor; ring
    constructor; rfl
    ring
  simp only [hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2,
    mul_zero,sub_zero] at g3b g3q gkb gkq gFb
  let D1 := H1 a b q R*f1_a a b q R*f2_b a b q R +
    f1_q a b q R*(f2_a a b q R*h_b a b q R-f2_b a b q R*h_a a b q R)
  let D2 := H1 a b q R*(k_a a b q R*f2_b a b q R-L a b q R*f2_a a b q R)
  have hd1 : jacobian a b q R + 6*D1 = 0 := by
    rw [jacobian_formula]
    dsimp [D1]
    linear_combination (f1_a a b q R*f2_b a b q R)*g3q +
      (f1_q a b q R*f2_a a b q R)*g3b -
      (f1_q a b q R*f2_b a b q R)*g3a
  have hD1 : D1 = 0 := by nlinarith only [hjac,hd1]
  have hd2 : 16*D2 - (H1 a b q R)^2*D1 = 0 := by
    dsimp [D1,D2]
    linear_combination (H1 a b q R*f2_b a b q R)*gka -
      (H1 a b q R*f2_a a b q R)*gkb -
      (h_a a b q R*f2_b a b q R-h_b a b q R*f2_a a b q R)*gkq
  have hD2 : D2 = 0 := by rw [hD1, mul_zero, sub_zero] at hd2; linarith
  have hFb : L a b q R*f2_b a b q R-K a b q R = 0 := by
    have hm : L a b q R*(L a b q R*f2_b a b q R-K a b q R) = 0 := by
      linear_combination -gFb
    exact (mul_eq_zero.mp hm).resolve_left hL
  have hfinal : H1 a b q R*Fa a b q R = 0 := by
    dsimp [D2] at hD2
    linear_combination -(L a b q R)*hD2 +
      (H1 a b q R*k_a a b q R)*hFb + (H1 a b q R)*gFa
  exact (mul_eq_zero.mp hfinal).resolve_left hH1

end
end DiskCovering.N12.Root.RootBridge
