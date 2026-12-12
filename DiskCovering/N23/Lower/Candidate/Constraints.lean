module

public import DiskCovering.N23.Lower.Candidate.Input
public import DiskCovering.Geometry.Basic.GeneralPosition
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

/-! The literal 38 critical squared-radius functions from the offline certificate generator.
This module has no Root or Upper dependency. It is the common target for
the four-parameter contact chart and the exact multiplier reconstruction. -/
namespace DiskCovering.N23.Lower.Candidate.Constraints
open Geometry.Basic (sqNorm vsub)
open scoped BigOperators
noncomputable section

abbrev Position := Fin 45 → ℝ
abbrev Constraint := Fin 38
abbrev Extended := Fin 46

/-- The only removed coordinate is y of the positive-axis centre 2. -/
def sourceCoordinate (j : Fin 45) : Fin 46 :=
  ⟨if j.val < 5 then j.val else j.val+1, by split_ifs <;> omega⟩

def coordinate (x : Position) (j : Fin 46) : ℝ :=
  if h : j.val < 5 then x ⟨j.val, by omega⟩ else
  if h : j.val = 5 then 0 else x ⟨j.val-1, by omega⟩

def centers (x : Position) (i : Fin 23) : Point :=
  (coordinate x ⟨2*i.val, by omega⟩, coordinate x ⟨2*i.val+1, by omega⟩)

def flatten (p : Fin 23 → Point) (j : Fin 45) : ℝ :=
  let k := sourceCoordinate j
  if k.val % 2 = 0 then (p ⟨k.val/2, by omega⟩).1
  else (p ⟨k.val/2, by omega⟩).2

def triangle (a b c : Point) : ℝ :=
  let u := vsub b a
  let v := vsub c a
  sqNorm u*sqNorm v*sqNorm (vsub u v)/(4*(u.1*v.2-u.2*v.1)^2)

def boundary (a b : Point) : ℝ :=
  let d := vsub b a
  let h := (sqNorm b-sqNorm a)/2
  let D := sqNorm d
  1+(sqNorm a+sqNorm b)/2-2*h*h/D-
    2*(a.1*b.2-a.2*b.1)*Real.sqrt (D-h*h)/D

def faceValue (p : Fin 23 → Point) (i : Fin 23) : ℝ :=
  let f := DiskCovering.N23.Lower.Candidate.Input.activeFaces[i.val]!
  triangle (p f.1) (p f.2.1) (p f.2.2)

def outerValue (p : Fin 23 → Point) (i : Fin 15) : ℝ :=
  boundary (p DiskCovering.N23.Lower.Candidate.Input.boundaryCenters[i.val]!)
    (p DiskCovering.N23.Lower.Candidate.Input.boundaryCenters[(i.val+1)%15]!)

def valueAt (p : Fin 23 → Point) (k : Constraint) : ℝ :=
  if h : k.val < 23 then faceValue p ⟨k.val,h⟩
  else outerValue p ⟨k.val-23, by omega⟩

def value (x : Position) (k : Constraint) : ℝ := valueAt (centers x) k

def jacobian (x : Position) (k : Constraint) (j : Fin 45) : ℝ :=
  fderiv ℝ (fun y => value y k) x (Pi.single j 1)

/-- Exactly the 46-by-38 normalized transpose in the original verifier. -/
def augmented (x : Position) (i : Extended) (k : Constraint) : ℝ :=
  if h : i.val < 45 then jacobian x k ⟨i.val,h⟩ else 1

def target (i : Extended) : ℝ := if i.val = 45 then 1 else 0

def tangent (v : Position) (i : Extended) : ℝ :=
  if h : i.val < 45 then v ⟨i.val,h⟩ else 0

theorem tangent_last (v : Position) : tangent v 45 = 0 := by simp [tangent]

theorem normalization (x : Position) (w : Constraint → ℝ)
    (h : ∀ i, ∑ k, augmented x i k*w k = target i) : ∑ k, w k = 1 := by
  simpa [augmented, target] using h 45

theorem stationarity (x : Position) (w : Constraint → ℝ)
    (h : ∀ i, ∑ k, augmented x i k*w k = target i) (j : Fin 45) :
    ∑ k, jacobian x k j*w k = 0 := by
  have hj : j.val ≠ 45 := by omega
  simpa [augmented, target, j.isLt, hj] using h ⟨j.val, by omega⟩

end
end DiskCovering.N23.Lower.Candidate.Constraints
