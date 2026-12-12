module

public import DiskCovering.N15.Root.System
public import DiskCovering.N15.Lower.Candidate.DiagonalDominance
public import DiskCovering.Exact.Certificate.CompactData

@[expose] public section

/-! Direct interval certification of the actual augmented stress matrix.

Enclose each of the 148 root coordinates by its rounded integer ± 2 at scale 10^15, evaluate
H on that complete box, and check R^T H R by strict interval diagonal
dominance. The original Rnum is used without changing any column.
-/

namespace DiskCovering.N15.Lower.Candidate

open scoped BigOperators Matrix
open Exact.Matrix.FiniteQuadraticForm

def stressScale : Int := 10^15

structure StressCertificate where
  rounded : Array Int
  transform : Array Int
  deriving Repr, DecidableEq

def StressCertificate.value (c : StressCertificate) (i : Nat) : Int :=
  c.rounded[i]?.getD 0

def StressCertificate.input (c : StressCertificate) (i : Nat) : IntInterval :=
  if i < 148 then ⟨c.value i-2,c.value i+2⟩ else .point 0

def rootValue (z : Root.Vector) (i : Nat) : ℝ := Root.extend z i

def StressCertificate.Contains (c : StressCertificate) (z : Root.Vector) : Prop :=
  ∀ i : Fin 148,(c.input i.val).Contains ((stressScale : ℝ)*z i)

theorem StressCertificate.input_sound {c : StressCertificate} {z : Root.Vector}
    (hz : c.Contains z) (i : Nat) :
    (c.input i).Contains ((stressScale : ℝ)*rootValue z i) := by
  by_cases hi : i < 148
  · simpa only [rootValue,Root.extend,hi,dite_eq_left] using hz ⟨i,hi⟩
  · simp [StressCertificate.input,rootValue,Root.extend,hi,IntInterval.point,IntInterval.Contains]

def rod (e : Fin 61) : Nat × Nat := Root.dataEdges.getD e.val (0,0)

def incidence (e : Fin 61) (i : Fin 76) : Int :=
  (if (rod e).1 = i.val/2+1 then 1 else 0) -
  (if (rod e).2 = i.val/2+1 then 1 else 0)

def coordBound (c : StressCertificate) (v d : Nat) : IntInterval :=
  if v = 0 then .point (if d = 0 then stressScale else 0)
  else c.input (2*(v-1)+d)

noncomputable def rootCoord (z : Root.Vector) (v d : Nat) : ℝ :=
  if v = 0 then (if d = 0 then 1 else 0)
  else rootValue z (2*(v-1)+d)

theorem coordBound_sound {c : StressCertificate} {z : Root.Vector}
    (hz : c.Contains z) (v d : Nat) :
    (coordBound c v d).Contains ((stressScale : ℝ)*rootCoord z v d) := by
  by_cases hv : v = 0
  · by_cases hd : d = 0 <;>
      simp [coordBound,rootCoord,hv,hd,IntInterval.point,IntInterval.Contains]
  · simpa only [coordBound,rootCoord,hv,ite_false] using StressCertificate.input_sound hz (2*(v-1)+d)

def derivativeBound (c : StressCertificate) (k : Fin 71) (i : Fin 76) : IntInterval :=
  if hk : k.val < 61 then
    ((coordBound c (rod ⟨k.val,hk⟩).1 (i.val%2)).sub
      (coordBound c (rod ⟨k.val,hk⟩).2 (i.val%2))).scale
        (2*incidence ⟨k.val,hk⟩ i)
  else if i.val/2 = k.val-61 then
    (coordBound c (k.val-61+1) (i.val%2)).scale 2
  else .point 0

noncomputable def derivativeRow (z : Root.Vector) (k : Fin 71) (i : Fin 76) : ℝ :=
  if hk : k.val < 61 then
    (rootCoord z (rod ⟨k.val,hk⟩).1 (i.val%2)-
      rootCoord z (rod ⟨k.val,hk⟩).2 (i.val%2)) *
      (2*(incidence ⟨k.val,hk⟩ i : ℝ))
  else if i.val/2 = k.val-61 then
    2*rootCoord z (k.val-61+1) (i.val%2)
  else 0

theorem derivativeBound_sound {c : StressCertificate} {z : Root.Vector}
    (hz : c.Contains z) (k : Fin 71) (i : Fin 76) :
    (derivativeBound c k i).Contains ((stressScale : ℝ)*derivativeRow z k i) := by
  unfold derivativeBound derivativeRow
  split
  · have hs := IntInterval.sub_sound
      (coordBound_sound hz (rod ⟨k.val,‹k.val<61›⟩).1 (i.val%2))
      (coordBound_sound hz (rod ⟨k.val,‹k.val<61›⟩).2 (i.val%2))
    have h := IntInterval.scale_sound hs (2*incidence ⟨k.val,‹k.val<61›⟩ i)
    convert h using 1; push_cast; ring
  · split
    · have h := IntInterval.scale_sound
        (coordBound_sound hz (k.val-61+1) (i.val%2)) 2
      convert h using 1; push_cast; ring
    · simp [IntInterval.point,IntInterval.Contains]

def diagonalWeightBound (c : StressCertificate) (k : Fin 71) : IntInterval :=
  if k.val < 61 then (c.input (77+k.val)).mul (c.input (77+k.val))
  else .point ((125*10^11 : Int)^2)

noncomputable def diagonalWeight (z : Root.Vector) (k : Fin 71) : ℝ :=
  if k.val < 61 then (rootValue z (77+k.val))^2 else (1/80 : ℝ)^2

theorem diagonalWeightBound_sound {c : StressCertificate} {z : Root.Vector}
    (hz : c.Contains z) (k : Fin 71) :
    (diagonalWeightBound c k).Contains ((stressScale : ℝ)^2*diagonalWeight z k) := by
  unfold diagonalWeightBound diagonalWeight
  split
  · have h := IntInterval.mul_sound (StressCertificate.input_sound hz (77+k.val))
      (StressCertificate.input_sound hz (77+k.val))
    convert h using 1; ring
  · norm_num [stressScale,IntInterval.point,IntInterval.Contains]

def laplacianBound (c : StressCertificate) (i j : Fin 76) : IntInterval :=
  (IntInterval.sum (fun e : Fin 61 =>
    (c.input (77+e.val)).scale
      (if i.val%2 = j.val%2 then incidence e i*incidence e j else 0))).add
    (if i = j ∧ i.val < 20 then c.input (138+i.val/2) else .point 0)

noncomputable def laplacian (z : Root.Vector) (i j : Fin 76) : ℝ :=
  (∑ e : Fin 61,rootValue z (77+e.val)*
    (if i.val%2 = j.val%2 then (incidence e i : ℝ)*(incidence e j : ℝ) else 0)) +
    (if i = j ∧ i.val < 20 then rootValue z (138+i.val/2) else 0)

theorem laplacianBound_sound {c : StressCertificate} {z : Root.Vector}
    (hz : c.Contains z) (i j : Fin 76) :
    (laplacianBound c i j).Contains ((stressScale : ℝ)*laplacian z i j) := by
  have hterms (e : Fin 61) := IntInterval.scale_sound (StressCertificate.input_sound hz (77+e.val))
    (if i.val%2 = j.val%2 then incidence e i*incidence e j else 0)
  have hsum := IntInterval.sum_sound hterms
  have hdiag :
      (if i = j ∧ i.val<20 then c.input (138+i.val/2) else IntInterval.point 0).Contains
      ((stressScale : ℝ)*(if i = j ∧ i.val<20 then rootValue z (138+i.val/2) else 0)) := by
    split
    · exact StressCertificate.input_sound hz _
    · simp [IntInterval.point,IntInterval.Contains]
  have h := IntInterval.add_sound hsum hdiag
  unfold laplacianBound laplacian
  convert h using 1
  simp only [mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> push_cast <;> ring

def stressBound (c : StressCertificate) (i j : Fin 76) : IntInterval :=
  (((laplacianBound c i j).scale (stressScale^3)).add
    ((IntInterval.sum (fun k : Fin 71 =>
      (diagonalWeightBound c k).mul
        ((derivativeBound c k i).mul (derivativeBound c k j)))).scale 300)).sub
    (.point (if i = j ∧ i.val<20 then 18*10^56 else 0))

noncomputable def stressMatrix (z : Root.Vector) (i j : Fin 76) : ℝ :=
  laplacian z i j +
    300*(∑ k : Fin 71,diagonalWeight z k*derivativeRow z k i*derivativeRow z k j) -
    (if i = j ∧ i.val<20 then (9/5000 : ℝ) else 0)

theorem stressBound_sound {c : StressCertificate} {z : Root.Vector}
    (hz : c.Contains z) (i j : Fin 76) :
    (stressBound c i j).Contains ((stressScale : ℝ)^4*stressMatrix z i j) := by
  have hM := IntInterval.scale_sound (laplacianBound_sound hz i j) (stressScale^3)
  have hterms (k : Fin 71) := IntInterval.mul_sound
    (diagonalWeightBound_sound hz k)
    (IntInterval.mul_sound (derivativeBound_sound hz k i) (derivativeBound_sound hz k j))
  have hA := IntInterval.scale_sound (IntInterval.sum_sound hterms) 300
  have hP := IntInterval.point_sound
    (if i = j ∧ i.val<20 then (18*10^56 : Int) else 0)
  have h := IntInterval.sub_sound (IntInterval.add_sound hM hA) hP
  unfold stressBound stressMatrix
  convert h using 1
  simp only [mul_sub,mul_add,Finset.mul_sum,Int.cast_pow]
  congr 1
  · congr 1
    · ring
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      norm_num
      ring
  · split_ifs <;> norm_num [stressScale]

def transformEntry (c : StressCertificate) (i j : Fin 76) : Int :=
  c.transform[i.val*76+j.val]?.getD 0

def matrixStore (f : Fin 76 → Fin 76 → IntInterval) : Array (Array IntInterval) :=
  Array.ofFn (fun i => Array.ofFn (f i))

def stored (a : Array (Array IntInterval)) (i j : Fin 76) : IntInterval :=
  (a[i.val]?.getD #[])[j.val]?.getD (.point 0)

theorem stored_matrixStore (f : Fin 76 → Fin 76 → IntInterval) (i j : Fin 76) :
    stored (matrixStore f) i j = f i j := by
  simp [stored,matrixStore,i.isLt,j.isLt]

def rightStore (c : StressCertificate) : Array (Array IntInterval) :=
  let H := matrixStore (stressBound c)
  matrixStore (fun i j => IntInterval.sum (fun k : Fin 76 =>
    (stored H i k).scale (transformEntry c k j)))

def congruenceStore (c : StressCertificate) : Array (Array IntInterval) :=
  let HR := rightStore c
  matrixStore (fun i j => IntInterval.sum (fun k : Fin 76 =>
    (stored HR k j).scale (transformEntry c k i)))

theorem congruenceStore_sound {c : StressCertificate} {z : Root.Vector}
    (hz : c.Contains z) (i j : Fin 76) :
    (stored (congruenceStore c) i j).Contains
      (congruence (fun k l => (transformEntry c k l : ℝ))
        (fun k l => (stressScale : ℝ)^4*stressMatrix z k l) i j) := by
  have hright (k l : Fin 76) : (stored (rightStore c) k l).Contains
      (∑ v : Fin 76,((stressScale : ℝ)^4*stressMatrix z k v)*
        (transformEntry c v l : ℝ)) := by
    simp only [rightStore,stored_matrixStore]
    apply IntInterval.sum_sound
    intro v
    exact IntInterval.scale_sound (stressBound_sound hz k v) _
  simp only [congruenceStore,stored_matrixStore]
  have h := IntInterval.sum_sound (fun k : Fin 76 =>
    IntInterval.scale_sound (hright k j) (transformEntry c k i))
  convert h using 1
  unfold congruence
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring

def stressCheck (c : StressCertificate) : Bool :=
  decide (c.rounded.size = 148 ∧ c.transform.size = 5776 ∧ Root.dataEdges.length = 61) &&
  upperInvertibleCheck (transformEntry c) &&
  (let C := congruenceStore c
   dominanceCheck (fun i j => stored C i j))

/-- A single finite gate proves coercivity on every root in the complete
rounded 148-variable box, not only at the numerical midpoint. -/
theorem stressCheck_sound {c : StressCertificate} (hc : stressCheck c = true)
    {z : Root.Vector} (hz : c.Contains z) (d : Fin 76 → ℝ) (hd : d ≠ 0) :
    0 < quad (stressMatrix z) d := by
  simp only [stressCheck,Bool.and_eq_true_iff] at hc
  have h := coercive_of_congruence (transformEntry c)
    (fun k l => (stressScale : ℝ)^4*stressMatrix z k l)
    (stored (congruenceStore c)) hc.1.2 hc.2
    (congruenceStore_sound hz) d hd
  have heq : quad (fun k l => (stressScale : ℝ)^4*stressMatrix z k l) d =
      (stressScale : ℝ)^4*quad (stressMatrix z) d := by
    simp only [quad,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq] at h
  exact (mul_pos_iff_of_pos_left (by norm_num [stressScale] :
    0 < (stressScale : ℝ)^4)).mp h

end DiskCovering.N15.Lower.Candidate
