module

public import DiskCovering.N29.Lower.B18.PortMultiplicity
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed
open Geometry.Basic (dot dot_self length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open Geometry.Radial (sqDist_swap)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

def doubled (B : Finset (Fin 9)) (i : Fin 9) : Bool := decide (i∈B ∨ slot i 8∈B)
def scale (B : Finset (Fin 9)) (i : Fin 9) : ℕ := if doubled B i then 2 else 1
def endpoints (B : Finset (Fin 9)) (y w : Fin 9→Point) (i : Fin 9) : Point :=
  if doubled B i then y i else w i
def half (b : Bool) (v : ℝ) := if b then Real.arcsin (2/v) else step v

/-- The same actual shell walk computes the winding of either choice of
endpoints. The center of the common half-plane can vary from face to face. -/
theorem same_walk (s w z : Fin 9→Point) (sides : ∀ i,0<dot (w i) (s i) ∧
      0<dot (w i) (s (finRotate 9 i)) ∧ 0<dot (w i) (z i))
    (join : ∀ i,0<dot (s i) (z i) ∧ 0<dot (s (finRotate 9 i)) (z i))
    (pos : ∀ i,0<length (s i)) :
    (∑ i,turn z i)=∑ i,Geometry.Basic.SignedAngle.value (s i) (s (finRotate 9 i)) := by
  let l (i : Fin 9) := Geometry.Basic.SignedAngle.value (s i) (z i)
  let h (i : Fin 9) := Geometry.Basic.SignedAngle.value (z i) (s (finRotate 9 i))
  have S (i) : l i+h i=Geometry.Basic.SignedAngle.value (s i) (s (finRotate 9 i)) :=
    Geometry.Basic.SignedAngle.value_add_of_halfPlane (sides i).1 (sides i).2.2 (sides i).2.1
  have Z (i) : h i+l (finRotate 9 i)=turn z i :=
    Geometry.Basic.SignedAngle.value_add_of_halfPlane (join i).2
      (show 0<dot (s (finRotate 9 i)) (s (finRotate 9 i)) by rw [dot_self,←length_sq]; exact sq_pos_of_pos (pos _))
      (join _).1
  simp_rw [←S,←Z]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Equiv.sum_comp,add_comm]

theorem two_rods {u w y : Point} {r : ℝ} (hr : 0≤r) (a : sqDist u w≤r^2) (b : sqDist y w≤r^2) :
    sqDist u y≤(2*r)^2 := by
  have A := length_le_radius_of_sqDist_le hr a
  have B := length_le_radius_of_sqDist_le hr b
  have T := length_vsub_triangle u w y
  rw [length_vsub_swap w y] at T
  have h : length (vsub u y)≤2*r := by linarith
  calc sqDist u y = length (vsub u y)^2 := by simpa only [sqDist,sqNorm,vsub] using (length_sq (vsub u y)).symm
       _ ≤ _ := pow_le_pow_left₀ (length_nonneg _) h 2

/-- The original nine-row mixed network. A repeated provider is its actual
disk center at both slots; every singleton stays at its own outside face
witness. The rods to both neighbouring shell centers and both cone signs
are for precisely these selected points. -/
theorem follow (B : Finset (Fin 9)) (s y w : Fin 9→Point) {r : ℝ}
    (hr : 0<r) (qr : (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)*r≤1) (near : ∀ i,r<length (s i))
    (far : ∀ i,2*r<length (y i)) (wind : (∑ i,turn w i)=2*Real.pi)
    (Y : ∀ i,sqDist (y i) (w i)≤r^2)
    (S : ∀ i,sqDist (s i) (w i)≤r^2 ∧ sqDist (s (finRotate 9 i)) (w i)≤r^2)
    (rad : ∀ i,(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤radial (y i)) :
    let z := endpoints B y w
    (∑ i,turn z i)=2*Real.pi ∧ (∀ i,0<length (z i)) ∧
    (∀ i,sqDist (s i) (z i)≤((scale B i:ℝ)*r)^2 ∧ sqDist (s (finRotate 9 i)) (z i)≤((scale B i:ℝ)*r)^2) ∧
    ∀ i,|turn z i|≤half (doubled B i) (radial (y i))+half (doubled B (finRotate 9 i)) (radial (y (finRotate 9 i))) := by
  intro z
  have qp : 0<(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) := by norm_num [DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q]
  have reach (i) : length (y i)≤r+length (w i) := by
    have t := length_vsub_triangle (y i) (w i) (0,0)
    rw [length_vsub_zero,length_vsub_zero] at t
    linarith only [t,length_le_radius_of_sqDist_le hr.le (Y i)]
  have farW (i) : r<length (w i) := by linarith only [reach i,far i]
  have sf (i) : 0<length (s i) := hr.trans (near i)
  have Zfar (i) : (scale B i:ℝ)*r<length (z i) := by
    cases b : doubled B i
    · simpa [z,endpoints,scale,b] using farW i
    · simpa [z,endpoints,scale,b] using far i
  have scalePos (i) : 0≤(scale B i:ℝ)*r := mul_nonneg (Nat.cast_nonneg _) hr.le
  have zp (i) : 0<length (z i) := (scalePos i).trans_lt (Zfar i)
  have hit (i) : sqDist (s i) (z i)≤((scale B i:ℝ)*r)^2 ∧
      sqDist (s (finRotate 9 i)) (z i)≤((scale B i:ℝ)*r)^2 := by
    cases b : doubled B i
    · simpa [z,endpoints,scale,b] using S i
    · simpa [z,endpoints,scale,b] using And.intro (two_rods hr.le (S i).1 (Y i)) (two_rods hr.le (S i).2 (Y i))
  have shell (i) : 0<dot (w i) (s i) ∧ 0<dot (w i) (s (finRotate 9 i)) := by
    exact ⟨Geometry.Basic.SignedAngle.dot_pos_of_common_disk hr.le (near i) (by rw [sqDist_swap]; exact (S i).1),
      Geometry.Basic.SignedAngle.dot_pos_of_common_disk hr.le (near _) (by rw [sqDist_swap]; exact (S i).2)⟩
  have centre (i) : 0<dot (w i) (w i) := by rw [dot_self,←length_sq]; exact sq_pos_of_pos (hr.trans (farW i))
  have bridge (i) : 0<dot (w i) (z i) := by
    cases b : doubled B i
    · simpa [z,endpoints,b] using centre i
    · have t : 0<dot (w i) (y i) := Geometry.Basic.SignedAngle.dot_pos_of_common_disk hr.le (by linarith only [far i,hr]) (by rw [sqDist_swap]; exact Y i)
      simpa [z,endpoints,b] using t
  have join (i) := And.intro (Geometry.Basic.SignedAngle.dot_pos_of_common_disk (scalePos i) (Zfar i) (hit i).1)
    (Geometry.Basic.SignedAngle.dot_pos_of_common_disk (scalePos i) (Zfar i) (hit i).2)
  have orig := same_walk s w w (fun i => ⟨(shell i).1,(shell i).2,centre i⟩) (fun i =>
    ⟨Geometry.Basic.SignedAngle.dot_pos_of_common_disk hr.le (farW i) (S i).1,Geometry.Basic.SignedAngle.dot_pos_of_common_disk hr.le (farW i) (S i).2⟩) sf
  have mixed := same_walk s w z (fun i => ⟨(shell i).1,(shell i).2,bridge i⟩) join sf
  refine ⟨mixed.trans (orig.symm.trans wind),zp,hit,?_⟩
  have coneBound (i) : Real.arcsin (((scale B i:ℝ)*r)/length (z i))≤half (doubled B i) (radial (y i)) := by
    cases b : doubled B i
    · simp only [scale,b,half,Bool.false_eq_true,ite_false,Nat.cast_one,one_mul,z,endpoints,step]
      apply Real.arcsin_le_arcsin
      have pos : 0<radial (y i)-1 := by have h := rad i; norm_num [DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q] at h; linarith
      apply (div_le_div_iff₀ (hr.trans (farW i)) pos).mpr
      have t : radial (y i)-1≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)*length (w i) := by
        unfold radial; nlinarith only [mul_le_mul_of_nonneg_left (reach i) qp.le,qr]
      nlinarith only [mul_le_mul_of_nonneg_left t hr.le,mul_le_mul_of_nonneg_right qr (hr.trans (farW i)).le]
    · simp only [scale,b,half,ite_true,Nat.cast_ofNat,z,endpoints]
      apply Real.arcsin_le_arcsin
      have yp : 0<length (y i) := by linarith only [far i,hr]
      apply (div_le_div_iff₀ yp (mul_pos qp yp)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right qr yp.le]
  intro i
  let j := finRotate 9 i
  have arc (i) (s' : Point) (h : sqDist s' (z i)≤((scale B i:ℝ)*r)^2) :
      |Geometry.Basic.SignedAngle.value s' (z i)|≤half (doubled B i) (radial (y i)) :=
    (DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports.ray (scalePos i) (Zfar i) h).trans (coneBound i)
  have R : |Geometry.Basic.SignedAngle.value (z i) (s j)|≤half (doubled B i) (radial (y i)) := by
    rw [Geometry.Basic.SignedAngle.abs_value,Geometry.Basic.VectorAngle.angle_symm,←Geometry.Basic.SignedAngle.abs_value]
    exact arc i _ (hit i).2
  have eq : Geometry.Basic.SignedAngle.value (z i) (s j)+Geometry.Basic.SignedAngle.value (s j) (z j)=turn z i :=
    Geometry.Basic.SignedAngle.value_add_of_halfPlane (join i).2 (show 0<dot (s j) (s j) by rw [dot_self,←length_sq]; exact sq_pos_of_pos (sf j)) (join j).1
  rw [←eq]
  exact (abs_add_le _ _).trans (add_le_add R (arc j _ (hit j).1))

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed
