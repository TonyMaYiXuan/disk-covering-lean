module

public import DiskCovering.N29.Lower.B17.Fan.Star
public import DiskCovering.Geometry.Circle.EmptyTriangleCommonPoint
public import DiskCovering.Geometry.Basic.TriangleChordAngles

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.OuterStar
open Geometry.Basic (cross vsmul vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Basic.VectorAngle
open scoped BigOperators
noncomputable section

/-- Complete an open vertex fan with its outward radial ray. -/
theorem complete (u : Nat→Point) (k : Nat) (z : Point)
    (inside : ∀ j,j<k → 0<cross (u j) (u (j+1)))
    (old : 0<cross (u k) z) (next : 0<cross z (u 0)) :
    2*Real.pi≤Geometry.Rod.PositiveCycle.total u k+angle (u k) z+angle z (u 0) := by
  let v (i : Nat) := if i≤k then u i else if i=k+1 then z else u 0
  have base (i : Nat) (hi : i≤k) : v i=u i := by simp only [v,ite_eq_left hi]
  have last : v (k+1)=z := by simp [v]
  have tail : v (k+2)=u 0 := by simp [v]
  have zero : v 0=u 0 := base 0 (Nat.zero_le _)
  have pos (i : Nat) (hi : i<k+2) : 0<cross (v i) (v (i+1)) := by
    by_cases small : i<k
    · rw [base i (by omega),base (i+1) (by omega)];exact inside i small
    · by_cases same : i=k
      · subst i;rw [base k le_rfl,last];exact old
      · have eq : i=k+1 := by omega
        subst i;rw [last,tail];exact next
  have integral := Geometry.Rod.PositiveCycle.angle_sum_ge_two_pi (k:=k+2) (by omega) v (tail.trans zero.symm) pos
  have pre : Geometry.Rod.PositiveCycle.total v k=Geometry.Rod.PositiveCycle.total u k := by
    unfold Geometry.Rod.PositiveCycle.total
    apply Finset.sum_congr rfl
    intro j h
    have lt := Finset.mem_range.mp h
    rw [base j (by omega),base (j+1) (by omega)]
  change 2*Real.pi≤Geometry.Rod.PositiveCycle.total v (k+2) at integral
  have id : Geometry.Rod.PositiveCycle.total v (k+2)=Geometry.Rod.PositiveCycle.total v k+angle (u k) z+angle z (u 0) := by
    simp only [Geometry.Rod.PositiveCycle.total,Finset.sum_range_succ,base k le_rfl,last,tail]
  rwa [id,pre] at integral

/-- The two radial closing angles at the ends of an actual oriented boundary edge. -/
theorem pair {a b : Point} (pos : 0<cross a b) :
    angle a (vsub b a)+angle (vsub a b) b=Real.pi+angle a b := by
  have nonzero : cross (vsub a (0,0)) (vsub b (0,0))≠0 := by simpa [vsub] using pos.ne'
  have h := Geometry.Basic.TriangleChordAngles.triangle_angle_sum nonzero
  have a' : vsub (0,0) a=vsmul (-1) a := by ext <;> dsimp [vsub,vsmul] <;> ring
  have b' : vsub (0,0) b=vsmul (-1) b := by ext <;> dsimp [vsub,vsmul] <;> ring
  rw [a',b'] at h
  have origin (x : Point) : vsub x (0,0)=x := by ext <;> simp [vsub]
  rw [origin,origin,angle_symm (vsub b a) (vsmul (-1) a),
    Geometry.Circle.EmptyTriangleCommonPoint.angle_neg_left,Geometry.Circle.EmptyTriangleCommonPoint.angle_neg_left] at h
  rw [angle_symm (vsub a b) b]
  linarith only [h]

theorem actual_chain {N n : Nat} {r : ℝ} {d : Fin n→Point} {mark : Fin n→Rim} {K : DiagramLabels n}
    (L : CappedMinimum N n r d) (freq : Recurs d mark r K) (z : Fin n) (v : Nat→Fin n) {k : Nat}
    (first : 0<cross (vsub (d (v 0)) (d z)) (vsub (d (v 1)) (d z)))
    (faces : ∀ i,i<k → ({z,v i,v (i+1)}:Finset (Fin n))∈K.1)
    (distinct : ∀ i,i<k → z≠v i ∧ z≠v (i+1) ∧ v i≠v (i+1))
    (separate : ∀ i,i+1<k → v i≠v (i+2)) :
    ∀ i,i<k → 0<cross (vsub (d (v i)) (d z)) (vsub (d (v (i+1))) (d z)) := by
  let F (i : Nat) : Finset (Fin n) := {z,v i,v (i+1)}
  intro j
  induction j with
  | zero => exact fun _=>first
  | succ i ih =>
    intro h
    have low : i<k := by omega
    have prev := ih low
    obtain ⟨a,b,c⟩ := distinct i low
    obtain ⟨_,e,f⟩ := distinct (i+1) h
    have ne : F i≠F (i+1) := by
      intro same
      have x : v i∈F (i+1) := same ▸ (show v i∈F i by simp [F])
      simp [F,Ne.symm a,c,separate i h] at x
    have t := freq.original_opposite L (faces i low) (faces (i+1) h) ne
      (i:=z) (j:=v (i+1)) (k:=v i) (l:=v (i+2)) b a c.symm e f
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    have flip (p q : Point) : cross p q= -cross q p := by dsimp [cross];ring
    rw [flip (vsub (d (v (i+1))) (d z)) (vsub (d (v i)) (d z)),neg_mul] at t
    exact pos_of_mul_pos_right (by linarith only [t]) prev.le
end
end DiskCovering.N29.Lower.B17.B17Unit22.OuterStar
