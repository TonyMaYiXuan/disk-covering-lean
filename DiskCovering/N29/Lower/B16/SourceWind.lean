module

public import DiskCovering.N29.Lower.B16.SourceArea

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.SourceWord
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim cycleNext positiveOwners switchPoint)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured original)
open Geometry.Basic (cross dot dot_comm sqNorm)
open Geometry.Basic.OrthogonalPhase
open scoped BigOperators
noncomputable section

def pairStart (P : Pose) (i : O) := face P (if P.backwards then i+2 else i)

private theorem pair_index (P : Pose) :
    Function.Bijective (pairStart P) ∧ ∀ i,
      face P i=(if P.backwards then pairStart P i+2 else pairStart P i) ∧
      face P (i+2)=(if P.backwards then pairStart P i else pairStart P i+2) := by
  rcases P with ⟨t,a,b⟩
  cases b
  · refine ⟨(Equiv.addLeft a).bijective,?_⟩
    intro i
    simp [pairStart,face,site]; abel
  · change Function.Bijective (fun i : O => a-(i+2)-1) ∧ _
    have inverse (i : O) : a-((a-(i+2)-1)+2)-1 = i := by abel
    refine ⟨⟨?_,fun i => ⟨_,inverse i⟩⟩,?_⟩
    · intro i j e
      exact (inverse i).symm.trans ((congrArg (fun x : O => a-(x+2)-1) e).trans (inverse j))
    · intro i
      simp [pairStart,face,site]; abel

def windRow (x y : Point) := (DiskCovering.N29.Lower.B16.Classification.SixteenWind.diagonal:ℝ)*sqNorm x+
    2*(DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart:ℝ)*dot x y-2*(DiskCovering.N29.Lower.B16.Classification.SixteenWind.imagPart:ℝ)*cross x y

variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : S→Fin n} {A : Full D Q v o} {hb : (positiveOwners d).card=16}

theorem winding (B : BoundWord A hb) (Y : Measured A) :
    (∑ i : O,windRow (z B Y (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor i)) (z B Y (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor (i+2))))≤0 := by
  let e := (Equiv.ofBijective (pairStart B.pose) (pair_index B.pose).1).trans (slot hb)
  let w := switchPoint D.turns
  have pair (i : O) :
      windRow (z B Y (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor i)) (z B Y (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor (i+2)))=
      windRow (w (e i)) (w (cycleNext (cycleNext (e i)))) := by
    have idx : cycleNext (cycleNext (e i))=slot hb (pairStart B.pose i+2) := by
      change cycleNext (cycleNext (slot hb (pairStart B.pose i)))=_
      rw [show cycleNext (slot hb (pairStart B.pose i)) = slot hb (pairStart B.pose i+1) from slot_next hb _,
        show cycleNext (slot hb (pairStart B.pose i+1)) = slot hb (pairStart B.pose i+1+1) from slot_next hb _]
      congr 1
      rcases B.pose with ⟨t,a,b⟩
      cases b <;> simp [pairStart,face,site,add_assoc]; abel
    rw [idx,zq,zq]
    change windRow (reflected B.pose.backwards (w (slot hb (face B.pose i))))
        (reflected B.pose.backwards (w (slot hb (face B.pose (i+2)))))=
      windRow (w (slot hb (pairStart B.pose i))) (w (slot hb (pairStart B.pose i+2)))
    obtain ⟨a,b⟩ := (pair_index B.pose).2 i
    cases h : B.pose.backwards
    · simp [h] at a b;simp [a,b,reflected]
    · simp [h] at a b
      rw [a,b];simp only [reflected,ite_true,windRow,reflect_norm,reflect_dot,reflect_cross]
      have l := (Y.anchor (slot hb (pairStart B.pose i))).1
      have r := (Y.anchor (slot hb (pairStart B.pose i+2))).1
      change sqNorm (w _)=1 at l r
      rw [l,r,Geometry.Basic.dot_comm (w (slot hb (pairStart B.pose i+2))) (w (slot hb (pairStart B.pose i)))]
      dsimp [cross];ring
  simp_rw [pair]
  have sum := e.sum_comp (fun i => windRow (w i) (w (cycleNext (cycleNext i))))
  rw [sum];exact DiskCovering.N29.Lower.B16.Classification.SixteenWind.original D hb

structure Physical (t : Row) (z : DiskCovering.N29.Lower.B16.Classification.SixteenJoint.Node→Point) (r : ℝ) : Prop where
  rods : ∀ l,sqDist (z (ends t l).1) (z (ends t l).2)≤r^2
  unit : ∀ i,sqNorm (z (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor i))=1
  whole : polygon (z ∘ DiskCovering.N29.Lower.B16.Classification.SixteenJoint.owner)≤40*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2
  net : rimNet t z≤24*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2
  shell : polygon (z ∘ DiskCovering.N29.Lower.B16.Classification.SixteenJoint.shell)≤(15*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-1/3)*r^2
  wind : (∑ i : O,windRow (z (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor i)) (z (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.anchor (i+2))))≤0

theorem measured (B : BoundWord A hb) (Y : Measured A) (card : D.labels.1.card≤40)
    (positive : 0≤polygon (d ∘ v))
    (central : polygon (d ∘ v)≤(15*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-1/3)*r^2)
    (outer : (∑ e∈D.labels.2,cross (d e.1) (d e.2)/2)≤(40*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-1/3)*r^2) :
    Physical B.pose.row (z B Y) r := by
  refine ⟨legs B Y,unit B Y,?_,?_,(shellArea B Y positive).trans central,winding B Y⟩
  · rw [whole];nlinarith only [outer,sq_nonneg r]
  · have h := net B Y
    rw [hb] at h
    have lim : ((D.labels.1.card-16:Nat):ℝ)≤24 := by exact_mod_cast (show D.labels.1.card-16≤24 by omega)
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lim
      (show (0:ℝ)≤DiskCovering.N29.Lower.Classification.OriginalArea.faceCap by norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap])) (sq_nonneg r))

end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.SourceWord
