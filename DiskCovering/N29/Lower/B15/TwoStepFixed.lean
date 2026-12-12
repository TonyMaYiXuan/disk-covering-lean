module

public import DiskCovering.N29.Lower.B15.TwoStepBoxSource
public import DiskCovering.N29.Lower.Classification.OriginalScaledFaceArea

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cover_radius_pos cycleNext positiveOwners switchPoint)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured side)
open Geometry.Basic (cross length sqNorm vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg sqDist_vsmul)
open Geometry.Rod (orient)
open Exact.Interval Geometry.Basic.VectorAngle
open DiskCovering.N29.Lower.Classification.OriginalArea (p)

noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n}

def owner (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=15) (i : O) := p d (ownerAt D hb i)

theorem source_fixed {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : Frame m}
    (R : Reading A hb B) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (apart : Disjoint Q (positiveOwners d)) (measured : Measured A) (i : O) :
    let a:=owner D hb i;let b:=owner D hb (i+1);let s:=p d (v (B.side i))
    (0<cross a b ∧ 0<orient a b s) ∧ DiskCovering.N29.Lower.Classification.B17Unit22.FanTriangle.Chart a b s ∧
    StripAt q (angle a b) (halfChord a b) (length a*length b) ((length a-length b)^2) (length (vsub a b)) := by
  let a:=owner D hb i;let b:=owner D hb (i+1);let s:=p d (v (B.side i))
  let h:=switchPoint D.turns (slot hb i)
  let H:=vsmul (q:ℝ) h
  have qp : (0:ℝ)<q:=by norm_num [q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]
  have kr : (q:ℝ)*r≤1:=(mul_le_mul_of_nonneg_left cap qp.le).trans (by norm_num [q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q,Root.cap])
  have rp:=cover_radius_pos M.covering
  have rawRay:=ray_positive (D:=D) M rp (hb:=hb) i
  have rawPos:=soo_positive M rp R apart i
  have scale (k : ℝ) (x y : Point) : cross (vsmul k x) (vsmul k y)=k^2*cross x y:=by dsimp [cross,vsmul];ring
  have det (k : ℝ) (x y z : Point) : orient (vsmul k x) (vsmul k y) (vsmul k z)=k^2*orient x y z:=by dsimp [orient,cross,vsub,vsmul];ring
  change 0<cross (vsmul r⁻¹ _) (vsmul r⁻¹ _) at rawRay
  change 0<orient (vsmul r⁻¹ _) (vsmul r⁻¹ _) (vsmul r⁻¹ _) at rawPos
  rw [scale] at rawRay;rw [det] at rawPos
  have ray : 0<cross a b:=by
    change 0<cross (vsmul (q:ℝ) _) (vsmul (q:ℝ) _);rw [scale]
    exact mul_pos (sq_pos_of_pos qp) (pos_of_mul_pos_right rawRay (sq_nonneg _))
  have pos : 0<orient a b s:=by
    change 0<orient (vsmul (q:ℝ) _) (vsmul (q:ℝ) _) (vsmul (q:ℝ) _);rw [det]
    exact mul_pos (sq_pos_of_pos qp) (pos_of_mul_pos_right rawPos (sq_nonneg _))
  have orig:=measured.anchor (slot hb i)
  have tie : sqDist H a=sqDist H b := by
    change sqDist (vsmul (q:ℝ) h) (vsmul (q:ℝ) _) = sqDist (vsmul (q:ℝ) h) (vsmul (q:ℝ) _)
    rw [sqDist_vsmul,sqDist_vsmul];apply congrArg ((q:ℝ)^2*·)
    have e := orig.2.1
    change sqDist h (d (D.owner (finCongr hb.symm i)))=
      sqDist h (d (D.owner (cycleNext (finCongr hb.symm i)))) at e
    rw [slot_next hb i] at e
    exact e
  have reach : sqDist H a≤1:=by
    change sqDist (vsmul (q:ℝ) h) (vsmul (q:ℝ) _)≤1
    rw [sqDist_vsmul];apply (mul_le_mul_of_nonneg_left orig.2.2 (sq_nonneg _)).trans
    have t:=pow_le_pow_left₀ (mul_nonneg qp.le rp.le) kr 2
    simpa only [mul_pow,one_pow] using t
  have hand : length H=(q:ℝ):=by
    change length (vsmul (q:ℝ) h)=(q:ℝ)
    rw [length_vsmul_nonneg _ _ qp.le]
    change (q:ℝ)*Real.sqrt (sqNorm h)=_
    rw [show sqNorm h=1 from orig.1,Real.sqrt_one,mul_one]
  exact ⟨⟨ray,pos⟩,physical_triangle_at M R apart i (q:ℝ) qp kr,chart_at ray (q:ℝ) _ hand
       (by norm_num [q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]) le_rfl reach (tie ▸ reach) tie⟩

def AtScale {hb : (positiveOwners d).card=15} (_A : Full D Q v o) (B : Frame m) : Prop :=
  ∀ i : O,let a:=owner D hb i;let b:=owner D hb (i+1);let s:=p d (v (B.side i))
  (Contains turn0 (angle a b) ∧ Contains chord0 (halfChord a b) ∨
   Contains turn1 (angle a b) ∧ Contains chord1 (halfChord a b) ∨ full=true) → Priced a b s

theorem original_fixed {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : Frame m}
    (R : Reading A hb B) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (apart : Disjoint Q (positiveOwners d)) (measured : Measured A) : AtScale (hb:=hb) A B := by
  intro i
  let a:=owner D hb i;let b:=owner D hb (i+1);let s:=p d (v (B.side i))
  change (Contains turn0 (angle a b) ∧ Contains chord0 (halfChord a b) ∨
    Contains turn1 (angle a b) ∧ Contains chord1 (halfChord a b) ∨ full=true) → Priced a b s
  intro how
  obtain ⟨⟨ray,up⟩,triangle,H⟩:=source_fixed R M cap apart measured i
  have dl:=(common_circle up triangle).2.2.1
  have price : Paid (angle a b) (halfChord a b) (length a*length b) ((length a-length b)^2) (length (vsub a b)):=by
    rcases how with ⟨left,right⟩|⟨left,right⟩|all
    · exact search_sound H dl left right fuel0 box0
    · exact search_sound H dl left right fuel1 box1
    · exact search_sound H dl (T:=turnDomain) (F:=chordDomain) ⟨by norm_num [turnDomain];exact H.angle.1.le,
        by norm_num [turnDomain];exact H.angle.2⟩ ⟨by norm_num [chordDomain];exact H.phase.1,
        by norm_num [chordDomain];linarith only [H.phase.2,Real.pi_lt_d6]⟩ 45 all
  refine ⟨price.1.trans_le (bare_bound ray up triangle),?_⟩
  intro ep
  exact (show -(3843/1000:ℝ)<lowerFee a b by unfold lowerFee radialFloor;linarith only [price.2]).trans_le
    (both_fees ray up triangle ep)

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
