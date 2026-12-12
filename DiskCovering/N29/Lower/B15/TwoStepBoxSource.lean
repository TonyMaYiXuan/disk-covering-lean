module

public import DiskCovering.N29.Lower.B15.TwoStepBoxData
public import DiskCovering.N29.Lower.B15.TwoStepBoxPrice
meta import DiskCovering.N29.Lower.B15.TwoStepBoxData
meta import DiskCovering.N29.Lower.B15.TwoStepBoxPrice

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cover_radius_pos positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full side)
open Exact.Interval Geometry.Circle.HarmonicCapTree Geometry.Basic.VectorAngle B16.Ear.Classification.SixteenSingleEar.Ten.Quiet

theorem box0 : search turn0 chord0 fuel0=true:=by native_decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem box1 : search turn1 chord1 fuel1=true:=by native_decide

def turnDomain : Bounds:=⟨0,9/20⟩
def chordDomain : Bounds:=⟨0,1571/1000⟩
def full := search turnDomain chordDomain 45

noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n}
def Priced (a b s : Point) := -(38967/10000)<bareFee a b s ∧ ∀ ep,-(3843/1000)<fee a b s ep

theorem original_box {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : Frame m}
    (R : Reading A hb B) (M : CappedMinimum 29 n r d) (apart : Disjoint Q (positiveOwners d)) (chart : EdgeChart D hb)
    (i : O) (T F : Bounds) (k : ℕ) (ok : search T F k=true)
    (st : Contains T (angle (outer D hb i) (outer D hb (i+1))))
    (sf : Contains F (halfChord (outer D hb i) (outer D hb (i+1)))) :
    Priced (outer D hb i) (outer D hb (i+1)) (center r d (v (B.side i))) := by
  let a:=outer D hb i;let b:=outer D hb (i+1);let s:=center r d (v (B.side i))
  have rp:=cover_radius_pos M.covering
  have ray:=ray_positive (D:=D) (hb:=hb) M rp i;have sign:=soo_positive M rp R apart i
  have triangle:=physical_triangle M R apart i
  have dp:=(common_circle sign triangle).2.2.1
  have rates:=search_sound ((chart i).weaken (by norm_num [q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]) (by norm_num [q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q,Root.cap])) dp st sf k ok
  have ordinary:=bare_bound ray sign triangle
  refine ⟨rates.1.trans_le ordinary,?_⟩
  intro ep
  have markedFee:=both_fees ray sign triangle ep
  have receipt : -(3843/1000:ℝ)<lowerFee a b:= by
    dsimp only [lowerFee,radialFloor]
    linarith only [rates.2]
  exact receipt.trans_le markedFee

def Receipts {hb : (positiveOwners d).card=15} (_A : Full D Q v o) (B : Frame m) : Prop :=
  ∀ i : O,let a:=outer D hb i;let b:=outer D hb (i+1);let s:=center r d (v (B.side i))
    (Contains turn0 (angle a b) ∧ Contains chord0 (halfChord a b) ∨
     Contains turn1 (angle a b) ∧ Contains chord1 (halfChord a b) ∨ full=true) → Priced a b s

theorem original {hb : (positiveOwners d).card=15} {A : Full D Q v o} {B : Frame m}
    (R : Reading A hb B) (M : CappedMinimum 29 n r d) (apart : Disjoint Q (positiveOwners d)) (chart : EdgeChart D hb) :
    Receipts (hb:=hb) A B := by
  intro i
  change ((Contains turn0 (angle (outer D hb i) (outer D hb (i+1))) ∧
      Contains chord0 (halfChord (outer D hb i) (outer D hb (i+1)))) ∨
    (Contains turn1 (angle (outer D hb i) (outer D hb (i+1))) ∧
      Contains chord1 (halfChord (outer D hb i) (outer D hb (i+1)))) ∨ full=true) →
      Priced (outer D hb i) (outer D hb (i+1)) (center r d (v (B.side i)))
  intro which
  rcases which with ⟨turn,half⟩|⟨turn,half⟩|all
  · exact original_box R M apart chart i turn0 chord0 fuel0 box0 turn half
  · exact original_box R M apart chart i turn1 chord1 fuel1 box1 turn half
  · have H:=chart i
    exact original_box R M apart chart i turnDomain chordDomain 45 all
      ⟨by simpa only [turnDomain,Rat.cast_zero] using H.angle.1.le,by norm_num [turnDomain];exact H.angle.2⟩
      ⟨by simpa only [chordDomain,Rat.cast_zero] using H.phase.1,by norm_num [chordDomain];linarith only [H.phase.2,Real.pi_lt_d6]⟩

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
