module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block000
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block000
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block001
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block000
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block001

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block000
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.N25.Lower.B16.Plane.Entrance
open scoped BigOperators

def view : Contraction.Replay.View where
  lower := Frame.Block000.lower
  upper := Frame.Block000.upper
  rows := Rows.Block000.data ++
    Rows.Block001.data ++
    Rows.Block002.data ++
    Rows.Block003.data ++
    Rows.Block004.data ++
    Rows.Block005.data ++
    Rows.Block006.data ++
    Rows.Block007.data ++
    Rows.Block008.data ++
    Rows.Block009.data ++
    Rows.Block010.data ++
    Rows.Block011.data ++
    Rows.Block012.data ++
    Rows.Block013.data ++
    Rows.Block014.data
  cuts := Frame.Block000.targets

theorem actual_check : (fun v : Contraction.Replay.View => v.check (schedule2.stage ⟨1, by decide⟩).stage) (view) = true := by
  native_decide

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .seventeen)

private theorem paid (prior : Ready H Frame.Block000.before) :
    Contraction.Replay.pays (coordinates H Frame.Block000.cols) view.rows := by
  simp only [view, List.append_assoc]
  apply Contraction.Replay.pays_append Rows.Block000.data _ (Rows.Block000.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block001.data _ (Rows.Block001.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block002.data _ (Rows.Block002.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block003.data _ (Rows.Block003.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block004.data _ (Rows.Block004.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block005.data _ (Rows.Block005.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block006.data _ (Rows.Block006.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block007.data _ (Rows.Block007.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block008.data _ (Rows.Block008.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block009.data _ (Rows.Block009.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block010.data _ (Rows.Block010.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block011.data _ (Rows.Block011.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block012.data _ (Rows.Block012.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block013.data _ (Rows.Block013.sound H prior)
  exact Rows.Block014.sound H prior

private def Result : Prop := ∀ i : Fin Frame.Block000.targets.length,
  Contraction.Replay.paid (coordinates H Frame.Block000.cols) (Frame.Block000.targets.get i)

private theorem bound0 (cuts : Result H) :
    (Frame.Block000.after[0]).contains H := by
  have lowerPaid := cuts ⟨0,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((5/6) : ℚ) : ℝ)*P.X 0+((((5/6) : ℚ) : ℝ)*P.Y 0+((((5/6) : ℚ) : ℝ)*P.X 1+((((5/6) : ℚ) : ℝ)*P.Y 1+((((2/3) : ℚ) : ℝ)*P.X 2+((((2/3) : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.X 3+((((1/2) : ℚ) : ℝ)*P.Y 3+((((1/3) : ℚ) : ℝ)*P.X 4+((((1/3) : ℚ) : ℝ)*P.Y 4+((((1/6) : ℚ) : ℝ)*P.X 5+(((1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((16303/37500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨1,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((-5/6) : ℚ) : ℝ)*P.X 0+((((-5/6) : ℚ) : ℝ)*P.Y 0+((((-5/6) : ℚ) : ℝ)*P.X 1+((((-5/6) : ℚ) : ℝ)*P.Y 1+((((-2/3) : ℚ) : ℝ)*P.X 2+((((-2/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-1/3) : ℚ) : ℝ)*P.X 4+((((-1/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+(((-1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((-14947/37500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block000.t0 H
  change (((-113/6250) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .seventeen) 0 ∧ theta P (Entrance.Family.gauge .seventeen) 0 ≤ (((113/6250) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound1 (cuts : Result H) :
    (Frame.Block000.after[1]).contains H := by
  have lowerPaid := cuts ⟨2,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((5/6) : ℚ) : ℝ)*P.Y 0+((((5/6) : ℚ) : ℝ)*P.X 1+((((5/6) : ℚ) : ℝ)*P.Y 1+((((2/3) : ℚ) : ℝ)*P.X 2+((((2/3) : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.X 3+((((1/2) : ℚ) : ℝ)*P.Y 3+((((1/3) : ℚ) : ℝ)*P.X 4+((((1/3) : ℚ) : ℝ)*P.Y 4+((((1/6) : ℚ) : ℝ)*P.X 5+(((1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((60631/150000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨3,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((-5/6) : ℚ) : ℝ)*P.Y 0+((((-5/6) : ℚ) : ℝ)*P.X 1+((((-5/6) : ℚ) : ℝ)*P.Y 1+((((-2/3) : ℚ) : ℝ)*P.X 2+((((-2/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-1/3) : ℚ) : ℝ)*P.X 4+((((-1/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+(((-1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((-671/1875) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block000.t1 H
  change (((623/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .seventeen) 1 ∧ theta P (Entrance.Family.gauge .seventeen) 1 ≤ (((147/2500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound2 (cuts : Result H) :
    (Frame.Block000.after[2]).contains H := by
  have lowerPaid := cuts ⟨4,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((5/6) : ℚ) : ℝ)*P.X 1+((((5/6) : ℚ) : ℝ)*P.Y 1+((((2/3) : ℚ) : ℝ)*P.X 2+((((2/3) : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.X 3+((((1/2) : ℚ) : ℝ)*P.Y 3+((((1/3) : ℚ) : ℝ)*P.X 4+((((1/3) : ℚ) : ℝ)*P.Y 4+((((1/6) : ℚ) : ℝ)*P.X 5+(((1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((19903/60000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨5,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((-5/6) : ℚ) : ℝ)*P.X 1+((((-5/6) : ℚ) : ℝ)*P.Y 1+((((-2/3) : ℚ) : ℝ)*P.X 2+((((-2/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-1/3) : ℚ) : ℝ)*P.X 4+((((-1/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+(((-1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((-21947/75000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block000.t2 H
  change (((1699/20000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .seventeen) 2 ∧ theta P (Entrance.Family.gauge .seventeen) 2 ≤ (((3101/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound3 (cuts : Result H) :
    (Frame.Block000.after[3]).contains H := by
  have lowerPaid := cuts ⟨6,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((5/6) : ℚ) : ℝ)*P.Y 1+((((2/3) : ℚ) : ℝ)*P.X 2+((((2/3) : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.X 3+((((1/2) : ℚ) : ℝ)*P.Y 3+((((1/3) : ℚ) : ℝ)*P.X 4+((((1/3) : ℚ) : ℝ)*P.Y 4+((((1/6) : ℚ) : ℝ)*P.X 5+(((1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((7817/30000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨7,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((1/6) : ℚ) : ℝ)*P.X 1+((((-5/6) : ℚ) : ℝ)*P.Y 1+((((-2/3) : ℚ) : ℝ)*P.X 2+((((-2/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-1/3) : ℚ) : ℝ)*P.X 4+((((-1/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+(((-1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((-68291/300000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block000.t3 H
  change (((1561/10000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .seventeen) 3 ∧ theta P (Entrance.Family.gauge .seventeen) 3 ≤ (((18903/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound4 (cuts : Result H) :
    (Frame.Block000.after[4]).contains H := by
  have lowerPaid := cuts ⟨8,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((2/3) : ℚ) : ℝ)*P.X 2+((((2/3) : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.X 3+((((1/2) : ℚ) : ℝ)*P.Y 3+((((1/3) : ℚ) : ℝ)*P.X 4+((((1/3) : ℚ) : ℝ)*P.Y 4+((((1/6) : ℚ) : ℝ)*P.X 5+(((1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((61229/300000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨9,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((1/6) : ℚ) : ℝ)*P.X 1+((((1/6) : ℚ) : ℝ)*P.Y 1+((((-2/3) : ℚ) : ℝ)*P.X 2+((((-2/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-1/3) : ℚ) : ℝ)*P.X 4+((((-1/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+(((-1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((-25189/150000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block000.t4 H
  change (((21257/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .seventeen) 4 ∧ theta P (Entrance.Family.gauge .seventeen) 4 ≤ (((12437/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound5 (cuts : Result H) :
    (Frame.Block000.after[5]).contains H := by
  have lowerPaid := cuts ⟨10,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((2/3) : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.X 3+((((1/2) : ℚ) : ℝ)*P.Y 3+((((1/3) : ℚ) : ℝ)*P.X 4+((((1/3) : ℚ) : ℝ)*P.Y 4+((((1/6) : ℚ) : ℝ)*P.X 5+(((1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((20197/150000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨11,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((1/6) : ℚ) : ℝ)*P.X 1+((((1/6) : ℚ) : ℝ)*P.Y 1+((((1/3) : ℚ) : ℝ)*P.X 2+((((-2/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-1/3) : ℚ) : ℝ)*P.X 4+((((-1/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+(((-1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((-16267/150000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block000.t5 H
  change (((14101/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .seventeen) 5 ∧ theta P (Entrance.Family.gauge .seventeen) 5 ≤ (((15411/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound6 (cuts : Result H) :
    (Frame.Block000.after[6]).contains H := by
  have lowerPaid := cuts ⟨12,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((-1/3) : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.X 3+((((1/2) : ℚ) : ℝ)*P.Y 3+((((1/3) : ℚ) : ℝ)*P.X 4+((((1/3) : ℚ) : ℝ)*P.Y 4+((((1/6) : ℚ) : ℝ)*P.X 5+(((1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((10021/150000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨13,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((1/6) : ℚ) : ℝ)*P.X 1+((((1/6) : ℚ) : ℝ)*P.Y 1+((((1/3) : ℚ) : ℝ)*P.X 2+((((1/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-1/3) : ℚ) : ℝ)*P.X 4+((((-1/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+(((-1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((-647/18750) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block000.t6 H
  change (((17493/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .seventeen) 6 ∧ theta P (Entrance.Family.gauge .seventeen) 6 ≤ (((4777/12500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound7 (cuts : Result H) :
    (Frame.Block000.after[7]).contains H := by
  have lowerPaid := cuts ⟨14,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((-1/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((1/2) : ℚ) : ℝ)*P.Y 3+((((1/3) : ℚ) : ℝ)*P.X 4+((((1/3) : ℚ) : ℝ)*P.Y 4+((((1/6) : ℚ) : ℝ)*P.X 5+(((1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((-109/30000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨15,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((1/6) : ℚ) : ℝ)*P.X 1+((((1/6) : ℚ) : ℝ)*P.Y 1+((((1/3) : ℚ) : ℝ)*P.X 2+((((1/3) : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-1/3) : ℚ) : ℝ)*P.X 4+((((-1/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+(((-1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((1121/37500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block000.t7 H
  change (((4203/10000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .seventeen) 7 ∧ theta P (Entrance.Family.gauge .seventeen) 7 ≤ (((2791/6250) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound8 (cuts : Result H) :
    (Frame.Block000.after[8]).contains H := by
  have lowerPaid := cuts ⟨16,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((-1/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((1/3) : ℚ) : ℝ)*P.X 4+((((1/3) : ℚ) : ℝ)*P.Y 4+((((1/6) : ℚ) : ℝ)*P.X 5+(((1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((-19909/300000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨17,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((1/6) : ℚ) : ℝ)*P.X 1+((((1/6) : ℚ) : ℝ)*P.Y 1+((((1/3) : ℚ) : ℝ)*P.X 2+((((1/3) : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.X 3+((((1/2) : ℚ) : ℝ)*P.Y 3+((((-1/3) : ℚ) : ℝ)*P.X 4+((((-1/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+(((-1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((30091/300000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block000.t8 H
  change (((48303/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .seventeen) 8 ∧ theta P (Entrance.Family.gauge .seventeen) 8 ≤ (((51697/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound9 (cuts : Result H) :
    (Frame.Block000.after[9]).contains H := by
  have lowerPaid := cuts ⟨18,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((-1/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-2/3) : ℚ) : ℝ)*P.X 4+((((1/3) : ℚ) : ℝ)*P.Y 4+((((1/6) : ℚ) : ℝ)*P.X 5+(((1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((-5129/37500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨19,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((1/6) : ℚ) : ℝ)*P.X 1+((((1/6) : ℚ) : ℝ)*P.Y 1+((((1/3) : ℚ) : ℝ)*P.X 2+((((1/3) : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.X 3+((((1/2) : ℚ) : ℝ)*P.Y 3+((((2/3) : ℚ) : ℝ)*P.X 4+((((-1/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+(((-1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((4891/30000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block000.t9 H
  change (((3459/6250) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .seventeen) 9 ∧ theta P (Entrance.Family.gauge .seventeen) 9 ≤ (((5797/10000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound10 (cuts : Result H) :
    (Frame.Block000.after[10]).contains H := by
  have lowerPaid := cuts ⟨20,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((-1/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-2/3) : ℚ) : ℝ)*P.X 4+((((-2/3) : ℚ) : ℝ)*P.Y 4+((((1/6) : ℚ) : ℝ)*P.X 5+(((1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((-1886/9375) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨21,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((1/6) : ℚ) : ℝ)*P.X 1+((((1/6) : ℚ) : ℝ)*P.Y 1+((((1/3) : ℚ) : ℝ)*P.X 2+((((1/3) : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.X 3+((((1/2) : ℚ) : ℝ)*P.Y 3+((((2/3) : ℚ) : ℝ)*P.X 4+((((2/3) : ℚ) : ℝ)*P.Y 4+((((-1/6) : ℚ) : ℝ)*P.X 5+(((-1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((35021/150000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block000.t10 H
  change (((7723/12500) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .seventeen) 10 ∧ theta P (Entrance.Family.gauge .seventeen) 10 ≤ (((32507/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound11 (cuts : Result H) :
    (Frame.Block000.after[11]).contains H := by
  have lowerPaid := cuts ⟨22,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((-1/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-2/3) : ℚ) : ℝ)*P.X 4+((((-2/3) : ℚ) : ℝ)*P.Y 4+((((-5/6) : ℚ) : ℝ)*P.X 5+(((1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((-41267/150000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨23,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((1/6) : ℚ) : ℝ)*P.X 1+((((1/6) : ℚ) : ℝ)*P.Y 1+((((1/3) : ℚ) : ℝ)*P.X 2+((((1/3) : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.X 3+((((1/2) : ℚ) : ℝ)*P.Y 3+((((2/3) : ℚ) : ℝ)*P.X 4+((((2/3) : ℚ) : ℝ)*P.Y 4+((((5/6) : ℚ) : ℝ)*P.X 5+(((-1/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((45197/150000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block000.t11 H
  change (((34589/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .seventeen) 11 ∧ theta P (Entrance.Family.gauge .seventeen) 11 ≤ (((35899/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound12 (cuts : Result H) :
    (Frame.Block000.after[12]).contains H := by
  have lowerPaid := cuts ⟨24,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((-1/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-2/3) : ℚ) : ℝ)*P.X 4+((((-2/3) : ℚ) : ℝ)*P.Y 4+((((-5/6) : ℚ) : ℝ)*P.X 5+(((-5/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((-50189/150000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨25,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((1/6) : ℚ) : ℝ)*P.X 1+((((1/6) : ℚ) : ℝ)*P.Y 1+((((1/3) : ℚ) : ℝ)*P.X 2+((((1/3) : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.X 3+((((1/2) : ℚ) : ℝ)*P.Y 3+((((2/3) : ℚ) : ℝ)*P.X 4+((((2/3) : ℚ) : ℝ)*P.Y 4+((((5/6) : ℚ) : ℝ)*P.X 5+(((5/6) : ℚ) : ℝ)*P.Y 5))))))))))) ≤ (((111229/300000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block000.t12 H
  change (((37563/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .seventeen) 12 ∧ theta P (Entrance.Family.gauge .seventeen) 12 ≤ (((78743/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound13 (cuts : Result H) :
    (Frame.Block000.after[13]).contains H := by
  have lowerPaid := cuts ⟨26,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((-1/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-2/3) : ℚ) : ℝ)*P.X 4+((((-2/3) : ℚ) : ℝ)*P.Y 4+((((-5/6) : ℚ) : ℝ)*P.X 5+((((-5/6) : ℚ) : ℝ)*P.Y 5+((-1 : ℚ) : ℝ)*P.X 6)))))))))))) ≤ (((-118291/300000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨27,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((1/6) : ℚ) : ℝ)*P.X 1+((((1/6) : ℚ) : ℝ)*P.Y 1+((((1/3) : ℚ) : ℝ)*P.X 2+((((1/3) : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.X 3+((((1/2) : ℚ) : ℝ)*P.Y 3+((((2/3) : ℚ) : ℝ)*P.X 4+((((2/3) : ℚ) : ℝ)*P.Y 4+((((5/6) : ℚ) : ℝ)*P.X 5+((((5/6) : ℚ) : ℝ)*P.Y 5+((1 : ℚ) : ℝ)*P.X 6)))))))))))) ≤ (((12817/30000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block000.t13 H
  change (((81097/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .seventeen) 13 ∧ theta P (Entrance.Family.gauge .seventeen) 13 ≤ (((8439/10000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound14 (cuts : Result H) :
    (Frame.Block000.after[14]).contains H := by
  have lowerPaid := cuts ⟨28,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((-1/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-2/3) : ℚ) : ℝ)*P.X 4+((((-2/3) : ℚ) : ℝ)*P.Y 4+((((-5/6) : ℚ) : ℝ)*P.X 5+((((-5/6) : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-34447/75000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨29,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((1/6) : ℚ) : ℝ)*P.X 1+((((1/6) : ℚ) : ℝ)*P.Y 1+((((1/3) : ℚ) : ℝ)*P.X 2+((((1/3) : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.X 3+((((1/2) : ℚ) : ℝ)*P.Y 3+((((2/3) : ℚ) : ℝ)*P.X 4+((((2/3) : ℚ) : ℝ)*P.Y 4+((((5/6) : ℚ) : ℝ)*P.X 5+((((5/6) : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((29903/60000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block000.t14 H
  change (((21899/25000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .seventeen) 14 ∧ theta P (Entrance.Family.gauge .seventeen) 14 ≤ (((18301/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound15 (cuts : Result H) :
    (Frame.Block000.after[15]).contains H := by
  have lowerPaid := cuts ⟨30,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/6) : ℚ) : ℝ)*P.X 0+((((-1/6) : ℚ) : ℝ)*P.Y 0+((((-1/6) : ℚ) : ℝ)*P.X 1+((((-1/6) : ℚ) : ℝ)*P.Y 1+((((-1/3) : ℚ) : ℝ)*P.X 2+((((-1/3) : ℚ) : ℝ)*P.Y 2+((((-1/2) : ℚ) : ℝ)*P.X 3+((((-1/2) : ℚ) : ℝ)*P.Y 3+((((-2/3) : ℚ) : ℝ)*P.X 4+((((-2/3) : ℚ) : ℝ)*P.Y 4+((((-5/6) : ℚ) : ℝ)*P.X 5+((((-5/6) : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+((-1 : ℚ) : ℝ)*P.X 7)))))))))))))) ≤ (((-1967/3750) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨31,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/6) : ℚ) : ℝ)*P.X 0+((((1/6) : ℚ) : ℝ)*P.Y 0+((((1/6) : ℚ) : ℝ)*P.X 1+((((1/6) : ℚ) : ℝ)*P.Y 1+((((1/3) : ℚ) : ℝ)*P.X 2+((((1/3) : ℚ) : ℝ)*P.Y 2+((((1/2) : ℚ) : ℝ)*P.X 3+((((1/2) : ℚ) : ℝ)*P.Y 3+((((2/3) : ℚ) : ℝ)*P.X 4+((((2/3) : ℚ) : ℝ)*P.Y 4+((((5/6) : ℚ) : ℝ)*P.X 5+((((5/6) : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+((1 : ℚ) : ℝ)*P.X 7)))))))))))))) ≤ (((85631/150000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block000.t15 H
  change (((2353/2500) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .seventeen) 15 ∧ theta P (Entrance.Family.gauge .seventeen) 15 ≤ (((49377/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound16 (cuts : Result H) :
    (Frame.Block000.after[16]).contains H := by
  have lowerPaid := cuts ⟨32,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0)) ≤ (((-118429/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨33,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0)) ≤ (((18631/12500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((118429/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 0)) ∧ (Contraction.Ray.rad (P:=P) (.inner 0)) ≤ (((18631/12500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound17 (cuts : Result H) :
    (Frame.Block000.after[17]).contains H := by
  have lowerPaid := cuts ⟨34,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 1)) ≤ (((-109077/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨35,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 1)) ≤ (((251323/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109077/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 1)) ∧ (Contraction.Ray.rad (P:=P) (.inner 1)) ≤ (((251323/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound18 (cuts : Result H) :
    (Frame.Block000.after[18]).contains H := by
  have lowerPaid := cuts ⟨36,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2)) ≤ (((-39613/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨37,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2)) ≤ (((2669/1000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((39613/25000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 2)) ∧ (Contraction.Ray.rad (P:=P) (.inner 2)) ≤ (((2669/1000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound19 (cuts : Result H) :
    (Frame.Block000.after[19]).contains H := by
  have lowerPaid := cuts ⟨38,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 3)) ≤ (((-5519/2500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨39,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 3)) ≤ (((277569/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((5519/2500) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 3)) ∧ (Contraction.Ray.rad (P:=P) (.inner 3)) ≤ (((277569/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound20 (cuts : Result H) :
    (Frame.Block000.after[20]).contains H := by
  have lowerPaid := cuts ⟨40,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4)) ≤ (((-151093/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨41,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4)) ≤ (((38589/20000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((151093/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 4)) ∧ (Contraction.Ray.rad (P:=P) (.inner 4)) ≤ (((38589/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound21 (cuts : Result H) :
    (Frame.Block000.after[21]).contains H := by
  have lowerPaid := cuts ⟨42,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 5)) ≤ (((-109077/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨43,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 5)) ≤ (((126099/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109077/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 5)) ∧ (Contraction.Ray.rad (P:=P) (.inner 5)) ≤ (((126099/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound22 (cuts : Result H) :
    (Frame.Block000.after[22]).contains H := by
  have lowerPaid := cuts ⟨44,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6)) ≤ (((-83057/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨45,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6)) ≤ (((227979/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((83057/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 6)) ∧ (Contraction.Ray.rad (P:=P) (.inner 6)) ≤ (((227979/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound23 (cuts : Result H) :
    (Frame.Block000.after[23]).contains H := by
  have lowerPaid := cuts ⟨46,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 7)) ≤ (((-219839/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨47,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 7)) ≤ (((136043/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((219839/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 7)) ∧ (Contraction.Ray.rad (P:=P) (.inner 7)) ≤ (((136043/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound24 (cuts : Result H) :
    (Frame.Block000.after[24]).contains H := by
  have lowerPaid := cuts ⟨48,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8)) ≤ (((-5107/3125) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨49,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8)) ≤ (((22329/10000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((5107/3125) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 8)) ∧ (Contraction.Ray.rad (P:=P) (.inner 8)) ≤ (((22329/10000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound25 (cuts : Result H) :
    (Frame.Block000.after[25]).contains H := by
  have lowerPaid := cuts ⟨50,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 9)) ≤ (((-219839/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨51,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 9)) ≤ (((136043/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((219839/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 9)) ∧ (Contraction.Ray.rad (P:=P) (.inner 9)) ≤ (((136043/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound26 (cuts : Result H) :
    (Frame.Block000.after[26]).contains H := by
  have lowerPaid := cuts ⟨52,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10)) ≤ (((-83057/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨53,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10)) ≤ (((227979/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((83057/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 10)) ∧ (Contraction.Ray.rad (P:=P) (.inner 10)) ≤ (((227979/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound27 (cuts : Result H) :
    (Frame.Block000.after[27]).contains H := by
  have lowerPaid := cuts ⟨54,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 11)) ≤ (((-109077/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨55,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 11)) ≤ (((126099/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109077/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 11)) ∧ (Contraction.Ray.rad (P:=P) (.inner 11)) ≤ (((126099/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound28 (cuts : Result H) :
    (Frame.Block000.after[28]).contains H := by
  have lowerPaid := cuts ⟨56,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12)) ≤ (((-151093/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨57,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12)) ≤ (((38589/20000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((151093/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 12)) ∧ (Contraction.Ray.rad (P:=P) (.inner 12)) ≤ (((38589/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound29 (cuts : Result H) :
    (Frame.Block000.after[29]).contains H := by
  have lowerPaid := cuts ⟨58,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 13)) ≤ (((-5519/2500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨59,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 13)) ≤ (((55349/20000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((5519/2500) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 13)) ∧ (Contraction.Ray.rad (P:=P) (.inner 13)) ≤ (((55349/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound30 (cuts : Result H) :
    (Frame.Block000.after[30]).contains H := by
  have lowerPaid := cuts ⟨60,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14)) ≤ (((-158453/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨61,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14)) ≤ (((66553/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((158453/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 14)) ∧ (Contraction.Ray.rad (P:=P) (.inner 14)) ≤ (((66553/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound31 (cuts : Result H) :
    (Frame.Block000.after[31]).contains H := by
  have lowerPaid := cuts ⟨62,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 15)) ≤ (((-109077/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨63,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 15)) ≤ (((251323/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109077/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 15)) ∧ (Contraction.Ray.rad (P:=P) (.inner 15)) ≤ (((251323/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound32 (cuts : Result H) :
    (Frame.Block000.after[32]).contains H := by
  have lowerPaid := cuts ⟨64,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ≤ (((-42887/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨65,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ≤ (((44169/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((42887/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ≤ (((44169/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound33 (cuts : Result H) :
    (Frame.Block000.after[33]).contains H := by
  have lowerPaid := cuts ⟨66,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ≤ (((-89113/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨67,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ≤ ((1 : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((89113/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ≤ ((1 : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound34 (cuts : Result H) :
    (Frame.Block000.after[34]).contains H := by
  have lowerPaid := cuts ⟨68,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6 ≤ (((-89113/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨69,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6 ≤ ((1 : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((89113/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6 ≤ ((1 : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound35 (cuts : Result H) :
    (Frame.Block000.after[35]).contains H := by
  have lowerPaid := cuts ⟨70,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ≤ (((-42887/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨71,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ≤ (((43481/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((42887/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ≤ (((43481/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound36 (cuts : Result H) :
    (Frame.Block000.after[36]).contains H := by
  have lowerPaid := cuts ⟨72,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ≤ (((-55019/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨73,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ≤ (((99633/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((55019/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ≤ (((99633/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound37 (cuts : Result H) :
    (Frame.Block000.after[37]).contains H := by
  have lowerPaid := cuts ⟨74,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ≤ (((-29147/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨75,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ≤ (((94073/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((29147/50000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ≤ (((94073/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound38 (cuts : Result H) :
    (Frame.Block000.after[38]).contains H := by
  have lowerPaid := cuts ⟨76,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ≤ (((-62197/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨77,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ≤ (((95477/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((62197/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ≤ (((95477/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound39 (cuts : Result H) :
    (Frame.Block000.after[39]).contains H := by
  have lowerPaid := cuts ⟨78,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ≤ (((-62197/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨79,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ≤ (((95477/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((62197/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ≤ (((95477/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound40 (cuts : Result H) :
    (Frame.Block000.after[40]).contains H := by
  have lowerPaid := cuts ⟨80,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ≤ (((-29147/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨81,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ≤ (((11759/12500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((29147/50000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ≤ (((11759/12500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound41 (cuts : Result H) :
    (Frame.Block000.after[41]).contains H := by
  have lowerPaid := cuts ⟨82,by decide⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ≤ (((-55019/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨83,by decide⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ≤ (((24899/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((55019/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ≤ (((24899/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

theorem advance (prior : Ready H Frame.Block000.before) : Ready H Frame.Block000.after := by
  have cuts : Result H := Contraction.Advance.cut (schedule2.stage ⟨1, by decide⟩) view actual_check _
    (Frame.Block000.box H prior) (paid H prior)
  intro j
  fin_cases j
  · exact bound0 H cuts
  · exact bound1 H cuts
  · exact bound2 H cuts
  · exact bound3 H cuts
  · exact bound4 H cuts
  · exact bound5 H cuts
  · exact bound6 H cuts
  · exact bound7 H cuts
  · exact bound8 H cuts
  · exact bound9 H cuts
  · exact bound10 H cuts
  · exact bound11 H cuts
  · exact bound12 H cuts
  · exact bound13 H cuts
  · exact bound14 H cuts
  · exact bound15 H cuts
  · exact bound16 H cuts
  · exact bound17 H cuts
  · exact bound18 H cuts
  · exact bound19 H cuts
  · exact bound20 H cuts
  · exact bound21 H cuts
  · exact bound22 H cuts
  · exact bound23 H cuts
  · exact bound24 H cuts
  · exact bound25 H cuts
  · exact bound26 H cuts
  · exact bound27 H cuts
  · exact bound28 H cuts
  · exact bound29 H cuts
  · exact bound30 H cuts
  · exact bound31 H cuts
  · exact bound32 H cuts
  · exact bound33 H cuts
  · exact bound34 H cuts
  · exact bound35 H cuts
  · exact bound36 H cuts
  · exact bound37 H cuts
  · exact bound38 H cuts
  · exact bound39 H cuts
  · exact bound40 H cuts
  · exact bound41 H cuts

end DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block000
