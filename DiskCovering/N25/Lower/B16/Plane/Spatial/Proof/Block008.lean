module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block008
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block009
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block010
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block011
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block010
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block011

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block008
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.N25.Lower.B16.Plane.Entrance
open scoped BigOperators

def view : Contraction.Replay.View where
  lower := Frame.Block008.lower
  upper := Frame.Block008.upper
  rows := Rows.Block099.data ++
    Rows.Block100.data ++
    Rows.Block101.data ++
    Rows.Block102.data ++
    Rows.Block103.data ++
    Rows.Block104.data ++
    Rows.Block105.data ++
    Rows.Block106.data ++
    Rows.Block107.data ++
    Rows.Block108.data ++
    Rows.Block109.data ++
    Rows.Block110.data ++
    Rows.Block111.data ++
    Rows.Block112.data ++
    Rows.Block113.data ++
    Rows.Block114.data ++
    Rows.Block115.data ++
    Rows.Block116.data ++
    Rows.Block117.data ++
    Rows.Block118.data
  cuts := Frame.Block008.targets

theorem actual_check : (fun v : Contraction.Replay.View => v.check (schedule4.stage ⟨2, by decide⟩).stage) (view) = true := by
  native_decide

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired)

private theorem paid (prior : Ready H Frame.Block008.before) :
    Contraction.Replay.pays (coordinates H Frame.Block008.cols) view.rows := by
  simp only [view, List.append_assoc]
  apply Contraction.Replay.pays_append Rows.Block099.data _ (Rows.Block099.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block100.data _ (Rows.Block100.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block101.data _ (Rows.Block101.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block102.data _ (Rows.Block102.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block103.data _ (Rows.Block103.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block104.data _ (Rows.Block104.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block105.data _ (Rows.Block105.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block106.data _ (Rows.Block106.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block107.data _ (Rows.Block107.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block108.data _ (Rows.Block108.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block109.data _ (Rows.Block109.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block110.data _ (Rows.Block110.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block111.data _ (Rows.Block111.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block112.data _ (Rows.Block112.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block113.data _ (Rows.Block113.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block114.data _ (Rows.Block114.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block115.data _ (Rows.Block115.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block116.data _ (Rows.Block116.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block117.data _ (Rows.Block117.sound H prior)
  exact Rows.Block118.sound H prior

private def Result : Prop := ∀ i : Fin Frame.Block008.targets.length,
  Contraction.Replay.paid (coordinates H Frame.Block008.cols) (Frame.Block008.targets.get i)

section
set_option maxRecDepth 2048

private theorem bound0 (cuts : Result H) :
    (Frame.Block008.after[0]).contains H := by
  have lowerPaid := cuts ⟨0,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((6/7) : ℚ) : ℝ)*P.X 0+((((6/7) : ℚ) : ℝ)*P.Y 0+((((6/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((85817/175000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨1,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((-6/7) : ℚ) : ℝ)*P.X 0+((((-6/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-153567/350000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block008.t0 H
  change (((-103/12500) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 0 ∧ theta P (Entrance.Family.gauge .paired) 0 ≤ (((2169/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound1 (cuts : Result H) :
    (Frame.Block008.after[1]).contains H := by
  have lowerPaid := cuts ⟨2,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((6/7) : ℚ) : ℝ)*P.Y 0+((((6/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((66261/140000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨3,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((-6/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-294457/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block008.t1 H
  change (((177/20000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 1 ∧ theta P (Entrance.Family.gauge .paired) 1 ≤ (((6149/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound2 (cuts : Result H) :
    (Frame.Block008.after[2]).contains H := by
  have lowerPaid := cuts ⟨4,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((6/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((140547/350000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨5,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-63207/175000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block008.t2 H
  change (((4029/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 2 ∧ theta P (Entrance.Family.gauge .paired) 2 ≤ (((378/3125) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound3 (cuts : Result H) :
    (Frame.Block008.after[3]).contains H := by
  have lowerPaid := cuts ⟨6,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((231681/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨7,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-103699/350000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block008.t3 H
  change (((15117/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 3 ∧ theta P (Entrance.Family.gauge .paired) 3 ≤ (((9293/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound4 (cuts : Result H) :
    (Frame.Block008.after[4]).contains H := by
  have lowerPaid := cuts ⟨8,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((194581/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨9,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-167547/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block008.t4 H
  change (((20417/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 4 ∧ theta P (Entrance.Family.gauge .paired) 4 ≤ (((24279/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound5 (cuts : Result H) :
    (Frame.Block008.after[5]).contains H := by
  have lowerPaid := cuts ⟨10,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((1167/5600) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨11,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-12491/70000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block008.t5 H
  change (((219/800) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 5 ∧ theta P (Entrance.Family.gauge .paired) 5 ≤ (((3037/10000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound6 (cuts : Result H) :
    (Frame.Block008.after[6]).contains H := by
  have lowerPaid := cuts ⟨12,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((99423/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨13,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-3673/35000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block008.t6 H
  change (((34011/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 6 ∧ theta P (Entrance.Family.gauge .paired) 6 ≤ (((943/2500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound7 (cuts : Result H) :
    (Frame.Block008.after[7]).contains H := by
  have lowerPaid := cuts ⟨14,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((50003/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨15,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-28989/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block008.t7 H
  change (((41071/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 7 ∧ theta P (Entrance.Family.gauge .paired) 7 ≤ (((44073/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound8 (cuts : Result H) :
    (Frame.Block008.after[8]).contains H := by
  have lowerPaid := cuts ⟨16,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((1593/175000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨17,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((19367/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block008.t8 H
  change (((5913/12500) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 8 ∧ theta P (Entrance.Family.gauge .paired) 8 ≤ (((50981/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound9 (cuts : Result H) :
    (Frame.Block008.after[9]).contains H := by
  have lowerPaid := cuts ⟨18,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-10741/175000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨19,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((15893/175000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block008.t9 H
  change (((3397/6250) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 9 ∧ theta P (Entrance.Family.gauge .paired) 9 ≤ (((3581/6250) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound10 (cuts : Result H) :
    (Frame.Block008.after[10]).contains H := by
  have lowerPaid := cuts ⟨20,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-88443/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨21,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((2829/17500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block008.t10 H
  change (((60849/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 10 ∧ theta P (Entrance.Family.gauge .paired) 10 ≤ (((3219/5000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound11 (cuts : Result H) :
    (Frame.Block008.after[11]).contains H := by
  have lowerPaid := cuts ⟨22,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-17309/87500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨23,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((79561/350000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block008.t11 H
  change (((16999/25000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 11 ∧ theta P (Entrance.Family.gauge .paired) 11 ≤ (((35473/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound12 (cuts : Result H) :
    (Frame.Block008.after[12]).contains H := by
  have lowerPaid := cuts ⟨24,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-45699/175000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨25,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((104033/350000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block008.t12 H
  change (((9291/12500) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 12 ∧ theta P (Entrance.Family.gauge .paired) 12 ≤ (((38969/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound13 (cuts : Result H) :
    (Frame.Block008.after[13]).contains H := by
  have lowerPaid := cuts ⟨26,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-231551/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨27,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((6/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((252187/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block008.t13 H
  change (((81293/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 13 ∧ theta P (Entrance.Family.gauge .paired) 13 ≤ (((84241/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound14 (cuts : Result H) :
    (Frame.Block008.after[14]).contains H := by
  have lowerPaid := cuts ⟨28,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+(((-6/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-275973/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨29,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((6/7) : ℚ) : ℝ)*P.X 6+(((6/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((301439/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block008.t14 H
  change (((87639/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 14 ∧ theta P (Entrance.Family.gauge .paired) 14 ≤ (((91277/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound15 (cuts : Result H) :
    (Frame.Block008.after[15]).contains H := by
  have lowerPaid := cuts ⟨30,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+((((-6/7) : ℚ) : ℝ)*P.Y 6+((-1 : ℚ) : ℝ)*P.X 7)))))))))))))) ≤ (((-40941/87500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨31,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((6/7) : ℚ) : ℝ)*P.X 6+((((6/7) : ℚ) : ℝ)*P.Y 6+((1 : ℚ) : ℝ)*P.X 7)))))))))))))) ≤ (((349459/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block008.t15 H
  change (((23751/25000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 15 ∧ theta P (Entrance.Family.gauge .paired) 15 ≤ (((98137/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound16 (cuts : Result H) :
    (Frame.Block008.after[16]).contains H := by
  have lowerPaid := cuts ⟨32,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0)) ≤ (((-65409/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨33,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0)) ≤ (((91327/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((65409/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 0)) ∧ (Contraction.Ray.rad (P:=P) (.inner 0)) ≤ (((91327/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound17 (cuts : Result H) :
    (Frame.Block008.after[17]).contains H := by
  have lowerPaid := cuts ⟨34,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 1)) ≤ (((-109077/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨35,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 1)) ≤ (((57089/20000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109077/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 1)) ∧ (Contraction.Ray.rad (P:=P) (.inner 1)) ≤ (((57089/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound18 (cuts : Result H) :
    (Frame.Block008.after[18]).contains H := by
  have lowerPaid := cuts ⟨36,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2)) ≤ (((-7723/5000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨37,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2)) ≤ (((294597/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((7723/5000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 2)) ∧ (Contraction.Ray.rad (P:=P) (.inner 2)) ≤ (((294597/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound19 (cuts : Result H) :
    (Frame.Block008.after[19]).contains H := by
  have lowerPaid := cuts ⟨38,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 3)) ≤ (((-110533/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨39,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 3)) ≤ (((17317/6250) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((110533/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 3)) ∧ (Contraction.Ray.rad (P:=P) (.inner 3)) ≤ (((17317/6250) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound20 (cuts : Result H) :
    (Frame.Block008.after[20]).contains H := by
  have lowerPaid := cuts ⟨40,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4)) ≤ (((-147777/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨41,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4)) ≤ (((97279/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((147777/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 4)) ∧ (Contraction.Ray.rad (P:=P) (.inner 4)) ≤ (((97279/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound21 (cuts : Result H) :
    (Frame.Block008.after[21]).contains H := by
  have lowerPaid := cuts ⟨42,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 5)) ≤ (((-109077/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨43,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 5)) ≤ (((252013/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109077/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 5)) ∧ (Contraction.Ray.rad (P:=P) (.inner 5)) ≤ (((252013/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound22 (cuts : Result H) :
    (Frame.Block008.after[22]).contains H := by
  have lowerPaid := cuts ⟨44,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6)) ≤ (((-161153/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨45,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6)) ≤ (((108209/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((161153/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 6)) ∧ (Contraction.Ray.rad (P:=P) (.inner 6)) ≤ (((108209/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound23 (cuts : Result H) :
    (Frame.Block008.after[23]).contains H := by
  have lowerPaid := cuts ⟨46,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 7)) ≤ (((-27403/12500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨47,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 7)) ≤ (((264117/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((27403/12500) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 7)) ∧ (Contraction.Ray.rad (P:=P) (.inner 7)) ≤ (((264117/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound24 (cuts : Result H) :
    (Frame.Block008.after[24]).contains H := by
  have lowerPaid := cuts ⟨48,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8)) ≤ (((-160511/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨49,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8)) ≤ (((4301/2000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((160511/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 8)) ∧ (Contraction.Ray.rad (P:=P) (.inner 8)) ≤ (((4301/2000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound25 (cuts : Result H) :
    (Frame.Block008.after[25]).contains H := by
  have lowerPaid := cuts ⟨50,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 9)) ≤ (((-109367/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨51,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 9)) ≤ (((131501/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109367/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 9)) ∧ (Contraction.Ray.rad (P:=P) (.inner 9)) ≤ (((131501/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound26 (cuts : Result H) :
    (Frame.Block008.after[26]).contains H := by
  have lowerPaid := cuts ⟨52,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10)) ≤ (((-81649/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨53,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10)) ≤ (((220709/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((81649/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 10)) ∧ (Contraction.Ray.rad (P:=P) (.inner 10)) ≤ (((220709/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound27 (cuts : Result H) :
    (Frame.Block008.after[27]).contains H := by
  have lowerPaid := cuts ⟨54,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 11)) ≤ (((-218561/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨55,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 11)) ≤ (((131173/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((218561/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 11)) ∧ (Contraction.Ray.rad (P:=P) (.inner 11)) ≤ (((131173/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound28 (cuts : Result H) :
    (Frame.Block008.after[28]).contains H := by
  have lowerPaid := cuts ⟨56,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12)) ≤ (((-158737/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨57,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12)) ≤ (((212143/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((158737/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 12)) ∧ (Contraction.Ray.rad (P:=P) (.inner 12)) ≤ (((212143/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound29 (cuts : Result H) :
    (Frame.Block008.after[29]).contains H := by
  have lowerPaid := cuts ⟨58,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 13)) ≤ (((-109417/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨59,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 13)) ≤ (((13131/5000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109417/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 13)) ∧ (Contraction.Ray.rad (P:=P) (.inner 13)) ≤ (((13131/5000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound30 (cuts : Result H) :
    (Frame.Block008.after[30]).contains H := by
  have lowerPaid := cuts ⟨60,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14)) ≤ (((-80029/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨61,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14)) ≤ (((214729/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((80029/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 14)) ∧ (Contraction.Ray.rad (P:=P) (.inner 14)) ≤ (((214729/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound31 (cuts : Result H) :
    (Frame.Block008.after[31]).contains H := by
  have lowerPaid := cuts ⟨62,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 15)) ≤ (((-109077/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨63,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 15)) ≤ (((4973/2000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109077/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 15)) ∧ (Contraction.Ray.rad (P:=P) (.inner 15)) ≤ (((4973/2000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound32 (cuts : Result H) :
    (Frame.Block008.after[32]).contains H := by
  have lowerPaid := cuts ⟨64,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ≤ (((-31149/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨65,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ≤ (((3461/4000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((31149/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ≤ (((3461/4000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound33 (cuts : Result H) :
    (Frame.Block008.after[33]).contains H := by
  have lowerPaid := cuts ⟨66,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ≤ (((-20699/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨67,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ≤ (((9963/10000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((20699/25000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ≤ (((9963/10000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound34 (cuts : Result H) :
    (Frame.Block008.after[34]).contains H := by
  have lowerPaid := cuts ⟨68,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ≤ (((-9781/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨69,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ≤ (((82463/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((9781/20000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ≤ (((82463/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound35 (cuts : Result H) :
    (Frame.Block008.after[35]).contains H := by
  have lowerPaid := cuts ⟨70,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ≤ (((-13067/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨71,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ≤ (((23673/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((13067/25000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ≤ (((23673/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound36 (cuts : Result H) :
    (Frame.Block008.after[36]).contains H := by
  have lowerPaid := cuts ⟨72,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ≤ (((-57333/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨73,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ≤ (((3441/4000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((57333/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ≤ (((3441/4000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound37 (cuts : Result H) :
    (Frame.Block008.after[37]).contains H := by
  have lowerPaid := cuts ⟨74,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ≤ (((-15061/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨75,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ≤ (((21639/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((15061/25000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ≤ (((21639/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound38 (cuts : Result H) :
    (Frame.Block008.after[38]).contains H := by
  have lowerPaid := cuts ⟨76,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ≤ (((-30417/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨77,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ≤ (((43989/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((30417/50000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ≤ (((43989/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound39 (cuts : Result H) :
    (Frame.Block008.after[39]).contains H := by
  have lowerPaid := cuts ⟨78,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ≤ (((-15169/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨79,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ≤ (((87507/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((15169/25000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ≤ (((87507/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound40 (cuts : Result H) :
    (Frame.Block008.after[40]).contains H := by
  have lowerPaid := cuts ⟨80,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ≤ (((-59351/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨81,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ≤ (((43009/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((59351/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ≤ (((43009/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound41 (cuts : Result H) :
    (Frame.Block008.after[41]).contains H := by
  have lowerPaid := cuts ⟨82,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+((-1 : ℚ) : ℝ)*P.Y 0) ≤ (((-689/12500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨83,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+((1 : ℚ) : ℝ)*P.Y 0) ≤ (((11977/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 1) = (P.X 0 + P.Y 0) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((689/12500) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 1) ∧ (Contraction.Diameter.path P 0 1) ≤ (((11977/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound42 (cuts : Result H) :
    (Frame.Block008.after[42]).contains H := by
  have lowerPaid := cuts ⟨84,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+((-1 : ℚ) : ℝ)*P.Y 1))) ≤ (((-3393/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨85,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((1 : ℚ) : ℝ)*P.Y 1))) ≤ (((11861/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 2) = (P.X 0 + P.Y 0 + P.X 1 + P.Y 1) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((3393/20000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 2) ∧ (Contraction.Diameter.path P 0 2) ≤ (((11861/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound43 (cuts : Result H) :
    (Frame.Block008.after[43]).contains H := by
  have lowerPaid := cuts ⟨86,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+((-1 : ℚ) : ℝ)*P.Y 2))))) ≤ (((-3021/10000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨87,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+((1 : ℚ) : ℝ)*P.Y 2))))) ≤ (((4683/12500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 3) = (P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((3021/10000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 3) ∧ (Contraction.Diameter.path P 0 3) ≤ (((4683/12500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound44 (cuts : Result H) :
    (Frame.Block008.after[44]).contains H := by
  have lowerPaid := cuts ⟨88,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3))))))) ≤ (((-21761/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨89,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3))))))) ≤ (((5113/10000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 4) = (P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((21761/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 4) ∧ (Contraction.Diameter.path P 0 4) ≤ (((5113/10000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound45 (cuts : Result H) :
    (Frame.Block008.after[45]).contains H := by
  have lowerPaid := cuts ⟨90,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((-35377/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨91,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((10679/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 5 3) = (P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((35377/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 5 3) ∧ (Contraction.Diameter.path P 5 3) ≤ (((10679/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound46 (cuts : Result H) :
    (Frame.Block008.after[46]).contains H := by
  have lowerPaid := cuts ⟨92,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))) ≤ (((-21989/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨93,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))) ≤ (((5759/20000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 6 2) = (P.X 6 + P.Y 6 + P.X 7 + P.Y 7) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((21989/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 6 2) ∧ (Contraction.Diameter.path P 6 2) ≤ (((5759/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound47 (cuts : Result H) :
    (Frame.Block008.after[47]).contains H := by
  have lowerPaid := cuts ⟨94,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7) ≤ (((-2229/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨95,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7) ≤ (((14629/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 7 1) = (P.X 7 + P.Y 7) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((2229/25000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 7 1) ∧ (Contraction.Diameter.path P 7 1) ≤ (((14629/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound48 (cuts : Result H) :
    (Frame.Block008.after[48]).contains H := by
  have lowerPaid := cuts ⟨96,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+((-1 : ℚ) : ℝ)*P.Y 1) ≤ (((-4673/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨97,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+((1 : ℚ) : ℝ)*P.Y 1) ≤ (((3609/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 1) = (P.X 1 + P.Y 1) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((4673/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 1) ∧ (Contraction.Diameter.path P 1 1) ≤ (((3609/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound49 (cuts : Result H) :
    (Frame.Block008.after[49]).contains H := by
  have lowerPaid := cuts ⟨98,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+((-1 : ℚ) : ℝ)*P.Y 2))) ≤ (((-11269/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨99,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+((1 : ℚ) : ℝ)*P.Y 2))) ≤ (((28443/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 2) = (P.X 1 + P.Y 1 + P.X 2 + P.Y 2) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((11269/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 2) ∧ (Contraction.Diameter.path P 1 2) ≤ (((28443/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound50 (cuts : Result H) :
    (Frame.Block008.after[50]).contains H := by
  have lowerPaid := cuts ⟨100,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3))))) ≤ (((-35921/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨101,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3))))) ≤ (((42091/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 3) = (P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((35921/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 3) ∧ (Contraction.Diameter.path P 1 3) ≤ (((42091/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound51 (cuts : Result H) :
    (Frame.Block008.after[51]).contains H := by
  have lowerPaid := cuts ⟨102,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4))))))) ≤ (((-24833/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨103,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4))))))) ≤ (((3481/6250) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 4) = (P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((24833/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 4) ∧ (Contraction.Diameter.path P 1 4) ≤ (((3481/6250) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound52 (cuts : Result H) :
    (Frame.Block008.after[52]).contains H := by
  have lowerPaid := cuts ⟨104,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((-7729/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨105,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((4519/12500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 6 3) = (P.X 6 + P.Y 6 + P.X 7 + P.Y 7 + P.X 0 + P.Y 0) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((7729/25000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 6 3) ∧ (Contraction.Diameter.path P 6 3) ≤ (((4519/12500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound53 (cuts : Result H) :
    (Frame.Block008.after[53]).contains H := by
  have lowerPaid := cuts ⟨106,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))) ≤ (((-18113/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨107,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))) ≤ (((21639/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 7 2) = (P.X 7 + P.Y 7 + P.X 0 + P.Y 0) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((18113/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 7 2) ∧ (Contraction.Diameter.path P 7 2) ≤ (((21639/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound54 (cuts : Result H) :
    (Frame.Block008.after[54]).contains H := by
  have lowerPaid := cuts ⟨108,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+((-1 : ℚ) : ℝ)*P.Y 2) ≤ (((-2153/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨109,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+((1 : ℚ) : ℝ)*P.Y 2) ≤ (((14993/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 1) = (P.X 2 + P.Y 2) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((2153/20000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 1) ∧ (Contraction.Diameter.path P 2 1) ≤ (((14993/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound55 (cuts : Result H) :
    (Frame.Block008.after[55]).contains H := by
  have lowerPaid := cuts ⟨110,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3))) ≤ (((-11811/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨111,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3))) ≤ (((29279/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 2) = (P.X 2 + P.Y 2 + P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((11811/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 2) ∧ (Contraction.Diameter.path P 2 2) ≤ (((29279/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound56 (cuts : Result H) :
    (Frame.Block008.after[56]).contains H := by
  have lowerPaid := cuts ⟨112,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4))))) ≤ (((-37147/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨113,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4))))) ≤ (((8637/20000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 3) = (P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((37147/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 3) ∧ (Contraction.Diameter.path P 2 3) ≤ (((8637/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound57 (cuts : Result H) :
    (Frame.Block008.after[57]).contains H := by
  have lowerPaid := cuts ⟨114,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5))))))) ≤ (((-2541/5000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨115,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5))))))) ≤ (((56939/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 4) = (P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((2541/5000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 4) ∧ (Contraction.Diameter.path P 2 4) ≤ (((56939/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound58 (cuts : Result H) :
    (Frame.Block008.after[58]).contains H := by
  have lowerPaid := cuts ⟨116,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((-14887/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨117,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((35387/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 7 3) = (P.X 7 + P.Y 7 + P.X 0 + P.Y 0 + P.X 1 + P.Y 1) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((14887/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 7 3) ∧ (Contraction.Diameter.path P 7 3) ≤ (((35387/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound59 (cuts : Result H) :
    (Frame.Block008.after[59]).contains H := by
  have lowerPaid := cuts ⟨118,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3) ≤ (((-5339/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨119,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3) ≤ (((14931/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 1) = (P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((5339/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 1) ∧ (Contraction.Diameter.path P 3 1) ≤ (((14931/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound60 (cuts : Result H) :
    (Frame.Block008.after[60]).contains H := by
  have lowerPaid := cuts ⟨120,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4))) ≤ (((-11843/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨121,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4))) ≤ (((7321/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 2) = (P.X 3 + P.Y 3 + P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((11843/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 2) ∧ (Contraction.Diameter.path P 3 2) ≤ (((7321/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound61 (cuts : Result H) :
    (Frame.Block008.after[61]).contains H := by
  have lowerPaid := cuts ⟨122,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5))))) ≤ (((-18601/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨123,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5))))) ≤ (((21557/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 3) = (P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((18601/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 3) ∧ (Contraction.Diameter.path P 3 3) ≤ (((21557/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound62 (cuts : Result H) :
    (Frame.Block008.after[62]).contains H := by
  have lowerPaid := cuts ⟨124,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6))))))) ≤ (((-2541/5000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨125,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6))))))) ≤ (((11339/20000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 4) = (P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((2541/5000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 4) ∧ (Contraction.Diameter.path P 3 4) ≤ (((11339/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound63 (cuts : Result H) :
    (Frame.Block008.after[63]).contains H := by
  have lowerPaid := cuts ⟨126,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4) ≤ (((-10959/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨127,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4) ≤ (((15013/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 4 1) = (P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((10959/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 4 1) ∧ (Contraction.Diameter.path P 4 1) ≤ (((15013/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound64 (cuts : Result H) :
    (Frame.Block008.after[64]).contains H := by
  have lowerPaid := cuts ⟨128,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5))) ≤ (((-2987/12500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨129,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5))) ≤ (((1177/4000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 4 2) = (P.X 4 + P.Y 4 + P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((2987/12500) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 4 2) ∧ (Contraction.Diameter.path P 4 2) ≤ (((1177/4000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound65 (cuts : Result H) :
    (Frame.Block008.after[65]).contains H := by
  have lowerPaid := cuts ⟨130,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6))))) ≤ (((-929/2500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨131,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6))))) ≤ (((43179/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 4 3) = (P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((929/2500) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 4 3) ∧ (Contraction.Diameter.path P 4 3) ≤ (((43179/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound66 (cuts : Result H) :
    (Frame.Block008.after[66]).contains H := by
  have lowerPaid := cuts ⟨132,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5) ≤ (((-10999/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨133,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5) ≤ (((15011/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 5 1) = (P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((10999/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 5 1) ∧ (Contraction.Diameter.path P 5 1) ≤ (((15011/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound67 (cuts : Result H) :
    (Frame.Block008.after[67]).contains H := by
  have lowerPaid := cuts ⟨134,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6))) ≤ (((-4761/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨135,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6))) ≤ (((29301/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 5 2) = (P.X 5 + P.Y 5 + P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((4761/20000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 5 2) ∧ (Contraction.Diameter.path P 5 2) ≤ (((29301/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound68 (cuts : Result H) :
    (Frame.Block008.after[68]).contains H := by
  have lowerPaid := cuts ⟨136,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6) ≤ (((-10701/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨137,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6) ≤ (((1869/12500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 6 1) = (P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((10701/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 6 1) ∧ (Contraction.Diameter.path P 6 1) ≤ (((1869/12500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

end

theorem advance (prior : Ready H Frame.Block008.before) : Ready H Frame.Block008.after := by
  have cuts : Result H := Contraction.Advance.cut (schedule4.stage ⟨2, by decide⟩) view actual_check _
    (Frame.Block008.box H prior) (paid H prior)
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
  · exact bound42 H cuts
  · exact bound43 H cuts
  · exact bound44 H cuts
  · exact bound45 H cuts
  · exact bound46 H cuts
  · exact bound47 H cuts
  · exact bound48 H cuts
  · exact bound49 H cuts
  · exact bound50 H cuts
  · exact bound51 H cuts
  · exact bound52 H cuts
  · exact bound53 H cuts
  · exact bound54 H cuts
  · exact bound55 H cuts
  · exact bound56 H cuts
  · exact bound57 H cuts
  · exact bound58 H cuts
  · exact bound59 H cuts
  · exact bound60 H cuts
  · exact bound61 H cuts
  · exact bound62 H cuts
  · exact bound63 H cuts
  · exact bound64 H cuts
  · exact bound65 H cuts
  · exact bound66 H cuts
  · exact bound67 H cuts
  · exact bound68 H cuts

end DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block008
