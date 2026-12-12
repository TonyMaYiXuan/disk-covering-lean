module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block003
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block003
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block004
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block005
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block004
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block005

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block003
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.N25.Lower.B16.Plane.Entrance
open scoped BigOperators

def view : Contraction.Replay.View where
  lower := Frame.Block003.lower
  upper := Frame.Block003.upper
  rows := Rows.Block037.data ++
    Rows.Block038.data ++
    Rows.Block039.data ++
    Rows.Block040.data ++
    Rows.Block041.data ++
    Rows.Block042.data ++
    Rows.Block043.data ++
    Rows.Block044.data ++
    Rows.Block045.data ++
    Rows.Block046.data ++
    Rows.Block047.data ++
    Rows.Block048.data ++
    Rows.Block049.data ++
    Rows.Block050.data ++
    Rows.Block051.data
  cuts := Frame.Block003.targets

theorem actual_check : (fun v : Contraction.Replay.View => v.check (schedule3.stage ⟨2, by decide⟩).stage) (view) = true := by
  native_decide

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct)

private theorem paid (prior : Ready H Frame.Block003.before) :
    Contraction.Replay.pays (coordinates H Frame.Block003.cols) view.rows := by
  simp only [view, List.append_assoc]
  apply Contraction.Replay.pays_append Rows.Block037.data _ (Rows.Block037.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block038.data _ (Rows.Block038.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block039.data _ (Rows.Block039.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block040.data _ (Rows.Block040.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block041.data _ (Rows.Block041.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block042.data _ (Rows.Block042.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block043.data _ (Rows.Block043.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block044.data _ (Rows.Block044.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block045.data _ (Rows.Block045.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block046.data _ (Rows.Block046.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block047.data _ (Rows.Block047.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block048.data _ (Rows.Block048.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block049.data _ (Rows.Block049.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block050.data _ (Rows.Block050.sound H prior)
  exact Rows.Block051.sound H prior

private def Result : Prop := ∀ i : Fin Frame.Block003.targets.length,
  Contraction.Replay.paid (coordinates H Frame.Block003.cols) (Frame.Block003.targets.get i)

section
set_option maxRecDepth 2048

private theorem bound0 (cuts : Result H) :
    (Frame.Block003.after[0]).contains H := by
  have lowerPaid := cuts ⟨0,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((6/7) : ℚ) : ℝ)*P.X 0+((((6/7) : ℚ) : ℝ)*P.Y 0+((((6/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((66541/140000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨1,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((-6/7) : ℚ) : ℝ)*P.X 0+((((-6/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-310557/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block003.t0 H
  change (((137/20000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 0 ∧ theta P (Entrance.Family.gauge .distinct) 0 ≤ (((3849/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound1 (cuts : Result H) :
    (Frame.Block003.after[1]).contains H := by
  have lowerPaid := cuts ⟨2,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((6/7) : ℚ) : ℝ)*P.Y 0+((((6/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((314477/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨3,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((-6/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-55607/140000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block003.t1 H
  change (((3289/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 1 ∧ theta P (Entrance.Family.gauge .distinct) 1 ≤ (((1699/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound2 (cuts : Result H) :
    (Frame.Block003.after[2]).contains H := by
  have lowerPaid := cuts ⟨4,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((6/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((2161/5600) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨5,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-57467/175000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block003.t2 H
  change (((77/800) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 2 ∧ theta P (Entrance.Family.gauge .distinct) 2 ≤ (((961/6250) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound3 (cuts : Result H) :
    (Frame.Block003.after[3]).contains H := by
  have lowerPaid := cuts ⟨6,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((44393/140000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨7,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-185523/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block003.t3 H
  change (((3301/20000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 3 ∧ theta P (Entrance.Family.gauge .distinct) 3 ≤ (((21711/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound4 (cuts : Result H) :
    (Frame.Block003.after[4]).contains H := by
  have lowerPaid := cuts ⟨8,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((47359/175000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨9,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-20911/87500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block003.t4 H
  change (((661/3125) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 4 ∧ theta P (Entrance.Family.gauge .distinct) 4 ≤ (((6079/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound5 (cuts : Result H) :
    (Frame.Block003.after[5]).contains H := by
  have lowerPaid := cuts ⟨10,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((142921/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨11,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-12771/70000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block003.t5 H
  change (((27797/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 5 ∧ theta P (Entrance.Family.gauge .distinct) 5 ≤ (((2997/10000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound6 (cuts : Result H) :
    (Frame.Block003.after[6]).contains H := by
  have lowerPaid := cuts ⟨12,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((19039/140000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨13,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-38291/350000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block003.t6 H
  change (((6923/20000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 6 ∧ theta P (Entrance.Family.gauge .distinct) 6 ≤ (((18637/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound7 (cuts : Result H) :
    (Frame.Block003.after[7]).contains H := by
  have lowerPaid := cuts ⟨14,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((46797/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨15,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-1601/35000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block003.t7 H
  change (((41529/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 7 ∧ theta P (Entrance.Family.gauge .distinct) 7 ≤ (((1091/2500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound8 (cuts : Result H) :
    (Frame.Block003.after[8]).contains H := by
  have lowerPaid := cuts ⟨16,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((2739/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨17,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((1579/70000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block003.t8 H
  change (((47823/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 8 ∧ theta P (Entrance.Family.gauge .distinct) 8 ≤ (((5047/10000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound9 (cuts : Result H) :
    (Frame.Block003.after[9]).contains H := by
  have lowerPaid := cuts ⟨18,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-227/3500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨19,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((30057/350000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block003.t9 H
  change (((547/1000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 9 ∧ theta P (Entrance.Family.gauge .distinct) 9 ≤ (((28401/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound10 (cuts : Result H) :
    (Frame.Block003.after[10]).contains H := by
  have lowerPaid := cuts ⟨20,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-91117/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨21,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((108883/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block003.t10 H
  change (((61231/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 10 ∧ theta P (Entrance.Family.gauge .distinct) 10 ≤ (((63769/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound11 (cuts : Result H) :
    (Frame.Block003.after[11]).contains H := by
  have lowerPaid := cuts ⟨22,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-69943/350000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨23,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((773/3500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block003.t11 H
  change (((34099/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 11 ∧ theta P (Entrance.Family.gauge .distinct) 11 ≤ (((703/1000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound12 (cuts : Result H) :
    (Frame.Block003.after[12]).contains H := by
  have lowerPaid := cuts ⟨24,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-18421/70000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨25,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((202739/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block003.t12 H
  change (((7453/10000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 12 ∧ theta P (Entrance.Family.gauge .distinct) 12 ≤ (((77177/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound13 (cuts : Result H) :
    (Frame.Block003.after[13]).contains H := by
  have lowerPaid := cuts ⟨26,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-11601/35000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨27,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((6/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((246797/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block003.t13 H
  change (((1017/1250) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 13 ∧ theta P (Entrance.Family.gauge .distinct) 13 ≤ (((83471/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound14 (cuts : Result H) :
    (Frame.Block003.after[14]).contains H := by
  have lowerPaid := cuts ⟨28,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+(((-6/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-138291/350000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨29,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((6/7) : ℚ) : ℝ)*P.X 6+(((6/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((59039/140000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block003.t14 H
  change (((43863/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 14 ∧ theta P (Entrance.Family.gauge .distinct) 14 ≤ (((18077/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound15 (cuts : Result H) :
    (Frame.Block003.after[15]).contains H := by
  have lowerPaid := cuts ⟨30,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+((((-6/7) : ℚ) : ℝ)*P.Y 6+((-1 : ℚ) : ℝ)*P.X 7)))))))))))))) ≤ (((-32771/70000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨31,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((6/7) : ℚ) : ℝ)*P.X 6+((((6/7) : ℚ) : ℝ)*P.Y 6+((1 : ℚ) : ℝ)*P.X 7)))))))))))))) ≤ (((342921/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block003.t15 H
  change (((9503/10000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 15 ∧ theta P (Entrance.Family.gauge .distinct) 15 ≤ (((97203/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound16 (cuts : Result H) :
    (Frame.Block003.after[16]).contains H := by
  have lowerPaid := cuts ⟨32,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0)) ≤ (((-144213/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨33,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0)) ≤ (((227/125) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((144213/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 0)) ∧ (Contraction.Ray.rad (P:=P) (.inner 0)) ≤ (((227/125) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound17 (cuts : Result H) :
    (Frame.Block003.after[17]).contains H := by
  have lowerPaid := cuts ⟨34,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 1)) ≤ (((-230953/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨35,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 1)) ≤ (((281383/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((230953/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 1)) ∧ (Contraction.Ray.rad (P:=P) (.inner 1)) ≤ (((281383/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound18 (cuts : Result H) :
    (Frame.Block003.after[18]).contains H := by
  have lowerPaid := cuts ⟨36,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2)) ≤ (((-35047/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨37,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2)) ≤ (((296979/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((35047/20000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 2)) ∧ (Contraction.Ray.rad (P:=P) (.inner 2)) ≤ (((296979/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound19 (cuts : Result H) :
    (Frame.Block003.after[19]).contains H := by
  have lowerPaid := cuts ⟨38,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 3)) ≤ (((-230953/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨39,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 3)) ≤ (((281383/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((230953/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 3)) ∧ (Contraction.Ray.rad (P:=P) (.inner 3)) ≤ (((281383/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound20 (cuts : Result H) :
    (Frame.Block003.after[20]).contains H := by
  have lowerPaid := cuts ⟨40,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4)) ≤ (((-144213/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨41,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4)) ≤ (((227/125) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((144213/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 4)) ∧ (Contraction.Ray.rad (P:=P) (.inner 4)) ≤ (((227/125) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound21 (cuts : Result H) :
    (Frame.Block003.after[21]).contains H := by
  have lowerPaid := cuts ⟨42,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 5)) ≤ (((-219607/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨43,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 5)) ≤ (((48263/20000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((219607/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 5)) ∧ (Contraction.Ray.rad (P:=P) (.inner 5)) ≤ (((48263/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound22 (cuts : Result H) :
    (Frame.Block003.after[22]).contains H := by
  have lowerPaid := cuts ⟨44,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6)) ≤ (((-167901/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨45,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6)) ≤ (((207339/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((167901/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 6)) ∧ (Contraction.Ray.rad (P:=P) (.inner 6)) ≤ (((207339/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound23 (cuts : Result H) :
    (Frame.Block003.after[23]).contains H := by
  have lowerPaid := cuts ⟨46,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 7)) ≤ (((-222359/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨47,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 7)) ≤ (((5117/2000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((222359/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 7)) ∧ (Contraction.Ray.rad (P:=P) (.inner 7)) ≤ (((5117/2000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound24 (cuts : Result H) :
    (Frame.Block003.after[24]).contains H := by
  have lowerPaid := cuts ⟨48,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8)) ≤ (((-20539/12500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨49,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8)) ≤ (((203017/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((20539/12500) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 8)) ∧ (Contraction.Ray.rad (P:=P) (.inner 8)) ≤ (((203017/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound25 (cuts : Result H) :
    (Frame.Block003.after[25]).contains H := by
  have lowerPaid := cuts ⟨50,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 9)) ≤ (((-110937/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨51,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 9)) ≤ (((63497/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((110937/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 9)) ∧ (Contraction.Ray.rad (P:=P) (.inner 9)) ≤ (((63497/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound26 (cuts : Result H) :
    (Frame.Block003.after[26]).contains H := by
  have lowerPaid := cuts ⟨52,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10)) ≤ (((-84869/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨53,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10)) ≤ (((205839/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((84869/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 10)) ∧ (Contraction.Ray.rad (P:=P) (.inner 10)) ≤ (((205839/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound27 (cuts : Result H) :
    (Frame.Block003.after[27]).contains H := by
  have lowerPaid := cuts ⟨54,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 11)) ≤ (((-110937/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨55,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 11)) ≤ (((253987/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((110937/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 11)) ∧ (Contraction.Ray.rad (P:=P) (.inner 11)) ≤ (((253987/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound28 (cuts : Result H) :
    (Frame.Block003.after[28]).contains H := by
  have lowerPaid := cuts ⟨56,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12)) ≤ (((-20539/12500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨57,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12)) ≤ (((203017/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((20539/12500) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 12)) ∧ (Contraction.Ray.rad (P:=P) (.inner 12)) ≤ (((203017/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound29 (cuts : Result H) :
    (Frame.Block003.after[29]).contains H := by
  have lowerPaid := cuts ⟨58,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 13)) ≤ (((-222359/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨59,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 13)) ≤ (((255849/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((222359/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 13)) ∧ (Contraction.Ray.rad (P:=P) (.inner 13)) ≤ (((255849/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound30 (cuts : Result H) :
    (Frame.Block003.after[30]).contains H := by
  have lowerPaid := cuts ⟨60,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14)) ≤ (((-167901/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨61,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14)) ≤ (((207339/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((167901/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 14)) ∧ (Contraction.Ray.rad (P:=P) (.inner 14)) ≤ (((207339/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound31 (cuts : Result H) :
    (Frame.Block003.after[31]).contains H := by
  have lowerPaid := cuts ⟨62,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 15)) ≤ (((-219607/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨63,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 15)) ≤ (((120657/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((219607/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 15)) ∧ (Contraction.Ray.rad (P:=P) (.inner 15)) ≤ (((120657/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound32 (cuts : Result H) :
    (Frame.Block003.after[32]).contains H := by
  have lowerPaid := cuts ⟨64,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ≤ (((-40827/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨65,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ≤ (((46007/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((40827/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ≤ (((46007/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound33 (cuts : Result H) :
    (Frame.Block003.after[33]).contains H := by
  have lowerPaid := cuts ⟨66,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ≤ (((-87921/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨67,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ≤ (((98949/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((87921/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ≤ (((98949/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound34 (cuts : Result H) :
    (Frame.Block003.after[34]).contains H := by
  have lowerPaid := cuts ⟨68,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ≤ (((-58989/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨69,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ≤ (((82153/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((58989/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ≤ (((82153/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound35 (cuts : Result H) :
    (Frame.Block003.after[35]).contains H := by
  have lowerPaid := cuts ⟨70,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ≤ (((-40827/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨71,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ≤ (((92013/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((40827/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ≤ (((92013/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound36 (cuts : Result H) :
    (Frame.Block003.after[36]).contains H := by
  have lowerPaid := cuts ⟨72,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ≤ (((-58989/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨73,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ≤ (((41077/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((58989/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ≤ (((41077/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound37 (cuts : Result H) :
    (Frame.Block003.after[37]).contains H := by
  have lowerPaid := cuts ⟨74,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ≤ (((-7919/12500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨75,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ≤ (((3297/4000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((7919/12500) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ≤ (((3297/4000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound38 (cuts : Result H) :
    (Frame.Block003.after[38]).contains H := by
  have lowerPaid := cuts ⟨76,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ≤ (((-64993/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨77,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ≤ (((4169/5000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((64993/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ≤ (((4169/5000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound39 (cuts : Result H) :
    (Frame.Block003.after[39]).contains H := by
  have lowerPaid := cuts ⟨78,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ≤ (((-64993/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨79,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ≤ (((4169/5000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((64993/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ≤ (((4169/5000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound40 (cuts : Result H) :
    (Frame.Block003.after[40]).contains H := by
  have lowerPaid := cuts ⟨80,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ≤ (((-7919/12500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨81,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ≤ (((3297/4000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((7919/12500) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ≤ (((3297/4000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound41 (cuts : Result H) :
    (Frame.Block003.after[41]).contains H := by
  have lowerPaid := cuts ⟨82,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+((-1 : ℚ) : ℝ)*P.Y 0) ≤ (((-7037/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨83,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+((1 : ℚ) : ℝ)*P.Y 0) ≤ (((12951/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 1) = (P.X 0 + P.Y 0) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((7037/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 1) ∧ (Contraction.Diameter.path P 0 1) ≤ (((12951/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound42 (cuts : Result H) :
    (Frame.Block003.after[42]).contains H := by
  have lowerPaid := cuts ⟨84,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+((-1 : ℚ) : ℝ)*P.Y 1))) ≤ (((-3597/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨85,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((1 : ℚ) : ℝ)*P.Y 1))) ≤ (((22487/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 2) = (P.X 0 + P.Y 0 + P.X 1 + P.Y 1) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((3597/20000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 2) ∧ (Contraction.Diameter.path P 0 2) ≤ (((22487/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound43 (cuts : Result H) :
    (Frame.Block003.after[43]).contains H := by
  have lowerPaid := cuts ⟨86,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+((-1 : ℚ) : ℝ)*P.Y 2))))) ≤ (((-1251/4000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨87,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+((1 : ℚ) : ℝ)*P.Y 2))))) ≤ (((17993/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 3) = (P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((1251/4000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 3) ∧ (Contraction.Diameter.path P 0 3) ≤ (((17993/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound44 (cuts : Result H) :
    (Frame.Block003.after[44]).contains H := by
  have lowerPaid := cuts ⟨88,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3))))))) ≤ (((-8873/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨89,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3))))))) ≤ (((49271/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 4) = (P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((8873/20000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 4) ∧ (Contraction.Diameter.path P 0 4) ≤ (((49271/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound45 (cuts : Result H) :
    (Frame.Block003.after[45]).contains H := by
  have lowerPaid := cuts ⟨90,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((-7471/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨91,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((21067/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 5 3) = (P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((7471/20000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 5 3) ∧ (Contraction.Diameter.path P 5 3) ≤ (((21067/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound46 (cuts : Result H) :
    (Frame.Block003.after[46]).contains H := by
  have lowerPaid := cuts ⟨92,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))) ≤ (((-1203/5000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨93,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))) ≤ (((7113/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 6 2) = (P.X 6 + P.Y 6 + P.X 7 + P.Y 7) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((1203/5000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 6 2) ∧ (Contraction.Diameter.path P 6 2) ≤ (((7113/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound47 (cuts : Result H) :
    (Frame.Block003.after[47]).contains H := by
  have lowerPaid := cuts ⟨94,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7) ≤ (((-11119/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨95,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7) ≤ (((7283/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 7 1) = (P.X 7 + P.Y 7) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((11119/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 7 1) ∧ (Contraction.Diameter.path P 7 1) ≤ (((7283/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound48 (cuts : Result H) :
    (Frame.Block003.after[48]).contains H := by
  have lowerPaid := cuts ⟨96,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+((-1 : ℚ) : ℝ)*P.Y 1) ≤ (((-7037/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨97,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+((1 : ℚ) : ℝ)*P.Y 1) ≤ (((12951/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 1) = (P.X 1 + P.Y 1) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((7037/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 1) ∧ (Contraction.Diameter.path P 1 1) ≤ (((12951/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound49 (cuts : Result H) :
    (Frame.Block003.after[49]).contains H := by
  have lowerPaid := cuts ⟨98,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+((-1 : ℚ) : ℝ)*P.Y 2))) ≤ (((-10041/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨99,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+((1 : ℚ) : ℝ)*P.Y 2))) ≤ (((26637/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 2) = (P.X 1 + P.Y 1 + P.X 2 + P.Y 2) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((10041/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 2) ∧ (Contraction.Diameter.path P 1 2) ≤ (((26637/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound50 (cuts : Result H) :
    (Frame.Block003.after[50]).contains H := by
  have lowerPaid := cuts ⟨100,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3))))) ≤ (((-8273/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨101,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3))))) ≤ (((40029/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 3) = (P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((8273/25000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 3) ∧ (Contraction.Diameter.path P 1 3) ≤ (((40029/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound51 (cuts : Result H) :
    (Frame.Block003.after[51]).contains H := by
  have lowerPaid := cuts ⟨102,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4))))))) ≤ (((-93/200) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨103,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4))))))) ≤ (((107/200) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 4) = (P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((93/200) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 4) ∧ (Contraction.Diameter.path P 1 4) ≤ (((107/200) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound52 (cuts : Result H) :
    (Frame.Block003.after[52]).contains H := by
  have lowerPaid := cuts ⟨104,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((-8273/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨105,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((40029/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 6 3) = (P.X 6 + P.Y 6 + P.X 7 + P.Y 7 + P.X 0 + P.Y 0) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((8273/25000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 6 3) ∧ (Contraction.Diameter.path P 6 3) ≤ (((40029/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound53 (cuts : Result H) :
    (Frame.Block003.after[53]).contains H := by
  have lowerPaid := cuts ⟨106,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))) ≤ (((-20081/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨107,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))) ≤ (((26637/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 7 2) = (P.X 7 + P.Y 7 + P.X 0 + P.Y 0) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((20081/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 7 2) ∧ (Contraction.Diameter.path P 7 2) ≤ (((26637/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound54 (cuts : Result H) :
    (Frame.Block003.after[54]).contains H := by
  have lowerPaid := cuts ⟨108,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+((-1 : ℚ) : ℝ)*P.Y 2) ≤ (((-11119/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨109,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+((1 : ℚ) : ℝ)*P.Y 2) ≤ (((7283/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 1) = (P.X 2 + P.Y 2) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((11119/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 1) ∧ (Contraction.Diameter.path P 2 1) ≤ (((7283/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound55 (cuts : Result H) :
    (Frame.Block003.after[55]).contains H := by
  have lowerPaid := cuts ⟨110,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3))) ≤ (((-1203/5000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨111,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3))) ≤ (((7113/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 2) = (P.X 2 + P.Y 2 + P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((1203/5000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 2) ∧ (Contraction.Diameter.path P 2 2) ≤ (((7113/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound56 (cuts : Result H) :
    (Frame.Block003.after[56]).contains H := by
  have lowerPaid := cuts ⟨112,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4))))) ≤ (((-7471/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨113,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4))))) ≤ (((21067/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 3) = (P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((7471/20000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 3) ∧ (Contraction.Diameter.path P 2 3) ≤ (((21067/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound57 (cuts : Result H) :
    (Frame.Block003.after[57]).contains H := by
  have lowerPaid := cuts ⟨114,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5))))))) ≤ (((-50729/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨115,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5))))))) ≤ (((11127/20000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 4) = (P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((50729/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 4) ∧ (Contraction.Diameter.path P 2 4) ≤ (((11127/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound58 (cuts : Result H) :
    (Frame.Block003.after[58]).contains H := by
  have lowerPaid := cuts ⟨116,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((-7819/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨117,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((17993/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 7 3) = (P.X 7 + P.Y 7 + P.X 0 + P.Y 0 + P.X 1 + P.Y 1) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((7819/25000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 7 3) ∧ (Contraction.Diameter.path P 7 3) ≤ (((17993/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound59 (cuts : Result H) :
    (Frame.Block003.after[59]).contains H := by
  have lowerPaid := cuts ⟨118,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3) ≤ (((-2263/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨119,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3) ≤ (((2921/20000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 1) = (P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((2263/20000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 1) ∧ (Contraction.Diameter.path P 3 1) ≤ (((2921/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound60 (cuts : Result H) :
    (Frame.Block003.after[60]).contains H := by
  have lowerPaid := cuts ⟨120,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4))) ≤ (((-12197/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨121,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4))) ≤ (((7101/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 2) = (P.X 3 + P.Y 3 + P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((12197/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 2) ∧ (Contraction.Diameter.path P 3 2) ≤ (((7101/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound61 (cuts : Result H) :
    (Frame.Block003.after[61]).contains H := by
  have lowerPaid := cuts ⟨122,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5))))) ≤ (((-1507/4000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨123,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5))))) ≤ (((42079/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 3) = (P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((1507/4000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 3) ∧ (Contraction.Diameter.path P 3 3) ≤ (((42079/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound62 (cuts : Result H) :
    (Frame.Block003.after[62]).contains H := by
  have lowerPaid := cuts ⟨124,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6))))))) ≤ (((-25449/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨125,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6))))))) ≤ (((27673/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 4) = (P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((25449/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 4) ∧ (Contraction.Diameter.path P 3 4) ≤ (((27673/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound63 (cuts : Result H) :
    (Frame.Block003.after[63]).contains H := by
  have lowerPaid := cuts ⟨126,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4) ≤ (((-11639/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨127,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4) ≤ (((3663/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 4 1) = (P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((11639/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 4 1) ∧ (Contraction.Diameter.path P 4 1) ≤ (((3663/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound64 (cuts : Result H) :
    (Frame.Block003.after[64]).contains H := by
  have lowerPaid := cuts ⟨128,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5))) ≤ (((-24643/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨129,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5))) ≤ (((28511/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 4 2) = (P.X 4 + P.Y 4 + P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((24643/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 4 2) ∧ (Contraction.Diameter.path P 4 2) ≤ (((28511/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound65 (cuts : Result H) :
    (Frame.Block003.after[65]).contains H := by
  have lowerPaid := cuts ⟨130,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6))))) ≤ (((-1507/4000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨131,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6))))) ≤ (((42079/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 4 3) = (P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((1507/4000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 4 3) ∧ (Contraction.Diameter.path P 4 3) ≤ (((42079/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound66 (cuts : Result H) :
    (Frame.Block003.after[66]).contains H := by
  have lowerPaid := cuts ⟨132,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5) ≤ (((-11639/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨133,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5) ≤ (((3663/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 5 1) = (P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((11639/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 5 1) ∧ (Contraction.Diameter.path P 5 1) ≤ (((3663/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound67 (cuts : Result H) :
    (Frame.Block003.after[67]).contains H := by
  have lowerPaid := cuts ⟨134,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6))) ≤ (((-4879/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨135,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6))) ≤ (((7101/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 5 2) = (P.X 5 + P.Y 5 + P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((4879/20000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 5 2) ∧ (Contraction.Diameter.path P 5 2) ≤ (((7101/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound68 (cuts : Result H) :
    (Frame.Block003.after[68]).contains H := by
  have lowerPaid := cuts ⟨136,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6) ≤ (((-2263/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨137,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6) ≤ (((2921/20000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 6 1) = (P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((2263/20000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 6 1) ∧ (Contraction.Diameter.path P 6 1) ≤ (((2921/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

end

theorem advance (prior : Ready H Frame.Block003.before) : Ready H Frame.Block003.after := by
  have cuts : Result H := Contraction.Advance.cut (schedule3.stage ⟨2, by decide⟩) view actual_check _
    (Frame.Block003.box H prior) (paid H prior)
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

end DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block003
