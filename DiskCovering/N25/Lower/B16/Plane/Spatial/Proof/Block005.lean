module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block005
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block006
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block006
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block007

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block005
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.N25.Lower.B16.Plane.Entrance
open scoped BigOperators

def view : Contraction.Replay.View where
  lower := Frame.Block005.lower
  upper := Frame.Block005.upper
  rows := Rows.Block064.data ++
    Rows.Block065.data ++
    Rows.Block066.data ++
    Rows.Block067.data ++
    Rows.Block068.data ++
    Rows.Block069.data ++
    Rows.Block070.data ++
    Rows.Block071.data ++
    Rows.Block072.data ++
    Rows.Block073.data
  cuts := Frame.Block005.targets

theorem actual_check : (fun v : Contraction.Replay.View => v.check (schedule3.stage ⟨4, by decide⟩).stage) (view) = true := by
  native_decide

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct)

private theorem paid (prior : Ready H Frame.Block005.before) :
    Contraction.Replay.pays (coordinates H Frame.Block005.cols) view.rows := by
  simp only [view, List.append_assoc]
  apply Contraction.Replay.pays_append Rows.Block064.data _ (Rows.Block064.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block065.data _ (Rows.Block065.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block066.data _ (Rows.Block066.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block067.data _ (Rows.Block067.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block068.data _ (Rows.Block068.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block069.data _ (Rows.Block069.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block070.data _ (Rows.Block070.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block071.data _ (Rows.Block071.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block072.data _ (Rows.Block072.sound H prior)
  exact Rows.Block073.sound H prior

private def Result : Prop := ∀ i : Fin Frame.Block005.targets.length,
  Contraction.Replay.paid (coordinates H Frame.Block005.cols) (Frame.Block005.targets.get i)

section
set_option maxRecDepth 2048

private theorem bound0 (cuts : Result H) :
    (Frame.Block005.after[0]).contains H := by
  have lowerPaid := cuts ⟨0,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((6/7) : ℚ) : ℝ)*P.X 0+((((6/7) : ℚ) : ℝ)*P.Y 0+((((6/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((323969/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨1,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((-6/7) : ℚ) : ℝ)*P.X 0+((((-6/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-316857/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block005.t0 H
  change (((1933/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 0 ∧ theta P (Entrance.Family.gauge .distinct) 0 ≤ (((2949/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound1 (cuts : Result H) :
    (Frame.Block005.after[1]).contains H := by
  have lowerPaid := cuts ⟨2,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((6/7) : ℚ) : ℝ)*P.Y 0+((((6/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((305041/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨3,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((-6/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-286673/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block005.t1 H
  change (((4637/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 1 ∧ theta P (Entrance.Family.gauge .distinct) 1 ≤ (((7261/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound2 (cuts : Result H) :
    (Frame.Block005.after[2]).contains H := by
  have lowerPaid := cuts ⟨4,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((6/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((129921/350000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨5,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-120079/350000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block005.t2 H
  change (((5547/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 2 ∧ theta P (Entrance.Family.gauge .distinct) 2 ≤ (((6953/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound3 (cuts : Result H) :
    (Frame.Block005.after[3]).contains H := by
  have lowerPaid := cuts ⟨6,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((213327/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨7,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-194959/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block005.t3 H
  change (((17739/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 3 ∧ theta P (Entrance.Family.gauge .distinct) 3 ≤ (((20363/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound4 (cuts : Result H) :
    (Frame.Block005.after[4]).contains H := by
  have lowerPaid := cuts ⟨8,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((183143/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨9,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-176031/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block005.t4 H
  change (((22051/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 4 ∧ theta P (Entrance.Family.gauge .distinct) 4 ≤ (((23067/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound5 (cuts : Result H) :
    (Frame.Block005.after[5]).contains H := by
  have lowerPaid := cuts ⟨10,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((69469/350000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨11,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-6697/35000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block005.t5 H
  change (((14183/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 5 ∧ theta P (Entrance.Family.gauge .distinct) 5 ≤ (((727/2500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound6 (cuts : Result H) :
    (Frame.Block005.after[6]).contains H := by
  have lowerPaid := cuts ⟨12,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((89903/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨13,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-41889/350000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block005.t6 H
  change (((35371/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 6 ∧ theta P (Entrance.Family.gauge .distinct) 6 ≤ (((18123/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound7 (cuts : Result H) :
    (Frame.Block005.after[7]).contains H := by
  have lowerPaid := cuts ⟨14,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((42513/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨15,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-37753/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block005.t7 H
  change (((42141/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 7 ∧ theta P (Entrance.Family.gauge .distinct) 7 ≤ (((42821/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound8 (cuts : Result H) :
    (Frame.Block005.after[8]).contains H := by
  have lowerPaid := cuts ⟨16,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-277/70000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨17,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((2173/175000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block005.t8 H
  change (((4861/10000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 8 ∧ theta P (Entrance.Family.gauge .distinct) 8 ≤ (((3091/6250) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound9 (cuts : Result H) :
    (Frame.Block005.after[9]).contains H := by
  have lowerPaid := cuts ⟨18,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-12421/175000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨19,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((54983/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block005.t9 H
  change (((3457/6250) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 9 ∧ theta P (Entrance.Family.gauge .distinct) 9 ≤ (((56069/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound10 (cuts : Result H) :
    (Frame.Block005.after[10]).contains H := by
  have lowerPaid := cuts ⟨20,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-4839/35000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨21,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((5161/35000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block005.t10 H
  change (((1551/2500) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 10 ∧ theta P (Entrance.Family.gauge .distinct) 10 ≤ (((787/1250) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound11 (cuts : Result H) :
    (Frame.Block005.after[11]).contains H := by
  have lowerPaid := cuts ⟨22,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-4532/21875) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨23,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((37579/175000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block005.t11 H
  change (((17233/25000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 11 ∧ theta P (Entrance.Family.gauge .distinct) 11 ≤ (((8711/12500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound12 (cuts : Result H) :
    (Frame.Block005.after[12]).contains H := by
  have lowerPaid := cuts ⟨24,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-47827/175000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨25,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((19723/70000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block005.t12 H
  change (((9443/12500) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 12 ∧ theta P (Entrance.Family.gauge .distinct) 12 ≤ (((7639/10000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound13 (cuts : Result H) :
    (Frame.Block005.after[13]).contains H := by
  have lowerPaid := cuts ⟨26,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-237753/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨27,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((6/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((242513/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block005.t13 H
  change (((82179/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 13 ∧ theta P (Entrance.Family.gauge .distinct) 13 ≤ (((82859/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound14 (cuts : Result H) :
    (Frame.Block005.after[14]).contains H := by
  have lowerPaid := cuts ⟨28,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+(((-6/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-141889/350000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨29,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((6/7) : ℚ) : ℝ)*P.X 6+(((6/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((289903/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block005.t14 H
  change (((44377/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 14 ∧ theta P (Entrance.Family.gauge .distinct) 14 ≤ (((89629/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound15 (cuts : Result H) :
    (Frame.Block005.after[15]).contains H := by
  have lowerPaid := cuts ⟨30,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+((((-6/7) : ℚ) : ℝ)*P.Y 6+((-1 : ℚ) : ℝ)*P.X 7)))))))))))))) ≤ (((-16697/35000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨31,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((6/7) : ℚ) : ℝ)*P.X 6+((((6/7) : ℚ) : ℝ)*P.Y 6+((1 : ℚ) : ℝ)*P.X 7)))))))))))))) ≤ (((169469/350000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block005.t15 H
  change (((1199/1250) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 15 ∧ theta P (Entrance.Family.gauge .distinct) 15 ≤ (((48317/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound16 (cuts : Result H) :
    (Frame.Block005.after[16]).contains H := by
  have lowerPaid := cuts ⟨32,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0)) ≤ (((-76459/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨33,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0)) ≤ (((168501/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((76459/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 0)) ∧ (Contraction.Ray.rad (P:=P) (.inner 0)) ≤ (((168501/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound17 (cuts : Result H) :
    (Frame.Block005.after[17]).contains H := by
  have lowerPaid := cuts ⟨34,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 1)) ≤ (((-242351/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨35,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 1)) ≤ (((26197/10000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((242351/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 1)) ∧ (Contraction.Ray.rad (P:=P) (.inner 1)) ≤ (((26197/10000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound18 (cuts : Result H) :
    (Frame.Block005.after[18]).contains H := by
  have lowerPaid := cuts ⟨36,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2)) ≤ (((-42067/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨37,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2)) ≤ (((16399/6250) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((42067/20000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 2)) ∧ (Contraction.Ray.rad (P:=P) (.inner 2)) ≤ (((16399/6250) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound19 (cuts : Result H) :
    (Frame.Block005.after[19]).contains H := by
  have lowerPaid := cuts ⟨38,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 3)) ≤ (((-15147/6250) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨39,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 3)) ≤ (((16373/6250) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((15147/6250) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 3)) ∧ (Contraction.Ray.rad (P:=P) (.inner 3)) ≤ (((16373/6250) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound20 (cuts : Result H) :
    (Frame.Block005.after[20]).contains H := by
  have lowerPaid := cuts ⟨40,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4)) ≤ (((-76459/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨41,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4)) ≤ (((168501/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((76459/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 4)) ∧ (Contraction.Ray.rad (P:=P) (.inner 4)) ≤ (((168501/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound21 (cuts : Result H) :
    (Frame.Block005.after[21]).contains H := by
  have lowerPaid := cuts ⟨42,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 5)) ≤ (((-44573/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨43,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 5)) ≤ (((231969/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((44573/20000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 5)) ∧ (Contraction.Ray.rad (P:=P) (.inner 5)) ≤ (((231969/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound22 (cuts : Result H) :
    (Frame.Block005.after[22]).contains H := by
  have lowerPaid := cuts ⟨44,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6)) ≤ (((-180037/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨45,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6)) ≤ (((193009/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((180037/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 6)) ∧ (Contraction.Ray.rad (P:=P) (.inner 6)) ≤ (((193009/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound23 (cuts : Result H) :
    (Frame.Block005.after[23]).contains H := by
  have lowerPaid := cuts ⟨46,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 7)) ≤ (((-229919/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨47,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 7)) ≤ (((241143/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((229919/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 7)) ∧ (Contraction.Ray.rad (P:=P) (.inner 7)) ≤ (((241143/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound24 (cuts : Result H) :
    (Frame.Block005.after[24]).contains H := by
  have lowerPaid := cuts ⟨48,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8)) ≤ (((-11047/6250) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨49,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8)) ≤ (((5873/3125) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((11047/6250) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 8)) ∧ (Contraction.Ray.rad (P:=P) (.inner 8)) ≤ (((5873/3125) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound25 (cuts : Result H) :
    (Frame.Block005.after[25]).contains H := by
  have lowerPaid := cuts ⟨50,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 9)) ≤ (((-228823/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨51,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 9)) ≤ (((239527/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((228823/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 9)) ∧ (Contraction.Ray.rad (P:=P) (.inner 9)) ≤ (((239527/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound26 (cuts : Result H) :
    (Frame.Block005.after[26]).contains H := by
  have lowerPaid := cuts ⟨52,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10)) ≤ (((-180523/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨53,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10)) ≤ (((96847/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((180523/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 10)) ∧ (Contraction.Ray.rad (P:=P) (.inner 10)) ≤ (((96847/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound27 (cuts : Result H) :
    (Frame.Block005.after[27]).contains H := by
  have lowerPaid := cuts ⟨54,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 11)) ≤ (((-228823/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨55,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 11)) ≤ (((239527/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((228823/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 11)) ∧ (Contraction.Ray.rad (P:=P) (.inner 11)) ≤ (((239527/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound28 (cuts : Result H) :
    (Frame.Block005.after[28]).contains H := by
  have lowerPaid := cuts ⟨56,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12)) ≤ (((-176751/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨57,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12)) ≤ (((5873/3125) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((176751/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 12)) ∧ (Contraction.Ray.rad (P:=P) (.inner 12)) ≤ (((5873/3125) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound29 (cuts : Result H) :
    (Frame.Block005.after[29]).contains H := by
  have lowerPaid := cuts ⟨58,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 13)) ≤ (((-229919/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨59,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 13)) ≤ (((241143/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((229919/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 13)) ∧ (Contraction.Ray.rad (P:=P) (.inner 13)) ≤ (((241143/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound30 (cuts : Result H) :
    (Frame.Block005.after[30]).contains H := by
  have lowerPaid := cuts ⟨60,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14)) ≤ (((-180037/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨61,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14)) ≤ (((19301/10000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((180037/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 14)) ∧ (Contraction.Ray.rad (P:=P) (.inner 14)) ≤ (((19301/10000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound31 (cuts : Result H) :
    (Frame.Block005.after[31]).contains H := by
  have lowerPaid := cuts ⟨62,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 15)) ≤ (((-13929/6250) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨63,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 15)) ≤ (((231969/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((13929/6250) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 15)) ∧ (Contraction.Ray.rad (P:=P) (.inner 15)) ≤ (((231969/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound32 (cuts : Result H) :
    (Frame.Block005.after[32]).contains H := by
  have lowerPaid := cuts ⟨64,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ≤ (((-56693/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨65,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ≤ (((81559/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((56693/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ≤ (((81559/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound33 (cuts : Result H) :
    (Frame.Block005.after[33]).contains H := by
  have lowerPaid := cuts ⟨66,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ≤ (((-92907/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨67,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ≤ (((3853/4000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((92907/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ≤ (((3853/4000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound34 (cuts : Result H) :
    (Frame.Block005.after[34]).contains H := by
  have lowerPaid := cuts ⟨68,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ≤ (((-13269/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨69,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ≤ (((7569/10000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((13269/20000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ≤ (((7569/10000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound35 (cuts : Result H) :
    (Frame.Block005.after[35]).contains H := by
  have lowerPaid := cuts ⟨70,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ≤ (((-14173/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨71,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ≤ (((2039/2500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((14173/25000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ≤ (((2039/2500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound36 (cuts : Result H) :
    (Frame.Block005.after[36]).contains H := by
  have lowerPaid := cuts ⟨72,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ≤ (((-13269/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨73,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ≤ (((7569/10000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((13269/20000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ≤ (((7569/10000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound37 (cuts : Result H) :
    (Frame.Block005.after[37]).contains H := by
  have lowerPaid := cuts ⟨74,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ≤ (((-7137/10000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨75,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ≤ (((7731/10000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((7137/10000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ≤ (((7731/10000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound38 (cuts : Result H) :
    (Frame.Block005.after[38]).contains H := by
  have lowerPaid := cuts ⟨76,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ≤ (((-4541/6250) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨77,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ≤ (((19681/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((4541/6250) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ≤ (((19681/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound39 (cuts : Result H) :
    (Frame.Block005.after[39]).contains H := by
  have lowerPaid := cuts ⟨78,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ≤ (((-4541/6250) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨79,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ≤ (((3149/4000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((4541/6250) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ≤ (((3149/4000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound40 (cuts : Result H) :
    (Frame.Block005.after[40]).contains H := by
  have lowerPaid := cuts ⟨80,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ≤ (((-7137/10000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨81,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ≤ (((7731/10000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((7137/10000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ≤ (((7731/10000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound41 (cuts : Result H) :
    (Frame.Block005.after[41]).contains H := by
  have lowerPaid := cuts ⟨82,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+((-1 : ℚ) : ℝ)*P.Y 0) ≤ (((-4263/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨83,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+((1 : ℚ) : ℝ)*P.Y 0) ≤ (((2831/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 1) = (P.X 0 + P.Y 0) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((4263/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 1) ∧ (Contraction.Diameter.path P 0 1) ≤ (((2831/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound42 (cuts : Result H) :
    (Frame.Block005.after[42]).contains H := by
  have lowerPaid := cuts ⟨84,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+((-1 : ℚ) : ℝ)*P.Y 1))) ≤ (((-9639/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨85,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((1 : ℚ) : ℝ)*P.Y 1))) ≤ (((831/4000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 2) = (P.X 0 + P.Y 0 + P.X 1 + P.Y 1) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((9639/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 2) ∧ (Contraction.Diameter.path P 0 2) ≤ (((831/4000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound43 (cuts : Result H) :
    (Frame.Block005.after[43]).contains H := by
  have lowerPaid := cuts ⟨86,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+((-1 : ℚ) : ℝ)*P.Y 2))))) ≤ (((-16263/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨87,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+((1 : ℚ) : ℝ)*P.Y 2))))) ≤ (((6823/20000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 3) = (P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((16263/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 3) ∧ (Contraction.Diameter.path P 0 3) ≤ (((6823/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound44 (cuts : Result H) :
    (Frame.Block005.after[44]).contains H := by
  have lowerPaid := cuts ⟨88,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3))))))) ≤ (((-5723/12500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨89,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3))))))) ≤ (((47441/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 4) = (P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((5723/12500) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 4) ∧ (Contraction.Diameter.path P 0 4) ≤ (((47441/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound45 (cuts : Result H) :
    (Frame.Block005.after[45]).contains H := by
  have lowerPaid := cuts ⟨90,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((-39091/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨91,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((2549/6250) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 5 3) = (P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((39091/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 5 3) ∧ (Contraction.Diameter.path P 5 3) ≤ (((2549/6250) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound46 (cuts : Result H) :
    (Frame.Block005.after[46]).contains H := by
  have lowerPaid := cuts ⟨92,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))) ≤ (((-12873/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨93,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))) ≤ (((13633/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 6 2) = (P.X 6 + P.Y 6 + P.X 7 + P.Y 7) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((12873/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 6 2) ∧ (Contraction.Diameter.path P 6 2) ≤ (((13633/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound47 (cuts : Result H) :
    (Frame.Block005.after[47]).contains H := by
  have lowerPaid := cuts ⟨94,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7) ≤ (((-63/500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨95,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7) ≤ (((13943/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 7 1) = (P.X 7 + P.Y 7) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((63/500) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 7 1) ∧ (Contraction.Diameter.path P 7 1) ≤ (((13943/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound48 (cuts : Result H) :
    (Frame.Block005.after[48]).contains H := by
  have lowerPaid := cuts ⟨96,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+((-1 : ℚ) : ℝ)*P.Y 1) ≤ (((-4263/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨97,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+((1 : ℚ) : ℝ)*P.Y 1) ≤ (((453/4000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 1) = (P.X 1 + P.Y 1) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((4263/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 1) ∧ (Contraction.Diameter.path P 1 1) ≤ (((453/4000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound49 (cuts : Result H) :
    (Frame.Block005.after[49]).contains H := by
  have lowerPaid := cuts ⟨98,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+((-1 : ℚ) : ℝ)*P.Y 2))) ≤ (((-10829/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨99,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+((1 : ℚ) : ℝ)*P.Y 2))) ≤ (((24881/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 2) = (P.X 1 + P.Y 1 + P.X 2 + P.Y 2) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((10829/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 2) ∧ (Contraction.Diameter.path P 1 2) ≤ (((24881/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound50 (cuts : Result H) :
    (Frame.Block005.after[50]).contains H := by
  have lowerPaid := cuts ⟨100,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3))))) ≤ (((-17441/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨101,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3))))) ≤ (((38199/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 3) = (P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((17441/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 3) ∧ (Contraction.Diameter.path P 1 3) ≤ (((38199/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound51 (cuts : Result H) :
    (Frame.Block005.after[51]).contains H := by
  have lowerPaid := cuts ⟨102,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4))))))) ≤ (((-3019/6250) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨103,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4))))))) ≤ (((3231/6250) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 4) = (P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((3019/6250) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 4) ∧ (Contraction.Diameter.path P 1 4) ≤ (((3231/6250) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound52 (cuts : Result H) :
    (Frame.Block005.after[52]).contains H := by
  have lowerPaid := cuts ⟨104,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((-17441/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨105,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((38199/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 6 3) = (P.X 6 + P.Y 6 + P.X 7 + P.Y 7 + P.X 0 + P.Y 0) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((17441/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 6 3) ∧ (Contraction.Diameter.path P 6 3) ≤ (((38199/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound53 (cuts : Result H) :
    (Frame.Block005.after[53]).contains H := by
  have lowerPaid := cuts ⟨106,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))) ≤ (((-10829/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨107,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))) ≤ (((12441/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 7 2) = (P.X 7 + P.Y 7 + P.X 0 + P.Y 0) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((10829/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 7 2) ∧ (Contraction.Diameter.path P 7 2) ≤ (((12441/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound54 (cuts : Result H) :
    (Frame.Block005.after[54]).contains H := by
  have lowerPaid := cuts ⟨108,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+((-1 : ℚ) : ℝ)*P.Y 2) ≤ (((-63/500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨109,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+((1 : ℚ) : ℝ)*P.Y 2) ≤ (((13943/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 1) = (P.X 2 + P.Y 2) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((63/500) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 1) ∧ (Contraction.Diameter.path P 2 1) ≤ (((13943/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound55 (cuts : Result H) :
    (Frame.Block005.after[55]).contains H := by
  have lowerPaid := cuts ⟨110,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3))) ≤ (((-12873/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨111,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3))) ≤ (((13633/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 2) = (P.X 2 + P.Y 2 + P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((12873/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 2) ∧ (Contraction.Diameter.path P 2 2) ≤ (((13633/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound56 (cuts : Result H) :
    (Frame.Block005.after[56]).contains H := by
  have lowerPaid := cuts ⟨112,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4))))) ≤ (((-39091/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨113,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4))))) ≤ (((2549/6250) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 3) = (P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((39091/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 3) ∧ (Contraction.Diameter.path P 2 3) ≤ (((2549/6250) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound57 (cuts : Result H) :
    (Frame.Block005.after[57]).contains H := by
  have lowerPaid := cuts ⟨114,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5))))))) ≤ (((-52559/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨115,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5))))))) ≤ (((6777/12500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 4) = (P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((52559/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 4) ∧ (Contraction.Diameter.path P 2 4) ≤ (((6777/12500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound58 (cuts : Result H) :
    (Frame.Block005.after[58]).contains H := by
  have lowerPaid := cuts ⟨116,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((-16263/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨117,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((6823/20000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 7 3) = (P.X 7 + P.Y 7 + P.X 0 + P.Y 0 + P.X 1 + P.Y 1) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((16263/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 7 3) ∧ (Contraction.Diameter.path P 7 3) ≤ (((6823/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound59 (cuts : Result H) :
    (Frame.Block005.after[59]).contains H := by
  have lowerPaid := cuts ⟨118,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3) ≤ (((-1599/12500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨119,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3) ≤ (((3449/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 1) = (P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((1599/12500) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 1) ∧ (Contraction.Diameter.path P 3 1) ≤ (((3449/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound60 (cuts : Result H) :
    (Frame.Block005.after[60]).contains H := by
  have lowerPaid := cuts ⟨120,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4))) ≤ (((-261/1000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨121,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4))) ≤ (((27357/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 2) = (P.X 3 + P.Y 3 + P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((261/1000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 2) ∧ (Contraction.Diameter.path P 3 2) ≤ (((27357/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound61 (cuts : Result H) :
    (Frame.Block005.after[61]).contains H := by
  have lowerPaid := cuts ⟨122,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5))))) ≤ (((-19767/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨123,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5))))) ≤ (((40851/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 3) = (P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((19767/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 3) ∧ (Contraction.Diameter.path P 3 3) ≤ (((40851/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound62 (cuts : Result H) :
    (Frame.Block005.after[62]).contains H := by
  have lowerPaid := cuts ⟨124,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6))))))) ≤ (((-13197/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨125,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6))))))) ≤ (((27057/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 4) = (P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((13197/25000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 4) ∧ (Contraction.Diameter.path P 3 4) ≤ (((27057/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound63 (cuts : Result H) :
    (Frame.Block005.after[63]).contains H := by
  have lowerPaid := cuts ⟨126,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4) ≤ (((-3251/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨127,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4) ≤ (((6979/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 4 1) = (P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((3251/25000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 4 1) ∧ (Contraction.Diameter.path P 4 1) ≤ (((6979/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound64 (cuts : Result H) :
    (Frame.Block005.after[64]).contains H := by
  have lowerPaid := cuts ⟨128,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5))) ≤ (((-6593/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨129,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5))) ≤ (((27521/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 4 2) = (P.X 4 + P.Y 4 + P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((6593/25000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 4 2) ∧ (Contraction.Diameter.path P 4 2) ≤ (((27521/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound65 (cuts : Result H) :
    (Frame.Block005.after[65]).contains H := by
  have lowerPaid := cuts ⟨130,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6))))) ≤ (((-19767/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨131,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6))))) ≤ (((40851/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 4 3) = (P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((19767/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 4 3) ∧ (Contraction.Diameter.path P 4 3) ≤ (((40851/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound66 (cuts : Result H) :
    (Frame.Block005.after[66]).contains H := by
  have lowerPaid := cuts ⟨132,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5) ≤ (((-2601/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨133,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5) ≤ (((6979/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 5 1) = (P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((2601/20000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 5 1) ∧ (Contraction.Diameter.path P 5 1) ≤ (((6979/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound67 (cuts : Result H) :
    (Frame.Block005.after[67]).contains H := by
  have lowerPaid := cuts ⟨134,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6))) ≤ (((-261/1000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨135,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6))) ≤ (((27357/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 5 2) = (P.X 5 + P.Y 5 + P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((261/1000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 5 2) ∧ (Contraction.Diameter.path P 5 2) ≤ (((27357/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound68 (cuts : Result H) :
    (Frame.Block005.after[68]).contains H := by
  have lowerPaid := cuts ⟨136,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6) ≤ (((-1599/12500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨137,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6) ≤ (((3449/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 6 1) = (P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((1599/12500) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 6 1) ∧ (Contraction.Diameter.path P 6 1) ≤ (((3449/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

end

theorem advance (prior : Ready H Frame.Block005.before) : Ready H Frame.Block005.after := by
  have cuts : Result H := Contraction.Advance.cut (schedule3.stage ⟨4, by decide⟩) view actual_check _
    (Frame.Block005.box H prior) (paid H prior)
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

end DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block005
