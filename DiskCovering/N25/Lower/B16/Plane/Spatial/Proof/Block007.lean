module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block007
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block007
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block008
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block009
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block007
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block008
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block009

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block007
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.N25.Lower.B16.Plane.Entrance
open scoped BigOperators

def view : Contraction.Replay.View where
  lower := Frame.Block007.lower
  upper := Frame.Block007.upper
  rows := Rows.Block076.data ++
    Rows.Block077.data ++
    Rows.Block078.data ++
    Rows.Block079.data ++
    Rows.Block080.data ++
    Rows.Block081.data ++
    Rows.Block082.data ++
    Rows.Block083.data ++
    Rows.Block084.data ++
    Rows.Block085.data ++
    Rows.Block086.data ++
    Rows.Block087.data ++
    Rows.Block088.data ++
    Rows.Block089.data ++
    Rows.Block090.data ++
    Rows.Block091.data ++
    Rows.Block092.data ++
    Rows.Block093.data ++
    Rows.Block094.data ++
    Rows.Block095.data ++
    Rows.Block096.data ++
    Rows.Block097.data ++
    Rows.Block098.data
  cuts := Frame.Block007.targets

theorem actual_check : (fun v : Contraction.Replay.View => v.check (schedule4.stage ⟨1, by decide⟩).stage) (view) = true := by
  native_decide

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .paired)

private theorem paid (prior : Ready H Frame.Block007.before) :
    Contraction.Replay.pays (coordinates H Frame.Block007.cols) view.rows := by
  simp only [view, List.append_assoc]
  apply Contraction.Replay.pays_append Rows.Block076.data _ (Rows.Block076.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block077.data _ (Rows.Block077.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block078.data _ (Rows.Block078.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block079.data _ (Rows.Block079.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block080.data _ (Rows.Block080.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block081.data _ (Rows.Block081.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block082.data _ (Rows.Block082.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block083.data _ (Rows.Block083.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block084.data _ (Rows.Block084.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block085.data _ (Rows.Block085.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block086.data _ (Rows.Block086.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block087.data _ (Rows.Block087.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block088.data _ (Rows.Block088.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block089.data _ (Rows.Block089.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block090.data _ (Rows.Block090.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block091.data _ (Rows.Block091.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block092.data _ (Rows.Block092.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block093.data _ (Rows.Block093.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block094.data _ (Rows.Block094.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block095.data _ (Rows.Block095.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block096.data _ (Rows.Block096.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block097.data _ (Rows.Block097.sound H prior)
  exact Rows.Block098.sound H prior

private def Result : Prop := ∀ i : Fin Frame.Block007.targets.length,
  Contraction.Replay.paid (coordinates H Frame.Block007.cols) (Frame.Block007.targets.get i)

section
set_option maxRecDepth 2048

private theorem bound0 (cuts : Result H) :
    (Frame.Block007.after[0]).contains H := by
  have lowerPaid := cuts ⟨0,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((6/7) : ℚ) : ℝ)*P.X 0+((((6/7) : ℚ) : ℝ)*P.Y 0+((((6/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((175799/350000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨1,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((-6/7) : ℚ) : ℝ)*P.X 0+((((-6/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-6071/14000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block007.t0 H
  change (((-1007/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 0 ∧ theta P (Entrance.Family.gauge .paired) 0 ≤ (((97/2000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound1 (cuts : Result H) :
    (Frame.Block007.after[1]).contains H := by
  have lowerPaid := cuts ⟨2,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((6/7) : ℚ) : ℝ)*P.Y 0+((((6/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((168071/350000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨3,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((-6/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-72461/175000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block007.t1 H
  change (((97/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 1 ∧ theta P (Entrance.Family.gauge .paired) 1 ≤ (((851/12500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound2 (cuts : Result H) :
    (Frame.Block007.after[2]).contains H := by
  have lowerPaid := cuts ⟨4,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((6/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((286617/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨5,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-24909/70000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block007.t2 H
  change (((7269/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 2 ∧ theta P (Entrance.Family.gauge .paired) 2 ≤ (((1263/10000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound3 (cuts : Result H) :
    (Frame.Block007.after[3]).contains H := by
  have lowerPaid := cuts ⟨6,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((236707/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨7,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-102187/350000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block007.t3 H
  change (((14399/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 3 ∧ theta P (Entrance.Family.gauge .paired) 3 ≤ (((9509/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound4 (cuts : Result H) :
    (Frame.Block007.after[4]).contains H := by
  have lowerPaid := cuts ⟨8,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((197577/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨9,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-161023/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block007.t4 H
  change (((19989/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 4 ∧ theta P (Entrance.Family.gauge .paired) 4 ≤ (((25211/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound5 (cuts : Result H) :
    (Frame.Block007.after[5]).contains H := by
  have lowerPaid := cuts ⟨10,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((148661/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨11,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-119107/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block007.t5 H
  change (((26977/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 5 ∧ theta P (Entrance.Family.gauge .paired) 5 ≤ (((31199/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound6 (cuts : Result H) :
    (Frame.Block007.after[6]).contains H := by
  have lowerPaid := cuts ⟨12,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((102853/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨13,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-2713/28000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block007.t6 H
  change (((33521/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 6 ∧ theta P (Entrance.Family.gauge .paired) 6 ≤ (((1541/4000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound7 (cuts : Result H) :
    (Frame.Block007.after[7]).contains H := by
  have lowerPaid := cuts ⟨14,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((13339/175000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨15,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-5933/175000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block007.t7 H
  change (((2537/6250) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 7 ∧ theta P (Entrance.Family.gauge .paired) 7 ≤ (((5603/12500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound8 (cuts : Result H) :
    (Frame.Block007.after[8]).contains H := by
  have lowerPaid := cuts ⟨16,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((4817/350000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨17,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((25653/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block007.t8 H
  change (((23419/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 8 ∧ theta P (Entrance.Family.gauge .paired) 8 ≤ (((51879/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound9 (cuts : Result H) :
    (Frame.Block007.after[9]).contains H := by
  have lowerPaid := cuts ⟨18,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-40017/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨19,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((69179/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block007.t9 H
  change (((53931/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 9 ∧ theta P (Entrance.Family.gauge .paired) 9 ≤ (((58097/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound10 (cuts : Result H) :
    (Frame.Block007.after[10]).contains H := by
  have lowerPaid := cuts ⟨20,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-84411/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨21,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((59499/350000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block007.t10 H
  change (((60273/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 10 ∧ theta P (Entrance.Family.gauge .paired) 10 ≤ (((32607/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound11 (cuts : Result H) :
    (Frame.Block007.after[11]).contains H := by
  have lowerPaid := cuts ⟨22,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-67381/350000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨23,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((163623/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block007.t11 H
  change (((33733/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 11 ∧ theta P (Entrance.Family.gauge .paired) 11 ≤ (((71589/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound12 (cuts : Result H) :
    (Frame.Block007.after[12]).contains H := by
  have lowerPaid := cuts ⟨24,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-7143/28000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨25,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((42631/140000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block007.t12 H
  change (((2949/4000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 12 ∧ theta P (Entrance.Family.gauge .paired) 12 ≤ (((15733/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound13 (cuts : Result H) :
    (Frame.Block007.after[13]).contains H := by
  have lowerPaid := cuts ⟨26,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-228009/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨27,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((6/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((128197/350000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block007.t13 H
  change (((80787/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 13 ∧ theta P (Entrance.Family.gauge .paired) 13 ≤ (((42421/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound14 (cuts : Result H) :
    (Frame.Block007.after[14]).contains H := by
  have lowerPaid := cuts ⟨28,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+(((-6/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-272459/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨29,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((6/7) : ℚ) : ℝ)*P.X 6+(((6/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((152683/350000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block007.t14 H
  change (((87137/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 14 ∧ theta P (Entrance.Family.gauge .paired) 14 ≤ (((45919/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound15 (cuts : Result H) :
    (Frame.Block007.after[15]).contains H := by
  have lowerPaid := cuts ⟨30,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+((((-6/7) : ℚ) : ℝ)*P.Y 6+((-1 : ℚ) : ℝ)*P.X 7)))))))))))))) ≤ (((-160831/350000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨31,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((6/7) : ℚ) : ℝ)*P.X 6+((((6/7) : ℚ) : ℝ)*P.Y 6+((1 : ℚ) : ℝ)*P.X 7)))))))))))))) ≤ (((353183/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block007.t15 H
  change (((47083/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .paired) 15 ∧ theta P (Entrance.Family.gauge .paired) 15 ≤ (((98669/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound16 (cuts : Result H) :
    (Frame.Block007.after[16]).contains H := by
  have lowerPaid := cuts ⟨32,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0)) ≤ (((-126807/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨33,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0)) ≤ (((196069/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((126807/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 0)) ∧ (Contraction.Ray.rad (P:=P) (.inner 0)) ≤ (((196069/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound17 (cuts : Result H) :
    (Frame.Block007.after[17]).contains H := by
  have lowerPaid := cuts ⟨34,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 1)) ≤ (((-109077/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨35,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 1)) ≤ (((76903/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109077/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 1)) ∧ (Contraction.Ray.rad (P:=P) (.inner 1)) ≤ (((76903/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound18 (cuts : Result H) :
    (Frame.Block007.after[18]).contains H := by
  have lowerPaid := cuts ⟨36,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2)) ≤ (((-14331/10000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨37,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2)) ≤ (((316693/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((14331/10000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 2)) ∧ (Contraction.Ray.rad (P:=P) (.inner 2)) ≤ (((316693/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound19 (cuts : Result H) :
    (Frame.Block007.after[19]).contains H := by
  have lowerPaid := cuts ⟨38,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 3)) ≤ (((-109077/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨39,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 3)) ≤ (((293487/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109077/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 3)) ∧ (Contraction.Ray.rad (P:=P) (.inner 3)) ≤ (((293487/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound20 (cuts : Result H) :
    (Frame.Block007.after[20]).contains H := by
  have lowerPaid := cuts ⟨40,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4)) ≤ (((-143931/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨41,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4)) ≤ (((41127/20000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((143931/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 4)) ∧ (Contraction.Ray.rad (P:=P) (.inner 4)) ≤ (((41127/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound21 (cuts : Result H) :
    (Frame.Block007.after[21]).contains H := by
  have lowerPaid := cuts ⟨42,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 5)) ≤ (((-109077/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨43,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 5)) ≤ (((264593/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109077/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 5)) ∧ (Contraction.Ray.rad (P:=P) (.inner 5)) ≤ (((264593/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound22 (cuts : Result H) :
    (Frame.Block007.after[22]).contains H := by
  have lowerPaid := cuts ⟨44,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6)) ≤ (((-153311/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨45,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6)) ≤ (((28999/12500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((153311/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 6)) ∧ (Contraction.Ray.rad (P:=P) (.inner 6)) ≤ (((28999/12500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound23 (cuts : Result H) :
    (Frame.Block007.after[23]).contains H := by
  have lowerPaid := cuts ⟨46,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 7)) ≤ (((-109077/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨47,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 7)) ≤ (((70293/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109077/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 7)) ∧ (Contraction.Ray.rad (P:=P) (.inner 7)) ≤ (((70293/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound24 (cuts : Result H) :
    (Frame.Block007.after[24]).contains H := by
  have lowerPaid := cuts ⟨48,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8)) ≤ (((-77129/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨49,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8)) ≤ (((14517/6250) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((77129/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 8)) ∧ (Contraction.Ray.rad (P:=P) (.inner 8)) ≤ (((14517/6250) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound25 (cuts : Result H) :
    (Frame.Block007.after[25]).contains H := by
  have lowerPaid := cuts ⟨50,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 9)) ≤ (((-109077/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨51,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 9)) ≤ (((280819/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109077/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 9)) ∧ (Contraction.Ray.rad (P:=P) (.inner 9)) ≤ (((280819/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound26 (cuts : Result H) :
    (Frame.Block007.after[26]).contains H := by
  have lowerPaid := cuts ⟨52,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10)) ≤ (((-19457/12500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨53,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10)) ≤ (((117809/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((19457/12500) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 10)) ∧ (Contraction.Ray.rad (P:=P) (.inner 10)) ≤ (((117809/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound27 (cuts : Result H) :
    (Frame.Block007.after[27]).contains H := by
  have lowerPaid := cuts ⟨54,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 11)) ≤ (((-109077/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨55,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 11)) ≤ (((139461/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109077/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 11)) ∧ (Contraction.Ray.rad (P:=P) (.inner 11)) ≤ (((139461/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound28 (cuts : Result H) :
    (Frame.Block007.after[28]).contains H := by
  have lowerPaid := cuts ⟨56,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12)) ≤ (((-150579/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨57,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12)) ≤ (((113957/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((150579/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 12)) ∧ (Contraction.Ray.rad (P:=P) (.inner 12)) ≤ (((113957/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound29 (cuts : Result H) :
    (Frame.Block007.after[29]).contains H := by
  have lowerPaid := cuts ⟨58,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 13)) ≤ (((-109077/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨59,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 13)) ≤ (((55703/20000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109077/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 13)) ∧ (Contraction.Ray.rad (P:=P) (.inner 13)) ≤ (((55703/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound30 (cuts : Result H) :
    (Frame.Block007.after[30]).contains H := by
  have lowerPaid := cuts ⟨60,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14)) ≤ (((-149307/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨61,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14)) ≤ (((45253/20000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((149307/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 14)) ∧ (Contraction.Ray.rad (P:=P) (.inner 14)) ≤ (((45253/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound31 (cuts : Result H) :
    (Frame.Block007.after[31]).contains H := by
  have lowerPaid := cuts ⟨62,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 15)) ≤ (((-109077/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨63,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 15)) ≤ (((261083/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109077/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 15)) ∧ (Contraction.Ray.rad (P:=P) (.inner 15)) ≤ (((261083/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound32 (cuts : Result H) :
    (Frame.Block007.after[32]).contains H := by
  have lowerPaid := cuts ⟨64,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ≤ (((-5563/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨65,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ≤ (((9159/10000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((5563/25000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ≤ (((9159/10000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound33 (cuts : Result H) :
    (Frame.Block007.after[33]).contains H := by
  have lowerPaid := cuts ⟨66,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ≤ (((-15583/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨67,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ≤ ((1 : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((15583/20000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ≤ ((1 : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound34 (cuts : Result H) :
    (Frame.Block007.after[34]).contains H := by
  have lowerPaid := cuts ⟨68,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ≤ (((-41103/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨69,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ≤ (((87327/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((41103/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ≤ (((87327/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound35 (cuts : Result H) :
    (Frame.Block007.after[35]).contains H := by
  have lowerPaid := cuts ⟨70,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ≤ (((-47179/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨71,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ≤ (((1949/2000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((47179/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ≤ (((1949/2000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound36 (cuts : Result H) :
    (Frame.Block007.after[36]).contains H := by
  have lowerPaid := cuts ⟨72,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ≤ (((-51347/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨73,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ≤ (((89909/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((51347/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ≤ (((89909/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound37 (cuts : Result H) :
    (Frame.Block007.after[37]).contains H := by
  have lowerPaid := cuts ⟨74,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ≤ (((-13439/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨75,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ≤ (((22721/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((13439/25000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ≤ (((22721/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound38 (cuts : Result H) :
    (Frame.Block007.after[38]).contains H := by
  have lowerPaid := cuts ⟨76,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ≤ (((-3387/6250) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨77,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ≤ (((2303/2500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((3387/6250) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ≤ (((2303/2500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound39 (cuts : Result H) :
    (Frame.Block007.after[39]).contains H := by
  have lowerPaid := cuts ⟨78,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ≤ (((-53901/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨79,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ≤ (((91329/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((53901/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ≤ (((91329/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound40 (cuts : Result H) :
    (Frame.Block007.after[40]).contains H := by
  have lowerPaid := cuts ⟨80,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ≤ (((-52381/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨81,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ≤ (((89493/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((52381/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ≤ (((89493/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound41 (cuts : Result H) :
    (Frame.Block007.after[41]).contains H := by
  have lowerPaid := cuts ⟨82,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+((-1 : ℚ) : ℝ)*P.Y 0) ≤ (((-4467/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨83,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+((1 : ℚ) : ℝ)*P.Y 0) ≤ (((12773/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 1) = (P.X 0 + P.Y 0) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((4467/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 1) ∧ (Contraction.Diameter.path P 0 1) ≤ (((12773/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound42 (cuts : Result H) :
    (Frame.Block007.after[42]).contains H := by
  have lowerPaid := cuts ⟨84,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+((-1 : ℚ) : ℝ)*P.Y 1))) ≤ (((-8059/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨85,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((1 : ℚ) : ℝ)*P.Y 1))) ≤ (((127/500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 2) = (P.X 0 + P.Y 0 + P.X 1 + P.Y 1) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((8059/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 2) ∧ (Contraction.Diameter.path P 0 2) ≤ (((127/500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound43 (cuts : Result H) :
    (Frame.Block007.after[43]).contains H := by
  have lowerPaid := cuts ⟨86,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+((-1 : ℚ) : ℝ)*P.Y 2))))) ≤ (((-29293/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨87,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+((1 : ℚ) : ℝ)*P.Y 2))))) ≤ (((39207/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 3) = (P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((29293/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 3) ∧ (Contraction.Diameter.path P 0 3) ≤ (((39207/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound44 (cuts : Result H) :
    (Frame.Block007.after[44]).contains H := by
  have lowerPaid := cuts ⟨88,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3))))))) ≤ (((-42681/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨89,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3))))))) ≤ (((13289/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 4) = (P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((42681/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 4) ∧ (Contraction.Diameter.path P 0 4) ≤ (((13289/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound45 (cuts : Result H) :
    (Frame.Block007.after[45]).contains H := by
  have lowerPaid := cuts ⟨90,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((-6669/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨91,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((21779/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 5 3) = (P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((6669/20000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 5 3) ∧ (Contraction.Diameter.path P 5 3) ≤ (((21779/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound46 (cuts : Result H) :
    (Frame.Block007.after[46]).contains H := by
  have lowerPaid := cuts ⟨92,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))) ≤ (((-10137/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨93,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))) ≤ (((14677/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 6 2) = (P.X 6 + P.Y 6 + P.X 7 + P.Y 7) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((10137/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 6 2) ∧ (Contraction.Diameter.path P 6 2) ≤ (((14677/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound47 (cuts : Result H) :
    (Frame.Block007.after[47]).contains H := by
  have lowerPaid := cuts ⟨94,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7) ≤ (((-7887/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨95,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7) ≤ (((3757/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 7 1) = (P.X 7 + P.Y 7) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((7887/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 7 1) ∧ (Contraction.Diameter.path P 7 1) ≤ (((3757/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound48 (cuts : Result H) :
    (Frame.Block007.after[48]).contains H := by
  have lowerPaid := cuts ⟨96,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+((-1 : ℚ) : ℝ)*P.Y 1) ≤ (((-2169/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨97,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+((1 : ℚ) : ℝ)*P.Y 1) ≤ (((3709/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 1) = (P.X 1 + P.Y 1) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((2169/25000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 1) ∧ (Contraction.Diameter.path P 1 1) ≤ (((3709/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound49 (cuts : Result H) :
    (Frame.Block007.after[49]).contains H := by
  have lowerPaid := cuts ⟨98,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+((-1 : ℚ) : ℝ)*P.Y 2))) ≤ (((-10887/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨99,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+((1 : ℚ) : ℝ)*P.Y 2))) ≤ (((1459/5000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 2) = (P.X 1 + P.Y 1 + P.X 2 + P.Y 2) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((10887/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 2) ∧ (Contraction.Diameter.path P 1 2) ≤ (((1459/5000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound50 (cuts : Result H) :
    (Frame.Block007.after[50]).contains H := by
  have lowerPaid := cuts ⟨100,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3))))) ≤ (((-35151/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨101,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3))))) ≤ (((21567/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 3) = (P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((35151/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 3) ∧ (Contraction.Diameter.path P 1 3) ≤ (((21567/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound51 (cuts : Result H) :
    (Frame.Block007.after[51]).contains H := by
  have lowerPaid := cuts ⟨102,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4))))))) ≤ (((-4911/10000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨103,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4))))))) ≤ (((7097/12500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 4) = (P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((4911/10000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 4) ∧ (Contraction.Diameter.path P 1 4) ≤ (((7097/12500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound52 (cuts : Result H) :
    (Frame.Block007.after[52]).contains H := by
  have lowerPaid := cuts ⟨104,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((-5963/20000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨105,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((36503/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 6 3) = (P.X 6 + P.Y 6 + P.X 7 + P.Y 7 + P.X 0 + P.Y 0) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((5963/20000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 6 3) ∧ (Contraction.Diameter.path P 6 3) ≤ (((36503/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound53 (cuts : Result H) :
    (Frame.Block007.after[53]).contains H := by
  have lowerPaid := cuts ⟨106,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))) ≤ (((-8497/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨107,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))) ≤ (((21639/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 7 2) = (P.X 7 + P.Y 7 + P.X 0 + P.Y 0) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((8497/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 7 2) ∧ (Contraction.Diameter.path P 7 2) ≤ (((21639/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound54 (cuts : Result H) :
    (Frame.Block007.after[54]).contains H := by
  have lowerPaid := cuts ⟨108,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+((-1 : ℚ) : ℝ)*P.Y 2) ≤ (((-2383/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨109,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+((1 : ℚ) : ℝ)*P.Y 2) ≤ (((3789/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 1) = (P.X 2 + P.Y 2) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((2383/25000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 1) ∧ (Contraction.Diameter.path P 2 1) ≤ (((3789/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound55 (cuts : Result H) :
    (Frame.Block007.after[55]).contains H := by
  have lowerPaid := cuts ⟨110,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3))) ≤ (((-2237/10000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨111,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3))) ≤ (((1193/4000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 2) = (P.X 2 + P.Y 2 + P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((2237/10000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 2) ∧ (Contraction.Diameter.path P 2 2) ≤ (((1193/4000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound56 (cuts : Result H) :
    (Frame.Block007.after[56]).contains H := by
  have lowerPaid := cuts ⟨112,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4))))) ≤ (((-17969/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨113,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4))))) ≤ (((11019/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 3) = (P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((17969/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 3) ∧ (Contraction.Diameter.path P 2 3) ≤ (((11019/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound57 (cuts : Result H) :
    (Frame.Block007.after[57]).contains H := by
  have lowerPaid := cuts ⟨114,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5))))))) ≤ (((-49717/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨115,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5))))))) ≤ (((11573/20000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 4) = (P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((49717/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 4) ∧ (Contraction.Diameter.path P 2 4) ≤ (((11573/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound58 (cuts : Result H) :
    (Frame.Block007.after[58]).contains H := by
  have lowerPaid := cuts ⟨116,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((-7221/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨117,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((9057/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 7 3) = (P.X 7 + P.Y 7 + P.X 0 + P.Y 0 + P.X 1 + P.Y 1) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((7221/25000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 7 3) ∧ (Contraction.Diameter.path P 7 3) ≤ (((9057/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound59 (cuts : Result H) :
    (Frame.Block007.after[59]).contains H := by
  have lowerPaid := cuts ⟨118,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3) ≤ (((-4733/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨119,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3) ≤ (((7579/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 1) = (P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((4733/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 1) ∧ (Contraction.Diameter.path P 3 1) ≤ (((7579/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound60 (cuts : Result H) :
    (Frame.Block007.after[60]).contains H := by
  have lowerPaid := cuts ⟨120,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4))) ≤ (((-179/800) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨121,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4))) ≤ (((29797/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 2) = (P.X 3 + P.Y 3 + P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((179/800) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 2) ∧ (Contraction.Diameter.path P 3 2) ≤ (((29797/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound61 (cuts : Result H) :
    (Frame.Block007.after[61]).contains H := by
  have lowerPaid := cuts ⟨122,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5))))) ≤ (((-35877/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨123,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5))))) ≤ (((2203/5000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 3) = (P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((35877/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 3) ∧ (Contraction.Diameter.path P 3 3) ≤ (((2203/5000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound62 (cuts : Result H) :
    (Frame.Block007.after[62]).contains H := by
  have lowerPaid := cuts ⟨124,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6))))))) ≤ (((-49721/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨125,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6))))))) ≤ (((28791/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 4) = (P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((49721/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 4) ∧ (Contraction.Diameter.path P 3 4) ≤ (((28791/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound63 (cuts : Result H) :
    (Frame.Block007.after[63]).contains H := by
  have lowerPaid := cuts ⟨126,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4) ≤ (((-4783/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨127,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4) ≤ (((7579/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 4 1) = (P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((4783/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 4 1) ∧ (Contraction.Diameter.path P 4 1) ≤ (((7579/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound64 (cuts : Result H) :
    (Frame.Block007.after[64]).contains H := by
  have lowerPaid := cuts ⟨128,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5))) ≤ (((-11253/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨129,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5))) ≤ (((7461/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 4 2) = (P.X 4 + P.Y 4 + P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((11253/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 4 2) ∧ (Contraction.Diameter.path P 4 2) ≤ (((7461/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound65 (cuts : Result H) :
    (Frame.Block007.after[65]).contains H := by
  have lowerPaid := cuts ⟨130,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6))))) ≤ (((-4491/12500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨131,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6))))) ≤ (((44079/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 4 3) = (P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((4491/12500) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 4 3) ∧ (Contraction.Diameter.path P 4 3) ≤ (((44079/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound66 (cuts : Result H) :
    (Frame.Block007.after[66]).contains H := by
  have lowerPaid := cuts ⟨132,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5) ≤ (((-2403/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨133,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5) ≤ (((7579/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 5 1) = (P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((2403/25000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 5 1) ∧ (Contraction.Diameter.path P 5 1) ≤ (((7579/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound67 (cuts : Result H) :
    (Frame.Block007.after[67]).contains H := by
  have lowerPaid := cuts ⟨134,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6))) ≤ (((-5621/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨135,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6))) ≤ (((29793/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 5 2) = (P.X 5 + P.Y 5 + P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((5621/25000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 5 2) ∧ (Contraction.Diameter.path P 5 2) ≤ (((29793/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound68 (cuts : Result H) :
    (Frame.Block007.after[68]).contains H := by
  have lowerPaid := cuts ⟨136,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6) ≤ (((-4729/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨137,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6) ≤ (((7579/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 6 1) = (P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((4729/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 6 1) ∧ (Contraction.Diameter.path P 6 1) ≤ (((7579/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

end

theorem advance (prior : Ready H Frame.Block007.before) : Ready H Frame.Block007.after := by
  have cuts : Result H := Contraction.Advance.cut (schedule4.stage ⟨1, by decide⟩) view actual_check _
    (Frame.Block007.box H prior) (paid H prior)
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

end DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block007
