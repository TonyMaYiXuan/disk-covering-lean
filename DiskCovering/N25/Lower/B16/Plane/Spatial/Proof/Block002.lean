module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Frame.Block002
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block001
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block002
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block003
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block001
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block002
meta import DiskCovering.N25.Lower.B16.Plane.Spatial.Rows.Block003

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block002
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.N25.Lower.B16.Plane.Entrance
open scoped BigOperators

def view : Contraction.Replay.View where
  lower := Frame.Block002.lower
  upper := Frame.Block002.upper
  rows := Rows.Block018.data ++
    Rows.Block019.data ++
    Rows.Block020.data ++
    Rows.Block021.data ++
    Rows.Block022.data ++
    Rows.Block023.data ++
    Rows.Block024.data ++
    Rows.Block025.data ++
    Rows.Block026.data ++
    Rows.Block027.data ++
    Rows.Block028.data ++
    Rows.Block029.data ++
    Rows.Block030.data ++
    Rows.Block031.data ++
    Rows.Block032.data ++
    Rows.Block033.data ++
    Rows.Block034.data ++
    Rows.Block035.data ++
    Rows.Block036.data
  cuts := Frame.Block002.targets

theorem actual_check : (fun v : Contraction.Replay.View => v.check (schedule3.stage ⟨1, by decide⟩).stage) (view) = true := by
  native_decide

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB} (H : Chart P .distinct)

private theorem paid (prior : Ready H Frame.Block002.before) :
    Contraction.Replay.pays (coordinates H Frame.Block002.cols) view.rows := by
  simp only [view, List.append_assoc]
  apply Contraction.Replay.pays_append Rows.Block018.data _ (Rows.Block018.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block019.data _ (Rows.Block019.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block020.data _ (Rows.Block020.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block021.data _ (Rows.Block021.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block022.data _ (Rows.Block022.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block023.data _ (Rows.Block023.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block024.data _ (Rows.Block024.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block025.data _ (Rows.Block025.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block026.data _ (Rows.Block026.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block027.data _ (Rows.Block027.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block028.data _ (Rows.Block028.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block029.data _ (Rows.Block029.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block030.data _ (Rows.Block030.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block031.data _ (Rows.Block031.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block032.data _ (Rows.Block032.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block033.data _ (Rows.Block033.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block034.data _ (Rows.Block034.sound H prior)
  apply Contraction.Replay.pays_append Rows.Block035.data _ (Rows.Block035.sound H prior)
  exact Rows.Block036.sound H prior

private def Result : Prop := ∀ i : Fin Frame.Block002.targets.length,
  Contraction.Replay.paid (coordinates H Frame.Block002.cols) (Frame.Block002.targets.get i)

section
set_option maxRecDepth 2048

private theorem bound0 (cuts : Result H) :
    (Frame.Block002.after[0]).contains H := by
  have lowerPaid := cuts ⟨0,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((6/7) : ℚ) : ℝ)*P.X 0+((((6/7) : ℚ) : ℝ)*P.Y 0+((((6/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((338921/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨1,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((-6/7) : ℚ) : ℝ)*P.X 0+((((-6/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-152783/350000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block002.t0 H
  change (((-203/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 0 ∧ theta P (Entrance.Family.gauge .distinct) 0 ≤ (((2281/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound1 (cuts : Result H) :
    (Frame.Block002.after[1]).contains H := by
  have lowerPaid := cuts ⟨2,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((6/7) : ℚ) : ℝ)*P.Y 0+((((6/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((80609/175000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨3,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((-6/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-135087/350000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block002.t1 H
  change (((269/12500) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 1 ∧ theta P (Entrance.Family.gauge .distinct) 1 ≤ (((4809/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound2 (cuts : Result H) :
    (Frame.Block002.after[2]).contains H := by
  have lowerPaid := cuts ⟨4,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((6/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((278679/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨5,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((-6/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-13833/43750) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block002.t2 H
  change (((8403/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 2 ∧ theta P (Entrance.Family.gauge .distinct) 2 ≤ (((4149/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound3 (cuts : Result H) :
    (Frame.Block002.after[3]).contains H := by
  have lowerPaid := cuts ⟨6,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((6/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((114913/350000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨7,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((-6/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-44391/175000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block002.t3 H
  change (((7691/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 3 ∧ theta P (Entrance.Family.gauge .distinct) 3 ≤ (((714/3125) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound4 (cuts : Result H) :
    (Frame.Block002.after[4]).contains H := by
  have lowerPaid := cuts ⟨8,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((5/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((97217/350000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨9,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((-5/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-161079/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block002.t4 H
  change (((10219/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 4 ∧ theta P (Entrance.Family.gauge .distinct) 4 ≤ (((25203/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound5 (cuts : Result H) :
    (Frame.Block002.after[5]).contains H := by
  have lowerPaid := cuts ⟨10,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((5/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((14661/70000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨11,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((-5/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-123559/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block002.t5 H
  change (((2727/10000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 5 ∧ theta P (Entrance.Family.gauge .distinct) 5 ≤ (((30563/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound6 (cuts : Result H) :
    (Frame.Block002.after[6]).contains H := by
  have lowerPaid := cuts ⟨12,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((4/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((99997/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨13,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((-4/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-36107/350000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block002.t6 H
  change (((33929/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 6 ∧ theta P (Entrance.Family.gauge .distinct) 6 ≤ (((18949/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound7 (cuts : Result H) :
    (Frame.Block002.after[7]).contains H := by
  have lowerPaid := cuts ⟨14,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((4/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((50983/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨15,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((-4/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-569/14000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block002.t7 H
  change (((40931/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 7 ∧ theta P (Entrance.Family.gauge .distinct) 7 ≤ (((883/2000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound8 (cuts : Result H) :
    (Frame.Block002.after[8]).contains H := by
  have lowerPaid := cuts ⟨16,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((3/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((1441/140000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨17,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((-3/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((1003/35000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block002.t8 H
  change (((9437/20000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 8 ∧ theta P (Entrance.Family.gauge .distinct) 8 ≤ (((1277/2500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound9 (cuts : Result H) :
    (Frame.Block002.after[9]).contains H := by
  have lowerPaid := cuts ⟨18,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((3/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-5213/87500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨19,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((-3/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((63803/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block002.t9 H
  change (((13543/25000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 9 ∧ theta P (Entrance.Family.gauge .distinct) 9 ≤ (((57329/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound10 (cuts : Result H) :
    (Frame.Block002.after[10]).contains H := by
  have lowerPaid := cuts ⟨20,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((2/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-86833/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨21,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((-2/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((113167/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block002.t10 H
  change (((60619/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 10 ∧ theta P (Entrance.Family.gauge .distinct) 10 ≤ (((64381/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound11 (cuts : Result H) :
    (Frame.Block002.after[11]).contains H := by
  have lowerPaid := cuts ⟨22,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((2/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-136197/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨23,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((-2/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((19787/87500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block002.t11 H
  change (((67671/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 11 ∧ theta P (Entrance.Family.gauge .distinct) 11 ≤ (((17707/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound12 (cuts : Result H) :
    (Frame.Block002.after[12]).contains H := by
  have lowerPaid := cuts ⟨24,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((1/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-179933/700000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨25,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((-1/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((41441/140000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block002.t12 H
  change (((73919/100000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 12 ∧ theta P (Entrance.Family.gauge .distinct) 12 ≤ (((15563/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound13 (cuts : Result H) :
    (Frame.Block002.after[13]).contains H := by
  have lowerPaid := cuts ⟨26,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+(((1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-4569/14000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨27,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((6/7) : ℚ) : ℝ)*P.X 6+(((-1/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((250983/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block002.t13 H
  change (((1617/2000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 13 ∧ theta P (Entrance.Family.gauge .distinct) 13 ≤ (((84069/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound14 (cuts : Result H) :
    (Frame.Block002.after[14]).contains H := by
  have lowerPaid := cuts ⟨28,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+(((-6/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((-136107/350000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨29,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((6/7) : ℚ) : ℝ)*P.X 6+(((6/7) : ℚ) : ℝ)*P.Y 6))))))))))))) ≤ (((299997/700000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block002.t14 H
  change (((43551/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 14 ∧ theta P (Entrance.Family.gauge .distinct) 14 ≤ (((91071/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound15 (cuts : Result H) :
    (Frame.Block002.after[15]).contains H := by
  have lowerPaid := cuts ⟨30,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((((-1/7) : ℚ) : ℝ)*P.X 0+((((-1/7) : ℚ) : ℝ)*P.Y 0+((((-1/7) : ℚ) : ℝ)*P.X 1+((((-1/7) : ℚ) : ℝ)*P.Y 1+((((-2/7) : ℚ) : ℝ)*P.X 2+((((-2/7) : ℚ) : ℝ)*P.Y 2+((((-3/7) : ℚ) : ℝ)*P.X 3+((((-3/7) : ℚ) : ℝ)*P.Y 3+((((-4/7) : ℚ) : ℝ)*P.X 4+((((-4/7) : ℚ) : ℝ)*P.Y 4+((((-5/7) : ℚ) : ℝ)*P.X 5+((((-5/7) : ℚ) : ℝ)*P.Y 5+((((-6/7) : ℚ) : ℝ)*P.X 6+((((-6/7) : ℚ) : ℝ)*P.Y 6+((-1 : ℚ) : ℝ)*P.X 7)))))))))))))) ≤ (((-161783/350000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨31,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((((1/7) : ℚ) : ℝ)*P.X 0+((((1/7) : ℚ) : ℝ)*P.Y 0+((((1/7) : ℚ) : ℝ)*P.X 1+((((1/7) : ℚ) : ℝ)*P.Y 1+((((2/7) : ℚ) : ℝ)*P.X 2+((((2/7) : ℚ) : ℝ)*P.Y 2+((((3/7) : ℚ) : ℝ)*P.X 3+((((3/7) : ℚ) : ℝ)*P.Y 3+((((4/7) : ℚ) : ℝ)*P.X 4+((((4/7) : ℚ) : ℝ)*P.Y 4+((((5/7) : ℚ) : ℝ)*P.X 5+((((5/7) : ℚ) : ℝ)*P.Y 5+((((6/7) : ℚ) : ℝ)*P.X 6+((((6/7) : ℚ) : ℝ)*P.Y 6+((1 : ℚ) : ℝ)*P.X 7)))))))))))))) ≤ (((34661/70000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have phase := Frame.Block002.t15 H
  change (((47219/50000) : ℚ) : ℝ) ≤ theta P (Entrance.Family.gauge .distinct) 15 ∧ theta P (Entrance.Family.gauge .distinct) 15 ≤ (((9773/10000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, phase]

private theorem bound16 (cuts : Result H) :
    (Frame.Block002.after[16]).contains H := by
  have lowerPaid := cuts ⟨32,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0)) ≤ (((-34257/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨33,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 0)) ≤ (((195277/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((34257/25000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 0)) ∧ (Contraction.Ray.rad (P:=P) (.inner 0)) ≤ (((195277/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound17 (cuts : Result H) :
    (Frame.Block002.after[17]).contains H := by
  have lowerPaid := cuts ⟨34,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 1)) ≤ (((-223427/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨35,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 1)) ≤ (((309583/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((223427/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 1)) ∧ (Contraction.Ray.rad (P:=P) (.inner 1)) ≤ (((309583/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound18 (cuts : Result H) :
    (Frame.Block002.after[18]).contains H := by
  have lowerPaid := cuts ⟨36,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2)) ≤ (((-19937/12500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨37,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 2)) ≤ (((166851/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((19937/12500) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 2)) ∧ (Contraction.Ray.rad (P:=P) (.inner 2)) ≤ (((166851/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound19 (cuts : Result H) :
    (Frame.Block002.after[19]).contains H := by
  have lowerPaid := cuts ⟨38,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 3)) ≤ (((-223427/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨39,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 3)) ≤ (((309583/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((223427/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 3)) ∧ (Contraction.Ray.rad (P:=P) (.inner 3)) ≤ (((309583/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound20 (cuts : Result H) :
    (Frame.Block002.after[20]).contains H := by
  have lowerPaid := cuts ⟨40,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4)) ≤ (((-34257/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨41,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 4)) ≤ (((48819/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((34257/25000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 4)) ∧ (Contraction.Ray.rad (P:=P) (.inner 4)) ≤ (((48819/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound21 (cuts : Result H) :
    (Frame.Block002.after[21]).contains H := by
  have lowerPaid := cuts ⟨42,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 5)) ≤ (((-109077/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨43,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 5)) ≤ (((63339/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109077/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 5)) ∧ (Contraction.Ray.rad (P:=P) (.inner 5)) ≤ (((63339/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound22 (cuts : Result H) :
    (Frame.Block002.after[22]).contains H := by
  have lowerPaid := cuts ⟨44,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6)) ≤ (((-159861/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨45,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 6)) ≤ (((110431/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((159861/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 6)) ∧ (Contraction.Ray.rad (P:=P) (.inner 6)) ≤ (((110431/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound23 (cuts : Result H) :
    (Frame.Block002.after[23]).contains H := by
  have lowerPaid := cuts ⟨46,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 7)) ≤ (((-109477/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨47,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 7)) ≤ (((134921/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109477/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 7)) ∧ (Contraction.Ray.rad (P:=P) (.inner 7)) ≤ (((134921/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound24 (cuts : Result H) :
    (Frame.Block002.after[24]).contains H := by
  have lowerPaid := cuts ⟨48,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8)) ≤ (((-7933/5000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨49,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 8)) ≤ (((217909/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((7933/5000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 8)) ∧ (Contraction.Ray.rad (P:=P) (.inner 8)) ≤ (((217909/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound25 (cuts : Result H) :
    (Frame.Block002.after[25]).contains H := by
  have lowerPaid := cuts ⟨50,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 9)) ≤ (((-109303/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨51,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 9)) ≤ (((267979/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109303/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 9)) ∧ (Contraction.Ray.rad (P:=P) (.inner 9)) ≤ (((267979/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound26 (cuts : Result H) :
    (Frame.Block002.after[26]).contains H := by
  have lowerPaid := cuts ⟨52,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10)) ≤ (((-163643/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨53,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 10)) ≤ (((220487/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((163643/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 10)) ∧ (Contraction.Ray.rad (P:=P) (.inner 10)) ≤ (((220487/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound27 (cuts : Result H) :
    (Frame.Block002.after[27]).contains H := by
  have lowerPaid := cuts ⟨54,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 11)) ≤ (((-109303/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨55,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 11)) ≤ (((267979/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109303/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 11)) ∧ (Contraction.Ray.rad (P:=P) (.inner 11)) ≤ (((267979/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound28 (cuts : Result H) :
    (Frame.Block002.after[28]).contains H := by
  have lowerPaid := cuts ⟨56,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12)) ≤ (((-7933/5000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨57,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 12)) ≤ (((217909/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((7933/5000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 12)) ∧ (Contraction.Ray.rad (P:=P) (.inner 12)) ≤ (((217909/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound29 (cuts : Result H) :
    (Frame.Block002.after[29]).contains H := by
  have lowerPaid := cuts ⟨58,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 13)) ≤ (((-109477/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨59,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 13)) ≤ (((269843/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109477/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 13)) ∧ (Contraction.Ray.rad (P:=P) (.inner 13)) ≤ (((269843/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound30 (cuts : Result H) :
    (Frame.Block002.after[30]).contains H := by
  have lowerPaid := cuts ⟨60,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14)) ≤ (((-159861/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨61,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 14)) ≤ (((110431/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((159861/100000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 14)) ∧ (Contraction.Ray.rad (P:=P) (.inner 14)) ≤ (((110431/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound31 (cuts : Result H) :
    (Frame.Block002.after[31]).contains H := by
  have lowerPaid := cuts ⟨62,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 15)) ≤ (((-109077/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨63,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*(Contraction.Ray.rad (P:=P) (.inner 15)) ≤ (((63339/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((109077/50000) : ℚ) : ℝ) ≤ (Contraction.Ray.rad (P:=P) (.inner 15)) ∧ (Contraction.Ray.rad (P:=P) (.inner 15)) ≤ (((63339/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound32 (cuts : Result H) :
    (Frame.Block002.after[32]).contains H := by
  have lowerPaid := cuts ⟨64,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ≤ (((-7179/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨65,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ≤ (((12031/12500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((7179/25000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ≤ (((12031/12500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound33 (cuts : Result H) :
    (Frame.Block002.after[33]).contains H := by
  have lowerPaid := cuts ⟨66,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ≤ (((-329/400) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨67,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ≤ (((49907/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((329/400) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ≤ (((49907/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound34 (cuts : Result H) :
    (Frame.Block002.after[34]).contains H := by
  have lowerPaid := cuts ⟨68,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ≤ (((-2537/5000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨69,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ≤ (((86811/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((2537/5000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ≤ (((86811/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound35 (cuts : Result H) :
    (Frame.Block002.after[35]).contains H := by
  have lowerPaid := cuts ⟨70,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ≤ (((-7179/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨71,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ≤ (((12031/12500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((7179/25000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ≤ (((12031/12500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound36 (cuts : Result H) :
    (Frame.Block002.after[36]).contains H := by
  have lowerPaid := cuts ⟨72,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ≤ (((-2537/5000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨73,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ≤ (((86811/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((2537/5000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ≤ (((86811/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound37 (cuts : Result H) :
    (Frame.Block002.after[37]).contains H := by
  have lowerPaid := cuts ⟨74,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ≤ (((-57973/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨75,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ≤ (((86817/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((57973/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ≤ (((86817/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound38 (cuts : Result H) :
    (Frame.Block002.after[38]).contains H := by
  have lowerPaid := cuts ⟨76,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ≤ (((-14863/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨77,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ≤ (((43689/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((14863/25000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ≤ (((43689/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound39 (cuts : Result H) :
    (Frame.Block002.after[39]).contains H := by
  have lowerPaid := cuts ⟨78,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ≤ (((-14863/25000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨79,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ≤ (((43689/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((14863/25000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ≤ (((43689/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound40 (cuts : Result H) :
    (Frame.Block002.after[40]).contains H := by
  have lowerPaid := cuts ⟨80,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change ((-1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ≤ (((-57973/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨81,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change ((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ≤ (((86817/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  change (((57973/100000) : ℚ) : ℝ) ≤ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ≤ (((86817/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid]

private theorem bound41 (cuts : Result H) :
    (Frame.Block002.after[41]).contains H := by
  have lowerPaid := cuts ⟨82,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+((-1 : ℚ) : ℝ)*P.Y 0) ≤ (((-697/12500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨83,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+((1 : ℚ) : ℝ)*P.Y 0) ≤ (((13849/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 1) = (P.X 0 + P.Y 0) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((697/12500) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 1) ∧ (Contraction.Diameter.path P 0 1) ≤ (((13849/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound42 (cuts : Result H) :
    (Frame.Block002.after[42]).contains H := by
  have lowerPaid := cuts ⟨84,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+((-1 : ℚ) : ℝ)*P.Y 1))) ≤ (((-16761/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨85,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+((1 : ℚ) : ℝ)*P.Y 1))) ≤ (((11689/50000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 2) = (P.X 0 + P.Y 0 + P.X 1 + P.Y 1) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((16761/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 2) ∧ (Contraction.Diameter.path P 0 2) ≤ (((11689/50000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound43 (cuts : Result H) :
    (Frame.Block002.after[43]).contains H := by
  have lowerPaid := cuts ⟨86,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+((-1 : ℚ) : ℝ)*P.Y 2))))) ≤ (((-599/2000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨87,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+((1 : ℚ) : ℝ)*P.Y 2))))) ≤ (((1853/5000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 3) = (P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((599/2000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 3) ∧ (Contraction.Diameter.path P 0 3) ≤ (((1853/5000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound44 (cuts : Result H) :
    (Frame.Block002.after[44]).contains H := by
  have lowerPaid := cuts ⟨88,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3))))))) ≤ (((-43151/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨89,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3))))))) ≤ (((6329/12500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 0 4) = (P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((43151/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 0 4) ∧ (Contraction.Diameter.path P 0 4) ≤ (((6329/12500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound45 (cuts : Result H) :
    (Frame.Block002.after[45]).contains H := by
  have lowerPaid := cuts ⟨90,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((-35901/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨91,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((10799/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 5 3) = (P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((35901/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 5 3) ∧ (Contraction.Diameter.path P 5 3) ≤ (((10799/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound46 (cuts : Result H) :
    (Frame.Block002.after[46]).contains H := by
  have lowerPaid := cuts ⟨92,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))) ≤ (((-22669/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨93,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))) ≤ (((1829/6250) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 6 2) = (P.X 6 + P.Y 6 + P.X 7 + P.Y 7) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((22669/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 6 2) ∧ (Contraction.Diameter.path P 6 2) ≤ (((1829/6250) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound47 (cuts : Result H) :
    (Frame.Block002.after[47]).contains H := by
  have lowerPaid := cuts ⟨94,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7) ≤ (((-10033/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨95,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7) ≤ (((15013/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 7 1) = (P.X 7 + P.Y 7) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((10033/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 7 1) ∧ (Contraction.Diameter.path P 7 1) ≤ (((15013/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound48 (cuts : Result H) :
    (Frame.Block002.after[48]).contains H := by
  have lowerPaid := cuts ⟨96,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+((-1 : ℚ) : ℝ)*P.Y 1) ≤ (((-223/4000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨97,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+((1 : ℚ) : ℝ)*P.Y 1) ≤ (((13849/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 1) = (P.X 1 + P.Y 1) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((223/4000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 1) ∧ (Contraction.Diameter.path P 1 1) ≤ (((13849/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound49 (cuts : Result H) :
    (Frame.Block002.after[49]).contains H := by
  have lowerPaid := cuts ⟨98,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+((-1 : ℚ) : ℝ)*P.Y 2))) ≤ (((-18561/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨99,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+((1 : ℚ) : ℝ)*P.Y 2))) ≤ (((223/800) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 2) = (P.X 1 + P.Y 1 + P.X 2 + P.Y 2) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((18561/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 2) ∧ (Contraction.Diameter.path P 1 2) ≤ (((223/800) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound50 (cuts : Result H) :
    (Frame.Block002.after[50]).contains H := by
  have lowerPaid := cuts ⟨100,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3))))) ≤ (((-15797/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨101,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3))))) ≤ (((41481/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 3) = (P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((15797/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 3) ∧ (Contraction.Diameter.path P 1 3) ≤ (((41481/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound51 (cuts : Result H) :
    (Frame.Block002.after[51]).contains H := by
  have lowerPaid := cuts ⟨102,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4))))))) ≤ (((-45001/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨103,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4))))))) ≤ (((54999/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 1 4) = (P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((45001/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 1 4) ∧ (Contraction.Diameter.path P 1 4) ≤ (((54999/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound52 (cuts : Result H) :
    (Frame.Block002.after[52]).contains H := by
  have lowerPaid := cuts ⟨104,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 6+(((-1 : ℚ) : ℝ)*P.Y 6+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((-15797/50000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨105,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 6+(((1 : ℚ) : ℝ)*P.Y 6+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((41481/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 6 3) = (P.X 6 + P.Y 6 + P.X 7 + P.Y 7 + P.X 0 + P.Y 0) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((15797/50000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 6 3) ∧ (Contraction.Diameter.path P 6 3) ≤ (((41481/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound53 (cuts : Result H) :
    (Frame.Block002.after[53]).contains H := by
  have lowerPaid := cuts ⟨106,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))) ≤ (((-18561/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨107,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))) ≤ (((223/800) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 7 2) = (P.X 7 + P.Y 7 + P.X 0 + P.Y 0) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((18561/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 7 2) ∧ (Contraction.Diameter.path P 7 2) ≤ (((223/800) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound54 (cuts : Result H) :
    (Frame.Block002.after[54]).contains H := by
  have lowerPaid := cuts ⟨108,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+((-1 : ℚ) : ℝ)*P.Y 2) ≤ (((-10033/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨109,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+((1 : ℚ) : ℝ)*P.Y 2) ≤ (((15013/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 1) = (P.X 2 + P.Y 2) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((10033/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 1) ∧ (Contraction.Diameter.path P 2 1) ≤ (((15013/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound55 (cuts : Result H) :
    (Frame.Block002.after[55]).contains H := by
  have lowerPaid := cuts ⟨110,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3))) ≤ (((-22669/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨111,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3))) ≤ (((5853/20000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 2) = (P.X 2 + P.Y 2 + P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((22669/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 2) ∧ (Contraction.Diameter.path P 2 2) ≤ (((5853/20000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound56 (cuts : Result H) :
    (Frame.Block002.after[56]).contains H := by
  have lowerPaid := cuts ⟨112,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4))))) ≤ (((-35901/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨113,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4))))) ≤ (((10799/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 3) = (P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((35901/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 3) ∧ (Contraction.Diameter.path P 2 3) ≤ (((10799/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound57 (cuts : Result H) :
    (Frame.Block002.after[57]).contains H := by
  have lowerPaid := cuts ⟨114,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 2+(((-1 : ℚ) : ℝ)*P.Y 2+(((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5))))))) ≤ (((-6171/12500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨115,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 2+(((1 : ℚ) : ℝ)*P.Y 2+(((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5))))))) ≤ (((56849/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 2 4) = (P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((6171/12500) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 2 4) ∧ (Contraction.Diameter.path P 2 4) ≤ (((56849/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound58 (cuts : Result H) :
    (Frame.Block002.after[58]).contains H := by
  have lowerPaid := cuts ⟨116,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 0+(((-1 : ℚ) : ℝ)*P.Y 0+(((-1 : ℚ) : ℝ)*P.X 1+(((-1 : ℚ) : ℝ)*P.Y 1+(((-1 : ℚ) : ℝ)*P.X 7+((-1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((-599/2000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨117,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 0+(((1 : ℚ) : ℝ)*P.Y 0+(((1 : ℚ) : ℝ)*P.X 1+(((1 : ℚ) : ℝ)*P.Y 1+(((1 : ℚ) : ℝ)*P.X 7+((1 : ℚ) : ℝ)*P.Y 7))))) ≤ (((1853/5000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 7 3) = (P.X 7 + P.Y 7 + P.X 0 + P.Y 0 + P.X 1 + P.Y 1) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((599/2000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 7 3) ∧ (Contraction.Diameter.path P 7 3) ≤ (((1853/5000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound59 (cuts : Result H) :
    (Frame.Block002.after[59]).contains H := by
  have lowerPaid := cuts ⟨118,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+((-1 : ℚ) : ℝ)*P.Y 3) ≤ (((-519/5000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨119,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+((1 : ℚ) : ℝ)*P.Y 3) ≤ (((14967/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 1) = (P.X 3 + P.Y 3) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((519/5000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 1) ∧ (Contraction.Diameter.path P 3 1) ≤ (((14967/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound60 (cuts : Result H) :
    (Frame.Block002.after[60]).contains H := by
  have lowerPaid := cuts ⟨120,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4))) ≤ (((-23387/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨121,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4))) ≤ (((29333/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 2) = (P.X 3 + P.Y 3 + P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((23387/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 2) ∧ (Contraction.Diameter.path P 3 2) ≤ (((29333/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound61 (cuts : Result H) :
    (Frame.Block002.after[61]).contains H := by
  have lowerPaid := cuts ⟨122,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5))))) ≤ (((-36673/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨123,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5))))) ≤ (((5389/12500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 3) = (P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((36673/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 3) ∧ (Contraction.Diameter.path P 3 3) ≤ (((5389/12500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound62 (cuts : Result H) :
    (Frame.Block002.after[62]).contains H := by
  have lowerPaid := cuts ⟨124,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 3+(((-1 : ℚ) : ℝ)*P.Y 3+(((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6))))))) ≤ (((-6269/12500) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨125,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 3+(((1 : ℚ) : ℝ)*P.Y 3+(((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6))))))) ≤ (((56543/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 3 4) = (P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((6269/12500) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 3 4) ∧ (Contraction.Diameter.path P 3 4) ≤ (((56543/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound63 (cuts : Result H) :
    (Frame.Block002.after[63]).contains H := by
  have lowerPaid := cuts ⟨126,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 4+((-1 : ℚ) : ℝ)*P.Y 4) ≤ (((-1067/10000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨127,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 4+((1 : ℚ) : ℝ)*P.Y 4) ≤ (((3753/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 4 1) = (P.X 4 + P.Y 4) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((1067/10000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 4 1) ∧ (Contraction.Diameter.path P 4 1) ≤ (((3753/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound64 (cuts : Result H) :
    (Frame.Block002.after[64]).contains H := by
  have lowerPaid := cuts ⟨128,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5))) ≤ (((-23601/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨129,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5))) ≤ (((29413/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 4 2) = (P.X 4 + P.Y 4 + P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((23601/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 4 2) ∧ (Contraction.Diameter.path P 4 2) ≤ (((29413/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound65 (cuts : Result H) :
    (Frame.Block002.after[65]).contains H := by
  have lowerPaid := cuts ⟨130,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 4+(((-1 : ℚ) : ℝ)*P.Y 4+(((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6))))) ≤ (((-36673/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨131,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 4+(((1 : ℚ) : ℝ)*P.Y 4+(((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6))))) ≤ (((5389/12500) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 4 3) = (P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((36673/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 4 3) ∧ (Contraction.Diameter.path P 4 3) ≤ (((5389/12500) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound66 (cuts : Result H) :
    (Frame.Block002.after[66]).contains H := by
  have lowerPaid := cuts ⟨132,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 5+((-1 : ℚ) : ℝ)*P.Y 5) ≤ (((-1067/10000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨133,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 5+((1 : ℚ) : ℝ)*P.Y 5) ≤ (((3753/25000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 5 1) = (P.X 5 + P.Y 5) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((1067/10000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 5 1) ∧ (Contraction.Diameter.path P 5 1) ≤ (((3753/25000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound67 (cuts : Result H) :
    (Frame.Block002.after[67]).contains H := by
  have lowerPaid := cuts ⟨134,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 5+(((-1 : ℚ) : ℝ)*P.Y 5+(((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6))) ≤ (((-23387/100000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨135,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 5+(((1 : ℚ) : ℝ)*P.Y 5+(((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6))) ≤ (((29333/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 5 2) = (P.X 5 + P.Y 5 + P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((23387/100000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 5 2) ∧ (Contraction.Diameter.path P 5 2) ≤ (((29333/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

private theorem bound68 (cuts : Result H) :
    (Frame.Block002.after[68]).contains H := by
  have lowerPaid := cuts ⟨136,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at lowerPaid
  change (((-1 : ℚ) : ℝ)*P.X 6+((-1 : ℚ) : ℝ)*P.Y 6) ≤ (((-519/5000) : ℚ) : ℝ) at lowerPaid
  push_cast at lowerPaid
  have upperPaid := cuts ⟨137,by decide +kernel⟩
  rw [Contraction.Advance.paid_iff] at upperPaid
  change (((1 : ℚ) : ℝ)*P.X 6+((1 : ℚ) : ℝ)*P.Y 6) ≤ (((14967/100000) : ℚ) : ℝ) at upperPaid
  push_cast at upperPaid
  have pathSum : (Contraction.Diameter.path P 6 1) = (P.X 6 + P.Y 6) := by
    norm_num [Contraction.Diameter.path,Finset.sum_range_succ,DiskCovering.N25.Lower.B16.Plane.half,shellSlot]
  change (((519/5000) : ℚ) : ℝ) ≤ (Contraction.Diameter.path P 6 1) ∧ (Contraction.Diameter.path P 6 1) ≤ (((14967/100000) : ℚ) : ℝ)
  push_cast
  constructor <;> linarith only [lowerPaid, upperPaid, pathSum]

end

theorem advance (prior : Ready H Frame.Block002.before) : Ready H Frame.Block002.after := by
  have cuts : Result H := Contraction.Advance.cut (schedule3.stage ⟨1, by decide⟩) view actual_check _
    (Frame.Block002.box H prior) (paid H prior)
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

end DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block002
