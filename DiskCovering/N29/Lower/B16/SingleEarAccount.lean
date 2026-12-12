module

public import DiskCovering.N29.Lower.B16.SingleEarCount

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open Geometry.Basic (cross)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord OwnerAnnulus.Sixteen B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.OriginalArea
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {P : ShellPatch (positiveOwners d) Q D.labels.1}

def demand {i : Slot} (R : Compressed D hb i) (T : Orientation D.labels) :=
  let z:=fun k:Slot=>scaled d (ownerAt D hb k)
  (∑ j:Fin 15,(cross (z (fromSlot i j)) (z (toSlot i j))/2-
    (area T d (rimRow D hb i R.w j)+(η:ℝ)*innerAngle d (rimRow D hb i R.w j))))+2*(η:ℝ)*Real.pi

structure Account (D : PhysicalDiagram d m r) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) : Prop where
  shell_count : P.size≤(row D 1).card
  bridge_count : ∀ x y,OwnerAnnulus.Sixteen.Cut.Attached D Q x y → (P.size=10 ∨ P.size=11) → P.size+2≤(row D 1).card
  single_ear : ∀ i,DiskCovering.N29.Lower.B16.Classification.SixteenTwoEar.Unique D hb i → ∃ R : Compressed D hb i,
    ∀ T : Orientation D.labels,(∀ f,0<tripleArea d (T.val f)) →
      12≤(row D 1).card → demand R T≤12*(single:ℝ)+12*(13/10)

theorem original (M : CappedMinimum 29 n r d) (A : Autonomous d m r D.labels Q) (hn : n=29)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hs : 10≤P.size ∧ P.size≤12) : Account D hb P := by
  refine ⟨shell_count A P hs,fun _ _ leaf k=>bridge_count A P k leaf,?_⟩
  intro i one
  obtain ⟨R⟩:=physical D hb M hn.le coarse cap one
  refine ⟨R,fun T pos twelve=>?_⟩
  exact (identity M hn one R T pos (η:ℝ)).2.trans_le (inside_bound M hn cap one R T pos twelve)

end
end DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar
