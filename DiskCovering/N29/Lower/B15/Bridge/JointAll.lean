module

public import DiskCovering.N29.Lower.B15.Bridge.JointFirst
public import DiskCovering.N29.Lower.B15.Bridge.JointBlocks.Block000
public import DiskCovering.N29.Lower.B15.Bridge.JointBlocks.Block001
public import DiskCovering.N29.Lower.B15.Bridge.JointBlocks.Block002
public import DiskCovering.N29.Lower.B15.Bridge.JointBlocks.Block003
public import DiskCovering.N29.Lower.B15.Bridge.JointBlocks.Block004
public import DiskCovering.N29.Lower.B15.Bridge.JointBlocks.Block005

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Joint
open JointBlocks.Classification.FifteenBridgeTrace.RunBook.Joint (block0 block0Rows block1 block1Rows block2 block2Rows block3 block3Rows block4 block4Rows block5 block5Rows)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch positiveOwners)
open scoped Classical
noncomputable section

def remaining := (List.finRange 507).all fun i => if i=27 ∨ DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i≠(-1) then true else checked i
theorem rows : remaining=true := by
  rw [remaining, List.all_eq_true]
  intro i _
  by_cases h27 : i = 27
  · simp [h27]
  by_cases hp : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i = (-1)
  · simp only [h27, hp, ne_eq, not_true_eq_false, or_self, ite_false]
    by_cases h0 : i.val < 90
    · have ok := List.all_eq_true.mp block0 i (List.mem_finRange i)
      simpa [block0Rows, h0, h27, hp] using ok
    · by_cases h1 : i.val < 120
      · have ok := List.all_eq_true.mp block1 i (List.mem_finRange i)
        simpa [block1Rows, Nat.le_of_not_lt h0, h1, h27, hp] using ok
      · by_cases h2 : i.val < 154
        · have ok := List.all_eq_true.mp block2 i (List.mem_finRange i)
          simpa [block2Rows, Nat.le_of_not_lt h1, h2, h27, hp] using ok
        · by_cases h3 : i.val < 180
          · have ok := List.all_eq_true.mp block3 i (List.mem_finRange i)
            simpa [block3Rows, Nat.le_of_not_lt h2, h3, h27, hp] using ok
          · by_cases h4 : i.val < 210
            · have ok := List.all_eq_true.mp block4 i (List.mem_finRange i)
              simpa [block4Rows, Nat.le_of_not_lt h3, h4, h27, hp] using ok
            · have ok := List.all_eq_true.mp block5 i (List.mem_finRange i)
              simpa [block5Rows, Nat.le_of_not_lt h4, h27, hp] using ok
  · simp [hp]

/-- Every surviving actual 15-owner bridge is excluded on its own reflected
or unreflected vector using the 111 rods, three area prices and four shell ports. -/
theorem no_bridge {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {Q : Finset (Fin n)} {hb : (positiveOwners d).card=15} {P : ShellPatch (positiveOwners d) Q D.labels.1}
    {hk : P.size=10} {Z : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.Carriers D Q hb P hk}
    (S : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.Joint (fun i => DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census.price i=(-1)) Z) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : False := by
  obtain ⟨i,g,f,R,B,same,_,active,ports,wallet,_,_⟩ := S
  apply checked_sound B ports wallet i same _ hr hu
  by_cases h : i=27
  · simpa only [h] using first
  · have ok := List.all_eq_true.mp rows i (List.mem_finRange i)
    simpa [h,active] using ok

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Joint
