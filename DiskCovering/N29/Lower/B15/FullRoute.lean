module

public import DiskCovering.N29.Lower.B15.FullCounts

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cycleNext diskEdges ownerShell positiveOwners repeated)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Equidistant Full Measured shellSide side)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n}

/-- Indexed by actual oriented rim and shell labels, including each original
face witness and each actual handover, for all three full-block shell sizes. -/
structure Reading (A : Full D Q v o) (hb : (positiveOwners d).card=15) (T : Frame m) : Prop where
  address : Bound A hb T
  balance : ∀ x k, ((({k-1,k}:Finset O).filter (fun i => T.side i=x)).card+
      (Finset.univ.filter (fun j : Fin m => T.port j=k ∧ (x=j ∨ x=finRotate m j))).card)%2=0
  rim : ∀ i,∃ w,Equidistant d r {v (T.side i),ownerAt D hb i,ownerAt D hb (i+1)} w
  shell : ∀ j,∃ w,Equidistant d r {v j,v (finRotate m j),ownerAt D hb (T.port j)} w
  caps : ∀ j,multiplicity T j≤2
  exactSum : (∑ j,multiplicity T j)=15
  shellSum : count T 0+count T 1+count T 2=m
  edgeSum : count T 1+2*count T 2=15
  repeats : (K10.Classification.FifteenTen.used o).card+count T 0≤m
  ten : m=10 → count T 0≤1 ∧ count T 2=5+count T 0 ∧ count T 1+2*count T 0=5
  eleven : m=11 → count T 0≤3 ∧ count T 2=4+count T 0 ∧ count T 1+2*count T 0=7
  twelve : m=12 → count T 0≤4 ∧ count T 2=3+count T 0 ∧ count T 1+2*count T 0=9

theorem read [NeZero m] (A : Full D Q v o) (physical : Measured A) (hb : (positiveOwners d).card=15)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (dis : Disjoint Q (positiveOwners d)) (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (strip : DiskCovering.N29.Lower.B15.Classification.FifteenStrip.NoThree D hb) (roles : m=10 → K10.Classification.FifteenTen.Roles o) :
    ∃ T : Frame m,Reading A hb T := by
  obtain ⟨T,B⟩ := bind A hb L
  have even : Balanced T := parity A hb B L dis
  have caps := bounded A hb B L dis M hu strip
  obtain ⟨outer,edges⟩ := tallies T caps
  have repeated := support_rank A hb T B even
  refine ⟨T,B,by simpa only [Balanced,finRotate_apply] using even,?_,?_,caps,total T,outer,edges,repeated,?_,
    fun _ => by omega,fun _ => by omega⟩
  · intro i
    refine ⟨physical.rimWitness (slot hb i),?_⟩
    have rods := physical.rimRods (slot hb i)
    have next : cycleNext (slot hb i)=slot hb (i+1) := slot_next hb i
    unfold DiskCovering.N29.Lower.Classification.OwnerAnnulus.side at rods
    rw [B.rim i,next] at rods
    exact rods
  · intro j
    refine ⟨physical.shellWitness j,?_⟩
    simpa only [shellSide,B.shell] using physical.shellRods j
  · intro ten
    have many : 9≤(K10.Classification.FifteenTen.used o).card := by
      rcases roles ten with inj|⟨x,mem,_,single,_⟩
      · simp [K10.Classification.FifteenTen.used,Finset.card_image_of_injective _ inj,ten]
      · have erase := Finset.card_erase_add_one mem;omega
    omega

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen
