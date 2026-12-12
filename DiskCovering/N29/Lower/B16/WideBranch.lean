module

public import DiskCovering.N29.Lower.B16.ShiftExit
public import DiskCovering.N29.Lower.B16.SmallTen
public import DiskCovering.N29.Lower.B16.ChordExit

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch diskEdges ownerShell positiveOwners rimEdges)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured Route original)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=16}

/-- The exterior competitor is a genuine isolated nonowner, with a real
non-rim owner chord and at least four distinct triangles at that site. -/
def Island (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x : Fin n) : Prop :=
  rest (positiveOwners d) Q={x} ∧ neighbors D.labels.1 x⊆positiveOwners d ∧
  sideFaces D.labels.1 (positiveOwners d) x=D.labels.1.filter (fun f => x∈f) ∧
  4≤(sideFaces D.labels.1 (positiveOwners d) x).card ∧
  ∃ e∈diskEdges D.labels.1,e⊆positiveOwners d ∧ e∉rimEdges D.labels.2

inductive Classified (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) [NeZero P.size] : Prop where
  | island (hn : n=29) (hq : Q.card=12) (k : P.size=10 ∨ P.size=11)
      (x : Fin n) (shape : Island D Q x)
  | leaf (hn : n=29) (hq : Q.card=12) (k : P.size=10 ∨ P.size=11)
      (x y : Fin n) (shape : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.Attached D Q x y)
  | ear (full : Q=Finset.univ \ positiveOwners d) (counts : (n=28 ∧ Q.card=12) ∨ (n=29 ∧ Q.card=13))
      (f : Finset (Fin n)) (face : f∈D.labels.1) (only : f⊆positiveOwners d)
      (i j : O) (chord : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i))
      (leftRight : j≠DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.nextOwner i ∧ i≠DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.nextOwner j)
  | ring (full : Q=Finset.univ \ positiveOwners d) (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d)
      (counts : n=29 ∧ Q.card=13)
      {v o : Fin P.size→Fin n}
      (stokes : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
      (A : Full D Q v o) (paid : Measured A)
      (W : Paths.Original D hb v o) (first : Shift.Misses W)

theorem classified [NeZero P.size] (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (coarse : 10/49≤r) (hu : r≤(Root.cap:ℝ)) (hn : n=28 ∨ n=29)
    (s : 10≤P.size ∧ P.size≤12) (deep : P.size<Q.card) (B : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P)
    {v o : Fin P.size→Fin n}
    (L : B18.K9.Classification.Eighteen.Chord.NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (roles : DiskCovering.N29.Lower.B16.Classification.SixteenRoleBudget.Supply (positiveOwners d) o)
    (stokes : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (raw : Route D Q v o) : Classified D hb P := by
  have count (full : Q=Finset.univ \ positiveOwners d) :
      (n=28 ∧ Q.card=12) ∨ (n=29 ∧ Q.card=13) := by
    have c := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d))
    rw [←full,hb,Finset.card_univ,Fintype.card_fin] at c
    omega
  cases raw with
  | outside x away own =>
    rcases B.outer with full|⟨z,one,shape⟩
    · exact (away (full.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,own⟩)).elim
    have c := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Q∪positiveOwners d))
    change (rest (positiveOwners d) Q).card+(Q∪positiveOwners d).card=(Finset.univ:Finset (Fin n)).card at c
    rw [one,Finset.card_singleton,Finset.card_union_of_disjoint A.nonowners,hb,Finset.card_univ,Fintype.card_fin] at c
    have lo := B.size.1
    rcases shape with iso|⟨y,link⟩
    · exact .island (by omega) (by omega) (by omega) z ⟨one,iso⟩
    · exact .leaf (by omega) (by omega) (by omega) z y ⟨one,link⟩
  | ear full f face owns =>
    have edge : ∃ i j : O,ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i) ∧
        j≠DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.nextOwner i ∧ i≠DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.nextOwner j := by
      by_contra! no
      apply DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.no_owner_face (D:=D) (hb:=hb) _ f face owns
      intro i j adj
      by_cases yes : j=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.nextOwner i
      · exact Or.inl yes
      · exact Or.inr (no i j adj yes)
    obtain ⟨i,j,adj,both⟩ := edge
    exact .ear full (count full) f face owns i j adj both
  | annulus full none X Y =>
    have sizes : P.size=10 ∨ P.size=11 ∨ P.size=12 := by omega
    obtain ⟨W,actual⟩ := Paths.original (hb:=hb) M hu Y L roles A.nonowners sizes
    apply Classified.ring full none _ stokes X Y W (Shift.original (Shift.payable X Y W actual M coarse hu
      (by intro h;have := P.face_count;have := B.size;omega) stokes) M.covering.1 hu)
    rcases count full with ⟨ns,qs⟩|big
    · by_cases k : P.size=11
      · exact (DiskCovering.N29.Lower.B16.Classification.AnnularPrice.small16_eleven M A coarse hu ns hb P k qs full none).elim
      · exact (DiskCovering.N29.Lower.B16.Classification.AnnularPrice.small16_ten M A coarse hu ns hb P (by omega) qs none).elim
    · exact big
end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
