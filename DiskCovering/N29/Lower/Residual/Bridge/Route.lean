module

public import DiskCovering.N29.Lower.Residual.Bridge.SampleInput
public import DiskCovering.N29.Lower.Residual.Bridge.WindowData
public import DiskCovering.N29.Lower.Residual.Bridge.Floyd
public import DiskCovering.N29.Lower.Residual.Bridge.Euler
public import DiskCovering.N29.Lower.Residual.Bridge.RingEnergy
public import DiskCovering.N29.Lower.Residual.Support17
public import DiskCovering.N29.Lower.Residual.ChordCutAll

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf
open DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf (eight_supporters)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen
open scoped Classical
noncomputable section

def shortRows : Window.Rows := Finset.univ.image (fun j : Fin 3 =>
  let f := sourceRows.get j
  ({f.1,f.2.1,f.2.2}: Finset Window.Site))

theorem short_rows_exit {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17}
    (Z : Window.Realization D hb shortRows) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : False := by
  apply selected_rows_impossible D hc hu hb Z.l Z.rim
  · intro j h
    rw [←D.listed.2.1] at h
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp h
    let t := (finCongr hb.symm).symm k
    have te : finCongr hb.symm t=k := (finCongr hb.symm).apply_symm_apply k
    have q := Z.rim t
    rw [te,eq] at q
    have e := congrArg Fin.val (Z.l.injective q)
    change 10+t.val=j.val at e
    have := j.isLt; omega
  · intro i
    have h := Z.faces _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simpa only [Finset.image_insert,Finset.image_singleton] using h

/-- The physical eleven-site residue after the forced leaf-star geometry
and the two explicit sparse window exclusions have been applied. -/
structure Remaining {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (x : Fin n) : Prop where
  eleven : Q.card=11
  alone : rest (positiveOwners d) Q={x}
  threeOwners : 3≤((positiveOwners d).filter (fun j => j∈neighbors D.labels.1 x)).card
  degree_le_seven : (neighbors D.labels.1 x).card≤7
  twoOriginal : 2≤(sideFaces D.labels.1 (positiveOwners d) x).card
  noChord : NoChord D
  bridge :
    ∃ y∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1),
      (Q.filter (fun j => j∈neighbors D.labels.1 x))={y} ∧
      (sideFaces D.labels.1 (positiveOwners d) x).card+2=(neighbors D.labels.1 x).card ∧
      ∃ a∈positiveOwners d,∃ b∈positiveOwners d,a≠b ∧
        ({x,y,a}:Finset (Fin n))∈D.labels.1 ∧ ({x,y,b}:Finset (Fin n))∈D.labels.1
  rows : ∀ P : ShellPatch (positiveOwners d) Q D.labels.1,P.size=9 →
    Nonempty (OuterRows D Q hb P x)
  fan : ∀ P : ShellPatch (positiveOwners d) Q D.labels.1,∀ Z : OuterRows D Q hb P x,
    ∃ j : Slot,∃ m : Fin 6,2≤m.val ∧ ownerSlots D hb x=window j m.val ∧
      (∀ i,Z.w i=x ↔ i∈innerPairs (window j m.val)) ∧
      ({Z.a,Z.b}:Finset (Fin n))={ownerAt D hb j,ownerAt D hb (finish j m)} ∧
      ∀ k∈window j m.val,k≠j → k≠finish j m → ∀ u∈Classification.Eighteen.neighbors D.labels.1 (ownerAt D hb k),
        u∈positiveOwners d ∨ u=x
  frame : ∀ P : ShellPatch (positiveOwners d) Q D.labels.1,P.size=9 → ∀ Z : OuterRows D Q hb P x,
    ∃ T : Trace.Frame,∃ Y : Window.Realization D hb (Trace.rows T),2≤T.width.val ∧
      Y.l (Window.inner 0)=Z.y ∧ Y.l (Window.inner 9)=x ∧ Window.Floyd.check (Trace.rows T)=true ∧ Trace.Balanced T ∧
      8≤(Finset.univ.image T.support).card ∧
      (∃ L : Trace.LocalReplay T,Trace.prefixWalk T L 17=Trace.positiveTour ∨ Trace.prefixWalk T L 17=Trace.negativeTour) ∧
      (∀ i,T.side i=9 ↔ i∈innerPairs (window T.first T.width.val)) ∧
      (∀ f,f∈D.labels.1 ↔ f∈onBlock D.labels.1 Q ∨ ∃ a : Trace.Row,(Trace.vertices T a).image Y.l=f) ∧
      ∀ k∈window T.first T.width.val,k≠T.first → k≠finish T.first T.width → ∀ l,T.support l≠k
  shortExcluded : ¬ Nonempty (Window.Realization D hb shortRows)
  firstEnergyExcluded : ¬ Nonempty (Window.Realization D hb Ring.sourceRows)
  cycleExcluded : ¬ Nonempty (Window.Realization D hb Window.Selected.rows)

theorem remaining_of_unmatched {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
    (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hs : P.size=9) (hn : n=29) (hb : (positiveOwners d).card=17) (hq : Q.card=11)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (short : ¬ Nonempty (Window.Realization D hb shortRows))
    (cycle : ¬ Nonempty (Window.Realization D hb Window.Selected.rows)) :
    ∃ x,Remaining D Q hb x := by
  obtain ⟨x,alone⟩ := sole_site A hn hb hq
  obtain ⟨owners,sides⟩ := three_owners_two_sides A alone
  have noChord := DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Cut.eleven_no_chord (D:=D) (hb:=hb) DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Cut.all_checks A M W hu P hn.le hs hq
  refine ⟨x,⟨hq,alone,owners,leaf_degree_seven A hb M.covering hu alone,sides,noChord,?_,
    fun P hs => outer_rows A P hs hn hb hq alone noChord,
    fun P Z => leaf_endpoints A Z alone noChord M.covering hu,?_,short,fun ⟨Y⟩ => Ring.impossible Y M.covering hu,cycle⟩⟩
  · obtain ⟨y,_,parent⟩ := parent_under_no_chords A P hs hn hb hq noChord alone
    obtain ⟨ys,deg,faces⟩ := parent_faces A alone parent
    exact ⟨y,ys,parent,deg,faces⟩
  · intro Pp hp Z
    obtain ⟨T,Y,width,parent,leaf,fan,faces,supports,exclusion⟩ := Trace.original A Z hp alone noChord M.covering hu
    have bal := Trace.actual_balance Y width A.nonowners faces
    have many : 8≤(Finset.univ.image T.support).card := supports.symm ▸ eight_supporters A Pp hu hn hb hp
    have leafStart : T.side T.first=9 := (fan _).mpr
      ((by decide : ∀ (s : Slot) (m : Fin 6),2≤m.val → s∈innerPairs (window s m.val)) T.first T.width width)
    exact ⟨T,Y,width,parent,leaf,Window.Floyd.necessary Y M.covering hu,bal,many,
      Trace.original_tour T width bal many leafStart,fan,faces,exclusion⟩

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf
