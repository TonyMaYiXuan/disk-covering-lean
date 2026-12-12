module

public import DiskCovering.N29.Lower.Residual.Bridge.CentralSites
public import DiskCovering.N29.Lower.B18.TwoFans
public import DiskCovering.N29.Lower.B18.EarOrder
public import DiskCovering.N29.Lower.B18.Marked

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n} {g : Run→ℕ}
variable {R : Physical D x g} {f : Bool}

/-- The sole nonowner outside the block only touches the shell. All faces at
either original deep point therefore belong to this very eleven-site block. -/
theorem deep_degree (T : Remaining D Q hb x) (A : Autonomous d mark r D.labels Q)
    {a : Fin n} (hm : a∈Q \ Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) :
    4≤(neighbors D.labels.1 a).card ∧
      ((onBlock D.labels.1 Q).filter (fun f => a∈f)).card=(neighbors D.labels.1 a).card := by
  obtain ⟨y,ys,only,_⟩ := T.bridge
  obtain ⟨aq,deep⟩ := Finset.mem_sdiff.mp hm
  have no : a∉positiveOwners d := Finset.disjoint_left.mp A.nonowners aq
  have contained (b : Fin n) (hn : b∈neighbors D.labels.1 a) : b∈Q := by
    rcases site_cases x T.alone b with h|h|same
    · exact h
    · exact (deep (Finset.mem_filter.mpr ⟨aq,b,h,mem_neighbors.mp hn⟩)).elim
    · subst b
      have actual : a∈Q.filter (fun j => j∈neighbors D.labels.1 x) :=
        Finset.mem_filter.mpr ⟨aq,neighbor_symm hn⟩
      rw [only] at actual
      exact (deep ((Finset.mem_singleton.mp actual).symm ▸ ys)).elim
  have eqn : (onBlock D.labels.1 Q).filter (fun f => a∈f)=D.labels.1.filter (fun f => a∈f) := by
    ext t
    constructor
    · rintro m
      obtain ⟨m,am⟩ := Finset.mem_filter.mp m
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).1,am⟩
    · intro m
      obtain ⟨m,am⟩ := Finset.mem_filter.mp m
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨m,?_⟩,am⟩
      intro b bm
      by_cases eq : a=b
      · exact eq ▸ aq
      · exact contained b (adjacent_of_face m eq am bm)
  rw [eqn];exact B18.Classification.Eighteen.Chord.original_degree D no

theorem counts (L : Central R f Q) (T : Remaining D Q hb x) (A : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) :
    FanCounts D Q (L.label 9) (L.label 10) := by
  let S := Classification.Eighteen.shell Q (positiveOwners d) D.labels.1
  let F := onBlock D.labels.1 Q
  let x := L.label 9
  let y := L.label 10
  have pair : Q\S={x,y} := L.deeps
  have xm : x∈Q \ S := by rw [pair];simp
  have ym : y∈Q \ S := by rw [pair];simp
  have X := deep_degree T A xm
  have Y := deep_degree T A ym
  have total : F.card=11 := by have h := P.face_count;have := T.eleven;dsimp only [F];omega
  have dds : (F.filter (fun t => x∈t ∧ y∈t)).card=2 := L.both
  have eqn : F.filter (fun f => f⊆S)=noDeep F x y := by
    ext f
    simp only [noDeep,Finset.mem_filter]
    constructor
    · rintro ⟨hf,sub⟩
      exact ⟨hf,fun h => (Finset.mem_sdiff.mp xm).2 (sub h),fun h => (Finset.mem_sdiff.mp ym).2 (sub h)⟩
    · rintro ⟨hf,hx,hy⟩
      refine ⟨hf,fun k hk => ?_⟩
      by_contra bad
      have hin : k∈Q \ S := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hf).2 hk,bad⟩
      rw [pair] at hin
      simp only [Finset.mem_insert,Finset.mem_singleton] at hin
      rcases hin with rfl|rfl
      · exact hx hk
      · exact hy hk
  let N := fun i : Fin n => (F.filter (fun f => i∈f)).card
  let K := fun i j : Fin n => (starOnly F i j).card
  have by_x := (F.filter (fun f => x∈f)).card_filter_add_card_filter_not (fun f => y∈f)
  have by_y := (F.filter (fun f => y∈f)).card_filter_add_card_filter_not (fun f => x∈f)
  have by_nx := (F.filter (fun f => x∉f)).card_filter_add_card_filter_not (fun f => y∈f)
  have all := F.card_filter_add_card_filter_not (fun f => x∈f)
  simp only [Finset.filter_filter] at by_x by_y by_nx
  have two : (F.filter (fun f => x∈f ∧ y∈f)).card=2 := dds
  have two' : (F.filter (fun f => y∈f ∧ x∈f)).card=2 := by simpa only [and_comm] using two
  have dx : 2+K x y=N x := by simpa only [two,K,N,starOnly] using by_x
  have dy : 2+K y x=N y := by simpa only [two',K,N,starOnly] using by_y
  have rest : K y x+(noDeep F x y).card=(F.filter (fun f => x∉f)).card := by
    have order : F.filter (fun f => x∉f ∧ y∈f)=starOnly F y x := by
      ext f; simp only [starOnly,Finset.mem_filter]; tauto
    simpa only [order,K,noDeep] using by_nx
  change 2≤K x y ∧ 2≤K y x ∧ K x y+2=(neighbors D.labels.1 x).card ∧
    K y x+2=(neighbors D.labels.1 y).card ∧ K x y+K y x+(F.filter (fun f => f⊆S)).card=9
  rw [eqn]
  change 4≤_ ∧ N x=_ at X
  change 4≤_ ∧ N y=_ at Y
  change N x+_=F.card at all
  omega

theorem physical_fans (L : Central R f Q) (T : Remaining D Q hb x) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) :
    ∃ (v o : S→Fin n),NineLabels (Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o ∧
      EarPositions (onBlock D.labels.1 Q) (Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) v ∧
      CoreOrder (onBlock D.labels.1 Q) v (L.label 9) (L.label 10) := by
  have sz : (Classification.Eighteen.shell Q (positiveOwners d) D.labels.1).card=9 := P.size_eq.symm.trans hs
  obtain ⟨v,o,a,N,G,_,_,inc⟩ := B18.Classification.Eighteen.Marked.original_with_incidence D A hu (by have eleven := T.eleven; omega) sz
  have ears := original_ear_positions D A N (fun i j h => shell_edge_span D M W hu (by omega) N G h)
  exact ⟨v,o,N,ears,original_core_order D N inc ears (L.label.injective.ne (by decide : (9:C)≠10))
    L.deeps L.adjacent (counts L T A P hs) L.both⟩

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port
