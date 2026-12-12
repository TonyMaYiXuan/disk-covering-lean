module

public import DiskCovering.N29.Lower.Residual.Nine.EarParity

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (Frame Row exterior replay selected)
open Bridge.Receiver.BridgeLeaf (Slot ownerAt prevOwner rim17)
open DiskCovering.N29.Lower.Residual.Receiver (edges kept)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B17.K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hs : P.size=9}

def source (S : Finset Slot) (T : Frame) (i : Slot) :=
  if i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S then DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.multiplicity T i else 0

structure Placed (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) extends Labeled D Q hb P hs where
  origin : Fin 9
  flip : Bool
  word : Slot→ℕ
  digits : word=source (origins D hb) frame
  tips : ∀ i,word i=0 ↔ i∉B17.K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb)
  max_digit : ∀ i,word i≤3
  doubles : (Finset.univ.filter (fun i => word i=3)).card≤1
  shell_lap : cursor word 17=9
  end_index : ∀ i : Slot,frame.side i=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.vertexAt origin flip (cursor word (i.val+1))
  run_edges : ∀ i : Slot,∀ j : ℕ,j<word i-1 → frame.support (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.edgeAt origin flip (cursor word i.val+j))=i
  center : Row→Point
  face_legs : ∀ t,FaceRods d r ((actualRows (origins D hb) frame t).image physical.l) (center t)
  hand : Slot→Point
  gap : Slot→ℝ
  ordered : OrderedAnchors hand gap
  seam : ∀ i,sqDist (d (ownerAt D hb i)) (hand i)≤r^2 ∧
    sqDist (d (ownerAt D hb (i+1))) (hand i)=sqDist (d (ownerAt D hb i)) (hand i)

theorem placed (B : Labeled D Q hb P hs) (dis : Disjoint Q (positiveOwners d))
    (many : 8≤(Finset.univ.image P.supporter).card) (hc : covers n d r) : Nonempty (Placed D Q hb P hs) := by
  let T := B.frame
  let S := origins D hb
  let w := source S T
  have setEq : (Finset.univ.image T.support).image (ownerAt D hb)=Finset.univ.image P.supporter := by
    rw [Finset.image_image];ext x;constructor
    · rintro m;obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp m
      exact Finset.mem_image.mpr ⟨finCongr hs.symm j,Finset.mem_univ _,(B.support j).symm⟩
    · rintro m;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
      let e := finCongr hs.symm
      exact Finset.mem_image.mpr ⟨e.symm i,Finset.mem_univ _,(B.support _).trans (congrArg P.supporter (e.apply_symm_apply i))⟩
  rw [←setEq,Finset.card_image_of_injective _ (rim17 D hb).1] at many
  obtain ⟨tour⟩ := replay T («local» B dis) many
  obtain ⟨R⟩ := read_owners tour
  have empty (i : Slot) (no : i∉B17.K11.Classification.SeventeenEleven.Ear.Many.kept S) : selected T i=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j mem
    have key := (Finset.mem_filter.mp mem).2
    have a := B.exterior.separated _ (dropped.mp no)
    have next : tip (prevOwner i)=i := (by decide : ∀ i : Slot,tip (prevOwner i)=i) i
    exact a.2 _ (by rw [next,←show B.frame.support j=i from key];exact (B.support j).symm)
  have equal (k : Slot) : w k-1=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.multiplicity T k-1 := by
    by_cases m : k∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S
    · change (if k∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S then DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.multiplicity T k else 0)-1=_
      rw [ite_eq_left m]
    · change (if k∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S then DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.multiplicity T k else 0)-1=_
      rw [ite_eq_right m]
      simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.multiplicity,empty _ m]
  have cur (j : ℕ) : cursor w j=cursor (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.multiplicity T) j := Finset.sum_congr rfl (fun i _ => equal _)
  have cap (i : Slot) : (selected T i).card≤2 :=
    Bridge.Receiver.BridgeLeaf.Trace.fiber_le_two (⟨fun k => Bridge.Receiver.BridgeLeaf.Trace.shell (T.side k),T.support,0,0⟩ : Bridge.Receiver.BridgeLeaf.Trace.Frame) many i
  let f := fun i : Slot => (selected T i).card
  have count := Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ) (f:=T.support) (fun i _ => Finset.mem_univ _)
  have mass : (∑ i,f i)=9 := by simpa [f,selected] using count.symm
  have units : Finset.univ.filter (fun i => 0<f i)=Finset.univ.image T.support := by
    ext i
    change (i∈Finset.univ.filter (fun i => 0<(selected T i).card)) ↔ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.card_pos,Finset.mem_image]
    simp [Finset.Nonempty,selected]
  have splits (i : Slot) : f i=(if 0<f i then 1 else 0)+(if f i=2 then 1 else 0) := by
    have le : f i≤2 := cap i;split_ifs <;> omega
  have db : (Finset.univ.filter (fun i => f i=2)).card≤1 := by
    have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => splits i)
    rw [Finset.sum_add_distrib] at h
    have counts (p : Slot→Prop) [DecidablePred p] :
        (∑ i : Slot,if p i then 1 else (0:ℕ))=(Finset.univ.filter p).card := by
      rw [←Finset.sum_filter]
      simp
    rw [counts,counts,units,mass] at h
    omega
  have exactD : Finset.univ.filter (fun i => w i=3)=Finset.univ.filter (fun i => f i=2) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    change ((if i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S then DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.multiplicity T i else 0)=3) ↔ f i=2
    by_cases mem : i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S
    · rw [ite_eq_left mem]
      change 1+f i=3 ↔ f i=2
      omega
    · rw [ite_eq_right mem]
      simp [f,empty _ mem]
  choose center real using fun t : Row => face_data (A:=D) hc (B.physical.faces _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
  obtain ⟨g,ord⟩ := shifted hb D.arcs 0
  let hand := fun i : Slot => switchPoint D.turns (finCongr hb.symm i)
  have trueHand : OrderedAnchors hand g := by simpa only [zero_add,hand] using ord
  refine ⟨⟨B,R.origin,R.flip,w,rfl,?_,?_,exactD.symm ▸ db,(cur 17).trans R.count,?_,?_,center,real,hand,g,trueHand,?_⟩⟩
  · intro i
    change ((if i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S then DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.multiplicity T i else 0)=0) ↔ i∉B17.K11.Classification.SeventeenEleven.Ear.Many.kept S
    by_cases h : i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S <;> simp [h,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.multiplicity]
  · intro i;by_cases h : i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S
    · dsimp only [w,source];rw [ite_eq_left h];dsimp only [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.multiplicity];have := cap i;omega
    · simp [w,source,h]
  · intro i;rw [cur];exact R.sides i
  · intro i j lt;rw [cur];exact R.edges i j (equal i ▸ lt)
  · intro i;have h := D.arcs.closed_arcs.switch_incidence hc (finCongr hb.symm i)
    rw [Bridge.Receiver.BridgeLeaf.Window.castNext hb.symm] at h
    obtain ⟨_,eq,bound⟩ := h
    have swap (a b : Point) : sqDist a b=sqDist b a := by unfold sqDist;ring
    have next : Bridge.Receiver.BridgeLeaf.Window.next17 i=i+1 := (by decide : ∀ i : Slot,Bridge.Receiver.BridgeLeaf.Window.next17 i=i+1) i
    rw [next] at eq
    simpa only [ownerAt,hand,swap (d _) (switchPoint _ _)] using And.intro bound eq.symm

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing
