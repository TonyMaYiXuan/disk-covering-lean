module

public import DiskCovering.N29.Lower.Residual.Twelve.WordRows
public import DiskCovering.N29.Lower.Residual.Mother
meta import DiskCovering.N29.Lower.Residual.Twelve.WordRows
meta import DiskCovering.N29.Lower.Residual.Mother

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
open Bridge.Receiver.BridgeLeaf (Slot ownerAt rim17)
open DiskCovering.N29.Lower.Residual.Receiver (Row deep outer shellDegree)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.Residual.Receiver00
open scoped Classical
noncomputable section

/-- The input row labels use 0..8 for the ordered shell. Subtract the
original three-deep fan phase to put the three real ports at 0,3,6.
The unused tenth window slot never occurs in an annular row. -/
def toRegular (p : Fin 9) (i : Bridge.Receiver.BridgeLeaf.Window.Site) : DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.Site :=
  if h : i.val<9 then DiskCovering.N29.Lower.Residual.Receiver.shell ((⟨i.val,h⟩:Fin 9)-p)
  else if i.val=9 then deep 0 else ownerSlot ⟨i.val-10,by omega⟩

private theorem mapS : ∀ p j,toRegular p (Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell j))=DiskCovering.N29.Lower.Residual.Receiver.shell (j-p) := by decide
private theorem mapO : ∀ p i,toRegular p (Bridge.Receiver.BridgeLeaf.Window.outer i)=ownerSlot i := by decide

def markedFaces (p : Fin 9) (g : Fin 9→ℕ) (flip : Bool) (start : Slot) : FaceSet 29 :=
  DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.fixedCore ∪ (wordRows g flip start).image (fun f => f.image (toRegular p))

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hs : P.size=9}

structure Regular (W : Worded D Q hb P hs) where
  phase : Fin 9
  label : DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.Site ≃ Fin n
  rim : ∀ i,label (ownerSlot i)=ownerAt D hb i
  shell : ∀ j,label (DiskCovering.N29.Lower.Residual.Receiver.shell j)=P.vertices (finCongr hs.symm (phase+j))
  actual : (markedFaces phase W.word.g W.word.flip W.word.start).image (fun f => f.image label)=D.labels.1

/-- An arbitrary observed outer word, including zero fans and low ordinary
shell degrees, acquires its complete source 39-face labeling whenever
the three deep vertices have degree at least six. -/
theorem regular (W : Worded D Q hb P hs) (hn : n=29) (full : Q=Finset.univ \ positiveOwners d)
    (six : ∀ i∈Q \ Finset.univ.image P.vertices,6≤shellDegree D.labels i) : Nonempty (Regular W) := by
  let e := finCongr hs.symm
  let v := fun j : Fin 9 => P.vertices (e j)
  let o := fun j : Fin 9 => P.supporter (e j)
  have setEq : Finset.univ.image v=Finset.univ.image P.vertices := by
    ext x
    constructor
    · intro h; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (e j))
    · intro h; obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨e.symm k,Finset.mem_univ _,congrArg P.vertices (e.apply_symm_apply _)⟩
  have L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o := by
    refine ⟨P.vertices.injective.comp e.injective,setEq.trans P.vertex_set,fun j => P.genuine_owner (e j),fun j => ?_⟩
    have rot : e (finRotate 9 j) = finRotate P.size (e j) := by
      dsimp only [e]
      have h := Bridge.Receiver.BridgeLeaf.Trace.rotate_cast hs j
      rw [show finRotate 9 j = j+1 from (by decide : ∀ j : Fin 9,finRotate 9 j=j+1) j]
      exact h.symm
    change {P.vertices (e j),P.vertices (e (finRotate 9 j)),P.supporter (e j)}∈D.labels.1
    rw [rot]
    exact P.outside (e j)
  obtain ⟨p,l,ls,lo,_,core⟩ := DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.regular_core_labels D hn hb P hs full v o L
    (fun i hi => six i (by rwa [←setEq])) (ownerAt D hb) (rim17 D hb).1 (rim17 D hb).2.1
  have Pcard : Q.card=12 := by
    have num := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d))
    rw [←full,hb,Finset.card_univ,Fintype.card_fin] at num; omega
  have allCore : DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.fixedCore.image (fun f => f.image l)=onBlock D.labels.1 Q := by
    apply Finset.eq_of_subset_of_card_le
    · intro f mem; obtain ⟨a,h,rfl⟩ := Finset.mem_image.mp mem; exact core _ h
    · rw [Finset.card_image_of_injective _ (Finset.image_injective l.injective),show DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.fixedCore.card=13 by native_decide]
      have num := P.face_count; omega
  have changeS (j) : l (toRegular p (Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell j)))=W.geom.l (Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell j)) := by
    rw [mapS,ls,W.shell]
    change P.vertices (e (p+(j-p)))=P.vertices (e j)
    rw [show p+(j-p)=j by abel]
  have changeO (i) : l (toRegular p (Bridge.Receiver.BridgeLeaf.Window.outer i))=W.geom.l (Bridge.Receiver.BridgeLeaf.Window.outer i) := by rw [mapO,lo,W.geom.rim]; rfl
  have translate (a : Row) :
      ((vertices W.frame a).image (toRegular p)).image l=(vertices W.frame a).image W.geom.l := by
    cases a with
    | inl i => simp only [vertices,Finset.image_insert,Finset.image_singleton,changeS,changeO]
    | inr j => simp only [vertices,Finset.image_insert,Finset.image_singleton,changeS,changeO]
  refine ⟨⟨p,l,lo,ls,?_⟩⟩
  ext f
  rw [markedFaces,Finset.image_union,allCore,←readback W.word,W.faces f]
  simp only [Finset.mem_union]
  constructor
  · rintro (inner|out)
    · exact Or.inl inner
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp out
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
      exact Or.inr ⟨j,(translate j).symm⟩
  · rintro (inner|⟨j,rfl⟩)
    · exact Or.inl inner
    · exact Or.inr (Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),translate j⟩)

private theorem ordered {b : ℕ} {o : Fin b→Fin n} {t : TurnBox b} (h : b=17)
    (H : StrictArcFamily o d t) :
    ∃ g : Slot→ℝ,OrderedAnchors (fun i => switchPoint t (finCongr h.symm i)) g := by
  subst b
  exact ⟨switchAngle t,ordered_switches H⟩

/-- The normalized source graph supplies the 117 face-witness rods and
34 directed handover rods, hence all 151 inequalities, on one physical
numbering. Its 17 anchors have the true one-turn order. -/
theorem Regular.rods {W : Worded D Q hb P hs} (C : Regular W) (hn : n=29) (hc : covers n d r) :
    let F := markedFaces C.phase W.word.g W.word.flip W.word.start
    let q := fun i : Slot => switchPoint D.turns (finCongr hb.symm i)
    F.card=39 ∧ (∀ f∈F,f.card=3) ∧ ∃ w : ↥F→Point,∃ g : Slot→ℝ,OrderedAnchors q g ∧
      (∀ f : ↥F,∀ s∈f.val,sqDist (d (C.label s)) (w f)≤r^2) ∧
      ∀ i : Slot,sqDist (q i) (d (C.label (ownerSlot i)))≤r^2 ∧
        sqDist (q i) (d (C.label (ownerSlot (next i))))≤r^2 := by
  let F := markedFaces C.phase W.word.g W.word.flip W.word.start
  have real' (f) (hf : f∈F) : f.image C.label∈D.labels.1 := C.actual ▸ Finset.mem_image_of_mem _ hf
  have size : F.card=39 := by
    have q := congrArg Finset.card C.actual
    rw [Finset.card_image_of_injective _ (Finset.image_injective C.label.injective)] at q
    have count := D.incidences.recurs.face_count
    rw [hb] at count
    change F.card=D.labels.1.card at q; omega
  have arity (f) (hf : f∈F) : f.card=3 := by
    have h := (D.incidences.faces _ (real' f hf)).1
    simpa only [Finset.card_image_of_injective _ C.label.injective] using h
  have chooseW (f : ↥F) : ∃ u : Point,∀ k∈f.val,sqDist (d (C.label k)) u≤r^2 := by
    obtain ⟨u,_,H⟩ := D.face_rods hc (real' f.val f.property)
    exact ⟨u,fun k h => (H _ (Finset.mem_image_of_mem _ h)).1⟩
  choose w Wrod using chooseW
  obtain ⟨g,angles⟩ := ordered hb D.arcs
  refine ⟨size,arity,w,g,angles,Wrod,fun i => ?_⟩
  obtain ⟨_,eq,rod⟩ := D.arcs.closed_arcs.switch_incidence hc (finCongr hb.symm i)
  rw [Bridge.Receiver.BridgeLeaf.Window.castNext hb.symm] at eq
  rw [C.rim,C.rim]
  exact ⟨rod,eq ▸ rod⟩

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
