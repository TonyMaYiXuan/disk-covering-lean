module

public import DiskCovering.N29.Lower.Residual.Nine.EarCanonical
public import DiskCovering.N29.Lower.Residual.Twelve.OwnerFaces
meta import DiskCovering.N29.Lower.Residual.Nine.EarCanonical
meta import DiskCovering.N29.Lower.Residual.Twelve.OwnerFaces

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (action exterior vertices)
open Bridge.Receiver.BridgeLeaf (Slot nextOwner ownerAt prevOwner)
open DiskCovering.N29.Lower.Residual.Receiver (kept)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B17.K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular
open Fin.NatCast
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hs : P.size=9} {B : Placed D Q hb P hs}

def Canonical.w (K : Canonical B) := B.word∘own K.action
def Canonical.o (K : Canonical B) (k : Slot) := ownerAt D hb (own K.action k)
def Canonical.s (K : Canonical B) (j : Fin 9) := B.physical.l (Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell (siteTurn K.read.origin K.read.flip j)))
def finish (i : Slot) (jump : Bool) := if jump then i+2 else i+1
def fromSlot (a : OwnerAction) (i : Slot) (jump : Bool) := if a.1 then own a (finish i jump) else own a i

private theorem structure_slots : ∀ (a : OwnerAction) (i : Slot) (jump : Bool),
    let b := fromSlot a i jump
    (tip b∈({own a i,own a (finish i jump)}:Finset Slot) ↔ jump=false) ∧
    (b=own a i ∨ b=own a (finish i jump)) ∧
    (jump=true → tip b=own a (i+1)) ∧
    ({own a i,own a (finish i jump)}:Finset Slot)={b,if jump then nextOwner (tip b) else tip b} ∧
    (if a.1 && jump then DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.side a i=tip b else DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.side a i=b) ∧
    ({own a (i-1),own a i,own a (i+1)}:Finset Slot)=start (prevOwner (own a i)) := by native_decide

theorem next_live (K : Canonical B) (i : Slot) (cut : K.w i=0) : K.w (i+1)≠0 := by
  intro bad
  have adj := (by decide : ∀ a : OwnerAction,∀ i : Slot,
    own a (i+1)=own a i+1 ∨ own a i=own a (i+1)+1) K.action i
  rcases adj with pos|neg
  · exact disjoint_tips B _ cut (pos ▸ bad)
  · exact disjoint_tips B _ bad (neg ▸ cut)

/-- Oriented slots of every actual source annulus: the raw owner row is either OOO or
SOO, and each advance supplies the original SSO row. Both circles retain the same action. -/
theorem Canonical.physical_rows (K : Canonical B) :
    (∀ i : Slot, K.w i=0 →
      ({K.o (i-1),K.o i,K.o (i+1)}:Finset (Fin n))∈D.labels.1) ∧
    (∀ i : Slot, K.w i≠0 →
      ({K.s (cursor K.w (i.val+1):Fin 9),K.o i,K.o (finish i (decide (K.w (i+1)=0)))}:Finset (Fin n))∈D.labels.1) ∧
    (∀ i : Slot,∀ j : ℕ,j<K.w i-1 →
      let k : Fin 9 := (cursor K.w i.val+j:Fin 9)
      ({K.s (k+1),K.s k,K.o i}:Finset (Fin n))∈D.labels.1) := by
  let A := K.action
  let S := origins D hb
  let o := ownerAt D hb
  have kept (i : Slot) : own A i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S ↔ K.w i≠0 := by
    change own A i∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S ↔ B.word (own A i)≠0
    simpa only [not_not] using (not_congr (B.tips (own A i))).symm
  constructor
  · intro i zero
    have dropped := dropped.mp ((B.tips (own A i)).mp zero)
    have f := (Finset.mem_filter.mp dropped).2
    have eq := (structure_slots A i false).2.2.2.2.2
    have z := congrArg (fun s : Finset Slot => s.image o) eq
    simp only [Finset.image_insert,Finset.image_singleton] at z
    exact z.symm ▸ f
  constructor
  · intro i live
    let j := decide (K.w (i+1)=0)
    let b := fromSlot A i j
    have rel := structure_slots A i j
    have liveEnd : K.w (finish i j)≠0 := by
      by_cases yes : K.w (i+1)=0
      · have n := next_live K (i+1) yes
        simpa [j,yes,finish,show i+1+1=i+2 by abel] using n
      · simp [j,yes,finish]
    have bLive : b∈B17.K11.Classification.SeventeenEleven.Ear.Many.kept S := by
      rcases rel.2.1 with left|right
      · have eq : b=own A i := left
        rw [eq]
        exact (kept i).mpr live
      · have eq : b=own A (finish i j) := right
        rw [eq]
        exact (kept _).mpr liveEnd
    have tip_b : b∈S ↔ j=true := by
      have tipcut : tip b∉B17.K11.Classification.SeventeenEleven.Ear.Many.kept S ↔ b∈S := by
        rw [dropped,(by decide : ∀ k : Slot,prevOwner (tip k)=k) b]
      rw [←tipcut]
      cases eq : j
      · have pair := rel.1.mpr eq
        rcases (show tip b=own A i ∨ tip b=own A (finish i j) by simpa only [Finset.mem_insert,Finset.mem_singleton] using pair) with left|right
        · simp [left,(kept i).mpr live]
        · simp [right,(kept _).mpr liveEnd]
      · have label : tip b=own A (i+1) := rel.2.2.1 eq
        have zero : K.w (i+1)=0 := of_decide_eq_true eq
        refine ⟨fun _ => rfl,fun _ => ?_⟩
        rw [label]
        exact fun h => (kept (i+1)).mp h zero
    have originalEnds : B17.K11.Classification.SeventeenEleven.Ear.Many.ends S b={own A i,own A (finish i j)} := by
      unfold B17.K11.Classification.SeventeenEleven.Ear.Many.ends B17.K11.Classification.SeventeenEleven.Ear.Many.next
      have ends := rel.2.2.2.1.symm
      by_cases cut : j=true
      · rw [ite_eq_left (tip_b.mpr cut)]
        rw [ite_eq_left cut] at ends
        exact ends
      · rw [ite_eq_right (fun h => cut (tip_b.mp h))]
        rw [ite_eq_right cut] at ends
        exact ends
    have same : B.frame.side (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.side A i)=B.frame.side b := by
      have ext := rel.2.2.2.2.1
      by_cases back : (A.1 && j)=true
      · have yes := (Bool.and_eq_true_iff.mp back).2
        rw [ite_eq_left back] at ext
        have cut : tip b∉B17.K11.Classification.SeventeenEleven.Ear.Many.kept S := dropped.mpr (by rw [(by decide : ∀ b : Slot,prevOwner (tip b)=b) b];exact tip_b.mpr yes)
        rw [ext,B.repeated _ cut,(by decide : ∀ b : Slot,prevOwner (tip b)=b) b]
      · rw [ite_eq_right back] at ext;rw [ext]
    have index : siteTurn K.read.origin K.read.flip (cursor K.w (i.val+1):Fin 9)=B.frame.side b := by
      have read : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.vertexAt K.read.origin K.read.flip (cursor K.w (i.val+1))=B.frame.side b :=
        (K.sides i).symm.trans same
      exact read
    have label : K.s (cursor K.w (i.val+1):Fin 9)=B.exterior.actual.w b := by
      unfold Canonical.s;rw [index];exact B.side b bLive
    have face := B.exterior.actual.actual b bLive
    rw [originalEnds,Finset.image_insert,Finset.image_singleton] at face
    rw [label];exact face
  · intro i j lt
    let k : Fin 9 := (cursor K.w i.val+j:Fin 9)
    have p : B.frame.support (tokenTurn K.read.origin K.read.flip k)=own A i := by
      have rail := K.rails i j lt
      change B.frame.support (tokenTurn K.read.origin K.read.flip ((cursor K.w i.val+j:ℕ):Fin 9))=own A i at rail
      simpa only [Nat.cast_add] using rail
    have face := P.outside (finCongr hs.symm (tokenTurn K.read.origin K.read.flip k))
    have l (t : Fin 9) := B.shell (siteTurn K.read.origin K.read.flip t)
    have o := B.support (tokenTurn K.read.origin K.read.flip k)
    rw [p] at o
    have endpoints := (by decide : ∀ v f (k : Fin 9),
      ({siteTurn v f (k+1),siteTurn v f k}:Finset (Fin 9))={tokenTurn v f k,tokenTurn v f k+1}) K.read.origin K.read.flip k
    have changeE := congrArg (fun s : Finset (Fin 9) => s.image (fun h => P.vertices (finCongr hs.symm h))) endpoints
    simp only [Finset.image_insert,Finset.image_singleton] at changeE
    have rotation := Bridge.Receiver.BridgeLeaf.Trace.rotate_cast hs (tokenTurn K.read.origin K.read.flip k)
    have hface : ({K.s (k+1),K.s k,K.o i}:Finset (Fin n)) =
        {P.vertices (finCongr hs.symm (tokenTurn K.read.origin K.read.flip k)),
         P.vertices (finRotate P.size (finCongr hs.symm (tokenTurn K.read.origin K.read.flip k))),
         P.supporter (finCongr hs.symm (tokenTurn K.read.origin K.read.flip k))} := by
      rw [←o,rotation];dsimp only [Canonical.s];simp only [l]
      ext t
      have h := (Finset.ext_iff.mp changeE) t
      simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
      tauto
    change {K.s (k+1),K.s k,K.o i}∈D.labels.1
    rw [hface]
    exact face

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing
