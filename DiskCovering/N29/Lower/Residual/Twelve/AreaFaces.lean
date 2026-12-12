module

public import DiskCovering.N29.Lower.Residual.Twelve.AreaOrientation

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows
open Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows (Directed edgeDir neighbor_dir rotate_dir)
open Bridge.Receiver.BridgeLeaf (Slot rim17)
open DiskCovering.N29.Lower.Residual.Receiver (outer shell)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea
open scoped Classical Fin.NatCast
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

theorem labels (K : CanonicalAnnulus Y) : Function.Injective K.o ∧ Function.Injective K.s ∧ ∀ i j,K.o i≠K.s j := by
  refine ⟨(rim17 A hb).1.comp ((by decide : ∀ a : OwnerAction,Function.Injective (own a)) K.action),?_,?_⟩
  · exact P.vertices.injective.comp ((finCongr hs.symm).injective.comp
      ((by decide : ∀ v f,Function.Injective (siteTurn v f)) K.read.origin K.read.flip))
  · intro i j eq
    have eq' : Y.geom.l (Bridge.Receiver.BridgeLeaf.Window.outer (own K.action i))=Y.geom.l (Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell
        (siteTurn K.read.origin K.read.flip j))) := (Y.geom.rim _).trans (eq.trans (Y.shell _).symm)
    exact ((by decide : ∀ a : Slot,∀ b : S,Bridge.Receiver.BridgeLeaf.Window.outer a≠Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell b)) _ _) (Y.geom.l.injective eq')

def tipShell (K : CanonicalAnnulus Y) (i : Slot) : S := (cursor K.w (i.val+1):S)
def baseShell (K : CanonicalAnnulus Y) (i : Slot) (k : ℕ) : S := ((cursor K.w i.val+k:ℕ):S)
def ownerFace (K : CanonicalAnnulus Y) (i : Slot) : Finset (Fin n) := {K.o i,K.o (i+1),K.s (tipShell K i)}
def shellFace (K : CanonicalAnnulus Y) (i : Slot) (j : ℕ) : Finset (Fin n) :=
  let e := baseShell K i j
  {K.s e,K.o i,K.s (e+1)}

theorem actual_owner (K : CanonicalAnnulus Y) (i : Slot) : ownerFace K i∈A.labels.1 := by
  unfold ownerFace tipShell
  have actual := K.faces.1 i
  rw [Finset.insert_comm (K.s _) (K.o i),Finset.pair_comm (K.s _) (K.o (i+1))] at actual
  exact actual

theorem actual_shell (K : CanonicalAnnulus Y) (i : Slot) (j : ℕ) (small : j<K.w i-1) :
    shellFace K i j∈A.labels.1 := by
  simpa only [shellFace,baseShell,Finset.pair_comm,Finset.insert_comm] using K.faces.2 i j small

private theorem owner_directed (K : CanonicalAnnulus Y) (T : Orientation A.labels) (i : Slot) :
    Directed T (ownerFace K i) K.action.1 (K.o i) (K.o (i+1)) := by
  have face := actual_owner K i
  have sep := (labels K).1.ne ((by decide : ∀ j : Slot,j≠j+1) i)
  have rim := rim_dir K i
  cases h : K.action.1
  · have edge : (K.o i,K.o (i+1))∈A.labels.2 := by simpa [edgeDir,h] using rim
    refine ⟨face,?_⟩
    simp only [edgeDir,Bool.false_eq_true,ite_false]
    exact rim_directed T sep edge face
  · have face' : ({K.o (i+1),K.o i,K.s (tipShell K i)}:Finset (Fin n))∈A.labels.1 := by
      simpa only [ownerFace,Finset.insert_comm] using face
    have e := rim_directed T sep.symm (by simpa [edgeDir,h] using rim) face'
    refine ⟨face,?_⟩
    simp only [edgeDir,ite_true]
    have eq : (⟨{K.o (i+1),K.o i,K.s (tipShell K i)},face'⟩:↥A.labels.1)=⟨ownerFace K i,face⟩ :=
      Subtype.ext (Finset.insert_comm _ _ _)
    rw [eq] at e;exact e

private theorem previous (K : CanonicalAnnulus Y) (i : Slot) :
    tipShell K (i-1)=baseShell K i 0 := by
  have cases := (by decide : ∀ i : Slot,i=0 ∧ (i-1).val=16 ∨ (i-1).val+1=i.val) i
  rcases cases with ⟨rfl,h⟩|h
  · unfold tipShell baseShell
    have count : cursor K.w 17=9 := K.read.count
    rw [h,show (16:ℕ)+1=17 by decide,count]
    have zero : cursor K.w (0:Slot).val=0 := by simp [cursor]
    rw [zero]
    decide
  · simp only [tipShell,baseShell,h,add_zero]

private theorem one_step (K : CanonicalAnnulus Y) (i : Slot) (k : ℕ) :
    baseShell K i (k+1)=baseShell K i k+1 := by
  unfold baseShell
  rw [←Nat.add_assoc,Nat.cast_succ]

/-- Positive cyclic orientation of every original SSO triangle follows
from the preceding original SOO, advancing through the actual block
of shell vertices served by owner i. -/
theorem shell_directed (K : CanonicalAnnulus Y) (T : Orientation A.labels) (i : Slot)
    (j : ℕ) (small : j<K.w i-1) :
    Directed T (shellFace K i j) K.action.1 (K.s (baseShell K i j)) (K.o i) := by
  have inj := labels K
  have shellNE (a : S) : K.s a≠K.s (a+1) := inj.2.1.ne ((by decide : ∀ a : S,a≠a+1) a)
  induction j with
  | zero =>
    let p : Slot := i-1
    have eq : p+1=i := by simp [p]
    have ne := inj.1.ne ((by decide : ∀ i : Slot,i-1≠i) i)
    have src := rotate_dir T (inj.1.ne ((by decide : ∀ k : Slot,k≠k+1) p)) (inj.2.2 _ _) (inj.2.2 _ _)
      (owner_directed K T p)
    have e := src.1
    change Directed T (ownerFace K p) K.action.1 (K.o (p+1)) (K.s (tipShell K p)) at e
    rw [eq,previous K i] at e
    apply neighbor_dir T e (actual_shell K i 0 small) _ (inj.2.2 _ _) (by simp [shellFace]) (by simp [shellFace])
    intro same
    have member : K.o p∈shellFace K i 0 := same ▸ (show K.o p∈ownerFace K p by simp [ownerFace])
    simp only [shellFace,Finset.mem_insert,Finset.mem_singleton] at member
    exact member.elim (inj.2.2 _ _) (fun h => h.elim ne (inj.2.2 _ _))
  | succ j ih =>
    have past := ih (by omega)
    let s := baseShell K i j
    have src := rotate_dir T (inj.2.2 i s).symm (shellNE s) (inj.2.2 _ _) past
    have e := src.1
    change Directed T (shellFace K i j) K.action.1 (K.o i) (K.s (s+1)) at e
    rw [one_step K i j]
    apply neighbor_dir T e (actual_shell K i (j+1) small) _ (inj.2.2 _ _) (by simp [shellFace])
      (by simp [shellFace,one_step,s])
    intro same
    have member : K.s s∈shellFace K i (j+1) := same ▸ (show K.s s∈shellFace K i j by simp [shellFace,s])
    simp only [shellFace,one_step,Finset.mem_insert,Finset.mem_singleton] at member
    exact member.elim (shellNE s) (fun h => h.elim (inj.2.2 _ _).symm
      (inj.2.1.ne ((by decide : ∀ x : S,x≠x+1+1) s)))

theorem owner_raw (K : CanonicalAnnulus Y) (T : Orientation A.labels) (i : Slot) :
    raw T d (ownerFace K i)=orient (realSite K (K.o i)) (realSite K (K.o (i+1))) (realSite K (K.s (tipShell K i)))/2 := by
  have L := labels K
  exact area_of_dir K T (L.1.ne ((by decide : ∀ j : Slot,j≠j+1) i)) (L.2.2 _ _) (L.2.2 _ _) (owner_directed K T i)

theorem shell_raw (K : CanonicalAnnulus Y) (T : Orientation A.labels) (i : Slot) (j : ℕ) (sm : j<K.w i-1) :
    let e := baseShell K i j
    raw T d (shellFace K i j)=orient (realSite K (K.s (e+1))) (realSite K (K.s e)) (realSite K (K.o i))/2 := by
  let e := baseShell K i j
  have L := labels K
  have m := area_of_dir K T (L.2.2 i e).symm (L.2.1.ne ((by decide : ∀ x : S,x≠x+1) e)) (L.2.2 _ _)
    (shell_directed K T i j sm)
  change raw T d (shellFace K i j)=orient (realSite K (K.s e)) (realSite K (K.o i)) (realSite K (K.s (e+1)))/2 at m
  rw [m];dsimp [orient,cross,vsub];ring

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows
