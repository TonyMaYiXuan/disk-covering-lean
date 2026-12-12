module

public import DiskCovering.N29.Lower.B16.WindowData
public import DiskCovering.Exact.Certificate.FiniteBitset
public import DiskCovering.Exact.Certificate.TwoDeepGraph
meta import DiskCovering.N29.Lower.B16.WindowData
meta import DiskCovering.Exact.Certificate.FiniteBitset
meta import DiskCovering.Exact.Certificate.TwoDeepGraph

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window
open DiskCovering.N29.Lower.Classification (arcTurnCap)
open Geometry.Basic (length)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Fin.NatCast
open Residual.Bridge.Receiver.BridgeLeaf (steps liftDiff turnLimit lifted_step_bound physical_short_turn)
open scoped BigOperators

def tag (U : Finset O) (i : O) : S := («prefix» U (i.val+1):S)
def labels (U : Finset O) (j : S) := (Finset.univ.filter (fun i : O => tag U i=j)).card

def labelCounts (U : Finset O) : Vector ℕ 9 :=
  let tags := Vector.ofFn (tag U)
  Vector.ofFn fun j => (Finset.univ.filter (fun i : O => tags.get i=j)).card

theorem labelCounts_get (U : Finset O) (j : S) : (labelCounts U).get j=labels U j := by
  have get_ofFn {m : ℕ} {α : Type} (f : Fin m → α) (x : Fin m) :
      (Vector.ofFn f).get x = f x := by
    change (Vector.ofFn f)[x.val] = f x
    rw [Vector.getElem_ofFn]
  simp only [labelCounts,labels,get_ofFn]

/-- The canonical spelling reads the same original multiplicities in both orientations. -/
def ringKey (U : Finset O) : ℕ := key (labels U)

def ringKeyExecutable (U : Finset O) : ℕ := key (labelCounts U).get

@[csimp] theorem ringKey_eq : ringKey=ringKeyExecutable := by
  funext U
  unfold ringKey ringKeyExecutable
  rw [show (labelCounts U).get=labels U from funext (labelCounts_get U)]

def close (wide : Bool) (i j : S) : Prop := if wide then i+1=j ∨ j+1=i else i=j
instance (wide : Bool) (i j : S) : Decidable (close wide i j) := by unfold close;infer_instance

def preceding (i : O) : List O := [i,i-1,i-2]

private theorem preceding_mem (a i : O) : a∈preceding i ↔ touches a i := by
  simp only [preceding,List.mem_cons,List.not_mem_nil,or_false,touches]
  rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq]
  exact or_congr eq_comm (or_congr eq_comm eq_comm)

def common_spoke (U : Finset O) (wide : Bool) (i j : O) : Bool :=
  (preceding i).any fun a => (preceding j).any fun b => decide (close wide (tag U a) (tag U b))

theorem common_spoke_iff (U : Finset O) (wide : Bool) (i j : O) :
    common_spoke U wide i j=true ↔ ∃ a b : O,touches a i ∧ touches b j ∧ close wide (tag U a) (tag U b) := by
  simp only [common_spoke,List.any_eq_true,decide_eq_true_eq,preceding_mem]
  constructor
  · rintro ⟨a,ai,b,bj,near⟩
    exact ⟨a,b,ai,bj,near⟩
  · rintro ⟨a,b,ai,bj,near⟩
    exact ⟨a,ai,b,bj,near⟩

def seen (U : Finset O) (wide : Bool) (i j : O) : Prop :=
  (∃ a b : O,touches a i ∧ touches b j ∧ close wide (tag U a) (tag U b)) ∧
    (steps i j:ℚ)*arcTurnCap<1-turnLimit wide
instance (U : Finset O) (wide : Bool) (i j : O) : Decidable (seen U wide i j) :=
  decidable_of_iff (common_spoke U wide i j=true ∧ (steps i j:ℚ)*arcTurnCap<1-turnLimit wide)
    ((common_spoke_iff U wide i j).and Iff.rfl)

abbrev Kind := Fin 4
def legal (U : Finset O) (i j : O) (g : Kind) : Prop :=
  if g=0 then j=i+1 else if g=1 then i=j+1 else seen U (g==3) i j
instance (U : Finset O) (i j : O) (g : Kind) : Decidable (legal U i j g) := by unfold legal;infer_instance
def wrap (i j : O) : ℚ := if j.val < i.val then 1 else 0
def fee (i j : O) (g : Kind) : ℚ :=
  if g=0 then arcTurnCap-wrap i j else if g=1 then wrap j i else turnLimit (g==3)-wrap i j

def decode : ℕ → ℕ → List (O×Kind)
  | 0,_ => []
  | k+1,x => if x≤1 then [] else (((x%64/4:ℕ):O),((x%4:ℕ):Kind))::decode k (x/64)
def mask (U : Finset O) : ℕ := Exact.Certificate.TwoDeepGraph.maskValue fun i => decide (i∈U)

private theorem mask_lt (U : Finset O) : mask U<65536 :=
  Exact.Certificate.TwoDeepGraph.maskValue_lt _

private theorem members_mask (U : Finset O) : Exact.Certificate.FiniteBitset.members 16 (mask U)=U := by
  ext i
  simp only [Exact.Certificate.FiniteBitset.mem_members,Exact.Certificate.FiniteBitset.mem,mask,
    Exact.Certificate.TwoDeepGraph.maskValue_testBit,decide_eq_true_eq]

attribute [local irreducible] survivors

def table : Array ℕ := badTickets.foldl (fun acc p => acc.setIfInBounds p.1 p.2) (Array.replicate 65536 0)
def route (U : Finset O) := decode 16 (table[mask U]?.getD 0)

attribute [irreducible] table route

def Checked (U : Finset O) (l : List (O×Kind)) : Prop :=
  (∀ k : Fin l.length,legal U (l.get k).1 (l.get (finRotate l.length k)).1 (l.get k).2) ∧
    (∑ k : Fin l.length,fee (l.get k).1 (l.get (finRotate l.length k)).1 (l.get k).2)<0
instance (U : Finset O) (l : List (O×Kind)) : Decidable (Checked U l) := by unfold Checked;infer_instance
def Tight (U : Finset O) : Prop :=
  let counts := labelCounts U
  ∀ j : S,counts.get j≤4 ∧ counts.get j+counts.get (j+1)≤5
instance (U : Finset O) : Decidable (Tight U) := by unfold Tight;infer_instance
def Inside (U : Finset O) : Prop :=
  let word := ringKey U
  ∃ t : Fin 71,survivors.get t=word
instance (U : Finset O) : Decidable (Inside U) := by unfold Inside;infer_instance

def scanNine (check : Finset O → Bool) : Bool :=
  (List.finRange 65536).all fun m =>
    let U := Exact.Certificate.FiniteBitset.members 16 m.val
    U.card != 9 || check U

theorem of_scanNine {check : Finset O → Bool} (ok : scanNine check=true)
    (U : Finset O) (size : U.card=9) : check U=true := by
  let addr : Fin 65536 := ⟨mask U,mask_lt U⟩
  have hit := List.all_eq_true.mp ok addr (List.mem_finRange addr)
  change ((Exact.Certificate.FiniteBitset.members 16 (mask U)).card != 9 ||
    check (Exact.Certificate.FiniteBitset.members 16 (mask U)))=true at hit
  simpa only [members_mask,size,bne_self_eq_false,Bool.false_or] using hit

private def checkMask (U : Finset O) : Bool :=
  if Tight U then decide (Inside U ∨ Checked U (route U)) else true

private theorem masks_checked : scanNine checkMask=true := by native_decide

/-- Every selection of nine genuine shell transitions reaches a surviving
word or a source cycle with strictly negative total price. -/
theorem database (U : Finset O) (size : U.card=9) (tight : Tight U) : Inside U ∨ Checked U (route U) := by
  have hit : decide (Inside U ∨ Checked U (route U))=true := by
    simpa only [checkMask,ite_eq_left tight] using of_scanNine masks_checked U size
  exact of_decide_eq_true hit

end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window
