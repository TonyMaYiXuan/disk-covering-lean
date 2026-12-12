module

public import DiskCovering.N29.Lower.Residual.Nine.EarPatchCoreData
public import DiskCovering.N29.Lower.Residual.Nine.EarAreaModel
public import DiskCovering.N29.Lower.Residual.Mother
meta import DiskCovering.N29.Lower.Residual.Nine.EarPatchCoreData
meta import DiskCovering.N29.Lower.Residual.Nine.EarAreaModel

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice
open DiskCovering.N29.Lower.Residual.Receiver (deep shellDegree)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (vertices)
open Bridge.Receiver.BridgeLeaf (ownerAt rim17)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular Fin.NatCast
open scoped Classical
noncomputable section

def old (p origin : S) (flip : Bool) (turn : Fin 3) (x : V) : DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.Site :=
  if h : x.val<9 then DiskCovering.N29.Lower.Residual.Receiver.shell (siteTurn origin flip ⟨x.val,h⟩-p)
  else DiskCovering.N29.Lower.Residual.Receiver.deep ((if flip then turn-((x.val-9:ℕ):Fin 3) else turn+((x.val-9:ℕ):Fin 3)).val)

def fits (p origin : S) (flip : Bool) (phase turn : Fin 3) := ∀ j : Fin 13,
  (coreSites phase j).image (old p origin flip turn)∈DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.fixedCore
instance (p o f a t) : Decidable (fits p o f a t) := by unfold fits;infer_instance
set_option maxHeartbeats 0 in
theorem rotations : ∀ (p o : S) (f : Bool),∃ a t : Fin 3,fits p o f a t := by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}
variable {hs : P.size=9} {B : Placed D Q hb P hs}

def label (K : Canonical B) (u : Fin 3→Fin n) (x : V) := if h : x.val<9 then K.s ⟨x.val,h⟩ else u ((x.val-9:ℕ):Fin 3)

structure CoreSites (K : Canonical B) where
  phase : Fin 3
  deep : Fin 3→Fin n
  faces : ∀ j : Fin 13,(coreSites phase j).image (label K deep)∈D.labels.1

theorem regular_core (K : Canonical B) (hn : n=29) (full : Q=Finset.univ \ positiveOwners d)
    (six : ∀ i∈Q \ Finset.univ.image P.vertices,6≤shellDegree D.labels i) : Nonempty (CoreSites K) := by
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
  have L : B18.K9.Classification.Eighteen.Chord.NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o := by
    refine ⟨P.vertices.injective.comp e.injective,setEq.trans P.vertex_set,fun j => P.genuine_owner (e j),fun j => ?_⟩
    have rot : finRotate P.size (e j)=e (j+1) := Bridge.Receiver.BridgeLeaf.Trace.rotate_cast hs j
    have outside := P.outside (e j)
    rw [rot] at outside
    have step : finRotate 9 j=j+1 := (by decide : ∀ j : Fin 9,finRotate 9 j=j+1) j
    rw [step]
    exact outside
  obtain ⟨p,l,ls,_,_,core⟩ := DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.regular_core_labels D hn hb P hs full v o L
    (fun i hi => six i (by rwa [←setEq])) (ownerAt D hb) (rim17 D hb).1 (rim17 D hb).2.1
  obtain ⟨a,t,same⟩:=rotations p K.read.origin K.read.flip
  let u:=fun k:Fin 3=>l (DiskCovering.N29.Lower.Residual.Receiver.deep ((if K.read.flip then t-k else t+k).val))
  have eq (x : V) : l (old p K.read.origin K.read.flip t x)=label K u x := by
    by_cases h : x.val<9
    · simp only [old,label,dite_eq_left h,ls,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.s,B.shell,show p+(siteTurn K.read.origin K.read.flip ⟨x.val,h⟩-p)=siteTurn K.read.origin K.read.flip ⟨x.val,h⟩ by abel]
      ; rfl
    · simp [old,label,h,u]
  refine ⟨⟨a,u,fun j=>?_⟩⟩
  have inCore := core _ (same j)
  have actual:=(Finset.mem_filter.mp inCore).1
  have labels : (⇑l ∘ old p K.read.origin K.read.flip t)=label K u := funext eq
  simpa only [Finset.image_image,labels] using actual

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.PatchPrice
