module

public import DiskCovering.N29.Lower.B16.SourceReplay
meta import DiskCovering.N29.Lower.B16.SourceReplay

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.SourceWord
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full shellSide side)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim cycleNext positiveOwners)
open Fin.NatCast
open scoped BigOperators

private theorem endpoints : ∀ a b : S,∀ f g : Bool,∀ j : S,
    let s := fun k => DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.perm a f (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.perm b g k)
    let e := physicalEdge a f (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.perm b g (if g then j+1 else j))
    (s j=e ∧ s (j+1)=e+1) ∨ (s j=e+1 ∧ s (j+1)=e) := by native_decide

theorem ownerEnds (s i : O) (f : Bool) :
    let p := fun j : O => if f then s-j else s+j
    let k := if f then p i-1 else p i
    (p i=k ∧ p (i+1)=k+1) ∨ (p i=k+1 ∧ p (i+1)=k) := by
  cases f
  · exact Or.inl ⟨rfl,(add_assoc _ _ _).symm⟩
  · right
    change s-i=s-i-1+1 ∧ s-(i+1)=s-i-1
    constructor <;> abel

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : S→Fin n} {A : Full D Q v o} {hb : (positiveOwners d).card=16}

/-- All owner, shell, face and handover labels use the same dihedral lifts. -/
structure BoundWord (A : Full D Q v o) (hb : (positiveOwners d).card=16) where
  pose : Pose
  sh : S→S
  atEdge : S→S
  shell_inj : Function.Injective sh
  reverseShell : Bool
  edge_inj : Function.Injective atEdge
  edge_eq : ∀ j,atEdge j=if reverseShell then sh (j+1) else sh j
  along : ∀ j,sh (j+1)=if reverseShell then sh j-1 else sh j+1
  ends : ∀ j,(sh j=atEdge j ∧ sh (j+1)=atEdge j+1) ∨
    (sh j=atEdge j+1 ∧ sh (j+1)=atEdge j)
  soa : ∀ i,A.third (slot hb (face pose i))=v (sh (sector pose.row i))
  ssa : ∀ j,o (atEdge j)=ownerAt D hb (site pose (headAt pose.row j:O))

private theorem canonicalEdge : ∀ a b : S,∀ f g : Bool,
    let sh := fun k => DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.perm a f (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.perm b g k)
    let t := fun j => physicalEdge a f (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.perm b g (if g then j+1 else j))
    Function.Injective t ∧ ∀ j,t j=if (f != g) then sh (j+1) else sh j := by native_decide

private theorem alongPerm : ∀ a b : S,∀ f g : Bool,∀ j : S,
    let s := fun k => DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.perm a f (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.perm b g k)
    s (j+1)=if (f != g) then s j-1 else s j+1 := by native_decide

private theorem perm_inj : ∀ a f,Function.Injective (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.perm a f) := by decide +kernel

private theorem bindPose (W : Worded A hb) (R : Readout W.frame 0)
    (P : Pose) (h : Fits (ports W.frame 0) P) : Nonempty (BoundWord A hb) := by
  let U := ports W.frame 0
  let a := W.frame.side (0-1)
  let b := DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.tag U (face P 0)
  refine ⟨⟨P,(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.perm a R.flip) ∘ shell P U,(physicalEdge a R.flip) ∘ port P U,
    (perm_inj _ _).comp (perm_inj _ _),R.flip != P.backwards,
    (canonicalEdge a b R.flip P.backwards).1,(canonicalEdge a b R.flip P.backwards).2,alongPerm a b R.flip P.backwards,fun j => endpoints a b R.flip P.backwards j,?_,?_⟩⟩
  · intro i
    rw [W.bound.rim,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.marked_side W.frame R]
    exact congrArg (fun j => v (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.perm a R.flip j)) (h.2.1 i)
  · intro j
    let k := site P (headAt P.row j:O)
    obtain ⟨mem,raw⟩ := h.2.2 j
    obtain ⟨e,he⟩ : ∃ e,W.frame.port e=0+k := (Finset.mem_filter.mp mem).2
    have ij := R.port k e he
    have eq : e=physicalEdge a R.flip (port P U j) := by
      rw [ij,←raw]
      rfl
    change o (physicalEdge a R.flip (port P U j))=ownerAt D hb k
    rw [←eq,W.bound.shell,he,zero_add]

attribute [local irreducible] proposed

theorem bind (W : Worded A hb) (inside : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.Inside (ports W.frame 0)) :
    Nonempty (BoundWord A hb) := by
  obtain ⟨R⟩ := W.readout 0
  exact bindPose W R (proposed _) (labels_checked _ R.size inside)

theorem sourceRim (B : BoundWord A hb) (i : O) :
    side D A.third (slot hb (face B.pose i))=
    {v (B.sh (sector B.pose.row i)),ownerAt D hb (site B.pose i),ownerAt D hb (site B.pose (i+1))} := by
  have next : cycleNext (slot hb (face B.pose i)) = slot hb (face B.pose i + 1) := slot_next hb _
  obtain ⟨l,h⟩|⟨l,h⟩ := ownerEnds B.pose.start i B.pose.backwards
  · simp only [side,B.soa,next,ownerAt];rw [show site B.pose i=face B.pose i from l,
      show site B.pose (i+1)=face B.pose i+1 from h]
  · simp only [side,B.soa,next,ownerAt];rw [show site B.pose i=face B.pose i+1 from l,
      show site B.pose (i+1)=face B.pose i from h];ext;simp [or_comm]

theorem sourceShell (B : BoundWord A hb) (j : S) :
    shellSide v o (B.atEdge j)=
    {v (B.sh j),ownerAt D hb (site B.pose (headAt B.pose.row j:O)),v (B.sh (j+1))} := by
  rw [shellSide,B.ssa,show finRotate 9 (B.atEdge j)=B.atEdge j+1 from
    (by decide : ∀ j : S,finRotate 9 j=j+1) _]
  rcases B.ends j with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> ext <;> simp [or_comm,or_left_comm,or_assoc]

end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.SourceWord
