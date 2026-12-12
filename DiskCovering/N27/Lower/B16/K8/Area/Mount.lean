module

public import DiskCovering.N27.Lower.B16.K8.Area.Anchor
meta import DiskCovering.N27.Lower.B16.K8.Area.Anchor

@[expose] public section

namespace DiskCovering.N27.Lower.B16.K8.Area.Classification.B16AreaEight
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Circle (mirror)

open Elimination.Residual.B16EightRelabel DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi

inductive Port where
  | boundary (i : Fin 16)
  | center (i : Fin 16)
  | shellPoint (j : Fin 8)
  | facePoint (j : Fin 8)
  deriving DecidableEq, Repr

def Shape.port (s : Shape) (v : Fin 80) : Port :=
  if h : v.val<16 then .boundary ⟨v.val,h⟩
  else if v.val<32 then .center (own (v.val-16))
  else if v.val<32+s.centers then .shellPoint (slot (v.val-32))
  else .facePoint (slot (v.val-(32+s.centers)))

def Port.act (d : Data) : Port → Port
  | .boundary i => .boundary (anchor d i)
  | .center i => .center (owner d i)
  | .shellPoint i => .shellPoint (shell d i)
  | .facePoint i => .facePoint (edge d i)

def connected (u : Support) : Port → Port → Bool
  | .boundary a,.center i => decide (i=a ∨ i=nextOwner a)
  | .facePoint j,.shellPoint i => decide (i=j ∨ i=nextShell j)
  | .facePoint j,.center i => decide (i=u j)
  | _,_ => false

def Mounted (p : Shape) (d : Data) (u : Support) : Prop :=
  ∀ a ∈ p.rods, connected u ((p.port a.1).act d) ((p.port a.2).act d) = true
instance (p : Shape) (d : Data) (u : Support) : Decidable (Mounted p d u) := by
  unfold Mounted
  infer_instance

private theorem owner_comp :
    ∀ ra rb : Bool, ∀ a b i : Fin 16,
    let p : Data := ⟨ra,a,false,0⟩
    let q : Data := ⟨rb,b,false,0⟩
    owner (compose p q) i=owner p (owner q i) ∧
    anchor (compose p q) i=anchor p (anchor q i) := by native_decide

private theorem shell_comp :
    ∀ ra rb : Bool, ∀ a b i : Fin 8,
    let p : Data := ⟨false,0,ra,a⟩
    let q : Data := ⟨false,0,rb,b⟩
    shell (compose p q) i=shell p (shell q i) ∧
    edge (compose p q) i=edge p (edge q i) := by native_decide

theorem Port.act_comp (outer inner : Data) (i : Port) :
    i.act (compose outer inner)=(i.act inner).act outer := by
  cases i with
  | boundary i =>
    exact congrArg Port.boundary
      (owner_comp outer.ownerReverse inner.ownerReverse outer.ownerBase inner.ownerBase i).2
  | center i =>
    exact congrArg Port.center
      (owner_comp outer.ownerReverse inner.ownerReverse outer.ownerBase inner.ownerBase i).1
  | shellPoint i =>
    exact congrArg Port.shellPoint
      (shell_comp outer.shellReverse inner.shellReverse outer.shellBase inner.shellBase i).1
  | facePoint i =>
    exact congrArg Port.facePoint
      (shell_comp outer.shellReverse inner.shellReverse outer.shellBase inner.shellBase i).2

theorem relabels_comp {u v w : Support} {a b : Data}
    (h₁ : Relabels a v w) (h₂ : Relabels b u v) : Relabels (compose a b) u w := by
  intro j
  rw [show edge (compose a b) j = edge a (edge b j) from
    (shell_comp a.shellReverse b.shellReverse a.shellBase b.shellBase j).2,h₁,h₂]
  exact (owner_comp a.ownerReverse b.ownerReverse a.ownerBase b.ownerBase (u j)).1.symm

private theorem connected_map {u v : Support} {d : Data} (bind : Relabels d u v)
    {a b : Port} (h : connected u a b=true) : connected v (a.act d) (b.act d)=true := by
  cases a <;> cases b <;> simp only [connected,Port.act,Bool.false_eq_true,decide_eq_true_eq] at h ⊢
  · rename_i i j
    rcases owner_edge d i with hdir|hdir <;> rcases h with rfl|rfl <;> simp [hdir.1,hdir.2]
  · simpa only [h] using (bind _).symm
  · rename_i i j
    rcases shell_edge d i with hdir|hdir <;> rcases h with rfl|rfl <;> simp [hdir.1,hdir.2]

theorem mount_comp {u v : Support} {p : Shape} {a b : Data}
    (h : Relabels a u v) (m : Mounted p b u) : Mounted p (compose a b) v := by
  intro xy he
  rw [Port.act_comp,Port.act_comp]
  exact connected_map h (m xy he)

noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (hb : C.owners.card=16) (hk : C.interfaceShell.card=8)

def original : Port → Point
  | .boundary i => actualAnchor C hb i
  | .center i => C.centers (actualOwner C hb i)
  | .shellPoint j => C.centers (DiskCovering.N27.Lower.Classification.BoundaryLabels.center C hb hk (DiskCovering.N27.Lower.Classification.BoundaryLabels.shellLabel j))
  | .facePoint j => C.faceWitness (DiskCovering.N27.Lower.Classification.BoundaryLabels.face C hk j)

private theorem original_rod {a b : Port} (h : connected (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hb hk) a b=true) :
    sqDist (original C hb hk a) (original C hb hk b) ≤ C.coveringRadius^2 := by
  cases a <;> cases b <;> simp only [connected,Bool.false_eq_true,decide_eq_true_eq] at h
  · rename_i i j
    rcases h with hij | hij <;> subst j
    · exact (actual_arms C hb i).1
    · exact (actual_arms C hb i).2
  · rename_i j i
    subst i
    apply C.faceWitness_rods
    rw [DiskCovering.N27.Lower.Classification.BoundaryLabels.face_labels C hb hk j,DiskCovering.N27.Lower.Classification.BoundaryLabels.center_owner]
    simp [actualOwner]
  · rename_i j i
    rcases h with hij | hij <;> subst i <;> apply C.faceWitness_rods <;>
      rw [DiskCovering.N27.Lower.Classification.BoundaryLabels.face_labels C hb hk j,rotate_shell] <;> simp [DiskCovering.N27.Lower.Classification.BoundaryLabels.center_shell]

theorem excludes_mounted (p : Shape) (ex : Refuted p) (d : Data)
    (hm : Mounted p d (DiskCovering.N27.Lower.Classification.BoundaryLabels.support C hb hk)) : False := by
  let z := fun i => mirror d.ownerReverse (original C hb hk ((p.port i).act d))
  have zq (i : Fin 16) : z (site i.val)=
      mirror d.ownerReverse (actualAnchor C hb (anchor d i)) := by
    have hi : i.val%80 = i.val := Nat.mod_eq_of_lt (by have := i.isLt; omega)
    simp [z,Shape.port,site,hi,i.isLt,Port.act,original]
  apply ex z C.coveringRadius C.radius_nonneg C.below_upper.le
  · intro i
    rw [zq,mirror_unit]
    exact C.ownerCycle.switch_unit _
  · intro xy hxy
    rw [show sqDist (z xy.1) (z xy.2) = _ from mirror_distance _ _ _]
    exact original_rod C hb hk (hm xy hxy)
  · have eqv : (fun i : Fin 16 => z (site i.val)) =
        (fun i => mirror d.ownerReverse (actualAnchor C hb (anchor d i))) := funext zq
    rw [eqv,frame_area]
    exact (actual_lower C hb).le

end
end DiskCovering.N27.Lower.B16.K8.Area.Classification.B16AreaEight
