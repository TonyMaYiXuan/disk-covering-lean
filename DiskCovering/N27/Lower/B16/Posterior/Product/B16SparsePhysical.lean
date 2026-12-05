module

public import DiskCovering.N27.Lower.B16.PhaseClosure.B16HighArea
public import DiskCovering.N27.Lower.PhaseClosure.FiniteExitBank

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Sparse

open PhaseClosure Classification Classification.B16AreaEight UnitDiskVoronoi
open Residual.SourceGraphTransport Residual.B16EightRelabel

structure Layout where
  centers : Nat
  faces : List (Recipe 27)
  rods : List Rod
  mask : Nat
  deriving DecidableEq, Repr

def Layout.graph (s : Layout) : Target 16 27 := FiniteExitBank.target 15 s.mask

inductive Role where
  | anchor (i : Fin 16)
  | center (i : Fin 27)
  | witness (j : Nat)
  deriving DecidableEq, Repr

def Layout.role (s : Layout) (v : Fin 80) : Role :=
  if h : v.val<16 then .anchor ⟨v.val,h⟩ else
  if v.val<16+s.centers then .center (CanonicalOII.label (v.val-16)) else
    .witness (v.val-(16+s.centers))

def Layout.connected (s : Layout) : Role → Role → Bool
  | .anchor i,.center v => decide (v=CanonicalOII.label i.val ∨ v=CanonicalOII.label (nextOwner i).val)
  | .witness j,.center v =>
      match s.faces[j]? with
      | none => false
      | some q => decide (q.Valid s.graph ∧ q.Contains v)
  | _,_ => false

def Layout.allConnected (s : Layout) :=
  s.rods.all (fun a => s.connected (s.role a.1) (s.role a.2))

noncomputable section

variable {R : ℝ} {C : ActualCompetitor R} {hc : C.ownerCycle.count=16}
variable {l : Nat} {g : Target 16 l} {u : Fin 16} {b : Bool}
variable (s : Layout) (r : FrameGraphTransport.Relabel s.graph g u b) (I : Realization C hc g)

private def frame (u : Fin 16) (b : Bool) : Residual.B16EightRelabel.Data := ⟨b,u,false,0⟩

private def point (hb : C.owners.card=16) : Role → Point
  | .anchor i => actualAnchor C hb (anchor (frame u b) i)
  | .center v => C.centers (I.site (r.label v))
  | .witness j => (FrameGraphTransport.mapRecipe r.label (s.faces.getD j (.point 0))).cellPoint I

private theorem owner_site (hb : C.owners.card=16) (i : Fin 16) :
    I.site (r.label (CanonicalOII.label i.val)) = actualOwner C hb (owner (frame u b) i) := by
  change I.site (r.label (s.graph.owner i)) = _
  rw [r.owner,I.owner_eq,B16HighArea.owner_agrees]
  rfl

private theorem rod (hb : C.owners.card=16) (a c : Role) (h : s.connected a c=true) :
    sqDist (point s r I hb a) (point s r I hb c) ≤ C.coveringRadius^2 := by
  cases a <;> cases c <;> simp only [Layout.connected,Bool.false_eq_true,decide_eq_true_eq] at h
  · rename_i i v
    rcases h with rfl|rfl <;> simp only [point,owner_site s r I hb] <;>
      rcases owner_edge (frame u b) i with hd|hd
    · rw [hd.1]; exact (actual_arms C hb _).1
    · rw [hd.1]; exact (actual_arms C hb _).2
    · rw [hd.2]; exact (actual_arms C hb _).2
    · rw [hd.2]; exact (actual_arms C hb _).1
  · rename_i j v
    cases hh : s.faces[j]? with
    | none => simp [hh] at h
    | some q =>
      rw [hh] at h
      obtain ⟨ok,contains⟩ := of_decide_eq_true h
      have hcell := (FrameGraphTransport.mapRecipe r.label q).cellPoint_cells I (r.recipe_valid q ok)
        (FrameGraphTransport.mapRecipe_contains r.label q v contains)
      simpa [point,List.getD,hh] using cell_distance_le C.covers_actual hcell

theorem physical (s : Layout) (has : s.allConnected=true) (ex : RefutedRods s.rods) :
    FiniteDispatch.Excluded s.graph := by
  intro R C hc l g u b r I
  have hb : C.owners.card=16 := C.ownerCycle_count.symm.trans hc
  let z := fun i => B16AreaEight.mirror b (point s r I hb (s.role i))
  have zq (i : Fin 16) : z (site i.val)=B16AreaEight.mirror (frame u b).ownerReverse
      (actualAnchor C hb (anchor (frame u b) i)) := by
    have hi : i.val%80=i.val := Nat.mod_eq_of_lt (by have := i.isLt; omega)
    simp [z,site,Layout.role,hi,i.isLt,point,frame]
  apply ex z C.coveringRadius C.radius_nonneg C.below_upper.le
  · intro i
    rw [zq,mirror_unit]
    exact C.ownerCycle.switch_unit _
  · intro e he
    dsimp only [z]
    rw [mirror_distance]
    exact rod s r I hb _ _ (List.all_eq_true.mp has _ he)
  · have eqv : (fun i : Fin 16 => z (site i.val)) =
        (fun i => B16AreaEight.mirror (frame u b).ownerReverse (actualAnchor C hb (anchor (frame u b) i))) := funext zq
    rw [eqv,frame_area]
    exact (actual_lower C hb).le

end
end DiskCovering.N27.Posterior.Product.B16Sparse
