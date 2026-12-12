module

public import DiskCovering.N24.Lower.B14.LeafCore
public import DiskCovering.N24.Lower.B14.LeafLayoutData

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafCoreFrame
open Exact.Certificate.CompactStream DiskCovering.N24.Lower.B14.LeafCore
open scoped BigOperators

structure Frame where
  model : Fin 20
  reflected : Bool
  base : Fin 8

def Frame.group (F : Frame) (ear : Bool) : Fin 40 :=
  ⟨2*F.model.val+ear.toNat,by have := F.model.isLt; cases ear <;> simp <;> omega⟩

def Frame.shell (F : Frame) (i : Fin 8) : Fin 8 :=
  ⟨(F.base.val+(if F.reflected then 8-i.val else i.val))%8,by omega⟩

def mask (f : Finset (Fin 8)) := ∑ i∈f,2^i.val

def key (f g : Finset (Fin 8)) (r : Fin 8) :=
  ((min (mask f) (mask g))*256+(max (mask f) (mask g)))*8+r.val

def decodedLabels (F : Frame) (t : ℕ) : Finset (Fin 8) :=
  ((Finset.univ : Finset (Fin 8)).filter (fun i => DiskCovering.N24.Lower.B14.LeafLayouts.has t (14+i.val))).image F.shell

def binds (f g : Finset (Fin 8)) (r : Fin 8) (F : Frame) : Bool :=
  let grp := F.group false
  decide (F.shell ⟨DiskCovering.N24.Lower.B14.LeafRoutes.root grp%8,by omega⟩=r) &&
    (DiskCovering.N24.Lower.B14.LeafLayouts.core grp).all (fun t =>
      let p := decodedLabels F t
      decide (14≤t/576 ∧ t/576<t/24%24 ∧ t/24%24<t%24 ∧ t%24≤22) &&
        if t%24=22 then decide (p∈deepPairs f g) else decide (p=f ∨ p=g))

def tripleSets := (Finset.univ : Finset (Fin 8)).powersetCard 3

def coverage (lookup : ℕ → Option Frame) : Bool :=
  tripleSets.checkAll fun f => tripleSets.checkAll fun g =>
    decide (f=g ∨ (deepPairs f g).card≠6) ||
      (Finset.univ : Finset (Fin 8)).checkAll (fun r=>
        ((lookup (key f g r)).map (binds f g r)).getD false)

/-- The lookup supplies a single precomputed relabeling. The geometric
cycle and both source triangles are retained in the completeness statement. -/
theorem has_frame {lookup : ℕ → Option Frame} (ok : coverage lookup=true)
    {f g : Finset (Fin 8)} (fc : f.card=3) (gc : g.card=3) (fg : f≠g)
    (six : (deepPairs f g).card=6) (r : Fin 8) : ∃ F,binds f g r F=true := by
  have mem {s : Finset (Fin 8)} (c : s.card=3) : s∈tripleSets :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,c⟩
  have first := (Finset.checkAll_eq_true _ _).mp ok f (mem fc)
  have both := (Finset.checkAll_eq_true _ _).mp first g (mem gc)
  simp only [fg,six,ne_eq,not_true_eq_false,or_self,decide_false,Bool.false_or] at both
  have hit := (Finset.checkAll_eq_true _ _).mp both r (Finset.mem_univ _)
  cases e : lookup (key f g r) with
  | none => simp [e] at hit
  | some F => exact ⟨F,by simpa [e] using hit⟩

end DiskCovering.N24.Lower.B14.LeafCoreFrame
