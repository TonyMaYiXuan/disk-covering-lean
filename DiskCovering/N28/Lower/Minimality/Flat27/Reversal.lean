module

public import DiskCovering.N28.Lower.Minimality.Flat27.Certified
public import DiskCovering.Geometry.Basic.OrthogonalPhase

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.Flat27
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N28.Lower.Minimality.Flat27.Physical Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.Basic.OrthogonalPhase DiskCovering.Energy.Simplex.SignedCircleCertificate
noncomputable section

variable {d : Fin 27 → Point} {C : BoundaryCycle d} {r : Row}

/-- The canonical graph may use the reverse boundary reading. Each anchor
then lies at the start of its owner interval in the original cycle. -/
structure ReversePlacement (r : Row) {d : Fin 27 → Point} (C : BoundaryCycle d) where
  labels : Equiv.Perm (Fin 27)
  order : Fin 16 ≃ Fin C.count
  face : Fin 36 ≃ VoronoiFace d
  owner : ∀ i, labels (onRim i)=C.owner (order i)
  backward : ∀ i,C.next (order (nextOwner i))=order i
  incidence : ∀ k,labels (member r k) ∈ (face (faceAt k)).val

def ReversePlacement.point (P : ReversePlacement r C) : Vertex → Point
  | .anchor i => reflect (C.switch (P.order (nextOwner i)))
  | .center i => reflect (d (P.labels i))
  | .witness j => reflect (P.face j).witness

theorem ReversePlacement.rods (P : ReversePlacement r C) (hn : NormalizedCover d upperRadius) :
    RodsWithin r P.point upperRadius := by
  intro e
  by_cases he : e.val<32
  · let i := Fin.ofNat 16 (e.val/2)
    have hh := C.switch_cells (P.order (nextOwner i))
    by_cases hp : e.val%2=0
    · have hc := hh.2
      rw [P.backward] at hc
      simpa only [rod,he,hp,ite_true,ReversePlacement.point,Prod.fst,Prod.snd,reflect_distance,P.owner] using
        cell_distance_le hn.covering hc
    · simpa only [rod,he,hp,ite_true,ite_false,ReversePlacement.point,Prod.fst,Prod.snd,reflect_distance,P.owner] using
        cell_distance_le hn.covering hh.1
  · let k := Fin.ofNat 108 (e.val-32)
    have hv := (P.face (faceAt k)).witness_mem hn.no_three_collinear _ (P.incidence k)
    simpa only [rod,he,ite_false,ReversePlacement.point,Prod.fst,Prod.snd,reflect_distance] using
      cell_distance_le hn.covering hv

private theorem reflected_point (t : ℝ) : reflect (boundaryPoint t)=boundaryPoint (-t) := by
  simp [reflect,boundaryPoint,mul_neg,Real.sin_neg,Real.cos_neg]

theorem ReversePlacement.ordered (P : ReversePlacement r C) (hn : NormalizedCover d upperRadius) :
    ∃ g u : Fin 16 → ℝ, ∃ t : ℝ, Ordered P.point g u t := by
  let g (i : Fin 16) := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) (P.order (nextOwner i))
  let u (i : Fin 16) := ∑ j ∈ prefixSet i,g j
  let t := -C.turns (P.order 0).castSucc
  have hs : ∑ i,g i=1 := by
    have he (i : Fin 16) : g i = (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) (((finRotate 16).trans P.order) i) := by
      have h : nextOwner i = finRotate 16 i := by
        apply Fin.ext; exact (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm
      change (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) (P.order (nextOwner i)) = (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) (P.order (finRotate 16 i))
      rw [h]
    simp_rw [he]
    exact (((finRotate 16).trans P.order).sum_comp (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C)).trans (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_sum C)
  have startEq (i : Fin 16) :
      boundaryPoint (-C.turns (P.order i).castSucc) = boundaryPoint (-C.turns (P.order (nextOwner i)).succ) := by
    have h := C.switch_eq_next_start (P.order (nextOwner i))
    rw [P.backward] at h
    have hr := congrArg reflect h.symm
    simpa only [Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch,reflected_point] using hr
  have hu (i : Fin 16) : boundaryPoint (t+u i)=boundaryPoint (-C.turns (P.order i).castSucc) := by
    induction i using Fin.induction with
    | zero =>
      have h0 : u 0=0 := by simp [u,prefixSet]
      rw [h0, add_zero]
    | succ k ih =>
      have he : nextOwner k.castSucc=k.succ := by
        apply Fin.ext
        change (k.val+1)%16=k.val+1
        exact Nat.mod_eq_of_lt (by omega)
      have h := point_add (ih.trans (startEq k.castSucc)) (g k.castSucc)
      have hs' : -C.turns (P.order (nextOwner k.castSucc)).succ+g k.castSucc =
          -C.turns (P.order k.succ).castSucc := by
        dsimp only [g,DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare]
        rw [he]; ring
      rw [hs'] at h
      change boundaryPoint (t+∑ j ∈ prefixSet k.succ,g j)=_
      rw [prefix_next,← add_assoc]
      exact h
  refine ⟨g,u,t,fun i => ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_pos C) _).le,?_,hs,fun _ => rfl,?_⟩
  · intro i
    exact ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) hn (by norm_num [upperRadius,upperRadiusQ]) hn.covering _).2.trans physical_cap
  · intro i
    change reflect (boundaryPoint (C.turns (P.order (nextOwner i)).succ))=boundaryPoint (t+u i)
    rw [reflected_point]
    exact ((hu i).trans (startEq i)).symm

theorem ReversePlacement.excluded (P : ReversePlacement r C) (hn : NormalizedCover d upperRadius)
    {b} (hb : b ∈ twoDeepBlocks) {rs} (hd : decode b.1=some rs) (hr : r∈rs) : False := by
  obtain ⟨g,u,t,ht⟩ := P.ordered hn
  exact excludes hb hd hr P.point (P.rods hn) g u t ht

end
end DiskCovering.N28.Lower.Minimality.Flat27
