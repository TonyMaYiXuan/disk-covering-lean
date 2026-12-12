module

public import DiskCovering.N28.Lower.Minimality.Flat27.Physical
public import DiskCovering.N28.Lower.Classification.OwnerWindow
public import DiskCovering.Energy.SupportCapacity.BoundaryArcResource
meta import DiskCovering.N28.Lower.Minimality.Flat27.Physical
meta import DiskCovering.N28.Lower.Classification.OwnerWindow
meta import DiskCovering.Energy.SupportCapacity.BoundaryArcResource

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.Flat27
open Root (upperRadius upperRadiusQ)

open DiskCovering.N28.Lower.Minimality.Flat27.Physical Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Energy.Simplex.SignedCircleCertificate
noncomputable section

theorem physical_cap : Real.arcsin upperRadius / Real.pi ≤ (DiskCovering.N28.Lower.Minimality.Flat27.Physical.gapCap : ℝ) := by
  have hs : Exact.Interval.RationalTrig50.checkSmallSinPi DiskCovering.N28.Lower.Minimality.Flat27.Physical.gapCap
      ⟨22572499143/10^11,22572499144/10^11⟩ = true := by native_decide
  have h := Classification.OwnerWindow.asin_lt_phase (x := upperRadius)
    (by norm_num [upperRadius,upperRadiusQ]) (by norm_num [DiskCovering.N28.Lower.Minimality.Flat27.Physical.gapCap]) hs
    (by norm_num [upperRadius,upperRadiusQ])
  exact (div_le_iff₀ Real.pi_pos).mpr (by linarith)

theorem point_add {a b : ℝ} (he : boundaryPoint a=boundaryPoint b) (t : ℝ) :
    boundaryPoint (a+t)=boundaryPoint (b+t) := by
  have hc := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  change Real.cos (2*Real.pi*a)=Real.cos (2*Real.pi*b) at hc
  change Real.sin (2*Real.pi*a)=Real.sin (2*Real.pi*b) at hs
  simp only [boundaryPoint,mul_add,Real.cos_add,Real.sin_add,hc,hs]

theorem prefix_next (g : Fin 16 → ℝ) (i : Fin 15) :
    (∑ j ∈ prefixSet i.succ,g j) = (∑ j ∈ prefixSet i.castSucc,g j)+g i.castSucc := by
  have eq : prefixSet i.succ=insert i.castSucc (prefixSet i.castSucc) := by
    ext j
    simp only [prefixSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Fin.val_succ,Fin.val_castSucc,Fin.ext_iff]
    omega
  have hn : i.castSucc ∉ prefixSet i.castSucc := by simp [prefixSet]
  rw [eq,Finset.sum_insert hn,add_comm]

/-- The seam may start at any true switch. Its common phase and all capped
turns are reconstructed from the supplied boundary cycle and its actual order. -/
theorem Placement.ordered {r : Row} {d : Fin 27 → Point} {C : BoundaryCycle d}
    (P : Placement r C) (hn : NormalizedCover d upperRadius) :
    ∃ g u : Fin 16 → ℝ, ∃ phase : ℝ, Ordered P.point g u phase := by
  let g (i : Fin 16) := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) (C.next (P.order i))
  let u (i : Fin 16) := ∑ j ∈ prefixSet i,g j
  let t := C.turns (P.order 0).succ
  have hsucc (i : Fin 16) : P.order (nextOwner i)=C.next (P.order i) :=
    C.owner_injective ((P.before (nextOwner i)).symm.trans (P.after i))
  have hs : ∑ i, g i = 1 := by
    let step := Equiv.ofBijective C.next
      ⟨C.next_injective, Finite.surjective_of_injective C.next_injective⟩
    change (∑ i, (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) ((P.order.trans step) i)) = 1
    exact ((P.order.trans step).sum_comp (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C)).trans (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_sum C)
  have hu (i : Fin 16) : boundaryPoint (t+u i)=C.switch (P.order i) := by
    induction i using Fin.induction with
    | zero =>
      have h0 : u 0=0 := by simp [u,prefixSet]
      rw [h0,add_zero]; rfl
    | succ i ih =>
      have hnext : nextOwner i.castSucc = i.succ := by
        apply Fin.ext
        change (i.val+1)%16=i.val+1
        exact Nat.mod_eq_of_lt (by omega)
      let j := P.order i.castSucc
      have hh : boundaryPoint (t+u i.castSucc)=boundaryPoint (C.turns (C.next j).castSucc) :=
        ih.trans (C.switch_eq_next_start j)
      have step := point_add hh (g i.castSucc)
      have hk : C.turns (C.next j).castSucc+g i.castSucc = C.turns (C.next j).succ := by
        change _+(C.turns (C.next j).succ-C.turns (C.next j).castSucc)=_
        ring
      rw [hk] at step
      change boundaryPoint (t+∑ j ∈ prefixSet i.succ,g j)=_
      rw [prefix_next,← add_assoc,← hnext,hsucc]
      exact step
  refine ⟨g,u,t,fun i => ((Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_pos C) _).le,?_,hs,fun _ => rfl,fun i => (hu i).symm⟩
  intro i
  exact ((Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) hn (by norm_num [upperRadius,upperRadiusQ]) hn.covering _).2.trans
    physical_cap

end
end DiskCovering.N28.Lower.Minimality.Flat27
