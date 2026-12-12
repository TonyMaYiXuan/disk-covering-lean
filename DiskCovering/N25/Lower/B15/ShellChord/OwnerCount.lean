module

public import DiskCovering.N25.Lower.Classification.B14LowShell
public import DiskCovering.N25.Lower.B15.K9.Exterior.SupportOrder.Lift

@[expose] public section

/-! The aggregate owner price was proved on any original eight-edge shell.
Here fifteen responsibility arcs force at least seven distinct original
supporters. A zero increment can therefore occur only once. -/

namespace DiskCovering.N25.Lower.B15.ShellChord

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry Classification.CapacityGeometry
open K9.Exterior.SupportOrder.NineExterior
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock) (hs : D.size=8)

abbrev support := Classification.B14LowShell.supporter C D hs

theorem seven (hB : C.boundary.count=15) : 7≤(supports (support C D hs)).card := by
  have hp := Classification.B14LowShell.grouped_price C D hs
  have ha := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower C.boundary (supports (support C D hs)) (A:=(768676/10000000:ℝ))) (fun i _=>by
    have hy := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C.boundary) C.normalizedCover (radius_lt_half C) (cover_upper C) i
    have hmax := Residual.CentralSevenCapacity.maxArc_le
    norm_num [Residual.CapacityWheel.arcCap, Classification.AngularCaps.cap] at hmax ⊢
    exact hy.2.trans hmax)
  have hcount : (C.boundary.count:ℝ)=15 := by exact_mod_cast hB
  rw [hcount] at ha
  by_contra! low
  have n : ((supports (support C D hs)).card:ℝ)≤6 := by exact_mod_cast (show (supports (support C D hs)).card≤6 by omega)
  linarith only [hp,ha,n]

theorem fiber (a : Fin C.boundary.count) (ha : a∈supports (support C D hs)) :
    (∃i,DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups.fiber (support C D hs) a={i}) ∨
    ∃i,DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups.fiber (support C D hs) a={i,next i} :=
  Classification.B14LowShell.actual_support_shapes C D hs ha

theorem partition (hB : C.boundary.count=15) :
    natPartition (support C D hs)=singlePartition ∨
      ∃i : Fin 8,natPartition (support C D hs)=doublePartition i.val ∧
        support C D hs (next i)=support C D hs i := by
  have quota := Classification.B14LowShell.actual_support_quota C D hs
  have bounds := counts (support C D hs) quota
  have hc := seven C D hs hB
  exact partition_shape _ quota (by omega)

private theorem step2 : ∀i : Fin 8,next (next i)≠i := by decide +kernel

theorem equal_next_unique {α : Type*} [DecidableEq α] (s : Fin 8→α) (hc : 7≤(supports s).card)
    (i j : Fin 8) (ei : s (next i)=s i) (ej : s (next j)=s j) : i=j := by
  by_contra distinct
  let rest := (Finset.univ.erase i).erase j
  have pick (k : Fin 8) (ki : k≠i) (kj : k≠j) : k∈rest := by simp [rest,ki,kj]
  have memI : s i∈rest.image s := by
    by_cases h : next i=j
    · have n : next j≠i := by rw [←h]; exact step2 i
      exact Finset.mem_image.mpr ⟨next j,pick _ n (next_ne j).symm,ej.trans (h ▸ ei)⟩
    · exact Finset.mem_image.mpr ⟨next i,pick _ (next_ne i).symm h,ei⟩
  have memJ : s j∈rest.image s := by
    by_cases h : next j=i
    · rw [←ej,h]; exact memI
    · exact Finset.mem_image.mpr ⟨next j,pick _ h (next_ne j).symm,ej⟩
  have sub : supports s ⊆ rest.image s := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
    by_cases hi : k=i
    · simpa only [hi] using memI
    by_cases hj : k=j
    · simpa only [hj] using memJ
    exact Finset.mem_image.mpr ⟨k,pick k hi hj,rfl⟩
  have card := (Finset.card_le_card sub).trans (show (rest.image s).card≤rest.card from Finset.card_image_le)
  have restLen : rest.card=6 := by
    have hj : j∈(Finset.univ : Finset (Fin 8)).erase i := by simp [Ne.symm distinct]
    rw [show rest=((Finset.univ : Finset (Fin 8)).erase i).erase j from rfl,
      Finset.card_erase_of_mem hj,Finset.card_erase_of_mem (Finset.mem_univ i)]
    decide
  omega

theorem zero_increment_iff [NeZero D.size] (L : K9.Exterior.SupportOrder.NineExterior.Lift.CyclicLift (C.centralSupporter D)) (i : Fin D.size) :
    L.increment i=0 ↔ C.centralSupporter D (finRotate D.size i)=C.centralSupporter D i := by
  rw [L.increment_eq_position (K9.Exterior.SupportOrder.NineExterior.Lift.nonconstant C D)]
  cases h : L.reverse <;> simp only [Bool.false_eq_true,ite_false,ite_true,K9.Exterior.SupportOrder.NineExterior.Lift.position_zero_iff]
  exact eq_comm

include hs in
theorem zero_unique [NeZero D.size] (hB : C.boundary.count=15) (L : K9.Exterior.SupportOrder.NineExterior.Lift.CyclicLift (C.centralSupporter D))
    (i j : Fin D.size) (hi : L.increment i=0) (hj : L.increment j=0) : i=j := by
  let e := finCongr hs
  have step (v : Fin D.size) : next (e v)=e (finRotate D.size v) := by
    apply Fin.ext
    change ((e v).val + 1) % 8 = (e (finRotate D.size v)).val
    simp only [e, finCongr, Equiv.coe_fn_mk, Fin.val_cast, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, hs]
  have equalAt (v : Fin D.size) (hz : L.increment v=0) : support C D hs (next (e v))=support C D hs (e v) := by
    rw [step]
    exact (zero_increment_iff C D L v).mp hz
  exact e.injective (equal_next_unique (support C D hs) (seven C D hs hB) (e i) (e j)
    (equalAt i hi) (equalAt j hj))

include hs in
theorem zero_count [NeZero D.size] (hB : C.boundary.count=15) (L : K9.Exterior.SupportOrder.NineExterior.Lift.CyclicLift (C.centralSupporter D)) :
    (Finset.univ.filter (fun i=>L.increment i=0)).card≤1 :=
  Finset.card_le_one.mpr fun i hi j hj=>zero_unique C D hs hB L i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

end
end DiskCovering.N25.Lower.B15.ShellChord
