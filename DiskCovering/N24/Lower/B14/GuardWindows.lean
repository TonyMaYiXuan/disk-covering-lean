module

public import DiskCovering.N24.Lower.B14.GuardWalkData
public import DiskCovering.N24.Lower.B14.AnnularWindows
public import DiskCovering.N24.Lower.B16.PathExclusion
public import DiskCovering.Geometry.Basic.CoverStability

@[expose] public section

namespace DiskCovering.N24.Lower.B14.GuardWindows
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N24.Lower.B14.AnnularWindows DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.N24.Lower.Exact.Kernels DiskCovering.N24.Lower.Exact.Kernels.SignedBudget DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators

def rods (r : DiskCovering.N24.Lower.B14.StressPacket.Row) : List (Fin 80 × Fin 80) :=
  r.groups.flatMap fun g => g.prices.map fun p => (g.witness,p.1)

def verified (r : DiskCovering.N24.Lower.B14.StressPacket.Row) (j : Fin 14) : Bool :=
  (candidates r.sourceIndex).any fun p =>
    decide (p.1=j ∧ p.2.length=6) &&
      B16.PathExclusion.walkCheck (rods r) (anchorPin j) p.2 (anchorPin (position j 4))

def tightened (k : ℕ) : ℚ := 1 - ((10-k : ℕ) : ℚ)*cap - DiskCovering.N24.Lower.Exact.Kernels.RodWindows.turnCap 6

def accepts (r : DiskCovering.N24.Lower.B14.StressPacket.Row) (t : B16.StressPacket.Axis) : Bool :=
  DiskCovering.N24.Lower.B14.AnnularWindows.accepts t ||
    (List.finRange 14).any fun i => (List.range 8).any fun k =>
      (decide (t.span.left=anchorPin i ∧ t.span.right=anchorPin (position i k) ∧
        t.bounds.lo≤tightened k ∧ upper k≤t.bounds.hi)) &&
        (List.range 11).any fun a => decide (k≤a) && verified r (position i a)

noncomputable section

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}

private theorem along (i : Fin 14) (a b : ℕ) : position (position i a) b=position i (a+b) := by
  apply Fin.ext
  simp [position,Nat.mod_add_mod,Nat.add_assoc]

private theorem physical (P : Placement D C) (L : Labels D C P.O P.S) (r : DiskCovering.N24.Lower.B14.StressPacket.Row)
    (hr : D.rho≤comparisonRadius) (orig : ∀ g∈r.groups,DiskCovering.N24.Lower.B16.PinsOnCover D (DiskCovering.N24.Lower.B14.NamedPins.coords P L r) g)
    (e : Fin 80 × Fin 80) (he : e∈rods r) :
    length (vsub (view P.rev (DiskCovering.N24.Lower.B14.NamedPins.coords P L r e.1))
      (view P.rev (DiskCovering.N24.Lower.B14.NamedPins.coords P L r e.2))) ≤ (comparisonQ:ℝ) := by
  obtain ⟨g,hg,mem⟩ := List.mem_flatMap.mp he
  obtain ⟨⟨j,p⟩,hp,rfl⟩ := List.mem_map.mp mem
  obtain ⟨t,lim,rod⟩ := DiskCovering.N24.Lower.B16.pins_have_one_radius D _ g (orig g hg)
  apply le_trans _ hr
  apply length_le_of_sq_le D.radius_nonneg
  change sqDist (view P.rev (DiskCovering.N24.Lower.B14.NamedPins.coords P L r g.witness))
    (view P.rev (DiskCovering.N24.Lower.B14.NamedPins.coords P L r j)) ≤ D.rho^2
  rw [view_dist]
  exact (rod j p hp).le.trans lim

private theorem short_four (P : Placement D C) (L : Labels D C P.O P.S) (r : DiskCovering.N24.Lower.B14.StressPacket.Row)
    (hr : D.rho≤comparisonRadius) (orig : ∀ g∈r.groups,DiskCovering.N24.Lower.B16.PinsOnCover D (DiskCovering.N24.Lower.B14.NamedPins.coords P L r) g)
    (i : Fin 14) (a : ℕ) (ok : verified r (position i a)=true) :
    arcSum P i (a+4)-arcSum P i a ≤ (DiskCovering.N24.Lower.Exact.Kernels.RodWindows.turnCap 6 : ℝ) := by
  let z := fun j => view P.rev (DiskCovering.N24.Lower.B14.NamedPins.coords P L r j)
  obtain ⟨p,_,fine⟩ := List.any_eq_true.mp ok
  obtain ⟨sz,hw⟩ := Bool.and_eq_true_iff.mp fine
  have len := (of_decide_eq_true sz).2
  have hw' := B16.PathExclusion.walk_sound z (physical P L r hr orig) _ _ p.2 hw
  have hd := DiskCovering.N24.Lower.Exact.Kernels.RodWindows.chain_length z (comparisonQ:ℝ) _ _ p.2 hw'
  obtain ⟨u,_,lift⟩ := lift_from P i
  change length (vsub (view P.rev (DiskCovering.N24.Lower.B14.NamedPins.coords P L r (anchorPin (position i a))))
    (view P.rev (DiskCovering.N24.Lower.B14.NamedPins.coords P L r (anchorPin (position (position i a) 4))))) ≤ _ at hd
  rw [along, DiskCovering.N24.Lower.B14.NamedPins.anchor_coords, DiskCovering.N24.Lower.B14.NamedPins.anchor_coords, lift, lift, len, length_vsub_swap] at hd
  have total := add_prefix P i a 4
  have nonneg : 0 ≤ ∑ j ∈ Finset.range 4, gap P i (a+j) :=
    Finset.sum_nonneg fun j _ => ((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le
  have limit := tail_bound P hr i a 4
  norm_num [cap] at limit
  have loose : (4:ℝ)*(cap:ℝ)<1-(DiskCovering.N24.Lower.Exact.Kernels.RodWindows.turnCap 6:ℝ) := by
    norm_num [cap,DiskCovering.N24.Lower.Exact.Kernels.RodWindows.turnCap,DiskCovering.N24.Lower.Exact.Kernels.RodWindows.pathCap,DiskCovering.N24.Lower.Exact.Kernels.RodWindows.unit]
  have small : (4:ℝ)*(cap:ℝ) ≤ 1 := by norm_num [cap]
  norm_num [cap] at loose small
  have ho : (u+arcSum P i (a+4))-(u+arcSum P i a) ∈ Set.Icc (0:ℝ) 1 := by
    constructor <;> linarith only [total,nonneg,limit,small]
  rcases DiskCovering.N24.Lower.Exact.Kernels.RodWindows.chord_alternative (k:=(6:Fin 9)) (by decide) ho hd with left|right
  · linarith only [left]
  · linarith only [total,limit,loose,right]

private theorem lower_from_walk (P : Placement D C) (hr : D.rho≤comparisonRadius)
    (i : Fin 14) (k a : ℕ) (ka : k≤a) (bound : a≤10)
    (four : arcSum P i (a+4)-arcSum P i a ≤ (DiskCovering.N24.Lower.Exact.Kernels.RodWindows.turnCap 6 : ℝ)) :
    (tightened k : ℝ) ≤ arcSum P i k := by
  have x : k+(a-k)=a := by omega
  have y : (a+4)+(14-(a+4))=14 := by omega
  have count : (a-k)+(14-(a+4))=10-k := by omega
  have c : (((a-k):ℕ):ℝ) + (((14-(a+4)):ℕ):ℝ) = (((10-k):ℕ):ℝ) := by exact_mod_cast count
  have first := add_prefix P i k (a-k)
  have last := add_prefix P i (a+4) (14-(a+4))
  rw [x] at first
  rw [y,full] at last
  have before := tail_bound P hr i k (a-k)
  have after := tail_bound P hr i (a+4) (14-(a+4))
  have combined := add_le_add before after
  rw [← add_mul, c] at combined
  have castTightened : (tightened k : ℝ) =
      1 - ((10-k : ℕ) : ℝ)*(cap:ℝ) - (DiskCovering.N24.Lower.Exact.Kernels.RodWindows.turnCap 6 : ℝ) := by
    simp only [tightened, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast]
  rw [castTightened]
  linarith only [first,last,combined,four]

theorem sound (P : Placement D C) (L : Labels D C P.O P.S) (r : DiskCovering.N24.Lower.B14.StressPacket.Row)
    (hr : D.rho≤comparisonRadius) (orig : ∀ g∈r.groups,DiskCovering.N24.Lower.B16.PinsOnCover D (DiskCovering.N24.Lower.B14.NamedPins.coords P L r) g)
    (t : B16.StressPacket.Axis) (ok : t.check=true) (hs : accepts r t=true) :
    (t.span.lower:ℝ) ≤ projection (fun j => view P.rev (DiskCovering.N24.Lower.B14.NamedPins.coords P L r j)) t.span := by
  rcases Bool.or_eq_true_iff.mp hs with simple | narrow
  · exact DiskCovering.N24.Lower.B14.AnnularWindows.sound P L r hr t ok simple
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp narrow
  obtain ⟨k,hk,fine⟩ := List.any_eq_true.mp hi
  obtain ⟨ends,offsets⟩ := Bool.and_eq_true_iff.mp fine
  obtain ⟨left,right,low,high⟩ := of_decide_eq_true ends
  obtain ⟨a,ha,accept⟩ := List.any_eq_true.mp offsets
  obtain ⟨ka,path⟩ := Bool.and_eq_true_iff.mp accept
  have four := short_four P L r hr orig i a path
  have lb := lower_from_walk P hr i k a (of_decide_eq_true ka) (by have := List.mem_range.mp ha; omega) four
  have ub := (prefix_bounds P hr i k (by have := List.mem_range.mp hk; omega)).2
  obtain ⟨u,first,lifts⟩ := lift_from P i
  apply axis_sound t ok (u:=u) (v:=u+arcSum P i k)
  · rw [left,DiskCovering.N24.Lower.B14.NamedPins.anchor_coords]; exact first
  · rw [right,DiskCovering.N24.Lower.B14.NamedPins.anchor_coords]; exact lifts k
  · simp only [add_sub_cancel_left]
    exact ⟨le_trans (by exact_mod_cast low) lb,le_trans ub (by exact_mod_cast high)⟩

end
end DiskCovering.N24.Lower.B14.GuardWindows
