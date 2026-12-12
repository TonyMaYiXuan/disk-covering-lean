module

public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles
public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveWindow

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveGroup

open DiskCovering.N30.Lower.B17.OneDeep OneDeep.Eleven DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical

structure Class where
  nn : ℕ
  ee : ℕ
  mixed : ℕ
  deriving DecidableEq, Repr

def Class.n (C : Class) := 2*C.nn+C.mixed
def Class.e (C : Class) := 2*C.ee+C.mixed
def Class.width (C : Class) := C.nn+C.ee+C.mixed
def Class.chi (C : Class) := min (if C.width≤1 then 1 else 2) C.n
def Class.theta (C : Class) := DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.theta C.nn C.ee C.mixed
def Class.eta (C : Class) := DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.eta C.nn C.ee C.mixed
def Class.price (C : Class) : ℚ := 377/2000*C.nn+19/100*C.ee+37/200*C.mixed+2203/10000

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (z : Fin M.diagram.m) (o : Fin M.diagram.B)

def physical : Class := ⟨DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .neighbors,
  DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .exterior,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .mixed⟩

theorem width_eq : (physical M P z o).width=(B16.OneDeep.edges M.diagram P o).card :=
  OneDeep.EdgeGroups.group_count M.diagram P z o

theorem window_mult : (physical M P z o).chi=OneDeep.GroupWindow.limit M.diagram P z o := by
  unfold Class.chi OneDeep.GroupWindow.limit
  rw [width_eq]
  rfl

theorem source_ends : (∑i,spoke M P z o i)=((physical M P z o).n:ℝ) := by
  rw [total_spokes]
  simp [Class.n,physical]

theorem exterior_ends : (∑i,(leg M P o i-spoke M P z o i))=((physical M P z o).e:ℝ) := by
  rw [Finset.sum_sub_distrib,total_legs,source_ends,←width_eq M P z o]
  simp only [Class.e,Class.n,Class.width,physical,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem spoke_if (i : Fin P.size) : spoke M P z o i =
    if P.vertex i∈neighbors M.diagram.center z then leg M P o i else 0 := by
  by_cases h : P.vertex i∈neighbors M.diagram.center z <;> simp [spoke,leg,OneDeep.GroupWindow.share,h]

theorem present (i : Fin P.size) (pos : 0<leg M P o i) :
    (P.vertex i∈neighbors M.diagram.center z → 0<(physical M P z o).n) ∧
    (P.vertex i∉neighbors M.diagram.center z → 0<(physical M P z o).e) := by
  constructor
  · intro hit
    have one:=Finset.single_le_sum (s:=Finset.univ) (f:=spoke M P z o)
      (fun j _=>show 0≤spoke M P z o j from Nat.cast_nonneg _) (Finset.mem_univ i)
    rw [source_ends,spoke_if,ite_eq_left hit] at one
    exact_mod_cast pos.trans_le one
  · intro miss
    have non (j : Fin P.size) : 0≤leg M P o j-spoke M P z o j := by
      rw [spoke_if]
      split
      · exact sub_nonneg.mpr le_rfl
      · simpa only [sub_zero] using (show 0≤leg M P o j from Nat.cast_nonneg _)
    have one:=Finset.single_le_sum (s:=Finset.univ) (fun j _=>non j) (Finset.mem_univ i)
    rw [exterior_ends,spoke_if,ite_eq_right miss,sub_zero] at one
    exact_mod_cast pos.trans_le one

theorem owner_range_if (single : deepSites M.diagram.center={z}) :
    ownerRadius M o ∈ Set.Icc (((OneDeep.Eleven.Scalar.Q-1:ℚ):ℝ)) ↑(if 0<(physical M P z o).n then
      min OneDeep.Eleven.Scalar.Q (4+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.E) else OneDeep.Eleven.Scalar.Q) := by
  have ob:=owner_range M o
  refine ⟨ob.1,?_⟩
  split
  next active =>
    rw [Rat.cast_min]
    refine le_min ob.2 ?_
    by_contra! outside
    have zero (j : Fin P.size) : spoke M P z o j=0 := by
      rw [spoke_if]
      by_cases hit : P.vertex j∈neighbors M.diagram.center z
      · rw [ite_eq_left hit]
        by_contra nz
        have pos:=lt_of_le_of_ne (show 0≤leg M P o j from Nat.cast_nonneg _) (Ne.symm nz)
        have rod:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.radius_rod M P o j pos
        have foot:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveProfiles.radius_near M P single j hit
        push_cast at outside foot
        linarith only [outside,rod,foot]
      · exact ite_eq_right hit
    have total:=source_ends M P z o
    simp only [zero,Finset.sum_const_zero] at total
    have hn : (0:ℝ)<((physical M P z o).n:ℝ) := by exact_mod_cast active
    linarith only [hn,total]
  next => exact ob.2

theorem price_eq : ((physical M P z o).price:ℝ)=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.price M P z o := by
  simp [physical,Class.price,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.price,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count]

end
end DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveGroup
