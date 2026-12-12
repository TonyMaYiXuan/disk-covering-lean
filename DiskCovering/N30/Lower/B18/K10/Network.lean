module

public import DiskCovering.N30.Lower.B18.K10.Chart
public import DiskCovering.N30.Lower.B18.K9.Shell.Table

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenNetwork
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B15.PositiveCells.ShellFan
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hb : M.diagram.B=18) (two : (deepSites M.diagram.center).card=2) (order : Equiv.Perm (Fin 2))

def pinOrder : Fin 18 ≃ Fin M.diagram.B :=
  (Equiv.addLeft ((Planar.B18Actual.RunGeometry.origin M P).cast hb)).trans (finCongr hb.symm)

def siteAt (i : Fin 30) : Fin M.diagram.m :=
  if lo : i.val<18 then O D (pinOrder M P hb ⟨i.val,lo⟩) else
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenCore.named M P two order (i.val-18)

private theorem inside (j : Nat) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCore.named M P two order j∈interiorSites M.diagram.center := by
  by_cases shell : j<10
  · rw [DiskCovering.N30.Lower.B18.K10.B18Actual.TenCore.named_shell M P two order shell]
    exact originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem _)).1
  · rw [DiskCovering.N30.Lower.B18.K10.B18Actual.TenCore.named_deep M P two order (by omega)]
    exact (Finset.mem_sdiff.mp (show DiskCovering.N30.Lower.B18.K10.B18Actual.TenCore.orderedDeep M two order (j-10)∈deepSites M.diagram.center from
      Finset.orderEmbOfFin_mem _ _ _)).1

def sites (hm : M.diagram.m=30) (ten : P.size=10) : Fin 30 ≃ Fin M.diagram.m :=
  Equiv.ofBijective (siteAt M P hb two order) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro i j eq
    have out (a : Fin 18) (b : Nat) : O D (pinOrder M P hb a)≠DiskCovering.N30.Lower.B18.K10.B18Actual.TenCore.named M P two order b :=
      fun e=>(mem_interiorSites.mp (inside M P two order b)) (e ▸ M.diagram.boundary.owner_boundary _)
    by_cases si : i.val<18 <;> by_cases sj : j.val<18
    · simp only [siteAt,dite_eq_left si,dite_eq_left sj] at eq
      exact Fin.ext (Fin.mk.inj ((pinOrder M P hb).injective (M.diagram.boundary.owner_injective eq)))
    · simp only [siteAt,dite_eq_left si,dite_eq_right sj] at eq
      exact (out _ _ eq).elim
    · simp only [siteAt,dite_eq_right si,dite_eq_left sj] at eq
      exact (out _ _ eq.symm).elim
    · simp only [siteAt,dite_eq_right si,dite_eq_right sj] at eq
      have il := i.isLt
      have jl := j.isLt
      have same := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCore.named_injective M P two order ten
        (Finset.mem_range.mpr (show i.val-18<12 by omega))
        (Finset.mem_range.mpr (show j.val-18<12 by omega)) eq
      exact Fin.ext (by omega),by simp [hm]⟩)

variable {n : ℕ} {V : RadialStrictVoronoiCover n radius}

def rawRow (C : Fin 30 ≃ Fin V.m) (f : V.Face) :=
  (f.val.image (fun z=>18+(C.symm z).val)).sort (·≤·)

def rows (C : Fin 30 ≃ Fin V.m) (J : Fin 40 ≃ V.Face) :=
  List.ofFn (fun i=>rawRow C (J i))

theorem on_row (C : Fin 30 ≃ Fin V.m) (J : Fin 40 ≃ V.Face) (i : Fin 40) :
    ((rows C J)[i.val]?).getD []=rawRow C (J i) := by
  unfold rows
  rw [List.getElem?_ofFn]
  simp [i.isLt]

theorem row_mem (C : Fin 30 ≃ Fin V.m) (f : V.Face) (v : ℕ) :
    v∈rawRow C f ↔ ∃j∈f.val,v=18+(C.symm j).val := by
  simp only [rawRow,Finset.mem_sort,Finset.mem_image]
  constructor
  · rintro ⟨j,hj,e⟩; exact ⟨j,hj,e.symm⟩
  · rintro ⟨j,hj,e⟩; exact ⟨j,hj,e.symm⟩

/-- Selecting any ordering of all true faces gives the complete 18-pin, 30-site,
40-joint table in physical centre numbers. The ordering can be the one reconstructed
from the priced finite chart, in either deep-site ordering. -/
def physical_table (hm : M.diagram.m=30) (ten : P.size=10) (J : Fin 40 ≃ M.diagram.Face) :
    K9.Shell.B18Actual.NineSource.Table D hb (rows (sites M P hb two order hm ten) J) := by
  let C := sites M P hb two order hm ten
  refine {start := (Planar.B18Actual.RunGeometry.origin M P).cast hb
          site := fun v=> C (Fin.ofNat 30 (v-18))
          owners := ?_,count := by simp [rows],range := ?_,actual := ?_}
  · intro j
    have b : j.val<30 := by omega
    have target : Fin.ofNat 30 (18+j.val-18)=⟨j.val,b⟩ := by
      apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt b]
    rw [target]
    change siteAt M P hb two order ⟨j.val,b⟩=_
    simp [siteAt,j.isLt,pinOrder,O]
  · intro i v hv
    rw [on_row] at hv
    obtain ⟨s,_,rfl⟩ := (row_mem C (J i) v).mp hv
    have lim:=(C.symm s).isLt
    omega
  · intro i
    refine ⟨J i,?_⟩
    intro v hv
    rw [on_row] at hv
    obtain ⟨s,mem,rfl⟩ := (row_mem C (J i) v).mp hv
    have restore : Fin.ofNat 30 (18+(C.symm s).val-18)=C.symm s := by
      apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt (C.symm s).isLt]
    simpa [restore] using mem

/-- This ordering uses each of the original central, rim, ordinary and marked rows
once; it is available for either of the two orders of the actual deep sites. -/
def joints (hm : M.diagram.m=30) (ten : P.size=10) (whole : originalBlock M.root=Q D) : Fin 40 ≃ M.diagram.Face := by
  let e := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.faceNumbering M P whole two order ten hm hb
  have count := (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.physical_counts M P whole hm hb).2.2.2.1
  have slots : Fintype.card (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.FaceSlots M P whole)=40 := (Fintype.card_congr e).trans count
  exact (Fintype.equivFinOfCardEq slots).symm.trans e

def original (hm : M.diagram.m=30) (ten : P.size=10) (whole : originalBlock M.root=Q D) :
    K9.Shell.B18Actual.NineSource.Table D hb (rows (sites M P hb two order hm ten) (joints M P hb two order hm ten whole)) :=
  physical_table M P hb two order hm ten (joints M P hb two order hm ten whole)

theorem original_rod (hm : M.diagram.m=30) (ten : P.size=10) (whole : originalBlock M.root=Q D)
    (e : Nat × Nat) (present : e∈K9.Shell.B18Actual.NineSource.wireRows
      (rows (sites M P hb two order hm ten) (joints M P hb two order hm ten whole))) :
    let E := original M P hb two order hm ten whole
    sqDist (E.point e.1) (E.point e.2)≤M.diagram.rho^2 :=
  (original M P hb two order hm ten whole).wire_bound e present

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenNetwork
