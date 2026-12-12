module

public import DiskCovering.N30.Lower.B15.PositiveCells.ShellWord
public import DiskCovering.N30.Lower.Classification.EighteenFan.OuterLedger

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Planar.B18Actual.RunGeometry
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification Classification.ShortSeparator Classification.ShortCaps Classification.BoundaryFacePrices
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink B15.PositiveCells.ShellFan
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=interiorSites M.diagram.center)

def cost (i : Fin P.size) (j : ℕ) := if h : j<width M P full i then jump M P full i ⟨j,h⟩ else 0
def offset (i : Fin P.size) (k : ℕ) := ∑ j∈Finset.range k,cost M P full i j
def steps (i : Fin P.size) := offset M P full i (width M P full i)
def first (i : Fin P.size) := B15.PositiveCells.ShellFan.index M P (previous P i)

theorem sum_steps (i : Fin P.size) : steps M P full i=∑ j,jump M P full i j:=by
  unfold steps offset
  rw [←Fin.sum_univ_eq_sum_range (cost M P full i) (width M P full i)]
  exact Finset.sum_congr rfl (fun j _=>dite_eq_left j.isLt)

theorem next_offset (i : Fin P.size) (j : Fin (width M P full i)) :
    offset M P full i (j.val+1)=offset M P full i j.val+jump M P full i j:=by
  rw [offset,Finset.sum_range_succ]
  exact congrArg (fun e : ℕ=>offset M P full i j.val+e) (dite_eq_left j.isLt : cost M P full i j.val=jump M P full i j)

theorem serial_edge (i : Fin P.size) (k : Fin ((star M P full i).length-2)) :
    VoronoiAdjacent M.diagram.center (P.vertex i) (O M.diagram (site M P full i k)):=by
  let D:=M.diagram
  let T:=star M P full i
  have lim : k.val<T.length-2:=k.isLt
  let j : Fin (T.length-1):=⟨k.val+1,by omega⟩
  have e : O D (site M P full i k)=T.vertex ⟨j.val,by omega⟩:=serial_eq M P full i k
  rw [e]
  exact original_pair D (T.vertex_ne _).symm
    (show P.vertex i∈(T.face j).val by rw [T.face_vertices];simp)
    (show T.vertex ⟨j.val,by omega⟩∈(T.face j).val by rw [T.face_vertices];simp)

theorem serial_at_of_span (span : MixedSpan M.diagram) (i : Fin P.size) (k : ℕ) (fit : k≤width M P full i) :
    site M P full i ⟨k,by have :=length_three M P full i;unfold width at fit;omega⟩=
      path M.diagram (first M P i) (offset M P full i k) := by
  induction k with
  | zero => simpa only [offset,Finset.range_zero,Finset.sum_empty,path,Function.iterate_zero_apply,first] using first_serial M P full i
  | succ k ih =>
    let j : Fin (width M P full i):=⟨k,by omega⟩
    have prev:=ih (by omega)
    have ad:=next_offset M P full i j
    change offset M P full i (k+1)=offset M P full i k+_ at ad
    rw [ad,←B15.PositiveCells.ShellFan.path_add M]
    change right M P full i j=path M.diagram _ _
    rw [←prev]
    rcases jump_shape_of_span M P full span i j with ⟨one,yes,_⟩|⟨two,yes,_⟩
    · rw [one,path_step M.diagram _ 0];exact yes
    · rw [two,path_step M.diagram _ 1,path_step M.diagram _ 0];exact yes

theorem serial_at (few : ears M.diagram≤1) (i : Fin P.size) (k : ℕ) (fit : k≤width M P full i) :
    site M P full i ⟨k,by have :=length_three M P full i;unfold width at fit;omega⟩=
      path M.diagram (first M P i) (offset M P full i k) :=
  serial_at_of_span M P full (mixed_span M P full few) i k fit

/-- Both endpoints of every prefix meet the same physical shell site. Once the
previous prefix has at most four steps the next one has at most six, so the
short-cap estimate applies to that exact clockwise prefix. -/
theorem prefix_cap_of_span (hb : 16≤M.diagram.B ∧ M.diagram.B≤18) (hn : M.diagram.m≤30)
    (span : MixedSpan M.diagram) (i : Fin P.size) (k : ℕ) (fit : k≤width M P full i) :
    offset M P full i k≤4 ∧ (M.diagram.B=16 → offset M P full i k≤3) ∧
      (M.diagram.B=17 → M.diagram.m≤29 → offset M P full i k≤3) := by
  let D:=M.diagram
  induction k with
  | zero => simp [offset]
  | succ k ih =>
    let j : Fin (width M P full i):=⟨k,by omega⟩
    have prev:=(ih (by omega)).1
    have ad:=next_offset M P full i j
    change offset M P full i (k+1)=offset M P full i k+jump M P full i j at ad
    have step : jump M P full i j≤2:=by unfold jump;split <;> decide
    let d:=offset M P full i (k+1)
    have short : d≤6:=by dsimp only [d];omega
    have edge0:=serial_edge M P full i ⟨0,by have :=length_three M P full i;omega⟩
    change VoronoiAdjacent D.center (P.vertex i) (O D (serial M P full i ⟨0,_⟩)) at edge0
    rw [first_serial] at edge0
    have edge1:=serial_edge M P full i ⟨k+1,by have :=length_three M P full i;unfold width at fit;omega⟩
    rw [serial_at_of_span M P full span i (k+1) fit] at edge1
    let B : Bridge D (first M P i) (path D (first M P i) d):=
      ⟨P.vertex i,by change P.vertex i∈interiorSites D.center;rw [←full];exact (Finset.mem_inter.mp (P.vertex_mem i)).1,edge0.symm,edge1⟩
    have hb1 : 16≤D.B:=hb.1
    exact actual_span_bounds D (l:=D.B-d) (by omega) (by omega) hb hn B
      (D.rho_lt.trans radius_lt_upperRadius)

theorem prefix_cap (hb : 16≤M.diagram.B ∧ M.diagram.B≤18) (hn : M.diagram.m≤30)
    (few : ears M.diagram≤1) (i : Fin P.size) (k : ℕ) (fit : k≤width M P full i) :
    offset M P full i k≤4 ∧ (M.diagram.B=16 → offset M P full i k≤3) ∧
      (M.diagram.B=17 → M.diagram.m≤29 → offset M P full i k≤3) :=
  prefix_cap_of_span M P full hb hn (mixed_span M P full few) i k fit

def marked := Finset.univ.filter (fun a : Port M P full=>jump M P full a.1 a.2=2)

theorem ear_count_of_span (span : MixedSpan M.diagram) : (marked M P full).card=ears M.diagram := by
  let D:=M.diagram
  let A:=Port M P full
  let Z:=marked M P full
  have identity (a : A) : jump M P full a.1 a.2=1+(if a∈Z then 1 else 0):=by
    rcases jump_shape_of_span M P full span a.1 a.2 with ⟨one,_,_⟩|⟨two,_,_⟩ <;> simp [Z,marked, *]
  have eq : (∑ a : A,jump M P full a.1 a.2)=Fintype.card A+Z.card:=by
    simp_rw [identity]
    simp [Finset.sum_add_distrib,Finset.sum_ite_mem]
  have total:= (runs_of_span M P full span).total
  have flat : (∑ a : A,jump M P full a.1 a.2)=D.B:=(Fintype.sum_sigma _).trans total
  have size : Fintype.card A=(layer D (Q D) 1).card:=(Fintype.card_congr (entries M P full)).trans (Fintype.card_coe _)
  have all:=count M P full
  have dis : Disjoint (layer D (Q D) 0) (layer D (Q D) 1):=by
    apply Finset.disjoint_left.mpr;intro f a b
    have A':=(Finset.mem_filter.mp a).2;have B':=(Finset.mem_filter.mp b).2;omega
  change (family D).card=D.B at all
  rw [family,Finset.card_union_of_disjoint dis] at all
  change Z.card=(layer D (Q D) 0).card
  omega

theorem ear_count (few : ears M.diagram≤1) : (marked M P full).card=ears M.diagram :=
  ear_count_of_span M P full (mixed_span M P full few)

def walked (k : ℕ) := ∑ j∈Finset.range k,steps M P full (shellAt M P j)
def origin := first M P (shellAt M P 0)

theorem base_at_of_span (span : MixedSpan M.diagram) (k : ℕ) :
    first M P (shellAt M P k)=path M.diagram (origin M P) (walked M P full k) := by
  induction k with
  | zero => simp [walked,origin,path]
  | succ k ih =>
    let i:=shellAt M P k
    have run:=serial_at_of_span M P full span i (width M P full i) le_rfl
    change serial M P full i ⟨width M P full i,_⟩=path M.diagram (first M P i) (steps M P full i) at run
    rw [last_serial] at run
    have same : first M P (shellAt M P (k+1))=B15.PositiveCells.ShellFan.index M P i:=by
      rw [first,shell_step];exact congrArg (B15.PositiveCells.ShellFan.index M P) ((finRotate P.size).symm_apply_apply i)
    rw [same,run,show walked M P full (k+1)=walked M P full k+steps M P full i from by simp only [walked,Finset.sum_range_succ]; rfl]
    rw [←B15.PositiveCells.ShellFan.path_add M,←ih]

theorem base_at (few : ears M.diagram≤1) (k : ℕ) :
    first M P (shellAt M P k)=path M.diagram (origin M P) (walked M P full k) :=
  base_at_of_span M P full (mixed_span M P full few) k

end
end DiskCovering.N30.Lower.B18.Planar.B18Actual.RunGeometry
