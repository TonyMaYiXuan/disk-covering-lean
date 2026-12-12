module

public import DiskCovering.Geometry.Radial.BoundaryPathSpan
meta import DiskCovering.Geometry.Radial.BoundaryPathSpan
public import DiskCovering.N30.Lower.B16.Individual.OriginalRim
meta import DiskCovering.N30.Lower.B16.Individual.OriginalRim
public import DiskCovering.N30.Lower.B16.Individual.WeightedContacts
meta import DiskCovering.N30.Lower.B16.Individual.WeightedContacts
public import DiskCovering.N30.Lower.B17.Base16.Geometry007
meta import DiskCovering.N30.Lower.B17.Base16.Geometry007
public import DiskCovering.N30.Lower.B17.Base16.Geometry012
meta import DiskCovering.N30.Lower.B17.Base16.Geometry012
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.Classification.OwnerRim
meta import DiskCovering.N30.Lower.Classification.OwnerRim
public import DiskCovering.N30.Lower.Classification.OwnerWindows
meta import DiskCovering.N30.Lower.Classification.OwnerWindows
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.B17.Base16.Shards.Block001
meta import DiskCovering.N30.Lower.B17.Base16.Shards.Block001
public import DiskCovering.N30.Lower.B17.Base16.Shards.Block002
meta import DiskCovering.N30.Lower.B17.Base16.Shards.Block002
public import DiskCovering.N30.Lower.B17.Base16.Shards.Block003
meta import DiskCovering.N30.Lower.B17.Base16.Shards.Block003

@[expose] public section
section

namespace DiskCovering.N30.Lower.B17.Base16.B16.Individual.OriginalPlacement
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.B16.Individual (Header RodRole Row Site checkRow compensatedKeys diff digits entry index_of_header lengthEnergy originalHeaders owner prefixSum receiver shell site table table_size triangleCap witness)
open DiskCovering.Geometry.Basic (cross sqNorm)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile
open DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns DiskCovering.N30.Lower.B16.Individual.OriginalRim DiskCovering.N30.Lower.B16.Individual.PhysicalFloor Classification.PhysicalRim DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open B15.PositiveCells.ShellFan
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (hb : M.diagram.B=16)
variable (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites M.diagram.center)

def ix (j : ℕ) := path M.diagram (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P) j

include hb in
theorem periodic (j : ℕ) : ix M P (j%16)=ix M P j := by
  apply Fin.ext
  simp only [ix,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb,Nat.add_mod_mod]

def chart (v : Site) : Point :=
  if v.val<16 then M.diagram.boundary.switch (ix M P v.val)
  else if v.val<32 then M.diagram.center (M.diagram.boundary.owner (ix M P (v.val-16)))
  else (realization M.diagram hb (DiskCovering.N30.Lower.B16.Individual.OriginalRim.free M.diagram P)) v

theorem pin_at (j : Fin 16) :
    chart M hb P (site j.val)=M.diagram.boundary.switch (ix M P j.val) := by
  have e : (site j.val).val=j.val := Nat.mod_eq_of_lt (by have := j.isLt;omega)
  simp only [chart,e,ite_eq_left j.isLt]

theorem owner_at (j : ℕ) :
    chart M hb P (owner j)=M.diagram.center (M.diagram.boundary.owner (ix M P j)) := by
  have small : j%16<16 := Nat.mod_lt _ (by decide)
  have e : (owner j).val=16+j%16 := Nat.mod_eq_of_lt (by omega)
  simp only [chart,e,ite_eq_right (show ¬16+j%16<16 by omega),ite_eq_left (show 16+j%16<32 by omega),
    Nat.add_sub_cancel_left,periodic M hb P]

theorem shell_at (hk : P.size≤12) (i : ℕ) :
    chart M hb P (shell P.size i)=M.diagram.center (P.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index P i)) := by
  have small : i%P.size<P.size := Nat.mod_lt _ (by have := P.size_ge_three;omega)
  have e : (shell P.size i).val=32+i%P.size := Nat.mod_eq_of_lt (by omega)
  rw [chart,ite_eq_right (show ¬(shell P.size i).val<16 by omega),
    ite_eq_right (show ¬(shell P.size i).val<32 by omega)]
  exact DiskCovering.N30.Lower.B16.Individual.OriginalRim.shell_at M.diagram hb P hk i

theorem face_at (hk : P.size≤12) (i : Fin P.size) :
    chart M hb P (witness P.size i.val)=carrier P i := by
  have e : (witness P.size i.val).val=32+P.size+i.val := Nat.mod_eq_of_lt (by have := i.isLt;omega)
  rw [chart,ite_eq_right (show ¬(witness P.size i.val).val<16 by omega),
    ite_eq_right (show ¬(witness P.size i.val).val<32 by omega)]
  exact DiskCovering.N30.Lower.B16.Individual.OriginalRim.face_at M.diagram hb P hk i

theorem turn (j : Fin 16) : ix M P j.val=((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb+j).cast hb.symm := by
  apply Fin.ext
  change ((finRotate M.diagram.B)^[j.val] (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P)).val =
    ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).val+j.val)%16
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
  exact congrArg (fun n => ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).val+j.val)%n) hb

theorem advance (j : ℕ) : ix M P (j+1)=M.diagram.boundary.next (ix M P j) :=
  path_step M.diagram _ j

theorem cycle (hk : P.size≤12) : cycleFlux P.size (shell P.size) (chart M hb P)=DiskCovering.N30.Lower.B16.Individual.RimFlux.flux M.diagram P := by
  rw [←DiskCovering.N30.Lower.B16.Individual.OriginalRim.cycle_eq M.diagram hb P hk]
  apply Finset.sum_congr rfl
  intro i _
  simp only [shell_at M hb P hk,DiskCovering.N30.Lower.B16.Individual.OriginalRim.shell_at M.diagram hb P hk]

theorem owner_cycle (hm : M.diagram.m≤30) :
    cycleFlux 16 owner (chart M hb P)≤2*M.diagram.rho^2*42*(triangleCap:ℝ) := by
  let q := fun j : Fin 16 => M.diagram.center (M.diagram.boundary.owner (j.cast hb.symm))
  let f := fun j : Fin 16 => cross (q j) (q (j+1))
  let s := (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb
  have matchOriginal (j : Fin 16) :
      cross (chart M hb P (owner j.val)) (chart M hb P (owner ((j.val+1)%16)))=f (s+j) := by
    change cross (chart M hb P (owner j.val)) (chart M hb P (owner (j+1).val))=_
    simp only [owner_at M hb P,turn M hb P,f,q,s,add_assoc]
  have sum : cycleFlux 16 owner (chart M hb P)=∑ j,f j := by
    unfold cycleFlux
    simp_rw [matchOriginal]
    exact Equiv.sum_comp (Equiv.addLeft s) f
  rw [sum]
  have h:=physical_outer M.diagram hb hm (DiskCovering.N30.Lower.B16.Individual.OriginalRim.free M.diagram P)
  change (∑ j : Fin 16,cross
    (realization M.diagram hb _ (owner j.val))
    (realization M.diagram hb _ (owner (j+1).val)))≤_ at h
  simpa only [realization_owner,f,q] using h

theorem face_rods (B : Bounded M P full) (hk : P.size≤12) (i : Fin P.size) :
    let z:=chart M hb P
    let k:=P.size
    let c:=sourceCode M P full
    sqDist (z (witness k i.val)) (z (shell k i.val))≤M.diagram.rho^2 ∧
    sqDist (z (witness k i.val)) (z (shell k (i.val+1)))≤M.diagram.rho^2 ∧
    sqDist (z (witness k i.val)) (z (owner (prefixSum (digits k c) (i.val+1))))≤M.diagram.rho^2 := by
  let D:=M.diagram
  dsimp only
  have same : DiskCovering.N30.Lower.B16.Individual.OriginalRim.index P i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [face_at M hb P hk,shell_at M hb P hk,shell_at M hb P hk,owner_at,same,index_next]
  have label:=coded_support M P full B i
  change P.support i=D.boundary.owner (ix M P _) at label
  rw [←label]
  exact carrier_rods D P i

theorem contacts (B : Bounded M P full) (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) (hk : P.size≤12)
    (tight : ∀ j : Fin M.diagram.B,sqDist (M.diagram.boundary.switch j)
      (M.diagram.center (M.diagram.boundary.owner j))=M.diagram.rho^2) :
    Contacts (chart M hb P) M.diagram.rho P.size (sourceCode M P full) := by
  let D:=M.diagram
  constructor
  · intro j
    rw [pin_at,owner_at,owner_at,advance]
    exact ⟨tight _,(D.boundary.switch_equidistant _).symm.trans (tight _)⟩
  · exact face_rods M hb P full B hk
  · intro j
    let w:=digits P.size (sourceCode M P full)
    let z:=P.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index P (receiver w j.val))
    let a:=ix M P j.val
    let F:=Classification.BoundaryFacePrices.face D a
    obtain ⟨_,ha,hb',hz⟩:=coded_receiver M P full B zero j
    have inside : z∈DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center :=
      (Finset.mem_filter.mp (Finset.mem_inter.mp (P.vertex_mem _)).2).1
    have ne (t : Fin D.B) : z≠D.boundary.owner t := fun e =>
      DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp inside (e ▸ D.boundary.owner_boundary t)
    have h:=B15.PhysicalFaceCap.active_face_rod D a F z ha hb' hz (ne _) (ne _) (tight a)
    rw [shell_at M hb P hk,pin_at,owner_at,owner_at,advance]
    dsimp only [w,z,a,F,fourPoint,sqNorm,sqDist,B15.PhysicalFaceCap.owner] at h ⊢
    linarith only [h]

private theorem exclude_bill (hm : M.diagram.m≤30) (hk : P.size≤12) (i : Fin 6513)
    (ck : (entry i).k=P.size) {d : ℕ} (cd : (entry i).debit=d)
    (paid : DiskCovering.N30.Lower.B16.Individual.RimFlux.Pays M.diagram (originalBlock M.root) d)
    (bill : lengthEnergy (entry i).rods (chart M hb P)≤8*((entry i).rodPrices.sum:ℝ)*M.diagram.rho^2) :
    False := by
  let D:=M.diagram
  have big := M.block_size
  have sub := Finset.card_le_card (originalBlock_subset M.root)
  have total := DiskCovering.N30.Lower.Classification.owner_partition D
  have hmD : D.m ≤ 30 := hm
  have hbD : D.B = 16 := hb
  have subD : (originalBlock M.root).card ≤ (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center).card := sub
  have thin : D.m<D.B+(originalBlock M.root).card+4 := by omega
  have deep := Classification.PhysicalRim.deep_in_block D M.root thin
  have faces := DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count D.normalizedCover M.root M.deep deep (by omega) P
  have hc : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (originalBlock M.root)).card+P.size≤26 := by omega
  apply mounted_exclude_entry D hb i (chart M hb P) ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) false
  · intro j
    simp only [pin_at M hb P,turn M hb P,movedPin,Bool.false_eq_true,ite_false]; rfl
  have core : cycleFlux (entry i).k (shell (entry i).k) (chart M hb P) ≤
      2*D.rho^2*((26-((entry i).k:ℝ))*(triangleCap:ℝ)-((entry i).debit:ℝ)/1000) := by
    rw [ck,cd,cycle M hb P hk]
    exact DiskCovering.N30.Lower.B16.Individual.RimFlux.budget D P hc paid
  exact shape_bound_of_bill (entry i) (chart M hb P) D.rho
    (pow_le_pow_left₀ D.radius_nonneg (D.rho_lt.trans radius_lt_upperRadius).le 2)
    bill (owner_cycle M hb P hm) core

include hb in
/-- A checked subscription in the original shell order excludes this actual
cover, including when the first shell fan starts at a nonzero owner. -/
theorem excludes (hm : M.diagram.m≤30) (B : Bounded M P full) (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0)
    (hk : P.size≤12) {d : ℕ} (hit : (P.size,sourceCode M P full,d)∈originalHeaders)
    (tight : ∀ j : Fin M.diagram.B,sqDist (M.diagram.boundary.switch j)
      (M.diagram.center (M.diagram.boundary.owner j))=M.diagram.rho^2)
    (paid : DiskCovering.N30.Lower.B16.Individual.RimFlux.Pays M.diagram (originalBlock M.root) d) : False := by
  let D:=M.diagram
  obtain ⟨i,header⟩ := index_of_header hit
  have ck : (entry i).k=P.size := congrArg Prod.fst header
  have cc : (entry i).code=sourceCode M P full := congrArg (fun t : Header => t.2.1) header
  have cd : (entry i).debit=d := congrArg (fun t : Header => t.2.2) header
  have rods : Contacts (chart M hb P) D.rho (entry i).k (entry i).code := by
    rw [ck,cc]
    exact contacts M hb P full B zero hk tight
  exact exclude_bill M hb P hm hk i ck cd paid
    (rod_bill (entry i) (table.property (i.cast table_size.symm)) (chart M hb P) rods)

include hb in
/-- The nine compensated prices discharge the reflected rod entirely from the
measured slack of its two incident switch legs. All rods use the original
start and the same third site as the integer word. -/
theorem compensated_excludes (hm : M.diagram.m≤30) (B : Bounded M P full)
    (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) {d : ℕ} (hit : (P.size,sourceCode M P full,d)∈originalHeaders)
    (eligible : P.size*4^12+sourceCode M P full∈compensatedKeys)
    (paid : DiskCovering.N30.Lower.B16.Individual.RimFlux.Pays M.diagram (originalBlock M.root) d) : False := by
  let D:=M.diagram
  let Z:=chart M hb P
  obtain ⟨i,header⟩ := index_of_header hit
  let r:=entry i
  have ck : r.k=P.size := congrArg Prod.fst header
  have cc : r.code=sourceCode M P full := congrArg (fun t : Header => t.2.1) header
  have cd : r.debit=d := congrArg (fun t : Header => t.2.2) header
  have checked := table.property (i.cast table_size.symm)
  change checkRow r=true at checked
  obtain ⟨_,k12,_,_,_,_,_,rolesOK,_⟩:=of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1
  have hk : P.size≤12:=ck ▸ k12
  have need : r.demand=[] := rolesOK.2.2.2.2 (by simpa only [DiskCovering.N30.Lower.B16.Individual.Row.key,ck,cc] using eligible)
  have lower : optimalRadius D.m≤D.rho := csInf_le (feasible_bddBelow _) ⟨_,D.covering⟩
  rw [M.same_count] at lower
  have hr : 1/5≤D.rho := M.above_fifth.le.trans lower
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have r3 : 3*D.rho≤1 := by
    have : upperRadius<1/3 := by norm_num [upperRadius,upperRadiusQ]
    linarith
  apply exclude_bill M hb P hm hk i ck cd paid
  apply DiskCovering.N30.Lower.B16.Individual.WeightedContacts.bill_of_measurements r rolesOK Z D.rho hr
  · intro j
    let a:=ix M P j.val
    let x:=D.center (D.boundary.owner a)
    let y:=D.center (D.boundary.owner (D.boundary.next a))
    let q:=D.boundary.switch a
    let code:=sourceCode M P full
    let v:=P.vertex (DiskCovering.N30.Lower.B16.Individual.OriginalRim.index P (receiver (digits P.size code) j.val))
    let F:=Classification.BoundaryFacePrices.face D a
    have L : normCost Z ((RodRole.first j.val).vector r.k r.code)=sqDist q x := by
      change normCost Z (diff (site j.val) (owner j.val))=_
      dsimp only [Z]
      rw [diff_cost,pin_at,owner_at]
    have R : normCost Z ((RodRole.second j.val).vector r.k r.code)=sqDist q x := by
      change normCost Z (diff (site j.val) (owner (j.val+1)))=_
      dsimp only [Z]
      rw [diff_cost,pin_at,owner_at,advance]
      exact (D.boundary.switch_equidistant a).symm
    have A : normCost Z ((RodRole.reflected j.val).vector r.k r.code)=
        sqDist (D.center v) (DiskCovering.N30.Lower.B16.Individual.ReflectedSlack.other x y q) := by
      change normCost Z (inwardRow r.k r.code j.val)=_
      dsimp only [Z]
      rw [ck,cc,inward_cost,shell_at M hb P hk,pin_at,owner_at,owner_at,advance]
      dsimp [fourPoint,DiskCovering.N30.Lower.B16.Individual.ReflectedSlack.other,sqDist,sqNorm,x,y,q,a,v,code];ring
    obtain ⟨_,ha,hb',hv⟩:=coded_receiver M P full B zero j
    have inside : v∈DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center :=
      (Finset.mem_filter.mp (Finset.mem_inter.mp (P.vertex_mem _)).2).1
    have distinct (t : Fin D.B) : v≠D.boundary.owner t := fun e =>
      DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp inside (e ▸ D.boundary.owner_boundary t)
    have cap:=DiskCovering.N30.Lower.B16.Individual.ReflectedSlack.physical D (by linarith) r3 a F ha hb' hv (distinct _) (distinct _)
    dsimp only
    rw [L,R,A]
    refine ⟨rfl,(D.anchor_rods a).2,cap,?_⟩
    intro must
    have member : j.val∈r.demand := List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt,decide_eq_true must⟩
    rw [need] at member
    exact (List.not_mem_nil member).elim
  · intro j
    obtain ⟨a,b,c⟩:=face_rods M hb P full B hk (j.cast ck)
    dsimp only
    simp only [DiskCovering.N30.Lower.B16.Individual.RodRole.vector,diff_cost,ck,cc]
    exact ⟨a,b,c⟩

def freeHeaders : List Header := [(10,174250,0),(11,172714,0),(11,174250,0),
  (12,170602,0),(12,173674,0)]

private theorem free_checked : freeHeaders.all (fun h=>decide (h∈originalHeaders ∧
    h.1*4^12+h.2.1∈compensatedKeys))=true := by native_decide

include hb in
/-- These five original words already contradict the measured cover for any
bare core with zero exterior ears. No face debit or active switch is required. -/
theorem excludes_free_words (hm : M.diagram.m≤30) (B : Bounded M P full) (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) :
    (P.size,sourceCode M P full,0)∉freeHeaders := by
  intro hit
  obtain ⟨sub,comp⟩:=of_decide_eq_true ((List.all_eq_true.mp free_checked) _ hit)
  exact compensated_excludes M hb P full hm B zero sub comp (DiskCovering.N30.Lower.B16.Individual.RimFlux.pays_zero _ _)

include hb in
/-- The original 30-site, 16-owner classification already excludes these
five subscriptions on the same shell even before choosing a stress. -/
theorem physical_free_words (hm : M.diagram.m=30) :
    ∃ (S : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M S),
      Bounded M S T.full ∧ (Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0 →
        (S.size,sourceCode M S T.full,0)∉freeHeaders) := by
  obtain ⟨S,T,B⟩:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.physical M hm hb
  exact ⟨S,T,B,fun e=>excludes_free_words M hb S T.full hm.le B e⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.Individual.OriginalPlacement
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps
open Root (radius radius_lt_upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.ShortSeparator Classification.ShortCaps
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

/-- Every physical short two-edge cap in the sixteen-owner model is empty
of interior sites. Any putative site would have two distinct neighbours in
the full main block but only the separator middle could be such a neighbour. -/
theorem physical (hb : M.diagram.B=16) (hn : M.diagram.m≤30) {i : Fin M.diagram.B} {k : ℕ}
    (lo : 0<k) (hi : k≤11) (P : Bridge M.diagram i (path M.diagram i k)) :
    insideSites M.diagram P=∅ := by
  let D:=M.diagram
  have full:=DiskCovering.N30.Lower.B17.Base16.B16.Leaf.original_block M hb hn
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have xi : x∈D.interiorSites:=(Finset.mem_filter.mp hx).1
  have block : x∈originalBlock M.root:=full.symm ▸ xi
  obtain ⟨a,ha,b,hb',diff,ea,eb⟩:=root_pair M block
  have side (y : Fin D.m) (hy : y∈D.interiorSites) (adj : VoronoiAdjacent D.center x y) : y=P.middle :=
    inside_only_parent D (k:=k) (l:=16-k) (by dsimp only [D] at *;omega) lo hi
      (by dsimp only [D];omega) hn P (D.rho_lt.trans radius_lt_upperRadius) hx hy adj
  exact diff ((side a (originalBlock_subset M.root ha) ea).trans (side b (originalBlock_subset M.root hb') eb).symm)

def Vacant {n : ℕ} (D : RadialStrictVoronoiCover n radius) : Prop := ∀ (i : Fin D.B) (k : ℕ),
    0<k → k≤11 → ∀ P : Bridge D i (path D i k),insideSites D P=∅

theorem original (hb : M.diagram.B=16) (hn : M.diagram.m≤30) : Vacant (Classification.MinimumStress.original M).val := by
  rw [show (Classification.MinimumStress.original M).val=M.diagram from M.trace_initial]
  exact fun _ _ lo hi P=>physical M hb hn lo hi P

theorem only_middle {n : ℕ} (D : RadialStrictVoronoiCover n radius) (V : Vacant D)
    {i : Fin D.B} {k : ℕ} (lo : 0<k) (hi : k≤11) (P : Bridge D i (path D i k))
    (f : D.Face) (hf : f∈capFaces D P) (x : Fin D.m) (mem : x∈f.val) :
    x=P.middle ∨ x∈D.boundaryOwners := by
  by_cases eq : x=P.middle
  · exact Or.inl eq
  by_cases own : x∈D.boundaryOwners
  · exact Or.inr own
  have inside : x∈insideSites D P:=Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,own⟩,eq,f,hf,mem⟩
  rw [V i k lo hi P] at inside
  exact (Finset.notMem_empty x inside).elim

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain

def blocks : List Checked := [Block000.block]
def words : List (List Nat) := [Block000.words].flatten
def table := Exact.Certificate.IndexedBlocks.ofCheckedLists checkRow blocks

theorem table_size : table.val.size = 6 := by
  rw [table,Exact.Certificate.IndexedBlocks.ofCheckedLists_size]
  simp only [blocks,List.map_cons,List.map_nil,Function.comp_apply,List.sum_cons,List.sum_nil,Block000.size_eq]
  decide

def entry (i : Fin 6) : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row := table.val.get (i.cast table_size.symm)

theorem entry_checked (i : Fin 6) : checkRow (entry i)=true :=
  table.property (i.cast table_size.symm)

theorem entry_word (i : Fin 6) : words[i.val]? = some (entry i).word := by
  have h := Exact.Certificate.IndexedBlocks.ofCheckedLists_getElem?_map checkRow blocks Double.Row.word (i.cast table_size.symm)
  have he : (blocks.map Subtype.val).flatten.map Double.Row.word = words := by
    simp only [blocks,words,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.map_append,Block000.word_map]
  rw [he] at h
  exact h

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
open DiskCovering.N30.Lower.B16.LongCells (kind)
open DiskCovering.Geometry.Basic (length)
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram
open scoped Fin.NatCast

def key (i : Fin 73) : Strip :=
  match words[i.val]? with
  | some [k,c]=>decodeStrip k c
  | _=>⟨[],false⟩

theorem key_eq (i : Fin 73) : key i=decodeStrip (entry i).shape (entry i).shift:=by
  rw [key,entry_word i]
  rfl

def wordPhase (w : List ℕ) (m i : ℕ) : Fin 16:=
  ((w.take i).sum:Fin 16)+(if m < i then 1 else 0)-((w.take m).sum:Fin 16)

def skip (w : List ℕ) (s : Strip) (i : ℕ) : ℕ:=
  if i=0 then w[0]!-s.word[0]! else 0

def routing (w : List ℕ) (s : Strip) : Bool:=
  decide (s.word.length=w.length ∧ 1≤marker s ∧ marker s+1<w.length ∧ (w[marker s]!)=2) &&
  (List.range w.length).all fun i=>
    let a:=wordPhase w (marker s) i
    decide (skip w s i+s.word[i]!≤w[i]! ∧
      ((beginOwner s i:ℕ):Fin 16)=a+(skip w s i:Fin 16) ∧
      (usesSSO s i=true → ((endOwner s i:ℕ):Fin 16)=a+(w[i]!:Fin 16)))

def compatible (w : List ℕ) (s : Strip) : Bool:=
  decide (s.word.length=w.length) && ((List.range w.length).all (fun j=>
    if j=0 ∨ j+1=w.length then decide (s.word[j]!≤w[j]!) else decide (s.word[j]! = w[j]!)) && routing w s)

def has (w : List ℕ) (full : Bool) : Bool:=
  (List.finRange 73).any fun i=>decide ((key i).full=full) &&
    (if full then decide ((key i).word=w) && routing w (key i) else compatible w (key i))

def digits : List ℕ:=[0,1,2,3]
def strings : ℕ→List (List ℕ)
  | 0=>[[]]
  | n+1=>digits.flatMap fun x=>(strings n).map (x::·)

private theorem digit {i : ℕ} (h : i≤3) : i∈digits:=by
  simp only [digits,List.mem_cons,List.not_mem_nil,or_false];omega

private theorem bounded (l : List ℕ) (h : ∀v∈l,v≤3) : l∈strings l.length:=by
  induction l with
  | nil=>simp [strings]
  | cons x l ih=>
    exact List.mem_flatMap.mpr ⟨x,digit (h x List.mem_cons_self),
      List.mem_map.mpr ⟨l,ih (fun v hv=>h v (List.mem_cons_of_mem _ hv)),rfl⟩⟩

def tails:=[1,2,3].flatMap strings
def search : ℕ→List ℕ→Bool
  | 0,c=>has c false || (tails.all fun t=>decide (c.sum+t.sum≠15) || has (c++t) true)
  | n+1,c=>has c false || (digits.all fun a=>digits.all fun b=>
      let v:=a::c++[b]
      decide (15<v.sum) || search n v)

set_option maxRecDepth 10000 in
theorem accepted : search 4 [2]=true:=by native_decide

def Fits (w : List ℕ) (s : Strip) : Prop:=
  (s.full=true ∧ s.word=w ∧ routing w s=true) ∨
  (s.full=false ∧ ∃ pre c post : List ℕ,w=pre++c++post ∧ pre.length+marker s=4 ∧ compatible c s=true)

private theorem short_match {c : List ℕ} (h : has c false=true) :
    ∃ i : Fin 73,(key i).full=false ∧ compatible c (key i)=true:=by
  obtain ⟨i,_,y⟩:=List.any_eq_true.mp h
  have pair:=Bool.and_eq_true_iff.mp y
  exact ⟨i,of_decide_eq_true pair.1,pair.2⟩

private theorem full_match {w : List ℕ} (h : has w true=true) :
    ∃ i : Fin 73,(key i).full=true ∧ (key i).word=w ∧ routing w (key i)=true:=by
  obtain ⟨i,_,y⟩:=List.any_eq_true.mp h
  have pair:=Bool.and_eq_true_iff.mp y
  have seen:=Bool.and_eq_true_iff.mp pair.2
  exact ⟨i,of_decide_eq_true pair.1,of_decide_eq_true seen.1,seen.2⟩

private theorem descend (n : ℕ) (c a b t : List ℕ) (y : search n c=true)
    (la : a.length=n) (lb : b.length=n) (lc : c.length+2*n=9)
    (da : ∀v∈a,v≤3) (db : ∀v∈b,v≤3) (dt : t∈tails)
    (mass : a.sum+c.sum+b.sum+t.sum=15) :
    ∃ i : Fin 73,Fits (a.reverse++c++b++t) (key i):=by
  by_cases seen : has c false=true
  · obtain ⟨i,kind,good⟩:=short_match seen
    have eq : (key i).word.length=c.length:=of_decide_eq_true (Bool.and_eq_true_iff.mp good).1
    refine ⟨i,Or.inr ⟨kind,a.reverse,c,b++t,by simp only [List.append_assoc],?_,good⟩⟩
    simp only [List.length_reverse,marker,kind,Bool.false_eq_true,ite_false,eq,la]
    omega
  cases n with
  | zero=>
    have za : a=[]:=List.length_eq_zero_iff.mp la
    have zb : b=[]:=List.length_eq_zero_iff.mp lb
    subst a;subst b
    have total : c.sum+t.sum=15:=by simpa using mass
    simpa only [List.reverse_nil,List.nil_append,List.append_nil] using
      (show ∃i : Fin 73,Fits (c++t) (key i) from by
        have sy : tails.all (fun t=>decide (c.sum+t.sum≠15) || has (c++t) true)=true:=by
          simpa only [search,Bool.eq_false_iff.mpr seen,Bool.false_or] using y
        have yes:=List.all_eq_true.mp sy t dt
        obtain ⟨i,found⟩:=full_match (by simpa [total] using yes)
        exact ⟨i,Or.inl found⟩)
  | succ n=>
    cases a with
    | nil=>simp at la
    | cons x a=>
      cases b with
      | nil=>simp at lb
      | cons z b=>
        let v:=x::c++[z]
        have allow : v.sum≤15:=by
          simp only [List.sum_cons] at mass
          dsimp [v];simp only [List.sum_cons,List.sum_append,List.sum_nil,add_zero];omega
        have sy : digits.all (fun a=>digits.all fun b=>
            let v:=a::c++[b];decide (15<v.sum) || search n v)=true:=by
          simpa only [search,Bool.eq_false_iff.mpr seen,Bool.false_or] using y
        have yes:=List.all_eq_true.mp (List.all_eq_true.mp sy x (digit (da _ List.mem_cons_self))) z
          (digit (db _ List.mem_cons_self))
        have found : search n v=true:=by
          change (decide (15<v.sum) || search n v)=true at yes
          rw [decide_eq_false (not_lt.mpr allow),Bool.false_or] at yes
          exact yes
        have pa : a.length=n:=by simpa using la
        have pb : b.length=n:=by simpa using lb
        have pc : v.length+2*n=9:=by simp only [v,List.length_append,List.length_cons,List.length_nil];omega
        have ps : a.sum+v.sum+b.sum+t.sum=15:=by
          simp only [v,List.sum_cons,List.sum_append,List.sum_nil,add_zero] at mass ⊢;omega
        have sub:=descend n v a b t found pa pb pc (fun d h=>da d (List.mem_cons_of_mem _ h))
          (fun d h=>db d (List.mem_cons_of_mem _ h)) dt ps
        simpa [v,List.append_assoc] using sub
termination_by n

theorem resolve (w : List ℕ) (size : 10≤w.length ∧ w.length≤12) (mark : w[4]?=some 2)
    (width : ∀x∈w,x≤3) (mass : w.sum=15) : ∃i : Fin 73,Fits w (key i):=by
  let a:=(w.take 4).reverse
  let z:=w.drop 5
  let b:=z.take 4
  let t:=z.drop 4
  have h4 : 4<w.length:=by omega
  have center : w[4]=2:=by simpa only [getElem?_pos w 4 h4,Option.some.injEq] using mark
  have split : w=a.reverse++[2]++b++t:=by
    have orig:=List.take_append_drop 4 w
    rw [List.drop_eq_getElem_cons h4,center] at orig
    simpa only [a,b,t,z,List.reverse_reverse,List.append_assoc,List.cons_append,List.nil_append,
      List.take_append_drop] using orig.symm
  have az : a.length=4:=by simp [a,List.length_take];omega
  have bz : b.length=4:=by simp [b,z,List.length_take,List.length_drop];omega
  have tz : 1≤t.length ∧ t.length≤3:=by simp [t,z,List.length_drop];omega
  have ht : t∈tails:=List.mem_flatMap.mpr ⟨t.length,by simp only [List.mem_cons,List.not_mem_nil,or_false];omega,
    bounded t (fun d h=>width d (List.mem_of_mem_drop (List.mem_of_mem_drop h)))⟩
  have amount:=congrArg List.sum split
  rw [mass] at amount
  have p : a.sum+[2].sum+b.sum+t.sum=15:=by simpa only [List.sum_append,List.sum_reverse] using amount.symm
  rw [split]
  exact descend 4 [2] a b t accepted az bz (by decide)
    (fun d h=>width d (List.mem_of_mem_take (List.mem_reverse.mp h)))
    (fun d h=>width d (List.mem_of_mem_drop (List.mem_of_mem_take h))) ht p

theorem obstruct (i : Fin 73) (z : Site→Point) {r : ℝ} (r0 : 0≤r) (rU : r≤(unitCap:ℝ))
    (paid : ∀ a∈bills (key i),DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits z r a) (floor : 8*(floorCap:ℝ)≤valuation z objective) : False:=by
  rw [key_eq] at paid
  exact Eight.TwoSite.rejectFor _ z r r0 rU (entry i) (entry_checked i) paid floor

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Circle (mirror)
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price LongCells.Double DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole Energy.Graph.IntegerGram

structure Row where
  entire : Bool
  flank : ℕ
  size : ℕ
  forward : List ℕ
  backward : List ℕ
  weights : List ℤ

def model (row : Row) :=
  if row.entire then source row.flank row.forward else DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.terms row.flank row.forward row.backward

def conjugates (d : ℕ) : List Vec :=
  [LongCells.Double.Layout.mirror ⟨32,(16,33,18),35⟩,LongCells.Double.Layout.mirror ⟨32,(18,33,16),if d=1 then 19 else 36⟩]

def support (row : Row) : List Vec :=
  DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.base++(model row).legs.drop 37++conjugates row.flank

def fixed : List Charge :=
  (List.range 16).map chargePin++
  DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.power.map (fun p=>⟨diag (node p.1)++neg (diag (pin 0)),0,-(p.2:ℚ),false⟩)++
  DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.fixed.map (fun v=>⟨formRod v++neg (formRod (distVec 0 16)),0,0,true⟩)++
  (cornersOfChain (four 0 32).chain).map (fun t=>⟨triangle t,0,0,false⟩)++
  ((16,17,18)::LongCells.Double.Layout.support ⟨32,(16,18,33),17⟩).map (fun f=>⟨neg (triangle f),0,0,false⟩)++
  [⟨DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.tie 1,0,0,true⟩,⟨DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.tie 2,0,0,true⟩,⟨cycle own,0,42*triCap,false⟩]

def bills (row : Row) : List Charge :=
  (support row).map chargeRod++fixed++[⟨cycle own++neg ((model row).faces.flatMap triangle),0,
    (42-((model row).faces.length:ℚ))*triCap,false⟩]

def Row.check (row : Row) := DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.rowCheck (bills row) row.weights

abbrev Read (α : Type) := StateT DiskCovering.Exact.Certificate.CompactStream.Cursor Option α
def readRow : Read Row := do
  let whole←DiskCovering.Exact.Certificate.CompactStream.readNat
  return ⟨whole==1,←DiskCovering.Exact.Certificate.CompactStream.readNat,←DiskCovering.Exact.Certificate.CompactStream.readNat,←DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readNat,
    ←DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readNat,←DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readInt⟩

def readScaledRow : Read Row := do
  let sc←DiskCovering.Exact.Certificate.CompactStream.readNat
  if sc==0 then StateT.lift (none : Option Row) else do
    let whole←DiskCovering.Exact.Certificate.CompactStream.readNat
    let fl←DiskCovering.Exact.Certificate.CompactStream.readNat
    let sz←DiskCovering.Exact.Certificate.CompactStream.readNat
    let fw←DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readNat
    let bw←DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readNat
    let ws←DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readInt
    return ⟨whole==1,fl,sz,fw,bw,ws.map (· * (sc : ℤ))⟩

def decode (code : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) := DiskCovering.N30.Lower.B17.Base16.OriginalText.parseChunked code (DiskCovering.Exact.Certificate.CompactStream.readList readRow)
def decodeScaled (code : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) := DiskCovering.N30.Lower.B17.Base16.OriginalText.parseChunked code (DiskCovering.Exact.Certificate.CompactStream.readList readScaledRow)

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block000

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨43664, #[⟨43664, r"0RdA(2m-lR5fBaxLl+Yg097M1.A@Fe0R(:[0st*B76?q9rnr$AtN~+Y1=m.tfq1hjh2j)If]em4p91AV=jyTTLj%=~f^nLGM]x0tU01&S@R#^J,v9_H087LH93T$(UY-Ad/0:^9ZNUc$H@1C%YPDttrT^ZYx$An60e?vaQDOI?fjnCkb7mLC(Gzm.[7bf[]1IQ+9D-GttFg*V7s]s[Wk3Y=6D0mJf/0@J]Gk!DU.UYB!-e:FY[G9ZiBc*:0,#h1Us$V@K@AcofD24Oj3%B07BB./#VE-fv@OtO?G2nX4*0,)T6l~wk[Z1zt#~5mKloCI1KIk/OE^^~$UL7JVLXJ8s~/kUipY0:lptRTjKe]=8JJ/S]~C1z4:ASS-xxx*Eys:RonYHyon.pzU/u1IPz.Lw%5q;:u,RBP&OFe?jd7*pmnfa46@z=S-e/kuX$f)wc*GF6V~7+Slh#MSc#h4u4vO&SjwtBu3+UjE0]S:WxC8*7Ix6F%8e?S)Y]p/@Q5Pg+l5j/K7YL(~%EY6QBL,L7x^PxrP%6bt&]Yb7K&zF42;2TqL/ulZfDj=A]vyT%aY@aV@&Yyzya5W-jxVonxRU6/P+hKAnMeLcR&LkWf1Ma]*EbUNiE[^oDkDG=ahs$U*Dpw^9dhO+aRD1wja%HkJk@oR[~@IzjwXGgZ4Z]C:u[@V7ol+v0]G$J*WraUtgO(ErFN)znt.A16f^8%T?Nz0aia.#W!8,yKVJD!b!EwEp?jWigt!&N%.Y6+T,QXU70bI;bzGpMv*pgU53XF(AjRd;&!@fXT:5-41.$Ddo;QBhiPg[jD+m1gC)W=BqMdW.:LHgtKA+WdbLy5;7e3Y1]d3?Ysh2w.!Hy*HM2N9Q&k+(,m/V%4zppNg6/DQLCj_6lO,Z:lnUg^jvL/MwfhH1]tt*Jp-Ozb!YQZyC[%n@]QxWVj0w~9Pju~0y;nbo%JzuPA+YCIYW3OqO8PrD!G4jO*tW/Z:A@eka#U:nXp+=HDA+jtl-wz0AvpR@aBB2/_&bIT]AWng-XU/=tLoLaa;45:AGIp6dvI%6xRb$x(YVhtJQC3EY?=ZL=ueI9CwpegK/vzZXeQg9.]5^~;a/Qe2p+?6FM+]7G3(#/B!u0=O=E7.O!wDQNmK,;&[#RykE:R!2k^H,@N_q&@x1^JxE5z[ImR8EFc!Y4lv0E.%GNM!pS6s6dpG2t-iCfGi#Av^~e)d1L8LRMk3lcT./ZN3~LZQ/$U27i-8t%p+;crs-2b;+*6wzuRdVwxO4O,?1:LgWW4-&E!W2t-.1UBRb4P,%=;.]spmXJsn8Th-Hvot6.oT9iJvIv.XXclA&W.Zk#4913qeEJr&$:ZJlfYM7^twjoHfr)rvi]P+.[v.B]4vNr+pm543$jT24FbKS$GJ[[XfWs(2qbD9RK29:P6gsg3yH.mqBsoSH$cYFc$jcZ(DB:.c$O(A95wb2wBE(dS0UjllOI_cfBgP1r@[A6,&0mAVO1,M0cgOJ=9rA!kX9ozRBnB[oVYQka95D6bR%%u-9e57VR2XNmKrBbi$9%DUaT^yiS1YqX(U(v#X=Lvg2%~BY$JRi,tVSR#Nxw@T)1b3(GoZFl%XVcWCyA4$p:^IL$V~x8uzS&#UIb&uJIK&i(7fIX@J~/Hzz!r-3w0/$&;t,-$G]$sc:s[u=ZuAW.D,r:l#V%YjyX[]1OMZd*n?HZBat#V=)9~[hCfjw/w*xf5pqIC5Q%f~5Z3siRb]xD7&6E_+?&#~fmJHygt@zzBC1u0gv00+MgV_4,,a$DUxU-5A)WHgM*ToFR!~G_VJN*FE$[~UhRA2y![$RY=cT&Kdyl=x7)3E8Do53UTCy:aiU/3I!jGJ8]^@7D8wbrm3zrHs,pnYZ9D/xQwnbY_Y5zMdQ:i+fP)xwKM:3.;DqVoJr/;88sPi!%Hnvxgt72pP):IfRlzDket^ld-.6q+J&LD&#PzxUd6gy;&I$dL,Y6GUqqo$ZTP#XGa:7fpq:.*jof!v4c5v&/a]bXE]xMXGGRs]ft7&5(b$gU8RAujr5!D%Xl5~x+m5?$D%j._B)4,e#.c2hNeIWW@9aTiY:BFJ^_O^[hVV4l,ivrdke!H%-Bdk;Z/EeR8JK96w2k1v5%K)wpKg5!MHpuaj8Gl=p=&r#Aw0?fiP6SHZFuOO!!&8$Y!nkG)Nl(?28QbR9suok6e%(!JBmep9mB0NRM4W~8WW?kHC6@qfH-(K12)QNgHc+1eaV2B4[l3a(tO?&Moj%b+WYvAU^$mYBbzren05az!C/4/jaRDMY4u7G&TD52.hAsTU,a;nM^q,2^s1U0_Y)oC-,1[M!!bStDK5SPB8u2suHM5+_+*U*:WaT+oupTTa;CTjd10-DZ=0p/;w82(KbR^FwT*X;,v7&8GQ=_y#HMNLUao.0fJKRbpDgbSg93N&[~k;]%!4V4hFVvZHOqbsR!n1q3Kw+)Y(t1A1D6R,xC%BEy2q$!c?*&qxBW-JqpXcE[/Y_d1G3-*.BJG&c.wiPOY5i1cvIU%/V5P+EXQ.1OSF]lI=sDT/ad:V(b7x)*bks62a8iTQ=(&47H0om:v$cGyGm/;&.UDZK^Vmd/K95:Dq.TbS+is2w8:ve2N2-qY*qF9R2SgsW!!B8s2QmRx+m$T[W#t49tDB7+gUxUN/*]1HzMS]3Q58y#1tf;]@FD/U8nOJ.p:[@X@sYf2-)+AeBYRT(@R?2re#0#CD39Nc6ia[m_t(Bg!VyM,nf$OG:o#cUaIE[f4?E9K7N-ZL/Al-KPlIBUvNm(WAM&$/G)vz4Qk9acA?HhH=*Bk9i6+E#u1u,)s5s9=BxoGtavEPRgsiYdbV-Yq~8kT]nmSL%9rKACRm_*^eY3YWfv4*%v#/xX=vjlQw@+mkYFwGZpBV;G4;8w.btjWS%FlD,2Az2^DvZPc;g-1)M35U[uL.EAk$#Ehu9,qjb[37qI(E+n8Vi1=xM#$vYHy0d]9!97/H$nmMrPERIHxRwyf:44Tw[wo$#z0aJFIx#?an=lF1SOmmW/g.^bu3?W7Ns!Ci2~*K8fG(s($?q:=U2:w)EfTIIh5hfCR._Oxq^GsY^*md-tsQB,yY;^2IN_xv2-smddlj:b@A~Y;_XfNJbY+g$%HX5OV(rH?v9.x$A@GEi0pWh1bB]zc!bA?pT~q~LSEzfea9hOMj~]6!N@Rajj+uZb0XxFG)@pl3gr~;xRVsZa-PQ6h]6;nEyZYrR7$B+wUtt!T[L7,vQ~.TQObQ%Sile:F@pE%tMGh(fwi]TW%8z3uUcLuhFGsdP;Yiv4LE&[NVE,zQKmjj-Klfzv4#T/.3bM)9TKqu?-xLzfme3u2WEYFkMuNdGK%-MAaNBds^IMlGpB]=X@ZdOc1c4d-]*PZ5~n6e8Zl%YkV@L2OA~6bE3q6uj1=kC5i3DZD&gKl5.y[1+TqwT0nj2G(25,jh8+k^C,^4pogD~_9RmT,chSxf5tv~83t?SM.v89SC;nc3GEa!nGGBZ[Y=!qb0.$PYFu^5EE2UV3Sjw4Hs1.?+)+*(Uwe&BCG++osm:F]7)%ZI./2~P7s]A7:+uAQXOuRcmj7snZAqqa,7+pfdsN?570w8P!%F77FRhYD_L.?G:qoj9W!sFT473IKP(G4Az-4V7AlUmBzeOG:6a,z9bfvjtkhDytJEh#LNB*]Hs%!H~]Vxi+mxmG2$qmcn&tb8QepeSNuHG*OU3;8S,KfD5CLu0Fg!/oBHqgFaJ68bem)]c!xj*bB6dC2Ih2kcOes(6h,5cwz!A(tt[MhQ6]o)NNom3bEgI4cqmLkt-WLcCQ,,,M_?pG.[a0utOM+@-Yz4,f3ei4!$[uZr8otH&O]2LN_5??x7p=hcef)D(X:TXc[a)Pm553UcgqL&w9.uo2?h!0B6*a1I0uJDUQa#aUj194#fxYRI(4&PCuYf6.Vr$adw2f@n7K;VfrvMr@kB]gn*LGS_7z9sgwgx+=t5:ju!U9FiO*,4@61yGpA%,2vmg0gKWTQsDBTkBKD].BwK]66_u@4,/A)s1FmXsyLSuPF6flJWK:U]5)EU.o3ldlu4W-(94wlBBY#,P6)Yt@ZLz)j+a6bN:rr-h8Qw^rIe_/3ZYXfmlCX0EyZN5Og@n5WF;QFK%(L@@&q.G8vsnz=(8T(!!Fu#I6x~:pUsV;+.r]Bx2Om?nm%hdHT,c/g[^(x&JO$[0?tJUzbOG71bh1FPryMlVH%vYTtA_Rh^xK~e1aHyvQe3~DL.Yjla?K+7yT&g8dVqzQh,mrufT*bYaG@G!sM_O[4XlP6*Ey(9U&6D4^1a(twAOEanM]H(;T6AC:/7veKL]LM=*-*Oh^Oe9CYDF2K+x,gt(+U8=OHGxk/E+Nyz&QjFaLrkW1ebKqI8^u.BKjq#*@j%9&g$IIqZ5CQrmdIM1X)5#s@(]L6XQX0O5FV1m:vRhOu:4!J3KHr2v;+G2tjA-dxX=Z$K&kw)nKC.#MtFV.H)f~*~,:L6T:r5^Isj,p*w&j/$hLr)fohb&um8dP[,=71/mRFu$InR1S7cW(MMos!JS/)nJ@wtmpkgdu]Iv?9/x?=wj+l9&!U!3w%C2onIJpvc#m379B)!tnps-ObS5:KYE99FC#T6Z_i+5e_iK4y35+1PANQmt=C*K#RM[DLBC7IUb:wvUo,bLOb3O1aO][5n8Y)(h!$?MNFxc9!u8z5)$AhEVz*v4?QlPj~g^9hHB$B:%fS.2heuA]xS4N=tcVBp%ko$TZ=m$?1]Z43UE+$?M_LV&/LcLzqnhHZ_x,:7uf:Pf;V[NZ]xM+dhRbnz+NihanRduru/]u%[)rT,pWMljJ^exvoG1U%+F;Fq83y#CWJ_;SZ(!:3k8Hgh:gLHo.xg.l3k^73G%S/RT#!)3986:8OOxai)%,#2Z;kC(npELiO^Q13yIK&9w$H;vK_WfEBPKL9zRtcAL6A.A-BT/Wr_EcQcg#NBwW3b%efpUi,84u6aqe13IZ)sszMlHP?%VVxlt-mqPSd&C2Y18KA~4Dd-t(m5o01;]K+R*7O%naQfT%/2ezl%b@#uM8d8q_?BKJH5Mn]$(.2p6$iUbgGA2dq1PiXdWdPLlqF_ASk82woEC&,l=G,n#y_I;fUZb$UY31A?hD;Pk*-eerY]6Qv;6CEfp0?o8j6*VtMYWOfb-,wFRoHsr$HP+yx*(7afabXl/n--61[dFD8~lst)sBH6j%qmPeh2IMd/Ida#0U=Ai.3Z(dv%?LQtRGdkrLS%Uiidl0r.p%&aQ~2cpznbs8:qqK&X^1nNTW4a.Ey,A25[C#AwJ%e/uf6MXT@3/B@]g?v!_+5JD^lLhj;o6NW1At@lM0yfF2hWGv%Gi=Cv:2Rw2Is2d0uBe45n:Nm6=6cHZS)*xMutBZ7DA%T0+V4Y#iO%3?mMyZm!qE/4hU=b&!S7yo,L#&(vyqJ-CI:#nO/RPjZ*gZL@/N80!W6:i6&oo6.6mR1OaB=cpZHETPUk2Q8Zoq%x#^Kbw[pj=r.ML*P3JgaB)O^ZfTb%=OK[i)Km$btCh;h]xuiGO8BFa%48D#P+-/Eo6#gM8MiiuJxl@H:2dR05_7$PAm.1V.5eh&_kj06(3YDu~NpJvd5(D6f]j~)/!s/Nr%J(Me,GGVM9#Cz6?80Z6?XK2mpTLKU,Y@Z[_h-NL7DHc7i7Qne2R_M(T!vgm~Q9fgFo4s/qu8SgmrnZCwjaf!ay/4.JhE4_73_2@BV[C!Vd].-[9+Z7?f_%KJCNS~zd&B&&1LJ,?jV3xc6gZXxIHRMAqa%tm^B5g-]wb&rI7HxoL;4-#Fn;k=#KZA8!r?2i;OA9SRK39$Bt*IfQwWck(JK.lArjZ)@llujm%K=3@6diGMvUl5?Gq?aTE7RUDPyvfKHu4FLbm0-fbKsy:_kscP6LPCRII946?xrkjmubY;G74&]NV!RbQXa$hc6&7jYHcdj0(_kZfy*CFfVF(6a6=t#-L6,XIVu^$z?IXR#O3Lh%BqtV9F^[xu6]NEUU0&C1U4K)LHs2,8qM_v[g-ebsY!vVaG:Uhek+rMpSfV(U/2YH60q!9PNS8;GM:-@%,n*cn~-17i94s+iN/Th07AYA^-YChEK=Zljb.D+@aHG23MpCbgmb22iGcvr@&*hgN*Te=th?Tfv78pSK#pe6nB1$n]4flg?RYV-m3pl4Gy=DcPRJc-e&..Q?_75spFJ5ILNUcaEnI:nr=(h7siXAlLL~l-*eqOHtGd.g13yu!59~_un8%g8eBxy*=g@aWlb^0+W~5+62fLwdW&TZGAhpg]gzQSmltVs*n#Z19@f,GZXSC@DS#dq-wt$bnt(Y]b~(DEIkv,@=GqNgIk!MBs)L)L!.EuGcwzdo9^hVZufhWJLh1%1*g0oNRJnZDBqXxN=yW3qoD!iEv=HZ&ftCNth;ig7jB[I!XCVoPpiDlwf*_cazKe+w-Pn1%aioh?g[-6y(/&G#dH=B@;_.zlgxv;)/nT$CJ;oXT,sw?Xeh3]Xm1Sd#o2Xg#)e;jY$Usq&wH-QV9eR&!w]R)PwX2RYn83X[Bwys!v,W1P(?+M_H21U$x?[m2KiPClt(1#Pt4cZTS$~+z*+s@sFt)T;x!;?)/!(ln&B+f9k&FDOeiTUkgos]j4+:E86fp5B[0+lE=kb964,XMwe?7YvSc!G;hC-[_Lx~WeS;VagO;CNGEAf-rSVqYiG;JEraVw5LT!yO)(Rm.+a-R4dWkj$Q3aMEu6+)s@[vqjRnI1tjg~WKwe1C0,%*CtlrB/[?ntE9x8McI:3UP3I!H3^NqD_]$bbOyMfjT%:(zU9H=#nT())5S:8$EFX*aZv*03fTOf-ArSra(y!3jKI(seyNUK_IJLIUsUTpa~L4W;6fju4Yv-%dkJ_3oe0]*8j8Rv*96r)aywmF[qWGWkVAU,xjsuBk2zvF!xSDhJf]T=kki)u./qjQ-6^XaZ[Zt,~dm7NbyoYhB)y?6.?=,b&roH6BofYhEa;jivfTX114Qnj1po=cO!)KcOfr.E:4KybW=k&ejsK3s8))xaJQ9Wu~92!0.2UDA84(Y38Ty/]J4/B4?QmOb=-V=/Bd.$G:$7Z]f6R]K_+I_q%iyX6nQxFsSlru&;!e0Au1AH.S/z%LZD]VctE[vBKgMm7hHBH$Gg,B5.]Om,Wy4nUD:+7t-e!p]E.Xa#O=A:UmqzKnCzZ*TeB^Ne/VhEJ-%0N1=c)02SU%Dip]GnO6&%Wq/lKVJWSMBiv$:?)*Qpw1IMZZ0i(r_#PEZ~.HYiV?25aP/,~gvJ8.zl=iA!efbnlwkS[TIfi&X_jWiP[A]3qBU35zWVoGBsr0^Q9e^cOZlcF^;RHg8X5JG?iD[ix@TFRkQ:/mN4s*u&&*(+td#.K~hC56P8=O*!&EE$EXZPifr=txOMJ18FYB_P,e.o84Sqv^uGGlRi2%N?0?%$En#NPGPl1N$n9!AQ+@HG(iL[dnmYO%%JRjhT-giAaBib[?p,pauoDRE3cpV=j7P/Xr*Rl$0Y_kb?joga07L3x&9JM9:mx)]BBLXN@m;#4@v@Fvy_gnwGC(1Fz+G[o1Tw5#,;l;HV;VA5T0Uo*u&L!lE9+98d8siXOu0;_DRCnl=gcFU/xa(w2wjzo~(JjG+jca7GAZ8)F&*6X082WSo!yGbA(y[2-9%Lc~/I1z=Tb2m#wFuwBa-0PPhL]?gK@=MJ#j=MIx0B_O3n@*&.#EnkEKC_sA=K%A2Zfq@[J4vje:14L^St)5-J?IbKy*dBw~x[hl0j~]CYM;~X7mB511quQJcSUCU_L.[%Et!y^.wGDZJgIA1e)wmk6jE1p*LCk=5h^7nC;?O$=&4ETsnRAX,l0nYuT:~[Tuok,Jtxjdnaf:R]tCSSD=,7,$Q64D~8We#+@n_NpLEmt&Vx^+JSP?lt@neXH!4Y:T8-udezEQhfal6bLyT_]700j6KR2#m48-mi#GbO?]5fmj.g1kk@1Z13%1U0,UGitdgMeKqW3c*h+S^7YsEQLsgbIP$,/tv8Nj_V_FLV=C~-zVFblwe;wgcJCOHL&ep=-Jcqu2q+MQsv3;hz/_@]0R^QVDZ6F259u,@~PLBt^PL7n&O-VvJN4JVmdFEI!R*U.6l26jv~N1$*)iNi,BX[-.%xc.Ex19zCO5?i3W:@h!KvsID/(Nw7/X8c.YHtv!Ga(5*ERe;:QC/3+9lzc[Y+==r*nHqVbenyj~ZJAVuQXQFIV5BCNg9)isNejZ@4.xg6aK%c![*47!Y-49lPgz;ixZ]:Mw6pI;T#xz*:ZE1di+D!I]/.SU&Z9n!hc(ccT5ogMhOS.&BXba&F/,^L6^9pbss(bEf?ogav~xzcj$tDOg2j/9Fz44EZcDn!b!Xo;czaE!Agx5aa$r4S,2I47lW4^hGma7@uRgWD5/Ae;x20!AmVNS6^0!TI~M(aILDW5U7!R*.;S:I7tyDim=e1;Et&f.7,DzgT_2T##k!K;AnA6AC*BI](O:!k.(kK)sH&IOF+P/.TB&Igf]#8Zo-#pl$e$zMEsq(EV$G=)cPj%ZzEhR.WF=[XkgI#Dl:jj0;nL+Ut)K,5=Hdpe:84#0Y:_@N-j%=J^HBR+k08oP=22MpFoFCxCS^d^%tfVA#eA$wmysMhu[_]w3hbh75QK4*+1$$Y5p0c,e*B2]sJL5z:%FC8T7aA+1:^3Q377AY_(iTT8KXntigasuf_!UMr.cdGpHAio866b#oK9ARoLDm/S9Hup68UYj46=;MA]mQA-E*ks?yl?jm7pB?xE:Mi&sK-D9ZDof]o:j2p[Az[0Pkfqzgg/;?qvqxXP&/0@d)Hb+$8LGzY4kHBBusO]OH%G0F@zqywB*U?x%(~-9b1]KqRjXlRtcEQyX];;b(A8ui2Q64$IIwZm;?kbg5!$CMO:V7Y+&=O92E[Z^af1:C9pYST~kh%T~x(SP)VGE.?i&MC]8RG1Bbd!/NK@n]VStlbc6_butk$fO!va(uBpOCGUWoU-;V4v74Ae;vzOlUg~fMAc_?Wh)380_w!qA:EmUJ,Kg/D%dF4mPN2[LQx.-rwkC.wmrQ0[iuDq98k$p/D+eD;0I,BT?1CkK5gkE3d=0/6s[jW7pCzp@dDRh_Gb=xRJFBYl)~Lpg4!e8v;(k@YPx,xRtPL1&OIvz#6jpwCcesz5CqHga72S6X[#?=hHN2(l47ui]=c[;/W9Tb$mO5=K+%M!ijO58c$alTiNk)br]Q6S5-#H6;M[Q?w&g_Nr[mB@U2bRJTFyqbD]LtmpQL:d2?ipRu;(f)a7%XoluuKIn=nwR7Ju6bx2(2/Tn8w&UDjUT.2mnHO@iogk0u=YPHT1RAk8^k&,M[?2D=;M+t]XtTvZAN=)TjlY)d%CS/r[LzeHf+!K-/PkD~hWE0O6gNou*@&[5)984nBN=QS&O2#WhUPlZCW+Jcrc+DafId4YWvn7J&MfclS!iHaP07xstSe:]GQieOL$z];v*)%_Cu?W)12NrPPq?:o^J[GGk1Es[nuYkPek?kFNpz/yBd^Q5P[K-VlWH$QxBFOh-n.PDwY:eheajjLTftL/kA23C5Y90!kEimFa4Z_MgqKLdAFWxDZ]5FU_JOIN36N46z!v_mY2%a#HjxdO$=QDKmeggjjFpHxITLTG,BJ!:.MsT~Y8zbbMdPfQAw3rc+n3=q52ws:9tgn~CP/,Vw(NHTT5~x)QA8=f29jDB99mjwox]-Z2YWyIdpNx~SqI_pRfuUzRb~0/R3+%CZt@W@?#~,I7$NQ+fA.noG,WyP33=gIb:/0_dK)UUtqGPl;819Q4IkQJ%7=?OMtZs/8zQBXv%W$KB9oA-r&2SBl98sH:9ex~^U2q+5jCJH-wOOpwYm(PL/a#ZT!;SERv9vUMk?KmR,Yy@O[YNu2E/eNS2x8$,-?4q8-L0uxxHAGSCX0g*3xt=sY=oQt0IrD(F@^uSRfy:%)05IT6@XM/K*_vbv/xH()hfkcq(V,Qc(E2D.HF#dLEL$S[?a4v7O%niNXW^jbSIJmXTcV7aKj[_V7?8dIj4r)HzDwV/zQ#qG4e~2/Ml2d0M5RxV20Ou%&NTz1Nwn.9CCn+9fX6oGvMYxx-RUR4_H.Po&x&jTX-:tHiP$PV:CAnW.YRyb/Y;Bb;9~MA/oj2MP+kOuZ:*k,CEvtj^s5d&hXX(Nc=hD:H;2IybPR:3)1,0g=Cy@khqzPxTK4Uqzj5T7yL[On2U,ii-JkZbZEIU7@T:rVVN#_RLJQhk[)p(94B6&K*_q)?c9l!;GU:I/#boVdwB%&-:E8b5&Xw,VVZOdtMGt*9~k=]yI&aNz2(fL,DO.7;N!mmQR!0gF7=Y%Zm(QHXIRC:#9@T$HRbC8p.In,K?4kSUwI6Ag~y~R[CPDpUkC_:#FT$uEP6SW6XbDl*XVQygmDKry0m^De~ZL?V15f/.lTOI5I:g=[DXyJ[DUMDVOn;kx3@627lI9c(n51F%?B)r#w1X~iMlZzIIHHt?C;TsjfM[mxY%9[:yd^Yu)0RZPYa-L+iJPlI]C^.qtD:Fxzi6T:zkO6O1b/=ovWY8Txz,q%?Pc,ocoZuxzJn73!MV+db!XgD65;U0,U+f&;Kv!odBS=xzJ],i/7+_B)QBJzKfew2*-8@CFDG.ObDqJjFF,wjF6USeRIT!5F#oOC;wpaY]]uPDWo5XWc-6yK4kj$ya5s[BWsAC-ROBAY!eGtBEf55t1x&KjjA#Pag1z]E4$cVh-XzW9C/ZT5nj-.Ys3?qkIHe!Yt%Zo7_CD*K)e*/qXVvJkmL?.HOI!yHNnB4kZsrvypaR5LaC,e(C%b9Db1b:XC[r*CL4AA,yXvnU^!uG*&KVA&y8Rb6:H=dI+^9.9:cek!er@/tBx$[uq01nF:zy4Oart/LjPtl2XZi8@Aqe6FmJ-K0KW$QH?2pe-e%/zgtZttWEcX0UBn=6LQ7*T1aP1cy:S?RiCG#e0.wBaNEtw(mXfqxDy2_aAt(3GS.5+4/sVBAzz~;=rnrgw5D(nXy12D^Iu;[$vi0#&-X=xfaL17tybOi.D/SJ&$D!D]7NX#2t&vi!],:aL5yDYXCu.(6:1nXmmk/(R2Bcv4vI02eZ4GUKV=zCd;35d9kS[#:4$!KHW?;V;8gKqLGJamqjSviskC2arP%tl#V]H&V3ulP1V)C[wI31^#8_,50Y2hn=fkyfkgH90m*!FIb$#W3DTNmzu7$4Dr9I/7Zmx0X~^KM^g^ADvy#ta_6t?i+_v37^CMF_j7pOK.[KJ_z%@k~2k[Vc~ZtC0lz(..dacq,i/JP&_NV&Yt8K^g:_i$c_,)NvLa$(2PaE([;HBKm_0.-WJi:#V^RA2r(EUKxP@PQ_,V+B8u1eT=TNO~wK^f]jt/=9;jt9m4@z!2roAjx!?MjSOLpTj*kv[5Vf?R_ux(QzXe1]S&?6HD]SL%PFVnGAn7p$lqmCBi)hc306dtytV&_xW]XQu(8aV5#=j$n^Kq~OBG[/9@33F&-dlMfgFz(he92YAqUnEpye9Ch8jJw8b%;cMZu(6A*5Rxq.9)d/NeIg88H!^GUfK@=f0N#=2o_14]k!*GH60NYLKIoLI@+*#i*@q]?;XJM1fgEsZ_fm?3qyL0yDpTA~Pa*RJf5C5Rcw.iiov,ot/O!WVjRyC8INh1,oe&Ab.frKAVTEweiOodf$w%W9p4?lgqIr5W0bMJ^GbM0H/rqI6xurxjeLNgIKSC.JFUj.8Xt81bj.zUsoj]]0pKLk2AOnyuj64NZ.Vpzypk?fQ#Lr3+hn5:4;6Yi=uqQf[A5mj1m@asU!s[9ranae+q~^=*rgz3gHY9m9nx^[XxxJCmvu3Az8/FaS6wOpS_l-L2CRTAR!Dy/E5.mh7_/WcaAc(zKf+HBRCjf.@sFk[?Oo$QT$3XbsUWK)(cv63%zDBVmui]k5SRaztMV1WN#go87[yn2)gM!1/J@3iP:FT^DW(QJ8yxbgN!3o!.eI)U-r.eb.A;-W9ZoW2G[4#7P291[%(2*Ag96N8z1VXEi7UN0RrlBV(yqP;ouw_Rxag&fATKwiZ12gF5aT.MS^,fLm^*FS#CCkWV8N5Bjk^/FnxI;kCKvRXa!];[j9e.g;NQ9Br/_+q%3gy3CGha#$s~yjbg4OUxV_av5KZGM@7a(i!7%!Mk,*!YQilqCX2HH.0SlHi&^duR1WxotNI9LWDK_IU:&oAUPl@m!v-X0?WPj(:/&l!hUmR(jAA~)]f=N(E^?@?0L$OttoP,oHSrmMK6?KFIwU*5[aC*5j)]yP+WpSu@p+:.daZx5KG&kw2s^nvX2ir69EO(kMs3t%:Of?UAYEdGUD(Ck(FNToh20cg]uSNP#oZ(c+(2E^C^zp:WJ,nUaYoV*mUsYbbdnIv!b$W*NeE8845E~wAw)ieR*KnS=%/Ka3fTgdyh3?RJGY!zi4lS$Pl19z5D&b22t&1g(hS4Wxs,29YnsuL:NvKsXcmNjf.DklL).($yxbx=D~k~7xVa0s;xT&n@S*y4xYJSVOO3-v:bR=)E(M6ckm67DLyG/LOZBcKH9q:].9&iI4ka_b6t6l[/F-Lk8H27TgT8=d0]Tm=[m_E&:dm^Q!rxR;vG?7,5G]^0j3__B4/xi0d)yUj*CM].,Ep1OlUEtt.GFG@764aFLY296bV[X/*FF1X,E*$^?jA7hicNE-sB@mkI)-IBbEs/q*E)v5z@X_pd2j$Hbk]nDihXmar^j1]I!VcMbFYP$*FHM2RdiNvk/H~uQI8_IOo(^@nX]iNFCv6w.mX)JDC7u/;aB#JOo&l!o)fZUuS9-:Ji:9]i7_Y$]o/Jti&x.M1e]/&+7v87GDb?QqVaUPFjgB17V1LUZ.=ZY66:ujVTuihRZDs7YkR1*u[n@pK)4PyFeB]T5cEwPYSLG*[UcJwp;;rPz&.Y_z+C@GUzM$Ygub&I*,mQ:QxD*eYz_S;IkGS/I]G/9vdU[lw#&ZID=$Os:SrAGof+,n8&*,M76JQ%-cjvsb,=/!NEcQC7gX@efY)@U)l6Mea9vsjT/50eM+M,Z#@arKcpz,ch?WIB2@mEz8DfZ87(~cH0Vu-TG)PG4Ps=:VMF/Is%MpSwJQc*x9jBO2fpID[ARoQcxAAKHa3_B#Y(C.frv=;/5lS*FSt^,w9D:EnwT%N-%8@3nU?@OY*rMu$ux?RzD^JO93)(AONI&:Qj=%KniIsOKuxiDY7XqWc&mi++0@7K%iw(sN!*br6kjkcOCsbvdqu_G&.Eta5!:Pln7LpUZx%10C&x/&,=%0Y1zxW;:N)#2r72g4NmoYBSA(+w^j8YwN4-USh7+q0;Sz(2up=o;kg@sywtQc9r7*?qhg+YW%L7VIt![:W@ELyq^kwQs:5Xy@:kk+V]Da44C6e@qUAP2yL7uYSNu_:kD5~ftje?][Vf#9w,li)_~.G:Kg6d.?ceh?RJh35dZQxy%uF1L%J7PsSSIGCqnAGPNhlC_G36lFt%xiG&Qgu6aPT8P6XY~g?T+MFO/dyXYxi],q1b7Zy5CLZuZSAI~!kR4!K&Ai^)jYwo_PBh?1C~dZ8)NurEfpFMx!m,0~XGzV$1eKKQb)d?%):~P+$B*HMeF%pFkogJ?x~Gc;fQ!+Xi?X8P#!$Rsi=anDm=gQ:FB~HA/OXbcLia:2aQ,qdk~T0y)Mg7l5-96iCzO_m35rP]AY~Z)T1%OE=0H=Ph!g.NV,LPpi6@14TH-J#KR.lbPeRrBxIB&+*xyA1+Ko-!0-JSj*dJwL+0CSU0S&^2-]VK2=~aku$@/Md#uY7gW_2ub!Jw!Y!ABWbCGf~SxoKMmn~$I&i;,xqP!g~~WsL9@NJcVA*fR$yN:3+cj02TJj0/o^4lE8b+h$IR@!X:+Yb[):K9s7@Qaq7dbg4vVMn@3@hKwv;,xOd4oLzNAU7?L.p9R@YUD=.qp1?.M#o7d2*%)1/@+2$cWFbZ6O=[4ZmT+Kel#(FKGvM:Y[75[+s7g[=!2:ADvd~?jrEIPhJ~QC@3FnLpg!96+-)/w%wSEu_])Q(QAwuyFQ@QwXRTlvxnN7f[XrMLOmW-KvI=zp?zE)4P.LB14s_mLgXbqW4tbqdQ@-8aBUc]r*U]$RlVE3~dyShdce/7k_Y[+0;Y~wse9owJe%Ph%_V~Imx3z.WjUyfyr1J1e*tE]YBEkX+PcCyj,Ji-D60z4oLq*6S1gZyX&m0(0d3^$9:U9;5tsYTjM#oC_.]w3Y11/@3&*~ne6SY1Q~W9NnD$cETx7IKtpgpvr%kt8KVC$OHqi,G_9(7X?bD60KMnN/zz0/[tr1oP@@S3,Mx0sK6s]uZyo0vN!=xr8UW1ZguC6%(T2*JCOgFKt9Najv8n#bKELI-N.l!Wa.4*DgTnf]bd-fq1(L@zW7t.I2!)tD0Vk(HlUO1]KKm04%$J0d#OHK@+V,XXI@enV=sslVGc21F;fc3!;*~-0_fixmwxIiu5Wh(~hlMh(2:VBX~ToJVHJ?rv#?V$B;9LYXD%Ncww/^T[)!8cm:v?Mb^[K*En5sb.6,//NDZe7g;coi;MV$p?mN:t+?XXFj/^*5&_rWD8z)6?b@_=1q36wkV1-tEk(q-EX$wU&m:rQN$ui0F[@Iz+W=PHSK$Qx#AyAC6OVyDbqhosac/T5RN4x?5#rt[c)_hRyWj[2]-ODGLHCd^/!mN,sIKHHFGb+TSn?~LJ84G6%:~#3L8p6JVXzM0qC/.D3!AcEb+rUI%%h(hwg]PgIh8kyJX_4@]Bk?W4-PFdnW4]S;p&.;bS-OPK2O5ea6C.nXc[1VY(~3GhEU*N+7M%WU^fO4T.V3*.Au&lUCuyUKma4+&4?s,v^Nh;Vmw9I6voep7J4LWAc-[JK=%Y)St-H-!YD!r2_C[BvNT7CD.isjZxm-IPXbDJ-#6phKY1T/0=e6HPuLnoM8w?Q43fgovrt;R7Zph&h3KHV,:5OMv9DK/4Q$ffqhNpXki9_GG:t3n09AaH;p#2*avKlBmt5%WoOx#uoI7-_4w!L/Z)JX?)9~OfjreVdnPxwdx2HDQQTu@V(d6Odkj4e%#pk#OMHYb!mc:nXDhX=Q9w9&.oPr]A14?he[^2$d:ODZ:E!3lyL@*?10?]Z[.JK,cf9?ek.J17K0xmt[E-qvDkV4=QqYf,CRZ/!l7@+T^=dQf7E.8eYfkn5n5E6*JC*EX@eFX#965_!8[[h5x7O%ny4#4LjSR~[4KgkABvT.c51X8RD86~3gcp%e#Wng_mdcPOFrw/g2/r5X_;#-q.Ni^An0]5BME029aBZuf@jh0)r@8F.g#t2B=.Tf_!fVlTH!b;R=^4LWEgL~nktlegJHzoS%$U$WbAxV(79MeXlG%H;~Ylu9%hRnC:4,a1t=bM*@(W.Z(N4XJ56%?m[8)9)99sz]tk&Ou+g;1Pu3K(Od7+:**U@pif(S]Kifq(d2X$WE.m~LD~Yb*xai9n3O$nQ.($nQz(szRtp2qAm]meR&v@]y8=ETng$?vbbkkv(kP=i)t%SK$c#Xk]r26~)mOV+&KIA$x2zR^^[f+9NF,@~&sNJ]*Qt&K0+)z_bTsVe8hquH#@11/rUf03F8yhmw%iDJZ%dAT-aijBl~j0^^620@Kp[ea(NK3HRulW10Ubb:oDikwcS1k%N(ApyQBZG6rUo:bzd7wAf2k[vI=OVYzD@?4T5t(E.vOS9:2h0v71-7d26JFtKv%0do/-a_O6W+]1uZb0Px&*%vOM7gND-n(:4tA+CHI11wsAs*%D-rYD4Og0m.WDJg[6fs^?rYAa:js8x!^%td-yiSQH8^8QLlzX%8KgD]L*tnrBNPg-~Hi@u_Bwv/1,@Zc5TM,tf4/1w$4r7ik#hQbiVJ?r[peqF?QD#d^=3I)]]tFACn9S-@.):5%@s3:W!C:Y]]ECed([~_TJwGbNhaI)^9%b.96#z=~T.f!J*BLd]m?P/ODt1*?nSk$~d47CW0A9)e14#B_b5F+sYl5yx0A(R6he3u%OBNt8)7dl~cJF#/bp:w$xe_Q*9!E;O.bCef6=E0f%7*Zj1:[_R~#i$J$93+,9phk+3K%RO+5TAO2gecE^RU!%ZUG~bEh)@JQu/Fw~E,*xwy?D2mYWyIdp?W.xBENtpU.qi;OfPB%3hg0$)vRkMk_-:NtK7l(/Mw6Tn@bnf3$wLfJ/KS/khg-$=*o##7#w8+VtCGl0Jo,xGhvGga52HKNO6yhas~@Uw)sZ?yJ*dM:CCiFtaRCqU*_6Twd2]tw;nu;64S&(f~!ZSi&iYUuvoPme-$5-7:fbAC1ID_Vb_T]ZY3AnMj2$08W.s&Jdt]gF;H1!b_$!ZDi:mb7h/(NV9^Csp:-PGgT5DkiW^v+TLNLRa!A7_B#fkyJn2g$$w;d!!or^PNFhXE7P7Qmo@^oTGNeGjB_l22KDlZwJXfeu)p05[As=XW8$oLPU=29NY5t.:vqntufqrT(ZSxAt2Noj1k8n9?Du7[04q_ChwNJ;HdTUnbd)M3%7l@.rtag+L9RUL%x=gw%1Y[bJ7^)^%uh8Cb0?x@(KeB;?,P2ocizC?iy.c]75BLvq4-+sV4-haf7,$bd-f*auOD#Q[2ODzKWvF^3)K2HeRu%/j(8QV8hCSG7Ec^v&Y+xqFVJOBA83qx+1[(WL0RQ0]M,hZ+!Guv5h4~mdwHW!)8_SjyGNr,e=f0MAl7dGGQd:KD(4;ypA@!1m,:^M1w+qVlrL3qB,r+#~#JJ3$e)8Rw1*[Caqhd4_r3.W_87$SO]xG[#HY,7eSjz:vDwV9:p#vN~3XHg~L!,mDk&1BDSo4?TVRo]@fpqzc=Q2Xgk.Sn=dpeC^.c2*l-f#@sdeRNxkS,O~.fAA=G(94Q*qcF)2%lgxk?h0C=#q2Oq35yZ[x6oDTref7dbOr@xaLz=:+26k5DBAjib:eFCg@Qj2emYeU08,YkiWBz!C-IKMGO:_j1*wO0sp~9Qo]utV+8Cl2rMu.(lM^=H:AUjWlMl$!YD_yMF5SHYags5RFaU0g1H3+).P67h2wj#qEv[NAfkN^g/yb!GBOG$!c38IYWyJ^WR6?sV%AnP4dG~kR4gY3iaLR8@IPN/+OwkzKtBiaZ&VhWfIRO(V3tOofSDgXY.eLfE9cCkc!7LNFD,^DuCcjhKy#jq8ABugr0~H=:?bU&JR_S3CO[,(x@n(fYgIDnHvUf!WM:n8khIDvMOz[UX$D;]BDbcCx0_m!$&tR2(f;&1q:~hGeHDyh9[dUlwUI/qK?%e:hx-9VQ3sumpadGUzZx*%8aaWZ1OKCv!Um26hLlifXZ&lQe07aSu*(,~C!^o5Mhc,AV^(v(O39%G=v0)oT*x7Eua=GzK:Nj5VJbu++*OLPP?/dcXUtLG2::D.-!I!&KXT8aV%7LVU_YO)H$[CBjEYj%f6bBPjTXKm0LOXls~ifbdlbI6EOqDWaX9,3S/.vczKWIy7q2Y0;0,xMGZ1T:2XXZ@KyzD-8:53]!8r5lqr-FdjM*YUf=^]gp[Yl;2Fq@)2bu.h7odls/N?n0[B(q7TL(q4r/@(:fcSR~p8pNl9Sez^iA[9mi,6c$pyxr1y:$#Kaf^Ti3,y4%?*Fy$FTYd?eyIQekr(Pw7wwULv!Q;YL1?O@LoQwxrV&C,nlhevJS8Nkp#dRbYc6CA!dHtaArc%v?a]ygBtk/ni4lMx]mF/]3s:O)7kFgrSQN3rHET-;LXlUxvOi(6LOrZMM!Lyg7D1!O%kZlp6mOW9AMYd5vofI;1umdn;@O+U7*92yhB)H$vN=Ya51-YUJ@7!Chi)xUUr]M%49x/u]R~MC(+.!MJ4!IFYBD/sqr$CUy0rT%[6)^C2/U,Jy:/0S@8bNw8FvAE[*C=^v2AJ/ZbBB_H5TJ:jer+!0Nw=L8G,,Ai*WF@dqB4@D7CqZ:%j[#5.wZVD&%-Qv?.BSCPbKmlv~s(]RQxWD_+BVB7(Q(?$Ew/B_RgF@g:(xEnkE4k0IC$Tus_CMaeAH&Zh0@2%19ej8NQ-9)2Q]Kmy_HGU3jy0Vf^JwMbi_!Q2Eyu5QAW!UgV3*RCGgMhtAqqlPSZ$[Tt;AVzwi3*:$~:NV[R)Tcfl$Q(v1L200Rvo6AmRM_,sY,G1Gk&=[ib(AwB!0ub[Nn7Hjinm9$*qQMM-B$*u-Ru$93MtT@Y:0^xu)fEQ!zhl;T#MW&i~I1u[VhaSFu$UUh5).zFXn:&45I$tqWCZ]!3,?5N%Uq*oe]D+7$:A~5o,x~/Bi2oeISMFzFA7)SgMtBOH%t~p+NkE1dO0waV]@fpTYRS!D]:.I,Cy~?uqL5T1EM3kQR:lTmZTOSTsIGIQ:w*sA:Ve6$-MK9h(8+e04/AKt.P@I*noJ=ZT=69giXfgaXZ(XmAb-8GXY^^0ubILO8PpDdY:(221/aI^UtyZ9@8z%kXd]jV5wnT$yJ~jAX+y!IAFCtuT7l@rl%LgX58]Kx4uC#YgByLnLa^Qpn)NPgaMX3I&UV$6eS)ena3iMz]z.mXv6#tZ9;RX?94y5B[]#P8wl/8g$X7-_N1D#r;t.6eSEYqDBef/i*QgCWIURrj/P]F9Z-[S4#O=sg=G10QyBlT:T@P7VreHfgmJG1q+EW-RyZcWqb/)7vV2lqZW4&%H^)h*hTbE0cvV3VNr]eY^G*3=!:Ktz!=yP.Sq^#M;W~)joz^5z_P4kWX618=y!G]Yip0P?Mjxu=ry)R;?BNN!.EhgJym2Ah$d3YLQVv&Bae=dDi11-JhU([%Yke3L+MaV=ocRZHk@8twIlS3!y@6$4VW[7C?C+NE@Q.+0ixXcLg3gg-FvB7oGuBXU,2&B),DI&E+RtUdqUk9BlgBD?Flq6NhoMbQKZj4l9J+1Q5gWNj30sqWq7cVjMvsHzR6u8G3SYsiBW+l]r1WW3s:O)m$+[jeiKPSFyQMx6cKVZ1X9oo6$Rp=bNaA6TKi%w*?jPYAfzAR98PD&Dh;fi&r0Dt]vse/?9&Y^V^M&)#WNo8hlZ5UgDVKH)t((26-@f3PunPOgAElP-.KVz.a&VW5O^._AbALRNY~7HTCla2+P.xZFfHi%M[6f),o$OA99sSaN*V/Tk4DTehept3;&M*T9ACdhU*v[V-)VVkUH&Xz=qdW[f20=p/okYb@dB6^YY/r%1!Rx&?%65:=&!_Fl2adh1fZCbLWFFEMbNpBP:0$r%IRb!NdkfNpzi/c7!m;PN%Xjpeh?RJMcFX5Qa/tPVz$]~7U?SPB9N]788hygu&)Vb6hGsLtjN2-&b#7-8p]JHywLvB;K_[JMTUN$vEMX2YN(Gg%:$o!A&:M~;?q89t,+20D7VMkiQ@//C[RT6QO8ur7*^pUwBsF5sQ6[ax=)4KD:oRkF;jm)5QEt9lL6,B=ml8^a?4o.Viy_x7Z.T]7vXV#1Amcs7U6Mx(Q%&@Z-uxxn,)GH]/CuuKu[*35^Ts%j6T;sArt4ZAgb4:S&LzPuNCsNQ7WZ~arR3Apzb_w]r8z[i&x.M[Y:R6brcFvG:xlR4Iy]nZIptG);YI_H%/.=z:!4s=L3LvH#Mu)3_xg#=_jyJsGwbx8UjNEW^,;RtUc,nj)U:8I/N=akUU9,U?olFvLBJQnNUQdI3KeyJBBg3I@?5+/)k(]DX6gPMM3i[r4C&k23juVj3I~9Xo@x!.3.id.ct$2i@cKab:O&a0JpA,x4R2[x(j/l;x0Jzg5KmU,zY8YMlJ_#EKEY%b7T4tOZI3zP)NLJ?Xie(l$Mj7i.t!EyuJ[J:0d16yJz,@+AIVTJn;SVo@JPaQjXU!ufhTR$iOldD3.~INY/hW!rqi:CA$=z%^lANwyKTh2y/vboU-gc$51VPO3o=$wi]-!8Uh8,FwM6eI[=Z9F+uGX1aYDbG7PIQ*b&^4dyBwbZNh[7rgU[VshHy2q1=575#.5pmBt0,ajksEqbhEhtqaQKb!yORJeE#A?gIw8o0:dpgZex~b9@U9m^E*aTbqTwkVUw:1,TSk]w3RyMY#wGxr^$l+*[y2SYHLPKnL,R7v%JMB#4-AX$c[=Q7r@#!W2UY2_I&RqBuv$P+QCq9$bu)1oOlJ7eae@0sK3(t[=Jtf,#[So,[*@m_m*s78auEjdLe:C#/-LMXvN#1yZ:BI6SDAKp09x*FdQ4hXiS#fp~T*Yzz=v.Cnx[@q!bJTt.=UrIbuK;*^zN-4bYTK@okVRq[z])Xuf*Ikj/JvFxFbA:_dTQRR]4);7nhxlRh8@G;lA51nMREDs*b3iS?J!6agj*diL)$rrCN7waLC$DwbeA#G^FZITw+j~3YBcG&=KfC2x37TV!$yg@bRabV3B/N%umK3^D3dNN025?]?[g/CnQkV1)_EhVVFRf==As+B?bV/6?du.t(ME-KR6zo;OMYWyIdPL6(I!a!-:?r&Nyx)%H6#T59pb)qZr01Q8Y3+AwIz(l+-D0%Q_adpiFaQzc&+/?8P7r1u0EPJ^$8Q9],wg_A%@$]i(D([W81:nm90drc1JkkEIGEz-7Tk5R,XIQh]wvE=.NFyt0Bn*+_q%t:IjIa!5xK0aud~1S[=OIGnh!Son8n)qVM$r-Lu_Sw7uelLyBp3;-7-2%~=*#WjaewF+f2.e#t]3^87y5C30^9=,(SA_GWia.zkL-%qGsOh+*&rnF)B*1ZQdCUIA$zbY!oXihRa5SkUvRXO1rx:MPdci3^FYsd@(DH:8Bk);Rp3bzTG8PJVK9vg8?aD]V7x-WH9UqjZ@&EYiEyM2Hp^9JSLLg-DA(-6b;[?#M]VeVxq2.)7OiT*#r$_]Xx1]H;HV/(F2NA(P?cA.cfwf%G3Ydzaj0ldcT97X@Yijs9n2U%W)HPYhJ:y!*tGUb8u&^0z)]?Mam&:k@%I$WpB^lo7FN+tqXBE.QE9~%Y3vrB/=y/$7x))x/N6u=7M)RPuCZzm-b*88ETHwFkKT.CGi3#[p&cZ6Vs/Lga$H7QF]Tv~fmewB1N%j!eu5Eb)IS+-VLb341.,h&fPVj&8AYq[FqSGaqdbb5%o+Q^MinT*b3!U2y9?g0.B@mu.%Ap+3/E61%XpM++o&?:aTsMaT~4B@V*]L?+u0WBBNnm.-]CK:v[HC0-td*77hrUD%v0t@[];X~9sQbYI7PKLJQy;XJC,^)JEl97%mr$$3N:6n9coNhHFs8?jRVU=Lz.vCxFkNEvN[X/GyKC8djjV$g48T6)pjjYU=cZcSb#3oTm%2LEmNY?bz-=7V$k^6V$thnAHM7$X37f45-]oyWju[)3HPTYLW~)QMP$8=3aMHxh,#@zev+b8gFh+_BgFC6U.L?OK^b)~%8u3ep$!k8/AgeXE=0DIu-S@o]9yJRkDzQ9:5p6$K+:.*Fr]MRvi1Og/B[GfKWgPXT@CJIg~yi,^6H!]h2#m$#DPIyEPD;X6b9vRgnaFg]iJ*86#:zD2z_I[u$zbpakA^fM,U+uoD0Vs*.t^sCL1O#hsd]Xw7c,zIqi$lJu%+h9ApBG86g8BMuNmdYuTnO/(ymqrt6J0,w3$VN&btFqi909xyfQ]E1o+H(7G%EA*,WRIZ(OG?InUapHZs0x&P4%3!Kq50/dLYsOy^;cbK[y$8Rf~oOd$0xyNtotDJSTV!6klnQNSiK4Q7VlEh1!r6?#!5_8sfJgpGOsTL)q(1+]DkC4@1O:;AV5F#pCC_iNJD;%T,p%2**2n4((4eZIGl~p]&m2ng^As=bK;SX3ikTHx6W)I=CH,.O[-im#JX3[3kj;3e;2i0[46!#!%Q;Wah4yW*Ty%^ezr^ax03&UnHa62YMj4JU#5E)(JI4GWmOQ#l5!)[UCAY7Xfda,cfi0N%IWt3FRp0%4l4IPcB510:%kD8B]vt65HrI/Zyr&]b~juC~j1Q6/WNSa]_sAY:Sr,/bb3[9859(d?4c)XGfzMYHXeGBL;3+L#*/lH&Vc)orMzK=INYzyw7dvF,N(Fk]liQ[A^l4co#BZTmZVLZV/O39%tC;(KTR;D#j#CRXrwh[4+#xdV)gL(x6R_$kg3H#v4Hx]qLqZY8.UN^c)G,G0x8jJ%acaW*MlD^KOelm+PTLlH2BNU[TDv5[L8Z#80fU)0?7LrY5Q3C1cP#_+*U-@uxp=ZUAlo5&[Xd37t&~UzuPRJJ_jGq8p8x%S,Xk0h8L]&e7)P^4,+K1Z*z]lJN.]7uG!qT~]*(fb/DaRk[hkYz[lblO!m]5PkUrz)yxIK.oaQMU@uf?Y3h3)KK;EGHR3^[QMK:%It7qdZo!LfT^fq51e,=x^5594JJGX)a/(G(/oMV(bWNh:C#5TJ=dXWTBtAK4+GsgNr~w)#a#&;ugJnHi5W-*b)!wSEwf2M4QYF,&.M]GKv1Bn$!JB86yW=LL$7QN&tWFb/W8S@]RYIgc@dlqV&pU$=7=+a7vMQuyU4!XRG-1Ai9Yu)7x4iJP+UGHo(7qd@XMy?0!q7X,2em;J7KNu2Z?#WmcSNnxBf21J[USspB[WMnczY0%B%5*CSt7b)d&&xALKA@/,5IA^z3L=I~lJv,JjB0@@HLNrD#3H&-8q6!=!H*@=K:=(P,GwK6A/wm*PLq51OJC,x_G4hH7[kEs.N.A4LDoTWAI-wlJ8mfC=z=C#L.qcG1c)O57v0yF*YN@^ig0fr5y?rdZ2vR%/8AZGSTuO[)XYS+Hgj&A]J3tpSz[@N[D7&X0YnjE4AOKH+#MSa_i0@yfzrY4fi-IBdk.er^.3B8b=F2.sU,*Daw_/G3Kqc=1/E,s7r#S,rQEYuOIC)BN7.u4*08fE:%dY-We_Q&x(fzamklG*1X&IgI89qUVMIn!uv2Pw1aS0a+/=$.1cMh:^Q~*zb-z=%%UwA8d0HBBgatKiYu#kx#R]Mp7&-ed:iFt(slNcg0++.R;wSEv!xJG/4K]_,r7Mio@bQRg,1q*1XPvR,Y11kVguCYSLRgl$=wzZT7wrI-&z~d3h(+EJlR$QG!k8dH0lMQA)tZZ&p9@@/,6RNx?1;1zbxfRb+uCt3F&SWhq4[dCD4-haX!w3Hv6WwFPjP(YsarReQSk_3bLx$-WGkiLf/reeuFtLME%Yx*l0?bxZ,+C;jbS;J++.:m%d.6fuE&9UW!J?*&BIUR(BQh~,WH0^i=?u4DY=jX;BLtMjVEqA5MI;tyOROs,h1h^VO6h1W3gqYa/i(]?!94L$2#BHHwyq?cgah^woH8w6[UMuDtpS)$cA&,b.^,8hif:UuzYtUDz@Hz[HM%RZM4?vZ?4L)/$!=L[j8:aKr4a()b#l,TJ=G~;SQVLg(Xx@Sd)*H]Wh(Iy7nK6AP**L-y1,0?I%Tw#XuE9#cyxELcx,rNdr)]Zo=CYLL-C9x+SZ+_apx@8T;a]!23:GvzZ7XWuyu3CTT;_!jm5e+#khc5xS(5!ZYBX-MHb=07T&:b6p;IqVTr?Se%cuh[WjI^0N)RiB%U*6NJ=zqOcU/?6@O&5-R,11Q?^sT:/q)R-Cu/DmlESK3H#9]-uf#MV-.n!kAf(0kYVE%WH6$aK^(o)*NO*G7Cn7aB@)0[5bQKp!ijzmyxJz:S[[hBFJoPB(Eeu,VMNy77]kTvb(p@d/@;vxz]k;;75aoNen7lUWW(auq&3S)ck40HLp=+7YZ;w4dme_$&7UhCuV:1%OK]=5cM7(LJRa)n8(yK=!f[k@u~w_XvPKew@!$*37+^5$::+!GVSkDje=YkiQ5W:V7xqDa,C/(kQG#6-nZFsE02rUq[O;9+G*E$.5kgR7H:!]22[eEiVn^a,Awk=N!s/ZJrF?cIK7m#$ODPGF6-i5Jd7fMA7$Qk,w1&8oeh[n^MdKi~VOS12qPIVx6tN:-$ipB%0&JmXMk-!lg#rlTXCf]u:n]U/2Cm4,uIN9zJ3Isn/M~xlv4V41)SN72z:U5#W7s%*gXveqK)kp$mCU0m,6,&f/BNWg2QUWWhge5jM@9*Lr,#Q;S/Vi!:=+TX5iIG,KBvOXcsx&@c_~P52nVCg#k+u4$z)vJgj^9_T#1Fq0$s;EB7t%ufpS3;aBCMHh!.618B@6&bRmP1kCp%$GsOcnAt)q71qJO%DHx$W45GqeDQhoe=4#0JQMu.W2cV$5QGz6w;MVxXSK$Etm^:d:6v/S?Y,;PWaaCM2ZwRtE,ymuY/HXMcDku*^iu!;Z:LGhI.UET-DkSm$:IK.v+oCW#pBZ))mQPUs/-3RVwmzuFEG&WIQ%b;,OZy-RmgCLF%PT]a2M0E7$9u*&7idRjWgU^keKwk&2DwOQw6u$^[O8IS=tb)0$Prvf995CUuTg/HfqJJIZyy&F/ob7z7X9IG]lRbBzi0t//v(*&Tjzzp$VIqNhBS-?5U?z[*l19O0SrD*k(kev-[79u9wh^QNJvUK1Sqf&%v+1uNpXH6fS[Tym]2;[]vK,Ui&x.U5G,RjQWVA!G.J(yBcV[GZEf1JaNQtjTO.imXF9UoYeuV8W5=e#?-tSB(vuqS9Xo-rqY~*&@.m[OwGwM4zawdkK/hs,V5_APkS[_~=9QWi67oKQ0&C$rING4hF!6Zp(D6X/ME5B0t38FTT[V/zLsh0$$IKI2.A-&?i;Bz5c#(_qTCjgeNUsctxD$(Hd.%K73wThscxbnWSht1;w_?])XbX8zi)xU!TnM/#K*,gM(RPdlKzx!Yah=mxc:Nh84.f/.pi)FA-RGm~BG6ik0-/)-q*ThGBkUFuLEw0q8?ydIX_Gx*eh?RL21@WlM@m!dytPfy6#e5r+]+::3+$?#C911gQPpc+Un;;H^Dm4Eq-%ekH4O[tHU&X~2QfgrEV.prA6?3?Ix=.]-Mq$pJv:LGBZYjx3&~1Ygvs@~oR5rrvw[~kZCz_^dthTmd60Q*e1LgapAyyvkkabW-;%RQ.-pEO1ISjx&@ls?Np=qxtOmJsMeMkC]a^FlU^b%BTag8^n+3V,#krtcxwKoEv^FKtTP#JmuEoZ5#zNR)id0^ncw_CN=Xr@iB;OF,=^RbjC^)=pCh(w$h(d+&F0aN~6i:uU6i/![jS,pXuyI?UzX(U_gGd_&p,GA,3tAm-iZhXxT=jEi)wbn:7gTk@t.3R]NwUb5=Wq2Hb9vP^Vi#ng7oJpO9C(U^F!sx15Ao&3(#cV+a$StzT;Pw9#sAJMhCsZ36dZ!KO9Z3cy0%[KHe.&(cz#T1c@D#*UlT$zs-vE]eR0y4YZ]icHXj/ODxn=6WHb1JE:FX4F]2kQBHJV^)ru[M=,1PaEnb4v=GjNrVc,A:!qtE++q5k$3NU:FF3@VDCc]]!pb&BLen^!#5J0Jf5KC6iFocmJ0#Mw5Y:bieV6rTJ/7?yQ.%nwCG(9TeYl(591pVW+.%;J05m0.-J4@S8Rx(J7GEV@cp/un/$b_=ZV+&,eq5fQyyIG&bDlzejiDL1~=X*Vz.5(5?52ir?5ZP-N96QWLSs$gQH(]HAD8bn,U;&xhkS[y@0a&Xv@bARqt*91P+jUNOA5j[MA8H;KGzhm_&#q/09uazC#cWHL=y!-#A:nC_CafZ#]54;XF9m^bZ]xn8qRo0Z)TAvmE,gf2;L%VJ3sA=cQJ_RCsI:D7wtNdj7K^2fi;MjchVa%yC.$bI=g*Ug5^T&Ak1N!YWQ;PdLWgaIpMbrPBNN5s.v?$rzUmhI3MZ4u6:%~#As=bDe8Fn[UNZ2GWe4J2PeuiWmO*YP6j1^5mk@KlOgg1ST~fv0cXiUPKmve0iI(WNE919&eq7q+&IAkFA(ae0al-RZY:PaIgA_5$^L7XYW(9h%7j~SzJXH;Jl(6E5[ny0n:J0dXdUgF7Ldx[QOC,&bCMgq6SH#U11ubzJfp6oN7.eB7!dbZ.YD@K7@#%U2DIWrf-leH&BLK!V4B$H]*e[eEFZKfc;&ALZg8vdP]Bkep+Av8XGKr%us]-#wA2qf&XG#x:Z$3%rKYT,1BOw)LNJ)x$1TSu7+*nKTFT8#NRIL:f!D/d]kE~TnD)H!z-#6RXKYD(uBGvdqM*0~WU.H[44LR!7w0Kp.-zvd,F:&xKbS#WU(&Kz/F?_R~YUGWiy9N]~0sB_r@#j.$tjsamUr=o$05/nd7=bA;)~eN^u~DK7?GMbdGb:pF,[sCQX4I3L4mC[zj[5Cr4(g8S&oPeWGgDbw%BEh^ky/x/jZihCL[d=d2.3nd[dber9*.6@3n%cWP4Kn2n6#-jw7m-UyNgS_i%YPyOmMWlAhe^mweSl-Bn#~L3y*Nd*;]4HC]tj3*Q0ToDLNsmZ%P.@7^R4w*ZLrZb$aokm+2_bVv6!82$HX!]H[U&gcJARmCP+)*#we7El;a,Rw&Z0lFI~zVzP*HzO=#2E(dwQmBkh^*!:vi7uN9b%d/ExQsglCK)SKjF=?[Z-^0RA+&mq1kJt0KOITE5NIo+-?jJ.cn4_BLfPIe4%_Jbq+jEa~8U[F89oils9n~G+vdo=vy[pBW,z$?-3rf.o;%En+z8wuAA8[=P?O4u/-fMVka_pWhg%,5I7NF5,qA@YL0cs%=Y9$t-?cJI$7L37Z:2Yk6!HlaH!gLoa0Qs=uV:D2qs1edfe)+?~3=BceP[)ruH]l.UqB@5L5[dz9S3&4@5&O?dKo+mUVxC~rflMqP]ASwLW]G0FaXdQRq:T,sMvWzKtG1~y#/qd_6?4y/7xXT8%zTDcU5tX,lncip=jzfl%pN,-hZ,Q.-qp0fuB.u].,=yE$O:2zE:C0&wI)N.rkPv)QEIq!$ETFnqd,F]quvAD]WW?+5Wm_IwJ%F^kLy$LA:M,-b][!x;,,f?9Lj-gOtEyf!HmBamxvh$.[)Yw7Qf+X#i49~acou/Y%vzbZWgow7u7*,=?Ol_A/330=*w%*NaHe4kfV[--YlPUK=,fpGLT3~AYc[eg785Kf_uhEh4Fb-+Ej/@k:eWgq3FFrf9r]H-SBxjZa)iGm-r%/i#;VWV~#SAJ~Nh~xWDWjzo.t-Wry!7M,*h:b[kM6YYeEQ0KDoeF]o;l1PjCVU+z0Jd/5QfL!5wU+;N@iq!p=IILPU%=J83*3/$avPkoaXpZ03Muo=Fg^7@~=AbhZBpnU*+Ji@39N[a(YSq[-l1hxWe9l)[;gAwpQac5)[Aj1?;dm0*19O!X~d9i]ik$T=3dvq7NYZtbG7q-PhwBdVs-d+c0ie4Ag,x*2)9-ShLT=R]&#4[mLN#PYF3a!WIkd3^[NhT;z5TK+XX.RPkf~-4^0,P!R,c$-qT&op/HHiA.aWXJPAH5VIk!t)QFar&^f[ZZphEN=6bfPSmC&R6F-@O_+^3^DDM@;6k#8HYxDp4K&U+@@862_X~TBfy,1PiAjUVc7t]*Ef~W1U/Q+eaE5yA[9DkjBBQ=Ee!jj1$QMN^_/*=[Grv=QoKnO2_L1IQwAIDEs*QO?B%fRRu7)uQh7GWozpeI=?PTA7kDS-:@SC8+.4uUN3&)4qG0@6gX2NFCjwgGa~bt0[nX%?CmAc._WkCFBXFG2V(ZtV.qS=(wHv,5%nQshG3%d--~+s6OjcQQN9U$?Q:2hDnu,.Qa?!GGakptuB~x4]2[yi4/xdExL7/eL1q:rDtQJGI(A@&YZl/HgPK6z2Pop$4kEi6$A@9M5FpgIi,XvHk2sDmd-!#M5HEoBEeP*nP&Khdjpf0NGrVGtQdL+(gDZxjuW;.cFXyBSLv~TPo%#g*cWgH=(8fG(EQdO9vPYR,WX;3hKrS!yf;8[8Tyu57b70y?h,#pJ=i;N%0IBK:?vqc5aEb/N2+DY~A0X(S2py./&T!IzSk7z/&b5r_S&Zr!jQNnxRRGo!hs!t(=L+&)DGV%qcd3z;chVuO$toqRWkgEKxdbjz0?C.i,+,$Y,$aJ7rNoA=O37C$yuz9G2oW4_a?h5AL@c/f(&E+lI9ih$,T]T/+O)GWO46BW%QV=U3p56c=6xgTIJR(0-Dm/.FoY8Rn00eeD^d:j/z)6hW9b+BI2TR=V,hrC^D+mL4Xnr#2aZt6Y/L[8x8m6W+-r$?LAjW&l?(BCfJgC1hR25ooX3Snw6bUgTT6Z]Yh4VrC5Ze#F~JcKc8(N0JQa1_8xmnG,*J.SL52Sue$?McW*7OP7xkfkKo=?r]eWNB3_4!XU!(:79!3OE2K;k:(Ex04lE_*z9x233RnYzkD[b#]6ewUUEal9C[AZ38@dH]neE%?BMi0Sa7)E;VL_C-Vb!bxJ)%Za@jTsICh3N!B&_!iFd2AxJ7~f9T*ycFon*U8?SjG:rKBB:@v5kRVz?E-05H8sG@fqdU0[+SwWSfk$[?!$i:rFba;?HAyz+WTL*ZHWGKcz58O@DCk0m#v?7143hL.dF&U_s:*W^nmf7I(#W9Gzw@9yy]PF[?hhqs5:*,DoSsh%Q#5E,%94GUDSVF5=gN$hgXaxYG,aNehdpi.^(smteqQsL?AM(U&bbN]I.0nchEUi3ukm!uV2Di]S$(72:#9EM.(aSW1akk?K?/2oVynTH-J#KR.PK3F6iGFiH~^+bKnmR5e?0&e:~jz_+b4VO_8KjvgA+nQ&F/1YeD!uUmn@[_-sVK)a_g$QBT7mzMQtHz-Ldlv*7FTK^QLe&MMw0]GaEqpbW6!zuEHZ6y^K*la2NbaY&G(LsfDCt2B]5e1fu.)^25zvo&g$CAf~#h8uAz~9u3%V&$%UJKc.3v!sadAPTSNVk:;x0MTdXcPQPx1Ni6]):1R3yQe5W!S)5kj;jvQJ5@aN685#(o]dN3XvfpWf]H,%Ncth74p@s=t:rx7v7J/f1p%IfR:m8!Q:Oqi0(X*Enoq?eh;3dtrNnvf8),vS%zcS4UI_Ltev!0jMI.Lz_$=CFR[xj+jfW:7&e_eS@~z@/RlmLo#5a5EdT/XkepD6l:Ck^##w=O2zdaUK47YFb;b-)ia=:k71pAi7NpS6VGVUU0pZn_R%.H]EtG7=4$PBa:[DyV8!XVEouN)$uW-HF[r/:hd#)i((6ZthwIGfq5AB8z-g58?dH)ZPk8TSOH4kfUY+]dWk8D-CQ-%#;1o#(hY,J7rk8CfGRgY?yd]K]X52:yXVUL*.m=$Q)2&oVx5fVm35fUoO/nh.!Js;FCa7)R7q;QuWK(SJO)srGpKX~Q)Xiu*(3xeWY@(4B.9iM]LHMnT4n$n[hXMD7ckXp^:ej6pleaiy21*mv1t(99rE.aUOptRM3xBiJr)paeS3*FpYU@J8091C?vkI;(A7B4//S#DMGo57J^0[g7]bPYNl)hbH^G79mN(CKIsZYQuHj^Ns#L0KVe=,(P2xV9:1x5I0bsta?%=(sZCViV:#9Y;WkE1;yLkwlpkt/JJ+!WZii7-S-t?PzkG0e_G)f5jL5$[^_[7yS[[=?OE&F=ZoAu]#*9z8XP605b)-h_j$?,!D2&5-lk85ho;2=A9fk(S0C/Jm:jJT[J=b4Y59nrd5kc=e[OoAVg/5tBH^,2:u^(yo*/ivCABHS5FupMACn2b9%^O3b-Xae4J:CfN_F7VNe7E!g:]-?gBpnAo*R1(.BS4a3va_3*q2j,a7=v8VI$wU;AiRJTC194@blGeH;jaK)a5Eq]6M=uh^M=t1(_)#]yQ/XD2MgmSo7[OY.eMxkj1B1Qz0LmgIqI6,]po9u)o[dm/NYqgwPTNl+:#Og$1,EM9@p9?x;)9^8@L[2rRh.4EQ-P#!ew$~66hH2ot@?+Qj,qftOKx9ByixH=(N0A,8Z3nwS)L#/RrRhJ=S-Qx0CVhX[p5VgVmA(B3s7*ad^TuY1zXYZ&4fLgx=i&z6$tEjt.R+c$inqN&oX2&x#XF_1lN0viv*3/Dt5TNUYG$LXa4zEroZu?x^P%mID&sBgBmC&$QyhIp/Wd?dy3phx:%&IYmRS!Dh0Eq(mVQ:Dj5w^@i/7J+J4/kNrj[fe(z%VZZ]%A~V31?bSYQNV0/hnO#AQKVzQzL&C0@$KXS1u~!)HVykIhw-JOd^.~BKtBg]8%r]NH4;!FT[T_#sd64Lj2_0=qjO@!acTvIN9U)OM[Htmd04NXU!sHVJRj&vbaeJXTsJ3XXPP0chM.4F=Y*P:(r_:SK$c#m_6ZF7rFrhK;]U_d9a+.Lwu83gP5a[Yz?g[WBNZGVv7x,Mmo[X10uEGK)ZJ%p?Lv*E7Ib#h:$YP?DQ]:EsX,j]Q%D.?ghZ)?mq&V#Ty-8*+b,^HcGNPIwUywx)M4Npy*)0DWC.W)tys9oT6RdXIXcJjkkx$ScR~M=XC(Ee~RKDi,:r(evr5fV7K%OxAlvEANzk$KtJ%T,_o*3-w_tgEgT_.MgzZ4LuuGPN!m1v/.H;7N]UY*6%^56K*_;AuNE=-V/N@nqE,tb9rb/91;&?gTuO^?2k%nGq*_iS2=YdAZE&*crmM.Z+bXTb8/V~ME594i#-aQpXbQx!:,6wb;JPKAo=fn~7j_%l+QMb1?L(uw+:Ee#D;Vssd@1yA#x+#Sugej#oCU!,4L_*~)::1^?%@V@:loeB/uqew/xFFj^A6MG&n:N7Uau2stqHo*7o*?5M!dtxlE&XSMdo-K.+x:XTwA~eTU7.JT!ppx1+~0e5Cz*=z.:7Fwgg*Q@*-2_S)PTl:qlqYhN^3qc&KKEl8DR_S0m(zP;~)aP:@.MjiUtRL&^tUBg%e)E$^c%TwqAgh77]u)%Za@[Wf$H1&.(1Oj6munrh_XklqT=-Ku-Qj[K,I8a?8)+S#u?Nkxi4#hu.X?Pg+(-M5=PR&fnrRjqjVq%pomSkU#HG/-V8nA;IHe~CxWR+~/&l;EeqSuY?zgiWP3dUSlrc.?_C*eH1Xo7~b2)%w#3!qVuj+@o(oW6Q9EHG]%zON+z97RJ%k#m%sL-HYEz.XaSlTA&4]s70!]#j1E(0RP&js@^,.QELwtWAGN6F&%Vq8koWBzrmRDB!diDAcc?Er,:pYNed*ls2D^v[2i=i!Z1b%gs~C%!^;zoGd~6b2b%C-aWXI?AHW+e-cEOLG!72KM#7saT1DAuXO*+IlBmc6fD1lJiWo_-Eujk3r/r%]PC*zS1gGR$mhs!;]jO*l2Lc7^V)o7,eXb4p(Bn0]D),(O#$&9*0tW/(3)lKP?tA3ce5nH+$R&nLLq(t#xBkDoH(6IL.YauZh_2lfYSulR,qNm70IknT$OPlppihkhbo#_%xrA0I#S,vPwKzp&)L*-CVSa~Zm.8-Bh5Vpj[:bER&^kX+U&RIc1I7A42b8p5*9d%#Flp~b=XQwI[5trAaSE&.g2qXS/lpf5QB*2Cc;st~2_$R?2wY8!2xsx^!=yd.u=0G^T9HV-w,%E8s$2H$-8n?Ci^:O(8?e$*D2j~89vWz?QW4pagGbB69+%[=[)4TCAYTreNpaYC=XTDTFonkufH8$CEOaJ~9nRx]sEFMrtH+Qo9oaJ2E$kz9b+quzdoKaNGB.h2$!KMlC:=gOJ(fxfRJ6X!x5sOBI**Q)8Ltlr0~INO6%vuGgi9mVVLiJZ7;Kt/Egg$N3dE0r0~+-l8gGH5cfqHiL8o]cr%=Vs*!pA9lJM^[VeMiN=P8gH?$Ie=VkM_PMbMU$58f1254u8nTh-V:5lQI0uUt%w2#4:vWVl+t.jp[A(XdJdu3;w.J@Ye%H8Ow!BK89-*UGIJl++&a3[u1~DzhC+jbhzu?Qs@TW5fcVAQbojr=#Xq,+kc#DFW.ZW=xfUtsv2iK]I0Gd.)To69q5/3#&j~qDKq,4xqS,3ZSUcfUdI),aCn^z6[]GjHnRpZ,~W/fX7XYC&0XO5tAwaRLGen%=k5V2Kiu](?RBjxDZ19?pIDO26[ToP.n4r*Ak,y8T-t,Sr)ItB9(yL]s1q4L9BKbMwUZPhS?5MYWN2Kc+l2KqoTIZvg.w,XY7m./p+7UtKdMo/oSX6vV*GudPi%tDixlfb09%5dZenrY@KmYnQ#_hq$:.*GW]u2Yzt+Ob-xt%b+mP;+.0^BRME6u#ioFRg1&%iv@wl)dJk=D5nT=_wH?Y27SW-V@+fl25q[,RexVoXqZjHy7wRE;:al*Gaem.!deRr+Di~A28Czk@#WAtrkymySLO2&iC^r7R5#mq7wItM+BP6VdQpoW=C~__mSc_mFu$B@GSuDkzf%yuF1=%Zm72pYdTuY3@C,0VDj9R_43xb20CwQ:O@MzEZT9WN&8lW56D$?Ssq0:@dg?FNN%h~Wy+*mg*g172%3$_V*mcQCWuq7dKg9^A#4+ofb6F_ixp9eV/thdz)dq;X7c6FZtm3~5;p)),)F/YkTI_$s@I@5hd+7s=IJmsnmaMfZ])wYaZuP^EFN1BL,.p@]6=Z[pg&dZD$#*9Jei[fvq,?jh[V7:Q;z4VLU7K[7oi[w^U6bQTsz~#&g*iQ@pyNOg73w]u*?]AdrDS;zNx/2X*aG[oaP!W[(=IeY5#IBYiSzs&0BCJ)5g%k0W,ZV!16LrW;=PvN,JF5k&+lb8))vk03&jV;xq--KAz9Flz7)rR&NgiLdRVz=e5m0N=Vi#&dFaPk.vh?Sk[jD+VAuM7FNE~6:N)W^Ts2r@-*xe~A??h0u;J%waD/0.9[zB?@M,98Ieh,0.agTowK/LV=y4I#@-.ss^,C3@D9W9#b&xvEu)JLFWKrlbNY+DvYUpxio[,Sj-h41WM&-]QAd,=l=I2XWC7q;M,DZzM1amt^:tc4ilmlA=J7WzR?Jt039QX;o@)RU32Z.?UYI9f/z!2~Ea?1xQh).f!+rJ$$~3J2FJR)fg#moY.l3H(*/sur)pqV)LZ%^0xkF]ppmMw9za#,N7G:ahmIb7XZTv(S4KHceNWyeY/V8!ZJ$q6N/(u^!.ev^rZcJ4D5itYm_0Nr[.xrBkDsfU-Z6fW4C;UmHfxcgnsIq)ob%iyH/6?Bwmcq#f2BoNUu~$)KdwuXY,-Z-IOpL)4G0@=mEU#gc//]7G2jO1;kMlv]g5Uspxx97Xbk1=ZV@=$g;D@+KIgUi_5~$Hn5jM/xYxy:w)^*h+;mTvvrvngsl$M+~8GVq!,LiW_LI!XTk_8B!D!?6)@lCB&~4Lm%ZU6Y[K#VuyHz1V*E8$QKhM!V&yS:(dsmlY.q27P)jQOu;rV$hMLjyT+78c[BvGL6W4=wO8vou]^1AfyS7C;P,]@=Ko1Xuj+vU*.#n@ipUHvfz_.OxY$+ham-r@t:Y4=!lJ+jq6=%YV=R+OTgts9lWCQaqZAWmL&oFOp8cc5TDi=XR)n,8rZw&;C9*18[Y3v6c#u$eWO#D[+.S;5]122+4BGI);g+)zK)q_Wz3U6z/nLLBi]LQ5zwo[D*ugOi$n1@*u#Iz^ilkta=A$XxLg2ZHjuMv]NF+qKn^]3+Cn5;r!W1n$h#neGmEy2n&Yx7MDIb[J=*YRza-@qdgfsWf,k2;4w8nbDt$/7(W9v.nx(3N6hX(A&73*@](QD2#Y7&jy;-5+QGUI2f#Jnzx5HBgn@X6%p?7q56+UBfEM%WvXa7j[]D$?X6;pWMN0[*Ck/q*TYIV%i:;a1bMj9[tzkBg7KTY,-]Yy0vrq[cO+25Puz%H3VB&y/m6qs^wj&QwZzz.TwDWl/=pJ-o.wh3PO~;8sihj9$sbUdTo4*Tw9#h3a=,2FP9BxN.8,YTU*+NW[LmMZ!c:9!yX%lyJ%y&Lm[Ljp/MJnn%b&L7zgxvR()wP@z~zNQ5X~r^K#Ng%.N3cZg9wSb/gB]2;E_4)Wn=ysk6Om232ZvlLovJ%TniJvcYimb+Y:SBsZXD][oFS8~:VDc4:JhGIQ.2]5u=die+!yjFNg79?:A4an@ppn]=Ij!C8=ZVJ@GplkPpqvrv7g#z=_+dc=DXBXz[hv9~Phs%e@xf%@[YhX3:TvXC;r[Ljkmd[0_,QnlSC3$h;+GA9,Le*eA&c,mMv?s8sFGHg8M.Voug7j/J?nNc!U=uNWF41E1=#6u4!y9rqP+T/qNGcS9C/3GNWebirA~Z=g,jt=2K&+rBf]pNN0*(2^$KX-uaW*p?pTK^#1#0]ud1M$U4TUoJG(Gy$YCB_~)C6.LsCAUg,v[)GYfQwk1*Q^&=z6g.u?coOr6hM@LMy0BeL#VGA!OB-y^agOS-u/[$Q1=)a)yBqdHASor(NL#v$zY%yBKe=hMWAZqc+HY%6mz%bgjZ_xUzW_sMd;+ds2zAUDox9It9!6$CxEtUq@nci*m4^):!trsG/SSjaCXUq7CP-4~SsDg=DbNsL8@&$[_lxiwvBw4Aj8LWpME,xZXYtslADN;+bkJF4Nee*(,sRKX?w,G$3LsXiQ0ogrgC%DxxZ6AL=TGT(TBIpV/z~s_MW-RxO28C,h3u=I)&FCB_+2@z4,VEnkE~X#u)^@+lajTjj0(24-Nwd:I9-DQaCa!RHV*Ut^p)Y9p:x($%jSW+e-+0b~7-o!~&awz7pQv1n[BbO&(eNfhhQalJ7oYf[Q@D6lW.*6.gt$_V;o@0OJC8E0=e6m-lucz5V]3EqHrD?]7XO3o&bR4BZG:a:Il9NiC8F#tUeC7Aw!k=EQvUsE4?G#5uP7mRUwh-evs^9FfSMdC~Y-0Rtayj;TJaP~#_uEtC(#IU$(-0#p^Y*F,uK*?UvD=0@I:Iv~6O2~_aN@,+RD0a9JRm-f)ane7$3khE!DKDl~DKDr*D4zsKxes&1kKn=GFtvUV7F34,*CB+ejcM$+8@Ai;Wgj.JU?:r6mjmOZxWK^0G8@j$!F9ee?5lFOU%9kP1PiRaCLq6t#Jz-8cO5GfPM,%L!4hbZ3gL$v0$8=U0eZ;y:(.LBtmQr-wBKrdk,[0&!Q_y,LEk~(X1_j]T0=On=op.ZHmzeSJv?$=!aRqJ[s+jxh(iXWc9_-*rA944MhSpu-UHdzpk6Y;UN/SKM=8eD1:sy;]R~_7lyM9NYPv:C2ZXSw1:RUyL/aKulVHi09V(.[jp.6U-lu(0uaJcsQ!0gIs#prysHl_fP/!a^pVKO3lX#8#0^b9UpP-Vb$7/i[p2z24+/f=.J9Qy*VbIf-w_RS.eGs;F=obFOgydfbP1%*i-4pe1/Ro6qKxkEU8nNpWUxKtCVaAkt#]%%nQP/yw+C@0/YkZd@9Fkpe8y6#?SE+MBy6smj$#j%5MAsadyghL[gzyU:--kWOngKS-Ms01DUq6EGPa%uAoMgWY+b/?PnKkCeHN&=FMiF=qo;I6q8L)kEagegtmsm@e#dQ^/PnS;9Oo;:IqVLyOP0,nObww_NmpG7x#dD~tw3j-z.9Tzgu29!HI@Fh$bFT82S31z[8FQsO;?iqNJP~wjDkzseE-em+b442$*E%jqk#jC@7]W+sw1?eu2?S+Ig2~^hDk21ILQIIEB9g*aO?R6qn,gMkvL.BE5H0$jCdAaDJ8mDc4:3u2-%sP-KZGF)-;;*/Tgn?@TShX_HE^N%(]O0*,#wCeFvUf]qf8vDnX??^4O]IMD&]ei1zO8f(COwcw^PcH2p53P8clstt#;qC;o*ZmlDZAxs3U~p)yfVd;tE-*fqEk/$C(0=Z.Cn_UWP+?8v1PTWLEUg+~8.FTKkdIK!&,yc9p~pR-5vNk;m.o9yQP&iQ)^:LvfNd/BhiX-4w&_GZdo=%HuUkLkM-:^Hd!J%rFW.FZH7U(@-C21C;elTRt)a)+N$IFM498VuGCTmqtvxK_#aU=^-MCWUQ7E2+/Jil:$If3Ip~Sm2&VwDy3kqR0=$&LOm~_=MllfOL+wY7,[obufiexnA@AAHAbS*gO:(0[(RnABH%]X&VLm,xFXJo$P9qsB)$S#IS#Ti6:N^ddeB#Twnh.+De!=IRbZf(y[]%RZpU+YeH4;xaQ-yhY6[5_:0X]/gCq-f5wVWSX8y,]+FmT0Y/U+7exzwSl1kpF!++b$xJ]@6;k)GCtrFVNsN:oKL[6fz6=?)B#b?]=&&W)5U_Q/LX8VVfE[~;/232fjRLo?f1Z7r6WQxX9.3;@v#$0fB/#+1V@*XFmS84@#$(Oab1W/M#ia8)CTJmB:5wc/ID#VDS^C),g$pb%WJBRj)RV?ecL,b0yK%]t^Y,T.Wg0cGI)%Zg]3mZzJMy*I$DO%va!E9GGgk1XD8dO59G_vCQjR8:]gxwHMs_bH(/0yVXtTpsQ(?FG9K)JXjG^R+.W1nKMxddLaJ]UKH(26XIR&qFVMj?CG1;6)u4[oM?U%EWmOL9T_z5aHc8Wh]!H_D@,)[-Y?QZcY1/B08^HKL.iw#Hf)hl&)3b~uPmc)y$qk3.SrFAQ?Vh#W@?/;/d*45Dz!qd3YrfXX(E$?8tZYz&J~j[E.*/_?lX7=XRT#19JLLJH~,NEtHr#Qcep2-oK_NrIK?f8.K5mEh)DqE.*k&*~LoQ#:c4Gao0/cQtW3]30L5j~.a~HMTf;v2K*(wYb@RFBELmOOaRLATgW[Kx+-)vi:TP%z6oe4*!Q)rcnSa$F*7(uy?1v2p6?15Q%UbAaGOGcs.L8PbLLmVIQ!IN@EE_zPva]K)brtRBWG[/ud8&LoZv9hZJ@#/VGlnnC8hQu*WbZvyG[H5v)mCt/RJ4vEtnxJaT$H^HOlQ#?ESest]Eu1bqc8ShR%&Zv/DvJ?x62FGOqjM+nq&6F@k*z-M0CAZ$M=&_U,AQmx00gN39NJ*LEC$&;W)L]O99O2HW=5u$cRC;xoyNs56UEGja,T*x6_;Ui!6v650l/qlx0S^Lb:qC[Hq3Pe5;TuY1rr^~]StXjVa5EzT,B-iI6!we*]&fgiL%SI^NYdjLT$)LB[ZooW-F:hWMj$S=ewFm5j3z4XS7(:_vmslcDt-7r5!L-Z&XK]==3nM[+SlOx=HQk2GqzkSpTf8cN&s^gYX^jTP$Z_@FHg;X-*[Q33Wx2B0mYU0So@f8R[rtk+W[r&;6G!EI#T2l7F;;wQy2Qr;PH@i*vBie$$D61]S!3RY#]o1&,-8ZhSZ*8!ZWKo00AArpg~7N@!MLFtu;,t;B=LmE6eUPAxJAkdenVZ)jze3rWYsHzxL*h%zC&=($V3#c)9aOjej9k?L_CDMcHqk5)%Zd[0Jjz*P%j38$3x8ivIDq,00MjqQX7KB1-9X_+psMVr5M2V2mgT8@.;rDA1nWU0Eff?2z--cWAr[]en7NZP0GfO4pEKFE~gHylz.WOMQL,B953)LMIJ0II-z4SheNl=qRtE^)ut@iGA&R7EmPvv=,EdnXo:(CVnj$ZZBN=0HX.w~2;)tC3NU3GuIXVRq*vr19$*OZ3H#6^#F)U5e)hywMXT@BYcefO!Hi;TJQzj6Id(bNHd-AeR^+/Vq6V*E7#4(MSE2~3m8fkDp3x#JF3a6?C4@uXue%&lR~eGfO:Ci$y;@Q?2O^LH1/^=Oi3gf^[AB#uX7V!PW:^0sbC7g?ae-H7LC+!118XxxU1:$w8zqrh2gtQqq(@c]j!ICE;4aho*v#3Bwx)_o9E)B63u2hIVo.gw*p:vlVmKH62(_iBw#^!V7K/!Dj^k^i$@MSK2pV#Q4iD0jC]Da7L[lh?gDB(B%JB#R6^&S.NMES0EG2w_?h&v8J^aA46Ss+$i@kam!U6mNfFV^^gm=aI&jfq^BfZp%qer7fLrdd5-9%oj$v+!-&WDOvOJDsL1oE.y(H3eej3?fhjp6uuR.vsSOjgo?SlVE$!S&_*726zNVnDk?86;99S9Hkkq@zf]#:@EpgEc*x3-YXehwRoSy^)J$c+1^3l~f5z-d^I%6@*lfL+o)N5SYz:N30SD/m)dfwOfa?N3_UeMTfORwM56Y)fF6zIR@*DwOYruhqcp3#s]-[:+/VzSLdh)k^7CvNO:WF,aj,%XoRs5BbOq;ND)Nv69QgPkiGNRCIq0AO9@!OW+!h@a_&3PpTp%5=oM_Z9lQ&t*8:u&4*^h%j!@Ou4QY,c6@E],vdHew.e]VSzcrt,h?inQZdw&C2p36I1,*5tKr5$5.Ii;rlYd(b7%xsC$A6H(j]$bw3M)bM..pVhYO]37FNW2oRL56G9bOn$X0?1rqx[5!V6tk9@.ai~IP!!jhfwg(5?~V,N)O_e6?Stp%He2#A!~]jYgZPuTNbs!cD12v002*cv+,+Kp/*s6Xf@tfWff%s]a+#7NKm:k5&_X)@9TpyB*db035h]7Fl8F2=mwJQ=~m1)WmKpYiuqD1JVfpI9jBmA]c$QYARoic%b]xg0v@iJZxAB~LXPsq7:,X4kqumq(N&5KJ1@yQO4w$SU7R(LD2)V:TL(2_-~6anu%Jo:*&~1CD/+pHEre0(qgcrS.X]1pyKzIlxcHlZ$oB-nJIA(Tyq45MJH#@2I_AGhJ03d.&0%TaNwrasS!HO~=Z-86G37BK8d2fvCD?gz8pCMVLh7.U=7yvoel3-aEnh-?V;x$U-;?uJ),Ww%DlKCoEnlM6iDK50qR.j8xV9;N=%oda29TjxCnN,hL]P~AW/cDcHWLz(1Yrs=I_f=,?KZ056c4CE3XF&1cg!drB7X8v@nTy]EnkEaU;GTxcwUyo,PA4C!-!ynLrXTXglxHXXlbpL9wLJcMcU/$l3OFSU1Rmjsd0~4/aL]?85/wW8F2WnYNC&2:Bb;AA?Z;K;OKl9L,#%cqfiutVp(-ZjHcf./z-Ii#s%pCho%RknY*om.(8@&[7FaqJ=)F%T0D7BYmJ1W42NFehBq[?w3J=DY+8?7TGPd:&jqajg].?i02kWN*tMU4wUdikDvMi43qrWIx)[iJ2j:Eg8WM!?fR2(V-J~(i.RTKM$ze1kWfMLMT@FfC]-2-66eQ2VV!l)enA7r:;,i.gKw])4@&[5:7.B?G:J&w1BHdfX90DESGjkk9%[s%OkZoJ47%_w*F8bm2k9$/+SzW-u8UcmtTRO(.@rf4tSsOs**:Yg6YSa&P@(mcnf&4r:;TrrM!_ab0qc0SHpIL(3T]x(/:_VHgRC,)@czRHJ&e%A50.4Xj%lNKdu[J8d#~K6QoJwe-bPooSa:a=O$8=A$nZR,M+*)8oT7d.qe#NKYU8nF[k!k$@Y2@B578as[7I5)vUeQ,5kIbeWG$jdx[5h!oKSokWCm^bK2v5B+!W2)01$2ZU3HRD8A3-F$#JJ3Oe*jR01*[CasQNUd3yVwOI)YWQH*z+=&d+7i.xQ_:35+aK7U@X)x+QF_,5[:WLR_mzOX%&SN:;y3pJ4*[@^Rmp$]a-JBgk*/rXOM:hr(#&pyW8/kHk0&k;d07255OQot]qLp18^CSwk(fWGpfd,=s?HwGEwofUY~jEk(l9B_3lNPt+sE7zNIt1Y_%vCX[X/1V&s1VHXCxK*wA71;eDR[AA/4P+y0^Uxmf?f(7@k1?D1!;+jnJ6kB73@V0(18AGn)/ZPf?ei9M~2jKKDC1eT[sL63SC^~*1[z4Ho[,C,^-tF9;pPaLmQ9IBm*CFD05&O/!C:F26fzU9y3gR/gDD*WKF!PA,nCX$JDeT1)x[E~%v_5EA8TkX;TC&(=oN7f3x^E~$i;b9!UQ#yTb~5&n:efmhcgBo9C*%Hb1:N5sKon[xc=BV~8)BQYIa)CqJAgTA[(8U,j=/9&Gjy7X(dktpDOl!(d~#Kfs^X47j@$DZMDYGi[11~ru(*mwVT(n$i!xZVGq^%iptCxQzredQh@gEYvn&fU-0rY]3mBlYhXAO#2jlh*8RCdlERGTjpS:fclMs!oEGDFsqi^tCBp_8N23JG,DkXg~ptO~-p*-IVMbOBefPVV_ss*d;aCclT!Z;i9fIR)B]5*-~Sl9Y#!i][/)Dj.jvPNx)0iqH.%;d5y?%oo%8vog&c%WTwHo!]-@n_@48Xu9e3?-n$]uFnZ!5$yOXOaco=S%Ye?TK%!%6nwu),d3v;Xd4;;a1xWsSxfUQ(HFaj9nBpSqBA/g~!F-kA+_=kjL&cj*Xat0/Vg=@]@qLv:OX;pNlrA3p&8FI(W0FfWN=II$*P;0JEA4v[LFRR0^*g4va]tEyv@K4-kW!Wh9Ogy&+H^y)ht9YTO7.#2CU9h%Piw74o/L[Xx,N=ZSMICB(SUf[0Ywj0LOkh:3.UwE2v%Eo?@4d6.&RMU?.IvX(Oliy8UVt=:)PZo:5l/388~U(WTc6OrWD4RN?))KD)R8kDtwhaj&_u8,r]Bj-:p]Bs.M9LHXOLxh2LQpoc~6FhghEllo[bkW,YXbNP+d;.V1+2DLku4$fTr7j~vEUZe&vb1H@]CCU-W#+~r*2gIXh31TPC%9Y6G,LM$Tr,AL6ve4*#j[Y9vW#0Q^Jy0WL2QlyZQvHof).rQ9V;+&FptTAMl*#I3Mm*Q]GvihISGaV(pXLjAw%IpR:(k%MKiyw=bCaYR4QaL*j7rJ6YdtWL&bUp?A]4M!V&w_%*Yn68$yxLmcZ6CMA5I.4JMh:78sRdtTqzy8$tPc!UYk$9f3qm+L)::pRX^rjA3&5aRTs/%=(e]w1s,e41Xld9jikR)L7Yt&?c=e4&)1;W:2-(8UdX+XjQUqvzgZZ?kJk)@3[!*ZXxz=z,D:#xVBr$v&G9YT=km4vG6@~Yc~@WjujJO8aZ(y5)p^A0fgKgeTWyO8yDo?7vTYZ-X!?A@(TDB:^cOIU&lrG%^+_$$B1,VF/O=,Bn-6-(s)G)Fc0AocuI&^@!W_kwru@d[z26-T?/+dEyZAp%:L.alpDowZn&2j5KrEtWMH*?$[p~twc;;dJ.WY~&$S2INXC-GV-fhmwh!fXnko[t=ACqTirG=2vLfgLtT7ffFf!F-=q8d%fEkg+*@hz3VY;6SAfvNj!1@xYbZrMK#e*Dyq.qQxbOFCN[v#0F7i23FY.:)Bgnndx=Z4-E%CQli%$u#1bS&~(hl1d5((HSjFj^*]L),,k7RC4/LKUOgS-rIj1=Nd^=~mGrkY6Z8r2t*:7s;=g%)xw-=qMiqX^flYj2-F77sC(M?prD25(TvLi]$bADIp3MB76zt;3F;oJZ96+9%sl/fpIc3As=s6CGl$fa5Vf5YCj@nU7D(idS]%ov4E?CLFumD::M$q1XtgH=u);N?A3@Y.UQEK?UGrQ$Hhj@0]8)!1Fq+B#X$(eag=sgccRjO@]$j?HQL9DWDAI:RlqDGJUuSPFtWEg]BNObu5k:,SzoM(WTi4ppDxJuT$-DBy4O!FZT~H+BtOqMQP)H!?ah0xtaXr715kQ[AX(qVbp!,xbUqNMY6V0V@y%)$MuIqJfq,Zl:_VE,Xg$V(Tt.03NA/KTRipgsLJZkRfo(MX#xb8v$Sg1qlQN7.3yfh/mD2b=Dt~CIX]X[La4O?zAW_bx8J0W/TuO[)XYZ9Y99q8!uYeZn(y9gB=Nb,Ufo]_p9,shE2T]##RKP4^b_y_/mxBo3]86C*pk1+wm-VXAOX2_901J44).gndw0Gj2;64+48_,=O9ZDF!T::2ZselvU#!BZ%IA7pg]5)ZTaJ7VJ1P2kg248qzv3OlB@*$3+TF1q!#Ko*wU93/Al:igqkI/x/l][4SL-$auDCH1BSBv/su9l+I)GXz2csLQC6b~:3Q7,~U5=Q5J[[j8A7O%nySFp*0fGo*E:wy,:*@hV&/vdW2aY*i]fCkl_F=B-d)o!b8yGD3uHM~MGAV9cFHHho&gAqoi?&00gjsgnu[Uri-i.j5UF5JOjfU9^sD9A,Hul7V!/MA.DDGx3VFfS:OJyJZH(I8=a3VmkSL1-1-=WR%JA:,^#(efiR-tj4J&Cn^eSS;keEiGcxFhbJ&F4F/n7@[6vw8slfSqn/zi&zM:g?0R.=VcW6*%OV*GK@*p&yqJ9u6Vq2k&.#nDI;[z!IW1N1#E,_ZnxtuN[X/#8&,$+JJ2VdsKF5w5[3k?tMGt,wlC.#i/()JSVg%m0yfe+&?B&2Ha7$^L&COKhM,pM*9=!a!7O_&$yIUUT_8pPMcDcvrx@bP0~u.,d3YxdzS741!)*o(]b3N,9gr?Dg(T:z;Z;Q$Fd;wqnj:hd(;6^aI/C.,VbVKXVJ6TzvsWXbmTkReSh4bl-SN#cvEt5Q%C01uA]SmC&qyl%9xZetElC2?OhVMUF4Vv+^FtiGBGlLe(;~5z@APe-GNi)jC@;fyA9/z!X,YN-qC[l9p1@fkA@~k-q.E?5LXCI;Wo*BY%E4(Zh.X^J71Fp/dx[t:65_!8]6wtR7O%ny8W6&0.SpAG:^++y+#uTE+L+mRT)?BI&KmEPxob7EBUp-D+WZ#6O-)vNdgJY[aG+i:He=Rb!7)stJ]#Gxjs_^Y22Fkx]V%MVUA$t!!BgEJk(LTea.5[nf9-v3chq.(c0@h0cYt-%pt]3oOA?H)vd,GB.cqBHqsY%Ahl9ehO8_$8*T%~.McHV1,:@t2-9BWLT5.)WdWEOpU8kH]eE;tJ#iu,4twdT#yj:$jUI2zqamM+[Mup;.i4@eg5&_;2l0l2&D#VPFLt!Z&AO-YlS!?qWKeAQ_T@EF-xS@u3f+I%9ql._A-RyZdW:1S(QxQ3U:tRk7YMgb0$((F#FkzB,c!g(?n8wc.y6_gmC=oBuk#l8NWF6OGh!;Fap^N?PWGGdJV=M[Tz+hf)!-iaBD*AQ4+xsjK6[#=t6.DTVkjnohiM9o=aqdxx1;K@gvB#Q5Cu~fIxUDCeEfbR97JAYDJYp@B4g]25he[BnGz44gP+o#YS[WpoSjD8Q#idMIr9=g&X-1)NrFaSd=LEkpTDC/=*u~U.1.z1pxs+^i6lcOdc#,JQ2_mRa$uRM~pioE(A%rNYT#DHULR~@,t[!2LK:bC0%y_N+p@RnA=PdB(GXsUIDlnU%6^iNCHBvgoWY9K1n:=,eCvv(~5M[Q-Uan*NM3$%nV7t!CG&~F4&&7*+?SD5[ur(ZuvRY9:?dA~X7:)/U4fYUzV42s~kS?iXG6.~#Pbi]A4Ws5-T6)eV9#k3$9&-Xa9;KqVXr8e(gaEX^7PLRh@,X4$K/Eq0qP[MidK^9,7s/6KU-*4r=nh5+XdM/G)fRp+7JZRt1OI2*[Nf_b#h&.CrHEO-:^E,FT%CqEJqFd@Mr6b5i5;9R6q#q^LWuOl7osHOiv$4*5P_#&dj$*aJkPMAGU8,rLO*~4kpk8D9A01:(,Fl)QXI$97#i3bgl8[=J#S:zwyp*wRSR$O2iUB(7DBK~qOmZJW~LZ+dxtBO*VYh$?4X-=BpC;6HFAv%JK)B.xQ6l0YF@uF*dz.9kx!?9pjgU6b,Q_q,OTp33?u7csK[BK-i8R=mX]+jx3cS7ajRp=kAE@=[HvI+7gAw6mXXbv0Z4_t8DJEmz8cDr9V4,XaIt_]k$O!RdgK;e.rl4;7pzfw#sPXOL54?dfjb$F&Kz7p9ORF-B)~LfY,AswVl=$XM2N7G&-HF+KkP!=ZtzlD#FBn676P.D[o&nbFhwwMuH^tm]2[yci_,PB9cCa&ZEqZ,jd:3XSyv6)A5FE@^Hz^9iZn#W7)ynvz+lyr%wnBZAM%4*-sw?@tfyVnV;*gS$_z8G8^78nA7cCD7F~0+yQr0h!pW9EAYv4Mb2D0BISRI,I;@12I.PvdJ48C9&@H4?8-xkZJ!Od(GiTOZFeCG#W1-3f(%;Qs]5-A,EB[[]rXtQlg2[;y$-vF7!YrIZasV#LizjHZAvm&SP@q#W$0mz%6$?j_eSx6epD7XCNa,Qbld;Kfw4^7lQJ$ED:Cl*j5F,dtT(uQ)[BW-UBBodh#f+;#o_!BV#t4!Q;FB9+UxX9)k%Lk#VxmMXhb[FfVXjf&TPe_HO[;XQVaiv/*yAXK(S-CNZy_9XlZI/B10oQ)uhLW]VK9?nrW&rj)scOV*Lgt4=d$6ubkJ2xmKS+.IRfsvQW/XRb)15vCbFYBOmE@4h.0#kfOVL4(00&usi2s]t~9FB$2!aHBjvm,#2[RagY-/fL+C(TRCIgCW-O,/kcF_Y1(P?gm1tQ^Kv[6UQvh9+7FE$=NdaX!A!eQyjzSjmycYuz[t5PJK2jOz5yC[6801go6@J&?0a@$P9sdc5tb]0EnN%v_GI#e1Bmf8s9$[fK6kFC0-V]0swSEwf*9I=:L52bme+-%CB!/P#apKiSAhu%?K8ywPuA%2p2y[NiF-t5Y&k/s)8D,_UcBDpIS9!RB?)-$XOBoL+U3EhYz0t.tT[dAkkznmtO?[0%#V1g,p83cHU,wKMx]RJCBM#RM8-:22@YXsl#WYkHrNDDqntfT6$&82v4($N*;*Qn,cz0_ll89~-kKXw34&bSQ$g/5+vN]VTMvEj![y?PhERx@Kdcw%+-:(sS7mO]$2rbQ]?/Sicc%*AlBV:w3NQogqNiXkUkQKs4QI*iBf)GOpe@*l^hv6:xD+CO3?,GCmIXy;2ONo)92:tQP0E.[QK]I$^Us4#61b3cGM02ojAx@FJV]41cI7ZJItA@xoV79&PxEA9r7yDUj2?e]r5nOm9u+$65T8!CXkfo0tEy%)g.ZL]b&.Tsk1hI3*0@]jvI*WM8@izD^9T8;@HS1c4Y2WE&dNh8JdzgA;qjbq6&/T0eLd^k5X7#M/M#r#R1@l?/8E9m]2z7XeTZcvE:4qUZhDiito%maR09s(hT6YDgctxjJMW+N:tYBJ7yj.PIT!Dr-M~3a,NoND/2?$RIl2V99Xn!D(LQX,*B!sV$LW$u8tdM]hB(i?u$X.2g^1!:1M_n-3i0JbQ5iTXhgfsWUr=k#-U&WZgtz?(,%HiCP%W:pEZ$+-Fh__XrgBUm]rHG$7W3MNPTRDYGKXvBTfsPAbP9R.@X[v.CL5=31KjQZ$5usdLKn1RPwjs9r1/m9@Mi.Xgew(W*87/JV:q)dh(Sq5P@+a-V[cU]VNKKYVl!dbE?[CTF+s^4=(0::Zo=^H)3ky[h2=yc3O-FH=/-lR;yIu;lWsA=V3)HZ?)M&j$^Gh@x-[H.b@m(d]iZFbFFYBW,97CCCrGxSJq;N]OjwiYz5+q~sh@e!6gM.YHY[%~_C3E_5wG~ns*DA%:)b$D]E+$4_Bloz%$Sq%l#g&1kUF:8]!Q6,~!RHaoMY[b4/E?vApg3R]$fY2HzI6&66Xj5&0E;9hvdmcF?$S_j)QEv_1*UD6*#-QxY[Tlu%7%hP7XQ9EUu9!!WDBkhRH!eb&fOzMcw2/HRG+Ifqev4WgXu%%L,7OX4J3wQYD;DC5:^Wp.9khM1=Zf_qH6:of@5!1njzxi;3v:COd#9wE_.iZA@DM)qVcjX=t[jm^L+.;*t_kVy#))w3XBja3++hExme^WDOp?7p(TNv,$(8UgecxUP,(E3qkqB(NgR(LwG~pL+$kU2n-DN^-qJ7!wSExKOUFyl5q$w1N5Zs-Uk3h1Wn&6QklWW5.AmdAu;7bq)+;7HbxX&6/_aDY4-RZZYBz@Pz%sqfcq=n(9~uw/EN.eqrHzIx*H9RKf1B1gopxyq.&Z9P*/Pv7/tgwHv4+Z-7jeAJ7&*ZM?.[x-VA6ibYfP1/S^_B;xuvwC0NV:&hP-1&xTCoUss#,AT3Gu4iV86G&d9U0Xy=h#5nOyIFwts/&0CDUqzv0&4B2SS.1o!/0MX_+&2No[B9B:?m]G?*l93s*IDY7gf?tB)R:+!:#n@e*Il[eNh3tYCj%VL1])tc[0s$5tEoDrA@6osxQ#~9RU.e5ip8Dck@(VT~9eX0x[jl)y[p/$38u_cc8Y&xgXC?nb4nVFJ$yvz5T3J/9A@Ms)D2p=rJ7_1a%m[A:K)tvH2FurwjC?X,R=RJ+Ft_.885XZ&hi0h09D#k*DguQGQ5jBjWstxOrjCn5n?OIZWbHERlkUm$f9ob[]VO51t98.~U!1pSj~TfSkO4naLDpjyKF^:@1]4tS8muuBf;-_^p=gCxeF+zxoEO_^7ug^w*+G4k0ey,Weo[0PP8Yc$4UUg+kp8qG.2+HXjgit$yUu:(3zMheK]zFZ/h~]tAqp?s@ltp6S4d@NUFScb3;I=U;/ko,F$yP+r,?Yg]2;F6k4$lD;7BU~QD]~I8,)&ij]h1jfM]AO*?W9xpc?BMu6PRbVIFZXyk0=lT@p$N%?soHI]hT5Tp(WgXzV4;uB6hA&T@hGgkHi779c]QSzzELwAhd=QrUJ$o$3.x1+.FFqcJhWGBml+%2j3tD6N##EjE7Jn6h?ZxGhU^p0S,85jYtCK/Dg6Ax+mB.AAZoQ4@h55q5E6,yz%m5Y@.qhM_]Y!K*zQtGpV$vKqTl8oYt4p-4;a51[5#8IK*:F8@_P?)=p@LIvJa0yc&H$.Y7-iLnK3D$,n09@Q-m&L7wz6E/7$Sg]onp$SXB[e*e=#H8LU*Ak,&8T@E8mlm(W#()LIpt?x_Xd6cz-9C(J-,~,.lVs7^#nPiiJ!NZArIB4k@_SR1R1hwkOXdITzF+u&.?PBTO:lrq1*9Pw^IZ-D(X%^+UOO~4z[RO4V?aVpx!486WN?R0KWupxc$Nrw&xsBAgy/[[sfw[:i%F/mKRC1%0JHuJv-T[gpaOggk_Db#JKn62Apm#Y6kk9qXoLX5pXx0^sgO,t&-egaMS2ATmlzTu.oa?BwSEv!A@ha40cR8vU.^fS+eXjFxrW0A$@CShvev]3t4dLr8otGJyU;=N*0lNtmjmr[6$0=$y2n?Pi3ZX[pR12X(N,!pUkWnxv]ACC0@oO]hQmkxrzBw%491;-6DONbfAvV_oIHp$p/);NB,y~tR_cAGf^Y0@LGXf:O/0AQ-ck)Pf+bJkJgsA1$%5v#qU*LX&EzdJ-4Jt8Ec[-x]36f3BG0,k&/=TFfGr]7:d1o1LLny+L6INB9wTWUXi5&-l0rzxFKF+2l2_3%Aw^f,@J__;L/Tzgo?js$k3,_r#K?#re-Pw21*[Cc#=INPD2iQxIhmEEHKsJE%RFQf%,yBXUyMmI7RaS)%&BW2x4=5&-#UkTOW5s+GM6m*k.kM8k-]9p=!LVcwEOzLAt4[Cu7#_gsNX6Y[QR/@u_=$(q0GuxeY1b%?$iCGQnt9d)X2$Y%OW+AM*.dew(ZKIwQFf/4]%7fe,9V37W%.HXA#nE=kAmK7G)G)Wg5H=9Z~?+f)Rq]-d?5jd-1r].[/%.7r?0rp.#Td4]rw,ztIke=%2dlc.~,+BS28nMf[6~*AbF=nvs7KrY1z3!WY-^g.ymr1*JRwbUy$DIaMJb!g8Gdyf!fpMirCQ1@/HoKP*Y0j=9=:@YXs3xc]$1cR32=W9B,pXv_9QK%k~]47r=?qgb!i@o3+GO884ip?hh,vhok0-,T=clKJ-^MGh!3intf2(~F3C8oC(Vx]4dud/3qQ*M.cW+P;W_42zEcZzMQ^J(hr87Z*1]=0&ALcDC6Nv&Qpb!GYv0U;7YGQsV,&wTxO.=q@6-t~,RPvf^;?(k;DKgbL&0u9U8ykTgQ+:8S[Vu9o#GLg]it(5@]vOM2$f:sPLCZjg%R/IOkyu5O,6a?~sS,mY$)oO.Tz/~pgpZmcTi/I^]pu5H0-66TI9Brc~[2I_cZmw:LcsCGi;Dq1o[M2U$K%n=/*j_dYjog-)-5n(TDCZ#_uFg~Bcgz%k?iK#Ot2[)GAihckP,mT#%=h&i^54/D(ufhrb?=j~sGl+P33(hEfEThF#C*wCGJp,-bXeO)@#Q:~k0j(F3tua#nx=/uNG,6z/92kt5fG)uL?;,vSFf;#F/:#4&j9d_2z%XT,KDVl]biZq?1=9Dri6%0IcO9Recn)Nmk+x]ire&Kn8JX.MZQnBI3a)(y(7_AeF)fP]ee(F0@MeU*ug?9QVB!G80I:Y7@mOD*u/zXiIOz76@9Afh-Pxp]Droj9@9]?JDE2CFD9H9I@ANm6[1U;H2#EFmAzae+FWdPJlHxwYh?[?aV-(]plMv!V5+wvU7$Pj0E/9.ZB8=JGq?zJ2iBT&i67pP1B@yboPf(w#g%i^_D.)%k4g5/teQCE4RjcrX!,Z/IA1G_enc_#rkkx4KP*wQbwbDzJu8*3y4lxG=vky5zTx$.7bMQ?ak-gX]7n~j$fp^J/*had75tot9/oq1.RVa+ls@e8#*:0Bu.YgBH4YOGStHf),K4cj3K_g-,nC!~,d^OPJ[E2^q+Oxo!VWR#Wg#O$u16)rjBk93~dh7ZG?)=(xJ*R:?YCSS6f&M&yJ]mMW,aj)q+rB-pJ;N=E@&w]!:dHOpJ;hv!qCM)-:rg%FJ;-!W@C4adrKG*H[qZO]xR845:xi0w#*mFvq$rY5NeK=l9m]9qp&BBj$1p_n5F&wPkfZb8?#rh$B;KW%0)6o*bb6u;W.1YC$9m#q@(DI38sehWH~d?GGSx?19Wfo.jcOjmj!awoAdZk=NGd~wplS*~3@Imuz=SuBjYf#J6:AQa7fgn/ZG3JBjgAg$)uE1qYssaLB$ntK?fqYAT%bY15mw(I:9n%7,SlvFfCy!1Ok?B#EPlvosDC@v?@!sGDwkoz&-%?_s-wk4M~PHx**t%#gj$0HLx-rtghlJ9LAS%$%ZCeeMd$!s:I[12=LrxpUY::NriJOaMeQhFvZ!7hL[H_[?P~EI#9@n7$wpd3MF_hn-E_:^m65X:C;.rcv.r!e#sGf-2[x9?[$PZ-Dny/-X#R.LD9gb^#Mr/-e/kAB1*[Ce/)OBxN(/hnI$lMkJvKT(wRjrhipK)LM-Rg.6~4eYbn#wO.EYF$kC4FC5ZJu~cTuiAz6*8q:$M0#YK(BmtI%/OIBf:]CbYnsp[$fc,t3JsipEI,P*IlaupXFa[Wq^kZ;XUz8zRG-%$3GjvtZdLSUNc*VuhNDg_ixN[=oG%0Eo-7(VvP?P:PMfk3MCOE-yflfQ*/n!ATCX$b..8&:D;f;F^[#jUABDAc)c4V9[8]=O*sMcp]v5ym:&l9PD[NsUe#wxFz(bJs~HDPEJX21O5h8]h^d4r-5e7*,-@%r.2/1k%A~kPMzzCSK$!-0@D()K)U&$j*hQYZ-hx8015Cd,K]--)];t0HFiqqi*ady=oK0IE.oDe$@3&:[JeD^nf=RYG2#JF5DI(%k3(aQYb$[XruJSpb%~fwd31XyrT^ZYf2)M#-eUa2xbiw+rg,q35_W^/IT5aok#lbzb;X=5z805J7I?@;dl6?A08fE,M;*qX8_5&902C2[1Yrs,7UHr(dZXL,kB;9W6JrEW]9]vB7O%n;K4^96o+w4b.u#Ut)u7RkDS;jw9L9~aaxpE,TJBY)NmZ%EYXUkyiBOobFC(;T?IWgx8bk_*jVTDe8q;Vo&HgVS]f1h26.GK(Iznp2Wfknk/i7k0ZiPW0=rJi4XY-ZHud2^jR?w[SFbt3O+u0+H5k45R6^^39xyD.LSbK97==RO!aJPgBi!TnJ!U[QQh@UFR]xH;h$m)v/yfKUzGYj0]i]bFT+K^2kSicMl%TWwnM~o5ZeUupXw0TD4e(ZQsry,yyB[8PNTu91Ue8j3!2tte=ebV$+l^p2F*ndQ;y$9f?h?5]uE+xhYL,/#ruq^JNgoF[~wG:^K!Qe_+k+uP.HmN%%6a=p)Yk2:&LbL~l8j529LSomo2x@Ygy1)bb%e7oU+[x55Zm83g-D)Z1-gozaV.0NDSmlwE3&uxSa1Wt49EFThjMUAb9H3b29zGpD9w#0wu?b+T+umjX;#WcO8D]F%G2hm362tiF!.R_u$h.v]OgveGE4qS/TY^_GV#LlY#U;CKBrH+lEK_meH,g0I0:~gN6oxI(UM-2L?_a*d!R18_2od2QipF%J/_#ksu%+&Z5///*M1Y^ZYnUn_#0bI?NEgYEmEx#XDn(4MReu:%?M#Keo;J(]2uJZ)C-(c&E]Ra%TV5EvQ/[7DN~3Ax?Nko*l[erA#xWSf0B*G3fEsiojM)m@JNa[:PN*x!swfv-9Y]LCH2ODPtEXG&zYLAh:aeI~W!Bi9QN9(e0rS=YklG4SNw+m[5Ujv9GL3Q$5^0!Qevd-B-Ijdk!m0_Gv#(2brmH*P5HVo**:Uk3k?d4L%/#Ro6&JiA7Oer5Dgk6GL1P&fV/ERjIu.g~7BJysOEF;o(QjQAZRQxO79PG~Dhv-.j^ixbGo/smX&fYEubxK/GDJy*WT/o7LXAlUs*r-i%L[w)2qhX%3ZKYTdW9p$7$P)+U/FyMeh^-%hSN~Bh.X:#y0tE[#_,F$gChrX,QyOVO#?D+LJUaYCG)~^Dvr671#Gfae1q4NCk8FeTA+b/i00+j*#D?O#$Y]Ug8(o*8md^mv7W.T,bXK?6^0g3rc*2INR0]3uQY*~(%B&Eu:A.qA)r~k25qYt:z$^7MZ&X,V6?1R]&5kfwGa(h7O3Gp8*xr8k)a^I&ifc^A]aS/7sU~I&JleSVSLyZe7+aXq8Gr;7@s4g2vL^uLHj[%y72pB=XvViG*QjykwQzOWb%*QGL%V3z@?zZ-s]U~*E]VOAGE0x$4^t2kx9IZ]v/Gx3s:O[d/PB)$rz7ucMNM$cjR%=Y~C[!C5^DH4ik1cDDfbtisF8=#Z(aQBF6%O0G2Zr%GI5$W*_WEIkR/_KhiqLmyuZ]i3^u43YB.ZXF_J7hD+!~Y_^o&]L26Z=xjBUQI=NFkW^V5]V_CoLL+[b,NrX#9#5~#&1Vo7X_y+,M#EceAPn*RIO1&#Vt$k=@iiE6-p^PqhYTR(G%pTgFL)yMal,d1V)r&L?=cBQa4)KYGU1~WLW2H+A8GnOXdYFsIAR@c:3C*JQoPa;DIsAvkfbZ%d;YLGJ[bR#QsQ)GL@d~,3S!mxP.Le:(UgVgogERv?Bxl%yjnvHjwZu;8]:=keTwCH9zlq%YLU_UA4kdT9*Iz1[mQL^AYS?Kk+s)+LOOyt=mUBz3+?$6j2vFZ]M4DsYo+XSRDpFf%aa9jOP8o:m*!LFBaQ=3MovqaGcC!H)/gtj&y(!@W)xK_%9i65!%&fLN0I)?qLaQNqOdeUC1b^oC*5PvD5A/?!:?hnA))X&qgwbON]BQ]Ff@SiH1y+2Qv+)]A4ohlMgk1%.]q*6!Q#U425h9xMDnDjPY[_n60&STCZwdSe(6G]eZmxnmZFr0LVr_K3Txut1PFkUnQ.~OBA:w8$+2quU?Z0@Xm5gtrH)@8oetcN2HOaY(N)?BEUqDj1tQY@(f*6AMVH(Vv;NHR9-s*=Uf9~?wd$fE&axRQAI7GzjY[C.zv+fBZ0m~nam&CrIUrrsigz(m8PZeSMr1qVaik8:7SvB-Sw1YhH8L[R(79%/y@tJrwQi==:s(gqk:i%J(G(~Q#5,SNC)9!@Y+[_%BUdIOvW@oSCNR0fFUKPG*+TvD!u?CV]Z230LNC8!F_,5_RpTa@1J1ZFwGs98o.;+_fQGkzPl=0F0aIrD#JGS0i6K%Xh2:PLRv[:9tXK-%82?28AakBSu:Pr2S98I?#sGm7+I_u3UxYLGQSEXqSzCwLDy,ks1tRdve@qNM.%1CXFpc.Lfx.X26mYYaLF%Q8hL9ZJ&-WlEk;NsEFX+-YA@eZF:ku5vyGHr^Wq95;I^FDYWkuhJ=vOvK/hKaP3%QvBR3(:Cpf07;R+_/+JTnR$OCwF4jH]+&87vKCUMjSu*7cK)g~OU#]9lanK!m3U(RhkR*=^.hk0Mo!7+]@r2#gSmzQ:ONc!%uA)]@mvI*oqlje@vleL&b8@_Mv)+Aoe0!Hp:RelTeHnkiVQh=mP0eS$Dg6T%TpCnVsUN]c_&]TLNkDnvEjSPHRQa$7&91[o?dDNg@dJuAWHj0qT1w3l2:zX*r$1G7w8p@PrC/2]ncqqqZ;Lv3Tl48In:VW;Gcu_dmgYd~zY1T/r9BN1h~2W,s_xr7Q=h!;fmL?XPqjy0nOD:~u1Xj=hRgILam9K-3DW%$S/fqr(!,Gx~ciBF0tkopW_kkdtFPQ8xC0kZVljLITqsf@T[HS;/Zy2M)ZJ6o*vj!(y_D4,e#;R5)5DTtXc3I$l7T40HkSiLL@!p-uJ1B/%Xi_paj?k~0KV823(zn%-Al=5o%j3NN;AAq),htsc*DUXxfDUWhQl5$!~RYZ)aDUb46DUZrR3P7j!1fWx1#I7esghTlX=y0D*IEVfLEX3$nV]pjg3M=#)jE6x;Rt0]U5a20,0=TO]us^$&9CHZAq5akyt9lnR%_O!H7r3-)2y&8$9nC^4B5;ZtA)-g!m*FVa4:=m[WHD4nUYw!2=qDQu:U1*hlT*_vjLT)^tHxxbr(^ez?@DQq%O&BXi[C^-e*&?r(zv?8^7nq)gAi(P8XX_/gV9a?G2@CqV#?c1rxAbw@sn782N4cX8u0PDByq94v9bmmws9LPApcqMqaqM*0~ta/[;nG8G*YG=DbG_+DbKP(lahKuC8X4xs^iVEQ/gsUc.ejW6%S!fi3L6Cdg63oML&fR,Qv~wUX%d8gw]^liA/wi=GlAt[~(0AwTR$6pA%XO:@7fh=V7+)xcG/_WMw3y3(i1Yzxfu#ULY3v0Jp#cz5p8W]X~cbfofny)y5]YiKs_(PT$K;E!0hvl)wq@F&S!~953)MjUGdAEeryL7o*ZFLVkuLGUg~hE-u%#KN6zuQ/:;=FFG(Y%76**K1z6Je4i20(Hba301NHOI4w^-LL?_edHwRPO3;$Ipr52zdVo90,d]0MwZzENihl[90^l$@V7E9ou9FK(,fJl_:8GU9Mvl8H$A(RymSQ@8ehdh)gC*#8=n-!wf5sbV3z3RGMz?+vv;@_Zq61QJBm9C]3ua&.C76;:lv40JFNopGk@GODrS2G^NqH*Z2?#nuaA^$ExsoKvPF71JTKUbd7%;.Mma3s9ven!z+[O$;6he4^co2u%d[IA12ixd-.TP2a=LzSsUmivBC57=Fh4UO/-]aa&$Y9[wU)IN1W(KarMG(A2Rvb[rG.M/d1]6K8lBmuVAS+~WJD+^Dq:qiC$?STN3HC?MO1S)5D#c8J@lmh!QarffGZfdLj/6C*]2[yi4e5bu&ay8n-cJWnv;;0H$#,bQQN5fvaAB^-&^%IG9eINqv$)5$&_1]#AIYPH2g0Hp/oBDbjaYY-8gUh$?J2;*SHTV+1egq4moeE-.BnkpFLMcdpv72@$zR1Xp48(vnWH;@mez_7xtSqs@HBW3DWZ7Sl;sr-wvlXBooiZ@9P1w4q5$h2ZNdBwLztW(9&^db@%t.xFY]v&!~*+5Li~?~[&2K?W,m?nI^SnjnS%Z:!YiCLgIFkm[Xaev;R:+#aHvgDBZQVlR:.*J-uNn/RFZbnQorCW)c(-3#b^+vykW8X]@zP,Gr~]!i=5oPWv(X1ghTk^#:@2W(1th:Ed*RuCcx8omdVLQ0+[fp!zLG!n1/4C(T!j]T0)H4lExLW0fCS!$9t/15H3&1h7jE.scayZwGRg5Lr3XMk]2IvcHD6yp5CQQF.yOR2BZtzVNUWgYB_-z(/v7.JpG$Oq4rN_)cJi([)rpsEMxf5wRVb%7z.%gQEFhe-(]OVJ05wl6n:A-aS[c]ZD9W~QFosZgDn?jlo%;37%Y*3;!kf#-fcK$c~c$qe-Vc;6a~Q&2QfSsQPBPoxybf8Ok+4xq?6OwX*VR~0$fXpzVwWf6=dy&h7h~mgnFJKQYwX5itoO8mhu$W&;%lqcDfYX5f9*PL_-~sb]ez;vu%,5m!mfDK)9P0EffV6+rgtclTDMYT%v]II[!sb%BVGKzwQfVlnv@gioT9VM~D^*3uV_Ljv%+7yjwzpa3KTkj:C(*Y&)^6k.@MA;FKIA8KaT~]G%!ulC1/uF*6-ydD!f1(/XML4ZFT&w5l6PqjDLN;5!ALt*+wP/jdMubb4yXW.5q6QO6VL1:X:Jr?s0x*k)J-WS9o,X~r*rMm1z(R0v^1IC~^AZIp%F^3pmmgz897GcZH&W7r9YjM+[urbY/kT$2)#i8CYRpM&iQq-Q=PKjVm1)gV(^N8)=h[rZpRke]Q(DeMpLSE2U2BA)Sm@xYnPEnkFF/yC7Hd[vILe+!I23WJ/0n9QFZXeXByQ.ne1W(;T!Bi~_WtB%$B=o;+Zc/Z/uVFSo;Q$#;y.rjFZ$KdIDtopq_f:1)o(Hf8#q!f7kgyY9V3)XgAv?Ae(,BOlav-Eoq[9Jx-X4*D2o2.,3,y;O0l8q_y8mSgWxAzMtUCWDvf!e+rIcyy#gcec(5@z#v4q;BVvH$uQrNbKZgBpM#8i,,2STU#gkFUELW3dI%vCJzMLrf8HloPGt8-Btfj1OD[L?DMx%0U$+5wea)CnV&aPzcdHj+7ES[J.^&WC~Zu3aMEt6^$gK8(GimkqA:fO$qmk@mk@rb:(ps]30K_uaUuOu(&[Rn8MHmI%:z-@%Y@zO:+4Rauimbu8%i)hAmov=iih[y@HL,)nPlLq+M71NAlRAzO*1*rfY!).MYzJ)D~XII*/h@kc?/WQUpAEFTvxx1;qb)JQ~t6KA)p6*_07Rk!B3/U2_3=#!SoR7dJh5w$klxs*(@Cfoif#EV$+C9aW*LCZW$=p.~w*7YGzlHW[/U6/IKLI33v[8j^s/kP)cWQK)^!urwNBu;60b%vKju#Sv=~6Qp56VKEOPk6RTRGesw/F%:0F(uzk)Nf+CZ1Yu6[kIJT1qNYNU,ZaepkHg5Q51?/c-(TU5KZd8$:ecu~V#:6fF1.v]8dC$HrQq(CxHvC^TmZ%BUB&I!jRB_VdsdLqco-Dt2T,Fd@~;gq!]WyZSv&^7gbTkV4A?nh7qJ8*1;PS+0opwz=kP/NW7q4C7*OCD;#jnattTK^Br[J+N?k@_A+OxWxZ/?)$Z/%/?9!Y.fY^~@?Be--tXiU?y$bdEh,=M+cu0p[WQ62c#Vr71sp7%^a8IHK#-C/9973oAv06RH@.P8Nd8mh(W.R:f+^opsyg,~^QH_(Je_w+DM-c5.)+5+KiVWdPf^5l?jF5mCT@c3@j7Li8e5Dd1kU&$!c)gH9v0N$zS~d8JqSRFg.z%dt3lUl:]ldys00Ru^B;@m2U.d&MK&s+o@(ngHu._aPMoS*@gMetc[IK2OyIikT4urMcB7ltF1Byml4lsx-m[BthBgm$RbRcvMaJZQWfn+[hFqMoMWk?81XDVgK6~3l5hL%^2!wjC$gB3@&(Nh[n6j0IyjDss/swaIOHCg?m39$Q_6D72s;7?07b2FKPxgcdHI4d;dYqB!B/3E-wlNgZk8H3R,fh$nSVfw1Sa)A@si1HBufm0AIF(g_$(cc_ycpX5o9Y#?qM$yz]q0~7Y*w,C0F#-$LW*Gi21)F6M6D5o=,bIRmXq_OQ6~!qexg]v%Yq+gSK,&C&:6K!lAQA*[l-ZpVV1NMufUvWFzo0+:0RUTj]Dm#:AHj3zp)f$fzX)gR[)YC8rTj)w$y~PYAO*?gOW.5oUS1[_#d^AUTw]O5HOO@DpIo8B%W%fBT.o9~#m#EygADq3#/v,7T(FzvCCd,+N5pG2Gifsa;;kv33!/e=P&n4Gq/Y;AJa6JZ[n@ucC;kn6j@1qaKS6FdfL)m8T)_FSTVeLQyOK7R6$waX8rF/a%4p+0JT[O&Ej;khY.%KTa[r[q5H2y$LbBsdSqH8)lJsKa/lugNE;b]+!sheZoi1gy-d.pg.w[Djr;evG/.;mJu6i#zdgrTH/B^3y%+lwqtk.r3dd!07/d5^IE@&Ot[scGvST1:=R!ZkQShud9q)v+J:PAJb1cD&y3=hj^P((:lbdM1dxQ,B(88#wBiH6_@Hz^Y+XibTcuh^n)01z9oVrERp5s%svqy+pF6psqTs?V-9LqC%]J:u2)rGf/t;T/solCEp9EYgD6zJk)RSb0e-)9.XXoj;/8Bjtd[Sct%a)IP5nUK0cpz#hO*D#4jRSRh[)r8Yyw!Py#n:IXFFv1gz!T/or6jH9FE1,e%m&/fFoeuJ^tE#xOsoUd9pog1+.VT&XgO)RP/E_VRsNLE3$TvH]S?Oek(xbm@MnZJ!J!3=JlSStvrMF]+TP[Ox&@?pWsM0@n?.0%Na5slpljrB.1?zh$BsNaf:*g/is$BJjiUI&j(ijGHwnJu%_2%#$:7D6sk?F,*32nG;Gkd/Y_$yJ4f]SZRQsu0tQ%)oza3;nz,D&znN@sXeT2n@gl*wG#Un-5S%-UdtuwSEx~)rSPA=g#v53m&lFwzMm2v1&?&1dBWDD*^L20zh;jV3B&d1(6vQxUG6!jJgQV!)l#H7es8X!1%EUMydr!zv3]BV2j)VMo3^B-~F*5;TW-aE/pZ=0Hj,xbZ;nn$#,c(glt]P#bi)2[H_9)BT3UEM;prGs_Tl@RS2[aWVN3Q9f2]rZPA,a(Pb@Y4doPQIT(fk4f+paS]%.27[p+AzX6N^L5uAei[*E$Dj2sB8CUU*d6BgMA:e=-IsgARLPQ;ynhY?%aw0)Uxo?l2$N)ea5OOj;I*K=p5%L0FBE(RO.p]AA5D6?T/9Yc]zCSKN0,Er;aXK(XAIg?.accY[!jrGhZm-NymmmoBcm,[-=o9M$Jiiv*=)lZ5]0X;_=~xv$U^;:sA1rLF;qUssk7i?pVJ*O35HDS&o_u8*0_VPF!,h~@,((okV2lpB17@T0++7x7kT37:Xb7UbzVtGg?/^@=.mJ54;CL#+GaFeVX]0rehWb=6vti1I:5Gq)fxE[Jr#:ERN)t$N6*.9~gewKZK_a@rAlDZl*B;-v8MhCF5*(@594JA+C,K7b=x*By+eIAqlpT)^2t$wjj_Gq,q!AUgR?u]T%t9&8x8f.!00.4.[FSQprB+x7O]=G^zW=XV06-/_q+*/#O1W1o6=sW%c*HaA5E5]xwZz!KihnGY71gWo).8L8:4k8@4H0Svy1~l]Hw)1KAs~Dn3ShS0v4C2~53A!GJ*?Wpi0F%laAOelz.eh0:l!Np$bou9RM8H;qXcR=h@Y~t7n/hw=QBl*yf*yCT(hy75k)Z^/,o1?+4gv5)J2_o-iD2s&9YrdmdrP1FD%8F:$FB!rE-?6?1D3;9&w;u*#U#vF@-Mw??mm:2Or6c7c=~xEsr6b@!p4[s1jTd9Y/BAa52[I!PfE_*5Dm(79Dc^3ucem0VHgX5(xc^.&-kl6D5i/-6-jwltO4Pgh5.l)T)wFSN3]J00-@PnN/zzFQQgTlF&kE0:oAQG?c.9p7Wsb#OTG%e;4=;6^3,wG4Wv/L3Ik&v%?Ot$ZOR;Yp7he6cij2G@^[;&]l?YrU)DsO%9n4/ro7G*$~7Sd(5G76bb?+fqH^BvyR*d:~Pvt8]Z/H1km3a%qvJo3fmEKAS8LWK([TNdjgB%JJAPa&9$[dv!hc#Gr0CD%@C&1H.@0][^fj@&/+g0*E[]6Z$)*RC@JLWCEg.%GQ%%I*Y(wElFmPmhAw!b0iGU1!SH3GuOuWd.T.9JIsHSP/p&!#AD2)$rXD/)KbIaX!fRe0hEe:z3qyJ$C[$,tu!^Jp=5EEz01zCfVrWu[O2DX+Po;)znFvn3a.Ey7WmvA2(YMelMFCLpX:mR.BA:][,@:gTwUu?Qqj@422SaBeNA+?hM2tfJ1Wlbp[Yet:zbp($=%EcT#2uq%y&W=9EqB5vRF9P8#bm)CL/Z14ilU*:+zc!TKd%!;-+p~a@;xfoCmqVF*v9ZJ.X#qi3K2-HNPUy6qI1nxy)4[2P8f#Hg@85nwntAq[o9gdUD37ap-e?arQso6?STX.7mJ==jIC&ueHE!t-DH1Wx[2ve/y=Ojz/DWiXqMT:=*a.GSC1*cg$f7tXpSxjjABsyoEXum2tXWvMJV7NV!l8QiIUA3c@PJRHcrUFoTwEdAuuk4byio2sRSxdKcZI)qVQF2SuG;&q*e-SM5~n&XWA/eQ2[)[FEd7b-#6W0KX[=-BGvdtKtdRX&Mg]T9vu;(b,#-U^CTwu!WX.Dart4+l2oaWVsRigEy,(TpaAI(qK+6gM_YCX]Fk3Kfx!ax=N6Ou8ieCX[gq-9L?r;2UBdynVYsWnIZ+tvlGMtcj:~?RPfWH_f47,;.jY[Ywk87Bbk&.o)[:ZG[5^Y:elS:KH;AW46]GVELc,)Ld)?:;a4JT?Ij*8GuO9d-H6~&PD_z01gG1&tLz*,;0[xiK:5UF:jSq-:@]h+)!qaVxloC7]M.Ya@G*3v[8ru[1rCJk[EMW?)mNL3Rv42RYKmdTL=0Aj+!m)EFiunZt#2;-5I5otm=PdB)H6WR*)vgH&D+sIbQ5%Du)*!DqFU1(T1qQ%mp#ky=Oaw@.Ejd@RlM(Mg4#yT69BgPw%w4V-AYE:fl)/)rC_@To93W#)7MSBqvNznvCZr3!U_wh48V1~iP-QN:L5#QpIQAIYWXdpS?Cb0:jFOf~d&;DH5QFHvpxa@!ty:BU%~?IB3fU0*Fh]3uj(wnm8JNP5fakUg=Y)T0osEIG4OZ~fSvb^5Ak~qLL-$?6HDyCqR3lcL!%rMF24J/[8zh8rN/Ax7-E)xP)Q~712wRCt6~YnY[ejJA1O!]@vi-HkK:CC],tYvW03ZZ3Tu6)wC+^!JY+AnvS^7t]SS9]]-QQ(wHd_]+QDMr/m_=W%8%l%UW2n;b%rlZl8Yd-lut5FKe61/+O(+*+#?Z:.z3=BEe2z8^!+m?u?V_Rp-4fHEWuDh(bCQ[1)X2nS/+KPbfagf+o#P7UiesN6yo%Z-%aXdi#IU#_w-rRR9K(?xF[:e]F]UCJe47_gco&&L7pj4JseyW%7kZf&SYD/qUZ6$l[i1K(MctTQdeB),l:p5bRwJaqz3BZJ5[r4SFd&qh7t#h%ECsNy@]#xd1PUDIKG^R@rdOa&3CDmT!31q@YWyFc.BiVom%c%1*c=:XA]=OVM[K9b!oW73Q5lg]#msQ,QdlrZTp5O;h3[PCOeU;]K)R:]UW2P3*zFA)IN[;Q[myYYIB:y=y*#7LdtA4Ga&6(4%pd3vt#y~q*x_MK*n!w@5rzH*:rS!RUbBU9IR(p#0NvtT&vuUN2aDi[erSs02vyjBs_Qtv$h-H@yQB,dtc$v?ySl)-s)4[A3%U5a#W1@Y@@[De;cs^KlB5_-B-/fzOcIZ/6q905PCg;LSPNMQt?Lx%fC2(7a[@3zt^Z1]?Y[,,J_qB?Eu8@z:ALdD-CFou8*GE9%(&[q@O/4X8@c5$4hYMJLNEizjOxMe-Pig_iZdX~yiY^=h6I?F*Nir%RE=$B1JNvT-bI%$afg,owT_UM[=/U=0n/mTD[]/2.5V+fL%Ji&3%et[pAPYiVym1Qu7C3M$x[F%n0dK^ERsH?gk0b_LBwj*s9;p%VrE8TAqC(x1/cKG*4$lk)Lm=@wgO$&7h559USV~e(RTkAV1XAXG+mZ)lHygPDI^/NPrXSZO?HDuD1@)vS4,&wuoeQ-,qL;~zC[Wdya5d-s^$#o-Q--9bJ[16@])AYLyk@p+ms%]OUA+Y!K.D*!GkVmYzEfIYgl%/?Zqc,T[J-1E*~/8RG[Ib=_:^kHwMJOk+h-Zco:cU6N7QcXz~:tEZ]FjsA=pjWTtYb-F8O%?ti[t=i@4SBgDfB*0AHoyVFYW&MTV^A(RBT)RrF6jvQXW7:1$0S&?QTF;Pckbg36T&lgSM7fiu)ffsbm(.ogt1YIo!U5EwLvBky+msiYJsFgU(htwmaVK*op4596zIa)8^R:AnofrEVf,7IB]u/NSYt^Z1^?Y=p:vMpbOE%UL;K4SOxlzS!)8x4bPu7Kp/s/1to8&JaphSKW?pv71%s$s^5drOJ_LoKqpgV$N^K2F37k)g5%z,;#@9t/Z)1&G^&#5^)1M^ca-+Zu]CnKA6CIY%/IKV~/WJUl!EFv7ez8LQCoF7+C[G3w=~Y,J8Eb,+in^Az,i#r@CxtUP5l)OA[1T+7A3;ZwZeh0d&8&b(afbFc$ll=~g_7d^m@1=UzSfnAXo!!lh;LKCl4Vfvy,#5ILEL3_JGGGLv2&lu=@$7%2r=mxxb2nX+2$?crwOI/OF9M*O8h5++YhBIu245!hr#!zs1B?n@kF6~n9oqF9R%t1yTM6h60nlafm)viIp6M@ZnAkk4DG[PnG6Je%!bZEzp9TS6l90lIFjrv-z:=HRJ&stS%rf24_xwF&OV_CKGEP$p!o5+m.:/Y~YS_vY~1@gTNY]UP3#$c:MoAh!hBvqQkNW(/%CkEBDM[8qH1DImLaA5exVH.[L8HN#%EBIgG89)F4MiE;L6=+0U@+V.rcp;SHiCK)%]4z31AA@FRmXK~Or6**tng7!^OF07A]i3K=r,NLnDP.wo2@R5E3_N61=0$i)TE7S.aHC83wTVIrjmcf]cMh*n.FQn2.#HP*CPyH6V-4rS)y5Vymc^,DBMM5l^CAZs5H6lD$uR1UwmS=ljx[~*dq8[kz8m+0FHg^(HrrL-]Fc-Z8q^3kH]P/~I=UQ(y1+WVFaRgOuNG,q)~nP8:u]L2;k*c!fcaQ4vpDd$(d[QmTlOC2q8Aj/7gd3FQIT~2(RCgdbsQH@J@UpS)Bq3xXkAr:Twg[nt3[BpKn%%sB4$cS.S*V5EC3J=$+-&YWfR2,irIc36+*-Vqkn*@KmdTf;iM1%7.z/[@/wj,ufh5I-My)0U?c:$X%^K.qt/XI;N_RmdB)U[L9bjj$B!#(8wFdyv2@;T(mbwq6jvR90[~/;(x6:)8!#gQ*f]I$VmRr:jr8H_(7bRcfW1!xmb+:*hH[4*#MEcxQNK_]=!8Rx1/cauTZdSN,^Z^%&3YmgZ,kc.A@HBSA2BFDq8/kMIwArz%Oj_#qd&GV/=:6*&MsYIE?q;oZvy7:o6s8W-JLbsx!8,E=QbIY3f(_r8ItPF$dr.hDOe,KF*r[W45F7I8Cx%-LaJDcsc,I-JOCgSo)x%HTQ$rl=PL0AHs%GZ.OQ#QrOn%4[41QY?2X6%QL+:^Wvq.b9jd.^T,);@L2-.jjiuV]foxIq4mU7r%7hD==vq!DY?]!=nZt!#xZPtOJe,FAxC@v@8c(-6WM3$@^5Ht)t!&b!3l7GO2M,31!y?a(]C2B=AiPPcx95w6?ueDn51/L/Y:y!P9&,,~0V)9x9BBT((P94)bbl8OR2MlR7dByYHj#5[7jtMAPyht=b4(XD.QF.27W@eUP4QcVD8mk2KvLSjE?F[r-s788BOnG4ay~#x9%PJ:UQmWz0C&b,2Zjsr6VCt$T;y?t2k[Xe2wJ_gigtr+DRqMsQHQo&Z6?*CLnF1?VCelDu-fQT&I2qKD8D2XW4Bd%S7R6a8tj%HQT~k!P%jD9Yr%l(h-)Dr93UfK/UDXcFgM1AUVcI3[M0sa[9Jv0=V6Tk*(7I:%jDW(=KE$n=QCo3s]rum9zws3[r$CIXKt.Fy9cFU#H%Cb!=%=^e#64+#:0$A1:kmAY,S3?U3.nB:V;Yqh0lmw&pcf81:E!n&ol=ABwXzUT~h@n=I_Co7f=(cpp-O^2[43l0VpQ=3G/[K-H-byyQlF7-w)qe@%COl1@Jht@Y;PkB*uua@anfrEnkEaw2?@Va;.d@.Zmy^zrfv55IqaVUZlmiIYs+U3^y8yi3F(Emd1,,+ORh(yGKi%i,Q#^x3ECGff;@EhI:%s/V~@P/nZ[#gR-17zCgSe1_rRumP5&prvoz?*ZolD!5RP/(-n0w,5$~&sJ0:/1;l5hq@J9(ZVdwUi?[bA,@X;BIJgiE&MAtL)]M:A3/V+U.T$,5V7[cpzH$rabBpINod7GoW[Te2i^Fva$bi2rSh4Pl(U&gCN/Y#!&J?,QP!Q[ceoBY]L5%^92tf/PsK3TmAOJviD(fH7g?Z]Wo~AVX#Hi60e&)]g#jEgub967wx:].eJg;:Y*a]k84acJhYuRqMve3WIjmr~9VJ:qUd!*8^OKZ(AEAz0vTsSn)K)GGD;1SNOXya8GHtPm=eZl9HtZl~)ycmPBOoSRh$$Z8nJ/c~Yv$n9a6dH(~[yS-Q[5yWnM-[.p.ygQrT7Y%x6BVPWIK&JM(!LA52aV~,iYqX(.)FXr2m^PQ#PH=XNWFy%y_t^HybIf~Zy,y(-[Zt.@h2t-I4@-TEK1@.Wy[MWl1xb[#W-[:B%wa=0ck%a^8wBPG7z754/^s7g#F;aahUKu-=b-_SK$QxbYss8wPR5S3G48*)+~H?j;h7yvCV2GNq$Bbl//?BZbmk.b!q^P!3GXJsgN_]aPV;Mmw6#b(E^3~V#W@0i6do=@]@l/GU5j&0r9b10@mU*(6R(chbQeBG8&m)&lYb7UcHg*tVZqcM-Rc=n[Dr(S!Be:Ycp4zp@ZU&.0&9AWr8qExIU1:EX*Rr#DWpvLbOCEiF@lNnlR;0Ge$$=RAV1*Lnfv&CPXr2MlxihGGfCfgu?D5BOnek)xa-wNoZyZjgqoXy(485SX:.+l!9PE3#+^Swn7YHr_GwaXdUsYQmj[.rI=mno))6_1PFvEE]t~YBlm1cdd**iSZUF[NA.::034h/+,lYd3.Sgc%~+$QgSR4xTY4oz6)5wEk&5D2Ygdh-E+dL-w[f4Vz!:_kMl;v;:%ukOlnph(!.n3Gia=&(h0g4$n[y[yy^Y?33~k14VGmUeFfU+@J(N9wvG8m%982jID,24pUTz#T5*6:!5y/rlAmOE5k:=oSjDHztCK&et82?!w]~;d;*N?iU^Kt4t^Bv1ShD96~*sx-+v3eZENeK9ijFe(PinYYRt0@dZ!I#s*C1iv+%8@L)eNw7beo@%X7avC0pWXn8@owB/tMGn)V#qYbBQu~mD[q5L285)JG5MA=OWMWspu@]DI,5bx(Bv+VK=O3kgE4;_*,swu;gw/sMIeE7lrs.q47)+b.Y-Z]R~qAkhgc_tEP-1wi,lQ1D(]dO%$B+PH/Ck7@#H.a;j7wN#sC8S)+bF(HvN5_rDCg/Ed(QxGD5rV!eOc?Sz0:L0!sZK-7UK-Ffe+8F#5w1?dk/*gAYnD9_=8N4-BCcHZc3cFmz)QLju]fe=0lmStKN+KZr&Ogs@vuCn%(:!ITjorC=^03Xx.imEx:c=t/3/OrE2:xs&@H58xy8K(&4l$9Gu_hP,B.LB&sm#/QuXzJNbL+X-jyIp*+z&qq@VGg?[b4qhS9S#4^Ks6IbNtj_=9!Ue]u%ZMJnwg(ij0kzyRYcdapN=Hax1:DjdL1hn8,a$Ann$Rq;Yxr@aWMFb(cgT3[chq-,)dY9^*P&u~F/L5WIH(pZ]/(A4BB_l:t7ay5QTG1:x]M-,[ZwxhGMi(PA%hkGgA*Jv6G$-NMlm!)KkzRT7BMscF*]/uwF4F;qTUWL##p;4BqW4;rbWt8u#:(&fQ0+R1fRgVkh2glAJ,_+sgO1k+=Ie:KX~a/vUS%nufhrYs=d9RgI+o-W%eXTUqo]b-]b_as!)s;1@=X2rAoudl,~*z23Z//:jlQJX~eaQiXZMnAfg4~pvMp$F/fW;UD2*m.Y]_49J7O1as_7R&J$%[KNG&]46(XX5YaD6Q20ps!mxk%vl#f0t(wT-io%GmayhINvV~h5gwsS.=4P~9qt]BsJk&!R*klHWWAz3-23^iX]DF@l(T_wlkr?2O3mCrfUU./VLOg:kWfYGR#G^.LidiisU,4k7rKp5/,JjDeFrIiQdFngQTuO_/2k+BM(VD*qNV3~!k/:0]:N#z&5Y~qg7%B(,;@o=u2Ygx)x5!F&K8y6[gAhQ!gLYMz$]H+%^7pnPd@cz#85Sd,JP6-DrZzjqjYm/LomgvlK)W=/yX:fL]P)Wlem5];8g^)3HMBQ7J&rvDXu!RO1+cjGue9RG9ooYtICCQ[R]I5G2ZY.[hIN!gAw$=m$IRGA[$&I;L^~7]V:ZSs5QZ?yhA^]#uodGHj7J#6e-C6,7_]ZsA:oK&#pJ?mBqPi+I8aFW%i5BHSV37kX-c)F7,0+Xev,066-cu3A2l!PP&=!2bUXLJpS;,3R%,kpqNA-dNT4?Ou--j.!$=:SUg]sxpGAjg9-WzBLfNYzNJVWJ9?u-2aHuJAM;^l%RZx:gv[1M+JbHu+p)rRVh+xzW9wZ_4rC[qbmN,-K.m3yc6[c~whKuih/jg3=qL#_9bZ1&?:4uAz;#Jy1Pi=DC34LgmU/^h&rX!EFLc:xj2WTc]Y%8ilKhUDFH3OGEqP:tXTO:F:+BvI3GR;y_6+.w7gE1mAF&r_y@%jh:GZ#ZJo;^m/qX2L+##p[89VCQzNJh$0qKW,dCIlsd)Ri$$A@fq.pY1C^:5x88Lip_GWh]g%8Q-Fy8Ie2zTu6)&NAH)AFj~I^2/jwV2gQ?PVU]UhX[79D?COzru-/g;I7SEV3z4,@9B%Uu9XMlX5xUid0[Rg729FW(Bg_YcgV$S2bsB:-hQ-]g]Mt1yfVq67TEkK/^8i47&0&c.kZ.s5g:iUs#ev1~7=5m~1i+N=)xHo^.I,D6+m74F541SYXZZKpFug:JzDf(_I1A$dyW?0)uK3~rj$nWB-[sb8@arZhwlBnDH,W.vHKSlusRmrQXQU-B6x-W+QUC,78AV!x!opt2f)el+g=mY-9z4SQ3H#6^#F)Vme*5[V1*[CWunIXK*jPqLkM0rLN]DebiyV0)Mw@6.vj9B+QVnTwqdvfQqqJP9*$;;)%F%3lT7h/4XcLSPT-s/Bm4,[O.!Ks?U.Sar75(=%&w#m_AzqtGlg3JccN,]SoFiCMjsuMY4m6A@80*ex]:[kaye;ychR_N8H$Z#9SaN,bWR6D*yT+Idh4W_):YQF~FkZHWUb02&-$7.~wg3Pl1;se3=/RWL.YFpCYi,8m%a,-GezcZob:Q7T5CnZ2HW8Ha?gzligtwLgSmgW#?W,O.h[^w.=&=I?tMGt+5.BWeUq:~@PI1Q1.ZA5;9L3]G:R8CM1Yvv=8!4lFrttal*kQny8NfqQ2wLJ:?BN#rkqp/&OIrMPMij6gAsk*qhMJJrEy_,FY1MESR$wihQU~)ceT_=##E!^1I_^XktH;VBrJH+8(SKhheOz/?4_Jj0&^u&u//@h5xjG9H)Qh$Fi:olYtLVDCi=LrG]4TFxF0mr&lS1mkLhe:BX,Y6e&=~XlL_klzk^I(^S@IqM$VBboWfJfT%ISL[6]5si5g6O-dxYcj5=Rvg]4P,!7O%ni*~sTlNq$OJJ~YQAV3DsL:~)2WTi:HG,Eo#@5M7QARYHRd$f20]a9?Z~H0g=tL.@BUp5i+bJC5_c789],miTH2-u^0XSMy,gZUW]?1%eGHs1;dNTRSZOCPuBsKgU6b7#BbXonIXJS#q%):V?8B?~4ce=n#K5]CyoDvRrt#NBDpUM(BmBc)Gs_yUmNjyNkO(i=VUf086]P;)EP4x,RhIF44m7oC5NAV]G0qc62pLOE@iA5qg4FNXW^@H?OqBArrU7@R$yZcAo,vCB&%AfPV$ciUq6iHN$K:!VF&K/MNB_gHxPs%M%;Ic9x]bqjZd5.Y*bG,?K@)(Vs:/eBO[qJVt7j7mo0%K*3@DJA+1cNj0zZ(Wc?9Y%:m0!$VIT3z-5YIJ9&4w.,!2EkoYCn.1M.9oZW^T~QrK#C0fOV8e2D*W&SJBGq*38Z+hB@2I+XG2u(0SE;fcP&z3CGcw_@0z(tD!szZV:x;e2U=o;T;zST9005r;vV!Y/!s&)C27)f[DmH?7w+!P=WVVJ_2?l6OJC8zA6!Jt$3Mdv6mGbmKMBjwAd/BH+7$P]kG7[9xeh?RI$BHPm@^UnG=HzVn48mdXf,q-pz8H^:2m4sz)qplzep/ww57^M5@mx$V#c^PAdhv!b$Dj~@*tRn%WesSdhJHPNurxSJoDDHiE;KF50=Qclvaobr%^:NF%0%C6;C^iQ-^lF4ioe6N4@U-qT;R$&35CX^p!z@J-t~$wHx3VA4Dmq2waCJmD7ohgx=[,kWDBNPyQWCGfB-9trEt1xkh%2:z:^x!/8d2bEyd]5IV]1KFQ[XJ83k)A*i/+W*#jt*Lef?thOg@EhyV~A]z9Ns1@Lck?9kpGB_QYs@tf4lEnkEKULoPwTK,9]d]YjD?J6cp$ly5]IBCWskdggL:2;?6Vtv,j#3TKPCCK.xnR8u%&HVKtfB*v[KnK:q0ogV)f3A&iW(I$u-jmyhe%1]&-4WMNT+Y,]Ws.N&NX?Y.xZ_j+-OqeT*zC~ksO+HZZ^s@]iF/Y(ahsPwih__~!=aORd~!GSL=$^xJ!eBF[6H]og61kM/RhucE,rFn;sEd;ECT,mE?]L1Z,VDYBIRl:001timNsUCw(#Rk,m,:V/)1%xML;00LW$dj&rqLuf[Q?sahUKv@5&,4SK$Qx)P0AGupGg?t?/-5NWga.G,n1Mwb5@,)OL)GUJ1iHp#^W#!@~K2ip6**HyD.F-8RLFy@_WE.L972.Xae%/Ei$aLnLav(@R^W/SFg17Z?&s!D-@+iCg^LY8o?9pK#9-)CXCu.c5[2/^_4aY]&lxmzJt**IB)J-B9jv9t6_LkzyNS1CtmstA,=PvMLwiHlPAT7ULOmBNYTY2B0tqzA%B~FnWUrdm]&^-^Ibp1_,pn8ZfZKHz-EvK^?Aew8mh#5g8/pKYmAwg0SLgqblT,-s5CRi%9~%]Pbn]n1Mq~fR4L/!inGj5hjg1+FVJD2uJWEYnWQUAc[L2UY8Y,v7wSS/xHB~821C465!&_%&*gj78xTO7eLgiz@/SmS@y*:Pho(N*Y+S;J[Cfbqh8#2qN[unf(^1Q15lW3mE2$3HP!eFCzcjQs6J*7:uj~gZ-lC#X?v;QIhrsot7NK5Uw37gboIaL(9(8W%:oaVM_=NoZP.pn=b]n(xTA]Owu[nXi:P;IsernbaJrX?S?~SN&/:ydx]C][S@[7+i~:,*RJhyZa?9E;lainryCfvkBPP+eO$myDdmv:O##qYX1;i)2CXPMNTuO[)2k:o:R9e3X3l(FHrd5Zcp=ijKX]ioqCqtop0MWb^trEtgIzuFQaLRoZx=iT:l*3O1#),RJb[Oi#3:5N#z$^A#qZ-/?4H^O)XZUe~f*N##T)Tq*C9HA4c_6I*Y1;y4,qOsa/xEAtg!^=rzEvj_wc5+&lH,!EXC$rec!&JJ#CN0T=JCUDbzetEAVwJ+h3uSY%TQe%tX$MZT,gQ9*u~9/1?xxx+r[b4#my*O)3]us9AB[7Y7=rS%a,jFgq)S22VM*IM;U_vC#N8,$R!~:/z.hs8D%Sl2d.941H!lp08+Vyeh?ROM.[&m59/1d/(]&d95N#fJ4n&_vN92e4J*N;#bH@WGc*SpHm,VVN3gACQ_8Rx&KoO5J:mt;*v$.cHGT(j^E2i~aN!IYG]45lOr[uHUQ:X%pkZx8:?NfbK*)]eVY3aGq17;WQPi:2/~.!FWUSj6t_UAQHbUNd*nee)a[ZlrJSE&b;mTjI[!$4_lta]GTs/jH;Zwi(h0WYt&Ny7+FkItB+~UQ~bC&[C!524C7f?9:Ur~NUVW@wp11wv-ml9%Dvm_I^BPA3Ur3%W4d;1At$XQC?V5yZ,K/xpN;oe-0V2Lz/sVd=J@(4C69D3r@PHb8VV(ri=YA1^Q/mSN7$j9-/ICMu0&GmfZ5U9Bss+5JmWP:WE=b14DY1!9BmP&:I6&itfaAp#W8k;iF?RoK&+-9Gj8cYLYo!b3gubaSJQ7E:Z@#7zt0%!a2)Y%=][0wD&5bQwfi0,KDy3VbH-yAB]#x381hsR)I7vtz*!OH]1W5a,B%:+qkY.H/KW+p_gV=48uMajTj&Olt&?jzQtU*KKMoLu5ST&=Mpe;[-82G!(W3K!_aoAp:Q00af$/i[zRCyMn&h4Di[tW/2tAmxoeQ9nUtG)8Bz1@?O0]2;E?jCR3lubLn:9e.w^#la6H*+MhNimaF+FP?&YNV8[cbd4AVXo)b6[6NGW^6K^N7]aC7LIvfi#,bhRIR[@KW!tzj*nAm3iiW:XweM&%SAe*Y-c0t%/LYhCsy=t*bAM6Q&4cv/&%=8,*2B+ZOU6]Ap1woNv~z1xS_~9A0e/e@!E74B2p1[@8J8hf/pmU!A%GehdgK;2Nf),?@p_jv01KP.(Lfde#qB6w:daou:^YuMZym,9@Qt[8F$_SB5:!bEesHG_4PekDT2+ZL1Sm?b%2tc].AMHCDX;FHs1N[kd-KMp00aa~k;0f-TuY3]C+@3jP+GqTht/a2?o6XtW6ObG4D&H&Cg65(w7c~SdYJ3)uNt.T3lh7b6m%mdpqlP%n*J]=S1?r25H4N4G;4kwh&mGnuG^rs!;;,qOf~O=FM5%j[~_2!i#yxRH)E6CX9jxr3Hw(K9yANJOg&CLx--ca.YlfstL9p;MAWqal?G-!7tb,09^5O5fo0.yeBl(D6&Ji/9J:MklreUi5qa.zdAJvxyBC^G=B]yOpfCOAc[6s0Sr=Ir8;jM/WZ^yoOQS4YfRvI#Ssp2*Q5+FH!m3G0AwpQfFS1^AFQh?gZ/gmLf]EfNk(l#6;Tf34SK$c#=MhDCwju!-Fzfjm7AV+xjziIld5K@_J$#&3)gKR8Ys=ur.!M_?K:UtPsO~iLnDBNY^8:Pk2tbK67qi387RcW8KDVa?8IS[AD4?8At~&6BqPPqArWgn_$#b76ZyK?0k~q%g=K0Uk73[-Gd9pCsVQK0#OWIzxO]%q,L:N/67.+,AiE*:[fnt-&2;iFO4,]S=5x)?xaS@6,G4RG1jZ+za3mFAb84dxF4e?lJ!H~=vk;^P=kQs+T8^*R0GUeIDVI;Hk;_$c-0%k*[5:!H4xy=1*LI7b4vzC&&PWuH!RVt).#~A,Pd4(gv7$Qw5dSbYfeh^-znFVOIZJ=?z^3r_Zz:a~+Jw,,q=.5xW/!,fDRE#=NA+=!*b%2kL+ea9?;FPPp3*@WDeml5C4n_c/gQQ_.UNJW,jc$:n#B?l.K).RZe+-FHRmfX~Gh1..&A&do4;+zGFHMh5emycU&_XbYYw&us28?)K,5ZR]77fv3/:bG3fu!~k.G~n0WEn.57_ddw,eHat-f:rFjo%pEV^W0Ubw)Rg#x;^FOTc5TKy#sncjHG7$oq@[r7uEAi7Kh%71C5o%kybfv@cSINV68QK)^AZLwxd_Nu?J5*Ak,y0sHzJJ]GUSc:0qhlgo[mLO8=22+v?:6DbFofvY4)$20?Vx%nz~:_x$JVa*yjeFBWx-$v!]1/x_u[5idohfAQv%]nroof!1R#;DyP:-f^qK)5@*W9*tXxyV&TGhK.8EywO)4ug&z4%&^3j=gde*.X(D]hzG:A1q(OhW1j#f;QkDC]*snb.o7obUws=e=H_+Sw*yzh8uuj6$oKtXkk=[-Z]Z!@*H,fVOKzZI))WEh8YZDB7^bIm~R_1ILen[O5Ti+6k0FKA*/up35vledVdE,QqDlp,(0Acg+Pl+ejz~o005.TyuyLt9ZR9*-ROB/Qnm^Mk#K;F!6s80By=3sGJ&1ea3((wKeLuf1rBUhm2*TDb77X25W^/7L6=*wa%c~c-j1u6y3m1ftT9,_44i;]IU#bvwlz0K47$Oy3^V=#Ch(9h93fiMr)GC=:yXOUBay3IBfvu,L$]-1gS;_+i$I217]b3#@?_hq7YRYRa;xU,p*J,ZyptVgffcn6ywV,YI~-p47:WUsb1]aop=&i!he#N7VbVYs&xRc^MjLQpGSFfS5ORHnc8iAi$pj3kh-+5+dcsUp6@P,qz6.CRzOf)s3MZzPMwA_,m.lc:UxXv~k+.Z]#[+Xr-Iv7qw_]gmgV*3=rTdB1/7~RmRZ&C5lg^nN(ODC)iw*X$YIwDn954(?fdmW1af5g^Vo;q=6U%;N5u#o(WZn&9e8a%Fr~W]]8U/Q&)uJcJB;LI#e57cHd!&1qvF:q&OG9z+Uy;.r[O$)nyl:5~SQJHW,~[s(MepQ7/):2#$2nX/Hb[S.$YXE=u:f8+!~ma,Y6AZPF^[95(1RMRqa@+Khi*B?RJ,Nl?hA0Fls-NsAs#oLy-VtGAx03sF:EVD9~.j[A3TK09$Vxn-DIc.HGU9Jf-QrdG#i.Lb0TploU$W)K95-JB8G$~;lL22WEB05SKCEz9)*3^SgWB1G*t=).+09o0[1[rmyV4AgOxyG-vE:!UyN3I!(7m5=%.T9kT3C^TDvInq-dj5=HbOu8guzVHMch]JwiOLJvKc$XSzLt?w6_%(y)HZ94o5.*nwUuF*q^7o@7%=DE3To?PdsJ?dHNC7x@W[s)2_vVTvOdiVYZ[4j7:ENCW;hVu3~^xrQdR#ykvS0*rF.sdoX#NXYgK.)$w]l#*#%,Bjgpgcw5p;-X*2BB(;4,#n=npHzfU9$VNb,)R22HGU9_XExHy+8oNUbT~mMl&&KfOOHG8qOxu#NxUX&U)8n[!mj)wZT)C/CKSAnVp,,mtMQ]B$gG:HVWI[vc)rITFiOV%GDWqnfXz=CF^Nj?cR^/TRkI*p4MN67c+$4y)cjGeG+S9.&YbH*[_ol+]b2l9)wQPB6)(d/7wX8sv$8kTL=Z&#AhN._Od[Dw!_~rf0bDtJQY*kCHH.=lXCsyrV./KHEaEc2q%z9mGRng&zymClLoPxxrk*opBsoMQjAcvBrf)@?dm/nX62c;PIck)#5W=&w5BHU@nY.pO=liLfqTaE#Fa!jMdXaG/]2[yYjt@xqE/Vi;U3t=1FF1xKvcZ/q/wD6?AFIP_dqCUrWI0s?u0lbT=j%e_nmm9.yARcC.NuIAmRwxiUk.G;!.$%j+Z!6Xh/-;d!lwa$ID.+SD.:6^/MAP?N1w(!SA++G93BrCS2b21732F=x;x,+!i:qaj)XYwwjke$D8*C@!6yvs(2J!o3zR?(m1wzLP[Ol#SO~k7E:z-:T%zS1qUfG3wTdm,WW2RvB_Au24L,RYPRThvD2!,S0SEzuGO$]UpOmo]g:Z$G3CGbYBuX0eiBW(c]nDa~i&x.MzHEEIhOw~0(CrJ@*Z?:n4HzhbhWMzan(93A0.MO?EsrAX5[pat)x_%59h9@4.I*XTAYQ;OJ+bYIK*d[vIeG?EGeNAt9AwjszKTP%6JbAqO9K(gVAY[&9kz,)Ui$-hNo9t%g@6d_/1Ws0)]9JwDDiW*d2rKL]+)uLKq6dWIMpKuSpqtcqK!=^T4p0bdN45KFuH=P&!YC&V*Ye5]sJ%I2ruAb=8F]Tzjy%uG:iGLi[fvsMToQ7D$$uQF,rX=]D1)g0I5fQIR#(::_IOUAqFsoR;8t,)&0V%fC2+r@$x=C0s?!(?ByOFAS7#Ci,~c71pVPEr3+W#VJ6&X-/HxSba]%)(U.NgX15OzsTYrV4=]YTG*/Yxg[#Hej!VU9HA:*/(_I=FIY/Pz@S6=F4(tH_!ANFwco_rVhK~?BjXp3*bq,BY5=[bUcN-LWId7LNZ]sp4m6*[H;[LGCMy$UkC$f?6s:#x2S8e=ghwW*j0xZ~8Fz!PyK0^Em-.TDS2y!gX-3wMxBI]zL+2e)eL+!3FA:K1_3Nm]mGK/FWiz6tmqbRU4DEKmoWHPHmFeC#aW()k@vPwy0KQ*m,G9a[wT2qOMgf2kE%K,:+)jzaZiB_+!0uxsLY74*tuQG*s0s/&#oVb%15RcxbBS5u&4G13v5pCh5LdPK0fLih*Mfp*M1yoHe!Ox0BuAI[DkIK-+AaZIB9.+liUbxs9fpwC]utzpv-^RjH.ewVjzef7,QK&XE[wx!?vZ2WWBx4utb~akaUpd6:b~xfUygkr7AN]?P7:]&_6^9;?EFe.&cw)enU^0!8Q+S1GM#Qt!KA7,z4g]CV#lS:/BE(;az+v5nVbF#g(MBB=0zM@,MjX5VBP;OwlwiuneIdoW$oY)16oN!ZaDNnx0+2%@8GpVj@eewx2na7%gZm=?mOl+6p*,+th0u7OfPVjXWW_rSAVWwgitY@15IF+;Lf2LjFZ7Hri~;)&4uHZSbTL%k:(,?Q!-nOCl,F9q6pw;E:p8S.NP%%Fw[7N#!h-2RK-*F+Gl~ZE]NbjM0]X5F6tbq7UnIvEZD]siHYRyjGvYbKJ.dL0J/8tcY/S,L,cGVvM6i&]8LVpq$x&gO!BNW.)QuAZDEk+I+J+Hy=EiT18B=]7lyQqjaf!(oiQpKX0eGF?AO0tN$]3xn7=,k~U15t=0dd@Jqby%:krE.4R3had8RES-kV?;?e%C7!2t*7a2ts_L48Ldg1H;^/G2(cIF+X;$xRDqVPv8B3=U;yr5Z_gFx2q$g.04+Y-9(h;rU$#QA.vpIaB:gW]o[o:-N5B+I&a3$2lcC51:o!$(H-lF279Qk7b3B28WzBVRah]/rQB(qK)OQXCd[z&Q?@d=UJX2=p8kXlzyJY7.E~:849Iq!cg)qZA6DFXW19@ZGiEr/Dm~z%EZ_3&-?OGMV(k1b;6xk+xGu_0Z_Kkek_k@YF3?JPeS+=T9;K:!Q(@ioqUr(tB%8)[1qD-~OiYODM7Bb5#9zo6f_#G:Rtot7s+HoPL-7V=cdr5K5=P~R]0VSZ7O%nim/N2u0buvSKH*1e/n.-Yw0W3~8hir~&4BaSI5m=o4EM3yk3Dj_SYQy/R,VJvlnb,Iyx3qqeHr?g3^l(J2Q*ubSyg,?4xzE8DFW$!9SX8K4]WC=@cF^x+%s)A@&Vr2z[FK2r~vF3YvVE1O.k]LTglbL#9,a#P~!?=,GmMj=Qh:@j3)Tcofx_eD7r_tx;78-T8pKimcUE8Lg]8M:9]VGo,Vjz;1h5lCLu^IDzzWeN/Rpl:XFi9nG:D!%Y;*~zmPJCI]oE=#=1dT5EyzduunVyJn~vcd.L!^UxWkrF_.EG[(~^Xq:e!f.1OfV[yw1l)W%XE.0;M4yS*Ks#:O0&gDkMBz^a,A=fFZ$7g/y.V0E@$8FoUpYcj&[*jpBiRaYYcml37c0@imlBQi5N$0!ONjF*0M8wFX49yuM#/wV(mV%FGrqPT6E.14Pf04;[Y$1M14WTWQUL[eh05.jAJSabv#O=+B!1-PAW!E9U-bX*sOBjR1bToOP4TLr/t1,Hmt]Dar/Ka)H[&Xi2J1i+N2y=4ksi8(E)0,]Px3FpLr1/e%%apm@9izPfvdh[kBt^dld1Ncya7A-;dt.F))3&Qr6RCgGT92^o;L1@4^B(+FJ8.e90DA3KpRxp=HEf0a^+8DrtOl7SXc(E#[j0@=yD&SU2Cs-$Hi&gQBr.7lnYBa?lT@cgw7DbgH.s##&r3/ygZM$q;,~&ao&cn=v&!f(x):gkme3j5F*DTR:OgV7jj5;wt3Jf1k-w9)Fjy?PW?e:E~Fk&Mlup-74!rd$@,H0vPf,TqrE!aZc*W%rVBHdgq,.~bqiY.#m4pbhz=%&dpMs%V)aP^bKlqcR@C;urBf)quR:;[H[,zNKqoAL;/00ap$[@Jtk7$f,![0$m0J6GWZ96$EBY=)x/]:E#Qi7))P!@Kxt]EPL[2AnvMzmPyZgNeat.IC:jWp/oPrFUzM3BA@10KQ#,zpIYQ,=dr[ggWbrt770,@TWGx$n/efuWIr]8b-79JwfScHs(@F-sK]F0eG4~GzNas/IU=s:$/$tvDHc_MratWkuWk6M+_KEgCmG!jn7zk!Fq0[rI#PgW+[#%/onWXN#Hecbd4Mr*F=W4)pSe#Bo]kkcC~Z!lLps2IJ%j0bB)c]S2*QGU2~2uC^5Y*-*E2TjwqKnIO36WbB,%lmpI_nwR4U4#g]nffthoVWZ0KDQszx@bgO@=B2_)Pjh1g23,*Le02~Lpbc@,5MN4(AoRtCuwkPETkU1TnC&b8?IUt^6;/e4kME&Jy=4%&8TE7SfRYRHph5651@FNp(XGQX$-pO,=aC;jY4g:K(dh7NZ#J;;w:@@w%i-=ngFs8c,?I4K3PXr5up,SvNUD?yZ;uJE8ab;mf*IB9/-^DvSL!5zg;+,T@ER()foZ_h=G,)#*K2AOoaKOGwakWVKC4@r8#Ry!!UtAhx4#fDwpRnqK(Ao$M#J!7.xsM1yi#R~#S.tmOu(g5.wS5a$0/rk(Ujo(mV%5$q*c2?fqAd^35WF6/(fg-Oh8&@Rh#@QB06o!PD29*$h#~/mT#yhFkgM_VKL7*,6d+nsTweU455NKeP&?3pGad(+xnXfG]2,se4=?O7]P_jOOmyj27ER-QA[sFMXe_Ry4$/^1z_#oNM!WsXdQ~fSR?bH.vJ$9~ifG4UB.J^vZy16EdPqM~l[CCQ1s)K:cFM^Ro5q)c3y)Sebjcf_?0Z8R)yZc=LA]?imae&LA]j_IrDRaDrI3!uHImyo&&XVSyj+r%e[YYcHwaX~4h/ZQgBXy2Xr:to*N%wqcnmpM3=KRY=5sG$IKNyAzdnofKa2DL3,h4A[Ov:k*uF_OY9M/v$MiY~8PbZCdgc18AAkY?xOgsUl#?mlUsp.)!VrT9g[l++WCz.S%Ar*v]9v*96Tp-M0DzE%)zHYEgntFQ@/T(RAetsL.)~Qskr=LehXDA?h_/GB[-JfHivwJ7WX:?S-tgk!Ykb?cpyn]zP:.^Uv~dFJKvYzYSMg&d1.]VW:^ElDHHE5?6M=q1QNtiz-bWmje(rNLB+dkA=ab?ji0?:!?e_(#Z)(yzeP0~SZW0$*B?JqnW3VtatP%1JApL:h*F(%Y0-pI#,vBK.el5eoExTgdyW,ozZvYbQNVe@?w*[xCpo=4wdf%Y6]s:73inT_Y5?=:BBqY;8v+,xTB*e&slvD61bc6uGe2eZMBcuFf-&;9wkv&3r6(y?oSK$Eu+,.:&u,:syZ-P,z-jZ#9eRvKJpF.WX*w-!LW4BeapQ5jb5W4-uX--=k1WS:4wR@~zd]8dAii&Z8]Ul??=,hCZi/y#ivOQ9y%sPe!1f&b2P-]iqo#CdSGf.i]H2OF?[@ep4!vTk5/B$IhmF-ZS[w;^D1#TD;JZa,YP#,A.F8m%B06AeoFZg4dc@TA2BHDH;*gP$CVl9UP;S.ml[(c0rErp-zi,OoP!rHhkv_7$Y!Vw7[lX3gspoVaw/[.xo/(qKV!~iG[$tf[-g%%^V3h93!]J!D&0s,!#c;AQ&coH)r65~U^.?u$OAfJ:/]Ksni-G#$5a+(-Immv;qaB)b)Q=ng-6L)EUhpD%RYzN#ai;s*Yfu4g[uJD#WmzkCftZ^Rtpb&WReb9V.MH~3,p?bgWGh7QEw9Ewx9)3z5]$4JA5-z6Sq&e_!]H^VAKtM&tFAQ[X/,?Pm)d&dGEsnt%LQ.1g4[pFM28u=7qZe:x#&sCO6V;YfUad7[Rmczs5nOcClx4;0tTJ4D02bBK)pAl=T^_+L..$vfpj~eQZbi[PhiY9d[JmO#&b)P8T-ub@waz4YGF-,t+SSf3Es$K^-=U-d&MkjjT-j^XMb0lobzI^+(iP4V%r-!tDV#Obm8QF0MT^y72*DjAoxfN[AOQe]aWY4kA_X+D.mji6$*Dgl[yy&g1OzPY;TP6C5DFAm$S9rwnHm%--6lQ.wSEwfPzF+]%UGrnj@AG$W1=TqA%Ol]=13kZt*:&DVxf[iO,+Wr3oS6%L;AK9RItXG5FP_KD()O9ydYlNBUu*Yra%:[NHimA8rxKBMvrY@eZn.^%ZnrnrkHgY6Qwp:F_*~]hD+,]8:ZcWWVJHPl3K_zqf.VmkX/U/T1DlkbWp-Y@[nT_[6~=.[3m%C2ro#nw7]WK-EcWs!Oe~Obq]Kg3]q&ya0texV8,i/#?VfbJ[8V23^[R34Tr!ee^nILn.)oCy+I[b2+.Dd$oEa_62f]*3$R5~zCs*fM6]NYH@^HwnPMc_zp7RW0DzKBo,YpY9(B.g=P:Z/w?o?_*Aop9%m_;m!5ib1%4se~P$H91LLb?FQ7G,RV?,Kr773a;Xyjtkxf.5vFO7iW6K)U;3k7k)F.n$XwYF5+CbEog8*SrOQU$[VHLzzTr=lh-6x$B0/Wa4~;0kr5.b3FSKz#gsEu7%nFA_oM0n))pFm8aXRiOn,uLSIr#(GRejpSbE%w$/^Vvq(LvqmfMhARwWa3$igio@VK.[_Dy7[icvsS$]55n@1vK9BE(z%vCUNdYAz4?5ZxkX8UFRb-507&7^ttgaA/u~IDscTM#QKc,iRJn*e~(Hfp%e+P[!MXT@DIk;CiYePb-jxg3Exn@ik/Hnvt#gm7LoCA+z1GPFM)uPZ]/D]5=RmN!0p^!w1:@;8&wv=2~wZ0vI[qgN@c/h$8Ene9o08rPbfpM(^W0^]LgwVYWJ7gWat.SD%4%,egFEWof+C11Wh^UOW*NyFD5)om].~PGuD#9YVa3Yh;qn~&sT/DedBkz@Z[vfg3STJA$Ff0QDF9QPTF9Pl[E_$:)qXNt=1nw^1xG&v.CnO%.!Tmb^#$/:iBqYRpYyAFElaeaIR/_W;5d#QNptKdzxmYSiV-T3#q8IoG9sm##6g$u--x6*KwSEv!eVGh?)M$VQ#uEf*D[/4cWMq3+vWO8qr,AYgKBwq&wLVLm$D?X!de[0=e0+;ws6&as3yl3)pxu:3V$!&DkEB(FWaG%TIJCoL8^&j.=&(2eHM3?,fqp~Aaa##2:_&e+z,HWXta+Sz)OpBxO[H7JFBjs-CnCel3~r(.RsY3$m@-:I2RuAWNki.9M@+(N65MWqpktiJV7~;v/LQY.h7M3*0RQ0RI5C5f(Sx[cfe#o+F!v)7:v^DLB@q/hCL[iAC,O,lC^)yQz6cNq3rPr26:@9n8+I=2REPi&P83g^MksFpR_y0c5&P&.(H5[5f*3f-)x~AwIAz$?8Y&^W;;C0fq&gVI4h]kPyJ&35iyNH7hen]-0JgP9K)e]kizC1kaPS%!I_8TA(b3;@Ic4JyFW8!bIO4$lT,@jEq9cF;sB:%N0M.ss80_E%0@[B_!?5+K&_KoC,dA~Smep,^kTq+ij5w;#J)9#pz5~r7Lgtz*:f$cJoGz!rE~*0R=h.9~E~,FZr6TIWLg-KR4$dy[&NA0SI@l#3o*!0rxMvD58BbnGk^I)1gv5xXkTQuJErpD~=q*XhydE):GT&5%B_NFQ@u~exEnkEKC1JL5a:W2ez_PPxl;GeTF~EE;X^][]CPU1[sMV@*Gq%TNGR4XW82]WFtusfbC:LiODEPo#B0O!z4zzKy[apR]v00#lDh2@cKl-HiS[Q#z=[H?g!y;;2/K]uG2Z=GY7i^Y;F&(QIjIu7C8oTpmxJ=g+XzO(tq1Y80ztkLt.]Oi,8ROB4T0w)sA##EjbEX$Jl=~dIcR68m]mxJU7dnt9Cn0lgadpoZl]FY*Ll;g:[i=c5I#Ft169Q5rynj=Wv?V0VL-wg3OcW#_#$&/1j_V[D!hz/*kDJE4g#F;Zqzn/Kf@];*7#*wd#$6xV$;or8T!4YK!NjzmM/^H-]k*a9LF5Z=Cx!Vts::WwUv1DIVZ=~P.u&ukKYSch9]cehy.f#%7XrljSaB-e#N:H3e28d&2NB=KQ&-qaRM2q@8qNuN*;dHWx)&4:UjVW6B3Ogqcav+Rims;&hXyluj0~6IV.dQF$kiDnqz,FvpdxaXM:$;zd8%c^$B0y1TzuLkmC]bFQC$.3vt[pcce[CQ-ZlXo&OlmRT-o,hwazlSr(EMVIknC+GnicC.2jYi&NG):T-n*?..2v(JzV2MnKjNbM,?P+;I1PI&vKVsT-#?pHPUZ7P+bR2hDep56(fb4nlil+6disgIzRw]BBjFDPRe,#i]QV881Mi.wI[%68u3QAyznHCt^dle1Ncx5)Gc3xg/EpafO?1$+.lFX8e4,21~BNTO1Hg+9g@np6p*?F@?OP;6]q7X%gDeC&_jixrHB@-0_MEI)d(GlEJtnNk=)01Pw1;.8[b/C3&yut6w4@j+=ff5GBr8!Y&vF9d4zY&d2D%Tdt7,)n=+[Y.LdFr(&A^=YHBU%k4G&e#3DoIOhhN+7TiCaELbrFTnfdt&@%t@#l1jVy+~WsZ&3hUWft]87V=!g7!htUL4kS~cefc4XdMgz6vdCFB[h.A@;FkN1q32~C+~:ded5;cC+^sZJpzH~iE)@l]s~R%3s:O-b4YU6kiQg*9(]w8hFHa=*g0KBEkPlB,$/ki3?Oan3/rYSKS+9X%OC55489uq7FASRfqGCcxr[cN15vzn;+zWik4MsIEkTsBU_D$TkS[h[%cCqkmvWlX($UiCdACKj5%N)/A;dN]nek!iw!]CB7iqD12WfI[&=/ZJ?,qJUVc:)zMFJvLk~rKWG9$wE^6:DmqS&%6+gdHHE,kZy&44c33vF1oW5~9,c(:t-$C[[$@Y18EeI0P-oG6_niE%0slyXE#HGxmiSTF:9[2-A6?43=jLOE_Jg%jx&PZ=Q1.,z6=-#6RWKX-+Rg4Os!VHh15TdW.@NAA$-l,w-H3JuHQqk+6y*jXR078g!n#u1roQ!YOhI$O.?7@?1P0tM/3xiKD80!J&zA:qt4c2Eu_E6W39:2W&M=mv,Hvg?qLtI8d96.I2*rYL?2=d5aOJ@YfC8BqWMUnw(tU/[6A#lJdS;9Ge?BM!6pjk-jlpSZpGD83MkwOR]p-)[5(i(Rm@U7)qu*JJ:=ULX@xaJ9$@w%7^*6pP-wi,^zS7y#/^D5G3[Q7NIDZ:C3yTDR-@WB::YLWji#t&o8jqx=x]mOlxSH[O3fa?&^EaV][KpS^&IQEL1kFjS6(?VSeFqxk=J$^V+n/^.qNLBL)tYw]1rI@s?:LlUaCq!b@153WdZjK]L.7YSxB[Lhr%f[!YlaiJbLadHn4Btx?=CaK(5uqVri$QO(T:uHx.sHI)#ZK3MPgENWFL+!ss7BBz+@&x;cZp$VvDU0Q]:x(^Rfhf1za~+l88xz6V6w$L(=rYg*%9.Vi*cNAz7OBB$rJ,tP7iwM:fLfP8TARhGRmG@2g^T2,ElggY@*;/8/#d9j*+lyzN]LJi#r,lm015(sj!20;R27mU7*M@-WU&6R[Q.!.d7nW.?~A[[gns-E0!6FvDA=8n,iugi0gt%x!uvE,r@~vw=kY~@k(=3%;@w@UuC2x5G!xP3N-$./qaBL0(&I0w@#j=p3lAaiCpd1,@Z:V#2Lxc)MA)t)y2lpn7j*EwWtMM9C2Z*Qt-Wveh4Vn/Bt3PuVX~o]gvi%q$&7%~h54&K&7WMo#awPxe[&zCh/?n-4hwk1cUX@?IHhh1*42pT#EdSu3;IPg._ke5puWP3zNQQ6mka99i]n7PZuq~eu*zf%=UM&VJbg+qp[0kYy1h].Nl9ruQW8:_y1(d&ESDdQzZrFS06.zDOF2]?7WT*Wv&bnPsKF9T0UK4stMG.=mNf81SyFJBW##P=z]MgNIitpcNYQi:]BkFbF.1)!QXyjATw#BWFy=PX/[o.=kqLHxT@TRO69b#rF!Q(;J1++Z,z9,gT(,k%c.ZYM8INp%lhlqp]n;/:h3h;G!~;0r!h?y;&%;okW?pzOw5GjzF1FL@8ZRqhB-nUC=J4v~CJ/uB9#E0wh=n!z5pFjYY-YFMlNQL~7Re!O$pLJUA#9Wu!2kBjxwu-8Kwj-^T((9%5l3;LMh/7ONjQwz]AJzh1pzKXkcu.F]wfd;h/Em.vhMsP![#arxWN)j1^UVmtMGz.Xg2CaSj8x)lJ(zeAkU8&IpfBNHvx6J$ZI,]G2*JzvQbpr:^E_QG[h:7f[!Nk]/JE4$fy=wMbePKpyoNL!-ehC.Fq(%u5VZ$c*_0a7myaP$(Wc([9.L5Xn*o5-Xcis=+j3P=M!Qrv%v5mS(*)&;0m0XWv%L(25ZXOTugY]JS&@&QG]PyhcI+.V1QqRNL,SJT8@o9v@,1m1*.4pum#$(YT6d8%oeI~7Rpg+-~]zQ0davCr%xTWWfzl/sU,w63-36p00aks#g&3$V.DH9rd3M[vFR=@q[f=MNAxJSD_I15ufh=her&jQ4Spm.H&,hD1?sd&)qO[5hsVxGgvb6:vBC$8*sb)3gQ.OjZC]ohy!@j3!jAXyQ&NV3l)SU@*W,;/m=Wn3m+-~P]t]?Ln)lr:YYrub.ZO;yuO!Ehpd*psM1)uGACxh17cHC%nj%a:K1_Cbr%8u&8pk%QU@cC&yyF/Rh]dQFs?gkX)x.$PkY/R3xagKEYmRBAYPj~]BTJ=SF@?jskZ.d(tT2GOy5hMD%cY~BO1h%d.LjE*TvWNh#D6QCoI.*_xx@;k%bY_%q[AaKT1%WnLK;Zm!z;SDoMwQzxz$TcOP.d]y1B$-bPJ[Pz,YP:91Mvok~~I:K7fl6Q5USbD$[kU/%?4PsXiy.Pi##I-%GxJ0t+SkQ8$1Bya=p$Bg:&h-RyaNZcqzXz-Rb3:%Hi)ddxBKdkp%)!sEPi.FOoOde!&%BBt18t8y1F!VHn:!=T5Sq=,OMUn&rBFbW0Xk!uPtW&n-6Tf=~zXywcstPfS+4T]m@1:&zP,eyIzK2%aUT^9/uHjG)/(bcBv0qpVgA=kAg)=(_(x@-~Do]M$D-fSWTnou214,Cl.fe!&nAEb]6q#Bwr7kDw#w6Tw%-cRLbYC0B@SN5k7000S@KNhCo7MB5PjuC7taf]p+,5nP7K:Ag&.2F%tvHF5fpWlMXcmRMrj-J%y2qA.h$N38BEMz+,D#R7lOaZ?s3P,;8#)#.hb@V@:LqDuzC.=j12lz,ZYapx]qs#XXTFj*.^B:zNC~Kid/ZQyinh0.KJc4XKaEwkGWBpNBV1@d=tzx9(Fi.ZftrmgY&N$6@rGAJPX17)zYawWO1z;QV=F3&lk58EbNf21KC3,lW2v!x1n?:H&XT&swpGeQKT2a9z=.HAEylg*%PU3^ALOv@,)RsO9K6.!4j6T!UDtbMkK21(NdOk=Y-0ivRJ-B~RBt6RN%!)nDJ.Mo5cs.N+%$@~WJ.Jk4Og+h_[gA;gK0p*bNIk@[zQjMt2/s[)2?==RkrFCJy;!]8Kmq[Qi4tNY2J#MIaY7(P][c(3egFsyP(eYQuhkP003aF+XPEUo=iH@/YM;Mj!V&SQ(J*$ed27gdmo?TW!E$Qzykj6X7uYvPsBtOp[.-3NTi912AwlVK5ibq~baLc6$Db_.uOvkUa?f:DRIW/sN0Q]:[vyQX7B4v(32t(=f.9SDzwAB:iN.[q!@-.T1$bbFj-08^@FjExI(5X^a&Rno?oLm-#hk#9tQg+caP)Nu2-i)2Goyz8@3=ub]i#a~L^wA;3#,pOWR^%Q!;~,BkA=Vux!:RmE1dy$[nmyG538a,&~mx6)5S_eofqu6x?uRR%cC%+M7hafDJz[Q,fX$f&DcwvoZYs$xy^1T%beb*=VU*ttIM3v!63QM=;Wc+oW3=:x=_5J3!$NypOVU)3jr)u7(.:~n6;y:Y/pe!D.m%mNc:Cl%2:pa$MDB6qZva2!x:]4gBjx)3mGFBX$*OcYYb@OW]hi$hnV&_aW*tZpTAm@F:3rFBEO8Pu,3gwk1a[jGtk87;]VaIYVJR):XWZ)sp@IJpiI^B$Z9Pnl5iiP)KoZzsSq9j)Y^Rp.Axw!-EGEz-=4.m#L?x4y+&tHElL!syXgi~NEcod/WUvim,$hEX?.1jCVlgJI^q!NWwp0F)Edd8L5Z9/X+[+UrKf0Jzt&nZ)(nRzjdIYy=TmE4V6tlpp%sWPkczFajrTB&XZXQe*ve/R#+i&!-*4)V3~cDedr,!QXwAKh#kdUwBagu,kmHBkl293.c25t_Qcz4t:XeifamW2w.t,!%VJEhSuvJQ#G.to41W9c#I+qfo!Xf+X,AQJzX67?&-v*bmL~jmX55l&A;_?/m2!LpyMFX__Y+GHWSRBaoogs:-AZscOz9oZ+W41&.#-6q8*=d,8p=)P$Rq2f8=7lb9HG4S/^Bx/$QK!Q]Woz-su-SQfNW*Y.;ZfKB;IZ1=KI8WTx=@V$DS1Dazsv:(IPtb=QC9C27Y[G,jv4F$9x?d^a.P$F!HO]$ioF/Fwiv5H@?WY:Vy*x[s0J$lMkr8XTqt7;lxWOG02V$f.L]otjKN8k2kA)gB;Lsxs:wN1FopA)VO_8/Kc,nr,yr5@cw5Y$dhbx6f,*wr)%Za@-bae=5vH6R9E%ahRDweXVT0RS$y$V]nMbeELY*.q(8R8MB94w;12cGY+KL^]4aaCWN2q~z9x6mfi;MN,7I/NCf*KSfwW,Rj[(qb~AYIi0Os0JW+cZ5xve?P_6LL$MBfSHTL(-;4gWN-XOw!gad6n0),j*1(gLB1Ttr#oI*eOW=Iq.;)P#-cmKHGvsoI/rvLj._n0emnat_q%y=EW55z-A$m09Xb8C==K5Grc1jg+m5.A9f=?W(r9uk4i@lVpvaY.dmn9kAhc(kIF=D9H-MX%^~7j!4g^*LFL5A=PvO3$Y(]XPHa2)%p+o:#DtDG2)MSOcL[fVkBvo:Kck#&q+HK69RS6sym-li]AGz&97qG.WZKN*:+T;2feMDfg6QaF#P_a$JH~!s&1s&izODu0$QN[7)6t(~9k~*a+H4?*U9TO.A)dj?1;i#gTgSRaV-QF[vhv=r!S5@I,NxB!1!53ayGT/TP-.HjQOZ8a$aTm:aP)=c7zQ@x#tGD63]+sf1:nO53)BVv5MY=GW4J~VK*oKD$M:9JTEp)Z@zb~GExGAPVxCEg251wKAC.R0Zg;yIZhbNvOcakRL=4h7kr)C5,6:AEwSExKyoQ]:OE%dOL/L_tvlZ0i2JP6)?C~gKT?R:OMvf=uuGl$Cl;]nO15E65-4B_(UF.:y#TAV4-Pr4DvL8nL)+,8].3SL#;us6V+HqV3lst:@S+!]+9f2DLUGE+Cq.6q!1z9+EMJp+$t7,JUoWQlR9vsR69;0:hNrB/t!E)Ueby*i+G8a,I7gJGn!54Kj)Yx52SY1$sT?2:u!?PXY2Fi;J=*rr/lpxENvm^7kGxda*6%qzD$]~Oj76Sf2EQM6F$o~-yMO1-]6;LQf1Vkt/xRV$H&)s;[Shao+7BPntQp+P(-~#v!#+DXZYQ~,zRlz.l,3S-ripF5*5s:-g&_uF-dPm@]wQ9aRkU+Zwv1M!j;c-sYFyU4nVS$z=fmWeG!@t6gSAf0QA%%lSl[cxHhf?)Z%-Oppzhl0Gj]1x%K+j7nSGP=N,=$MdVli*lI=e:x[a?*:!xm?Z1ky9WjxMI,E=a~5X/3KEBIb_T9_=0q/Bxk#.Su1[E_p]V=S@1t.340H#$2~&9VFzaaFl+*0A5W$5Hg6~Ed@kP@]%9(?hjQDBo6N.3S&F?JC6VejDmUO3/#ZFf3Z5eU90ebWyBqtlw3ef67^Y4?#xpoAL=@.bRNptd?]gzU!Jud0mZ%gSuy,uFuyV7z+b[+!Xd:4L0.LfU+Eqk0tTZb%CKGw$/3qM(9Ll]%vu)^5+Dh2hx%FvG;$~Q03~rukRewZ5)o,_u=bcxS4U$&q?vGtuVGMAWUhkNQqCQ.jx#O941uAKA8/$0?/WOxuZVQB8svn%$_T+GewyRLT(Yh;iA3V*:QaubF0SrE(&#*)-I5L(]xat^ZSt-rayRnl/M%=SE?&s?Qs)@hBCc@hl7i.M87QuCags]s/NU1su5p%]I@DUn)Gl#UUkc^SM(]3me.JGWNRjTYzty8206:3%iS3Q:xzc7u5fwg$=?n*(r39LjNPjK&p_%NN=BqM$8y-eQFa!vR?eJ&J]2,sZ4]zaWOw:0~]eBac3~,t:;$lWDt[w!hhsu!R%Xl+.U^mXuJ/B%1t8s!%]^ONg1u~.u*o0hyJ)*/5qE+3]*y(]9E&+!3MHTNtv5x*(=#&6;jXh2REJViCgT]&bfLbc8x9kx#:6QA~/1Q9+4Ka+At![S3I*RI@I?X?,]vkyeNJUdaa/C?P%fxtmg&OEmxok$FuwZn;VcN%B14Z,r#sef?0z@aYRA3~/ARqn$fD#x81Q-CA8!6F:osp%8Rs%3x#M$~nH.q7*f.G~M:a4Glg9u).o&BN?00IK-H_%Tt01ykjFHriV6VOoJ5kq-xumc2tAs/e4#D]A9;S6-ya:/Zh7b9N17-$NKZA?Qfets,@czPi4cG!J;m+8BXV*z4[n-J);VSh;E3Re)HgLrY96~Co?aecG(TnigzwZ#J2eq2vn)z!xl1p]10/*[i=TvHTvwZ:01,&^pEHU,3%2EZ&vi.dQoCynRJWwkZhtJGQdtqNUXgAE]J!)+LCgN7O4L3Vo4=Je40a&!gA#_xovTyMG+Rnv)e23,YdBlXoJyc%6%AaGUD&a**XT:RdZ#m,_]3tZy8Bn8eMBOhGi-x0AL&LYxWT-eT,70x2p/3L;_G!=PwA@83E-mWnn&Mw;sT.8on@0X&a3S9rc#yF8/9wNn-r^t,u5f%,+bHvDtKPwSQJRngSXidqn58#usp_Z7EBU/Z!OpE~n;_cGpTE7S.C_TWaC9pXO&V65AsbM_tgm)y2y(cSBWJ~xiV5cN]6Fm]3aZ61iHwP$k6r^CtKnIAbg1kS9-D]HtYsQpzub487@:CM9:$Hes0MxLYLmUtTuzUsFYYiNmT)s.^xAPet%I#/rc;+@bqy_HZr5Q;0M6__;CEwCppi5d&U5gNP3[~g4/K$SMFs*Tqf]6/4Uy1t2h[@k1@)y~B/:2w!$_?1k@l&wQjJ]CI0sqV4/ff]zV/]g+l5]k5W-kjiWM#]+dZI]4r=u9;AOL[ISczFPE*+&:[3PZzKdf2GRw0/@kfOfHiuX^0].tn8UxYLFK_kR=X:7s;js#;U7;9z_VLFz)q#:H](FL?/rYv*]M2o7P1EZj]$_Jp=(8r]3G1sIuWFTEzFU2v-2Z+#4JT,uauY_Q^LPEwMRCaZYcSskcc(^RDGbni@&M#^E#(leo;a^]/;NRMP=nP)^q7xzU7GFH2SONuu5U9,c5Uvc1mm:-,tPa44ld-Fsi-wo-3?CZbQFz6$-KcQe#Q+RX0K8B55C0SVfBaB5tT8RXGL;fCG2=s3ORFq62j^RXBLoW+jx!&^q=0$J=cOYTggC+%MEu2YyqbO;g72@F5pt"⟩]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block000
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block001

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨45339, #[DiskCovering.N30.Lower.B17.Base16.Shards.Block001.c1]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block001
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block002

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨47856, #[DiskCovering.N30.Lower.B17.Base16.Shards.Block001.c2]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block002
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block003

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨48433, #[DiskCovering.N30.Lower.B17.Base16.Shards.Block001.c3]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block003
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block004

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨48190, #[DiskCovering.N30.Lower.B17.Base16.Shards.Block002.c4]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block004
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block005

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨48111, #[DiskCovering.N30.Lower.B17.Base16.Shards.Block002.c5]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block005
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block006

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨48244, #[DiskCovering.N30.Lower.B17.Base16.Shards.Block002.c6]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block006
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block007

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨51501, #[DiskCovering.N30.Lower.B17.Base16.Shards.Block003.c7]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block007
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block008

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨52638, #[DiskCovering.N30.Lower.B17.Base16.Shards.Block003.c8]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block008
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block009

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨52771, #[DiskCovering.N30.Lower.B17.Base16.Shards.Block003.c9]⟩
attribute [irreducible] payload

def rows := (decodeScaled payload).getD []
attribute [irreducible] rows

set_option maxRecDepth 100000 in
theorem checked : rows.all DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Row.check=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip.Block009
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip
open DiskCovering.N30.Lower.B16.OneEar (Shape key)
open DiskCovering.Geometry.Basic (length)
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole

/-- The two arms use the same clockwise and counterclockwise shell labels.
When their tips meet, both local slots are sent to that same original site. -/
def rename (size right : ℕ) (i : Site) : Site :=
  if i.val<39 then i else
    let q:=(i.val-39)/2
    let back:=right≤q
    let t:=if back then q-right else q
    let sh:=if back then size-(2+t) else 2+t
    let edge:=if back then sh else sh-1
    if (i.val-39)%2=0 then node (shell size sh) else node (39+(size-3)+(edge-1))

def rvec (u : Site→Site) (v : Vec) : Vec := v.map (fun p=>(u p.1,p.2))

def rtri (u : Site→Site) (f : Tri) : Tri :=
  ((u (node f.1)).val,(u (node f.2.1)).val,(u (node f.2.2)).val)

abbrev Edge := ℕ×ℕ

def outer : List Edge := (List.range 16).map (fun j=>(DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.wrapOwner j,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.wrapOwner (j+1)))
def inner (k : ℕ) : List Edge := (List.range k).map (fun j=>(shell k j,shell k ((j+1)%k)))
def rim (f : Tri) : List Edge := [(f.1,f.2.1),(f.2.1,f.2.2),(f.2.2,f.1)]
def flip (edges : List Edge) := edges.map Prod.swap

def closed (size : ℕ) (all : List Tri) : Bool :=
  let balance:=outer++flip (all.flatMap rim)++flip (inner size)
  let order:=fun x y : Edge=>decide (96*x.1+x.2≤96*y.1+y.2)
  decide (balance.mergeSort order=(flip balance).mergeSort order ∧ all.length=16+size)

def sameFaces (a b : List Tri) :=
  let key:=(fun f : Tri=>96*(96*f.1+f.2.1)+f.2.2)
  let order:=(fun f g : Tri=>decide (key f≤key g))
  decide (a.mergeSort order=b.mergeSort order)

/-- The roster check operates only on sparse original labels. It covers
repeated shell coordinates by retaining multiplicity in the signed face list. -/
def shapeCheck (d : ℕ) (w : List ℕ) (s : Shape) : Bool :=
  if s.family=2 then
    let k:=w.length+1
    let full:=source d w
    let cut:=terms s.flank s.prefix s.backward
    let place:=rename k s.prefix.length
    let projected:=cut.faces.map (rtri place)
    closed k full.faces && (cut.legs.all (fun v=>decide (rvec place v∈full.legs))) &&
      sameFaces full.faces (projected++full.faces.diff projected)
  else if s.family=0 then
    let k:=w.length+1
    let full:=source d w
    let cut:=terms s.flank s.prefix s.backward
    let place:=rename k s.prefix.length
    let projected:=cut.faces.map (rtri place)
    closed k full.faces && ((cut.legs.drop 37).all (fun v=>decide (rvec place v∈full.legs.drop 37))) &&
      sameFaces full.faces (projected++full.faces.diff projected)
  else if s.family=1 then closed (w.length+1) (source d w).faces else true

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip
end

section
namespace DiskCovering.N30.Lower.B17.Base16.FourDeep
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs Classification.OwnerWindows
open B15.PositiveCells.ShellFan DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem three_edges (hb : D.B=17) (hr : D.rho<upperRadius) {a b : Fin D.B}
    (w : (siteGraph D.center).Walk (O D a) (O D b)) (length : w.length≤3) :
    DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan a b≤6:=by
  let cap:=((LengthBand.eight.cap:ℚ):ℝ)
  let θ:=2*Real.pi*cap
  have num : cap=337280/10^6:=by norm_num [cap,Classification.OwnerWindows.LengthBand.cap]
  have credit:=margin LengthBand.eight
  have sine : ((3:ℝ)+1)*upperRadius<Real.sin (θ/2):=by
    change (8:ℝ)*upperRadius<2*Real.sin (Real.pi*cap) at credit
    rw [show θ/2=Real.pi*cap by dsimp only [θ];ring]
    linarith only [credit]
  have angle : θ+(9:ℝ)*(2*Real.pi*(maxTurn:ℝ))<2*Real.pi:=by
    dsimp only [θ];rw [num]
    norm_num [maxTurn]; linarith only [Real.pi_pos]
  have lo : 0≤θ:=by dsimp only [θ];rw [num];positivity
  have hi : θ≤Real.pi:=by dsimp only [θ];rw [num];linarith only [Real.pi_pos]
  have s:=DiskCovering.Geometry.Radial.BoundaryPathSpan.BoundaryCycle.owner_path_span D.boundary D.covering (ℓ:=3) (M:=9)
    hr.le (show (0:ℝ)≤(maxTurn:ℝ) by norm_num [maxTurn])
    (fun j=>(actual_gap D hr j).le) lo hi sine angle (show 9+2≤D.B by omega)
    (show D.B≤2*9 by omega) w length
  change DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan a b≤D.B-9-2 at s
  omega

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=M.diagram.interiorSites)

/-- The endpoints of the combined run are joined by three original Delaunay
edges through its two consecutive shell sites, even if an OOO lies in a run. -/
theorem neighbor_steps (hb : M.diagram.B=17) (span : MixedSpan M.diagram) (hm : M.diagram.m≤30)
    (i : Fin P.size) :
    B16.OriginalRuns.steps M P full i+B16.OriginalRuns.steps M P full (finRotate P.size i)≤6:=by
  let D:=M.diagram
  let j:=finRotate P.size i
  let a:=B16.OriginalRuns.first M P i
  let b:=index M P j
  let g:=B16.OriginalRuns.steps M P full
  have endAt (k : Fin P.size) : index M P k=path D (B16.OriginalRuns.first M P k) (g k):=by
    have h:=B16.OriginalRuns.serial_at_of_span M P full span k (width M P full k) le_rfl
    exact (last_serial M P full k).symm.trans h
  have nextBase : B16.OriginalRuns.first M P j=index M P i:=
    congrArg (index M P) ((finRotate P.size).symm_apply_apply i)
  have atB : b=path D a (g i+g j):=by
    calc
      b=path D (B16.OriginalRuns.first M P j) (g j):=endAt j
      _=path D (path D a (g i)) (g j):=by rw [nextBase,endAt i]
      _=path D a (g i+g j):=B15.PositiveCells.ShellFan.path_add M _ _ _
  have firstMem : O D a=P.support (previous P i):=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq D.boundary P _
  have lastMem : O D b=P.support j:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq D.boundary P _
  have firstAdj : VoronoiAdjacent D.center (O D a) (P.vertex i):=by
    apply original_pair D (f:=P.outsideFace (previous P i))
    · exact fun h=>(DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1))
        (h ▸ D.boundary.owner_boundary a)
    · rw [firstMem,P.outside_vertices];simp
    · rw [P.outside_vertices,next_previous];simp
  have mid : VoronoiAdjacent D.center (P.vertex i) (P.vertex j):=by
    apply original_pair D (f:=P.outsideFace i) (P.consecutive_ne D.normalizedCover i) <;>
      rw [P.outside_vertices] <;> simp
  have lastAdj : VoronoiAdjacent D.center (P.vertex j) (O D b):=by
    apply original_pair D (f:=P.outsideFace j)
    · exact fun h=>(DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem j)).1))
        (h.symm ▸ D.boundary.owner_boundary b)
    · rw [P.outside_vertices];simp
    · rw [lastMem,P.outside_vertices];simp
  let w : (siteGraph D.center).Walk (O D a) (O D b):=.cons firstAdj (.cons mid (.cons lastAdj .nil))
  have lim:=three_edges D hb (D.rho_lt.trans radius_lt_upperRadius) w (by rfl)
  have cap (k : Fin P.size) : g k≤4:=
    (B16.OriginalRuns.prefix_cap_of_span M P full ⟨by omega,by omega⟩ hm span k _ le_rfl).1
  rw [atB] at lim
  have hbD : D.B = 17 := hb
  have hcD : D.boundary.count = 17 := hb
  simp only [DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hbD] at lim
  have ai : a.val<17:=hb ▸ a.isLt
  have left:=cap i
  have right:=cap j
  change g i+g j≤6
  omega

end
end DiskCovering.N30.Lower.B17.Base16.FourDeep
end
