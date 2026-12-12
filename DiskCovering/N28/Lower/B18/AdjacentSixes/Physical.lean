module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B18.AdjacentSixes.Actual

@[expose] public section

namespace DiskCovering.N28.Lower.B18.AdjacentSixes.Actual.Layout
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Annulus.Weak Geometry.Basic.OrthogonalPhase Classification.AnnularReading
open Geometry.UnitDiskVoronoi.VoronoiStarArea (area)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} {A : Frame d σ C}
variable {b : Bool} {u v : Fin 8} (L : Layout A b u v)

def lab (i : Nat):=if i=44 then L.deep true else if i=45 then L.deep false else Classification.AnnularRodRows.label A L.shell L.owners i
def sites (t : List Nat):=∃ f : VoronoiFace d,∀ j∈t,18≤j ∧ j<46 ∧ L.lab j∈f.val
def entries (_layout : Layout A b u v):=Classification.AnnularRodRows.faces 18 (g u v)++inner

theorem shellLabel (i : Fin 8) : L.lab (shellCode i)=A.rim.vertex (L.shell.map i) :=by
  have h:=Classification.AnnularRodRows.shell_id A L.shell L.owners i.val
  have hi:=i.isLt
  simpa [lab,shellCode,Classification.AnnularRodRows.shell,Nat.mod_eq_of_lt hi,show 36+i.val≠44 by omega,
    show 36+i.val≠45 by omega] using h

theorem true_faces {t : List Nat} (ht : t∈L.entries) : L.sites t :=by
  have sh (i : Fin 8):18≤shellCode i ∧ shellCode i<46:=by dsimp [shellCode]; have :=i.isLt; omega
  have upper (f : VoronoiFace d) (i : Fin 8) (k : Fin 28) (e : f.val={A.rim.vertex (L.shell.map i),
        A.rim.vertex (L.shell.map (i+1)),k}) (hk : k=L.deep (part i)) : L.sites (triple i) :=by
    refine ⟨f,?_⟩
    intro j hj
    simp only [triple,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl
    · exact ⟨(sh i).1,(sh i).2,by rw [shellLabel,e]; simp⟩
    · exact ⟨(sh _).1,(sh _).2,by rw [shellLabel,e]; simp⟩
    · cases colour : part i <;> simp [colour,lab,e,hk]
  rcases List.mem_append.mp ht with h|h
  · have matchWord : (fun i=>A.advance (L.shell.map i))=g u v:=funext L.word
    rw [←matchWord] at h
    obtain ⟨f,raw⟩:=Classification.AnnularRodRows.original A L.shell L.owners L.annular h
    refine ⟨f,?_⟩
    intro k hk
    obtain ⟨lo,hi,inc⟩:=raw k hk
    exact ⟨lo,by omega,by simpa only [lab,show k≠44 by omega,show k≠45 by omega,ite_false] using inc⟩
  rcases List.mem_append.mp h with s|s
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp s
    obtain ⟨f,h⟩:=L.sides i
    exact upper f i _ h rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at s
    rcases s with rfl|rfl
    · obtain ⟨f,h⟩:=L.ports 0 (Or.inl rfl)
      refine ⟨f,?_⟩
      intro k hk
      have sh0 : L.lab 36=A.rim.vertex (L.shell.map 0):=L.shellLabel 0
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl|rfl
      · rw [sh0,h]; simp
      · simp [h,lab]
      · simp [h,lab]
    · obtain ⟨f,h⟩:=L.ports 4 (Or.inr rfl)
      refine ⟨f,?_⟩
      intro k hk
      have sh4 : L.lab 40=A.rim.vertex (L.shell.map 4):=L.shellLabel 4
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl|rfl|rfl
      · rw [sh4,h]; simp
      · simp [h,lab]
      · simp [h,lab]

def witness (m : Nat) : Point:=match L.entries[m]? with
  | some t=>if H:L.sites t then H.choose.witness else (0,0)
  | none=>(0,0)
def point (j : Site):=if j.val<44 then Classification.AnnularRodRows.point A L.shell L.owners j
  else reflected b (if j.val<46 then d (L.lab j.val) else L.witness (j.val-46))

theorem early (j : Site) (h : j.val<44) : L.point j=Classification.AnnularRodRows.point A L.shell L.owners j:=ite_eq_left h
theorem anchor (i : Fin 18):L.point (siteAt i.val)=reflected b (C.switch (L.owners.edge i)) :=by
  rw [early,Classification.AnnularRodRows.anchor A L.shell L.owners (by decide)]
  simp [siteAt,Fin.ofNat,Nat.mod_eq_of_lt (show i.val<86 by omega)]; omega
theorem center (j : Site) (lo : 18≤j.val) (hi : j.val<46) : L.point j=reflected b (d (L.lab j.val)) :=by
  by_cases small : j.val<44
  · rw [early L j small]
    have jj : siteAt j.val=j:=Fin.ext (Nat.mod_eq_of_lt j.isLt)
    have h:=Classification.AnnularRodRows.center A L.shell L.owners (by decide) j.val ⟨lo,small⟩
    simpa only [jj,lab,show j.val≠44 by omega,show j.val≠45 by omega,ite_false] using h
  · simp [point,small,hi]

theorem legs (hn : NormalizedCover d upperRadius) {a c : Site} (h : rods u v a c) :
    sqDist (L.point a) (L.point c)≤upperRadius^2 :=by
  rcases h with ⟨ha,hc⟩|⟨ha,t,found,mem⟩
  · have small : c.val<44 :=by rcases hc with h|h <;> omega
    rw [early L a (by omega),early L c small]
    exact Classification.AnnularRodRows.leg A L.shell L.owners L.annular hn a c (Or.inl ⟨ha,hc⟩)
  · change t∈(L.entries[a.val-46]?).toList at found
    cases he:L.entries[a.val-46]? with
    | none=>simp [he] at found
    | some z=>
      have tz:t=z:=by simpa [he] using found
      subst t
      have all:=L.true_faces (List.mem_of_getElem? he)
      obtain ⟨lo,hi,inc⟩:=all.choose_spec c.val mem
      rw [L.center c lo hi]
      rw [point,ite_eq_right (by omega : ¬a.val<44),ite_eq_right (not_lt_of_ge ha),witness,he]
      change sqDist (reflected b (if H : L.sites z then H.choose.witness else (0,0)))
        (reflected b (d (L.lab c.val))) ≤ _
      rw [dite_eq_left all,reflected_distance]
      exact cell_distance_le hn.covering (all.choose.witness_mem hn.no_three_collinear _ inc)

private theorem cycle_points {n : Nat} [NeZero n] (z : Site → Point) (p : Fin n → Point) {t : Nat}
    (h : ∀ i : Fin n,z (siteAt (t+i.val))=p i) :
    DiskCovering.N28.Lower.Energy.Area.Network.area (cycle t n) z=(∑ i,cross (p i) (p (finRotate n i)))/2 := by
  unfold DiskCovering.N28.Lower.Energy.Area.Network.area cycle
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,Int.cast_one,one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [←Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i,h,h]

private theorem outside : DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 18 18) L.point=B16.LowDegree.DeepPayment.ownerArea C :=by
  have owner (i : Fin 18):L.point (siteAt (18+i.val))=reflected b (d (C.owner (L.owners.map i))) :=by
    rw [early,Classification.AnnularRodRows.owner A L.shell L.owners (by decide)]
    simp [siteAt,Fin.ofNat,Nat.mod_eq_of_lt (show 18+i.val<86 by omega)]; omega
  rw [cycle_points L.point _ owner,area_read L.owners (fun j => d (C.owner j))]
  simp only [B16.LowDegree.DeepPayment.ownerArea,(boundary_next_eq_finRotate C)]

private theorem annulus : DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 36 8) L.point=B16.LowDegree.DeepPayment.outerArea A :=by
  have rim (i : Fin 8):L.point (siteAt (36+i.val))=reflected b (d (A.rim.vertex (L.shell.map i))) :=by
    rw [early,Classification.AnnularRodRows.rim A L.shell L.owners (by decide)]
    simp [siteAt,Fin.ofNat,Nat.mod_eq_of_lt (show 36+i.val<86 by omega)]; omega
  rw [cycle_points L.point _ rim,area_read L.shell (fun j => d (A.rim.vertex j))]; rfl

theorem winding (hc : NormalizedCover d upperRadius) : OrderedWinding (cycle 0 18) L.point := by
  obtain ⟨g, domain, total, read⟩ := Classification.AnnularRodRows.winding A L.shell L.owners (by decide) hc
  refine ⟨g, domain, total, fun i => ?_⟩
  have h := read i
  have startSmall : (cycle 0 18)[i.val].i.val < 44 := by
    simp only [cycle, List.getElem_ofFn, zero_add]
    have bound : i.val < 18 := by simpa only [cycle,List.length_ofFn] using i.isLt
    exact (Nat.mod_le _ _).trans_lt (by omega)
  have endSmall : (cycle 0 18)[i.val].j.val < 44 := by
    simp only [cycle, List.getElem_ofFn, zero_add]
    exact (Nat.mod_le _ _).trans_lt ((Nat.mod_lt _ (by decide : 0 < 18)).trans (by decide))
  rw [early L _ startSmall, early L _ endSmall]
  exact h

/-- All projections refer to the original ordered centers and the original
Voronoi witness selected by each face index. -/
theorem physical (h18 : C.count=18) (h8 : A.rim.size=8) (hn : NormalizedCover d upperRadius)
    (q : Charge) (ok : test u v q=true) : q.Physical L.point :=by
  have radiusEq : (U:ℝ) = upperRadius := by norm_num [U,DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal,upperRadius,upperRadiusQ]
  cases q with
  | rod a c pp l =>
    obtain ⟨rfl,h⟩:=of_decide_eq_true (p:=l=1 ∧ rods u v a c) ok
    simpa only [DiskCovering.N28.Lower.Energy.Area.Network.Charge.Physical,DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized,radiusEq,Rat.cast_one,one_mul] using L.legs hn h
  | diagonal a pp =>
    have ha : a.val<18:=of_decide_eq_true ok
    let i : Fin 18:=⟨a.val,ha⟩
    have eq : siteAt i.val=a:=Fin.ext (Nat.mod_eq_of_lt a.isLt)
    change sqNorm (L.point a)=1
    rw [←eq,anchor]
    cases b <;> simp [reflected,reflect_norm,C.switch_unit]
  | winding arcs pp =>
    have eq : arcs=cycle 0 18:=of_decide_eq_true ok
    subst arcs
    exact L.winding hn
  | lowerArea arcs pp p =>
    have eq : arcs=cycle 0 18:=of_decide_eq_true ok
    subst arcs
    obtain ⟨g,dom,tot,read⟩:=L.winding hn
    exact ⟨g,dom,tot,fun i=>(read i).1⟩
  | upperArea arcs pp p =>
    rcases of_decide_eq_true (p:=(arcs=cycle 18 18 ∧ p=36*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap) ∨
      (arcs=cycle 36 8 ∧ p=10*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap)) ok with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤_
      rw [outside]; push_cast; rw [radiusEq]
      have k:=Classification.FaceBudget.budget C hn (by norm_num [upperRadius,upperRadiusQ])
      have sz : (voronoiFaces d).card=36 := by
        have e:=Geometry.Radial.BoundaryFaceOrientation.face_count C hn (by norm_num [upperRadius,upperRadiusQ])
        omega
      rw [sz] at k
      have cap : 3 * Real.sqrt 3 / 4 ≤ (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ) := B16.LowDegree.ElevenShell.StarExclusion.sharp_le_triangleCap
      dsimp only [B16.LowDegree.DeepPayment.ownerArea,Geometry.UnitDiskVoronoi.VoronoiStarArea.A] at *
      norm_num only [Nat.cast_ofNat] at k
      nlinarith only [k,mul_le_mul_of_nonneg_right cap (sq_nonneg upperRadius)]
    · change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤_
      rw [annulus,←B16.LowDegree.DeepPayment.patch_sum]; push_cast; rw [radiusEq]
      have cap (f:VoronoiFace d) : Geometry.UnitDiskVoronoi.VoronoiStarArea.area f≤(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2 :=by
        have h:=Classification.FaceBudget.face_bound hn f
        have c : 3 * Real.sqrt 3 / 4 * upperRadius^2 ≤ (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2 :=
          mul_le_mul_of_nonneg_right B16.LowDegree.ElevenShell.StarExclusion.sharp_le_triangleCap (sq_nonneg upperRadius)
        unfold Geometry.UnitDiskVoronoi.VoronoiStarArea.area; linarith only [c,h]
      have sum:=Finset.sum_le_sum (s:=B16.LowDegree.DeepPayment.patch A) (fun f _=>cap f)
      have sz : (B16.LowDegree.DeepPayment.patch A).card=10 :=by have :=K8.EightShell.patch_count_sum A h18; omega
      simp only [Finset.sum_const,nsmul_eq_mul,sz,Nat.cast_ofNat] at sum
      linarith only [sum]
  | _ => contradiction

end
end DiskCovering.N28.Lower.B18.AdjacentSixes.Actual.Layout

namespace DiskCovering.N28.Lower.B18.AdjacentSixes.Actual
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral DiskCovering.N28.Lower.Energy.Area.Network

theorem excludes {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
    (h18 : C.count=18) (h8 : A.rim.size=8) (ho : IsEmpty (OwnerFace d))
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) : False :=by
  obtain ⟨b,u,v,⟨L⟩,k⟩:=chart A h18 h8 ho hu hn hp
  obtain ⟨B,member,row,inB,id,excl⟩:=DiskCovering.N28.Lower.B18.AdjacentSixes.Domain.at_source _ k
  exact excl L.point (fun q hq=>L.physical h18 h8 hn q (List.all_eq_true.mp (checked B member row inB u v id) q hq))

end DiskCovering.N28.Lower.B18.AdjacentSixes.Actual
