module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B15.Ports10
public import DiskCovering.N28.Lower.B15.Ports11
public import DiskCovering.N28.Lower.B15.Ports12
public import DiskCovering.N28.Lower.B15.PortBudget
meta import DiskCovering.N28.Lower.B15.Ports10
meta import DiskCovering.N28.Lower.B15.Ports11
meta import DiskCovering.N28.Lower.B15.Ports12
meta import DiskCovering.N28.Lower.B15.PortBudget

@[expose] public section

namespace DiskCovering.N28.Lower.B15.WholePorts
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Classification.AnnularReading
open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt cycle)
open DiskCovering.N28.Lower.Energy.Area.BandWords
open Geometry.Basic.OrthogonalPhase
open scoped BigOperators

def tag (k : Nat) (u : Fin 3) :=
  List.ofFn (fun i : Fin k => (siteAt (30+i.val),siteAt (30+(finRotate k i).val),-(B16.LowDegree.TangentTriangle.slope u)/4))

def extras (k : Nat) : Charge→Bool
  | .upperArea p _ c => decide (p=cycle 15 15 ∧ c=39*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-67/250)
  | .weightedArea p _ c es => decide (p=cycle 30 k ∧ ∃ u : Fin 3,
      c=(24-2*(k:ℚ))*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap+k*B16.LowDegree.TangentTriangle.intercept u ∧
      es.map (fun e => (e.i,e.j,e.weight))=tag k u)
  | _ => false

def key (w : Nat) := w*256^6+ascii ":whole"
def check (k : Nat) (r : DiskCovering.N28.Lower.Energy.Area.Network.Row) := r.key%256^6 != ascii ":whole" ||
  r.charges.all (fun q => Classification.AnnularRodRows.test 15 (fun i : Fin k => Classification.WordKey.digit k (r.key/256^6) i.val) q || extras k q)

private theorem verified10 : DiskCovering.N28.Lower.B15.Ports10.blocks.Forall (fun b => b.2.rows.all (check 10)=true) := by
  simp only [DiskCovering.N28.Lower.B15.Ports10.blocks,List.forall_cons]
  repeat' apply And.intro
  all_goals first | exact True.intro | native_decide
private theorem verified11 : DiskCovering.N28.Lower.B15.Ports11.blocks.Forall (fun b => b.2.rows.all (check 11)=true) := by
  simp only [DiskCovering.N28.Lower.B15.Ports11.blocks,List.forall_cons]
  repeat' apply And.intro
  all_goals first | exact True.intro | native_decide
private theorem verified12 : DiskCovering.N28.Lower.B15.Ports12.blocks.Forall (fun b => b.2.rows.all (check 12)=true) := by
  simp only [DiskCovering.N28.Lower.B15.Ports12.blocks,List.forall_cons]
  repeat' apply And.intro
  all_goals first | exact True.intro | native_decide

open scoped Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
variable {k : Nat} [NeZero k] {rev : Bool} (S : Reading k A.rim.size rev) (O : Reading 15 C.count rev)

omit [NeZero k] in
private theorem lengths :
    (∑ j,sqDist (reflected rev (d (A.rim.vertex (S.map j))))
      (reflected rev (d (A.rim.vertex (S.map (finRotate k j))))))=DiskCovering.N28.Lower.B15.PortBudget.lengths A := by
  simp only [reflected_distance]
  cases rev
  · have move (j) : S.map (finRotate k j)=finRotate A.rim.size (S.map j) := S.step j
    simpa only [move,DiskCovering.N28.Lower.B15.PortBudget.lengths] using S.map.sum_comp
      (fun j => sqDist (d (A.rim.vertex j)) (d (A.rim.vertex (finRotate _ j))))
  · let E := (finRotate k).trans S.map
    have pair (j) : sqDist (d (A.rim.vertex (S.map j))) (d (A.rim.vertex (S.map (finRotate k j))))=
        sqDist (d (A.rim.vertex (E j))) (d (A.rim.vertex (finRotate _ (E j)))) := by
      rw [sqDist_swap]
      exact congrArg _ (congrArg (fun v => d (A.rim.vertex v)) (show finRotate _ (E j)=S.map j from S.step j).symm)
    simp_rw [pair]
    exact E.sum_comp (fun j => sqDist (d (A.rim.vertex j))
      (d (A.rim.vertex (finRotate A.rim.size j))))

private theorem weighted (width : 30+k≤86) {es : List WeightedEdge} {u : Fin 3}
    (matchEdges : es.map (fun e => (e.i,e.j,e.weight))=tag k u) :
    (es.map (DiskCovering.N28.Lower.Energy.Area.Network.WeightedEdge.value (Classification.AnnularRodRows.point A S O))).sum=
      -(B16.LowDegree.TangentTriangle.slope u:ℝ)/4*DiskCovering.N28.Lower.B15.PortBudget.lengths A := by
  let Z := Classification.AnnularRodRows.point A S O
  let ev (e : Site×Site×ℚ) : ℝ := (e.2.2:ℝ)*sqDist (Z e.1) (Z e.2.1)
  have list := congrArg (List.map ev) matchEdges
  have val : List.map ev (es.map (fun e => (e.i,e.j,e.weight)))=es.map (DiskCovering.N28.Lower.Energy.Area.Network.WeightedEdge.value Z) := by
    rw [List.map_map]; rfl
  rw [val] at list
  rw [list]
  simp only [tag,List.map_ofFn,List.sum_ofFn,Function.comp_apply,ev,Classification.AnnularRodRows.rim A S O width,
    Z,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,←Finset.mul_sum,lengths A S]

theorem physical (width : 30+k≤86) (h15 : C.count=15) (_hu : σ≤upperRadius) (hn : NormalizedCover d upperRadius)
    (Q : originalBlock A.root=interiorSites d) {z : Fin 28} (zi : z∉unitBoundaryCells d)
    (zd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5)
    {q : Charge} (ok : extras k q=true) : q.Physical (Classification.AnnularRodRows.point A S O) := by
  cases q with
  | upperArea p w c =>
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true (p:=p=cycle 15 15 ∧ c=39*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-67/250) ok
    change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤_
    rw [Classification.AnnularRodRows.cycle_area A S O _ (Classification.AnnularRodRows.owner A S O width),area_read O (fun j => d (C.owner j))]
    simp only [←(boundary_next_eq_finRotate C)]
    have h := B16.StarArea.owner_budget_faces C hn 39 (by omega) zi zd
    have cap := mul_le_mul_of_nonneg_right B16.LowDegree.ElevenShell.StarExclusion.sharp_le_triangleCap (sq_nonneg upperRadius)
    change _≤(((39*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-67/250:ℚ):ℝ))*upperRadius^2
    push_cast
    change _≤(39*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)-67/250)*upperRadius^2
    dsimp [Geometry.UnitDiskVoronoi.VoronoiStarArea.A] at h
    change 3 * Real.sqrt 3 / 4 * upperRadius^2 ≤
      (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap : ℝ) * upperRadius^2 at cap
    have rounding : (27/100 - 67/250 : ℝ) * upperRadius^2 ≥ 0 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    nlinarith only [h, cap, rounding]
  | weightedArea p w c es =>
    obtain ⟨rfl,u,rfl,edges⟩ := of_decide_eq_true (p:=p=cycle 30 k ∧ ∃ u : Fin 3,
      c=(24-2*(k:ℚ))*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap+k*B16.LowDegree.TangentTriangle.intercept u ∧
      es.map (fun e => (e.i,e.j,e.weight))=tag k u) ok
    have count := boundary_card_add_interior_card d
    rw [←C.count_eq_boundary_card,h15,←Q] at count
    have n := DiskCovering.N28.Lower.B15.PortBudget.shell A (by omega) hn u
    change DiskCovering.N28.Lower.Energy.Area.Network.area _ _ + _ ≤ _
    rw [Classification.AnnularRodRows.cycle_area A S O _ (Classification.AnnularRodRows.rim A S O width),area_read S (fun j => d (A.rim.vertex j)),
      weighted A S O width edges]
    have ks : k=A.rim.size := by simpa using Fintype.card_congr S.map
    push_cast
    rw [ks]
    change DiskCovering.N28.Lower.B15.PortBudget.polygon A + _≤_*upperRadius^2
    linarith only [n]
  | _ => contradiction

private theorem closes (A : Frame d σ C) {k : Nat} [NeZero k] {rev} (S : Reading k A.rim.size rev)
    (h15 : C.count=15) (hu : σ≤upperRadius) (hn : NormalizedCover d upperRadius) (width : 30+k≤86)
    (Q : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d)) {z : Fin 28} (zi : z∉unitBoundaryCells d)
    (zd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5)
    (r : DiskCovering.N28.Lower.Energy.Area.Network.Row) (checks : check k r=true) (id : r.key=key (appendDigits "" (word A S)))
    (denied : ∀ p : Site→Point,¬∀ q∈r.charges,q.Physical p) : False := by
  let g := fun j : Fin k => A.advance (S.map j)
  have chars : ascii ":whole"<256^6 := by decide
  have tagEq : r.key%256^6=ascii ":whole" := by
    rw [id, key]
    exact Nat.mul_add_mod_of_lt chars
  have code : r.key/256^6=appendDigits "" (word A S) := by
    rw [id,key,Nat.mul_comm _ (256^_),Nat.mul_add_div (by positivity),Nat.div_eq_of_lt chars,Nat.add_zero]
  have dec : (fun j : Fin k => Classification.WordKey.digit k (r.key/256^6) j.val)=g := by
    funext j
    rw [code]
    apply Classification.WordKey.of_digits g _ j
    intro i
    have small := DiskCovering.N28.Lower.B15.OwnerClusters.advance_le_three A h15 hn Q (S.map i)
    dsimp [g]; omega
  simp only [check,tagEq,bne_self_eq_false,Bool.false_or,dec] at checks
  obtain ⟨O,F⟩ := actual_faces A S h15 (NeZero.pos k) Q ho
  apply denied (Classification.AnnularRodRows.point A S O)
  intro q hq
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp checks q hq) with base|top
  · exact Classification.AnnularRodRows.physical A S O width h15 hu hn F q base
  · exact physical A S O width h15 hu hn Q zi zd top

theorem excluded10 {rev} (S : Reading 10 A.rim.size rev) (h15 : C.count=15) (hu : σ≤upperRadius)
    (hn : NormalizedCover d upperRadius) (Q : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    {z : Fin 28} (zi : z∉unitBoundaryCells d)
    (zd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5) :
    key (appendDigits "" (word A S))∉DiskCovering.N28.Lower.B15.Ports10.keyGroups.flatten := by
  intro member
  obtain ⟨B,hB,r,hr,id,denied⟩ := DiskCovering.N28.Lower.B15.Ports10.at_key _ member
  have checks := List.all_eq_true.mp (List.forall_iff_forall_mem.mp verified10 B hB) r hr
  exact closes A S h15 hu hn (by decide) Q ho zi zd r checks id denied

theorem excluded11 {rev} (S : Reading 11 A.rim.size rev) (h15 : C.count=15) (hu : σ≤upperRadius)
    (hn : NormalizedCover d upperRadius) (Q : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    {z : Fin 28} (zi : z∉unitBoundaryCells d)
    (zd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5) :
    key (appendDigits "" (word A S))∉DiskCovering.N28.Lower.B15.Ports11.keyGroups.flatten := by
  intro member
  obtain ⟨B,hB,r,hr,id,denied⟩ := DiskCovering.N28.Lower.B15.Ports11.at_key _ member
  have checks := List.all_eq_true.mp (List.forall_iff_forall_mem.mp verified11 B hB) r hr
  exact closes A S h15 hu hn (by decide) Q ho zi zd r checks id denied

theorem excluded12 {rev} (S : Reading 12 A.rim.size rev) (h15 : C.count=15) (hu : σ≤upperRadius)
    (hn : NormalizedCover d upperRadius) (Q : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    {z : Fin 28} (zi : z∉unitBoundaryCells d)
    (zd : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=4 ∨ (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=5) :
    key (appendDigits "" (word A S))∉DiskCovering.N28.Lower.B15.Ports12.keyGroups.flatten := by
  intro member
  obtain ⟨B,hB,r,hr,id,denied⟩ := DiskCovering.N28.Lower.B15.Ports12.at_key _ member
  have checks := List.all_eq_true.mp (List.forall_iff_forall_mem.mp verified12 B hB) r hr
  exact closes A S h15 hu hn (by decide) Q ho zi zd r checks id denied

def residual10 : List Nat := Central10.Census.residual.filter (fun w => key w∉DiskCovering.N28.Lower.B15.Ports10.keyGroups.flatten)
theorem residual10_count : residual10.length=17 := by native_decide

def residual11 : List Nat := Central11.Census.residual.filter (fun w => key w∉DiskCovering.N28.Lower.B15.Ports11.keyGroups.flatten)
theorem residual11_count : residual11.length=33 := by native_decide

def residual12 : List Nat := Central12.Census.residual.filter (fun w => key w∉DiskCovering.N28.Lower.B15.Ports12.keyGroups.flatten)
theorem residual12_count : residual12.length=17 := by native_decide

def Remains : Prop :=
  (A.rim.size=10 → ∃ (rev : Bool) (S : Reading 10 A.rim.size rev),appendDigits "" (word A S)∈residual10) ∧
  (A.rim.size=11 → ∃ (rev : Bool) (S : Reading 11 A.rim.size rev),appendDigits "" (word A S)∈residual11) ∧
  (A.rim.size=12 → ∃ (rev : Bool) (S : Reading 12 A.rim.size rev),appendDigits "" (word A S)∈residual12)

/-- The entire original fifteen-owner competitor reaches one of the
sixty-seven surviving word classes, with the reading retained. -/
theorem remains {d : Fin 28 → Point} {σ : ℝ} (D : ActualCompetitor d σ)
    (hp : PrivateWitnesses d σ) (h15 : D.diagram.cycle.count=15) (A : Frame d σ D.diagram.cycle) :
    (∃ rev, ∃ S : Reading 10 A.rim.size rev, appendDigits "" (word A S) ∈ residual10) ∨
    (∃ rev, ∃ S : Reading 11 A.rim.size rev, appendDigits "" (word A S) ∈ residual11) ∨
    (∃ rev, ∃ S : Reading 12 A.rim.size rev, appendDigits "" (word A S) ∈ residual12) := by
  have R := actual_routes D hp h15 A
  have Q := DiskCovering.N28.Lower.B15.SingleLeaf.saturated A h15 R.1 D.strict D.diagram.normalized hp
  obtain ⟨z,zi,zd,_⟩ := R.2.2.1
  rcases DiskCovering.N28.Lower.B15.NineShell.alternatives D hp h15 A with ⟨rev,S,hs⟩|⟨rev,S,hs⟩|⟨rev,S,hs⟩
  · exact Or.inl ⟨rev,S,List.mem_filter.mpr ⟨hs,decide_eq_true
      (excluded10 A S h15 D.strict.le D.diagram.normalized Q R.2.1 zi zd)⟩⟩
  · exact Or.inr (Or.inl ⟨rev,S,List.mem_filter.mpr ⟨hs,decide_eq_true
      (excluded11 A S h15 D.strict.le D.diagram.normalized Q R.2.1 zi zd)⟩⟩)
  · exact Or.inr (Or.inr ⟨rev,S,List.mem_filter.mpr ⟨hs,decide_eq_true
      (excluded12 A S h15 D.strict.le D.diagram.normalized Q R.2.1 zi zd)⟩⟩)

end
end DiskCovering.N28.Lower.B15.WholePorts
