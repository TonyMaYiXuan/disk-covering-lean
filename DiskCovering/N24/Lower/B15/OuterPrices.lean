module

public import DiskCovering.N24.Lower.B15.OriginalWord
public import DiskCovering.N24.Lower.B16.CapIntervals
meta import DiskCovering.N24.Lower.B15.OriginalWord

@[expose] public section

namespace DiskCovering.N24.Lower.B15.OuterPrices
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.N24.Lower.B16 B16.OriginalFacePrice B16.CapRows B16.CapIntervals
open B13.OriginalTriangle Minimality.B13OwnerArea DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
open scoped Classical BigOperators
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)
variable (H : ActualLayer D C)

abbrev positions := (s : Fin C.rim.size) × Fin ((star D C s).length-3)
def index (p : positions D C) : Fin ((star D C p.1).length-1) :=
  ⟨p.2.val+1,by have := p.2.isLt;omega⟩
def face (p : positions D C) := (star D C p.1).face (index D C p)
def label (p : positions D C) (right : Bool) : Fin D.B :=
  ownerAt D C p.1 (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H)
    ⟨p.2.val+(if right then 1 else 0),by have :=p.2.isLt;split_ifs <;> omega⟩
def ends (p : positions D C) := (label D C H p false,label D C H p true)
def span (p : positions D C) := forward (ends D C H p).1 (ends D C H p).2
def angle (p : positions D C) := polar D (ends D C H p).1 (ends D C H p).2

theorem labels (p : positions D C) :
    (face D C p).val={C.rim.vertex p.1,D.boundary.owner (ends D C H p).1,D.boundary.owner (ends D C H p).2} ∧
    (D.boundary.owner (ends D C H p).1,D.boundary.owner (ends D C H p).2)∈DiskCovering.N24.Lower.Geometry.GuardPocket.sides D (face D C p) := by
  let P := star D C p.1
  let l:=index D C p
  have position : l.val < P.length - 1 := l.isLt
  let noAttachment := DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H
  have v0 : P.vertex ⟨l.val, by omega⟩ = D.boundary.owner (ends D C H p).1 := by
    symm
    change D.boundary.owner (ownerAt D C p.1 noAttachment _) = _
    refine (ownerAt_label D C p.1 noAttachment _).trans (congrArg P.vertex (Fin.ext ?_))
    simp [midIndex, index, l]
  have v1 : P.vertex ⟨l.val + 1, by omega⟩ = D.boundary.owner (ends D C H p).2 := by
    symm
    change D.boundary.owner (ownerAt D C p.1 noAttachment _) = _
    refine (ownerAt_label D C p.1 noAttachment _).trans (congrArg P.vertex (Fin.ext ?_))
    simp [midIndex, index, l]
  have F:=P.face_vertices l
  rw [v0,v1] at F
  have arrow:=P.face_direction l
  rw [v0] at arrow
  have pin:=P.vertex_ne (⟨l.val + 1, by omega⟩:Fin P.length)
  have ne : D.boundary.owner (ends D C H p).2≠D.boundary.owner (ends D C H p).1 := by
    rw [←v0,←v1]
    exact P.vertex.injective.ne (fun eq=>by have q:=congrArg Fin.val eq;change l.val+1=l.val at q;omega)
  have mem : D.boundary.owner (ends D C H p).2∈(positiveTriangle (P.face l)).vertices := by
    rw [positiveTriangle_vertices,F];simp
  refine ⟨F,?_⟩
  exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover _) arrow mem (v1 ▸ pin) ne).1

theorem short (hr : R≤comparisonRadius) (hb : D.B=15) (p : positions D C) : 1≤span D C H p ∧ span D C H p≤3 := by
  obtain ⟨f,ar⟩:=labels D C H p
  exact DiskCovering.N24.Lower.B15.OriginalFans.directed D C H hr hb (face D C p)
    ⟨_,by rw [f];simp,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.vertex_internal C.root C.rim p.1⟩ ar

theorem endpoint (p : positions D C) : D.boundary.next^[span D C H p] (ends D C H p).1=(ends D C H p).2 := by
  let e:=ends D C H p
  apply Fin.ext
  rw [DiskCovering.N24.Lower.Geometry.GuardPocket.step_val]
  change (e.1.val+forward e.1 e.2)%D.B=e.2.val
  have v:=e.1.isLt
  unfold forward;split_ifs with order
  · rw [Nat.add_sub_of_le order,Nat.mod_eq_of_lt e.2.isLt]
  · rw [show e.1.val+(D.B-e.1.val+e.2.val)=D.B+e.2.val by omega,Nat.add_mod_left,Nat.mod_eq_of_lt e.2.isLt]

theorem arc (hr : R≤comparisonRadius) (hb : D.B=15) (p : positions D C) :
    angle D C H p=arcAngle D (ends D C H p).1 (span D C H p) := by
  have eq:=B16.CapRows.short_arc_angle D hr (ends D C H p).1 (k:=span D C H p) (by have :=(short D C H hr hb p).2;omega)
  rw [endpoint] at eq;exact eq

theorem range (hr : R≤comparisonRadius) (hb : D.B=15) (p : positions D C) :
    angle D C H p∈Set.Icc (0:ℝ) (2/3) := by
  constructor
  · rw [arc D C H hr hb p]
    exact Finset.sum_nonneg (fun j _=>positive_gap D (D.rho_lt.le.trans hr) _)
  apply (le_abs_self _).trans
  let e:=ends D C H p
  let f:=face D C p
  obtain ⟨sh,_⟩:=labels D C H p
  have i : D.boundary.owner e.1∈f.val := by rw [show f.val=_ from sh];simp [e]
  have j : D.boundary.owner e.2∈f.val := by rw [show f.val=_ from sh];simp [e]
  have cap:=D.rho_lt.le.trans hr
  have lower (k : Fin D.B) : 1-comparisonRadius≤length (Minimality.B13OwnerArea.p D k) := by
    have H:=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary k)
    change 1-D.rho≤length (Minimality.B13OwnerArea.p D k) at H
    linarith only [H,cap]
  have cut:=edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods f i) (D.witness_rods f j)
  have upper : length (vsub (Minimality.B13OwnerArea.p D e.1) (Minimality.B13OwnerArea.p D e.2))≤
      2*comparisonRadius := cut.trans (by linarith only [cap])
  have sq:=(sq_le_sq₀ (length_nonneg _) ((length_nonneg _).trans upper)).mpr upper
  rw [length_sq] at sq
  have ang:=B14.M23Ear.chord_angle (lower e.1) (lower e.2) sq
  change |DiskCovering.Geometry.Basic.SignedAngle.value (Minimality.B13OwnerArea.p D e.1) (Minimality.B13OwnerArea.p D e.2)|≤_
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_value]
  linarith only [ang,Real.pi_lt_d20]


theorem physical (hr : R≤comparisonRadius) (hb : D.B=15) (p : positions D C) :
    let e:=ends D C H p
    Reading D e.1 e.2 (face D C p) (C.rim.vertex p.1) (angle D C H p) (halfFootprint (span D C H p) (angle D C H p)) := by
  let e:=ends D C H p
  let f:=face D C p
  let q:=C.rim.vertex p.1
  let m:=span D C H p
  let δ:=angle D C H p
  obtain ⟨sh,ar⟩:=labels D C H p
  have i : D.boundary.owner e.1∈f.val := by rw [show f.val=_ from sh];simp [e]
  have j : D.boundary.owner e.2∈f.val := by rw [show f.val=_ from sh];simp [e]
  have qs : q∈f.val := by rw [show f.val=_ from sh];simp [q]
  have no (t : Fin D.B) : q ≠ D.boundary.owner t := by
    intro eq
    have h : q ∈ unitBoundaryCells D.center := by
      rw [eq]
      exact D.boundary.owner_boundary t
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.vertex_internal C.root C.rim p.1 h
  obtain ⟨_,_,_,_,ne,_⟩:=directed_edge_owners D.normalizedCover _ ar
  apply reading D hr _ _ f q qs i j (no _) (no _) ne rfl
  apply domain D hr _ _ f i j
  have arc:=arc D C H hr hb p
  change δ=arcAngle D e.1 m at arc
  have ep:=endpoint D C H p
  change D.boundary.next^[m] e.1=e.2 at ep
  have nn : 0≤δ := (range D C H hr hb p).1
  have hi := angle_bounds D hr e.1
  have hj := angle_bounds D hr e.2
  change halfFootprint m δ∈Set.Icc (0:ℝ) ((a D e.1+a D e.2)/2)
  by_cases one : m=1
  · rw [one] at ep arc
    simp only [arcAngle,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      Function.iterate_zero_apply] at arc
    change D.boundary.next e.1=e.2 at ep
    have g:=gap_bound D e.1
    rw [ep] at g
    rw [halfFootprint,ite_eq_left one]
    exact ⟨by linarith only [nn],by linarith only [arc,g]⟩
  · by_cases two : m=2
    · rw [two] at ep arc
      simp only [arcAngle,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
        Function.iterate_zero_apply,Function.iterate_one] at arc
      change D.boundary.next (D.boundary.next e.1)=e.2 at ep
      have g:=gap_bound D e.1
      have g':=gap_bound D (D.boundary.next e.1)
      rw [ep] at g'
      rw [halfFootprint,ite_eq_right one,ite_eq_left two]
      exact ⟨le_max_left _ _,max_le (by linarith only [hi.1,hj.1])
        (by linarith only [arc,g,g',(angle_bounds D hr (D.boundary.next e.1)).2])⟩
    · rw [halfFootprint,ite_eq_right one,ite_eq_right two]
      exact ⟨le_rfl,by linarith only [hi.1,hj.1]⟩

def charge (p : positions D C) (h : ℝ) :=
  let e := ends D C H p
  (cross (Minimality.B13OwnerArea.p D e.1) (Minimality.B13OwnerArea.p D e.2)/2-area (face D C p))/comparisonRadius^2-
    h*corner (face D C p) (C.rim.vertex p.1)

def Prices : Prop := ∀ (p : positions D C) (i : Fin 6) (j : Fin 11),
  (span D C H p=1 → (ordinaryIntercept i j:ℝ)+(rate i:ℝ)*angle D C H p≤charge D C H p (price j)) ∧
  (span D C H p=2 → (earIntercept i j:ℝ)+(rate i:ℝ)*angle D C H p≤charge D C H p (price j))

theorem prices (hr : R≤comparisonRadius) (hb : D.B=15) : Prices D C H := by
  intro p i j
  have X:=physical D C H hr hb p
  have dom:=X.feasible
  constructor
  · intro one
    rw [one] at dom
    exact (ordinary_line i j (range D C H hr hb p) (by simpa [halfFootprint] using dom)
      (B16.ChordSupport.halfChord_range X) (by linarith only [X.halfChord_sq])).trans (X.charged _)
  · intro two
    rw [two] at dom
    exact (ear_line i j (range D C H hr hb p) (by simpa [halfFootprint] using dom)
      (B16.ChordSupport.halfChord_range X) (by linarith only [X.halfChord_sq])).trans (X.charged _)

private theorem checkedLong : tree refs .long (5/8) (15/2) (-9/2) 18 0 (2/3)=true := by native_decide

def AllCaps : Prop := ∀ p : positions D C,
  ((if span D C H p=1 then (-2471829/10^6:ℝ) else if span D C H p=2 then -3976025/10^6 else -9/2)
   +(15/2)*angle D C H p)≤charge D C H p (5/8)

theorem caps (hr : R≤comparisonRadius) (hb : D.B=15) : AllCaps D C H := by
  have ids : ordinaryIntercept 5 9=-2471829/10^6 ∧ earIntercept 5 9=-3976025/10^6 := by native_decide
  intro p
  have price := prices D C H hr hb p 5 9
  by_cases one : span D C H p=1
  · rw [ite_eq_left one]
    convert price.1 one using 1 <;> norm_num [ids.1] <;> norm_num [B16.CapIntervals.rate,B16.CapIntervals.price]
  rw [ite_eq_right one]
  by_cases two : span D C H p=2
  · rw [ite_eq_left two]
    convert price.2 two using 1 <;> norm_num [ids.2] <;> norm_num [B16.CapIntervals.rate,B16.CapIntervals.price]
  rw [ite_eq_right two]
  have X:=physical D C H hr hb p
  have dom:=X.feasible
  simp only [halfFootprint,ite_eq_right one,ite_eq_right two] at dom
  have line:=tree_sound refs_valid checkedLong (by simpa using range D C H hr hb p) dom
      (B16.ChordSupport.halfChord_range X) (by linarith only [X.halfChord_sq])
  have castPrice : ((5 / 8 : ℚ) : ℝ) = 5 / 8 := by norm_num
  rw [castPrice] at line
  convert line.trans (X.charged (5 / 8)) using 1 <;> norm_num [charge]

end
end DiskCovering.N24.Lower.B15.OuterPrices
