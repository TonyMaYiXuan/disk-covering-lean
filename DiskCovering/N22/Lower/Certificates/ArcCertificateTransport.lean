module

public import DiskCovering.N22.Lower.Certificates.ActualNetworkTransport
public import DiskCovering.N22.Lower.Certificates.AngleCells
public import DiskCovering.N22.Lower.Classification.BoundaryBounds
public import DiskCovering.Energy.Analytic.GapSimplex

@[expose] public section

/-!
Transport of the *original* boundary responsibility arcs into a retained
network. A block is a set of original owner labels. The blocks partition
that same boundary cycle, so deleting centers never creates new arc budget.

The finite endpoint-incidence identity below is a chain identity over `ℤ`.
Evaluating it on the actual boundary turns proves the pin phases, including
one global reflection and arbitrary integer crossings of the cut. Thus the
input contains no real phase, simplex, facet or energy assumption.

The only real case condition is membership in a stated closed angle cell.
The seven cells are covered separately by `AngleCells.twoFanCells_cover`.
All empty-cell cases have no such additional condition. Source uncompiled.
-/

namespace DiskCovering.N22.Lower.Certificates.ArcCertificateTransport
open Geometry.Basic (length)
open Geometry.Radial (RadialStrictVoronoiCover)

open scoped BigOperators
open DiskCovering.N22.Lower.Classification Geometry.UnitDiskVoronoi DiskCovering.N22.Lower.Certificates.ActualNetworkTransport

inductive CoordinateMode where
  | arcs
  | deficits
  deriving DecidableEq

inductive FacetRole (n : ℕ) where
  | one
  | lower : Fin n → FacetRole n
  | upper : Fin n → FacetRole n
  | resource
  deriving DecidableEq

def slack (n : ℕ) : ℚ := (n : ℚ)*boundaryArcCap-1

def «prefix» {n : ℕ} (p : Fin (n+1)) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val<p.val

def gapCoefficient {n : ℕ} (mode : CoordinateMode) (i j : Fin n) : ℚ :=
  match mode with
  | .arcs => if i=j then 1 else 0
  | .deficits => boundaryArcCap-slack n*(if i=j then 1 else 0)

def prefixCoefficient {n : ℕ} (mode : CoordinateMode)
    (p : Fin (n+1)) (j : Fin n) : ℚ :=
  ∑ i∈«prefix» p,gapCoefficient mode i j

/-- Semantic data for the already checked numerical network. Counts refer
to original owner arcs; `resource` selects the deleted-owner intervals. -/
structure Scheme (T : CheckedInterface) where
  mode : CoordinateMode
  capCount : Fin T.coordinates → ℕ
  resource : Finset (Fin T.coordinates)
  resourceCount : ℕ
  box : DiskCovering.N22.Lower.Certificates.AngleCells.Cell T.coordinates
  lower : Fin T.coordinates → ℚ
  upper : Fin T.coordinates → ℚ
  facetRole : Fin T.facets → FacetRole T.coordinates
  facetScale : Fin T.facets → ℚ
  pinPrefix : Fin T.pins → Fin (T.coordinates+1)

def facetCoefficient {T : CheckedInterface} (S : Scheme T)
    (r : FacetRole T.coordinates) (j : Fin T.coordinates) : ℚ :=
  match r with
  | .one => 1
  | .lower i => gapCoefficient S.mode i j-S.lower i
  | .upper i => S.upper i-gapCoefficient S.mode i j
  | .resource => (S.resourceCount : ℚ)*boundaryArcCap-
      ∑ i∈S.resource,gapCoefficient S.mode i j

/-- This check binds every numerical matrix row and pin coefficient to
the same physical arc coordinates. It also checks the exact closed cell. -/
def check {T : CheckedInterface} (S : Scheme T) : Bool := decide (
  (S.mode=.deficits → 0<slack T.coordinates ∧ ∀ i,S.capCount i≤1) ∧
  (∀ i,S.lower i=0 ∨ ∃ b∈S.box,b.index=i ∧ S.lower i=b.lower*boundaryArcCap) ∧
  (∀ i,S.upper i=(S.capCount i : ℚ)*boundaryArcCap ∨
    ∃ b∈S.box,b.index=i ∧ S.upper i=b.upper*boundaryArcCap) ∧
  (∀ p,0≤S.facetScale p) ∧
  (∀ p j,T.energy.facet p j=S.facetScale p*facetCoefficient S (S.facetRole p) j) ∧
  (∀ v i,T.role v=.pin i → ∀ j,
    T.angle.pinCoefficient v j=prefixCoefficient S.mode (S.pinPrefix i) j))

/-- Coefficients of the difference between two original endpoint turns. -/
def endpointDifference {b : ℕ} (a c p : Fin (b+1)) : ℤ :=
  (if p=a then 1 else 0)-(if p=c then 1 else 0)

def orientationSign (reverse : Bool) : ℤ := if reverse then -1 else 1

/-- All entries are finite labels. `winding` records the integer crossings
of the original boundary cut, and is checked rather than presumed. -/
structure Layout (b n p : ℕ) where
  block : Fin n → Finset (Fin b)
  base : Fin (b+1)
  winding : Fin p → ℤ
  reverse : Bool

/-- The pinned layout uses the sum of the preceding block cardinalities at each cut. -/
def layoutOf {b n p : ℕ} (pin : Fin p → Fin (b+1)) (block : Fin n → Finset (Fin b))
    (prefixAt : Fin p → Fin (n+1)) (first : Fin p) (reverse : Bool) : Layout b n p where
  block := block
  base := pin first
  winding := fun i =>
    (orientationSign reverse * ((pin i).val - ((pin first).val : ℤ)) -
      ∑ j ∈ «prefix» (prefixAt i), ((block j).card : ℤ)) / b
  reverse := reverse

@[noinline] def layoutOfStored {b n p : ℕ} (pins : Vector (Fin (b+1)) p)
    (blocks : Vector (Finset (Fin b)) n) (prefixAt : Fin p → Fin (n+1))
    (first : Fin p) (reverse : Bool) : Layout b n p :=
  layoutOf (fun i => pins[i.val]) (fun j => blocks[j.val]) prefixAt first reverse

def layoutOfFast {b n p : ℕ} (pin : Fin p → Fin (b+1)) (block : Fin n → Finset (Fin b))
    (prefixAt : Fin p → Fin (n+1)) (first : Fin p) (reverse : Bool) : Layout b n p :=
  layoutOfStored (Vector.ofFn pin) (Vector.ofFn block) prefixAt first reverse

@[csimp] theorem layoutOf_eq_fast : @layoutOf = @layoutOfFast := by
  funext b n p pin block prefixAt first reverse
  simp [layoutOfFast, layoutOfStored]

def layoutCheck {T : CheckedInterface} {b : ℕ}
    (pin : Fin T.pins → Fin (b+1)) (S : Scheme T)
    (L : Layout b T.coordinates T.pins) : Bool := decide (
  (∀ i j,i≠j → Disjoint (L.block i) (L.block j)) ∧
  Finset.univ.biUnion L.block=Finset.univ ∧
  (∀ i,(L.block i).card≤S.capCount i) ∧
  (∑ i∈S.resource,(L.block i).card)≤S.resourceCount ∧
  (∀ i p,orientationSign L.reverse*endpointDifference (pin i) L.base p =
    (∑ j∈«prefix» (S.pinPrefix i),∑ o∈L.block j,
      endpointDifference o.succ o.castSucc p)+
    L.winding i*endpointDifference (Fin.last b) ⟨0,by omega⟩ p))

private def boundaryAt {b : ℕ} (owns : Fin b → Bool) (p : Fin (b+1)) : ℤ :=
  (if hp : 0 < p.val then
    if owns ⟨p.val-1, by have := p.isLt; omega⟩ then 1 else 0
  else 0) -
  (if hp : p.val < b then if owns ⟨p.val,hp⟩ then 1 else 0 else 0)

private theorem boundaryAt_eq {b : ℕ} (owners : Finset (Fin b)) (p : Fin (b+1)) :
    boundaryAt (fun o => decide (o ∈ owners)) p = ∑ o ∈ owners, endpointDifference o.succ o.castSucc p := by
  unfold boundaryAt
  simp only [endpointDifference, Finset.sum_sub_distrib, decide_eq_true_eq]
  congr 1
  · split
    · rename_i hp
      let k : Fin b := ⟨p.val-1, by have := p.isLt; omega⟩
      have hit (o : Fin b) : p = o.succ ↔ o = k := by
        simp only [Fin.ext_iff, Fin.val_succ, k]
        omega
      change (if k ∈ owners then (1 : ℤ) else 0) = _
      simp_rw [hit]
      simp
    · rename_i hp
      have miss (o : Fin b) : p ≠ o.succ := by
        intro eq
        have val := congrArg Fin.val eq
        simp only [Fin.val_succ] at val
        omega
      simp only [miss, ite_false, Finset.sum_const_zero]
  · split
    · rename_i hp
      let k : Fin b := ⟨p.val,hp⟩
      have hit (o : Fin b) : p = o.castSucc ↔ o = k := by
        simp only [Fin.ext_iff, Fin.val_castSucc, k]
        exact eq_comm
      change (if k ∈ owners then (1 : ℤ) else 0) = _
      simp_rw [hit]
      simp
    · rename_i hp
      have miss (o : Fin b) : p ≠ o.castSucc := by
        intro eq
        have := o.isLt
        have val := congrArg Fin.val eq
        simp only [Fin.val_castSucc] at val
        omega
      simp only [miss, ite_false, Finset.sum_const_zero]

private theorem boundaryAt_union {b n : ℕ} (blocks : Fin n → Finset (Fin b))
    (part : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j))
    (indices : Finset (Fin n)) (p : Fin (b+1)) :
    boundaryAt (fun o => decide (o ∈ indices.biUnion blocks)) p =
      ∑ j ∈ indices, ∑ o ∈ blocks j, endpointDifference o.succ o.castSucc p := by
  rw [boundaryAt_eq, Finset.sum_biUnion]
  intro i _ j _ hij
  exact part i j hij

private def ownerSlot {b n : ℕ} (block : Fin n → Finset (Fin b)) (o : Fin b) :
    Option (Fin n) :=
  match (List.finRange n).filter (fun i => o ∈ block i) with
  | [i] => some i
  | _ => none

private theorem ownerSlot_eq_some {b n : ℕ} (block : Fin n → Finset (Fin b)) (o : Fin b) (i : Fin n) :
    ownerSlot block o = some i ↔ o ∈ block i ∧ ∀ j, o ∈ block j → j = i := by
  let uses := (List.finRange n).filter (fun j => o ∈ block j)
  have mem (j : Fin n) : j ∈ uses ↔ o ∈ block j := by simp [uses]
  have hSlot : ownerSlot block o = some i ↔ uses = [i] := by
    unfold ownerSlot
    dsimp only [uses]
    generalize (List.finRange n).filter (fun j => decide (o ∈ block j)) = indices
    cases indices with
    | nil => simp
    | cons j rest => cases rest <;> simp
  rw [hSlot]
  constructor
  · intro h
    refine ⟨(mem i).mp (by simp [h]), ?_⟩
    intro j hj
    simpa [h] using (mem j).mpr hj
  · rintro ⟨hi, unique⟩
    have set : uses.toFinset = {i} := by
      ext j
      rw [List.mem_toFinset, Finset.mem_singleton, mem]
      exact ⟨unique j, fun h => h.symm ▸ hi⟩
    have nodup : uses.Nodup := (List.nodup_finRange n).filter _
    have len : uses.length = 1 := by
      rw [← List.toFinset_card_of_nodup nodup, set, Finset.card_singleton]
    obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp len
    have eq : j = i := unique j ((mem j).mp (by simp [hj]))
    simpa only [eq] using hj

private theorem partition_iff {b n : ℕ} (block : Fin n → Finset (Fin b)) :
    (∀ o, (ownerSlot block o).isSome) ↔
      (∀ i j, i ≠ j → Disjoint (block i) (block j)) ∧
      Finset.univ.biUnion block = Finset.univ := by
  constructor
  · intro ok
    constructor
    · intro i j neq
      apply Finset.disjoint_left.mpr
      intro o hi hj
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (ok o)
      have only := (ownerSlot_eq_some block o k).mp hk |>.2
      exact neq ((only i hi).trans (only j hj).symm)
    · apply Finset.eq_univ_of_forall
      intro o
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (ok o)
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, (ownerSlot_eq_some block o k).mp hk |>.1⟩
  · rintro ⟨disj, cover⟩ o
    have ho : o ∈ Finset.univ.biUnion block := cover.symm ▸ Finset.mem_univ o
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ho
    apply Option.isSome_iff_exists.mpr
    refine ⟨i, (ownerSlot_eq_some block o i).mpr ⟨hi, ?_⟩⟩
    intro j hj
    by_contra neq
    exact (Finset.disjoint_left.mp (disj j i neq)) hj hi

private def beforeSlot {n : ℕ} (slot : Option (Fin n)) (p : Fin (n+1)) : Bool :=
  match slot with
  | some i => decide (i.val < p.val)
  | none => false

private theorem prefixMem {b n : ℕ} (block : Fin n → Finset (Fin b))
    (valid : ∀ o, (ownerSlot block o).isSome) (p : Fin (n+1)) (o : Fin b) :
    beforeSlot (ownerSlot block o) p =
      decide (o ∈ («prefix» p).biUnion block) := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (valid o)
  obtain ⟨mem, unique⟩ := (ownerSlot_eq_some block o i).mp hi
  simp only [hi, beforeSlot]
  apply decide_eq_decide.mpr
  constructor
  · intro h
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, mem⟩
  · intro h
    obtain ⟨j, hj, inBlock⟩ := Finset.mem_biUnion.mp h
    rw [unique j inBlock] at hj
    exact (Finset.mem_filter.mp hj).2

/-- Assign each owner to its unique block once and use that index at every prefix. -/
@[no_expose, noinline] def layoutCheckWith {T : CheckedInterface} {b : ℕ}
    (pins : Vector (Fin (b+1)) T.pins) (S : Scheme T)
    (blocks : Vector (Finset (Fin b)) T.coordinates) (base : Fin (b+1))
    (winding : Vector ℤ T.pins) (reverse : Bool) : Bool :=
  let block (i : Fin T.coordinates) := blocks[i.val]
  let slots := Vector.ofFn (ownerSlot block)
  decide (
    (∀ o : Fin b, (slots[o.val]).isSome) ∧
    (∀ i, (block i).card ≤ S.capCount i) ∧
    (∑ i ∈ S.resource, (block i).card) ≤ S.resourceCount ∧
    (∀ (i : Fin T.pins) (p : Fin (b+1)), orientationSign reverse * endpointDifference pins[i.val] base p =
      boundaryAt (fun o => beforeSlot slots[o.val] (S.pinPrefix i)) p +
        winding[i.val] * endpointDifference (Fin.last b) ⟨0, by omega⟩ p))

private theorem layoutCheckWith_eq {T : CheckedInterface} {b : ℕ}
    (pins : Vector (Fin (b+1)) T.pins) (S : Scheme T)
    (blocks : Vector (Finset (Fin b)) T.coordinates) (base : Fin (b+1))
    (winding : Vector ℤ T.pins) (reverse : Bool) :
    layoutCheckWith pins S blocks base winding reverse =
      layoutCheck (fun i => pins[i.val]) S
        ⟨fun i => blocks[i.val], base, fun i => winding[i.val], reverse⟩ := by
  unfold layoutCheckWith layoutCheck
  apply decide_eq_decide.mpr
  simp only [Vector.getElem_ofFn]
  let block (i : Fin T.coordinates) := blocks[i.val]
  change ((∀ o, (ownerSlot block o).isSome) ∧ _) ↔
    (∀ i j, i ≠ j → Disjoint (block i) (block j)) ∧ Finset.univ.biUnion block = Finset.univ ∧ _
  have link (valid : ∀ o, (ownerSlot block o).isSome)
      (disj : ∀ i j, i ≠ j → Disjoint (block i) (block j))
      (i : Fin T.pins) (p : Fin (b+1)) :
      boundaryAt (fun o => beforeSlot (ownerSlot block o) (S.pinPrefix i)) p =
      ∑ j ∈ «prefix» (S.pinPrefix i), ∑ o ∈ block j, endpointDifference o.succ o.castSucc p := by
    rw [show (fun o => beforeSlot (ownerSlot block o) (S.pinPrefix i)) =
      (fun o => decide (o ∈ («prefix» (S.pinPrefix i)).biUnion block))
      from funext (prefixMem block valid (S.pinPrefix i))]
    exact boundaryAt_union block disj _ _
  constructor
  · rintro ⟨valid, caps, resource, endpoints⟩
    obtain ⟨disj, cover⟩ := (partition_iff block).mp valid
    refine ⟨disj, cover, caps, resource, ?_⟩
    intro i p
    have h := endpoints i p
    rw [link valid disj i p] at h
    exact h
  · rintro ⟨disj, cover, caps, resource, endpoints⟩
    have valid := (partition_iff block).mpr ⟨disj, cover⟩
    refine ⟨valid, caps, resource, ?_⟩
    intro i p
    rw [link valid disj i p]
    exact endpoints i p

def layoutCheckFast {T : CheckedInterface} {b : ℕ}
    (pin : Fin T.pins → Fin (b+1)) (S : Scheme T) (L : Layout b T.coordinates T.pins) : Bool :=
  layoutCheckWith (Vector.ofFn pin) S (Vector.ofFn L.block) L.base
    (Vector.ofFn L.winding) L.reverse

@[csimp] theorem layoutCheck_eq_fast : @layoutCheck = @layoutCheckFast := by
  funext T b pin S L
  cases L
  simp [layoutCheckFast, layoutCheckWith_eq]

noncomputable def incidenceCheck {T : CheckedInterface} {D : StrictVoronoiCover}
    (A : ActualData D T) (S : Scheme T)
    (L : Layout D.B T.coordinates T.pins) : Bool := layoutCheck A.pin S L

def castLayout {b b' n p : ℕ} (h : b=b') (L : Layout b n p) : Layout b' n p where
  block := fun i => (L.block i).image (Fin.cast h)
  base := Fin.cast (congrArg Nat.succ h) L.base
  winding := L.winding
  reverse := L.reverse

theorem layoutCheck_cast {T : CheckedInterface} {b b' : ℕ} (h : b=b')
    (pin : Fin T.pins → Fin (b+1)) (S : Scheme T)
    (L : Layout b T.coordinates T.pins) :
    layoutCheck (fun i => Fin.cast (congrArg Nat.succ h) (pin i)) S (castLayout h L)=
      layoutCheck pin S L := by
  subst b'
  cases L
  simp only [castLayout,Fin.cast_refl,Finset.image_id,id_eq]

noncomputable section

def coordinates {n : ℕ} (mode : CoordinateMode) (g : Fin n → ℝ) : Fin n → ℝ :=
  match mode with
  | .arcs => g
  | .deficits => DiskCovering.Energy.Analytic.GapSimplex.coordinate (boundaryArcCap : ℝ) (slack n : ℝ) g

def blockArc {D : StrictVoronoiCover} {n p : ℕ}
    (L : Layout D.B n p) (i : Fin n) : ℝ := ∑ o∈L.block i,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o

private theorem constant_dot {n : ℕ} (x : Fin n → ℝ) (hx : ∑ i,x i=1) (q : ℚ) :
    (∑ i,(q : ℝ)*x i)=(q : ℝ) := by rw [← Finset.mul_sum,hx,mul_one]

private theorem indicator_dot {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (∑ j, (((if i=j then 1 else 0) : ℚ) : ℝ) * x j) = x i := by
  have h (j : Fin n) : (((if i=j then 1 else 0) : ℚ) : ℝ) * x j =
      if i=j then x j else 0 := by split_ifs <;> norm_num
  simp_rw [h]
  simp

theorem gapCoefficient_dot {n : ℕ} (mode : CoordinateMode)
    (x g : Fin n → ℝ) (hsum : ∑ j,x j=1)
    (hrec : ∀ i,g i=match mode with
      | .arcs => x i
      | .deficits => (boundaryArcCap : ℝ)-(slack n : ℝ)*x i)
    (i : Fin n) :
    (∑ j,(gapCoefficient mode i j : ℝ)*x j)=g i := by
  rw [hrec i]
  cases mode with
  | arcs => simpa only [gapCoefficient] using indicator_dot x i
  | deficits =>
      simp only [gapCoefficient]
      push_cast
      simp only [sub_mul,Finset.sum_sub_distrib]
      rw [constant_dot x hsum]
      rw [show (∑ j, (slack n : ℝ) * (((if i=j then 1 else 0) : ℚ) : ℝ) * x j) =
          (slack n : ℝ) * x i by
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, indicator_dot]]

theorem prefixCoefficient_dot {n : ℕ} (mode : CoordinateMode)
    (x g : Fin n → ℝ) (hgap : ∀ i,(∑ j,(gapCoefficient mode i j : ℝ)*x j)=g i)
    (p : Fin (n+1)) :
    (∑ j,(prefixCoefficient mode p j : ℝ)*x j)=∑ i∈«prefix» p,g i := by
  simp only [prefixCoefficient]
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => hgap i

theorem coordinates_sound {n : ℕ} (mode : CoordinateMode) (g : Fin n → ℝ)
    (hg : ∀ i,0≤g i) (hsum : ∑ i,g i=1)
    (hm : mode=.deficits → 0<(slack n : ℝ) ∧ ∀ i,g i≤(boundaryArcCap : ℝ)) :
    (∀ i,0≤coordinates mode g i) ∧ (∑ i,coordinates mode g i)=1 ∧
      ∀ i,(∑ j,(gapCoefficient mode i j : ℝ)*coordinates mode g j)=g i := by
  cases mode with
  | arcs =>
      refine ⟨hg,hsum,?_⟩
      intro i
      simpa only [gapCoefficient,coordinates] using indicator_dot g i
  | deficits =>
      obtain ⟨hσ,hu⟩ := hm rfl
      have hs : ∑ i,coordinates .deficits g i=1 := by
        apply DiskCovering.Energy.Analytic.GapSimplex.coordinate_sum _ 1 _ g hσ
        · norm_num [slack]
        · exact hsum
      refine ⟨fun i => DiskCovering.Energy.Analytic.GapSimplex.coordinate_nonneg _ _ g hσ hu i,hs,?_⟩
      apply gapCoefficient_dot .deficits _ g hs
      intro i
      exact DiskCovering.Energy.Analytic.GapSimplex.gap_reconstruct _ _ g hσ i

private def evaluate {b : ℕ} (turn : Fin (b+1) → ℝ)
    (a : Fin (b+1) → ℤ) : ℝ := ∑ p,(a p : ℝ)*turn p

private theorem evaluate_difference {b : ℕ} (turn : Fin (b+1) → ℝ)
    (a c : Fin (b+1)) :
    evaluate turn (endpointDifference a c)=turn a-turn c := by
  simp [evaluate,endpointDifference,sub_mul,Finset.sum_sub_distrib,ite_mul]

private theorem evaluate_add {b : ℕ} (turn : Fin (b+1) → ℝ)
    (a c : Fin (b+1) → ℤ) :
    evaluate turn (fun p => a p+c p)=evaluate turn a+evaluate turn c := by
  simp [evaluate,add_mul,Finset.sum_add_distrib]

private theorem evaluate_smul {b : ℕ} (turn : Fin (b+1) → ℝ)
    (k : ℤ) (a : Fin (b+1) → ℤ) :
    evaluate turn (fun p => k*a p)=(k : ℝ)*evaluate turn a := by
  simp [evaluate,mul_assoc,Finset.mul_sum]

private theorem evaluate_sum {b : ℕ} {ι : Type*} [Fintype ι]
    (turn : Fin (b+1) → ℝ) (s : Finset ι) (a : ι → Fin (b+1) → ℤ) :
    evaluate turn (fun p => ∑ i∈s,a i p)=∑ i∈s,evaluate turn (a i) := by
  simp only [evaluate,Int.cast_sum,Finset.sum_mul]
  exact Finset.sum_comm

variable {T : CheckedInterface} {D : StrictVoronoiCover}
  (A : ActualData D T) (S : Scheme T) (L : Layout D.B T.coordinates T.pins)

theorem blockArc_nonneg (i : Fin T.coordinates) : 0≤blockArc L i := by
  exact Finset.sum_nonneg fun o _ => ((DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) o).le

theorem blockArc_card_upper (i : Fin T.coordinates) :
    blockArc L i≤((L.block i).card : ℝ)*(boundaryArcCap : ℝ) := by
  calc
    _ ≤ ∑ _o∈L.block i,(boundaryArcCap : ℝ) :=
      Finset.sum_le_sum fun o _ => (D.arc_lt_cap o).le
    _ = _ := by simp

theorem blockArc_sum (hL : incidenceCheck A S L=true) :
    ∑ i,blockArc L i=1 := by
  classical
  unfold incidenceCheck layoutCheck at hL
  obtain ⟨hdis,hcover,-,-,-⟩ := of_decide_eq_true hL
  calc
    _ = ∑ o∈Finset.univ.biUnion L.block,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
      symm
      apply Finset.sum_biUnion
      intro i _ j _ hij
      exact hdis i j hij
    _ = 1 := by rw [hcover]; exact (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)

theorem blockArc_upper (hL : incidenceCheck A S L=true) (i : Fin T.coordinates) :
    blockArc L i≤(S.capCount i : ℝ)*(boundaryArcCap : ℝ) := by
  unfold incidenceCheck layoutCheck at hL
  obtain ⟨-, -,hcard,-,-⟩ := of_decide_eq_true hL
  exact (blockArc_card_upper (D:=D) L i).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i)
      (by norm_num [boundaryArcCap]))

theorem blockArc_resource (hL : incidenceCheck A S L=true) :
    (∑ i∈S.resource,blockArc L i)≤(S.resourceCount : ℝ)*(boundaryArcCap : ℝ) := by
  unfold incidenceCheck layoutCheck at hL
  obtain ⟨-,-,-,hcount,-⟩ := of_decide_eq_true hL
  calc
    _ ≤ ∑ i∈S.resource,((L.block i).card : ℝ)*(boundaryArcCap : ℝ) :=
      Finset.sum_le_sum fun i _ => blockArc_card_upper (D:=D) L i
    _ = (∑ i∈S.resource,((L.block i).card : ℝ))*(boundaryArcCap : ℝ) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount)
      (by norm_num [boundaryArcCap])

/-- The endpoint-incidence check proves the phase from original turns.
The cyclic seam contributes exactly the checked integer winding. -/
theorem blockArc_phase (hL : incidenceCheck A S L=true) (i : Fin T.pins) :
    (if L.reverse then -(D.boundary.turns (A.pin i))
      else D.boundary.turns (A.pin i)) =
    (if L.reverse then -(D.boundary.turns L.base) else D.boundary.turns L.base)+
      (∑ j∈«prefix» (S.pinPrefix i),blockArc L j)+(L.winding i : ℝ) := by
  unfold incidenceCheck layoutCheck at hL
  obtain ⟨-,-,-,-,hcoeff⟩ := of_decide_eq_true hL
  have hf := congrArg (evaluate D.boundary.turns) (funext (hcoeff i))
  rw [evaluate_smul,evaluate_difference,evaluate_add,evaluate_smul,
    evaluate_difference,evaluate_sum] at hf
  have hblocks : (∑ j∈«prefix» (S.pinPrefix i),
      evaluate D.boundary.turns (fun p => ∑ o∈L.block j,
        endpointDifference o.succ o.castSucc p))=
      ∑ j∈«prefix» (S.pinPrefix i),blockArc L j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [evaluate_sum]
    simp only [evaluate_difference,blockArc,DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc]
  rw [hblocks] at hf
  have hperiod : D.boundary.turns (Fin.last D.B)-
      D.boundary.turns ⟨0,by omega⟩=1 := by
    rw [D.boundary.period]
    ring
  rw [hperiod,mul_one] at hf
  cases hr : L.reverse <;> simp [hr,orientationSign] at hf ⊢ <;> linarith

theorem interval_bounds (hS : check S=true) (hL : incidenceCheck A S L=true)
    (hbox : DiskCovering.N22.Lower.Certificates.AngleCells.Satisfied (boundaryArcCap : ℝ) (blockArc L) S.box) :
    ∀ i,(S.lower i : ℝ)≤blockArc L i ∧ blockArc L i≤(S.upper i : ℝ) := by
  unfold check at hS
  obtain ⟨-,hlo,hup,-,-,-⟩ := of_decide_eq_true hS
  intro i
  constructor
  · rcases hlo i with hz | ⟨b,hb,hbi,hval⟩
    · rw [hz]
      simpa using blockArc_nonneg (D:=D) L i
    · rw [hval]
      push_cast
      simpa only [hbi] using (hbox b hb).1
  · rcases hup i with hv | ⟨b,hb,hbi,hval⟩
    · rw [hv]
      push_cast
      exact blockArc_upper A S L hL i
    · rw [hval]
      push_cast
      simpa only [hbi] using (hbox b hb).2

theorem physical_coordinates (hS : check S=true) (hL : incidenceCheck A S L=true) :
    (∀ i,0≤coordinates S.mode (blockArc L) i) ∧
    (∑ i,coordinates S.mode (blockArc L) i)=1 ∧
    ∀ i,(∑ j,(gapCoefficient S.mode i j : ℝ)*coordinates S.mode (blockArc L) j)=
      blockArc L i := by
  apply coordinates_sound S.mode (blockArc L) (blockArc_nonneg (D:=D) L)
    (blockArc_sum A S L hL)
  intro hm
  unfold check at hS
  obtain ⟨hmode,-,-,-,-,-⟩ := of_decide_eq_true hS
  obtain ⟨hσ,hcount⟩ := hmode hm
  refine ⟨by exact_mod_cast hσ,?_⟩
  intro i
  have h := blockArc_upper A S L hL i
  have hc : (S.capCount i : ℝ)≤1 := by exact_mod_cast hcount i
  have hA : (0:ℝ)≤(boundaryArcCap : ℝ) := by norm_num [boundaryArcCap]
  nlinarith

theorem facet_semantics (hS : check S=true) (hL : incidenceCheck A S L=true)
    (hbox : DiskCovering.N22.Lower.Certificates.AngleCells.Satisfied (boundaryArcCap : ℝ) (blockArc L) S.box)
    (p : Fin T.facets) :
    0≤∑ j,(T.energy.facet p j : ℝ)*coordinates S.mode (blockArc L) j := by
  obtain ⟨-,hsum,hgap⟩ := physical_coordinates A S L hS hL
  unfold check at hS
  obtain ⟨-,-,-,hscale,hcoeff,-⟩ := of_decide_eq_true hS
  have hb := interval_bounds A S L hS hL hbox
  have hr := blockArc_resource A S L hL
  let x := coordinates S.mode (blockArc L)
  have hrow : (∑ j,(T.energy.facet p j : ℝ)*x j)=
      (S.facetScale p : ℝ)*(∑ j,(facetCoefficient S (S.facetRole p) j : ℝ)*x j) := by
    simp only [hcoeff]
    push_cast
    simp only [mul_assoc,Finset.mul_sum]
  rw [hrow]
  apply mul_nonneg (by exact_mod_cast hscale p)
  cases hp : S.facetRole p with
  | one => simp [facetCoefficient,hsum,x]
  | lower i =>
      simp only [facetCoefficient]
      push_cast
      simp only [sub_mul,Finset.sum_sub_distrib]
      rw [constant_dot x hsum]
      change 0≤(∑ j,(gapCoefficient S.mode i j : ℝ)*
        coordinates S.mode (blockArc L) j)-(S.lower i : ℝ)
      rw [hgap i]
      exact sub_nonneg.mpr (hb i).1
  | upper i =>
      simp only [facetCoefficient]
      push_cast
      simp only [sub_mul,Finset.sum_sub_distrib]
      rw [constant_dot x hsum]
      change 0≤(S.upper i : ℝ)-(∑ j,(gapCoefficient S.mode i j : ℝ)*
        coordinates S.mode (blockArc L) j)
      rw [hgap i]
      exact sub_nonneg.mpr (hb i).2
  | resource =>
      simp only [facetCoefficient]
      push_cast
      simp only [sub_mul,Finset.sum_sub_distrib]
      rw [← Finset.mul_sum,hsum,mul_one]
      have he : (∑ j,(∑ i∈S.resource,(gapCoefficient S.mode i j : ℝ))*x j)=
          ∑ i∈S.resource,blockArc L i := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => hgap i
      rw [he]
      exact sub_nonneg.mpr hr

theorem pinTurn_semantics (hS : check S=true) (hL : incidenceCheck A S L=true)
    (v : Fin T.vertices) (i : Fin T.pins) (hi : T.role v=.pin i) :
    DiskCovering.N22.Lower.Certificates.AngleTransport.pinTurn T.angle (coordinates S.mode (blockArc L)) v=
      ∑ j∈«prefix» (S.pinPrefix i),blockArc L j := by
  obtain ⟨-,-,hgap⟩ := physical_coordinates A S L hS hL
  unfold check at hS
  obtain ⟨-,-,-,-,-,hcoeff⟩ := of_decide_eq_true hS
  simp only [DiskCovering.N22.Lower.Certificates.AngleTransport.pinTurn,hcoeff v i hi]
  exact prefixCoefficient_dot S.mode _ _ hgap (S.pinPrefix i)

/-- Complete actual network consumer. All rods come from actual faces and
owner endpoints; all phases and facets come from the original arc partition.
The finite checks never ask whether an unknown real matrix is PSD. -/
theorem excludes (hS : check S=true) (hL : incidenceCheck A S L=true)
    (hbox : DiskCovering.N22.Lower.Certificates.AngleCells.Satisfied (boundaryArcCap : ℝ) (blockArc L) S.box) : False := by
  obtain ⟨hx,hsum,-⟩ := physical_coordinates A S L hS hL
  let base : ℝ := if L.reverse then -(D.boundary.turns L.base)
    else D.boundary.turns L.base
  apply A.excludes L.reverse (2*Real.pi*base) (coordinates S.mode (blockArc L))
    hx hsum (facet_semantics A S L hS hL hbox)
  intro v i hi
  apply A.phase_of_integer_turn L.reverse (2*Real.pi*base)
    (coordinates S.mode (blockArc L)) v i (L.winding i)
  rw [pinTurn_semantics A S L hS hL v i hi]
  have hπ : (2:ℝ)*Real.pi≠0 := by positivity
  have hdiv : (2*Real.pi*base)/(2*Real.pi)=base := by
    exact mul_div_cancel_left₀ base hπ
  rw [hdiv]
  exact blockArc_phase A S L hL i

theorem excludes_empty_cell (hS : check S=true) (hL : incidenceCheck A S L=true)
    (hbox : S.box=[]) : False := by
  apply excludes A S L hS hL
  simp [hbox,DiskCovering.N22.Lower.Certificates.AngleCells.Satisfied]

end
end DiskCovering.N22.Lower.Certificates.ArcCertificateTransport
