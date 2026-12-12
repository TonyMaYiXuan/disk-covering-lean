module

public import DiskCovering.N26.Lower.B16.K9.Physical
public import DiskCovering.N26.Lower.Residual.MaxDegree
public import DiskCovering.N26.Lower.Minimality.CapLedger
meta import DiskCovering.N26.Lower.B16.K9.Physical
meta import DiskCovering.N26.Lower.Residual.MaxDegree
meta import DiskCovering.N26.Lower.Minimality.CapLedger

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.TwoEars
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (edge price)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.N26.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.RadialNormalization
open DiskCovering.N26.Lower.Minimality Minimality.AnnulusFaces Minimality.BoundaryCaps26
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

def sides {n : ℕ} (i : Fin n) : Finset (Fin n) := {i,finRotate n i}
def chord {n : ℕ} (i : Fin n) : Finset (Fin n) := {i,finRotate n (finRotate n i)}
def triple {n : ℕ} (i : Fin n) : Finset (Fin n) := {i,finRotate n i,finRotate n (finRotate n i)}

private def chooseAt {n : ℕ} {α : Type*} (a b : Fin n) (u v w x : α) (ordinary : Fin n → α)
    (i : Fin n) : α :=
  if i=a then u else if i=finRotate n a then v else if i=b then w else if i=finRotate n b then x else ordinary i

private def signature {n : ℕ} (a b : Fin n) :=
  chooseAt a b (triple a) (chord a) (triple b) (chord b) sides

theorem local_order {n : ℕ} (hn : n=16) (a i : Fin n) :
    (sides i).card=2 ∧ (chord i).card=2 ∧ (triple i).card=3 ∧
    (chord i⊆triple a → i=a) ∧ (sides i⊆triple a → i∈sides a) ∧
    (triple i=triple a → i=a) := by
  subst n
  revert a i
  native_decide

set_option maxHeartbeats 0 in
private theorem signatures_inj {n : ℕ} (hn : n=16) (a b : Fin n)
    (off : Disjoint (sides a) (sides b)) : Function.Injective (signature a b) := by
  subst n
  have bound : ∀ a b i j : Fin 16, Disjoint (sides a) (sides b) →
      signature a b i=signature a b j → i=j := by native_decide
  exact fun {i j} => bound a b i j off

private theorem signature_size {n : ℕ} (hn : n=16) (a b i : Fin n) : 2≤(signature a b i).card := by
  subst n
  revert a b i
  native_decide

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R)

def marks (f : D.Face) : Finset (Fin D.B) := Finset.univ.filter fun i => D.boundary.owner i∈f.val

theorem mem_marks (i : Fin D.B) (f : D.Face) :
    i∈marks D f ↔ D.boundary.owner i∈f.val := by simp [marks]

structure Ear (a : Fin D.B) where
  front : D.Face
  back : D.Face
  distinct : front≠back
  shape : front.val={D.boundary.owner a,D.boundary.owner (D.boundary.next a),
    D.boundary.owner (D.boundary.next (D.boundary.next a))}
  edge : (D.boundary.owner a,D.boundary.owner (D.boundary.next (D.boundary.next a))) ∈
    directedEdges (positiveTriangle back)

theorem actualEar (hb : D.B=16) {a : Fin D.B} (ha : a∈earStarts D.boundary) : Nonempty (Ear D a) := by
  obtain ⟨f,g,fg,hf,hg⟩ := DiskCovering.Geometry.UnitDiskVoronoi.OriginalOwnerEar.exists_faces D.boundary D.normalizedCover D.rho_half
    D.normalizedCover D.prepared.private_points (by change 4≤D.B; omega) a (Finset.mem_filter.mp ha).2
  exact ⟨⟨f,g,fg,hf,hg⟩⟩

theorem front_marks {a : Fin D.B} (e : Ear D a) : marks D e.front=triple a := by
  ext i
  simp only [mem_marks,e.shape,triple,(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary),Finset.mem_insert,Finset.mem_singleton,
    D.boundary.owner_injective.eq_iff]

theorem front_pure {a : Fin D.B} (e : Ear D a) : e.front.val⊆unitBoundaryCells D.center := by
  intro v hv
  rw [e.shape] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl <;> apply D.boundary.owner_boundary

theorem back_chord {a : Fin D.B} (e : Ear D a) : chord a⊆marks D e.back := by
  obtain ⟨_,_,ha,hb,_,_,_,_⟩ := directed_edge_owners D.normalizedCover e.back e.edge
  intro i hi
  simp only [chord,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact (mem_marks D _ _).2 ha
  · exact (mem_marks D _ _).2 (by simpa only [(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)] using hb)

theorem front_dart {a i : Fin D.B} (e : Ear D a) (hi : i∈sides a) :
    (D.boundary.owner i,D.boundary.owner (D.boundary.next i))∈directedEdges (positiveTriangle e.front) := by
  simp only [sides,Finset.mem_insert,Finset.mem_singleton,←(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)] at hi
  rcases hi with rfl|rfl <;>
    apply DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed D.boundary D.normalizedCover D.rho_half _ e.front <;>
    rw [e.shape] <;> simp

theorem marks_small {f : D.Face} (notAll : ¬f.val⊆unitBoundaryCells D.center) :
    (marks D f).card≤2 := by
  let own := f.val ∩ unitBoundaryCells D.center
  have less : own.card<f.val.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.inter_subset_left,fun h => notAll (Finset.inter_eq_left.mp h)⟩)
  have sub : (marks D f).image D.boundary.owner⊆own := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_inter.mpr ⟨(mem_marks D _ _).1 hi,D.boundary.owner_boundary i⟩
  have small := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ D.boundary.owner_injective] at small
  rw [f.card] at less
  omega

private theorem charged {a b : Fin D.B} (hb : D.B=16) (ab : a≠b)
    (e : Ear D a) (g : Ear D b) (limit : (allOwnerFaces D.center).card≤2) :
    let F := chooseAt a b e.front e.back g.front g.back (row D)
    Disjoint (sides a) (sides b) ∧ ∀ i, marks D (F i)=signature a b i := by
  have neq : e.front≠g.front := by
    intro eq
    have sig := congrArg (marks D) eq
    rw [front_marks,front_marks] at sig
    exact ab ((local_order hb b a).2.2.2.2.2 sig)
  have off : Disjoint (sides a) (sides b) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact neq (directed_edge_unique D.normalizedCover e.front g.front _
      (front_dart D e hi) (front_dart D g hj))
  have pure : {e.front,g.front}=allOwnerFaces D.center := by
    apply Finset.eq_of_subset_of_card_le
    · intro f hf
      rcases Finset.mem_insert.mp hf with eq|h
      · subst f
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,front_pure D e⟩
      · rw [Finset.mem_singleton.mp h]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,front_pure D g⟩
    · simpa only [Finset.card_pair neq] using limit
  have pure_cases {f : D.Face} (h : f.val⊆unitBoundaryCells D.center) : f=e.front ∨ f=g.front := by
    have mem : f∈allOwnerFaces D.center := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    simpa only [←pure,Finset.mem_insert,Finset.mem_singleton] using mem
  have cross_back {i j : Fin D.B} (p : Ear D i) (q : Ear D j) (ij : i≠j) : p.back≠q.front := by
    intro eq
    have sub := back_chord D p
    rw [eq,front_marks] at sub
    exact ij ((local_order hb j i).2.2.2.1 sub)
  have back_eq {i : Fin D.B} (p : Ear D i) (no : ¬p.back.val⊆unitBoundaryCells D.center) :
      marks D p.back=chord i := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le (back_chord D p)
    simpa only [(local_order hb i i).2.1] using marks_small D no
  have be := back_eq e (fun h => (pure_cases h).elim e.distinct.symm (cross_back e g ab))
  have bg := back_eq g (fun h => (pure_cases h).elim (cross_back g e ab.symm) g.distinct.symm)
  refine ⟨off,fun i => ?_⟩
  dsimp only [signature,chooseAt]
  split_ifs with ha han hbe hbn
  · exact front_marks D e
  · exact be
  · exact front_marks D g
  · exact bg
  · have sub : sides i⊆marks D (row D i) := by
      intro j hj
      apply (mem_marks D _ _).2
      apply paired D i
      simpa only [sides,DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge,Finset.mem_insert,Finset.mem_singleton,
        (DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary),D.boundary.owner_injective.eq_iff] using hj
    have no (k : Fin D.B) (p : Ear D k) (hi : i∉sides k) : row D i≠p.front := by
      intro eq
      rw [eq,front_marks] at sub
      exact hi ((local_order hb k i).2.2.2.2.1 sub)
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le sub
    rw [(local_order hb i i).1]
    apply marks_small D
    intro h
    have notSide {j : Fin D.B} (left : i≠j) (right : i≠finRotate D.B j) : i∉sides j := by
      intro hit
      exact (Finset.mem_insert.mp hit).elim left (fun mem => right (Finset.mem_singleton.mp mem))
    exact (pure_cases h).elim (no a e (notSide ha han)) (no b g (notSide hbe hbn))

open Minimality.EarRows DiskCovering.Geometry.CentralPatch.CentralBarrier

private theorem boundary_cost (cap : R≤workingUpper) (hb : D.B=16) {a b : Fin D.B}
    (e : Ear D a) (g : Ear D b) (off : Disjoint (sides a) (sides b)) :
    let F := chooseAt a b e.front e.back g.front g.back (row D)
    24*Real.pi-12*(3517/1000)-2*(548/100) ≤ (∑ i,W D.boundary i)-(∑ i,scale D (F i)) := by
  let F := chooseAt a b e.front e.back g.front g.back (row D)
  let x := fun i => W D.boundary i-scale D (F i)-12*θ D.boundary i
  let T := Finset.univ \ (sides a ∪ sides b)
  have sn (i : Fin D.B) : i≠finRotate D.B i := by
    intro eq
    apply D.boundary.neighbor_labels_ne (by change 2≤D.B; omega) i
    exact congrArg D.boundary.owner (by simpa only [(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)] using eq)
  have sep (i j : Fin D.B) (hi : i∈sides a) (hj : j∈sides b) : i≠j := by
    intro eq
    exact Finset.disjoint_left.mp off hi (eq.symm ▸ hj)
  have ab := sep a b (by simp [sides]) (by simp [sides])
  have anb := sep a (finRotate _ b) (by simp [sides]) (by simp [sides])
  have nab := sep (finRotate _ a) b (by simp [sides]) (by simp [sides])
  have nanb := sep (finRotate _ a) (finRotate _ b) (by simp [sides]) (by simp [sides])
  have slots (i : Fin D.B) : ∑ j∈sides i,x j=x i+x (finRotate D.B i) := by
    rw [sides,Finset.sum_insert (by simpa using sn i : i∉({finRotate _ i}:Finset _)),Finset.sum_singleton]
  have sa : -548/100 ≤ ∑ i∈sides a,x i := by
    have price := Minimality.CapBack.paid_at D cap (Or.inr hb) e.front e.back a e.shape e.edge
    rw [(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)] at price
    rw [slots]
    dsimp only [x]
    simp only [F,chooseAt,ite_true,ite_eq_right (sn a).symm]
    linarith only [price]
  have sb : -548/100 ≤ ∑ i∈sides b,x i := by
    have price := Minimality.CapBack.paid_at D cap (Or.inr hb) g.front g.back b g.shape g.edge
    rw [(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)] at price
    rw [slots]
    dsimp only [x]
    simp only [F,chooseAt,ite_true,ite_eq_right ab.symm,ite_eq_right anb.symm,ite_eq_right nab.symm,
      ite_eq_right nanb.symm,ite_eq_right (sn b).symm]
    linarith only [price]
  have tc : T.card=12 := by
    dsimp only [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_union_of_disjoint off,(local_order hb a a).1,(local_order hb b b).1]
    omega
  have reg := Finset.sum_le_sum (s:=T) (f:=fun _ => -(3517/1000 : ℝ)) (g:=x) (fun i hi => by
    have out := (Finset.mem_sdiff.mp hi).2
    simp only [Finset.mem_union,sides,Finset.mem_insert,Finset.mem_singleton,not_or] at out
    have p := Minimality.AnnulusTwelve.price_row D cap i
    norm_num only [Minimality.AnnulusTwelve.intercept,Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat,Nat.cast_ofNat] at p
    dsimp only [x]
    simp only [F,chooseAt,ite_eq_right out.1.1,ite_eq_right out.1.2,ite_eq_right out.2.1,ite_eq_right out.2.2]
    linarith only [p])
  rw [Finset.sum_const,nsmul_eq_mul,tc] at reg
  have split := Finset.sum_sdiff (f:=x) (Finset.subset_univ (sides a∪sides b))
  change (∑ i∈T,x i)+(∑ i∈sides a∪sides b,x i)=∑ i,x i at split
  rw [Finset.sum_union off] at split
  have complete : (∑ i,x i) = (∑ i,W D.boundary i)-(∑ i,scale D (F i))-24*Real.pi := by
    simp only [x,Finset.sum_sub_distrib,←Finset.mul_sum,
      Minimality.RawRows.angle_total D.boundary D.normalizedCover (D.rho_lt.le.trans cap)]
    ring
  change _ ≤ (∑ i,W D.boundary i)-(∑ i,scale D (F i))
  linarith only [sa,sb,reg,split,complete]

private theorem small_marks_of_paired {z : Fin D.m} (hz : z∈deepSites D.center) {f : D.Face}
    (hf : f∈DiskCovering.N26.Lower.Residual.Star.pairedFaces D.normalizedCover D.prepared.private_points hz) : (marks D f).card≤1 := by
  by_contra! bad
  obtain ⟨i,hi,j,hj,ij⟩ := Finset.one_lt_card.mp bad
  obtain ⟨x,hx,y,hy,xy,nx,ny⟩ := DiskCovering.N26.Lower.Residual.Star.two_interior D.normalizedCover D.prepared.private_points hz hf
  have neq {u : Fin D.m} (nu : u∉unitBoundaryCells D.center) (k : Fin D.B) : u≠D.boundary.owner k := by
    rintro rfl
    exact nu (D.boundary.owner_boundary k)
  have face := face_vertices_of_three D.normalizedCover f xy (neq nx i) (neq ny i) hx hy ((mem_marks D _ _).1 hi)
  have mem := (mem_marks D _ _).1 hj
  rw [face] at mem
  rcases Finset.mem_insert.mp mem with eq|mem
  · exact neq nx j eq.symm
  rcases Finset.mem_insert.mp mem with eq|mem
  · exact neq ny j eq.symm
  · exact ij (D.boundary.owner_injective (Finset.mem_singleton.mp mem)).symm

/-- Two original one-ear caps consume four different actual faces. Together with
the twelve intervening boundary faces, they leave eighteen faces for any deep star
and its partners. This excludes valencies four and eight without any condition on
the labeling or triangulation of the core. -/
theorem excludes (cap : R≤workingUpper) (hm : D.m=26) (hb : D.B=16)
    (pure : (allOwnerFaces D.center).card≤2) (two : 2≤(earStarts D.boundary).card)
    {z : Fin D.m} (hz : z∈deepSites D.center)
    (degree : (neighbors D.center z).card=4 ∨ (neighbors D.center z).card=8) : False := by
  obtain ⟨a,ha,b,gb,ab⟩ := Finset.one_lt_card.mp (by omega : 1<(earStarts D.boundary).card)
  obtain ⟨e⟩ := actualEar D hb ha
  obtain ⟨g⟩ := actualEar D hb gb
  let F := chooseAt a b e.front e.back g.front g.back (row D)
  let G := Finset.univ.image F
  let p := DiskCovering.N26.Lower.Residual.Star.pairedFaces D.normalizedCover D.prepared.private_points hz
  obtain ⟨off,hkey⟩ := charged D hb ab e g pure
  have inj : Function.Injective F := by
    intro i j eq
    apply signatures_inj hb a b off
    rw [←hkey i,←hkey j]
    exact congrArg (marks D) eq
  have gc : G.card=16 := by
    dsimp only [G]
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
    exact hb
  have dis : Disjoint G p := by
    apply Finset.disjoint_left.mpr
    intro f hf hfp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    have small := small_marks_of_paired D hz hfp
    change (marks D (F i)).card≤1 at small
    rw [hkey i] at small
    have big := signature_size hb a b i
    omega
  have rho := D.rho_lt.le.trans cap
  have total := Minimality.RawRows.shoelace D.boundary D.normalizedCover rho
  change (∑ i,W D.boundary i)=∑ f,scale D f at total
  have card := Minimality.RawRows.count_faces D.boundary D.normalizedCover rho
  change Fintype.card D.Face+D.B+2=2*D.m at card
  have pc : p.card=2*(neighbors D.center z).card :=
    DiskCovering.N26.Lower.Residual.Star.paired_card D.normalizedCover D.prepared.private_points hz
  let T := Finset.univ \ (G∪p)
  have tc : T.card+p.card=18 := by
    dsimp only [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Finset.card_union_of_disjoint dis,gc]
    have sub := Finset.card_le_card (Finset.subset_univ (G∪p))
    rw [Finset.card_union_of_disjoint dis,Finset.card_univ,gc] at sub
    omega
  have rem := Finset.sum_le_sum (s:=T) (fun f _ => Minimality.RawRows.face_cost D.normalizedCover rho f)
  change (∑ f∈T,scale D f)≤∑ _∈T,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A at rem
  rw [Finset.sum_const,nsmul_eq_mul] at rem
  have split := Finset.sum_sdiff (f:=scale D) (Finset.subset_univ (G∪p))
  change (∑ f∈T,scale D f)+(∑ f∈G∪p,scale D f)=∑ f,scale D f at split
  rw [Finset.sum_union dis] at split
  have gsum : (∑ f∈G,scale D f)=∑ i,scale D (F i) := Finset.sum_image (fun i _ j _ eq => inj eq)
  have lower := boundary_cost D cap hb e g off
  change _ ≤ (∑ i,W D.boundary i)-(∑ i,scale D (F i)) at lower
  have res : 24*Real.pi-12*(3517/1000)-2*(548/100)≤(∑ f∈p,scale D f)+(T.card:ℝ)*DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.A := by
    linarith only [split,total,gsum,lower,rem]
  simp only [scale,←Finset.sum_div] at res
  rcases degree with four|eight
  · have stars := DiskCovering.N26.Lower.Residual.Star.paired_four D.normalizedCover D.prepared.private_points hz rho four
    change (∑ f∈p,area f)/workingUpper^2≤4*(4301/2000) at stars
    rw [show T.card=10 by omega] at res
    simp only [Nat.cast_ofNat] at res
    linarith only [stars,res,DiskCovering.N26.Lower.Minimality.area_bounds.2,Real.pi_gt_d20]
  · have stars := DiskCovering.N26.Lower.Residual.Star.paired_eight D.normalizedCover D.prepared.private_points hz rho eight
    change (∑ f∈p,area f)/workingUpper^2≤8*(1+Real.sqrt 2) at stars
    have root : Real.sqrt 2≤1415/1000 := by
      by_contra! bad
      have hh := mul_self_lt_mul_self (by norm_num : (0:ℝ)≤1415/1000) bad
      nlinarith only [hh,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    rw [show T.card=2 by omega] at res
    simp only [Nat.cast_ofNat] at res
    linarith only [stars,res,DiskCovering.N26.Lower.Minimality.area_bounds.2,Real.pi_gt_d20,root]

open Classification.ActualCentral DiskCovering.Geometry.CentralPatch.CentralRootBlock

/-- Positions in the positive original nine-shell ordering with a genuine spoke. -/
def spokeIndices (m : Fin 512) : Finset Shell := Finset.univ.filter (fun i => m.val.testBit i.val)

variable {D}
variable (C : Frame D.center D.rho D.boundary) (nine : C.rim.size=9)

theorem actual_spokes (ten : (originalBlock C.root).card=10)
    (full : originalBlock C.root=interiorSites D.center) :
    (spokeIndices (neighborMask (actualFaces C nine))).image (fun i => C.rim.vertex (Fin.cast nine.symm i)) =
      neighbors D.center C.root.val := by
  ext v
  constructor
  · intro hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact mem_neighbors.mpr ((physical_spoke C nine ten i).mp (Finset.mem_filter.mp hi).2)
  · intro hv
    have adj := mem_neighbors.mp hv
    have inQ : v∈Finset.univ.image (label C nine) := by
      rw [label_range C nine ten,full]
      exact DiskCovering.Geometry.CentralPatch.CentralRootBlock.deep_neighbor_interior C.root.property C.rootDeep adj
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp inQ
    by_cases shell : k.val<9
    · let i : Shell := ⟨k.val,shell⟩
      have id : C.rim.vertex (Fin.cast nine.symm i)=v := by simpa only [label,dite_eq_left shell,i] using hk
      refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,id⟩
      exact (physical_spoke C nine ten i).mpr (id.symm ▸ adj)
    · have root : C.root.val=v := by simpa only [label,dite_eq_right shell] using hk
      exact (adj.1 root).elim

theorem actual_degree (ten : (originalBlock C.root).card=10)
    (full : originalBlock C.root=interiorSites D.center) :
    (spokeIndices (neighborMask (actualFaces C nine))).card = (neighbors D.center C.root.val).card := by
  rw [←actual_spokes C nine ten full]
  exact (Finset.card_image_of_injective _ (C.rim.vertex.injective.comp (finCongr nine.symm).injective)).symm

theorem actual_mask_excludes (cap : R≤workingUpper) (hm : D.m=26) (hb : D.B=16)
    (ten : (originalBlock C.root).card=10) (pure : (allOwnerFaces D.center).card≤2)
    (two : 2≤(earStarts D.boundary).card) :
    let h := (spokeIndices (neighborMask (actualFaces C nine))).card
    ¬(h=4 ∨ h=8) := by
  have count := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  change D.B+(interiorSites D.center).card=D.m at count
  have full : originalBlock C.root=interiorSites D.center :=
    Finset.eq_of_subset_of_card_le (originalBlock_subset C.root) (by omega)
  dsimp only
  rw [actual_degree C nine ten full]
  exact excludes D cap hm hb pure two (Finset.mem_sdiff.mpr ⟨C.root.property,C.rootDeep⟩)

end
end DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.TwoEars
