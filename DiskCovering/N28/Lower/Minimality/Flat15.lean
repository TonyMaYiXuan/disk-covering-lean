module

public import DiskCovering.N28.Lower.Minimality.Flat15.Energy
public import DiskCovering.N28.Lower.Minimality.Flat15.Source
public import DiskCovering.N28.Lower.Classification.OwnerWindow
public import DiskCovering.Energy.SupportCapacity.BoundaryArcResource
public import DiskCovering.Geometry.Radial.BoundaryFaceCount
meta import DiskCovering.N28.Lower.Minimality.Flat15.Energy
meta import DiskCovering.N28.Lower.Minimality.Flat15.Source
meta import DiskCovering.N28.Lower.Classification.OwnerWindow
meta import DiskCovering.Energy.SupportCapacity.BoundaryArcResource
meta import DiskCovering.Geometry.Radial.BoundaryFaceCount

@[expose] public section

/-! The unique side-(3,2,3,2,3,2) flat hexagon at N=27, B=15.
Abstract triangular-lattice coordinates generate the incidence labels only.
Their physical coordinates are the original Voronoi sites, faces and switches. -/
namespace DiskCovering.N28.Lower.Minimality.Flat15
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open scoped BigOperators
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.Energy.Simplex.SignedCircleCertificate

/-- All incidence conditions refer to original labels and actual Voronoi faces.
The lattice coordinates are absent from the metric comparison. -/
structure Placement {d : Fin 27 → Point} (C : BoundaryCycle d) where
  labels : Equiv.Perm (Fin 27)
  order : Fin 15 ≃ Fin C.count
  face : Fin 37 ≃ VoronoiFace d
  before : ∀ i, labels (rim i) = C.owner (order i)
  after : ∀ i, labels (rim (next i)) = C.owner (C.next (order i))
  incidence : ∀ f s, labels (corners f s) ∈ (face f).val

noncomputable section

variable {d : Fin 27 → Point} {C : BoundaryCycle d}

/-- An unscaled abstract developing chart needs only to put every original face
edge on a unit lattice edge. The actual face bijection follows by Euler count. -/
structure LatticeChart {d : Fin 27 → Point} (C : BoundaryCycle d) where
  labels : Equiv.Perm (Fin 27)
  order : Fin 15 ≃ Fin C.count
  before : ∀ i, labels (rim i) = C.owner (order i)
  next_order : ∀ i, order (next i) = C.next (order i)
  unit_edge : ∀ (f : VoronoiFace d) (i j : Fin 27),
    labels i ∈ f.val → labels j ∈ f.val → i ≠ j → Source.unitEdge i j

theorem LatticeChart.actual_face (A : LatticeChart C) (f : VoronoiFace d) :
    ∃ k : Fin 37, f.val=(Source.triangle k).map A.labels.toEmbedding := by
  classical
  obtain ⟨a,b,c,hab,hac,hbc,hf⟩ := Finset.card_eq_three.mp f.card
  have unit (i j : Fin 27) (hm : i ∈ f.val) (hn : j ∈ f.val) (hh : i≠j) :
      Source.unitEdge (A.labels.symm i) (A.labels.symm j) := by
    exact A.unit_edge f _ _ (by simpa using hm) (by simpa using hn)
      (fun eq => hh (A.labels.symm.injective eq))
  have ma : a ∈ f.val := by simp [hf]
  have mb : b ∈ f.val := by simp [hf]
  have mc : c ∈ f.val := by simp [hf]
  obtain ⟨k,hk⟩ := Source.unit_faces _ _ _ (unit a b ma mb hab)
    (unit a c ma mc hac) (unit b c mb mc hbc)
  exact ⟨k,by rw [hk,hf]; simp⟩

def LatticeChart.placement (A : LatticeChart C) (hn : NormalizedCover d upperRadius) : Placement C := by
  classical
  choose name hname using A.actual_face
  have hinj : Function.Injective name := by
    intro f g h
    apply Subtype.ext
    rw [hname f,hname g,h]
  have hcount : C.count=15 := by simpa using (Fintype.card_congr A.order).symm
  have hc := Geometry.Radial.BoundaryFaceOrientation.face_count C hn (by norm_num [upperRadius,upperRadiusQ])
  have hsize : Fintype.card (VoronoiFace d) = Fintype.card (Fin 37) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    omega
  let E := Equiv.ofBijective name ((Fintype.bijective_iff_injective_and_card name).2 ⟨hinj,hsize⟩)
  refine ⟨A.labels,A.order,E.symm,A.before,fun i => (A.before (next i)).trans (congrArg C.owner (A.next_order i)),?_⟩
  intro k s
  have he : name (E.symm k)=k := E.apply_symm_apply k
  rw [hname (E.symm k),he]
  exact Finset.mem_map.mpr ⟨corners k s,Source.corner_mem k s,rfl⟩

def Placement.point (P : Placement C) (v : Fin 79) : Point :=
  if ha : v.val < 15 then C.switch (P.order ⟨v.val,ha⟩)
  else if hc : v.val < 42 then d (P.labels ⟨v.val-15,by omega⟩)
  else (P.face ⟨v.val-42,by omega⟩).witness

@[simp] theorem Placement.anchor_at (P : Placement C) (i : Fin 15) : P.point (anchor i)=C.switch (P.order i) := by
  simp [Placement.point,anchor,i.isLt]

@[simp] theorem Placement.center_at (P : Placement C) (i : Fin 27) : P.point (center i)=d (P.labels i) := by
  have hh : 15+i.val < 42 := by omega
  simp [Placement.point,center,hh]

@[simp] theorem Placement.witness_at (P : Placement C) (f : Fin 37) : P.point (witness f)=(P.face f).witness := by
  have h₁ : ¬42+f.val < 15 := by omega
  have h₂ : ¬42+f.val < 42 := by omega
  simp [Placement.point,witness,h₁,h₂]

theorem Placement.rods (P : Placement C) (hn : NormalizedCover d upperRadius) (e : Fin 141) :
    sqDist (P.point (edge e).1) (P.point (edge e).2) ≤ upperRadius^2 := by
  by_cases h : e.val < 30
  · let i := Fin.ofNat 15 (e.val/2)
    have hh := C.switch_cells (P.order i)
    by_cases he : e.val%2=0
    · simpa [edge,h,he,P.before,i] using cell_distance_le hn.covering hh.1
    · simpa [edge,h,he,P.after,i] using cell_distance_le hn.covering hh.2
  · let f := Fin.ofNat 37 ((e.val-30)/3)
    let s := Fin.ofNat 3 ((e.val-30)%3)
    have hh := (P.face f).witness_mem hn.no_three_collinear _ (P.incidence f s)
    simpa [edge,h,f,s] using cell_distance_le hn.covering hh

private theorem point_add {a b : ℝ} (he : boundaryPoint a=boundaryPoint b) (t : ℝ) :
    boundaryPoint (a+t)=boundaryPoint (b+t) := by
  have hc := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  change Real.cos (2*Real.pi*a)=Real.cos (2*Real.pi*b) at hc
  change Real.sin (2*Real.pi*a)=Real.sin (2*Real.pi*b) at hs
  simp only [boundaryPoint,mul_add,Real.cos_add,Real.sin_add,hc,hs]

private theorem prefix_next (g : Fin 15 → ℝ) (i : Fin 14) :
    (∑ j ∈ prefixSet i.succ,g j) = (∑ j ∈ prefixSet i.castSucc,g j)+g i.castSucc := by
  have he : prefixSet i.succ=insert i.castSucc (prefixSet i.castSucc) := by
    ext j
    simp only [prefixSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Fin.val_succ,Fin.val_castSucc,Fin.ext_iff]
    omega
  have hn : i.castSucc ∉ prefixSet i.castSucc := by simp [prefixSet]
  rw [he,Finset.sum_insert hn,add_comm]

private theorem physical_cap : Real.arcsin upperRadius / Real.pi ≤ (gapCap : ℝ) := by
  have hs : Exact.Interval.RationalTrig50.checkSmallSinPi gapCap
      ⟨22572499143/10^11,22572499144/10^11⟩ = true := by native_decide
  have h := Classification.OwnerWindow.asin_lt_phase (x := upperRadius)
    (by norm_num [upperRadius,upperRadiusQ]) (by norm_num [gapCap]) hs
    (by norm_num [upperRadius,upperRadiusQ])
  exact (div_le_iff₀ Real.pi_pos).mpr (by linarith)

theorem Placement.ordered (P : Placement C) (hn : NormalizedCover d upperRadius) :
    ∃ g u : Fin 15 → ℝ, ∃ phase : ℝ, CappedTurns circle g u ∧
      ∀ i, P.point (anchor i)=boundaryPoint (phase+u i) := by
  let g (i : Fin 15) := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) (C.next (P.order i))
  let u (i : Fin 15) := ∑ j ∈ prefixSet i,g j
  let phase := C.turns (P.order 0).succ
  have hsucc (i : Fin 15) : P.order (next i)=C.next (P.order i) :=
    C.owner_injective ((P.before (next i)).symm.trans (P.after i))
  have hs : ∑ i, g i=1 := by
    have he (i : Fin 15) : g i=(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) ((P.order.trans (finRotate C.count)) i) := by
      dsimp only [g,Equiv.trans_apply]
      congr 1
      exact Fin.ext (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val (P.order i)).symm
    simp_rw [he]
    exact ((P.order.trans (finRotate C.count)).sum_comp (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C)).trans (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_sum C)
  have hu (i : Fin 15) : boundaryPoint (phase+u i)=C.switch (P.order i) := by
    induction i using Fin.induction with
    | zero =>
      have hz : u 0=0 := by simp [u,prefixSet]
      rw [hz,add_zero]; rfl
    | succ i ih =>
      have hnext : next i.castSucc=i.succ := finRotate_of_lt i.isLt
      let j := P.order i.castSucc
      have hh : boundaryPoint (phase+u i.castSucc)=boundaryPoint (C.turns (C.next j).castSucc) :=
        ih.trans (C.switch_eq_next_start j)
      have step := point_add hh (g i.castSucc)
      have hk : C.turns (C.next j).castSucc+g i.castSucc=C.turns (C.next j).succ := by
        change _+(C.turns (C.next j).succ-C.turns (C.next j).castSucc)=_
        ring
      rw [hk] at step
      change boundaryPoint (phase+∑ j ∈ prefixSet i.succ,g j)=_
      rw [prefix_next,← add_assoc,← hnext,hsucc]
      exact step
  refine ⟨g,u,phase,⟨fun i => ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_pos C) _).le,?_,hs,fun _ => rfl⟩,fun i => ?_⟩
  swap
  · simpa only [Placement.anchor_at] using (hu i).symm
  intro i
  exact ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) hn (by norm_num [upperRadius,upperRadiusQ]) hn.covering _).2.trans physical_cap

theorem exclude_placement (hn : NormalizedCover d upperRadius) (P : Placement C) : False := by
  obtain ⟨g,u,phase,hgu,hpoint⟩ := P.ordered hn
  exact exclude_from_rods P.point g u phase hgu hpoint (P.rods hn)

theorem exclude_chart (hn : NormalizedCover d upperRadius) (A : LatticeChart C) : False :=
  exclude_placement hn (A.placement hn)

end
end DiskCovering.N28.Lower.Minimality.Flat15
