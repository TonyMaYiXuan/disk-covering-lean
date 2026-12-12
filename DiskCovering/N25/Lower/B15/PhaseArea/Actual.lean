module

public import DiskCovering.N25.Lower.B15.PhaseArea.Circle
public import DiskCovering.N25.Lower.B15.K9.Exterior.Actual
public import DiskCovering.N25.Lower.Classification.B14AnnularRealization

@[expose] public section

/-! Realization of all priced rows in the single reflected or rotated
original disk. Core faces and outside rods use the same 25 site labels. -/
namespace DiskCovering.N25.Lower.B15.PhaseArea
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open DiskCovering.N25.Lower.Classification Classification.B14OrientedForm DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi K9.Exterior.NineExterior
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} {C : Prepared25 ρ} {w : Word}

private theorem aligned (T : SparseOriginal C w) :
    ∃ m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15,∀ i u : I,u=i ∨ u=nextOuter i →
      T.site (out u)=C.boundary.owner (originalIndex C T.count m i) ∨
      T.site (out u)=C.boundary.owner (C.boundary.next (originalIndex C T.count m i)) := by
  obtain ⟨a,ha⟩ := T.order
  let m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15 := ⟨⟨(a.index 0 + (if a.reversed then 14 else 0)) % 15, by omega⟩, a.reversed⟩
  refine ⟨m,?_⟩
  intro i u hu
  have h : a.index u.val = m.index i.val ∨ a.index u.val = (m.index i.val + 1) % 15 := by
    have := a.shift.isLt
    have := i.isLt
    rcases hu with rfl | rfl <;> cases hr : a.reversed <;>
      simp [m,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,nextOuter,hr] <;> omega
  rw [←T.owner]
  rcases h with h|h
  · left
    apply congrArg C.boundary.owner
    exact Fin.ext ((ha u).trans h)
  · right
    apply congrArg C.boundary.owner
    apply Fin.ext
    change (T.ownerIndex u).val=(m.index i.val+1)%C.boundary.count
    have hc : C.boundary.count = 15 := T.count
    convert (ha u).trans h using 2

theorem trueDeep (T : SparseOriginal C w) (K : CoreLabels T) :
    T.site (inner 9)=C.originSite.val := by
  have inj : Function.Injective K.index := by
    intro i j eqn
    have a : T.site (inner i)=T.site (inner j) := by rw [K.binding,K.binding,eqn]
    have same := congrArg Fin.val (T.site.injective a)
    apply Fin.ext
    change 15+i.val=15+j.val at same
    omega
  obtain ⟨j,hj⟩ := (Finite.surjective_of_injective inj) (9:Fin 10)
  have center : T.site (inner j)=C.originSite.val := by rw [K.binding,hj,K9.Core.NineCore.Actual.label_hub]
  by_cases h : j.val<9
  · let i : Fin 9 := ⟨j.val,h⟩
    let f := T.boundary.outsideFace (T.edge i)
    let o := fanEnd w i
    have js : inner j=shell i := rfl
    have actual : VoronoiAdjacent C.center (T.site (shell i)) (T.site (out o)) := by
      refine ⟨?_,f.witness,?_,?_⟩
      · intro eqn
        have hh := congrArg Fin.val (T.site.injective eqn)
        have := o.isLt
        change 15+i.val=o.val at hh
        omega
      · apply f.witness_mem C.general_position.no_three
        rw [T.original]; simp
      · apply f.witness_mem C.general_position.no_three
        rw [T.original]; simp [o]
    rw [←js,center,←T.owner] at actual
    have interior := DiskCovering.Geometry.CentralPatch.CentralRootBlock.deep_neighbor_interior C.originSite.property
      (Finset.mem_sdiff.mp C.originSite_deep).2 actual
    exact ((DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp interior) (C.boundary.owner_boundary _)).elim
  · have eqn : j=9 := Fin.ext (by have := j.isLt; change j.val=9; omega)
    simpa only [eqn] using center

/-- On the canonical boundary phase, the centered sum of the actual fifteen
gaps is one irrespective of the initial switch or original orientation. -/
theorem gaps (u : I→ℝ) :
    ∑ i,DoubleFan.PhaseGram.trueGap u i=1 := by
  simp [Fin.sum_univ_succ,DoubleFan.PhaseGram.trueGap]
  ring

theorem move (u : I→ℝ) (i : I) : boundaryPoint (u (i+1))=
    rotatePoint (DoubleFan.PhaseGram.trueGap u i) (boundaryPoint (u i)) := by
  rw [rotatePoint_boundaryPoint]
  by_cases h : i=14
  · simp only [DoubleFan.PhaseGram.trueGap,ite_eq_left h]
    rw [show u i+(u (i+1)-u i+1)=u (i+1)+1 by ring,boundaryPoint_period_one]
  · simp only [DoubleFan.PhaseGram.trueGap,ite_eq_right h,add_zero]
    congr 1
    ring

theorem original_of_available (T : SparseOriginal C w) (K : CoreLabels T)
    (arcs : Fin 7→DiskCovering.Geometry.Circle.RationalArcSupport.Certificate) (cert : ∀ k,ArcValid k (arcs k)=true)
    (e : Entry) (good : accepted arcs e=true) (words : e.shape.layout=w)
    (available : ∀ f∈e.faces,T.Available f.t.kind) : False := by
  obtain ⟨m,own⟩ := aligned T
  let t := (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary)
  let map := fun q : Point => m.frame t ((DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint C.boundary) q)
  let theta := fun i : I=>m.turn t i.val
  let g := DoubleFan.PhaseGram.trueGap theta
  let z : V→Point := Fin.addCases (m:=15) (n:=25) (motive:=fun _=>Point)
    (fun i : I=>boundaryPoint (theta i))
    (fun v : Fin 25=>map (C.center (T.site v)))
  have za (i : I) : z (Z i)=boundaryPoint (theta i) := by simp [z,Z]
  have zc (v : Fin 25) : z (S v)=map (C.center (T.site v)) := by simp [z,S]
  have iso (p q : Point) : sqDist (map p) (map q)=sqDist p q := by
    dsimp only [map]
    rw [m.frame_sqDist,(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_sqDist C.boundary)]
  have bound : ρ^2≤(U:ℝ)^2 := Classification.B14AnnularForm.radiusCap C
  have switch (i : I) : map (C.boundary.switch (originalIndex C T.count m i))=z (Z i) := by
    rw [za]
    dsimp only [map,originalIndex,theta]
    rw [(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_switch C.boundary)]
    exact m.frame_point t i.val
  have unit (i : I) : sqNorm (z (Z i))=1 := by rw [za]; exact boundaryPoint_sqNorm _
  have scatter (i : I) : z (Z (i+1))=rotatePoint (g i) (z (Z i)) := by
    simp only [za]; exact move theta i
  have spacing (i : I) : 0≤g i ∧ g i≤(A:ℝ) := original_gaps C T.count m i
  have period : ∑ i,g i=1 := gaps theta
  have arc (k : Fin 7) (i : I) := arc_support unit scatter spacing period k (arcs k) (cert k) i
  have winding := floor_true unit scatter spacing period
  have gc := Bool.and_eq_true_iff.mp good
  have gf := Bool.and_eq_true_iff.mp gc.1
  have gg := Bool.and_eq_true_iff.mp gf.1
  have seam (j : Fin 9) : fanEnd w (prevShell j)=fanStart w j := by
    have s := List.all_eq_true.mp gg.1 j (List.mem_finRange j)
    simpa only [words] using (of_decide_eq_true s)
  have gp := budget_sound objective (items arcs e) (3567/1000) gc.2 z (by
    intro item hi
    rcases List.mem_append.mp hi with hi|hi
    · rcases List.mem_append.mp hi with hi|hi
      · rcases List.mem_append.mp hi with hi|hi
        · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
          let a := originalIndex C T.count m i
          have cell (j : I) (hj : j=i ∨ j=nextOuter i) :
              VoronoiCell C.center (T.site (out j)) (C.boundary.switch a) := by
            rcases own i j hj with h|h <;> rw [h]
            · exact (C.boundary.switch_cells a).1
            · exact (C.boundary.switch_cells a).2
          have h1 := cell i (Or.inl rfl)
          have h2 := cell (nextOuter i) (Or.inr rfl)
          have equal := le_antisymm (h1.2 _ ) (h2.2 _)
          have r := (cell_distance_le C.cover h1).trans bound
          have nonneg := of_decide_eq_true (List.all_eq_true.mp gg.2 i (List.mem_finRange i))
          change 0≤rate (e.first.getD i.val 0)+rate (e.last.getD i.val 0) at nonneg
          have positive : (0:ℝ)≤(rate (e.first.getD i.val 0):ℝ)+(rate (e.last.getD i.val 0):ℝ) := by exact_mod_cast nonneg
          have paid := mul_le_mul_of_nonneg_left r positive
          simp only [Classification.B14OrientedForm.Item.Realized,swItem,Bool.false_eq_true,ite_false,eval,Classification.B14OrientedForm.Atom.eval,
            zc,←switch,iso,Rat.cast_mul,Rat.cast_add,Rat.cast_pow]
          dsimp only [a] at equal paid
          rw [←equal]
          linarith only [paid]
        · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
          simpa [Classification.B14OrientedForm.Item.Realized,unitItem,eval,Classification.B14OrientedForm.Atom.eval] using unit i
      · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hi
        have fOK := Bool.and_eq_true_iff.mp (List.all_eq_true.mp gf.2 f hf)
        have common := T.realizes seam f.t.kind (available f hf)
        obtain ⟨q,hq⟩ := common
        have fh := of_decide_eq_true fOK.2
        rw [words] at fh
        have mem (v : Fin 25) (inFace : v∈members w f.t.kind) :
            VoronoiCell C.center (T.site v) q := hq _ (Finset.mem_image.mpr ⟨v,inFace,rfl⟩)
        have a := mem _ fh.1
        have b := mem _ fh.2.1
        have c := mem _ fh.2.2
        apply f.priced fOK.1 z (map q)
        · simp only [zc,iso]; exact le_antisymm (a.2 _) (b.2 _)
        · simp only [zc,iso]; exact le_antisymm (a.2 _) (c.2 _)
        · simp only [zc,iso]; exact (cell_distance_le C.cover a).trans bound
    · rcases List.mem_append.mp hi with hi|hi
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
        change eval z (pcross (arcs p.1) _ _)≤((-(arcs p.1).offset:ℚ):ℝ)
        rw [pcross_eval,Rat.cast_neg]
        linarith only [arc p.1 p.2.1]
      · obtain rfl := List.mem_singleton.mp hi
        simp only [Classification.B14OrientedForm.Item.Realized,originItem,Bool.false_eq_true,ite_false,eval,Classification.B14OrientedForm.Atom.eval,
          Rat.cast_one,one_mul,add_zero]
        rw [zc,trueDeep T K]
        dsimp only [map]
        rw [m.frame_norm]
        simp only [DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint,sqNorm_rotatePoint,
          Rat.cast_pow]
        have rod := (cell_distance_le C.cover C.originSite_cell).trans bound
        simpa [sqNorm,sqDist] using rod)
  rw [objective_eval] at gp
  norm_num at gp
  linarith only [gp,winding]

theorem original (T : SparseOriginal C w) (K : CoreLabels T)
    (arcs : Fin 7→DiskCovering.Geometry.Circle.RationalArcSupport.Certificate) (cert : ∀ k,ArcValid k (arcs k)=true)
    (e : Entry) (good : accepted arcs e=true) (hits : e.shape.accepts w K.faces=true) : False := by
  have hh := Bool.and_eq_true_iff.mp hits
  have words : e.shape.layout=w := funext (fun i => of_decide_eq_true
    (List.all_eq_true.mp hh.1 i (List.mem_finRange i)))
  apply original_of_available T K arcs cert e good words
  intro f hf
  apply K.available
  exact List.all_eq_true.mp hh.2 f.t (List.mem_map_of_mem hf)

end
end DiskCovering.N25.Lower.B15.PhaseArea
