module

public import DiskCovering.N29.Lower.B15.K9
public import DiskCovering.N29.Lower.Classification.OriginalBlockStokes
public import DiskCovering.N29.Lower.B15.K10.Roles

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenTurns
open DiskCovering.N29.Lower.Classification (Autonomous DiagramLabels Orientation Rim positiveOwners)
open Geometry.Basic (length sqNorm)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary Geometry.Rod.TwoLayerBoundaryCount
open Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement DiskCovering.N29.Lower.Classification.ShellCone DiskCovering.N29.Lower.Classification.EightShellCone Geometry.Rod.FiniteDirectedCycles Geometry.FiniteComplex.FiniteDirectedCycles Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord Set
open scoped BigOperators Classical
noncomputable section

/-- In a 15-owner chart, at least ten different actual edges travel forward.
A repeated carrier can pay once at its cone width even when the polygon is
not star-shaped. The stored tree charges only positive edges. -/
theorem sample_ten {n : ℕ} [NeZero n] {e : Fin n→Point} {ρ : ℝ}
    (h : NormalizedCover e ρ) (C : BoundaryCycle e) (root : InteriorVertex e)
    (hd : deepSites e⊆originalBlock root) (P : Data e (originalBlock root))
    (small : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*ρ≤1) (owners : (unitBoundaryCells e).card≤15) :
    10≤(Finset.univ.filter (fun i => 0<delta P i)).card := by
  classical
  let O := ↥(unitBoundaryCells e)
  let S := supportOwner P
  let T := Finset.univ.filter (fun i => 0<delta P i)
  let t := fun o : O => scaled e o.val
  let m := fun o : O => (T.filter fun i => S i=o).card
  let u := fun i => max (delta P i) 0/2
  change 10≤T.card
  by_contra! few
  have H := DiskCovering.N29.Lower.B15.Classification.FifteenPositiveCaps.sample_credit h C root hd P small
  have cap (o : O) : (∑ i∈Finset.univ.filter (fun i => S i=o),u i) ≤ (m o:ℝ)*DiskCovering.N29.Lower.Classification.ShellPrice.h (t o) := by
    have sub : T.filter (fun i => S i=o) ⊆ Finset.univ.filter (fun i => S i=o) := by
      intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    calc
      _ = ∑ i∈T.filter (fun i => S i=o),u i := (Finset.sum_subset sub (by
        intro i hi outside
        have nonpos : delta P i≤0 := by
          by_contra! pos
          exact outside (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩,(Finset.mem_filter.mp hi).2⟩)
        simp [u,max_eq_right nonpos])).symm
      _ ≤ ∑ _i∈T.filter (fun i => S i=o),DiskCovering.N29.Lower.Classification.ShellPrice.h (t o) := by
        apply Finset.sum_le_sum
        intro i hi
        have SI := congrArg Subtype.val (Finset.mem_filter.mp hi).2
        change P.support i=o.val at SI
        have ang := H.1 i
        rw [SI] at ang
        exact le_trans (div_le_div_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (by norm_num : (0:ℝ)≤2)) ang
      _ = _ := by simp [m,nsmul_eq_mul]
  have total : Real.pi≤∑ o : O,min ((m o:ℝ)*DiskCovering.N29.Lower.Classification.ShellPrice.h (t o)) (DiskCovering.N29.Lower.Classification.ShellPrice.k (t o)) :=
    H.2.trans (Finset.sum_le_sum fun o _ => min_le_min (cap o) le_rfl)
  have mass : (∑ o : O,(m o:ℝ))=(T.card:ℝ) := by
    calc
      _ = ∑ o : O,∑ i ∈ T,if S i=o then (1:ℝ) else 0 := by
        simp only [m, Finset.sum_boole]
      _ = ∑ i ∈ T,∑ o : O,if S i=o then (1:ℝ) else 0 := Finset.sum_comm
      _ = ∑ _i ∈ T,(1:ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single_of_mem (S i) (Finset.mem_univ _)]
        · exact ite_eq_left rfl
        · intro o _ ne
          exact ite_eq_right ne.symm
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  have each (o : O) : min ((m o:ℝ)*DiskCovering.N29.Lower.Classification.ShellPrice.h (t o)) (DiskCovering.N29.Lower.Classification.ShellPrice.k (t o))+DiskCovering.N29.Lower.Classification.ShellPrice.beta (t o) ≤
      (m o:ℝ)*(321/1000)+DiskCovering.N29.Lower.Classification.ShellPrice.angleCap := by
    have bound : m o≤9 := (Finset.card_le_card (Finset.filter_subset _ T)).trans (by omega)
    have hs := scaled_mem h small o
    have hh := (DiskCovering.N29.Lower.Classification.ShellPrice.tree15.sound 9 (by norm_num : (0:ℚ)≤1) _ bound
      (by push_cast; exact hs) DiskCovering.N29.Lower.Classification.ShellPrice.checked15).2
    push_cast at hh
    simpa using hh
  have sum := Finset.sum_le_sum (fun o (_ : o∈Finset.univ) => each o)
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,mass,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at sum
  rw [show Fintype.card O=(unitBoundaryCells e).card from Fintype.card_coe _] at sum
  have circle : Real.pi≤∑ o : O,DiskCovering.N29.Lower.Classification.ShellPrice.beta (t o) := circle_budget h small
  have bo : ((unitBoundaryCells e).card:ℝ)≤15 := by exact_mod_cast owners
  have bs : (T.card:ℝ)≤9 := by exact_mod_cast (show T.card≤9 by omega)
  norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.angleCap] at sum
  linarith only [sum,total,circle,bo,bs,Real.pi_gt_d2]

/-- The floor away from zero makes the cone bound continuous on all test
families. It is inactive on every actual owner in the physical radius window. -/
def cone {n : ℕ} (d : Fin n→Point) (j : Fin n) :=
  Real.arcsin (2/max (scaled d j) 1)
def credit {n b : ℕ} (O : Finset (Fin n)) (d : Fin n→Point) (o : Fin b→Fin n) (a : Lifts b) :=
  ∑ j : ↥O,min (∑ i∈Finset.univ.filter (fun i => o i=j.val),max (a i).val 0/2) (cone d j.val)

def Forward {b : ℕ} (a : Lifts b) : Prop :=
  ∃ T : Finset (Fin b),T.card=10 ∧ ∀ i∈T,0≤(a i).val

private theorem forward_closed {X : Type*} [TopologicalSpace X] {b : ℕ} (w : X→Lifts b)
    (hw : Continuous w) : IsClosed {x | Forward (w x)} := by
  let A := {T : Finset (Fin b) // T.card=10}
  have eq : {x | Forward (w x)}=⋃ T : A, {x | ∀ i∈T.val,0≤(w x i).val} := by
    ext x; constructor
    · rintro ⟨T,c,h⟩; exact mem_iUnion.mpr ⟨⟨T,c⟩,h⟩
    · rintro h; obtain ⟨T,hT⟩ := mem_iUnion.mp h; exact ⟨T.val,T.property,hT⟩
  rw [eq]
  apply isClosed_iUnion_of_finite
  intro T
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_subtype_val.comp ((continuous_apply i).comp hw))

theorem original_credit_disk {n b : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (hu : r≤(Root.cap:ℝ)) (attach : n<(positiveOwners d).card+Q.card+4)
    (size : (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) K.1).card=b) :
    ∃ (v o : Fin b→Fin n) (a : Lifts b),
      NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) K.1) (positiveOwners d) K.1 v o ∧
      NineGeometry d v a ∧ FaceArea d r Q.card v ∧ (∀ T : Orientation K,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) ∧ ((positiveOwners d).card=15 → b=10 → K10.Classification.FifteenTen.Roles o) ∧ ((positiveOwners d).card≤15 → Forward a) ∧ Real.pi≤credit (positiveOwners d) d o a := by
  let O := positiveOwners d
  let Good := fun m (w : Fin n→Point) (v o : Fin m→Fin n) =>
    ∃ α : Lifts m,NineGeometry w v α ∧ (O.card≤15 → Forward α) ∧ Real.pi≤credit O w o α
  have closed (v o : Fin b→Fin n) : IsClosed {p : (Fin n→Point) × ℝ | Good b p.1 v o} := by
    let E := ((Fin n→Point)×ℝ)×Lifts b
    let Y := {z : E | NineGeometry z.1.1 v z.2 ∧ (O.card≤15 → Forward z.2) ∧ Real.pi≤credit O z.1.1 o z.2}
    have hc (i : Fin n) : Continuous (fun z : E => cone z.1.1 i) := by
      apply Real.continuous_arcsin.comp
      apply continuous_const.div
      · fun_prop [scaled,length,sqNorm]
      · intro z; exact (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'
    have cost : Continuous (fun z : E => credit O z.1.1 o z.2) := by
      unfold credit
      apply continuous_finsetSum _
      intro j _
      apply Continuous.min _ (hc j.val)
      apply continuous_finsetSum _
      intro i _
      have angle : Continuous (fun z : E => (z.2 i).val) :=
        continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
      exact (angle.max continuous_const).div_const 2
    have fw : IsClosed {z : E | O.card≤15 → Forward z.2} := by
      by_cases ok : O.card≤15
      · let lifts : E → Lifts b := Prod.snd
        have lift_continuous : Continuous lifts := continuous_snd
        simpa only [ok,true_implies,lifts] using forward_closed lifts lift_continuous
      · simp [ok]
    have yc : IsClosed Y := (Eighteen.Chord.geometry_closed v).inter
      (fw.inter (isClosed_le continuous_const cost))
    have eq : {p : (Fin n→Point) × ℝ | Good b p.1 v o}=Prod.fst '' Y := by
      ext p; constructor
      · rintro ⟨a,h⟩; exact ⟨(p,a),h,rfl⟩
      · rintro ⟨⟨w,a⟩,h,rfl⟩; exact ⟨a,h⟩
    rw [eq]; exact isClosedMap_fst_of_compactSpace _ yc
  have get := original_cycle_with_geometry A hu attach size (fun m o => (positiveOwners d).card=15 → m=10 → K10.Classification.FifteenTen.Roles o)
    (fun m w _ v o => (∀ T : Orientation K,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q w v) ∧ Good m w v o) (by
      intro v o
      have hc : IsClosed {s : (Fin n→Point)×ℝ | ∀ T : Orientation K,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q s.1 v} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter (fun T => DiskCovering.N29.Lower.Classification.BlockStokes.closed T Q v)
      exact hc.inter (closed v o)) (by
      intro ε e C root P ha small hF hQ hd hs
      refine ⟨fun bo ten => K10.Classification.FifteenTen.sample ha.normalized C root P hd small (by rwa [ha.boundary_labels]) ten,fun T => hQ ▸ DiskCovering.N29.Lower.Classification.BlockStokes.sample ha.normalized root P T hF,?_⟩
      let : NeZero n := ⟨by have := root.val.isLt; omega⟩
      let α : Lifts P.size := fun i => ⟨delta P i,abs_le.mp
        ((Geometry.Basic.SignedAngle.abs_value _ _).le.trans (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).2)⟩
      have wind := Geometry.UnitDiskVoronoi.VoronoiPatchWinding.central_boundary_turn_one ha.normalized (by
        norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small; linarith) C (originalBlock_subset root) P
        (fun f hf i hi => DiskCovering.N29.Lower.Classification.ShellCone.exterior_far ha.normalized (by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small; linarith) root hd hf hi)
      simp only [Geometry.Basic.SignedAngle.turn,←Finset.sum_div] at wind
      have geom : NineGeometry e P.vertex α := ⟨by simpa only [α,delta,one_mul] using
        (div_eq_iff (show 2*Real.pi≠0 by positivity)).mp wind,
        fun _ => Geometry.Basic.SignedAngle.cross_value _ _,fun _ => Geometry.Basic.SignedAngle.gram_value _ _⟩
      refine ⟨α,geom,?_,?_⟩
      · intro owners
        have ten := sample_ten ha.normalized C root hd P small (by rwa [ha.boundary_labels])
        obtain ⟨T,sub,ct⟩ := Finset.exists_subset_card_eq ten
        exact ⟨T,ct,fun i hi => (Finset.mem_filter.mp (sub hi)).2.le⟩
      · have actual := (DiskCovering.N29.Lower.B15.Classification.FifteenPositiveCaps.sample_credit ha.normalized C root hd P small).2
        let charge (j : Fin n) :=
          min (∑ i∈Finset.univ.filter (fun i => P.support i=j),max (α i).val 0/2) (cone e j)
        change Real.pi≤∑ j : ↥(positiveOwners d),charge j.val
        rw [Finset.sum_coe_sort, ←ha.boundary_labels, ←Finset.sum_coe_sort]
        apply actual.trans_eq
        apply Finset.sum_congr rfl
        intro j _
        have eq (i : Fin P.size) : supportOwner P i=j ↔ P.support i=j.val := Subtype.ext_iff
        have rad := (scaled_mem ha.normalized small j).1
        have wall : 1≤scaled e j.val := by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at rad; linarith
        simp only [charge,eq,α,cone,max_eq_left wall,DiskCovering.N29.Lower.Classification.ShellPrice.k])
  obtain ⟨v,o,_,L,_,area,roles,disk,a,G,f,c⟩ := get
  exact ⟨v,o,a,L,G,area,disk,roles,f,c⟩

theorem original_credit {n b : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (hu : r≤(Root.cap:ℝ)) (attach : n<(positiveOwners d).card+Q.card+4)
    (size : (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) K.1).card=b) :
    ∃ (v o : Fin b→Fin n) (a : Lifts b),
      NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) K.1) (positiveOwners d) K.1 v o ∧
      NineGeometry d v a ∧ FaceArea d r Q.card v ∧ ((positiveOwners d).card≤15 → Forward a) ∧ Real.pi≤credit (positiveOwners d) d o a := by
  obtain ⟨v,o,a,L,G,F,_,_,f,c⟩ := original_credit_disk A hu attach size
  exact ⟨v,o,a,L,G,F,f,c⟩


theorem original {n b : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (hu : r≤(Root.cap:ℝ)) (attach : n<(positiveOwners d).card+Q.card+4)
    (owners : (positiveOwners d).card≤15) (size : (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) K.1).card=b) :
    ∃ (v o : Fin b→Fin n) (a : Lifts b),
      NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) K.1) (positiveOwners d) K.1 v o ∧
      NineGeometry d v a ∧ FaceArea d r Q.card v ∧ Forward a ∧ Real.pi≤credit (positiveOwners d) d o a := by
  obtain ⟨v,o,a,L,G,F,forward,cover⟩ := original_credit A hu attach size
  exact ⟨v,o,a,L,G,F,forward owners,cover⟩

end
end DiskCovering.N29.Lower.B15.Classification.FifteenTurns
