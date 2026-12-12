module

public import DiskCovering.N29.Lower.Classification.ShellCount
public import DiskCovering.N29.Lower.Classification.OwnerArea
public import DiskCovering.N29.Lower.Classification.PhysicalDiagram
meta import DiskCovering.N29.Lower.Classification.ShellCount
meta import DiskCovering.N29.Lower.Classification.OwnerArea

@[expose] public section

/-! Two original shell edges paid for by the same owner would leave only six
single-face cones.  Their total angular width is strictly less than a turn. -/
namespace DiskCovering.N29.Lower.Classification.EightShellCone
open DiskCovering.Geometry.Basic (cross dot length length_vsub_swap length_vsub_triangle sqNorm vsmul)
open DiskCovering.Geometry.Radial (sqDist_swap sqDist_vsmul)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler Set
open scoped Classical BigOperators
noncomputable section

theorem cone_bounds {t : ℝ} (ht : (DiskCovering.N29.Lower.Classification.ShellPrice.q : ℝ)-1 ≤ t) :
    DiskCovering.N29.Lower.Classification.ShellPrice.h t ≤ 41/100 ∧ DiskCovering.N29.Lower.Classification.ShellPrice.k t ≤ 61/100 := by
  norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at ht
  have H := (Exact.Interval.RationalTrig.sinRadianBounds_sound (41/100) (100/251) 2 (by native_decide)).1
  have K := (Exact.Interval.RationalTrig.sinRadianBounds_sound (61/100) (200/351) 2 (by native_decide)).1
  norm_num at H K
  have a : 1/(t-1) ≤ 100/251 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have b : 2/t ≤ 200/351 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  constructor
  · apply (Real.arcsin_le_iff_le_sin (show 1/(t-1) ∈ Set.Icc (-1:ℝ) 1 by
      constructor <;> linarith [show (0:ℝ)<1/(t-1) by exact div_pos zero_lt_one (by linarith)])
      (show (41/100:ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
        constructor <;> linarith [Real.pi_gt_three])).mpr
    exact a.trans H
  · apply (Real.arcsin_le_iff_le_sin (show 2/t ∈ Set.Icc (-1:ℝ) 1 by
      constructor <;> linarith [show (0:ℝ)<2/t by exact div_pos (by norm_num) (by linarith)])
      (show (61/100:ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
        constructor <;> linarith [Real.pi_gt_three])).mpr
    exact b.trans K

theorem support_injective {n : ℕ} {e : Fin n → Point} {ρ : ℝ} (h : NormalizedCover e ρ)
    (C : BoundaryCycle e) (root : InteriorVertex e) (hd : deepSites e ⊆ originalBlock root)
    (P : Data e (originalBlock root)) (small : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*ρ ≤ 1) (h8 : P.size=8) :
    Function.Injective P.support := by
  classical
  intro i j hij
  by_contra hne
  let O := ↥(unitBoundaryCells e)
  let S := DiskCovering.N29.Lower.Classification.ShellCone.supportOwner P
  let a : O := S i
  have hia : S i=a := rfl
  have hja : S j=a := Subtype.ext hij.symm
  have many : 2 ≤ DiskCovering.N29.Lower.Classification.ShellCone.mult P a := by
    have sub : ({i,j}:Finset (Fin P.size)) ⊆
        Finset.univ.filter (fun k => DiskCovering.N29.Lower.Classification.ShellCone.supportOwner P k=a) := by
      intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hia⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hja⟩
    simpa only [DiskCovering.N29.Lower.Classification.ShellCone.mult, Finset.card_pair hne] using Finset.card_le_card sub
  have manyR : 2 ≤ (DiskCovering.N29.Lower.Classification.ShellCone.mult P a : ℝ) := by exact_mod_cast many
  let m := DiskCovering.N29.Lower.Classification.ShellCone.mult P
  let t (o : O) := DiskCovering.N29.Lower.Classification.ShellCone.scaled e o.val
  let cost (o : O) := min ((m o:ℝ)*DiskCovering.N29.Lower.Classification.ShellPrice.h (t o)) (DiskCovering.N29.Lower.Classification.ShellPrice.k (t o))
  have each (o : O) : cost o ≤ (m o:ℝ)*(41/100) +
      (if o=a then 61/100-2*(41/100) else 0) := by
    have c := cone_bounds (DiskCovering.N29.Lower.Classification.ShellCone.scaled_mem h small o).1
    by_cases eq : o=a
    · subst o
      simp only []
      exact (min_le_right _ _).trans (by
        change DiskCovering.N29.Lower.Classification.ShellPrice.k (t a) ≤ (DiskCovering.N29.Lower.Classification.ShellCone.mult P a:ℝ)*(41/100)+(61/100-2*(41/100))
        linarith [c.2])
    · simp only [ite_eq_right eq,add_zero]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left c.1 (Nat.cast_nonneg _))
  have H := Finset.sum_le_sum (fun o (_ : o ∈ Finset.univ) => each o)
  have sumM : (∑ o : O,(m o:ℝ))=8 := by simpa only [h8,Nat.cast_ofNat] using DiskCovering.N29.Lower.Classification.ShellCone.mult_sum P
  have once : (∑ o : O, if o = a then (61/100-2*(41/100):ℝ) else 0) =
      61/100-2*(41/100) := by
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · exact ite_eq_left rfl
    · intro o _ different
      exact ite_eq_right different
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sumM, once] at H
  have wind : Real.pi ≤ ∑ o,cost o := DiskCovering.N29.Lower.Classification.ShellCone.joint_budget h small C root hd P
  linarith [Real.pi_gt_d2]

def delta {n : ℕ} {e : Fin n → Point} {Q : Finset (Fin n)} (P : Data e Q) (i : Fin P.size) :=
  DiskCovering.Geometry.Basic.SignedAngle.value (e (P.vertex i)) (e (P.vertex (finRotate P.size i)))

private theorem rods {n : ℕ} {e : Fin n → Point} {ρ : ℝ} {Q : Finset (Fin n)}
    (h : NormalizedCover e ρ) (P : Data e Q) (i : Fin P.size) :
    let w := (P.outsideFace i).witness
    sqDist (e (P.vertex i)) w ≤ ρ^2 ∧
      sqDist (e (P.vertex (finRotate P.size i))) w ≤ ρ^2 ∧
      sqDist w (e (P.support i)) ≤ ρ^2 := by
  let f := P.outsideFace i
  have H (j) (hj : j ∈ f.val) := cell_distance_le h.covering (f.witness_mem h.no_three_collinear j hj)
  have he : f.val = _ := P.outside_vertices i
  exact ⟨by rw [sqDist_swap]; exact H _ (by rw [he]; simp),
    by rw [sqDist_swap]; exact H _ (by rw [he]; simp),H _ (by rw [he]; simp)⟩

theorem angle_sum_bounds {n : ℕ} {e : Fin n → Point} {ρ : ℝ} (h : NormalizedCover e ρ)
    (C : BoundaryCycle e) (root : InteriorVertex e) (hd : deepSites e ⊆ originalBlock root)
    (P : Data e (originalBlock root)) (small : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*ρ ≤ 1) (h8 : P.size=8) :
    (∑ i,delta P i)=2*Real.pi ∧ ∀ i, 1/2 ≤ delta P i ∧ delta P i ≤ 82/100 := by
  have hr := h.covering.1
  have hsmall : ρ ≤ 100/451 := by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q] at small; linarith
  have wind := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiPatchWinding.central_boundary_turn_one h (by linarith) C
    (originalBlock_subset root) P (fun f hf i hi =>
      DiskCovering.N29.Lower.Classification.ShellCone.exterior_far h (by linarith) root hd hf hi)
  simp only [DiskCovering.Geometry.Basic.SignedAngle.turn,← Finset.sum_div] at wind
  have total : (∑ i,delta P i)=2*Real.pi := by
    simpa only [delta, one_mul] using (div_eq_iff (show 2*Real.pi≠0 by positivity)).mp wind
  have top (i : Fin P.size) : delta P i ≤ 82/100 := by
    let w := (P.outsideFace i).witness
    have hrad := length_vsub_triangle (e (P.support i)) w (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (e (P.support i)) w] at hrad
    have hw : 1-2*ρ ≤ length w := by
      linarith [length_le_radius_of_sqDist_le hr (rods h P i).2.2,
        boundary_center_far h.covering (P.support_outer i)]
    have hh := DiskCovering.Geometry.Rod.AngularWitness.common_witness_angle hr (show ρ<length w by linarith)
      (rods h P i).1 (rods h P i).2.1
    have H : Real.arcsin (100/251 : ℝ) ≤ 41/100 := by
      convert (cone_bounds (t := (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)-1) le_rfl).1 using 1; norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q,DiskCovering.N29.Lower.Classification.ShellPrice.h]
    have divle : ρ/length w ≤ 100/251 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hpow : delta P i ≤ DiskCovering.Geometry.Basic.VectorAngle.angle (e (P.vertex i)) (e (P.vertex (finRotate P.size i))) :=
      (le_abs_self _).trans_eq (DiskCovering.Geometry.Basic.SignedAngle.abs_value _ _)
    linarith [Real.arcsin_le_arcsin divle]
  refine ⟨total,fun i => ⟨?_,top i⟩⟩
  let T := (Finset.univ : Finset (Fin P.size)).erase i
  have cnt : T.card=7 := by simp [T,Finset.card_erase_of_mem,h8]
  have part : (∑ j ∈ T,delta P j)+delta P i=2*Real.pi :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).trans total
  have cap : (∑ j ∈ T,delta P j) ≤ ∑ _j ∈ T,(82/100:ℝ) :=
    Finset.sum_le_sum (fun j _ => top j)
  simp only [Finset.sum_const,cnt,nsmul_eq_mul,Nat.cast_ofNat] at cap
  linarith [Real.pi_gt_d2]

theorem block_area {n : ℕ} {e : Fin n → Point} {ρ : ℝ} (h : NormalizedCover e ρ)
    (root : InteriorVertex e) (hs : root.val ∉ shellSites e)
    (hd : deepSites e ⊆ originalBlock root) (P : Data e (originalBlock root))
    (h8 : P.size=8) (h10 : (originalBlock root).card=10) :
    (∑ i,cross (e (P.vertex i)) (e (P.vertex (finRotate P.size i)))) ≤ 26*ρ^2 := by
  classical
  let F := faces e (originalBlock root)
  let E := fun f : VoronoiFace e => directedEdges (positiveTriangle f)
  let flux := fun a : Fin n × Fin n => cross (e a.1) (e a.2)
  have img : F.image Subtype.val=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets e (originalBlock root) := by
    ext a
    constructor
    · intro ha
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_filter.mpr ⟨f.property,(Finset.mem_filter.mp hf).2⟩
    · intro ha
      obtain ⟨hf,hQ⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_image.mpr ⟨⟨a,hf⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hQ⟩,rfl⟩
  have size := DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count h root hs hd (by omega) P
  rw [←img,Finset.card_image_of_injective _ Subtype.val_injective,h8,h10] at size
  have card : F.card=10 := by omega
  have calcA := sum_faces_eq_boundary F E flux
    (fun f _ g _ a h₁ h₂ => directed_edge_unique h f g a h₁ h₂)
    (fun a _ => by dsimp [flux,cross]; ring)
  change (∑ f ∈ F,∑ a ∈ E f,flux a) = ∑ a ∈ rim e (originalBlock root),flux a at calcA
  rw [P.rim_complete,Finset.sum_image] at calcA
  · calc
      _ = ∑ f ∈ F,∑ a ∈ E f,flux a := calcA.symm
      _ ≤ ∑ _f ∈ F,(26/10:ℝ)*ρ^2 := Finset.sum_le_sum (fun f _ => face_shoelace_le h f)
      _ = 26*ρ^2 := by rw [Finset.sum_const,card,nsmul_eq_mul]; norm_num; ring
  · intro i _ j _ he
    exact P.vertex.injective (congrArg Prod.fst he)

abbrev AngleBox (b : ℕ) := Fin b → Icc (0 : ℝ) 1

def Proper {n b : ℕ} (S O : Finset (Fin n)) (F : FaceSet n) (v o : Fin b → Fin n) : Prop :=
  Function.Injective v ∧ Function.Injective o ∧ Finset.univ.image v = S ∧
  (∀ i,o i ∈ O) ∧ (∀ i,({v i,v (finRotate b i),o i}:Finset (Fin n)) ∈ F)

def Geometry {n b : ℕ} (d : Fin n → Point) (r : ℝ) (v : Fin b → Fin n) (a : AngleBox b) : Prop :=
  (∑ i,(a i).val)=2*Real.pi ∧
  (∑ i,cross (d (v i)) (d (v (finRotate b i)))) ≤ 26*r^2 ∧
  (∀ i,1/2 ≤ (a i).val) ∧ (∀ i,(a i).val ≤ 82/100) ∧
  (∀ i,cross (d (v i)) (d (v (finRotate b i))) =
    length (d (v i))*length (d (v (finRotate b i)))*Real.sin (a i).val) ∧
  (∀ i,dot (d (v i)) (d (v (finRotate b i))) =
    length (d (v i))*length (d (v (finRotate b i)))*Real.cos (a i).val)

private theorem geom_closed {n b : ℕ} (v : Fin b → Fin n) :
    IsClosed {p : ((Fin n → Point) × ℝ) × AngleBox b | Geometry p.1.1 p.1.2 v p.2} := by
  unfold Geometry
  simp only [Set.ofPred_and,Set.ofPred_forall]
  apply IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
  apply IsClosed.inter (isClosed_le (by fun_prop [cross]) (by fun_prop))
  apply IsClosed.inter (isClosed_iInter (fun _ => isClosed_le continuous_const (by fun_prop)))
  apply IsClosed.inter (isClosed_iInter (fun _ => isClosed_le (by fun_prop) continuous_const))
  apply IsClosed.inter
  · exact isClosed_iInter (fun _ => isClosed_eq (by fun_prop [cross]) (by fun_prop [length,sqNorm]))
  · exact isClosed_iInter (fun _ => isClosed_eq (by fun_prop [dot]) (by fun_prop [length,sqNorm]))

/-- The shell vertices, their eight distinct exterior providers and their
positive angles are kept together as the normalized samples tend to the
original coordinates and radius. Physical face witnesses for the resulting
triples are supplied by `PhysicalDiagram.face_rods`. -/
theorem original {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (A : Autonomous d mark r K Q)
    (hu : r ≤ (Root.cap:ℝ)) (hattach : n < (positiveOwners d).card + Q.card + 4)
    (h8 : (ownerShell Q (positiveOwners d) (diskEdges K.1)).card=8) (h10 : Q.card=10) :
    ∃ (v o : Fin 8 → Fin n) (a : AngleBox 8),
      Proper (ownerShell Q (positiveOwners d) (diskEdges K.1)) (positiveOwners d) K.1 v o ∧
      Geometry d r v a := by
  classical
  let S := ownerShell Q (positiveOwners d) (diskEdges K.1)
  let L := {p : (Fin 8 → Fin n) × (Fin 8 → Fin n) // Proper S (positiveOwners d) K.1 p.1 p.2}
  let X := ⋃ p : L, Prod.fst '' {z : ((Fin n → Point) × ℝ) × AngleBox 8 |
    Geometry z.1.1 z.1.2 p.val.1 z.2}
  have closed : IsClosed X := isClosed_iUnion_of_finite (fun p =>
    isClosedMap_fst_of_compactSpace _ (geom_closed p.val.1))
  have mem : (d,r) ∈ X := by
    apply closed.closure_subset
    apply Metric.mem_closure_iff.mpr
    intro t ht
    let η := min (t/4) (((100/451:ℝ)-r)/2)
    have ηpos : 0<η := lt_min (by positivity)
      (by linarith [hu.trans_lt (by norm_num [Root.cap] : (Root.cap:ℝ)<100/451)])
    obtain ⟨ε,h₀,hε,hρ,e,C,root,ha,hF,_,hs,_,hQ⟩ := A.samples η ηpos
    have hεt : ε<t/4 := hε.trans_le (min_le_left _ _)
    have hεr : ε<((100/451:ℝ)-r)/2 := hε.trans_le (min_le_right _ _)
    have small : (DiskCovering.N29.Lower.Classification.ShellPrice.q:ℝ)*(r+2*ε) ≤ 1 := by norm_num [DiskCovering.N29.Lower.Classification.ShellPrice.q]; linarith
    have hpart : (interiorSites e).card+(positiveOwners d).card=n := by
      simpa [interiorSites,ha.boundary_labels] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (unitBoundaryCells e))
    have size10 : (originalBlock root).card=10 := by rw [hQ]; exact h10
    have hd := all_deep_in_originalBlock ha.normalized ha.privatePoints root (by omega)
    obtain ⟨P⟩ := DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.exists_data ha.normalized root hs hd (by omega)
    have bind : S = originalBlock root ∩ shellSites e := by
      change ownerShell Q _ _ = _
      rw [←hQ]
      exact block_shell_labels ha C (by linarith) hF root
    have p8 : P.size=8 := P.size_eq_shell_card.trans ((congrArg Finset.card bind.symm).trans h8)
    obtain ⟨hw,hb⟩ := angle_sum_bounds ha.normalized C root hd P small p8
    let a (i : Fin P.size) : Icc (0:ℝ) 1 := ⟨delta P i,by
      constructor <;> linarith [(hb i).1,(hb i).2]⟩
    have dataP : ∃ (v o : Fin P.size → Fin n) (α : AngleBox P.size),
        Proper S (positiveOwners d) K.1 v o ∧ Geometry e (r+2*ε) v α := by
      refine ⟨P.vertex,P.support,a,⟨P.vertex.injective,support_injective ha.normalized C root hd P small p8,
        P.vertex_image.trans bind.symm,fun i => ha.boundary_labels ▸ P.support_outer i,?_⟩,hw,
        block_area ha.normalized root hs hd P p8 size10,fun i => (hb i).1,fun i => (hb i).2,?_,?_⟩
      · intro i; rw [← P.outside_vertices i,← hF]; exact (P.outsideFace i).property
      · intro i; exact DiskCovering.Geometry.Basic.SignedAngle.cross_value _ _
      · intro i; exact DiskCovering.Geometry.Basic.SignedAngle.gram_value _ _
    rw [p8] at dataP
    obtain ⟨v,o,α,hL,ha'⟩ := dataP
    refine ⟨(e,r+2*ε),mem_iUnion.mpr ⟨(⟨(v,o),hL⟩ : L),((e,r+2*ε),α),ha',rfl⟩,?_⟩
    rw [Prod.dist_eq,max_lt_iff]
    constructor
    · exact (dist_pi_lt_iff ht).mpr (fun i =>
        (dist_le_length_sub _ _).trans_lt (by linarith [ha.moved i]))
    · change dist r (r+2*ε)<t
      rw [Real.dist_eq,abs_lt]; constructor <;> linarith
  obtain ⟨p,⟨⟨e,ρ⟩,a⟩,hP,he⟩ := mem_iUnion.mp mem
  change (e,ρ)=(d,r) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ⟨p.val.1,p.val.2,a,p.property,hP⟩

theorem Geometry.pair_gap {n : ℕ} {d : Fin n → Point} {r : ℝ} {v : Fin 8 → Fin n}
    {a : AngleBox 8} (H : Geometry d r v a) {i j : Fin 8} (hne : i≠j) :
    34/25 < (a i).val+(a j).val := by
  classical
  let b := fun i => (a i).val
  let T := (Finset.univ : Finset (Fin 8)).erase i
  have hj : j ∈ T := Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩
  have cnt : (T.erase j).card=6 := by simp [T,Finset.card_erase_of_mem,hj]
  have cap : (∑ k ∈ T.erase j,b k) ≤ ∑ _k ∈ T.erase j,(82/100:ℝ) :=
    Finset.sum_le_sum (fun k _ => H.2.2.2.1 k)
  simp only [Finset.sum_const,cnt,nsmul_eq_mul,Nat.cast_ofNat] at cap
  have p1 := Finset.sum_erase_add (Finset.univ : Finset (Fin 8)) b (Finset.mem_univ i)
  have p2 := Finset.sum_erase_add T b hj
  change (∑ k ∈ T,b k)+b i = ∑ k,b k at p1
  change 34/25 < b i + b j
  linarith only [cap,p1,p2,(show (∑ k,b k)=2*Real.pi from H.1),Real.pi_gt_d4]

theorem Proper.common_witness {n b : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {S O : Finset (Fin n)} {v o : Fin b → Fin n} {D : PhysicalDiagram d mark r}
    (H : Proper S O D.labels.1 v o) (hc : covers n d r) (i : Fin b) :
    ∃ w, inUnitDisk w ∧ sqDist (d (v i)) w ≤ r^2 ∧
       sqDist (d (v (finRotate b i))) w ≤ r^2 ∧ sqDist (d (o i)) w ≤ r^2 := by
  obtain ⟨w,hw,hd⟩ := D.face_rods hc (H.2.2.2.2 i)
  exact ⟨w,hw,(hd _ (by simp)).1,(hd _ (by simp)).1,(hd _ (by simp)).1⟩

theorem Proper.scaled_rods {n b : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {S O : Finset (Fin n)} {v o : Fin b → Fin n} {D : PhysicalDiagram d mark r}
    (H : Proper S O D.labels.1 v o) (hc : covers n d r) (i : Fin b)
    {q : ℝ} (hq : 0≤q) (hqρ : q*r≤1) :
    ∃ w, sqDist (vsmul q (d (v i))) w ≤ 1 ∧
      sqDist (vsmul q (d (v (finRotate b i)))) w ≤ 1 ∧ sqDist (vsmul q (d (o i))) w ≤ 1 := by
  obtain ⟨w,_,ha,hb,ho⟩ := H.common_witness hc i
  have hs : (q*r)^2≤1 := by simpa using pow_le_pow_left₀ (mul_nonneg hq hc.1) hqρ 2
  have rod (p : Point) (hp : sqDist p w ≤ r^2) : sqDist (vsmul q p) (vsmul q w) ≤ 1 := by
    rw [sqDist_vsmul]
    simpa only [mul_pow] using (mul_le_mul_of_nonneg_left hp (sq_nonneg q)).trans
      (show q^2*r^2≤1 by simpa only [mul_pow] using hs)
  exact ⟨vsmul q w,rod _ ha,rod _ hb,rod _ ho⟩

theorem Geometry.scaled_area {n : ℕ} {d : Fin n → Point} {r : ℝ}
    {v : Fin 8 → Fin n} {a : AngleBox 8} (H : Geometry d r v a)
    {q : ℝ} (hqr : 0≤q*r) (hqρ : q*r≤1) :
    (∑ i,(q*length (d (v i)))*(q*length (d (v (finRotate 8 i))))*Real.sin (a i).val) ≤ 26 := by
  have hs : (q*r)^2≤1 := by simpa using pow_le_pow_left₀ hqr hqρ 2
  calc
    _ = ∑ i,q^2*cross (d (v i)) (d (v (finRotate 8 i))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [H.2.2.2.2.1 i]; ring
    _ = q^2*(∑ i,cross (d (v i)) (d (v (finRotate 8 i)))) := by rw [Finset.mul_sum]
    _ ≤ q^2*(26*r^2) := mul_le_mul_of_nonneg_left H.2.1 (sq_nonneg q)
    _ ≤ 26 := by nlinarith only [hs]

end
end DiskCovering.N29.Lower.Classification.EightShellCone
