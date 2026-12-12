module

public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.N27.Lower.Classification.Bundle05
meta import DiskCovering.N27.Lower.Classification.Bundle05
public import DiskCovering.N27.Lower.Classification.OneDeepGrammar
meta import DiskCovering.N27.Lower.Classification.OneDeepGrammar
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualNineCore
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualNineCore
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualEightCore
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualEightCore

@[expose] public section


/-! Exact counts of ORIGINAL central faces in the four phase parents.

The finite checks count every unordered three-clique of the COMPLETE
original central catalogues. A separate bijection identifies those
cliques with `ActualOuterData.centralFaces` using one injective, onto-block
physical labelling and the actual three-clique face theorem. Thus the
finite count cannot silently discard an original face or count a newly
manufactured face.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCentralFaceCount

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
set_option maxRecDepth 100000

def cliqueCheck {n : ℕ} (G : Fin n → Fin n → Bool) (S : Finset (Fin n)) : Bool :=
  S.checkAll fun a => S.checkAll fun b => decide (a=b ∨ G a b = true)

theorem cliqueCheck_iff {n : ℕ} (G : Fin n → Fin n → Bool) (S : Finset (Fin n)) :
    cliqueCheck G S = true ↔
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G a b = true := by
  simp only [cliqueCheck, Finset.checkAll_eq_true, decide_eq_true_eq]
  constructor
  · intro h a ha b hb hab
    exact (h a ha b hb).resolve_left hab
  · intro h a ha b hb
    by_cases hab : a=b
    · exact Or.inl hab
    · exact Or.inr (h a ha b hb hab)

def cliques {n : ℕ} (G : Fin n → Fin n → Bool) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard 3).filter (fun S => cliqueCheck G S = true)

theorem mem_cliques {n : ℕ} (G : Fin n → Fin n → Bool) (S : Finset (Fin n)) :
    S ∈ cliques G ↔ S.card=3 ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G a b=true := by
  simp only [cliques,Finset.mem_filter,Finset.mem_powersetCard,
    Finset.subset_univ,true_and,cliqueCheck_iff]

/-- Pure finite counts for the original bounded graph keys. -/
def nineTwoCheck : Bool := (List.finRange 6435).all (fun i =>
  decide ((cliques (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralData.entries i).graph.adj).card=11))

def eightTwoCheck : Bool := (List.finRange 1320).all (fun i =>
  decide ((cliques (DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalData.original i).graph.adj).card=10))

/-- The original complete empty-sector catalog is used for every possible
root-neighbor subset, including the full star. No selected-source filter
or actual support-word restriction is part of this check. -/
def oneDeepCheck (n : ℕ) : Bool :=
  (Finset.univ : Finset (Fin n)).powerset.checkAll fun S =>
    if 4 ≤ S.card then
      (Classification.OneDeepGrammar.catalog S).checkAll fun T =>
        decide ((cliques (Classification.OneDeepGrammar.adj S T)).card=n)
    else true

private theorem three_labels {n : ℕ} (S : Finset (Fin n)) (hS : S.card=3) :
    S = {S.orderEmbOfFin hS 0,S.orderEmbOfFin hS 1,S.orderEmbOfFin hS 2} := by
  ext v
  constructor
  · intro hv
    have hm : v ∈ Finset.univ.image (S.orderEmbOfFin hS) := by
      rw [Finset.image_orderEmbOfFin_univ]
      exact hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
    fin_cases j <;> simp
  · intro hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> exact S.orderEmbOfFin_mem hS _

private theorem clique_triple {n : ℕ} (G : Fin n → Fin n → Bool)
    (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    cliqueCheck G {a,b,c} = ((G a b && G b a) && (G a c && G c a) && (G b c && G c b)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [cliqueCheck_iff, Bool.and_eq_true, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    exact ⟨⟨⟨h a (Or.inl rfl) b (Or.inr (Or.inl rfl)) ab,
      h b (Or.inr (Or.inl rfl)) a (Or.inl rfl) ab.symm⟩,
      h a (Or.inl rfl) c (Or.inr (Or.inr rfl)) ac,
      h c (Or.inr (Or.inr rfl)) a (Or.inl rfl) ac.symm⟩,
      h b (Or.inr (Or.inl rfl)) c (Or.inr (Or.inr rfl)) bc,
      h c (Or.inr (Or.inr rfl)) b (Or.inr (Or.inl rfl)) bc.symm⟩
  · rintro ⟨⟨⟨hab,hba⟩,hac,hca⟩,hbc,hcb⟩ i (rfl|rfl|rfl) j (rfl|rfl|rfl) h
    · exact False.elim (h rfl)
    · exact hab
    · exact hac
    · exact hba
    · exact False.elim (h rfl)
    · exact hbc
    · exact hca
    · exact hcb
    · exact False.elim (h rfl)

def triangles (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard 3

def triangleLabels {n : ℕ} (T : {T // T ∈ triangles n}) : Fin n × Fin n × Fin n :=
  let e := T.val.orderEmbOfFin (Finset.mem_powersetCard.mp T.property).2
  (e 0,e 1,e 2)

def triangleTable (n : ℕ) : Multiset (Fin n × Fin n × Fin n) :=
  (triangles n).attach.val.map triangleLabels

def cliqueCount (n : ℕ) (triangles : Multiset (Fin n × Fin n × Fin n))
    (G : Fin n → Fin n → Bool) : Nat :=
  let adj := DiskCovering.Exact.Certificate.FiniteTable.materialize (fun a b => G a b && G b a)
  (triangles.filter (fun t => (adj.get t.1 t.2.1 && adj.get t.1 t.2.2 &&
    adj.get t.2.1 t.2.2) = true)).card

theorem cliqueCount_eq {n : ℕ} (G : Fin n → Fin n → Bool) :
    cliqueCount n (triangleTable n) G = (cliques G).card := by
  unfold cliqueCount triangleTable
  simp only [DiskCovering.Exact.Certificate.FiniteTable.materialize_get, Multiset.filter_map, Multiset.card_map]
  change ((triangles n).attach.filter _).card = (cliques G).card
  rw [cliques, ← show triangles n = Finset.univ.powersetCard 3 from rfl]
  have eq (t : {T // T ∈ triangles n}) :
      cliqueCheck G t.val = ((G (triangleLabels t).1 (triangleLabels t).2.1 &&
        G (triangleLabels t).2.1 (triangleLabels t).1) &&
        (G (triangleLabels t).1 (triangleLabels t).2.2 && G (triangleLabels t).2.2 (triangleLabels t).1) &&
        (G (triangleLabels t).2.1 (triangleLabels t).2.2 && G (triangleLabels t).2.2 (triangleLabels t).2.1)) := by
    let h := (Finset.mem_powersetCard.mp t.property).2
    let e := t.val.orderEmbOfFin h
    have list := three_labels t.val h
    simpa only [triangleLabels, e, ← list] using
      (clique_triple G (e 0) (e 1) (e 2)
        (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide)))
  simp only [Function.comp_apply, ← eq]
  rw [Finset.filter_attach (fun T => cliqueCheck G T = true), Finset.card_map, Finset.card_attach]

def graphCache {n : ℕ} (shell : Fin n → Fin n → Bool)
    (left : Fin n → Bool) (joined : Bool) : DiskCovering.Exact.Certificate.TwoDeepGraph.Data n :=
  let adj := DiskCovering.Exact.Certificate.FiniteTable.materialize shell
  let left := Vector.ofFn left
  let right := Vector.ofFn (DiskCovering.Exact.Certificate.TwoDeepGraph.recoverRight adj.get left.get)
  ⟨adj.get,left.get,right.get,joined⟩

theorem graphCache_eq {n : ℕ} (shell : Fin n → Fin n → Bool)
    (left : Fin n → Bool) (joined : Bool) :
    graphCache shell left joined = DiskCovering.Exact.Certificate.TwoDeepGraph.reconstruct shell left joined := by
  simp only [graphCache, DiskCovering.Exact.Certificate.FiniteTable.materialize_get, DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn,
    DiskCovering.Exact.Certificate.TwoDeepGraph.reconstruct]

def twoDeepCountCheck {k n : ℕ} (rows : Fin k → DiskCovering.Exact.Certificate.TwoDeepGraph.Data n)
    (count : ℕ) : Bool :=
  let tris := triangleTable (n+2)
  (List.finRange k).all (fun i =>
    let g := rows i
    decide (cliqueCount (n+2) tris g.adj = count))

def oneDeepCheckFast (n : ℕ) : Bool :=
  let tris := triangleTable (n+1)
  (Finset.univ : Finset (Fin n)).powerset.checkAll fun S =>
    if 4 ≤ S.card then
      (Classification.OneDeepGrammar.catalog S).checkAll fun T =>
        decide (cliqueCount (n+1) tris (Classification.OneDeepGrammar.adj S T) = n)
    else true

def nineTwoCheckFast : Bool :=
  twoDeepCountCheck (fun i =>
    let e := DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralData.entries i
    graphCache (DiskCovering.N27.Lower.Residual.PhaseClosure.TwoDeepCatalogue.shell e.flags) (DiskCovering.Exact.Certificate.TwoDeepGraph.mask e.left) e.joined) 11

def eightTwoCheckFast : Bool :=
  twoDeepCountCheck (fun i => (DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalData.original i).graphFast) 10

@[csimp] theorem nineTwoCheck_eq_fast : nineTwoCheck = nineTwoCheckFast := by
  simp only [nineTwoCheck, nineTwoCheckFast, twoDeepCountCheck, cliqueCount_eq, graphCache_eq, TwoDeepCatalogue.Entry.graph]
  apply congrArg (List.all (List.finRange 6435))
  funext i
  exact decide_eq_decide.mpr Iff.rfl

@[csimp] theorem eightTwoCheck_eq_fast : eightTwoCheck = eightTwoCheckFast := by
  simp only [eightTwoCheck, eightTwoCheckFast, twoDeepCountCheck, cliqueCount_eq, EightDeepCatalogue.Entry.graphFast_eq]

@[csimp] theorem oneDeepCheck_eq_fast : oneDeepCheck = oneDeepCheckFast := by
  funext n
  simp only [oneDeepCheck, oneDeepCheckFast, cliqueCount_eq]

set_option maxHeartbeats 0 in
theorem nine_two_checked : nineTwoCheck=true := by native_decide

set_option maxHeartbeats 0 in
theorem eight_two_checked : eightTwoCheck=true := by native_decide

set_option maxHeartbeats 0 in
theorem nine_one_checked : oneDeepCheck 9=true := by native_decide

set_option maxHeartbeats 0 in
theorem ten_one_checked : oneDeepCheck 10=true := by native_decide

theorem nine_two_count (i : Fin 6435) :
    (cliques (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralData.entries i).graph.adj).card=11 :=
  of_decide_eq_true (List.all_eq_true.mp nine_two_checked i (List.mem_finRange i))

theorem eight_two_count (i : Fin 1320) :
    (cliques (DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalData.original i).graph.adj).card=10 :=
  of_decide_eq_true (List.all_eq_true.mp eight_two_checked i (List.mem_finRange i))

theorem one_deep_count {n : ℕ} (hn : n=9 ∨ n=10)
    (S : Finset (Fin n)) (hS : 4 ≤ S.card) (T : Classification.OneDeepGrammar.Chords n)
    (hT : T ∈ Classification.OneDeepGrammar.catalog S) :
    (cliques (Classification.OneDeepGrammar.adj S T)).card=n := by
  have hc : oneDeepCheck n=true := by
    rcases hn with rfl | rfl
    · exact nine_one_checked
    · exact ten_one_checked
  have hSCheck := (Finset.checkAll_eq_true _ _).mp hc S
    (Finset.mem_powerset.mpr (Finset.subset_univ S))
  rw [ite_eq_left hS] at hSCheck
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp hSCheck T hT)

open scoped Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)


theorem face_of_clique {n : ℕ} (G : Fin n → Fin n → Bool)
    (φ : Fin n → Fin C.siteCount)
    (hG : ∀ a b, G a b=true ↔ VoronoiAdjacent C.centers (φ a) (φ b))
    (S : Finset (Fin n)) (hS : S ∈ cliques G) :
    ∃ f : C.Face, f.val=S.image φ := by
  obtain ⟨hcard,hclique⟩ := (mem_cliques G S).mp hS
  let l : Fin 3 ↪o Fin n := S.orderEmbOfFin hcard
  have hl (i : Fin 3) : l i ∈ S := S.orderEmbOfFin_mem hcard i
  have edge (i j : Fin 3) (hij : i ≠ j) :
      VoronoiAdjacent C.centers (φ (l i)) (φ (l j)) :=
    (hG _ _).mp (hclique _ (hl i) _ (hl j) (l.injective.ne hij))
  let f := C.cliqueFace (edge 0 1 (by decide)) (edge 1 2 (by decide))
    (edge 2 0 (by decide))
  refine ⟨f,?_⟩
  calc
    f.val = {φ (l 0),φ (l 1),φ (l 2)} := C.cliqueFace_labels _ _ _
    _ = S.image φ := by
      have hs := congrArg (fun T : Finset (Fin n) => T.image φ) (three_labels S hcard)
      simpa only [Finset.image_insert,Finset.image_singleton,l] using hs.symm

/-- The exact face-set image, exposed for every finite-dispatch consumer.
The same original injective physical map is used on all three vertices. -/
theorem image_of_complete_labels {n : ℕ} (G : Fin n → Fin n → Bool)
    (φ : Fin n → Fin C.siteCount) (hφ : Function.Injective φ)
    (hmem : ∀ i, φ i ∈ C.block)
    (honto : ∀ v ∈ C.block, ∃ i, φ i=v)
    (hG : ∀ a b, G a b=true ↔ VoronoiAdjacent C.centers (φ a) (φ b)) : (cliques G).image (fun S => S.image φ) =
    (Classification.ActualOuterData.centralFaces C).image (fun f => f.val) := by
  ext S
  constructor
  · intro hs
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨f,hf⟩ := face_of_clique C G φ hG T hT
    refine Finset.mem_image.mpr ⟨f,?_,hf⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [hf]
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact hmem i
  · intro hs
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hs
    have hfB : f.val ⊆ C.block := (Finset.mem_filter.mp hf).2
    let T : Finset (Fin n) := Finset.univ.filter (fun i => φ i ∈ f.val)
    have himage : T.image φ=f.val := by
      ext v
      constructor
      · intro hv
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hi).2
      · intro hv
        obtain ⟨i,hi⟩ := honto v (hfB hv)
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,by simpa only [hi] using hv⟩,hi⟩
    have hcard : T.card=3 := by
      calc
        T.card = (T.image φ).card := (Finset.card_image_of_injective T hφ).symm
        _ = f.val.card := congrArg Finset.card himage
        _ = 3 := f.card
    refine Finset.mem_image.mpr ⟨T,(mem_cliques G T).mpr ⟨hcard,?_⟩,himage⟩
    intro a ha b hb hab
    apply (hG a b).mpr
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover f (hφ.ne hab)
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

/-- Exact two-way transport of all original central faces. The image
of the same complete physical label map is exactly the actual block. -/
theorem card_of_complete_labels {n : ℕ} (G : Fin n → Fin n → Bool)
    (φ : Fin n → Fin C.siteCount) (hφ : Function.Injective φ)
    (hmem : ∀ i, φ i ∈ C.block)
    (honto : ∀ v ∈ C.block, ∃ i, φ i=v)
    (hG : ∀ a b, G a b=true ↔ VoronoiAdjacent C.centers (φ a) (φ b)) :
    (Classification.ActualOuterData.centralFaces C).card = (cliques G).card := by
  have image_eq := image_of_complete_labels C G φ hφ hmem honto hG
  have himage_inj : Function.Injective (fun S : Finset (Fin n) => S.image φ) := by
    intro S T he
    change S.image φ = T.image φ at he
    ext i
    constructor
    · intro hi
      have hh : φ i ∈ T.image φ := by
        rw [←he]
        exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
      obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hh
      simpa only [hφ hji] using hj
    · intro hi
      have hh : φ i ∈ S.image φ := by
        rw [he]
        exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
      obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hh
      simpa only [hφ hji] using hj
  calc
    (Classification.ActualOuterData.centralFaces C).card =
        ((Classification.ActualOuterData.centralFaces C).image (fun f => f.val)).card :=
      (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ = ((cliques G).image (fun S => S.image φ)).card := congrArg Finset.card image_eq.symm
    _ = (cliques G).card := Finset.card_image_of_injective _ himage_inj

variable (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block)

theorem nine_two (hk : D.size=9) (hd : C.blockDeep.card=2)
    (hdeep : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.centers ⊆ C.block) :
    (Classification.ActualOuterData.centralFaces C).card=11 := by
  let E : ActualTwoDeepGraph C 9 := ⟨D,hk,hd,false⟩
  obtain ⟨t,ht⟩ := DiskCovering.N27.Lower.Residual.PhaseClosure.ActualNineCore.actual_entry E hdeep
  rw [card_of_complete_labels C (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralData.entries t.original).graph.adj
    (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualNineCore.physical E t) (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualNineCore.physical_injective E t)
    (fun a => E.ordered.site_mem_block _) (fun v hv => by
      obtain ⟨a,ha⟩ := E.ordered.site_surjective_block hv
      obtain ⟨b,hb⟩ := (DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport.labelPermutation 9 t.flip).surjective a
      exact ⟨b,(congrArg E.ordered.site hb).trans ha⟩) ht]
  exact nine_two_count t.original

theorem eight_two (hk : D.size=8) (hd : C.blockDeep.card=2)
    (hdeep : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.centers ⊆ C.block) :
    (Classification.ActualOuterData.centralFaces C).card=10 := by
  let E : ActualTwoDeepGraph C 8 := ⟨D,hk,hd,false⟩
  obtain ⟨t,ht⟩ := DiskCovering.N27.Lower.Residual.PhaseClosure.ActualEightCore.actual_entry E hdeep
  rw [card_of_complete_labels C (DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalData.original t.original).graph.adj
    (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualEightCore.physical E t) (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualEightCore.physical_injective E t)
    (fun a => E.ordered.site_mem_block _) (fun v hv => by
      obtain ⟨a,ha⟩ := E.ordered.site_surjective_block hv
      obtain ⟨b,hb⟩ := (DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport.labelPermutation 8 t.flip).surjective a
      exact ⟨b,(congrArg E.ordered.site hb).trans ha⟩) ht]
  exact eight_two_count t.original

theorem one_deep (hk : D.size=9 ∨ D.size=10) (hd : C.blockDeep.card=1)
    (hdeep : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.centers ⊆ C.block) :
    (Classification.ActualOuterData.centralFaces C).card=D.size := by
  rw [card_of_complete_labels C
    (Classification.OneDeepGrammar.adj (Classification.OneDeepShellOrder.Neighbors C D) (Classification.OneDeepGrammar.actualChords C D))
    (Classification.OneDeepGrammar.site C D) (Classification.OneDeepGrammar.site_injective C D)
    (Classification.OneDeepGrammar.site_mem C D) (Classification.OneDeepGrammar.site_surjective C D hd)
    (Classification.OneDeepGrammar.actual_adj C D)]
  exact one_deep_count hk _ (C.oneDeep_neighborIndices_card D hd) _
    (Classification.OneDeepGrammar.actual_mem_catalog C D hd hdeep hk)

/-- The desired central-face count for any of the four parent central
counts, on the caller's original boundary and the original block. -/
theorem of_counts
    (hdeep : DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.centers ⊆ C.block)
    (h : (D.size=9 ∧ C.blockDeep.card=2) ∨
      (D.size=10 ∧ C.blockDeep.card=1) ∨
      (D.size=8 ∧ C.blockDeep.card=2) ∨
      (D.size=9 ∧ C.blockDeep.card=1)) :
    (Classification.ActualOuterData.centralFaces C).card=D.size+2*C.blockDeep.card-2 := by
  rcases h with ⟨hk,hd⟩ | ⟨hk,hd⟩ | ⟨hk,hd⟩ | ⟨hk,hd⟩
  · have hc := nine_two C D hk hd hdeep
    omega
  · have hc := one_deep C D (Or.inr hk) hd hdeep
    omega
  · have hc := eight_two C D hk hd hdeep
    omega
  · have hc := one_deep C D (Or.inl hk) hd hdeep
    omega

theorem parent
    (h : DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.first ∨ DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.second ∨
      DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.third ∨ DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.fourth) :
    (Classification.ActualOuterData.centralFaces C).card=D.size+2*C.blockDeep.card-2 := by
  have hsize := D.size_eq_shell_card
  apply of_counts C D
  · apply C.all_deep_in_block_of_fifteen_le
    rcases h with h | h | h | h
    · have hB : C.owners.card=16 := h.1
      omega
    · have hB : C.owners.card=16 := h.1
      omega
    · have hB : C.owners.card=17 := h.1
      omega
    · have hB : C.owners.card=17 := h.1
      omega
  · rcases h with h | h | h | h
    · exact Or.inl ⟨hsize.trans h.2.1,h.2.2.1⟩
    · exact Or.inr (Or.inl ⟨hsize.trans h.2.1,h.2.2.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hsize.trans h.2.1,h.2.2.1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hsize.trans h.2.1,h.2.2.1⟩))











end
end DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCentralFaceCount
