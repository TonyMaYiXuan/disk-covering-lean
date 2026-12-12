module

public import DiskCovering.Exact.Certificate.FiniteBitset
meta import DiskCovering.Exact.Certificate.FiniteBitset
public import DiskCovering.N27.Lower.Exact.Bundle00
meta import DiskCovering.N27.Lower.Exact.Bundle00
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ProductContext
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.ProductContext
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualFiniteDispatch
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualFiniteDispatch

@[expose] public section


/-!
Original core keys and ordered local Catalan option numbers enter the
shared Cartesian-product checker.  Cheap masks are derived from the one
face table.  A core edge/face gate is checked once per ORIGINAL core key;
all words and all Cartesian choices reuse that gate.  The selected full
mask and full original face family are proved equal to ActualFiniteNetwork.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.ProductNetwork
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval
open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport DiskCovering.N27.Lower.Residual.SourcePathDomain
open DiskCovering.N27.Lower.Residual.PhaseClosure.ProductContext DiskCovering.N27.Lower.Residual.PhaseClosure.ActualFiniteNetwork
open Classification.OuterFanProduct
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def atom (a b : Fin 27) : ℕ :=
  if a=b then 0 else 2^(DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.index a b)

/-- Only the fixed 27-label bit convention is evaluated here.  No graph
or geometric possibility is deleted by this arithmetic check. -/
def atomCheck : Bool :=
  (List.finRange 27).all fun a => (List.finRange 27).all fun b =>
    (List.finRange 27).all fun u => (List.finRange 27).all fun v => decide
      (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (atom a b) u v=true ↔
        u≠v ∧ ((u=a ∧ v=b) ∨ (u=b ∧ v=a)))

theorem atom_checked : atomCheck=true := by native_decide

theorem atom_edge (a b u v : Fin 27) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (atom a b) u v=true ↔
      u≠v ∧ ((u=a ∧ v=b) ∨ (u=b ∧ v=a)) := by
  have ha := List.all_eq_true.mp atom_checked a (List.mem_finRange a)
  have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
  have hu := List.all_eq_true.mp hb u (List.mem_finRange u)
  exact of_decide_eq_true (List.all_eq_true.mp hu v (List.mem_finRange v))

theorem faceMask_edge (f : Finset (Fin 27)) (u v : Fin 27) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (faceMask f) u v=true ↔ u≠v ∧ u ∈ f ∧ v ∈ f := by
  rw [faceMask,DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge_union]
  constructor
  · rintro ⟨m,hm,he⟩
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    have ha := of_decide_eq_true (List.mem_filter.mp ha).2
    have hb := of_decide_eq_true (List.mem_filter.mp hb).2
    obtain ⟨hne,hpair⟩ := (atom_edge a b u v).mp he
    rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hne,ha,hb⟩
    · exact ⟨hne,hb,ha⟩
  · rintro ⟨hne,hu,hv⟩
    refine ⟨atom u v,List.mem_flatMap.mpr
      ⟨u,List.mem_filter.mpr ⟨List.mem_finRange u,decide_eq_true hu⟩,
        List.mem_map.mpr
          ⟨v,List.mem_filter.mpr ⟨List.mem_finRange v,decide_eq_true hv⟩,rfl⟩⟩,?_⟩
    exact (atom_edge u v u v).mpr ⟨hne,Or.inl ⟨rfl,rfl⟩⟩

theorem facesMask_edge (fs : DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.Faces) (u v : Fin 27) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (facesMask fs) u v=faceEdge fs u v := by
  apply Bool.eq_iff_iff.mpr
  rw [DiskCovering.N27.Lower.Residual.PhaseClosure.B16FirstActualNetwork.faceEdge_iff]
  simp only [facesMask, DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge, Bool.and_eq_true, decide_eq_true_eq]
  change (u ≠ v ∧ DiskCovering.Exact.Certificate.FiniteBitset.mem (DiskCovering.Exact.Certificate.FiniteBitset.foldUnion fs faceMask)
    (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.index u v) = true) ↔ _
  rw [DiskCovering.Exact.Certificate.FiniteBitset.mem_foldUnion]
  constructor
  · rintro ⟨hne, f, hf, hmem⟩
    have he : DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (faceMask f) u v = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hne, hmem⟩
    obtain ⟨_, hu, hv⟩ := (faceMask_edge f u v).mp he
    exact ⟨hne, f, hf, hu, hv⟩
  · rintro ⟨hne, f, hf, hu, hv⟩
    have he := (faceMask_edge f u v).mpr ⟨hne, hu, hv⟩
    exact ⟨hne, f, hf, (Bool.and_eq_true_iff.mp he).2⟩

variable {n I count : ℕ}

def ownerMask (hs : (n+1)+I=27) : ℕ :=
  DiskCovering.Exact.Certificate.FiniteBitset.union ((List.finRange (n+1)).map fun i =>
    atom (ownerLabel hs i) (ownerLabel hs (SourcePathDomain.Cyclic.next i)))

theorem owner_sixteen_checked : DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding
    (ownerMask (by decide : 16+11=27)) (ownerEdge (by decide : 16+11=27))=true := by
  native_decide

theorem owner_seventeen_checked : DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding
    (ownerMask (by decide : 17+10=27)) (ownerEdge (by decide : 17+10=27))=true := by
  native_decide

theorem owner_checked (hs : (n+1)+I=27) (hB : n+1=16 ∨ n+1=17) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding (ownerMask hs) (ownerEdge hs)=true := by
  have hn : n=15 ∨ n=16 := by omega
  rcases hn with rfl | rfl
  · have hI : I=11 := by omega
    subst I
    exact owner_sixteen_checked
  · have hI : I=10 := by omega
    subst I
    exact owner_seventeen_checked

def coreFactor (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) : Factor :=
  Array.ofFn fun key => ofFaces (centralFaces hs (cores key))

@[simp] theorem coreFactor_size (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) : (coreFactor hs cores).size=count := by
  simp only [coreFactor,Array.size_ofFn]

@[simp] theorem coreFactor_get (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (key : Fin count) :
    (coreFactor hs cores)[key.val]'(by simpa only [coreFactor_size] using key.isLt) =
      ofFaces (centralFaces hs (cores key)) := by
  simp only [coreFactor,Array.getElem_ofFn]

def outerFactor (B : ℕ) (word : List ℕ) (j : Fin word.length) : Factor :=
  Array.ofFn fun q : Fin (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptionsData.rows (sectorSize word j)).length =>
    ofFaces (localFaces B word j q.val)

@[simp] theorem outerFactor_size (B : ℕ) (word : List ℕ) (j : Fin word.length) :
    (outerFactor B word j).size=(DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptionsData.rows (sectorSize word j)).length := by
  simp only [outerFactor,Array.size_ofFn]

@[simp] theorem outerFactor_get (B : ℕ) (word : List ℕ) (j : Fin word.length)
    (q : Fin (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptionsData.rows (sectorSize word j)).length) :
    (outerFactor B word j)[q.val]'(by simpa only [outerFactor_size] using q.isLt) =
      ofFaces (localFaces B word j q.val) := by
  simp only [outerFactor,Array.getElem_ofFn]

def context (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (word : List ℕ) : Context :=
  ProductContext.Context.ordered (ownerMask hs ||| facesMask (oiiFaces (n+1) word))
    (oiiFaces (n+1) word) (coreFactor hs cores) (outerFactor (n+1) word)

@[simp] theorem context_size (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (word : List ℕ) :
    (context hs cores word).arity.size=word.length+1 := by
  simp only [ProductContext.Context.arity_size,context,ProductContext.Context.ordered_size]

def factorIndex (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (word : List ℕ)
    (j : Fin (word.length+1)) : Fin (context hs cores word).arity.size :=
  Fin.cast (context_size hs cores word).symm j

@[simp] theorem factorIndex_val (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (word : List ℕ)
    (j : Fin (word.length+1)) : (factorIndex hs cores word j).val=j.val := rfl

theorem arity_at (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (word : List ℕ)
    (j : Fin (word.length+1)) :
    (context hs cores word).arity[(factorIndex hs cores word j).val] =
      Fin.cases count (fun i => (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalOuterOptionsData.rows (sectorSize word i)).length) j := by
  rw [←ProductContext.Context.factor_size]
  refine Fin.cases ?_ ?_ j
  · simp only [factorIndex_val,Fin.val_zero,context,ProductContext.Context.ordered_core,coreFactor_size,
      Fin.cases_zero]
  · intro i
    simp only [factorIndex_val,Fin.val_succ,context,ProductContext.Context.ordered_outer,outerFactor_size,
      Fin.cases_succ]

def values (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (word : List ℕ)
    (key : Fin count) (qs : Fin word.length → ℕ) : Fin (context hs cores word).arity.size → ℕ :=
  fun j => Fin.cases key.val qs (Fin.cast (context_size hs cores word) j)

theorem values_at (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (word : List ℕ)
    (key : Fin count) (qs : Fin word.length → ℕ) (j : Fin (word.length+1)) :
    values hs cores word key qs (factorIndex hs cores word j)=Fin.cases key.val qs j := by
  simp only [values,factorIndex,cast_forward]

theorem values_bounded (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (word : List ℕ)
    (key : Fin count) (qs : Fin word.length → ℕ) (hq : validOptions word qs=true)
    (j : Fin (context hs cores word).arity.size) :
    values hs cores word key qs j < (context hs cores word).arity[j.val] := by
  have hvalid := of_decide_eq_true hq
  have aux : ∀ i : Fin (word.length+1),
      values hs cores word key qs (factorIndex hs cores word i) <
        (context hs cores word).arity[(factorIndex hs cores word i).val] := by
    intro i
    rw [values_at,arity_at]
    refine Fin.cases key.isLt (fun a => hvalid a) i
  have hi : factorIndex hs cores word (Fin.cast (context_size hs cores word) j)=j := Fin.ext rfl
  simpa only [hi] using aux (Fin.cast (context_size hs cores word) j)

/-- This is an actual bounded product choice with factor zero equal to
the original core key and every successor factor equal to its original
unfiltered ordered outer option number. -/
def choice (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (word : List ℕ)
    (key : Fin count) (qs : Fin word.length → ℕ) (hq : validOptions word qs=true) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.Choice (context hs cores word).domain :=
  fun j => ⟨values hs cores word key qs j,values_bounded hs cores word key qs hq j⟩

theorem choice_at (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (word : List ℕ)
    (key : Fin count) (qs : Fin word.length → ℕ) (hq : validOptions word qs=true)
    (j : Fin (word.length+1)) :
    ((choice hs cores word key qs hq) (factorIndex hs cores word j)).val =
      Fin.cases key.val qs j := values_at hs cores word key qs j

theorem chosen_option (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (word : List ℕ)
    (key : Fin count) (qs : Fin word.length → ℕ) (hq : validOptions word qs=true)
    (j : Fin (word.length+1)) :
    (context hs cores word).option (factorIndex hs cores word j).val
      (((choice hs cores word key qs hq) (factorIndex hs cores word j)).val) =
      Fin.cases (ofFaces (centralFaces hs (cores key)))
        (fun i => ofFaces (localFaces (n+1) word i (qs i))) j := by
  rw [choice_at,factorIndex_val]
  refine Fin.cases ?_ ?_ j
  · have hkey : key.val < (coreFactor hs cores).size := by
      simpa only [coreFactor_size] using key.isLt
    simp only [Fin.val_zero,Fin.cases_zero,ProductContext.Context.option,context,ProductContext.Context.ordered_core,
      dite_eq_left hkey,coreFactor_get]
  · intro i
    have hqi : qs i < (outerFactor (n+1) word i).size := by
      simpa only [outerFactor_size] using (of_decide_eq_true hq) i
    simp only [Fin.val_succ,Fin.cases_succ,ProductContext.Context.option,context,ProductContext.Context.ordered_outer,
      dite_eq_left hqi]
    exact outerFactor_get (n+1) word i ⟨qs i,(of_decide_eq_true hq) i⟩

/-- Eliminate the single product-factor index without changing an option
number.  This one transport is reused for both edge masks and faces. -/
theorem chosen_exists (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (word : List ℕ)
    (key : Fin count) (qs : Fin word.length → ℕ) (hq : validOptions word qs=true)
    (pred : OptionData → Prop) :
    (∃ j : Fin (context hs cores word).arity.size,
      pred ((context hs cores word).option j.val ((choice hs cores word key qs hq j).val))) ↔
      pred (ofFaces (centralFaces hs (cores key))) ∨
        ∃ i : Fin word.length, pred (ofFaces (localFaces (n+1) word i (qs i))) := by
  constructor
  · rintro ⟨j,hj⟩
    let i := Fin.cast (context_size hs cores word) j
    have hi : factorIndex hs cores word i=j := Fin.ext rfl
    have hj' : pred ((context hs cores word).option (factorIndex hs cores word i).val
        ((choice hs cores word key qs hq (factorIndex hs cores word i)).val)) := by
      rw [hi]
      exact hj
    rw [chosen_option] at hj'
    have aux : ∀ z : Fin (word.length+1),
        pred (Fin.cases (ofFaces (centralFaces hs (cores key)))
          (fun a => ofFaces (localFaces (n+1) word a (qs a))) z) →
        pred (ofFaces (centralFaces hs (cores key))) ∨
          ∃ a, pred (ofFaces (localFaces (n+1) word a (qs a))) := by
      intro z
      refine Fin.cases (fun h => Or.inl h) (fun a h => Or.inr ⟨a,h⟩) z
    exact aux i hj'
  · rintro (h | ⟨i,hi⟩)
    · refine ⟨factorIndex hs cores word 0,?_⟩
      rw [chosen_option,Fin.cases_zero]
      exact h
    · refine ⟨factorIndex hs cores word i.succ,?_⟩
      rw [chosen_option,Fin.cases_succ]
      exact hi

/-- Filtering original indices commutes with a proved change of the
finite index bound.  The value, order and selection bit are unchanged. -/
theorem map_selected_cast {a b : ℕ} (h : a=b) (bits : ℕ)
    {α : Type*} (f : Fin b → α) :
    (((List.finRange a).filter fun i => bits.testBit i.val).map
      fun i => f (Fin.cast h i)) =
        ((List.finRange b).filter fun i => bits.testBit i.val).map f := by
  subst b
  rfl

theorem flatMap_selected_cast {a b : ℕ} (h : a=b) (bits : ℕ)
    {α : Type*} (f : Fin b → List α) :
    (((List.finRange a).filter fun i => bits.testBit i.val).flatMap
      fun i => f (Fin.cast h i)) =
        ((List.finRange b).filter fun i => bits.testBit i.val).flatMap f := by
  subst b
  rfl

theorem arity_zero (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (word : List ℕ) :
    (context hs cores word).arity[(factorIndex hs cores word 0).val]=count := by
  simpa only [Fin.cases_zero] using arity_at hs cores word 0

theorem core_option (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (word : List ℕ)
    (i : Fin ((context hs cores word).arity[(factorIndex hs cores word 0).val])) :
    (context hs cores word).option (factorIndex hs cores word 0).val i.val =
      ofFaces (centralFaces hs (cores (Fin.cast (arity_zero hs cores word) i))) := by
  let key : Fin count := Fin.cast (arity_zero hs cores word) i
  have hk : i.val < (coreFactor hs cores).size := by
    rw [coreFactor_size]
    exact key.isLt
  simp only [factorIndex_val,Fin.val_zero,ProductContext.Context.option,context,ProductContext.Context.ordered_core,
    dite_eq_left hk]
  exact coreFactor_get hs cores key

/-- Word-independent core bounds can be computed once for each distinct
original selection mask.  No original core key is identified with a
different key, even when two masks or face families happen to agree. -/
def coreSelectedMasks (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (bits : ℕ) : List ℕ :=
  ((List.finRange count).filter fun i => bits.testBit i.val).map
    fun i => facesMask (centralFaces hs (cores i))

def coreSelectedFaces (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (bits : ℕ) : DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.Faces :=
  ((Finset.univ : Finset (Fin count)).filter fun i => bits.testBit i.val).biUnion
    fun i => centralFaces hs (cores i)

/-- The runtime cache retains this array and only reads its entries.
In particular it never reconstructs a central clique set at each DAG
node or at each selected original index. -/
def factorMasks (factor : Factor) (bits : ℕ) : List ℕ :=
  ((List.finRange factor.size).filter fun i => bits.testBit i.val).map
    fun i => (factor[i.val]).mask

def factorFaces (factor : Factor) (bits : ℕ) : DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.Faces :=
  ((Finset.univ : Finset (Fin factor.size)).filter fun i => bits.testBit i.val).biUnion
    fun i => (factor[i.val]).faces

theorem factorMasks_coreFactor (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (bits : ℕ) :
    factorMasks (coreFactor hs cores) bits=coreSelectedMasks hs cores bits := by
  have hop : (fun i : Fin (coreFactor hs cores).size => ((coreFactor hs cores)[i.val]).mask) =
      fun i => facesMask (centralFaces hs (cores (Fin.cast (coreFactor_size hs cores) i))) := by
    funext i
    have h := coreFactor_get hs cores (Fin.cast (coreFactor_size hs cores) i)
    exact congrArg ProductContext.OptionData.mask h
  unfold factorMasks
  rw [hop]
  exact map_selected_cast (coreFactor_size hs cores) bits
    (fun i => facesMask (centralFaces hs (cores i)))

theorem factorFaces_coreFactor (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (bits : ℕ) :
    factorFaces (coreFactor hs cores) bits=coreSelectedFaces hs cores bits := by
  ext f
  simp only [factorFaces,coreSelectedFaces,Finset.mem_biUnion,Finset.mem_filter,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hbit,hf⟩
    refine ⟨Fin.cast (coreFactor_size hs cores) i,hbit,?_⟩
    exact (congrArg (fun opts => f ∈ opts.faces)
      (coreFactor_get hs cores (Fin.cast (coreFactor_size hs cores) i))).mp hf
  · rintro ⟨key,hbit,hf⟩
    refine ⟨Fin.cast (coreFactor_size hs cores).symm key,hbit,?_⟩
    exact (congrArg (fun opts => f ∈ opts.faces) (coreFactor_get hs cores key)).mpr hf

theorem core_selectedMasks (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (word : List ℕ)
    (selections : Array ℕ) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds.selectedMasks (context hs cores word).domain.toDomain selections
      (factorIndex hs cores word 0) =
        coreSelectedMasks hs cores (selections[0]?.getD 0) := by
  have hop : (context hs cores word).domain.option (factorIndex hs cores word 0) =
      fun i => facesMask (centralFaces hs
        (cores (Fin.cast (arity_zero hs cores word) i))) := by
    funext i
    change ((context hs cores word).option (factorIndex hs cores word 0).val i.val).mask = _
    exact congrArg ProductContext.OptionData.mask (core_option hs cores word i)
  unfold DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds.selectedMasks DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds.selected
  rw [hop]
  simpa only [factorIndex_val,Fin.val_zero,coreSelectedMasks] using
    map_selected_cast (arity_zero hs cores word) (selections[0]?.getD 0)
      (fun i => facesMask (centralFaces hs (cores i)))

theorem core_selectedFaces (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (word : List ℕ)
    (selections : Array ℕ) :
    ((DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds.selected (context hs cores word).domain.toDomain selections
      (factorIndex hs cores word 0)).toFinset.biUnion fun i =>
        (context hs cores word).domain.optionFaces (factorIndex hs cores word 0) i) =
          coreSelectedFaces hs cores (selections[0]?.getD 0) := by
  have hop : (context hs cores word).domain.optionFaces (factorIndex hs cores word 0) =
      fun i => centralFaces hs (cores (Fin.cast (arity_zero hs cores word) i)) := by
    funext i
    change ((context hs cores word).option (factorIndex hs cores word 0).val i.val).faces = _
    exact congrArg ProductContext.OptionData.faces (core_option hs cores word i)
  rw [hop]
  ext f
  simp only [DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds.selected,Finset.mem_biUnion,true_and,coreSelectedFaces,
    Finset.mem_filter,Finset.mem_univ,factorIndex_val,Fin.val_zero]
  constructor
  · rintro ⟨i,hi,hf⟩
    have hbit := (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
    exact ⟨Fin.cast (arity_zero hs cores word) i,hbit,hf⟩
  · rintro ⟨key,hbit,hf⟩
    refine ⟨Fin.cast (arity_zero hs cores word).symm key,?_,hf⟩
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _,hbit⟩)

def coreCheck (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) : Bool :=
  let data := coreFactor hs cores
  (List.finRange count).all fun key => DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding
    (data[key.val]'(by simpa only [data,coreFactor_size] using key.isLt)).mask
    (coreEdge hs (cores key))

theorem coreCheck_sound (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (hc : coreCheck hs cores=true)
    (key : Fin count) (a b : Fin 27) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (facesMask (centralFaces hs (cores key))) a b=coreEdge hs (cores key) a b := by
  have hh := List.all_eq_true.mp hc key (List.mem_finRange key)
  have he := DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding_sound hh a b
  simpa only [coreFactor_get,ofFaces] using he

theorem full_edge (c : Context) (q : DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.Choice c.domain) (a b : Fin 27) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds.full c.domain.toDomain q) a b=true ↔
      DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge c.base a b=true ∨
        ∃ j : Fin c.arity.size, DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (c.option j.val (q j).val).mask a b=true := by
  rw [DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds.full,DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge_or,Bool.or_eq_true,DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge_union]
  constructor
  · rintro (h | ⟨m,hm,he⟩)
    · exact Or.inl h
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
      exact Or.inr ⟨j,he⟩
  · rintro (h | ⟨j,hj⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩,hj⟩

theorem full_face (c : Context) (q : DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.Choice c.domain)
    (f : Finset (Fin 27)) :
    f ∈ DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.fullFaces c.domain q ↔
      f ∈ c.baseFaces ∨ ∃ j : Fin c.arity.size, f ∈ (c.option j.val (q j).val).faces := by
  rw [DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.fullFaces,Finset.mem_union,Finset.mem_biUnion]
  simp only [Finset.mem_univ,true_and]

theorem full_mask_binding (hs : (n+1)+I=27)
    (hB : n+1=16 ∨ n+1=17) (cores : Fin count → Fin I → Fin I → Bool)
    (hc : coreCheck hs cores=true) (word : List ℕ) (key : Fin count)
    (qs : Fin word.length → ℕ) (hq : validOptions word qs=true) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding
      (DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds.full (context hs cores word).domain.toDomain
        (choice hs cores word key qs hq))
      (graph hs (cores key) (outerFaces (n+1) word qs)).edge=true := by
  apply DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding_complete
  intro a b
  apply Bool.eq_iff_iff.mpr
  rw [full_edge, chosen_exists hs cores word key qs hq
    (fun opt => DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge opt.mask a b=true)]
  change (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (ownerMask hs ||| facesMask (oiiFaces (n+1) word)) a b=true ∨
    DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (facesMask (centralFaces hs (cores key))) a b=true ∨
      ∃ i, DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge (facesMask (localFaces (n+1) word i (qs i))) a b=true) ↔ _
  rw [DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge_or,Bool.or_eq_true,
    DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding_sound (owner_checked hs hB),
    coreCheck_sound hs cores hc]
  simp only [facesMask_edge,edge_outerFaces_iff]
  tauto

theorem full_faces_binding (hs : (n+1)+I=27)
    (cores : Fin count → Fin I → Fin I → Bool) (word : List ℕ) (key : Fin count)
    (qs : Fin word.length → ℕ) (hq : validOptions word qs=true) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.fullFaces (context hs cores word).domain (choice hs cores word key qs hq) =
      faces hs (cores key) (outerFaces (n+1) word qs) := by
  ext f
  rw [full_face, chosen_exists hs cores word key qs hq (fun opt => f ∈ opt.faces),
    faces_outerFaces]
  change (f ∈ oiiFaces (n+1) word ∨ f ∈ centralFaces hs (cores key) ∨
    ∃ i, f ∈ localFaces (n+1) word i (qs i)) ↔ _
  simp only [Finset.mem_union,mem_unionChoices,List.mem_finRange,true_and]
  tauto

noncomputable section
variable {R : ℝ} {C : ActualCompetitor R} (P : DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalParent.Data C)
  (hcount : C.ownerCycle.count=n+1) (hs : (n+1)+I=27) (flip : Bool)
  (cores : Fin count → Fin I → Fin I → Bool) (hcores : coreCheck hs cores=true)
  (word : List ℕ) (key : Fin count) (qs : Fin word.length → ℕ) (hq : validOptions word qs=true)
  (hcore : ∀ a b, cores key a b=true ↔ VoronoiAdjacent C.centers
    (physical P flip (innerLabel hs a)) (physical P flip (innerLabel hs b)))
  (houter : DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (physical P flip) (outerFaces (n+1) word qs) =
    (Classification.ActualOuterData.outerFaces C P.D P.L).image Subtype.val)

include P hcount flip hcores hcore houter in
theorem actual_admissible :
    DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.Admissible (n+1)
      (DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds.full (context hs cores word).domain.toDomain
        (choice hs cores word key qs hq))
      (DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.fullFaces (context hs cores word).domain
        (choice hs cores word key qs hq)) := by
  rw [full_faces_binding]
  apply DiskCovering.N27.Lower.Residual.PhaseClosure.ActualFiniteDispatch.actual_admissible P hcount hs flip (cores key)
    (outerFaces (n+1) word qs) hcore houter
  exact full_mask_binding hs (by simpa only [hcount] using P.hcount)
    cores hcores word key qs hq

include P hcount flip hcores hq hcore houter in
/-- A complete checked product, with interpreted terminal exits, excludes
the same actual original state. All rejection predicates and the actual
source hit are derived inside this theorem. -/
theorem actual_closed (exits : Array ℕ)
    (leaves : Array (DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.Leaf (n+1))) (nodes : Array DiskCovering.N27.Lower.Exact.ProductDispatch.Node)
    (root : ℕ)
    (hcheck : DiskCovering.N27.Lower.Exact.ProductDispatch.check (context hs cores word).domain.arity
      (DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.checkedLeaf exits (context hs cores word).domain leaves) nodes=true)
    (hroot : DiskCovering.N27.Lower.Exact.ProductDispatch.checkRoot (context hs cores word).domain.arity nodes root=true)
    (hexits : ∀ i : Fin exits.size, DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Excluded
      (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.target (fun j : Fin (n+1) => DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label j.val) exits[i.val])) : False := by
  have ha := actual_admissible P hcount hs flip cores hcores word key qs hq hcore houter
  have owners : ownerLabel hs=(fun j : Fin (n+1) => DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.label j.val) :=
    funext (ownerLabel_canonical hs)
  apply DiskCovering.N27.Lower.Residual.PhaseClosure.ActualFiniteDispatch.mask_excludes P hcount hs flip (cores key)
    (outerFaces (n+1) word qs) hcore houter
      (DiskCovering.N27.Lower.Residual.PhaseClosure.ProductGraphBounds.full (context hs cores word).domain.toDomain
        (choice hs cores word key qs hq))
  · exact full_mask_binding hs (by simpa only [hcount] using P.hcount)
      cores hcores word key qs hq
  · rw [owners]
    intro R' C' hcount' l actual outer reverse mapping realization
    exact DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.closed exits (context hs cores word).domain leaves nodes root
      hcheck hroot hexits (choice hs cores word key qs hq) ha
      (R := R') C' hcount' actual outer reverse mapping realization

end







end DiskCovering.N27.Lower.Residual.PhaseClosure.ProductNetwork
