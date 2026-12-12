module

public import DiskCovering.N29.Lower.Residual.Twelve.BaseQuadratic
public import DiskCovering.N29.Lower.Energy.SparseNetwork
public import DiskCovering.N29.Lower.Classification.NativeBridge
meta import DiskCovering.N29.Lower.Residual.Twelve.BaseQuadratic
meta import DiskCovering.N29.Lower.Energy.SparseNetwork
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.NativeBridge

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank
open DiskCovering.N29.Lower.Residual.Receiver (ordered_phases prices realize_table table)
open Bridge.Receiver.BridgeLeaf (Slot nextOwner ownerAt rim17)
open DiskCovering.Energy.Graph (weightedEnergy)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.Energy DiskCovering.Energy.Graph
open scoped BigOperators Classical
noncomputable section

abbrev FaceTable := Vector (Fin 29 × Fin 29 × Fin 29) 39
abbrev WeightRow := Vector ℕ 151
def price (w : WeightRow) (e : Rod) : ℤ := (w.get e*graphScale:ℕ)
def input (t : FaceTable) (w : WeightRow) := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (graph (edgeOfFaces t) (price w))
@[no_expose] def inputSparse (t : FaceTable) (w : WeightRow) :=
  Lower.Energy.SparseNetwork.table (List.finRange 151) (edgeOfFaces t) (price w)
@[csimp] theorem input_eq_sparse : input = inputSparse := by
  funext t w
  exact (Lower.Energy.SparseNetwork.table_eq _ (List.nodup_finRange _) (by ext e; simp) _ _).symm

def pivots := (List.range 68).reverse.map (·+17)
def responseTable (t : FaceTable) (w : WeightRow) :=
  (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runCached (n:=85) pivots (input t w)).getD #[]
def keep (a : Array (Array Int)) (p : PairIndex) : ℤ :=
  if p.1<p.2 then (a.getD p.1.val #[]).getD p.2.val 0 else 0
def budget (w : WeightRow) : ℚ := (∑ e : Rod,(price w e:ℚ))*Root.cap^2
def responseOutput (a : Array (Array Int)) :=
  DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (graph responseEdge (keep a))
@[no_expose] def responseOutputSparse (a : Array (Array Int)) :=
  Lower.Energy.SparseNetwork.table ((List.finRange 17).product (List.finRange 17)) responseEdge (keep a)
@[csimp] theorem responseOutput_eq_sparse : responseOutput = responseOutputSparse := by
  funext a
  exact (Lower.Energy.SparseNetwork.table_eq _
    ((List.nodup_finRange _).product (List.nodup_finRange _))
    (by ext p; rcases p with ⟨i,j⟩; simp) _ _).symm

def certificate (t : FaceTable) (w : WeightRow) (a : Array (Array Int)) : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Certificate 85 where
  boundary := 17
  pivots := pivots
  input := input t w
  output := responseOutput a

def upperPairs17 : Array PairIndex :=
  ((List.finRange 17).flatMap fun i =>
    ((List.finRange 17).filter fun j => decide (i < j)).map fun j => (i, j)).toArray

theorem upperPairs17_nodup : upperPairs17.toList.Nodup := by native_decide
theorem upperPairs17_mem : ∀ p : PairIndex, p ∈ upperPairs17.toList ↔ p.1 < p.2 := by native_decide

theorem list_foldl_add {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun s x => s + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, add_assoc]

theorem upperPairs17_sum (g : PairIndex → ℤ) (hzero : ∀ p : PairIndex, ¬p.1 < p.2 → g p = 0) :
    (upperPairs17.toList.map g).sum = ∑ p : PairIndex, g p := by
  rw [← List.sum_toFinset g upperPairs17_nodup]
  set U := upperPairs17.toList.toFinset
  apply Finset.sum_subset (Finset.subset_univ U)
  intro p _ hp
  exact hzero p (fun hlt => hp (List.mem_toFinset.mpr ((upperPairs17_mem p).mpr hlt)))

def quadEntries17 (a : Array (Array Int)) : Array (Nat × Nat × Int × Int × Int) :=
  upperPairs17.map fun p =>
    let k := (a.getD p.1.val #[]).getD p.2.val 0
    let pr := Bridge.Receiver.BridgeLeaf.Ring.prices.get (Bridge.Receiver.BridgeLeaf.Ring.mode p)
    (p.1.val, p.2.val, 2 * k * pr.get 0, 2 * k * pr.get 1, 2 * k * pr.get 2)

@[no_expose] def positivityNative17 (a : Array (Array Int)) : Bool :=
  Lower.NativeKernel.Simplex.allRangeFrom 0 17 fun i =>
    Lower.NativeKernel.Simplex.allRangeFrom (i + 1) (16 - i) fun j =>
      decide (0 ≤ (a.getD i #[]).getD j 0)

theorem positivityNative17_eq (a : Array (Array Int)) :
    positivityNative17 a = decide (∀ p : PairIndex, 0 ≤ keep a p) := by
  apply Bool.eq_iff_iff.mpr
  unfold positivityNative17
  rw [decide_eq_true_eq, Lower.Classification.NativeBridge.allRangeFrom_eq_true]
  constructor
  · intro h p
    unfold keep
    by_cases hlt : p.1 < p.2
    · have hlt' : p.1.val < p.2.val := hlt
      rw [ite_eq_left hlt]
      have h1 := h p.1.val (Nat.zero_le _) (by omega)
      rw [Lower.Classification.NativeBridge.allRangeFrom_eq_true] at h1
      exact of_decide_eq_true (h1 p.2.val (by omega) (by omega))
    · rw [ite_eq_right hlt]
  · intro h i _ hi
    rw [Lower.Classification.NativeBridge.allRangeFrom_eq_true]
    intro j hj1 hj2
    have hp := h (⟨i, by omega⟩, ⟨j, by omega⟩)
    have hlt : (⟨i, by omega⟩ : Anchor) < ⟨j, by omega⟩ := by show i < j; omega
    simp only [keep, hlt, ite_true] at hp
    exact decide_eq_true hp

private theorem quadEntries17_foldl_eq (a : Array (Array Int)) (u v : Anchor) :
    (((quadEntries17 a).foldl (fun s (i, j, v0, v1, v2) =>
      let c := (if i ≤ u.val && u.val < j then 1 else 0) + (if i ≤ v.val && v.val < j then 1 else 0)
      s + (if c == 0 then v0 else if c == 1 then v1 else v2)) 0 : ℤ) : ℚ) / Bridge.Receiver.BridgeLeaf.Ring.grid =
    ∑ p : PairIndex, 2 * (keep a p : ℚ) * Bridge.Receiver.BridgeLeaf.Ring.low (Bridge.Receiver.BridgeLeaf.Ring.mode p) (Bridge.Receiver.BridgeLeaf.Ring.mask p u) (Bridge.Receiver.BridgeLeaf.Ring.mask p v) := by
  rw [← Array.foldl_toList, quadEntries17, Array.toList_map, List.foldl_map]
  rw [list_foldl_add upperPairs17.toList, zero_add]
  have hmap : upperPairs17.toList.map (fun p =>
      let k := (a.getD p.1.val #[]).getD p.2.val 0
      let pr := Bridge.Receiver.BridgeLeaf.Ring.prices.get (Bridge.Receiver.BridgeLeaf.Ring.mode p)
      let c := (if p.1.val ≤ u.val && u.val < p.2.val then 1 else 0) +
               (if p.1.val ≤ v.val && v.val < p.2.val then 1 else 0)
      if c == 0 then 2 * k * pr.get 0 else if c == 1 then 2 * k * pr.get 1 else 2 * k * pr.get 2) =
      upperPairs17.toList.map (fun p =>
        2 * keep a p * (Bridge.Receiver.BridgeLeaf.Ring.prices.get (Bridge.Receiver.BridgeLeaf.Ring.mode p)).get (Bridge.Receiver.BridgeLeaf.Ring.idx (Bridge.Receiver.BridgeLeaf.Ring.mask p u) (Bridge.Receiver.BridgeLeaf.Ring.mask p v))) := by
    apply List.map_congr_left
    intro p hp
    have hlt : p.1 < p.2 := (upperPairs17_mem p).mp hp
    have hkeep : keep a p = (a.getD p.1.val #[]).getD p.2.val 0 := by simp [keep, hlt]
    rw [hkeep]
    have hb1 : (p.1.val ≤ u.val && u.val < p.2.val) = Bridge.Receiver.BridgeLeaf.Ring.mask p u := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bridge.Receiver.BridgeLeaf.Ring.mask, Bool.and_eq_true, decide_eq_true_eq, Fin.le_def, Fin.lt_def]
    have hb2 : (p.1.val ≤ v.val && v.val < p.2.val) = Bridge.Receiver.BridgeLeaf.Ring.mask p v := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bridge.Receiver.BridgeLeaf.Ring.mask, Bool.and_eq_true, decide_eq_true_eq, Fin.le_def, Fin.lt_def]
    rw [hb1, hb2]
    cases Bridge.Receiver.BridgeLeaf.Ring.mask p u <;> cases Bridge.Receiver.BridgeLeaf.Ring.mask p v <;> rfl
  rw [hmap, upperPairs17_sum _ (fun p hp => by simp [keep, hp]), Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold Bridge.Receiver.BridgeLeaf.Ring.low; push_cast; ring

@[no_expose] def quadraticOnlyNative17 (a : Array (Array Int)) (limit : ℚ) : Bool :=
  Lower.NativeKernel.Simplex.checkSymInt2 17 (quadEntries17 a)
    ⌈(limit + 1) * Bridge.Receiver.BridgeLeaf.Ring.grid⌉

theorem quadraticOnlyNative17_eq (a : Array (Array Int)) (limit : ℚ) :
    quadraticOnlyNative17 a limit =
      decide (∀ u v : Anchor, limit + 1 ≤
        ∑ p : PairIndex, 2 * (keep a p : ℚ) * Bridge.Receiver.BridgeLeaf.Ring.low (Bridge.Receiver.BridgeLeaf.Ring.mode p) (Bridge.Receiver.BridgeLeaf.Ring.mask p u) (Bridge.Receiver.BridgeLeaf.Ring.mask p v)) := by
  apply Bool.eq_iff_iff.mpr
  unfold quadraticOnlyNative17
  rw [decide_eq_true_eq, Lower.Classification.NativeBridge.checkSymInt2_iff]
  have hgrid : (0 : ℚ) < Bridge.Receiver.BridgeLeaf.Ring.grid := by norm_num [Bridge.Receiver.BridgeLeaf.Ring.grid]
  refine forall₂_congr fun u v => ?_
  rw [← quadEntries17_foldl_eq a u v, le_div_iff₀ hgrid, Int.ceil_le]

def costStatus (a : Array (Array Int)) (limit : ℚ) : Bool :=
  decide ((∀ p,0≤keep a p) ∧ ∀ i j : Anchor,limit+1≤
    ∑ p : PairIndex,2*(keep a p:ℚ)*Bridge.Receiver.BridgeLeaf.Ring.low (Bridge.Receiver.BridgeLeaf.Ring.mode p) (Bridge.Receiver.BridgeLeaf.Ring.mask p i) (Bridge.Receiver.BridgeLeaf.Ring.mask p j))

@[no_expose] def costStatusNative (a : Array (Array Int)) (limit : ℚ) : Bool :=
  positivityNative17 a && quadraticOnlyNative17 a limit

@[csimp] theorem costStatus_eq_native : costStatus = costStatusNative := by
  funext a limit
  apply Bool.eq_iff_iff.mpr
  unfold costStatus costStatusNative
  rw [Bool.and_eq_true, positivityNative17_eq, quadraticOnlyNative17_eq]
  simp [decide_eq_true_eq]

def quadratic (t : FaceTable) (w : WeightRow) : Bool :=
  let a := responseTable t w
  DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 68 (certificate t w a) && costStatus a (budget w)

private theorem costStatus_sound (a : Array (Array Int)) (limit : ℚ) (ok : costStatus a limit=true) :
    (∀ p,0≤keep a p) ∧ ∀ i j : Anchor,limit+1≤
      ∑ p : PairIndex,2*(keep a p:ℚ)*Bridge.Receiver.BridgeLeaf.Ring.low (Bridge.Receiver.BridgeLeaf.Ring.mode p) (Bridge.Receiver.BridgeLeaf.Ring.mask p i) (Bridge.Receiver.BridgeLeaf.Ring.mask p j) := by
  unfold costStatus at ok
  exact of_decide_eq_true ok

attribute [local irreducible] responseTable

/-- Upper bound at the projected 17 anchors for arbitrary original
151 rod prices. One verified 68-pivot reduction can be consumed by
any independently proved angular price. -/
theorem paid (t : FaceTable) (w : WeightRow)
    (schur : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 68 (certificate t w (responseTable t w))=true)
    {z : Node→Point} {r : ℝ} (hr : 0≤r) (hu : r≤(Root.cap:ℝ))
    (rods : ∀ e : Rod,let p := edgeOfFaces t e;sqDist (z p.1) (z p.2)≤r^2) :
    weightedEnergy responseEdge (fun p => (keep (responseTable t w) p:ℝ)) z≤(budget w:ℝ) := by
  let a := responseTable t w
  rw [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal_eq] at schur
  have red := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.check_sound (certificate t w a) schur z z (fun _ _ => rfl)
  have R : weightedEnergy responseEdge (fun p => (keep a p:ℝ)) z≤
      weightedEnergy (edgeOfFaces t) (fun e => (price w e:ℝ)) z := by
    simpa only [certificate,input,responseOutput,DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView_ofMatrix,graph_cast,networkEnergy_edgeNetwork] using red
  have top : weightedEnergy (edgeOfFaces t) (fun e => (price w e:ℝ)) z≤(budget w:ℝ) := by
    unfold weightedEnergy budget
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_left ((rods e).trans (pow_le_pow_left₀ hr hu 2))
    unfold price; positivity
  exact R.trans top

/-- A single source-selected weight row checks its actual rounded integer
pivots and every quadratic simplex coefficient on its actual 39 triangles. -/
theorem quadratic_sound (t : FaceTable) (w : WeightRow) (ok : quadratic t w=true)
    {z : Node→Point} {g : Anchor→ℝ} {r : ℝ} (hr : 0≤r) (hu : r≤(Root.cap:ℝ))
    (H : OrderedAnchors (fun i => z (anchor i)) g)
    (rods : ∀ e : Rod,let p := edgeOfFaces t e; sqDist (z p.1) (z p.2)≤r^2) : False := by
  let a := responseTable t w
  unfold quadratic at ok
  change (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 68 (certificate t w a) && costStatus a (budget w))=true at ok
  obtain ⟨schur,angles⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨positive,coeff⟩ := costStatus_sound a (budget w) angles
  have expense := paid t w schur hr hu rods
  obtain ⟨base,phase⟩ := ordered_phases H
  have pay := Bridge.Receiver.BridgeLeaf.Ring.whole_circle (keep a) (budget w) positive (fun p hp => by simp [keep,hp]) coeff
    H.degree_one (fun i => ⟨H.nonnegative i,H.capped i⟩) (fun i => z (anchor i)) phase
  exact pay.not_ge expense

def reflectTable (f : Bool) (t : FaceTable) : FaceTable :=
  t.map (fun r => (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.flipSite f r.1,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.flipSite f r.2.1,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.flipSite f r.2.2))
def verticesAt (t : FaceTable) (j : Fin 39) : Finset (Fin 29) := Finset.univ.image (faceVertex t j)

private theorem reflect_vertex (f : Bool) (t : FaceTable) (j : Fin 39) (i : Fin 3) :
    faceVertex (reflectTable f t) j i=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.flipSite f (faceVertex t j i) := by
  have access : (reflectTable f t).get j=
      (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.flipSite f (t.get j).1, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.flipSite f (t.get j).2.1, DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.flipSite f (t.get j).2.2) := by
    change (t.map _)[j.val]=_
    exact Vector.getElem_map _ j.isLt
  unfold faceVertex
  rw [access]
  split <;> first | rfl | (split <;> rfl)
private theorem center_node : ∀ f i,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.node f (centerNode i)=centerNode (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.flipSite f i) := by decide
private theorem face_node : ∀ f i,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.node f (faceNode i)=faceNode i := by decide
private theorem end_links : ∀ f (e : Rod),117≤e.val → ∃ k : Rod,117≤k.val ∧
    (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.node f (edgeOfFaces DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.faceRows e).1,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.node f (edgeOfFaces DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.faceRows e).2)=
    edgeOfFaces DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.faceRows k := by native_decide
private theorem links (f : Bool) (t : FaceTable) (e : Rod) :
    ∃ k : Rod,(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.node f (edgeOfFaces t e).1,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.node f (edgeOfFaces t e).2)=edgeOfFaces (reflectTable f t) k := by
  by_cases h : e.val<117
  · exact ⟨e,by simp only [edgeOfFaces,dite_eq_left h,center_node,face_node,reflect_vertex]⟩
  · have fixed (a : FaceTable) (i : Rod) (hi : 117≤ i.val) :
        edgeOfFaces a i=edgeOfFaces DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.faceRows i := by simp only [edgeOfFaces,dite_eq_right (not_lt.mpr hi)]
    obtain ⟨k,hk,p⟩ := end_links f e (not_lt.mp h)
    exact ⟨k,by rw [fixed t e (not_lt.mp h),fixed _ k hk]; exact p⟩

/-- Reorder and, when necessary, reflect the actual disk. Every priced
source table then has one physical position for every one of its nodes. -/
theorem placed {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17} {g : Fin 9→ℕ}
    (K : CanonicalDisk D hb g) (t : FaceTable)
    (row : ∀ i,verticesAt t i∈sourceGraph (wordAt g K.symmetry))
    (cover : covers n d r) (hu : r≤(Root.cap:ℝ)) :
    ∃ z : Node→Point,∃ G : Anchor→ℝ,OrderedAnchors (fun i => z (anchor i)) G ∧
      ∀ e : Rod,let p := edgeOfFaces t e;sqDist (z p.1) (z p.2)≤r^2 := by
  let f := K.symmetry.1
  let l : Fin 29 ↪ Fin n := ⟨K.label ∘ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.flipSite f,K.label.injective.comp (flip_bijective f)⟩
  have owners (i : Slot) : l (ownerSlot i)=ownerAt D hb (K.shift+i) := by
    change K.label (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.flipSite f (ownerSlot i))=_
    rw [flipped_owner,K.rim]
    congr 1
    change outerAt f K.shift (if f then -i else i)=_
    cases f <;> simp [outerAt,sub_eq_add_neg]
  have rim (i) : (l (ownerSlot i),l (ownerSlot (next i)))∈D.labels.2 := by
    rw [owners,owners,(rim17 D hb).2.2]
    exact Finset.mem_image.mpr ⟨K.shift+i,Finset.mem_univ _,by dsimp [nextOwner,next]; congr 2; abel⟩
  have invol : ∀ f i,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.flipSite f (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.flipSite f i)=i := by decide
  have physical (i) : mappedTableFace (reflectTable f t) l i∈D.labels.1 := by
    unfold mappedTableFace
    have eq : (fun k => l (faceVertex (reflectTable f t) i k))=K.label ∘ faceVertex t i := by
      funext k
      change K.label (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.flipSite f (faceVertex (reflectTable f t) i k))=K.label (faceVertex t i k)
      rw [reflect_vertex, invol]
    rw [eq]
    simpa only [verticesAt, Finset.image_image] using K.faces _ (row i)
  obtain ⟨z,G,ord,_,rods⟩ := realize_table D.incidences.recurs cover hu rim physical
  obtain ⟨g',H⟩ := DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.ordering f _ _ ord
  refine ⟨fun k => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (z (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.node f k)),g',?_,fun e => ?_⟩
  · simpa only [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow.node_anchor] using H
  · obtain ⟨k,eq⟩ := links f t e
    dsimp only
    rw [DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient]
    have first := congrArg Prod.fst eq
    have second := congrArg Prod.snd eq
    dsimp only at first second
    rw [first, second]
    exact rods k

/-- Realize an arbitrary table on the original canonical disk with its
specified handedness. Each price is charged on the original physical
rod of that face or boundary handover. -/
theorem canonical_exclude {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=17} {g : Fin 9→ℕ}
    (K : CanonicalDisk D hb g) (t : FaceTable) (w : WeightRow)
    (row : ∀ i,verticesAt t i∈sourceGraph (wordAt g K.symmetry))
    (ok : quadratic t w=true) (cover : covers n d r) (hu : r≤(Root.cap:ℝ)) : False := by
  obtain ⟨z,G,ord,rods⟩ := placed K t row cover hu
  exact quadratic_sound t w ok cover.1 hu ord rods

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank
