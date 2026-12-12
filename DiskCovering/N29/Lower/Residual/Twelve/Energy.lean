module

public import DiskCovering.N29.Lower.Residual.EnergyOrdering
public import DiskCovering.N29.Lower.Residual.Twelve.EnergyData
public import DiskCovering.N29.Lower.Residual.Bridge.RingEnergy
public import DiskCovering.N29.Lower.Residual.Twelve.Regular
meta import DiskCovering.N29.Lower.Residual.Twelve.EnergyData
meta import DiskCovering.N29.Lower.Residual.Bridge.RingEnergy
meta import DiskCovering.N29.Lower.Residual.Twelve.Regular

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow
open DiskCovering.N29.Lower.Residual.Receiver (deep offset ordered_phases realize_table shell weights)
open DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (dist_orient hand ordering orient)
open Bridge.Receiver.BridgeLeaf (Slot nextOwner ownerAt rim17)
open DiskCovering.Energy.Graph (weightedEnergy)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.Energy DiskCovering.Energy.Graph
open scoped BigOperators Classical
noncomputable section

def money (e : Rod) : ℤ := (weights.get e*graphScale:ℕ)
def kept (p : PairIndex) : ℤ := if p.1<p.2 then (terminal.getD p.1.val #[]).getD p.2.val 0 else 0
def limit : ℚ := (∑ e : Rod,(money e:ℚ))*Root.cap^2
def cert : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Certificate 85 where
  boundary := 17
  pivots := (List.range 68).reverse.map (·+17)
  input := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (graph (edgeOfFaces faceRows) money)
  output := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (graph responseEdge kept)

theorem schur_checked : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 68 cert=true := by native_decide
theorem coefficients_checked : ∀ a b : Anchor,limit+1≤
    ∑ p : PairIndex,2*(kept p:ℚ)*Bridge.Receiver.BridgeLeaf.Ring.low (Bridge.Receiver.BridgeLeaf.Ring.mode p) (Bridge.Receiver.BridgeLeaf.Ring.mask p a) (Bridge.Receiver.BridgeLeaf.Ring.mask p b) := by native_decide

private theorem exclude {z : Node→Point} {g : Anchor→ℝ} {r : ℝ} (hr : 0≤r) (hu : r≤(Root.cap:ℝ))
    (ord : OrderedAnchors (fun i => z (anchor i)) g)
    (rods : ∀ e : Rod,let p := edgeOfFaces faceRows e; sqDist (z p.1) (z p.2)≤r^2) : False := by
  have ok := schur_checked
  rw [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal_eq] at ok
  have red := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.check_sound cert ok z z (fun _ _ => rfl)
  have R : weightedEnergy responseEdge (fun p => (kept p:ℝ)) z≤
      weightedEnergy (edgeOfFaces faceRows) (fun e => (money e:ℝ)) z := by
    simpa only [cert,DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView_ofMatrix,graph_cast,networkEnergy_edgeNetwork] using red
  have upper : weightedEnergy (edgeOfFaces faceRows) (fun e => (money e:ℝ)) z≤(limit:ℝ) := by
    unfold weightedEnergy limit
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_left ((rods e).trans (pow_le_pow_left₀ hr hu 2))
    unfold money; positivity
  obtain ⟨base,phase⟩ := ordered_phases ord
  have pos : ∀ p,0≤kept p := by native_decide
  have strict := Bridge.Receiver.BridgeLeaf.Ring.whole_circle kept limit pos (fun p hp => by simp [kept,hp]) coefficients_checked
    ord.degree_one (fun i => ⟨ord.nonnegative i,ord.capped i⟩) (fun i => z (anchor i)) phase
  exact strict.not_ge (R.trans upper)

-- This table changes the handedness of the source while retaining the
-- original 39 row numbers and the directed order of the target owners.
def flipSite (f : Bool) (x : Fin 29) : Fin 29 :=
  if f=false ∨ x.val<12 then x else ownerSlot (-(Fin.ofNat 17 (x.val-12)))
def table (f : Bool) : Vector (Fin 29 × Fin 29 × Fin 29) 39 :=
  faceRows.map (fun r => (flipSite f r.1,flipSite f r.2.1,flipSite f r.2.2))
def node (f : Bool) (t : Node) : Node :=
  if ha : t.val<17 then anchor (hand f ⟨t.val,ha⟩)
  else if hb : t.val<46 then centerNode (flipSite f ⟨t.val-17,by omega⟩) else t

theorem node_anchor : ∀ f i,node f (anchor i)=anchor (hand f i) := by decide
private theorem follows : ∀ f e,∃ k,(node f (edgeOfFaces faceRows e).1,node f (edgeOfFaces faceRows e).2)=
    edgeOfFaces (table f) k := by native_decide

theorem exclude_table (f : Bool) {z : Node→Point} {g : Anchor→ℝ} {r : ℝ}
    (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) (ord : OrderedAnchors (fun i => z (anchor i)) g)
    (rods : ∀ e : Rod,let p := edgeOfFaces (table f) e; sqDist (z p.1) (z p.2)≤r^2) : False := by
  obtain ⟨G,H⟩ := ordering f _ _ ord
  apply exclude (z:=fun t => orient f (z (node f t))) (g:=G) hr hu
  · simpa only [node_anchor] using H
  · intro e
    obtain ⟨k,eq⟩ := follows f e
    dsimp only
    rw [dist_orient]
    have h := congrArg (fun p : Node × Node => sqDist (z p.1) (z p.2)) eq
    exact h.trans_le (rods k)

/-- Transform shell/deep labels by any marked-central-triangle symmetry.
The rim offset remains independent of the three internal port labels. -/
def move (neg : Bool) (phase : Fin 3) (offset : Slot) (x : Fin 29) : Fin 29 :=
  match DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.role x with
  | .inl j => DiskCovering.N29.Lower.Residual.Receiver.shell ((if neg then -j else j)+Fin.ofNat 9 (3*phase.val))
  | .inr (.inl k) => deep (((if neg then -k-1 else k)+phase : Fin 3).val)
  | .inr (.inr t) => ownerSlot (offset+t)

theorem move_inj : ∀ neg phase offset,Function.Injective (move neg phase offset) := by native_decide
theorem move_owner : ∀ neg phase offset i,move neg phase offset (ownerSlot i)=ownerSlot (offset+i) := by decide

def row (f : Bool) (i : Fin 39) : Finset (Fin 29) := Finset.univ.image (faceVertex (table f) i)
def recognized (F : FaceSet 29) : Prop := ∃ f neg : Bool,∃ phase : Fin 3,∃ offset : Slot,
  ∀ i : Fin 39,(row f i).image (move neg phase offset)∈F

theorem sample_recognized : recognized (markedFaces 0 sampleWord.get false 0) := by
  exact ⟨false,false,0,0,by native_decide⟩

/-- An original regular observed graph cannot be a rotated or reflected
copy of the first window survivor. The only comparison is between the
regenerated finite face sets; no rod or physical label is an input. -/
theorem physical {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
    {P : ShellPatch (positiveOwners d) Q D.labels.1} {hs : P.size=9}
    {W : Worded D Q hb P hs} (C : Regular W) (cover : covers n d r) (cap : r≤(Root.cap:ℝ)) :
    ¬recognized (markedFaces C.phase W.word.g W.word.flip W.word.start) := by
  rintro ⟨f,neg,phase,offset,pattern⟩
  let v := move neg phase offset
  let l : Fin 29 ↪ Fin n := ⟨C.label ∘ v,C.label.injective.comp (move_inj _ _ _)⟩
  have atOwner (i) : l (ownerSlot i)=ownerAt D hb (offset+i) := by
    change C.label (move neg phase offset (ownerSlot i))=_
    rw [move_owner,C.rim]
  have rim (i) : (l (ownerSlot i),l (ownerSlot (next i)))∈D.labels.2 := by
    rw [atOwner,atOwner,(rim17 D hb).2.2]
    exact Finset.mem_image.mpr ⟨offset+i,Finset.mem_univ _,by dsimp [nextOwner,next]; congr 2; abel⟩
  have triangles (i) : mappedTableFace (table f) l i∈D.labels.1 := by
    rw [←C.actual]
    apply Finset.mem_image.mpr
    refine ⟨_,pattern i,?_⟩
    simp [row,mappedTableFace,Finset.image_image,l,v,Function.comp_def]
  obtain ⟨z,g,ord,_,rods⟩ := realize_table D.incidences.recurs cover cap rim triangles
  exact exclude_table f cover.1 cap ord rods

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.EnergyRow
