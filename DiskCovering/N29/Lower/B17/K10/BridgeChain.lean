module

public import DiskCovering.N29.Lower.B17.K10.BridgeEars
public import DiskCovering.N29.Lower.Residual.Bridge.Run
meta import DiskCovering.N29.Lower.B17.K10.BridgeEars
meta import DiskCovering.N29.Lower.Residual.Bridge.Run

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeChain
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim positiveOwners rimEdges)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def next2 (i : Slot) := nextOwner (nextOwner i)
def stepsFrom (s : Finset Slot) (i : Slot) : Finset (Finset Slot) :=
  if nextOwner i∈s then {{i,nextOwner i}} else if next2 i∈s then {{i,next2 i}} else ∅
def sides (s : Finset Slot) := s.biUnion (stepsFrom s)
def windowCode (a : Slot) (s : Finset (Fin 6)) :=
  s.image (fun j : Fin 6 => a+(⟨j.val,by have := j.isLt;omega⟩:Slot))

/-- Every realized path of two through five original rim advances has one
or two original advances per SOO base. Endpoints, missing tips, and the
number of actually skipped original rim vertices are retained. -/
def finish (a : Slot) (t : Fin 6) := a+(⟨t.val,by omega⟩:Slot)
def Fits (s : Finset Slot) (a : Slot) (t : Fin 6) : Prop :=
  2≤t.val ∧ a∈s ∧ finish a t∈s ∧
    s⊆window a t.val ∧ (window a t.val \ s).card+s.card=t.val+1 ∧
    (window a t.val \ s).card≤2 ∧
    (∀ j∈window a t.val \ s,prevOwner j∈s ∧ nextOwner j∈s) ∧
    ∀ j∈s,((sides s).filter (fun e => j∈e)).card=if j=a ∨ j=finish a t then 1 else 2
instance (s : Finset Slot) (a : Slot) (t : Fin 6) : Decidable (Fits s a t) := by unfold Fits;infer_instance
def Shape (s : Finset Slot) : Prop := ∃ a : Slot,∃ t : Fin 6,Fits s a t
instance (s : Finset Slot) : Decidable (Shape s) := by unfold Shape;infer_instance

theorem finite : ∀ a : Slot,∀ c : Finset (Fin 6),
    let s := windowCode a c
    3≤s.card → (sides s).card+1≤s.card ∧ (s.card≤(sides s).card+1 → Shape s) := by native_decide

private theorem localized : ∀ i j : Slot,steps i j≤5 →
    ∃ k : Fin 6,i+(⟨k.val,by omega⟩:Slot)=j := by native_decide

theorem bound {s : Finset Slot} (sz : 3≤s.card) (a : Slot) (loc : ∀ i∈s,steps a i≤5) :
    (sides s).card+1≤s.card ∧ (s.card≤(sides s).card+1 → Shape s) := by
  let c : Finset (Fin 6) := Finset.univ.filter (fun k : Fin 6 => a+(⟨k.val,by omega⟩:Slot)∈s)
  have eq : windowCode a c=s := by
    ext i
    constructor
    · intro h;obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hk).2
    · intro h;obtain ⟨k,e⟩ := localized a i (loc i h)
      exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm ▸ h⟩,e⟩
  have check := finite a c
  dsimp only at check
  rw [eq] at check
  exact check sz

def siteFace (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (z : Fin n) (e : Finset Slot) :=
  insert z (e.image (ownerAt D hb))

private theorem no_middle (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    {z : Fin n} (out : z∉positiveOwners d) {i : Slot} (left : i∈ownerSlots D hb z)
    (chord : ownerAt D hb (next2 i)∈neighbors D.labels.1 (ownerAt D hb i)) :
    nextOwner i∉ownerSlots D hb z := by
  let o := ownerAt D hb
  have own (j : Slot) : o j∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have rim (j : Slot) : o (nextOwner j)∈neighbors D.labels.1 (o j) := mem_neighbors.mpr
    ((D.incidences.recurs.filled_labels (by omega)).rim_subset (rim_edge D hb j))
  let e : Finset (Fin n) := {o i,o (nextOwner i)}
  have distinct : o i ≠ o (nextOwner i) :=
    (rim17 D hb).1.ne ((by decide : ∀ j : Slot,j≠nextOwner j) i)
  have sz : e.card=2 := by simp [e, distinct]
  have ear := original_three D (rim i) (rim (nextOwner i)) (neighbor_symm chord)
  intro h
  have leaf := original_three D (show o i∈neighbors D.labels.1 z from (Finset.mem_filter.mp left).2)
    (rim i) (neighbor_symm (Finset.mem_filter.mp h).2)
  let F := D.labels.1.filter (fun f => e⊆f)
  have into : e⊆({z,o i,o (nextOwner i)}:Finset (Fin n)) := by simp [e]
  have count := D.incidences.recurs.edge_incidence leaf into sz
  change F.card=(if e∈rimEdges D.labels.2 then 1 else 2) at count
  rw [ite_eq_left (rim_edge D hb i)] at count
  have equal := Finset.card_le_one.mp count.le _ (Finset.mem_filter.mpr ⟨leaf,into⟩) _
    (Finset.mem_filter.mpr ⟨ear,by simp [e,Finset.insert_subset_iff]⟩)
  have full : ({o i,o (nextOwner i),o (next2 i)}:Finset (Fin n))⊆positiveOwners d := by
    simp [Finset.insert_subset_iff,own]
  exact out (full (equal ▸ (by simp : z∈({z,o i,o (nextOwner i)}:Finset (Fin n)))))

private theorem forward (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    {z : Fin n} (out : z∉positiveOwners d) {i j : Slot}
    (hi : i∈ownerSlots D hb z) (hj : j∈ownerSlots D hb z)
    (adj : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i))
    (hop : j=nextOwner i ∨ j=next2 i) :
    ({i,j}:Finset Slot)∈sides (ownerSlots D hb z) := by
  apply Finset.mem_biUnion.mpr
  refine ⟨i,hi,?_⟩
  rcases hop with rfl|rfl
  · simp [stepsFrom,hj]
  · simp [stepsFrom,hj,no_middle D hb out hi adj]

/-- Every SOO base in this star is a consecutive surviving pair in its
original forward owner window. A two-step edge bypasses a genuine rim ear. -/
theorem subset (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    {z : Fin n} (out : z∉positiveOwners d) (short : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb) :
    sideFaces D.labels.1 (positiveOwners d) z⊆(sides (ownerSlots D hb z)).image (siteFace D hb z) := by
  let o := ownerAt D hb
  have name {v : Fin n} (vm : v∈positiveOwners d) : ∃ i : Slot,o i=v := by
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp ((rim17 D hb).2.1.symm ▸ vm);exact ⟨i,e⟩
  intro f hf
  obtain ⟨real',zf,owners⟩ := Finset.mem_filter.mp hf
  have siz : (f.erase z).card=2 := by rw [Finset.card_erase_of_mem zf,(D.incidences.faces f real').1]
  obtain ⟨x,y,xy,hxy⟩ := Finset.card_eq_two.mp siz
  have xm : x∈f.erase z := hxy.symm ▸ (by simp : x∈({x,y}:Finset (Fin n)))
  have ym : y∈f.erase z := hxy.symm ▸ (by simp : y∈({x,y}:Finset (Fin n)))
  obtain ⟨i,rfl⟩ := name (owners xm)
  obtain ⟨j,rfl⟩ := name (owners ym)
  have ix := Finset.mem_erase.mp xm
  have jy := Finset.mem_erase.mp ym
  have hi : i∈ownerSlots D hb z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    adjacent_of_face real' ix.1.symm zf ix.2⟩
  have hj : j∈ownerSlots D hb z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    adjacent_of_face real' jy.1.symm zf jy.2⟩
  have adj := adjacent_of_face real' xy ix.2 jy.2
  have ne : i≠j := fun e => xy (congrArg o e)
  have ds := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.keys.2 i j ne (short i j adj)
  have link : ({i,j}:Finset Slot)∈sides (ownerSlots D hb z) := by
    rcases ds with e|e|e|e
    · exact forward D hb out hi hj adj (Or.inl e)
    · simpa only [Finset.pair_comm j i] using forward D hb out hj hi (neighbor_symm adj) (Or.inl e)
    · exact forward D hb out hi hj adj (Or.inr e)
    · simpa only [Finset.pair_comm j i] using forward D hb out hj hi (neighbor_symm adj) (Or.inr e)
  apply Finset.mem_image.mpr
  refine ⟨{i,j},link,?_⟩
  simpa [siteFace,o,hxy] using (Finset.insert_erase zf : insert z (f.erase z)=f)

/-- The two true parent triangles occupy the two ends of the retained owner
sequence. An internal owner would already have two SOO faces on its z-edge. -/
private theorem endpoint (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    {z p : Fin n} (out : z∉positiveOwners d) (pout : p∉positiveOwners d) (pz : p≠z)
    {a : Slot} {t : Fin 6} (h : Fits (ownerSlots D hb z) a t)
    (cover : sideFaces D.labels.1 (positiveOwners d) z=(sides (ownerSlots D hb z)).image (siteFace D hb z))
    {j : Slot} (face : ({z,p,ownerAt D hb j}:Finset (Fin n))∈D.labels.1) : j=a ∨ j=finish a t := by
  let o := ownerAt D hb
  let s := ownerSlots D hb z
  let e : Finset (Fin n) := {z,o j}
  let fan := (sides s).filter (fun v => j∈v)
  let outer := ({z,p,o j}:Finset (Fin n))
  let rows := D.labels.1.filter (fun f => e⊆f)
  have own (k : Slot) : o k∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have zj : z≠o j := fun eq => out (eq.symm ▸ own j)
  have js : j∈s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,adjacent_of_face face zj (by simp) (by simp)⟩
  have en : e⊆outer := by simp [e,outer,Finset.insert_subset_iff]
  have cnt := D.incidences.recurs.edge_incidence face en (show e.card=2 by simp [e,zj])
  change rows.card=(if e∈rimEdges D.labels.2 then 1 else 2) at cnt
  have cn : rows.card≤2 := by rw [cnt];split_ifs <;> decide
  have inj : Function.Injective (siteFace D hb z) := by
    intro u v eq
    apply Finset.image_injective (rim17 D hb).1
    have absent (u : Finset Slot) : z∉u.image o := by
      intro hit
      obtain ⟨k,_,eq⟩ := Finset.mem_image.mp hit
      exact out (eq ▸ own k)
    have drop := congrArg (fun f : Finset (Fin n) => f.erase z) eq
    change (insert z (u.image o)).erase z = (insert z (v.image o)).erase z at drop
    rwa [Finset.erase_insert (absent u), Finset.erase_insert (absent v)] at drop
  let S := fan.image (siteFace D hb z)
  have sub : S⊆rows := by
    intro f mem
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨real',jv⟩ := Finset.mem_filter.mp hv
    have yes : siteFace D hb z v∈sideFaces D.labels.1 (positiveOwners d) z :=
      cover.symm ▸ Finset.mem_image_of_mem _ real'
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp yes).1,?_⟩
    simpa [e,siteFace,Finset.insert_subset_iff] using
      (show o j∈insert z (v.image o) from Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ jv))
  have abs : outer∉S := by
    intro m
    obtain ⟨v,_,eq⟩ := Finset.mem_image.mp m
    have pm : p∈siteFace D hb z v := eq.symm ▸ (by simp [outer])
    obtain ⟨k,_,ek⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp pm).resolve_left pz)
    exact pout (ek ▸ own k)
  have num := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨face,en⟩,sub⟩ :
    insert outer S⊆rows)
  rw [Finset.card_insert_of_notMem abs,show S.card=fan.card from Finset.card_image_of_injective fan inj] at num
  by_contra bad
  have inner := h.2.2.2.2.2.2.2 j js
  rw [ite_eq_right bad] at inner
  change fan.card=2 at inner
  omega

def Chart (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (z p : Fin n) : Prop :=
  let s := ownerSlots D hb z
  ∃ a : Slot,∃ t : Fin 6,Fits s a t ∧
    sideFaces D.labels.1 (positiveOwners d) z=(sides s).image (siteFace D hb z) ∧
    ({z,p,ownerAt D hb a}:Finset (Fin n))∈D.labels.1 ∧
    ({z,p,ownerAt D hb (finish a t)}:Finset (Fin n))∈D.labels.1

theorem original (D : PhysicalDiagram d mark r) (A : Autonomous d mark r D.labels Q)
    {z p : Fin n} (alone : rest (positiveOwners d) Q={z})
    (parent : Q.filter (fun i => i∈neighbors D.labels.1 z)={p})
    (hb : (positiveOwners d).card=17) (hc : covers n d r) (cap : r≤(Root.cap:ℝ))
    (short : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeEars.short D hb) : Chart D hb z p := by
  let O := positiveOwners d
  let s := ownerSlots D hb z
  let N := neighbors D.labels.1 z
  let V := O.filter (fun j => j∈N)
  have xr : z∈rest O Q := alone.symm ▸ Finset.mem_singleton_self z
  have out : z∉O := fun h => (Finset.mem_sdiff.mp xr).2 (Finset.mem_union_right _ h)
  have pp := Finset.mem_filter.mp (parent.symm ▸ Finset.mem_singleton_self p)
  have pv : p∉V := fun h => Finset.disjoint_left.mp A.nonowners pp.1 (Finset.mem_filter.mp h).1
  have eq : N=insert p V := by
    ext i
    constructor
    · intro hi
      rcases site_cases z alone i with iq|io|rfl
      · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (parent ▸ Finset.mem_filter.mpr ⟨iq,hi⟩)))
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨io,hi⟩)
      · exact (not_self _ _ hi).elim
    · intro h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact pp.2
      · exact (Finset.mem_filter.mp h).2
  have num : V.card=s.card := by
    change ((positiveOwners d).filter _).card=_
    rw [←original_image D hb z,Finset.card_image_of_injective _ (rim17 D hb).1]
  have deg : N.card=s.card+1 := by rw [eq,Finset.card_insert_of_notMem pv,num]
  have sz := (three_owners_two_sides A alone).1
  change 3≤V.card at sz;rw [num] at sz
  have fan := (parent_faces A alone parent).2.1
  change (sideFaces D.labels.1 O z).card+2=N.card at fan
  have sub : sideFaces D.labels.1 O z ⊆ (sides s).image (siteFace D hb z) :=
    subset D hb out short
  obtain ⟨a,loc⟩ := six_consecutive D hb hc cap z
  obtain ⟨upper,sh⟩ := bound (s:=s) sz a loc
  have cs := Finset.card_le_card sub
  have ci : ((sides s).image (siteFace D hb z)).card≤(sides s).card := Finset.card_image_le
  obtain ⟨a,t,fit⟩ := sh (by omega)
  have cover := Finset.eq_of_subset_of_card_le sub (by omega)
  refine ⟨a,t,fit,cover,?_⟩
  have pout : p∉positiveOwners d := Finset.disjoint_left.mp A.nonowners pp.1
  have pz : p≠z := fun eq => not_self _ _ (eq ▸ pp.2)
  obtain ⟨x,xo,y,yo,ne,fx,fy⟩ := (parent_faces A alone parent).2.2
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ((rim17 D hb).2.1.symm ▸ xo)
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ((rim17 D hb).2.1.symm ▸ yo)
  have left := endpoint D hb out pout pz fit cover fx
  have right := endpoint D hb out pout pz fit cover fy
  rcases left with rfl|li <;> rcases right with rfl|rj
  · exact (ne rfl).elim
  · exact ⟨fx,rj ▸ fy⟩
  · exact ⟨fy,li ▸ fx⟩
  · exact (ne (congrArg (ownerAt D hb) (li.trans rj.symm))).elim

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.BridgeChain
