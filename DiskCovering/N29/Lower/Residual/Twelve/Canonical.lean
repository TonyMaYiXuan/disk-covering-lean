module

public import DiskCovering.N29.Lower.Residual.Twelve.Source
meta import DiskCovering.N29.Lower.Residual.Twelve.Source

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
open DiskCovering.N29.Lower.Residual.Receiver (deep outer realize_table table)
open Bridge.Receiver.BridgeLeaf (Slot nextOwner ownerAt rim17)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00
open scoped BigOperators Classical Fin.NatCast
noncomputable section

abbrev Sym := Bool × Fin 3
def port (a : Sym) : Fin 9 := ((3*a.2.val:ℕ):Fin 9)
def action (a : Sym) (j : Fin 9) := port a+(if a.1 then -j else j)
def wordAt (g : Fin 9→ℕ) (a : Sym) (j : Fin 9) := g (action a j)
def startAt (g : Fin 9→ℕ) (a : Sym) : Slot :=
  «prefix» g (port a)+(if a.1 then (g (port a):Slot) else 0)
def labelAt (a : Sym) (o : Slot) (j : Fin 29) :=
  EnergyRow.move a.1 a.2 o (EnergyRow.flipSite a.1 j)
def outerAt (neg : Bool) (o i : Slot) := if neg then o-i else o+i
def sideAt (neg : Bool) (o i : Slot) := if neg then o-i-1 else o+i
def edgeAt (a : Sym) (j : Fin 9) := if a.1 then action a j-1 else action a j

private theorem action_bijective : ∀ a,Function.Bijective (action a) := by decide
theorem flip_bijective : ∀ f,Function.Injective (EnergyRow.flipSite f) := by decide
private theorem label_owner : ∀ a o i,labelAt a o (ownerSlot i)=ownerSlot (outerAt a.1 o i) := by decide
private theorem core_fixed : ∀ a o,DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.fixedCore.image (fun x => x.image (labelAt a o))=DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.fixedCore := by native_decide
private theorem side_hand : ∀ a o j k,(centerSide j k).image (labelAt a o)=
    centerSide (action a j) (sideAt a.1 o k) := by native_decide
private theorem edge_hand : ∀ a o j k,(centerEdge j k).image (labelAt a o)=
    centerEdge (edgeAt a j) (outerAt a.1 o k) := by native_decide

theorem wordAt_mass (g : Fin 9→ℕ) (a : Sym) : (∑ j,wordAt g a j)=∑ j,g j :=
  Equiv.sum_comp (Equiv.ofBijective _ (action_bijective a)) g

private theorem walk_prefix (g : Fin 9→ℕ) (mass : ∑ j,g j=17) (a : Sym) (j : Fin 9) :
    (if a.1 then startAt g a-«prefix» (wordAt g a) j else startAt g a+«prefix» (wordAt g a) j)=
    «prefix» g (action a j)+(if a.1 then (g (action a j):Slot) else 0) := by
  have total := (wordAt_mass g a).trans mass
  obtain ⟨f,k⟩ := a
  induction j using Fin.induction with
  | zero => cases f <;> simp [startAt,action,«prefix»,before]
  | succ j ih =>
    have idx := (by decide : ∀ j : Fin 8,j.castSucc+1=j.succ) j
    rw [←idx,prefix_step _ total]
    cases f with
    | false =>
      simp only [Bool.false_eq_true,ite_false,add_zero] at ih ⊢
      have next := (by decide : ∀ k j,action (false,k) (j+1)=action (false,k) j+1) k j.castSucc
      rw [next,prefix_step _ mass,←add_assoc,ih]
      rfl
    | true =>
      simp only [ite_true] at ih ⊢
      have next := (by decide : ∀ k j,action (true,k) (j+1)+1=action (true,k) j) k j.castSucc
      have old := prefix_step g mass (action (true,k) (j.castSucc+1))
      rw [next] at old
      rw [←old]
      change _-(«prefix» _ _+(g (action (true,k) j.castSucc):Slot))=_
      rw [show ∀ u v w : Slot,u-(v+w)=(u-v)-w by intros; abel,ih]
      abel

/-- The same six transformations used by the marked-shell source conserve
all 13 central and all 26 external triangles. Reversing the rim replaces
a side offset t by g(j)-1-t, including when the neighboring fan is empty. -/
theorem source_action (g : Fin 9→ℕ) (mass : ∑ j,g j=17) (bound : ∀ j,g j≤5) (a : Sym) :
    ∀ x∈sourceGraph (wordAt g a),x.image (labelAt a (startAt g a))∈sourceGraph g := by
  intro x mem
  rcases Finset.mem_union.mp mem with deep|outer
  · exact Finset.mem_union_left _ ((core_fixed a _) ▸ Finset.mem_image_of_mem _ deep)
  apply Finset.mem_union_right
  rcases Finset.mem_union.mp outer with edge|side
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp edge
    rw [edge_hand]
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨edgeAt a j,Finset.mem_univ _,?_⟩
    have id := walk_prefix g mass a j
    cases hf : a.1 with
    | false =>
      simp only [hf,ite_false,Bool.false_eq_true,add_zero] at id
      simp only [edgeAt,outerAt,hf,Bool.false_eq_true,ite_false,←add_assoc,id,wordAt]
    | true =>
      simp only [hf,ite_true] at id
      have back := prefix_step g mass (action a j-1)
      rw [show action a j-1+1=action a j by abel] at back
      simp only [edgeAt,outerAt,hf,ite_true,←back,wordAt]
      congr 1
      rw [show ∀ u v w : Slot,u-(v+w)=(u-v)-w by intros; abel,id]
      abel
  · obtain ⟨j,_,run⟩ := Finset.mem_biUnion.mp side
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp run
    have lt : t.val<g (action a j) := (Finset.mem_filter.mp ht).2
    rw [side_hand]
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨action a j,Finset.mem_univ _,?_⟩
    have id := walk_prefix g mass a j
    cases hf : a.1 with
    | false =>
      simp only [hf,Bool.false_eq_true,ite_false,add_zero] at id
      exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩,by
        simp only [sideAt,Bool.false_eq_true,ite_false,←add_assoc,id]⟩
    | true =>
      simp only [hf,ite_true] at id
      let t' : Slot := ⟨g (action a j)-1-t.val,by have := bound (action a j); omega⟩
      have eq : t'.val+t.val+1=g (action a j) := by dsimp [t']; omega
      have cast : t'+t+1=(g (action a j):Slot) := by
        have u := congrArg (fun b : ℕ => (b:Slot)) eq
        have c (z : Slot) : (z.val:Slot)=z := Fin.ofNat_val_eq_self z
        simpa only [Nat.cast_add,Nat.cast_one,c] using u
      refine Finset.mem_image.mpr ⟨t',Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp [t']; omega⟩,?_⟩
      simp only [sideAt,ite_true]
      congr 1
      rw [show ∀ u v w : Slot,u-(v+w)=(u-v)-w by intros; abel,id,←cast]
      abel

/-- On digits 0..5, this base-six integer compares exactly in the
original lexicographic word order, starting with the marked port zero. -/
def wordKey (g : Fin 9→ℕ) : ℕ := ∑ j : Fin 9,g j*6^(8-j.val)

def lexBefore (g h : Fin 9→ℕ) : Prop := ∃ j : Fin 9,(∀ i<j,g i=h i) ∧ g j<h j

/-- The first unequal digit dominates every possible contribution of all
later digits. Thus taking a minimum key gives the exact source ordering. -/
theorem key_lt_of_first {g h : Fin 9→ℕ} (cap : ∀ i,g i≤5) (first : lexBefore g h) :
    wordKey g<wordKey h := by
  obtain ⟨j,previous,lt⟩ := first
  let w := fun i : Fin 9 => 6^(8-i.val)
  let pre := fun u : Fin 9→ℕ => ∑ i : Fin 9,if i<j then u i*w i else 0
  let tail := fun u : Fin 9→ℕ => ∑ i : Fin 9,if j< i then u i*w i else 0
  have splitKey (u : Fin 9→ℕ) : wordKey u=pre u+u j*w j+tail u := by
    have each (i : Fin 9) : u i*w i=((if i<j then u i*w i else 0)+(if i=j then u j*w j else 0))+
        (if j< i then u i*w i else 0) := by
      rcases lt_trichotomy i j with h|eq|h
      · simp [h,h.ne,h.not_gt]
      · subst i; simp
      · simp [h,h.ne',h.not_gt]
    calc
      wordKey u=∑ i : Fin 9,(((if i<j then u i*w i else 0)+(if i=j then u j*w j else 0))+
          (if j< i then u i*w i else 0)) := Finset.sum_congr rfl (fun i _ => each i)
      _=pre u+u j*w j+tail u := by simp [pre,tail,Finset.sum_add_distrib]
  have agree : pre g=pre h := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : i<j <;> simp [e,previous]
  have tail_le : tail g≤∑ i : Fin 9,if j< i then 5*w i else 0 := by
    apply Finset.sum_le_sum
    intro i _
    by_cases e : j< i <;> simp [e,Nat.mul_le_mul_right (w i) (cap i)]
  have all : (∑ i : Fin 9,if j< i then 5*w i else 0)+1=w j :=
    (by decide : ∀ j : Fin 9,(∑ i : Fin 9,if j< i then 5*6^(8-i.val) else 0)+1=6^(8-j.val)) j
  have leading := Nat.mul_le_mul_right (w j) lt
  change (g j+1)*w j≤h j*w j at leading
  rw [Nat.add_mul,one_mul] at leading
  rw [splitKey,splitKey,agree]
  omega

theorem least_action (g : Fin 9→ℕ) : ∃ a : Sym,∀ b,wordKey (wordAt g a)≤wordKey (wordAt g b) := by
  let S := Finset.univ.image (fun a : Sym => wordKey (wordAt g a))
  have nonempty : S.Nonempty := ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ (false,0))⟩
  obtain ⟨a,_,h⟩ := Finset.mem_image.mp (Finset.min'_mem S nonempty)
  refine ⟨a,?_⟩
  intro b
  have mem : wordKey (wordAt g b)∈S := Finset.mem_image_of_mem _ (Finset.mem_univ b)
  have low := Finset.min'_le S _ mem
  rw [←h] at low
  exact low

structure CanonicalDisk {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (g : Fin 9→ℕ) where
  symmetry : Sym
  minimal : ∀ b,wordKey (wordAt g symmetry)≤wordKey (wordAt g b)
  label : Fin 29 ↪ Fin n
  shift : Slot
  rim : ∀ i,label (ownerSlot i)=ownerAt D hb (outerAt symmetry.1 shift i)
  faces : ∀ x∈sourceGraph (wordAt g symmetry),x.image label∈D.labels.1

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hs : P.size=9}
variable {W : Worded D Q hb P hs}

theorem CanonicalDisk.source_minimal {g : Fin 9→ℕ} (K : CanonicalDisk D hb g) (cap : ∀ j,g j≤5) :
    ∀ b,¬lexBefore (wordAt g b) (wordAt g K.symmetry) := by
  intro b earlier
  exact (K.minimal b).not_gt (key_lt_of_first (fun i => cap _) earlier)

theorem Regular.canonical_disk (C : Regular W) : Nonempty (CanonicalDisk D hb C.sourceWord) := by
  obtain ⟨a,minim⟩ := least_action C.sourceWord
  obtain ⟨mass,bound,_,l,o,owners,faces⟩ := C.source_realization
  let s := startAt C.sourceWord a
  let v := labelAt a s
  let L : Fin 29 ↪ Fin n := ⟨l ∘ v,l.injective.comp ((EnergyRow.move_inj _ _ _).comp (flip_bijective a.1))⟩
  refine ⟨⟨a,minim,L,o+s,fun i => ?_,fun x hx => ?_⟩⟩
  · change l (labelAt a s (ownerSlot i))=_
    rw [label_owner,owners]
    congr 1
    cases a.1 <;> simp [outerAt] <;> abel
  · have h := faces _ (source_action C.sourceWord mass bound a x hx)
    change x.image (l∘v)∈D.labels.1
    rw [Finset.image_image] at h
    exact h

private theorem flipped : ∀ f i,(EnergyRow.row f i).image (EnergyRow.flipSite f)=EnergyRow.row false i := by native_decide
theorem flipped_owner : ∀ f i,EnergyRow.flipSite f (ownerSlot i)=ownerSlot (if f then -i else i) := by decide
private theorem rootsample : ∀ i,EnergyRow.row false i∈sourceGraph EnergyRow.sampleWord.get := by native_decide

/-- A source index can now be tested directly on the canonical word,
without comparing input labelings again. This closes the first survivor
for every physical port, rim offset and handedness. -/
theorem CanonicalDisk.different_first {g : Fin 9→ℕ} (K : CanonicalDisk D hb g) (cover : covers n d r)
    (cap : r≤(Root.cap:ℝ)) : wordAt g K.symmetry≠EnergyRow.sampleWord.get := by
  intro eq
  let f := K.symmetry.1
  let l : Fin 29 ↪ Fin n := ⟨K.label ∘ EnergyRow.flipSite f,K.label.injective.comp (flip_bijective f)⟩
  have owners (i : Slot) : l (ownerSlot i)=ownerAt D hb (K.shift+i) := by
    change K.label (EnergyRow.flipSite f (ownerSlot i))=_
    rw [flipped_owner,K.rim]
    congr 1
    change outerAt f K.shift (if f then -i else i)=_
    cases f <;> simp [outerAt,sub_eq_add_neg]
  have rim (i) : (l (ownerSlot i),l (ownerSlot (next i)))∈D.labels.2 := by
    rw [owners,owners,(rim17 D hb).2.2]
    exact Finset.mem_image.mpr ⟨K.shift+i,Finset.mem_univ _,by dsimp [nextOwner,next]; congr 2; abel⟩
  have physical (i) : mappedTableFace (EnergyRow.table f) l i∈D.labels.1 := by
    have row : EnergyRow.row false i∈sourceGraph (wordAt g K.symmetry) := eq.symm ▸ rootsample i
    have tri := K.faces _ row
    rw [←flipped f i] at tri
    simpa [EnergyRow.row,mappedTableFace,Finset.image_image,l,Function.comp_def] using tri
  obtain ⟨z,G,H,_,rods⟩ := realize_table D.incidences.recurs cover cap rim physical
  exact EnergyRow.exclude_table f cover.1 cap H rods

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf
