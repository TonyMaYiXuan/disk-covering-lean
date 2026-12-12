module

public import DiskCovering.N29.Lower.Residual.SpokeOrder
meta import DiskCovering.N29.Lower.Residual.SpokeOrder

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 Geometry.FiniteComplex.FiniteDirectedCycles
open scoped Classical
noncomputable section

def offset (o : Fin 9→I) (j : Fin 9) : I := o j-o 8
def cuts (o : Fin 9→I) (k : Fin 10) : ℕ :=
  if k.val=0 then 0 else if k.val=9 then 17 else (offset o ⟨(k.val-1)%9,Nat.mod_lt _ (by decide)⟩).val

private theorem plus17 : ∀ a b : I,a+(b-a)=b := by decide
private theorem nonzero17 : ∀ a b : I,a≠b → (a-b).val>0 := by decide
private theorem both : ∀ i : I,finRotate 17 (prev i)=i ∧ prev (finRotate 17 i)=i := by decide
private theorem rot9 : ∀ j : Fin 9,finRotate 9 j=j+1 := by decide

/-- Rotate the real outer labels to the supporter of shell edge 8. The
unwrapped positions of all nine real supports are then strictly ordered.
Only labels of the physical side faces are used to establish this. -/
theorem forward_cuts (o : Fin 9→I) (inj : Function.Injective o) (w : I→Fin 9)
    (idle : ∀ t,(∀ j,o j≠t) → w (prev t)=w t)
    (forward : ∀ j,w (prev (o j))=j ∧ w (o j)=j+1) :
    ∀ j : Fin 9,cuts o j.castSucc<cuts o j.succ := by
  have steps (t : I) : w t=w (finRotate 17 t) ∨ w (finRotate 17 t)=finRotate 9 (w t) := by
    by_cases used : ∃ j,o j=finRotate 17 t
    · obtain ⟨j,hj⟩ := used
      have h := forward j
      rw [hj,(both t).2] at h
      right; rw [h.1,h.2,rot9]
    · left
      simpa only [(both t).2] using idle (finRotate 17 t) (fun j h => used ⟨j,h⟩)
  have cut (t : I) (last : (w t).val+1=9) (first : (w (finRotate 17 t)).val=0) : t=prev (o 8) := by
    by_cases used : ∃ j,o j=finRotate 17 t
    · obtain ⟨j,hj⟩ := used
      have h := forward j
      rw [hj,(both t).2] at h
      rw [h.1] at last
      have j8 : j=8 := Fin.ext (by change j.val=8; omega)
      rw [j8] at hj
      rw [hj,(both t).2]
    · have eq := idle (finRotate 17 t) (fun j h => used ⟨j,h⟩)
      rw [(both t).2] at eq
      rw [eq] at last
      omega
  have ord := (cyclic_word_cut_forward w steps (prev (o 8)) cut).1
  have atpos (j : Fin 9) : (finRotate 17)^[(offset o j).val] (finRotate 17 (prev (o 8)))=o j := by
    rw [(both _).1]
    apply Fin.ext
    rw [finRotate_iterate_val]
    exact congrArg Fin.val (plus17 (o 8) (o j))
  have inc (j k : Fin 9) (hj : j.val<k.val) (hk : k.val<8) :
      (offset o j).val<(offset o k).val := by
    by_contra! reverse
    have mono := ord (show offset o k≤offset o j from reverse)
    change w _≤w _ at mono
    rw [atpos,atpos,(forward _).2,(forward _).2] at mono
    have nv : ∀ x : Fin 9,x.val<8 → (x+1).val=x.val+1 := by decide
    change (k+1).val≤(j+1).val at mono
    rw [nv k hk,nv j (by omega)] at mono
    omega
  intro j
  fin_cases j
  · exact nonzero17 (o 0) (o 8) (inj.ne (by decide))
  · exact inc 0 1 (by decide) (by decide)
  · exact inc 1 2 (by decide) (by decide)
  · exact inc 2 3 (by decide) (by decide)
  · exact inc 3 4 (by decide) (by decide)
  · exact inc 4 5 (by decide) (by decide)
  · exact inc 5 6 (by decide) (by decide)
  · exact inc 6 7 (by decide) (by decide)
  · exact (offset o 7).isLt

def shellIndex (flip : Bool) (j : Fin 9) : Fin 9 := if flip then -j else j
def edgeIndex (flip : Bool) (j : Fin 9) : Fin 9 := if flip then -j-1 else j
def permSite (flip : Bool) (start : I) (x : Site) : Site :=
  if x.val<9 then shell (shellIndex flip ⟨x.val%9,Nat.mod_lt _ (by decide)⟩)
  else if x.val<12 then deep (if flip then 11-x.val else x.val-9)
  else ownerSlot (start+⟨(x.val-12)%17,Nat.mod_lt _ (by decide)⟩)

theorem compP : ∀ b t x,permSite b (-t) (permSite b t x)=x := by native_decide
theorem negP : ∀ t : I,-(-t)=t := by decide
def perm (b : Bool) (t : I) : Site ≃ Site where
  toFun := permSite b t
  invFun := permSite b (-t)
  left_inv := compP b t
  right_inv x := by simpa only [negP] using compP b (-t) x

private theorem core_perm : ∀ b t,∀ e : ↥deepLinks,e.val.image (permSite b t)∈deepLinks := by native_decide
private theorem rim_perm : ∀ b t,
    Finset.univ.image (fun i : I => (permSite b t (ownerSlot i),permSite b t (ownerSlot (next i))))=
    Finset.univ.image (fun i : I => (ownerSlot i,ownerSlot (next i))) := by native_decide
private theorem face_perm : ∀ b t j i,(triple j (ownerSlot i)).image (permSite b t)=
    triple (edgeIndex b j) (ownerSlot (t+i)) := by native_decide
private theorem ordinary_perm : ∀ b t j,j.val%3≠0 →
    permSite b t (shell j)=shell (shellIndex b j) ∧ (shellIndex b j).val%3≠0 := by native_decide
private theorem edge_inj : ∀ b j k,edgeIndex b j=edgeIndex b k → j=k := by decide
private theorem edge_onto : ∀ b k,∃ j,edgeIndex b j=k := by decide
private theorem refl_law : ∀ j : Fin 9,-(edgeIndex true j+1)=j ∧ -(edgeIndex true j)=j+1 := by decide
private theorem ends (s : Fin 9→I) (j : Fin 9) :
    outer (cuts s j.succ)=ownerSlot (offset s j) := by
  fin_cases j <;> simp [outer,cuts,offset,Nat.mod_eq_of_lt]

/-- Select the physical orientation, rotate the actual 17 owners, and
recover the complete collar without marked positions or ordered-support
hypotheses. The only degree hypothesis concerns six ordinary shell sites. -/
theorem physical_of_unordered_support {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (l : Site ≃ Fin n) (rim : D.labels.2=mappedRim l)
    (noOOO : ∀ f∈D.labels.1,¬ f⊆positiveOwners d)
    (deepEdges : ∀ edge∈deepLinks,edge.image l∈diskEdges D.labels.1)
    (o : Fin 9→I) (distinct : Function.Injective o) (ss : ∀ j,(rawSSO o j).image l∈D.labels.1)
    (six : ∀ j : Fin 9,j.val%3≠0 → 6≤shellDegree D.labels (l (shell j))) :
    ∃ L : Site ≃ Fin n,Nonempty (PhysicalCollar D.labels L.toEmbedding) := by
  obtain ⟨w,_,idle,orient⟩ := oriented_transitions D l rim noOOO deepEdges o distinct ss
  have chooseDir : ∃ b : Bool,∀ j,
      shellIndex b (w (prev (o (edgeIndex b j))))=j ∧
      shellIndex b (w (o (edgeIndex b j)))=j+1 := by
    rcases orient with fw | bw
    · exact ⟨false,fw⟩
    · refine ⟨true,?_⟩
      intro j
      obtain ⟨h,k⟩ := bw (edgeIndex true j)
      simpa [h,k,shellIndex] using refl_law j
  obtain ⟨b,fw⟩ := chooseDir
  let s := fun j => o (edgeIndex b j)
  let t := s 8
  let L := (perm b t).trans l
  have ti : Function.Injective s := fun j k h => edge_inj b j k (distinct h)
  have mon := forward_cuts s ti (fun u => shellIndex b (w u)) (by
    intro u miss
    apply congrArg (shellIndex b)
    apply idle
    intro k hk
    obtain ⟨j,rfl⟩ := edge_onto b k
    exact miss j hk) fw
  have rimL : D.labels.2=mappedRim L := by
    rw [rim]
    have E := congrArg (Finset.image (fun p : Site×Site => (l p.1,l p.2))) (rim_perm b t)
    simpa [mappedRim,L,perm,Finset.image_image,Function.comp_def] using E.symm
  have links (e : Finset Site) (he : e∈deepLinks) : e.image L∈diskEdges D.labels.1 := by
    have h := deepEdges _ (core_perm b t ⟨e,he⟩)
    simpa [L,perm,Finset.image_image] using h
  refine ⟨L,physical_of_ordered_support D L rimL noOOO links (cuts s) rfl rfl mon ?_ ?_⟩
  · intro j
    rw [ends]
    have ff := congrArg (Finset.image l) (face_perm b t j (offset s j))
    have h : t+offset s j=s j := plus17 t (s j)
    rw [h] at ff
    have hit := ss (edgeIndex b j)
    change (triple (edgeIndex b j) (ownerSlot (s j))).image l ∈ D.labels.1 at hit
    rw [←show (triple j (ownerSlot (offset s j))).image L=
        (triple (edgeIndex b j) (ownerSlot (s j))).image l by
          simpa [L,perm,Finset.image_image] using ff] at hit
    exact hit
  · intro j hj
    have h := ordinary_perm b t j hj
    change 6≤shellDegree D.labels (l (permSite b t (shell j)))
    rw [h.1]
    exact six _ h.2

end
end DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk
