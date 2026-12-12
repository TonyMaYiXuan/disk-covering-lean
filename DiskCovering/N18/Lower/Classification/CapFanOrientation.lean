module

public import DiskCovering.N18.Lower.Classification.CapFanCompatibility
meta import DiskCovering.N18.Lower.Classification.CapFanCompatibility

@[expose] public section

/-! Literal reflection of the at-most-quadrilateral cap table.  Reflection
does not regenerate or discard any triangle; it changes every local owner
index by the same map j ↦ weight-j. -/

namespace DiskCovering.N18.Lower.Classification.Census

def reverseCap (c : Cap) : Cap :=
  ⟨c.removed,faceCode (c.faces.map (fun f => f.map (fun j => capWeight c-j)))⟩

def orientCap (reverse : Bool) (c : Cap) : Cap := if reverse then reverseCap c else c

@[simp] theorem reverseCap_removed (c : Cap) : (reverseCap c).removed=c.removed := rfl
@[simp] theorem reverseCap_weight (c : Cap) : capWeight (reverseCap c)=capWeight c := rfl
@[simp] theorem orientCap_weight (r : Bool) (c : Cap) :
    capWeight (orientCap r c)=capWeight c := by cases r <;> rfl

def reverseCapCheck : Bool :=
  ([0,1,2] : List Nat).all fun e => (capGenerate e).all fun c =>
    decide (reverseCap c∈capGenerate e) &&
    decide (reverseCap (reverseCap c)=c) &&
    decide (∀ f∈c.faces, ∀ j∈f, j≤capWeight c)

theorem reverseCapCheck_ok : reverseCapCheck=true := by native_decide

theorem reverse_cap_mem {e : Nat} (he : e≤2) {c : Cap} (hc : c∈capGenerate e) :
    reverseCap c∈capGenerate e ∧ reverseCap (reverseCap c)=c ∧
      ∀ f∈c.faces, ∀ j∈f, j≤capWeight c := by
  have hem : e∈([0,1,2] : List Nat) := by simp; omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp reverseCapCheck_ok e hem) c hc
  simpa only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h

theorem cap_sound {e : Nat} {c : Cap} (hc : c∈capGenerate e) : CapDissection e c := by
  obtain ⟨n,hn,hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨fs,hfs,hce⟩ := List.mem_map.mp hc
  cases hce
  refine ⟨?_,polygon_sound hfs⟩
  change n ≤ e
  have := List.mem_range.mp hn
  omega

theorem orient_cap_dissection {e : Nat} (he : e≤2) {c : Cap}
    (hc : CapDissection e c) (r : Bool) : CapDissection e (orientCap r c) := by
  cases r
  · exact hc
  · exact cap_sound ((reverse_cap_mem he (cap_complete hc)).1)

theorem cap_vertex_le_weight {e : Nat} (he : e≤2) {c : Cap}
    (hc : CapDissection e c) {f : Face} (hf : f∈c.faces) {j : Nat} (hj : j∈f) :
    j≤capWeight c := (reverse_cap_mem he (cap_complete hc)).2.2 f hf j hj

theorem tableSets_reverseCap (c : Cap) :
    tableSets (reverseCap c).faces=
      (tableSets c.faces).image (fun f => f.image (fun j => capWeight c-j)) := by
  rw [reverseCap,tableSets_faceCode]
  simp only [tableSets,list_toFinset_map,Finset.image_image]
  apply Finset.image_congr
  intro f _
  exact list_toFinset_map (fun j => capWeight c-j) f

/-- Simultaneous local reflection and reversal of the physical indexing
preserves the complete literal triangle family. -/
theorem reverse_cap_actual_faces {α : Type*} [DecidableEq α]
    {e : Nat} (he : e≤2) {c : Cap} (hc : CapDissection e c)
    (old new : Nat → α)
    (hindex : ∀ j, j≤capWeight c → new (capWeight c-j)=old j) :
    (tableSets (reverseCap c).faces).image (fun f => f.image new)=
      (tableSets c.faces).image (fun f => f.image old) := by
  rw [tableSets_reverseCap,Finset.image_image]
  apply Finset.image_congr
  intro f hf
  obtain ⟨row,hrow,rfl⟩ := Finset.mem_image.mp hf
  change (row.toFinset.image (fun j => capWeight c-j)).image new = row.toFinset.image old
  rw [Finset.image_image]
  apply Finset.image_congr
  intro j hj
  exact hindex j (cap_vertex_le_weight he hc (List.mem_toFinset.mp hrow)
    (List.mem_toFinset.mp hj))

end DiskCovering.N18.Lower.Classification.Census
