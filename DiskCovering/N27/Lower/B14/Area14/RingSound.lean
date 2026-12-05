module

public import DiskCovering.N27.Lower.B14.Area14.Ring
public import DiskCovering.N27.Lower.B14.Area14.TransportSound

@[expose] public section

namespace DiskCovering.N27.Classification.Area14

open DiskCovering.N27.Area.B14
noncomputable section

def placed {w : List Nat} {s : ℝ} {z : Nat → Point} (r : Ring w s z) (i : Nat) : Point :=
  if i < 28+w.length then z i else
  if h : i-(28+w.length) < (faces false w).length then
    (r.face _ (List.getElem_mem h : (faces false w)[i-(28+w.length)] ∈ faces false w)).choose
  else (0,0)

private theorem core_placement {w : List Nat} {s : ℝ} {z : Nat → Point} (r : Ring w s z)
    (i : Nat) (hi : i < 28+w.length) : placed r i = z i := by simp [placed,hi]

private theorem face_placement {w : List Nat} {s : ℝ} {z : Nat → Point} (r : Ring w s z)
    (i : Fin (faces false w).length) (v : Nat) (hv : v ∈ (faces false w)[i.val]) :
    sqDist (placed r (28+w.length+i.val)) (placed r v) ≤ s^2 := by
  rw [core_placement r v (in_range_of_face (List.getElem_mem i.isLt) hv)]
  have hindex : 28+w.length+i.val-(28+w.length) = i.val := by omega
  simp only [placed,ite_eq_right (show ¬ 28+w.length+i.val < 28+w.length by omega),
    hindex,dite_eq_left i.isLt]
  exact (r.face (faces false w)[i.val] (List.getElem_mem i.isLt)).choose_spec v hv

theorem polygon_congr {z y : Nat → Point} (n a : Nat)
    (eqs : ∀ i, i<n → z (a+i) = y (a+i)) : polygon n a z = polygon n a y := by
  unfold polygon cycleEdges
  simp only [List.map_map]
  apply congrArg (fun xs : List ℝ => xs.sum/2)
  apply List.map_congr_left
  intro i hi
  have hb := List.mem_range.mp hi
  have hmod := Nat.mod_lt (i+1) (show 0<n by omega)
  simp only [Function.comp_apply,eqs i hb,eqs _ hmod]

theorem excludes_ring {w : List Nat} (excluded : Excluded false w) {s : ℝ} {z : Nat → Point}
    (hs : 0 ≤ s) (hU : s ≤ upperRadius) (r : Ring w s z) : False := by
  apply excluded (placed r) s hs hU
  · intro i hi
    rw [core_placement r i (by omega)]
    exact r.unit i hi
  · intro e he
    obtain ha|hf := List.mem_append.mp he
    · obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp ha
      have hb := List.mem_range.mp hi
      have hm := Nat.mod_lt (i+1) (by decide : 0<14)
      have hz := r.arms i hb e he
      change e ∈ anchors i at he
      simp only [anchors,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl
      · simpa only [core_placement r i (by omega),core_placement r (14+i) (by omega)] using hz
      · simpa only [core_placement r i (by omega),core_placement r (14+(i+1)%14) (by omega)] using hz
    · obtain ⟨⟨f,i⟩,hrow,he⟩ := List.mem_flatMap.mp hf
      obtain ⟨hi,hvalue⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hrow)
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
      change sqDist (placed r (28+w.length+i)) (placed r v) ≤ s^2
      apply face_placement r ⟨i,hi⟩ v
      rwa [hvalue]
  · intro _
    rw [polygon_congr w.length 28 (fun i hi => core_placement r (28+i) (by omega))]
    exact r.shell
  · rw [polygon_congr 14 0 (fun i hi => core_placement r (0+i) (by omega))]
    exact r.lower

end
end DiskCovering.N27.Classification.Area14
