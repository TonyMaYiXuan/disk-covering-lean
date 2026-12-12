module

public import DiskCovering.N18.Upper.Filling
public import DiskCovering.N18.Configuration

@[expose] public section

namespace DiskCovering.N18.Upper
open Root (covers_centers_iff radius_nonneg radius_sq radius_sq_lt_one sourceCenters)
open Geometry.Basic (InTriangle common_witness_covers disk_contains_barycentric switching_triangle_covered)
open Geometry.Circle (CircularCap)
noncomputable section

def boundaryCenter (i : Fin 12) : Fin 18 := ⟨i.val,by omega⟩

theorem vertex_center (i : Fin 18) : vertex (12+i.val) = sourceCenters i := by
  simp [vertex,sourceCenters,Root.sourceCenter,show 12+i.val<46 by omega]

theorem boundary_left (i : Fin 12) :
    sqDist (vertex i.val) (sourceCenters (boundaryCenter i)) = radius^2 := by
  rw [vertex_anchor]
  exact Root.boundary_rod_left i

theorem boundary_right (i : Fin 12) :
    sqDist (vertex i.val) (sourceCenters (boundaryCenter (next i))) = radius^2 := by
  rw [vertex_anchor]
  exact Root.boundary_rod_right i

theorem next_prev (i : Fin 12) : next (prev i) = i := by
  fin_cases i <;> decide +kernel

theorem triangle_in_disk {a b c p q : Point} {r : ℝ}
    (ha : sqDist a q ≤ r^2) (hb : sqDist b q ≤ r^2) (hc : sqDist c q ≤ r^2)
    (hp : InTriangle a b c p) : sqDist p q ≤ r^2 := by
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  apply disk_contains_barycentric w ![a,b,c] p q r hw hs hx hy
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

def CenterPatch.witnessPoint (p : CenterPatch) : Point :=
  match p.witness with
  | .root i _ => Root.activeWitness Root.vector i
  | .rational x y => ((x : ℝ),(y : ℝ))

theorem CenterPatch.check_sound (p : CenterPatch) (h : p.check = true) :
    ∀ j : Fin 3, sqDist p.witnessPoint (sourceCenters (p.centers j)) ≤ radius^2 := by
  cases hw : p.witness with
  | root i es =>
    simp only [CenterPatch.check,hw,List.all_eq_true,
      List.mem_finRange,true_implies,decide_eq_true_eq] at h
    intro j
    have he := Root.rod_sqDist (es j)
    rw [h j] at he
    simpa only [CenterPatch.witnessPoint,hw,Root.activeWitness,
      sourceCenters,Root.sourceCenter] using he.le
  | rational x y =>
    simp only [CenterPatch.check,hw,List.all_eq_true,
      List.mem_finRange,true_implies,decide_eq_true_eq] at h
    intro j
    have hi := (I.distSq_sound (nodeBounds_sound (12+(p.centers j).val))
      (I.point2_sound x y)).2
    rw [vertex_center] at hi
    have hq : ((I.distSq (nodeBounds (12+(p.centers j).val))
        (I.point2 x y)).hi : ℝ) ≤
        (Root.x0Q Root.radiusIndex : ℝ)-(Root.innerRadius : ℝ) := by
      exact_mod_cast h j
    have hl := (Root.coordinate_bounds Root.radiusIndex).1
    have hs : sqDist ((x : ℝ),(y : ℝ)) (sourceCenters (p.centers j)) =
        sqDist (sourceCenters (p.centers j)) ((x : ℝ),(y : ℝ)) := by
      unfold sqDist
      ring
    simp only [CenterPatch.witnessPoint,hw]
    rw [hs,radius_sq]
    exact hi.trans (hq.trans hl)

theorem central_covered (i : Fin 22) (hc : (central i).check = true)
    {p : Point} (hp : (central i).face.Contains vertex p) :
    ∃ j : Fin 18, sqDist p (sourceCenters j) ≤ radius^2 := by
  let v : Fin 3 → Point := fun j => sourceCenters ((central i).centers j)
  have hp' : InTriangle (v 0) (v 1) (v 2) p := by
    simpa [CenterPatch.face,Geometry.Rod.MeshCertificate.Face.Contains,vertex_center,v] using hp
  obtain ⟨w,hw,hs,hx,hy⟩ := hp'
  have hv : ![v 0,v 1,v 2] = v := by
    funext j
    fin_cases j <;> rfl
  rw [hv] at hx hy
  obtain ⟨j,_,hj⟩ := common_witness_covers Finset.univ w v
    (central i).witnessPoint p radius (fun j _ => hw j) (by simpa using hs)
    (by simpa using hx) (by simpa using hy)
    (fun j _ => (central i).check_sound hc j)
  exact ⟨(central i).centers j,hj⟩

theorem single_covered (i : Fin 12) {p : Point}
    (hp : (singleFace i).Contains vertex p) :
    ∃ j : Fin 18, sqDist p (sourceCenters j) ≤ radius^2 := by
  refine ⟨boundaryCenter i,?_⟩
  have hl : sqDist (vertex (prev i).val) (sourceCenters (boundaryCenter i)) ≤ radius^2 := by
    have h := boundary_right (prev i)
    rw [next_prev] at h
    exact h.le
  have hc : sqDist (vertex (12+i.val)) (sourceCenters (boundaryCenter i)) ≤ radius^2 := by
    rw [show 12+i.val = 12+(boundaryCenter i).val by rfl,vertex_center]
    simpa [sqDist] using sq_nonneg radius
  exact triangle_in_disk hl (boundary_left i).le hc hp

theorem switching_covered (i : Fin 12) {p : Point}
    (hp : (switchingFace i).Contains vertex p) :
    ∃ j : Fin 18, sqDist p (sourceCenters j) ≤ radius^2 := by
  have hp' : InTriangle (vertex i.val) (sourceCenters (boundaryCenter (next i)))
      (sourceCenters (boundaryCenter i)) p := by
    rw [← vertex_center (boundaryCenter (next i)), ← vertex_center (boundaryCenter i)]
    exact hp
  have ht := Geometry.Rod.MeshCertificate.triangle_cycle.mp hp'
  obtain h | h := switching_triangle_covered (boundary_right i).le (boundary_left i).le ht
  · exact ⟨boundaryCenter (next i),h⟩
  · exact ⟨boundaryCenter i,h⟩

theorem patch_covered (hc : check actual = true) (i : Fin 46) {p : Point}
    (hp : (patchFace i).Contains vertex p) :
    ∃ j : Fin 18, sqDist p (sourceCenters j) ≤ radius^2 := by
  by_cases h : i.val < 12
  · apply single_covered ⟨i.val,h⟩
    simpa only [patchFace, Certificate.patchFace, dite_eq_left h] using hp
  · by_cases h' : i.val < 24
    · apply switching_covered ⟨i.val-12,by omega⟩
      simpa only [patchFace, Certificate.patchFace, dite_eq_right h, dite_eq_left h'] using hp
    · apply central_covered ⟨i.val-24,by omega⟩ ((check_sound hc).1 _)
      simpa only [patchFace, Certificate.patchFace, dite_eq_right h, dite_eq_right h', central] using hp

theorem cap_covered (i : Fin 12) {p : Point}
    (hp : CircularCap (vertex i.val) (vertex (next i).val) p) :
    ∃ j : Fin 18, sqDist p (sourceCenters j) ≤ radius^2 := by
  refine ⟨boundaryCenter (next i),?_⟩
  apply Geometry.Circle.CircularCap.distance_le _ _ radius_sq_lt_one
    (boundary_right i).le (boundary_left (next i)).le hp
  · rw [vertex_anchor]
    exact Root.anchor_sqNorm i
  · rw [vertex_anchor]
    exact Root.anchor_sqNorm (next i)

/-- Full soundness of the actual finite upper-cover certificate. -/
theorem sound (hc : check actual = true) : covers 18 sourceCenters radius := by
  refine Geometry.Rod.MeshCertificate.covers_of_regions radius_nonneg
    (fun _ hp => disk_fan_or_cap hc hp)
    (fun s hm => stepCheck_sound ((check_sound hc).2.1 s hm)) ?_
    (fun i _ hp => cap_covered i hp)
  intro face member _ inside
  obtain ⟨i, hi⟩ := terminal_patch hc face member inside
  exact patch_covered hc i hi

theorem covers_sourceCenters : covers 18 sourceCenters radius := sound actual_check

end
end DiskCovering.N18.Upper

namespace DiskCovering.N18.Upper

/-- The exported configuration and radius come from the same actual
174-variable root; the public rotation preserves the proved cover. -/
theorem covers_centers : covers 18 centers radius :=
  Root.covers_centers_iff.mpr Upper.covers_sourceCenters

end DiskCovering.N18.Upper
