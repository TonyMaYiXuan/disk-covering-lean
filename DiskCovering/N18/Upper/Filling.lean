module

public import DiskCovering.N18.Upper.Check

@[expose] public section

namespace DiskCovering.N18.Upper
open Geometry.Rod (orient orient_reverse triangle_of_halfplanes)
open Geometry.Basic (cross dot sqNorm vadd vsub)
open Geometry.Circle (CircularCap)
noncomputable section

theorem sign_transition (f : ℕ → ℝ) (n : ℕ)
    (h0 : 0 ≤ f 0) (hn : f (n+1) ≤ 0) :
    ∃ i ≤ n, 0 ≤ f i ∧ f (i+1) ≤ 0 := by
  induction n generalizing f with
  | zero => exact ⟨0,le_rfl,h0,hn⟩
  | succ n ih =>
    by_cases h1 : f 1 ≤ 0
    · exact ⟨0,Nat.zero_le _,h0,h1⟩
    · obtain ⟨i,hi,hlo,hhi⟩ := ih (fun j => f (j+1)) (le_of_lt (lt_of_not_ge h1))
        (by simpa only [Nat.add_assoc] using hn)
      exact ⟨i+1,by omega,hlo,by simpa only [Nat.add_assoc] using hhi⟩

/-- A point on the inner side of all polygon edges belongs to the explicit
q₀ fan.  This is a geometric filling argument, independent of Euler counts. -/
theorem in_initial_fan {p : Point}
    (harea : ∀ i : Fin 10, 0 < orient (vertex 0) (vertex (i.val+1)) (vertex (i.val+2)))
    (hside : ∀ i : Fin 12, 0 ≤ orient (vertex i.val) (vertex (next i).val) p) :
    Geometry.Rod.MeshCertificate.Contains vertex initialFaces p := by
  have h0 : 0 ≤ orient (vertex 0) (vertex 1) p := by
    simpa [next] using hside 0
  have hlast : orient (vertex 0) (vertex 11) p ≤ 0 := by
    have h := hside 11
    simp only [next] at h
    norm_num at h
    rw [orient_reverse] at h
    linarith
  obtain ⟨i,hi,hlo,hhi⟩ := sign_transition
    (fun j => orient (vertex 0) (vertex (j+1)) p) 9 h0 (by simpa using hlast)
  let j : Fin 10 := ⟨i,by omega⟩
  refine ⟨⟨0,i+1,i+2⟩,?_,?_⟩
  · apply List.mem_map.mpr
    exact ⟨j,by simp,rfl⟩
  · apply triangle_of_halfplanes (harea j) hlo
    · have h := hside ⟨i+1,by omega⟩
      simpa only [next,Nat.mod_eq_of_lt (show i+1+1<12 by omega),Nat.add_assoc] using h
    · rw [orient_reverse]
      linarith

/-- For unit endpoints the chord normal and the oriented edge define the
same halfplane.  Positivity is supplied by exact interval checks. -/
theorem inner_chord_halfplane {a b p : Point}
    (ha : sqNorm a = 1) (hb : sqNorm b = 1)
    (hc : 0 < cross a b) (hl : 0 < dot (vadd a b) a)
    (hp : dot (vadd a b) p < dot (vadd a b) a) :
    0 ≤ orient a b p := by
  have hid : cross a b*(dot (vadd a b) a-dot (vadd a b) p) =
      dot (vadd a b) a*orient a b p := by
    dsimp [cross,dot,vadd,orient,vsub,sqNorm] at *
    linear_combination (a.1*p.2-a.2*p.1)*ha-(a.1*p.2-a.2*p.1)*hb
  have hpos := mul_pos hc (sub_pos.mpr hp)
  rw [hid] at hpos
  exact (pos_of_mul_pos_right hpos hl.le).le

theorem arcCheck_sound (i : Fin 12) (h : arcCheck i = true) :
    0 < cross (vertex i.val) (vertex (next i).val) ∧
    0 < dot (vadd (vertex i.val) (vertex (next i).val)) (vertex i.val) := by
  simp only [arcCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨lt_of_lt_of_le (by exact_mod_cast h.1)
      (I.cross_sound (nodeBounds_sound i.val) (nodeBounds_sound (next i).val)).1,
    lt_of_lt_of_le (by exact_mod_cast h.2)
      (I.dot_sound (I.vadd_sound (nodeBounds_sound i.val)
        (nodeBounds_sound (next i).val)) (nodeBounds_sound i.val)).1⟩

theorem vertex_anchor (i : Fin 12) : vertex i.val = Root.anchor Root.vector i := by
  simp [vertex,Root.anchor,show i.val<46 by omega]

/-- The whole target disk is covered by the polygon fan and the twelve
short circular caps, with endpoints belonging to the same certified root. -/
theorem disk_fan_or_cap (hc : check actual = true) {p : Point} (hp : inUnitDisk p) :
    Geometry.Rod.MeshCertificate.Contains vertex initialFaces p ∨
      ∃ i : Fin 12, CircularCap (vertex i.val) (vertex (next i).val) p := by
  classical
  by_cases hcap : ∃ i : Fin 12, CircularCap (vertex i.val) (vertex (next i).val) p
  · exact Or.inr hcap
  · left
    apply in_initial_fan
    · intro i
      exact orient_pos_of_check ((check_sound hc).2.2.2.2.1 i)
    · intro i
      have hi : ¬CircularCap (vertex i.val) (vertex (next i).val) p := by
        intro h
        exact hcap ⟨i,h⟩
      have hchord : dot (vadd (vertex i.val) (vertex (next i).val)) p <
          dot (vadd (vertex i.val) (vertex (next i).val)) (vertex i.val) := by
        apply lt_of_not_ge
        intro h
        exact hi ⟨hp,h⟩
      have harc := arcCheck_sound i ((check_sound hc).2.2.2.2.2 i)
      apply inner_chord_halfplane _ _ harc.1 harc.2 hchord
      · rw [vertex_anchor]
        exact Root.anchor_sqNorm i
      · rw [vertex_anchor]
        exact Root.anchor_sqNorm (next i)

/-- Each terminal face belongs to the original checked covering patch table. -/
theorem terminal_patch (hc : check actual = true) (face : Geometry.Rod.MeshCertificate.Face)
    (hf : face ∈ Geometry.Rod.MeshCertificate.run steps initialFaces) {p : Point}
    (hp : face.Contains vertex p) :
    ∃ i : Fin 46, (patchFace i).Contains vertex p := by
  obtain ⟨_,_,hr,hrows,_,_⟩ := check_sound hc
  rw [hr] at hf
  obtain ⟨row,hrow,heq⟩ := List.mem_map.mp hf
  subst face
  rw [hrows row hrow,Geometry.Rod.MeshCertificate.Face.contains_normalize] at hp
  exact ⟨row.2,hp⟩

end
end DiskCovering.N18.Upper
