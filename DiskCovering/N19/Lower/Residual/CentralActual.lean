module

public import DiskCovering.N19.Lower.Residual.CentralLocal
public import DiskCovering.N19.Lower.Residual.CentralTurns
public import DiskCovering.N19.Lower.Residual.CentralOriginBounds
public import DiskCovering.N19.Lower.Residual.WitnessTransport
public import DiskCovering.Energy.SupportCapacity.CircumcircleChordBudget

@[expose] public section

/-!
The central-star branch on the actual four III faces.  The only local
outlet below is CentralLocal.LocalBound; no face geometry, arc budget,
circle radius, angle sum or input-identity assumption is left to callers.
The final hexagon assembly supplies the actual finite local theorem.
-/

namespace DiskCovering.N19.Lower.Residual.Hexagon.CentralActual
open Root (radius radius_pos)
open DiskCovering.Geometry.Basic (length vsub)

open Classification.Model Classification.HexagonFaces Classification.HexagonPolar

open scoped Classical BigOperators
noncomputable section

theorem six_resource (base : ScalarBase) {ρ : ℝ} (raw : RawCircle ρ)
    (hhex : HexagonFamily raw) :
    1-7*(4473/50000 : ℝ) < ∑ j : Fin raw.k, raw.arc (raw.supportOwner j) := by
  let s : Finset (Fin raw.B) := Finset.univ.image raw.supportOwner
  have hc : s.card = 6 := hhex.2.2.2
  have hinj := DiskCovering.N19.Lower.Energy.Scalar.B14Finite.owner_injective raw (hhex.2.2.2.trans hhex.2.2.1.symm)
  have h := DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.selected_arc_strict raw s (by rw [hc,hhex.1]; norm_num)
  rw [hc] at h
  have hB : (raw.B : ℝ) = 13 := by exact_mod_cast hhex.1
  rw [hB] at h
  dsimp only [s] at h
  rw [Finset.sum_image hinj.injOn] at h
  norm_num at h
  linarith [base.A_precise]

theorem vertex_bounds (base : ScalarBase) {ρ : ℝ} (raw : RawCircle ρ)
    (filled : FilledCircle raw) {hk : raw.k = 6} (role : FaceRole raw hk)
    (hkind : role.kind = .central) {j : Fin 6}
    (hj : j ∈ DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face role.kind 0) :
    length (vertex raw hk role.start role.reverse j) ∈
      Set.Icc (121/200 : ℝ) (9/5) := by
  refine ⟨?_,?_⟩
  · rw [vertex_length]
    exact (radial_lower raw hk role.start role.reverse j).le
  · have h := (DiskCovering.N19.Lower.Residual.Hexagon.CentralOriginBounds.face_small raw (role.face_mem 0)
        (role.central_origin base filled hkind)).2 _ (face_vertex_mem role 0 hj)
    change length (node raw hk role.start role.reverse j) < 9*radius/5 at h
    rw [vertex,point_length]
    apply (div_le_iff₀ radius_pos).mpr
    linarith

theorem exclude (hlocal : DiskCovering.N19.Lower.Residual.Hexagon.CentralLocal.LocalBound) (base : ScalarBase)
    {ρ : ℝ} (raw : RawCircle ρ) (filled : FilledCircle raw)
    (hhex : HexagonFamily raw) (role : FaceRole raw hhex.2.2.1)
    (hkind : role.kind = .central) : False := by
  let v := vertex raw hhex.2.2.1 role.start role.reverse
  let w := witness raw hhex.2.2.1 role.start role.reverse
  let a : Fin 6 → ℝ := fun j =>
    raw.arc (raw.supportOwner (edgeIndex raw hhex.2.2.1 role.start role.reverse j))
  have hm₀ : (0 : Fin 6) ∈ DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face role.kind 0 := by
    simp [hkind,DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face]
  have hm₂ : (2 : Fin 6) ∈ DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face role.kind 0 := by
    simp [hkind,DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face]
  have hm₄ : (4 : Fin 6) ∈ DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face role.kind 0 := by
    simp [hkind,DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face]
  have hb₀ := vertex_bounds base raw filled role hkind hm₀
  have hb₂ := vertex_bounds base raw filled role hkind hm₂
  have hb₄ := vertex_bounds base raw filled role hkind hm₄
  have hc₀ := face_chord role 0 hm₀ hm₂
  have hc₂ := face_chord role 0 hm₂ hm₄
  have hc₄ := face_chord role 0 hm₄ hm₀
  have ht := DiskCovering.N19.Lower.Residual.Hexagon.CentralTurns.triangle_angle_facts base raw hhex hhex.2.2.1 role.start role.reverse
  change DiskCovering.Geometry.Basic.VectorAngle.angle (v 0) (v 2) < 6*Real.pi/7 ∧
    DiskCovering.Geometry.Basic.VectorAngle.angle (v 2) (v 4) < 6*Real.pi/7 ∧
    DiskCovering.Geometry.Basic.VectorAngle.angle (v 4) (v 0) < 6*Real.pi/7 ∧
    DiskCovering.Geometry.Basic.VectorAngle.angle (v 0) (v 2)+DiskCovering.Geometry.Basic.VectorAngle.angle (v 2) (v 4)+
      DiskCovering.Geometry.Basic.VectorAngle.angle (v 4) (v 0) = 2*Real.pi at ht
  have hw (j : Fin 6) := edge_rods raw hhex.2.2.1 role.start role.reverse j
  have hp (j : Fin 6) := witness_pair raw hhex.2.2.1 role.start role.reverse j
  have hn (j : Fin 6) := DiskCovering.N19.Lower.Residual.Hexagon.WitnessTransport.capacity raw hhex.2.2.1 role.start role.reverse j
  have hnext (j : Fin 6) : DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j = j+1 := rfl
  have h₀ := DiskCovering.N19.Lower.Residual.Hexagon.CentralLocal.point_bound hlocal (v 0) (v 2) (w 0) (w 1)
    hb₀ hb₂ ht.1.le (hw 0).1
    (by simpa [hnext] using (hw 1).2)
    (by simpa [hnext] using hp 0) hc₀ (hn 0).1 (hn 1).1
  have h₂ := DiskCovering.N19.Lower.Residual.Hexagon.CentralLocal.point_bound hlocal (v 2) (v 4) (w 2) (w 3)
    hb₂ hb₄ ht.2.1.le (hw 2).1
    (by simpa [hnext] using (hw 3).2)
    (by simpa [hnext] using hp 2) hc₂ (hn 2).1 (hn 3).1
  have h₄ := DiskCovering.N19.Lower.Residual.Hexagon.CentralLocal.point_bound hlocal (v 4) (v 0) (w 4) (w 5)
    hb₄ hb₀ ht.2.2.1.le (hw 4).1
    (by simpa [hnext] using (hw 5).2)
    (by simpa [hnext] using hp 4) hc₄ (hn 4).1 (hn 5).1
  have hpay₀ := (add_le_add (hn 0).2 (hn 1).2).trans h₀
  have hpay₂ := (add_le_add (hn 2).2 (hn 3).2).trans h₂
  have hpay₄ := (add_le_add (hn 4).2 (hn 5).2).trans h₄
  have hbeta := DiskCovering.Energy.SupportCapacity.CircumcircleChordBudget.three_unit_chords
    (face_vertex_equidistant role 0 hm₀ hm₂)
    (face_vertex_equidistant role 0 hm₀ hm₄) (face_vertex_rods role 0 hm₀)
  change Real.arcsin (length (vsub (v 0) (v 2))/2)+
    Real.arcsin (length (vsub (v 2) (v 4))/2)+
    Real.arcsin (length (vsub (v 4) (v 0))/2) ≤ Real.pi at hbeta
  have hresource := six_resource base raw hhex
  rw [← edge_resource raw hhex.2.2.1 role.start role.reverse] at hresource
  change 1-7*(4473/50000 : ℝ) < ∑ j : Fin 6, a j at hresource
  have ha₀ : a 0+a 1 ≤ 7/30-(3/32)*DiskCovering.Geometry.Basic.VectorAngle.angle (v 0) (v 2)+
      Real.arcsin (length (vsub (v 0) (v 2))/2)/12 := hpay₀
  have ha₂ : a 2+a 3 ≤ 7/30-(3/32)*DiskCovering.Geometry.Basic.VectorAngle.angle (v 2) (v 4)+
      Real.arcsin (length (vsub (v 2) (v 4))/2)/12 := hpay₂
  have ha₄ : a 4+a 5 ≤ 7/30-(3/32)*DiskCovering.Geometry.Basic.VectorAngle.angle (v 4) (v 0)+
      Real.arcsin (length (vsub (v 4) (v 0))/2)/12 := hpay₄
  have hnumeric : (7/10 : ℝ)-5*Real.pi/48 < 1-7*(4473/50000) := by
    linarith [Real.pi_gt_d2]
  have hsum := ht.2.2.2
  norm_num [Fin.sum_univ_succ] at hresource
  change (18689 / 50000 : ℝ) <
    a 0 + (a 1 + (a 2 + (a 3 + (a 4 + a 5)))) at hresource
  linarith

end
end DiskCovering.N19.Lower.Residual.Hexagon.CentralActual
