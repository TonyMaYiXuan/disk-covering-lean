module

public import DiskCovering.N19.Lower.Classification.HexagonPolar
public import DiskCovering.N19.Lower.Residual.RoleBinding

@[expose] public section

/-!
The two actual halves of a path-dual hexagon.  The complementary half
uses the proved model symmetry (fan: reverse, zigzag: shift by three).
The source parameters are therefore exactly role 1 or role 2, and its
three original responsibility owners are precisely the other three.
-/

namespace DiskCovering.N19.Lower.Classification.HexagonHalfRoles

open DiskCovering.N19.Lower.Classification.Model DiskCovering.N19.Lower.Classification.HexagonFaces DiskCovering.N19.Lower.Classification.HexagonPolar DiskCovering.N19.Lower.Energy.Scalar.RawTriangleCapacity

open scoped Classical BigOperators
noncomputable section

def halfSum {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (f : Fin raw.k → ℝ) : ℝ :=
  ∑ j ∈ ({0, 1, 2} : Finset (Fin 6)), f (edgeIndex raw hk start reverse j)

theorem halves_sum {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) (hkind : role.kind ≠ .central) (f : Fin raw.k → ℝ) :
    halfSum raw hk role.start role.reverse f +
      halfSum raw hk (role.other hkind).start (role.other hkind).reverse f = ∑ j : Fin raw.k, f j := by
  let left : Finset (Fin 6) := {0, 1, 2}
  let right : Finset (Fin 6) := {3, 4, 5}
  have hsets : left.image (edgeIndex raw hk (role.other hkind).start (role.other hkind).reverse) =
      right.image (edgeIndex raw hk role.start role.reverse) := by
    have h := congrArg (Finset.image (cycleCast raw hk))
      (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.other_first_edges role.kind role.start role.reverse hkind)
    change ({0, 1, 2} : Finset (Fin 6)).image (fun j =>
      cycleCast raw hk (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.edgeLabel
        (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.otherStart role.kind role.start role.reverse)
        (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.otherReverse role.kind role.reverse) j)) =
      ({3, 4, 5} : Finset (Fin 6)).image (fun j =>
        cycleCast raw hk (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.edgeLabel role.start role.reverse j))
    simpa only [Finset.image_image, Function.comp_def] using h
  have hother := congrArg (fun s : Finset (Fin raw.k) => ∑ j ∈ s, f j) hsets
  rw [Finset.sum_image (edgeIndex_bijective raw hk (role.other hkind).start
      (role.other hkind).reverse).1.injOn,
    Finset.sum_image (edgeIndex_bijective raw hk role.start role.reverse).1.injOn] at hother
  have hdis : Disjoint left right := by decide +kernel
  have hunion : left ∪ right = Finset.univ := by decide +kernel
  have hsplit := Finset.sum_union hdis (f := fun j => f (edgeIndex raw hk role.start role.reverse j))
  rw [hunion] at hsplit
  have htotal := Equiv.sum_comp (Equiv.ofBijective _
    (edgeIndex_bijective raw hk role.start role.reverse)) f
  change halfSum raw hk (role.other hkind).start (role.other hkind).reverse f = _ at hother
  rw [hother]
  exact hsplit.symm.trans htotal

theorem other_halfTurn (base : ScalarBase) {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) (hkind : role.kind ≠ .central) :
    halfTurn raw hk (role.other hkind).start (role.other hkind).reverse =
      1 - halfTurn raw hk role.start role.reverse := by
  have h := halves_sum role hkind (signedEdge raw)
  rw [sum_signedEdge, DiskCovering.N19.Lower.Classification.HexagonTurns.winding_one base raw hk] at h
  have hs : halfTurn raw hk role.start role.reverse +
      halfTurn raw hk (role.other hkind).start (role.other hkind).reverse = (1 : ℝ) := by
    simpa only [halfSum, halfTurn, turn, Nat.cast_one] using h
  linarith

theorem other_radial {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) (hkind : role.kind ≠ .central) :
    if role.kind = .fan then
      radial raw hk (role.other hkind).start (role.other hkind).reverse 0 =
        radial raw hk role.start role.reverse 0 ∧
      radial raw hk (role.other hkind).start (role.other hkind).reverse 3 =
        radial raw hk role.start role.reverse 3
    else
      radial raw hk (role.other hkind).start (role.other hkind).reverse 0 =
        radial raw hk role.start role.reverse 3 ∧
      radial raw hk (role.other hkind).start (role.other hkind).reverse 3 =
        radial raw hk role.start role.reverse 0 := by
  have h := DiskCovering.N19.Lower.Geometry.HexagonFourFaces.other_endpoints role.kind role.start role.reverse hkind
  by_cases hf : role.kind = .fan <;> simp only [hf, ite_true, ite_false] at h ⊢
  all_goals constructor
  all_goals dsimp [radial, cycleIndex, DiskCovering.N19.Lower.Geometry.HexagonFourFaces.relabelEquiv, HexagonFaces.FaceRole.other]
  all_goals try simp only [hf]
  all_goals first
    | exact congrArg (fun j => DiskCovering.N19.Lower.Energy.Scalar.RadialResource.cycleRadius raw (cycleCast raw hk j)) h.1
    | exact congrArg (fun j => DiskCovering.N19.Lower.Energy.Scalar.RadialResource.cycleRadius raw (cycleCast raw hk j)) h.2

def parameters {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6} (role : FaceRole raw hk) : Fin 3 → ℝ :=
  ![radial raw hk role.start role.reverse 0, radial raw hk role.start role.reverse 3,
    halfTurn raw hk role.start role.reverse]

def otherRole {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6} (role : FaceRole raw hk) : Fin 3 :=
  if role.kind = .fan then 1 else 2

theorem otherRole_cases {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6} (role : FaceRole raw hk) :
    otherRole role = 1 ∨ otherRole role = 2 := by
  unfold otherRole
  split_ifs <;> simp

theorem other_parameters (base : ScalarBase) {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) (hkind : role.kind ≠ .central) :
    parameters (role.other hkind) = Residual.Hexagon.RoleBinding.roleParameters (parameters role) (otherRole role) := by
  have hr := other_radial role hkind
  have hd := other_halfTurn base role hkind
  by_cases hf : role.kind = .fan <;> simp only [hf, ite_true, ite_false] at hr
  all_goals
    funext i
    fin_cases i <;> simp [parameters, otherRole, hf, Residual.Hexagon.RoleBinding.roleParameters, hr.1, hr.2, hd]

/-- Choosing a shorter half changes the actual relabeling only through
the proved model symmetry, so its four faces and six owners stay intact. -/
theorem exists_short (base : ScalarBase) {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) (hkind : role.kind ≠ .central) :
    ∃ short : FaceRole raw hk, short.kind = role.kind ∧
      halfTurn raw hk short.start short.reverse ≤ 1 / 2 := by
  by_cases hsmall : halfTurn raw hk role.start role.reverse ≤ 1 / 2
  · exact ⟨role, rfl, hsmall⟩
  · refine ⟨role.other hkind, rfl, ?_⟩
    rw [other_halfTurn base role hkind]
    linarith

theorem chord_formula (r s θ : ℝ) :
    sqDist (r, 0) (DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint s θ) =
      r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ := by
  have h := congrArg (fun x : ℝ => s ^ 2 * x) (Real.cos_sq_add_sin_sq θ)
  dsimp [sqDist, DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint]
  nlinarith

theorem half_chord {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) (hkind : role.kind ≠ .central) :
    sqDist (vertex raw hk role.start role.reverse 0)
      (vertex raw hk role.start role.reverse 3) ≤ 4 := by
  have h0 : (0 : Fin 6) ∈ DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face role.kind 1 := by
    cases h : role.kind <;> simp_all [DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face]
  have h3 : (3 : Fin 6) ∈ DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face role.kind 1 := by
    cases h : role.kind <;> simp_all [DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face]
  exact face_chord role 1 h0 h3

theorem half_radii_upper {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (hhex : HexagonFamily raw) (role : FaceRole raw hk) (hkind : role.kind ≠ .central) :
    radial raw hk role.start role.reverse 0 < 151 / 100 ∧
      radial raw hk role.start role.reverse 3 < 151 / 100 := by
  have hchord := half_chord role hkind
  rw [vertex_zero, third_vertex_polar, chord_formula] at hchord
  have hd : halfTurn raw hk role.start role.reverse ∈ Set.Icc (77 / 200 : ℝ) (123 / 200) :=
    ⟨(halfTurn_mem raw hhex role.start role.reverse).1.le,
      (halfTurn_mem raw hhex role.start role.reverse).2.le⟩
  exact Residual.Hexagon.AngularBounds.radii_upper (radial_lower raw hk role.start role.reverse 0)
    (radial_lower raw hk role.start role.reverse 3) hd hchord

theorem parameters_domain {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (hhex : HexagonFamily raw) (role : FaceRole raw hk) (hkind : role.kind ≠ .central)
    (hshort : halfTurn raw hk role.start role.reverse ≤ 1 / 2) :
    parameters role 0 ∈ Set.Icc (3 / 5 : ℝ) (151 / 100) ∧
    parameters role 1 ∈ Set.Icc (3 / 5 : ℝ) (151 / 100) ∧
    parameters role 2 ∈ Set.Icc (19 / 50 : ℝ) (1 / 2) := by
  have hl0 := radial_lower raw hk role.start role.reverse 0
  have hl3 := radial_lower raw hk role.start role.reverse 3
  have hu := half_radii_upper hhex role hkind
  have hd := halfTurn_mem raw hhex role.start role.reverse
  have hp0 : parameters role 0 = radial raw hk role.start role.reverse 0 := by
    simp [parameters]
  have hp1 : parameters role 1 = radial raw hk role.start role.reverse 3 := by
    simp [parameters]
  have hp2 : parameters role 2 = halfTurn raw hk role.start role.reverse := by
    simp [parameters]
  rw [hp0, hp1, hp2]
  exact ⟨⟨by linarith, hu.1.le⟩, ⟨by linarith, hu.2.le⟩,
    ⟨by linarith [hd.1], hshort⟩⟩

def capacities {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) (j : Fin 3) : ℝ :=
  raw.arc (raw.supportOwner (edgeIndex raw hk role.start role.reverse ⟨j.val, by omega⟩))

theorem capacities_eq_halfSum {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) :
    (∑ j : Fin 3, capacities role j) =
      halfSum raw hk role.start role.reverse (fun j => raw.arc (raw.supportOwner j)) := by
  have hthree (f : Fin 6 → ℝ) :
      (∑ j ∈ ({0, 1, 2} : Finset (Fin 6)), f j) = f 0 + f 1 + f 2 := by
    rw [Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({1, 2} : Finset (Fin 6))),
      Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({2} : Finset (Fin 6))),
      Finset.sum_singleton]
    ring
  unfold halfSum
  rw [hthree]
  norm_num [capacities, Fin.sum_univ_succ]
  ring

theorem capacities_pair {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) (hkind : role.kind ≠ .central) :
    (∑ j : Fin 3, capacities role j) + (∑ j : Fin 3, capacities (role.other hkind) j) =
      ∑ j : Fin raw.k, raw.arc (raw.supportOwner j) := by
  rw [capacities_eq_halfSum, capacities_eq_halfSum]
  exact halves_sum role hkind _

theorem capacities_resource (base : ScalarBase) {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (hhex : HexagonFamily raw) (role : FaceRole raw hk) (hkind : role.kind ≠ .central) :
    1 - 7 * Aplus < (∑ j : Fin 3, capacities role j) +
      (∑ j : Fin 3, capacities (role.other hkind) j) := by
  rw [capacities_pair role hkind]
  have hinj := DiskCovering.N19.Lower.Energy.Scalar.B14Finite.owner_injective raw (hhex.2.2.2.trans hk.symm)
  have hc : (Finset.univ.image raw.supportOwner).card = 6 := hhex.2.2.2
  have h := DiskCovering.N19.Lower.Energy.Scalar.StrictBudget.selected_arc_strict raw (Finset.univ.image raw.supportOwner)
    (by rw [hc, hhex.1]; norm_num)
  rw [Finset.sum_image hinj.injOn, hc, hhex.1] at h
  have hA : A < Aplus := by
    simpa only [Aplus, show (8946 / 100000 : ℝ) = 4473 / 50000 by norm_num]
      using base.A_precise
  norm_num at h
  linarith

end
end DiskCovering.N19.Lower.Classification.HexagonHalfRoles
