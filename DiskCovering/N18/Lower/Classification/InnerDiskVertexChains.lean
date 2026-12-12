module

public import DiskCovering.N18.Lower.Classification.InnerDiskChains
public import DiskCovering.N18.Lower.Classification.ActualDiskAffine

@[expose] public section

/-!
The elementary maximum principle needed for the *actual* BB bags.

No Jordan separation statement is included as a hypothesis.  A filling
coefficient is constant around every vertex away from its boundary chain.
Consequently an interior vertex at which a linear functional is maximal
would force a larger neighbour into the same filling.  The finite maximum
principle puts the filling in every half-plane containing its boundary.

The geometric input used by the eventual actual-disk specialization is the
strict local maximum principle for an interior site.  It is substantially
weaker than a disk, cap, fan, or normal-form existence statement.
-/

namespace DiskCovering.N18.Lower.Classification.InnerDiskChains

open scoped BigOperators Classical
open SimpleGraph

noncomputable section

variable {V E F : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

def fillingVertices (vertices : F → Finset V) (coeff : F → ZMod 2) : Finset V :=
  Finset.univ.filter (fun v => ∃ f, coeff f ≠ 0 ∧ v ∈ vertices f)

omit [DecidableEq F] in
theorem mem_fillingVertices (vertices : F → Finset V) (coeff : F → ZMod 2) (v : V) :
    v ∈ fillingVertices vertices coeff ↔ ∃ f, coeff f ≠ 0 ∧ v ∈ vertices f := by
  simp only [fillingVertices,Finset.mem_filter,Finset.mem_univ,true_and]

omit [Fintype E] [DecidableEq E] in
/-- Away from the chain boundary a selected face selects the entire star.
The paths are paths in the actual link, not in a graph chosen after the
filling is known. -/
theorem selected_star_of_uncut_vertex
    (vertices : F → Finset V) (near : V → E → Prop)
    (incident : F → E → Prop) [DecidableRel incident]
    (coeff : F → ZMod 2) (v : V)
    (hcount : ∀ e, (incidentFaces incident e).card ≤ 2)
    (hzero : ∀ e, near v e → boundary incident coeff e = 0)
    (hlink : ∀ f g, v ∈ vertices f → v ∈ vertices g →
      (Geometry.FiniteComplex.FiniteLinkIncidence.localFaceGraph (near v) incident).Reachable f g)
    (hv : v ∈ fillingVertices vertices coeff) :
    ∀ f, v ∈ vertices f → coeff f ≠ 0 := by
  obtain ⟨g,hg,hvg⟩ := (mem_fillingVertices vertices coeff v).1 hv
  intro f hvf hf
  have heq := coefficients_equal_on_local_path (near v) incident coeff
    hcount hzero (hlink g f hvg hvf)
  exact hg (heq.trans hf)

omit [Fintype V] in
/-- Finite maximum principle in a form that also handles an empty boundary:
if an element of a nonempty finite set is not on the boundary, it has a
strictly larger element.  Hence every value is bounded by a boundary value.
-/
theorem finite_maximum_on_boundary (selected boundary : Finset V) (value : V → ℝ)
    (hstep : ∀ v ∈ selected, v ∉ boundary →
      ∃ w ∈ selected, value v < value w) :
    ∀ v ∈ selected, ∃ b ∈ boundary, value v ≤ value b := by
  intro v hv
  let values := selected.image value
  have hvalues : values.Nonempty := ⟨value v,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩
  obtain ⟨b,hb,hbvalue⟩ := Finset.mem_image.mp (Finset.max'_mem values hvalues)
  have hmax (w : V) (hw : w ∈ selected) : value w ≤ value b := by
    rw [hbvalue]
    exact Finset.le_max' values _ (Finset.mem_image.mpr ⟨w,hw,rfl⟩)
  have hboundary : b ∈ boundary := by
    by_contra hn
    obtain ⟨w,hw,hbw⟩ := hstep b hb hn
    exact (not_lt_of_ge (hmax w hw)) hbw
  exact ⟨b,hboundary,hmax v hv⟩

omit [Fintype E] [DecidableEq E] in
/-- The selected vertices lie on the same strict side of a line as the
boundary, provided a nonboundary selected vertex has its entire star and
the actual neighbour graph has the local maximum property. -/
theorem filling_halfplane_of_local_maximum
    (vertices : F → Finset V) (near : V → E → Prop)
    (incident : F → E → Prop) [DecidableRel incident]
    (coeff : F → ZMod 2) (boundaryVertices : Finset V)
    (G : SimpleGraph V) (value : V → ℝ) (a : ℝ)
    (hcount : ∀ e, (incidentFaces incident e).card ≤ 2)
    (hzero : ∀ v, v ∉ boundaryVertices → ∀ e, near v e →
      boundary incident coeff e = 0)
    (hlink : ∀ v f g, v ∈ vertices f → v ∈ vertices g →
      (Geometry.FiniteComplex.FiniteLinkIncidence.localFaceGraph (near v) incident).Reachable f g)
    (hedge : ∀ v w, G.Adj v w → ∃ f, v ∈ vertices f ∧ w ∈ vertices f)
    (hlocal : ∀ v ∈ fillingVertices vertices coeff, v ∉ boundaryVertices →
      ∃ w, G.Adj v w ∧ value w < value v)
    (hboundary : ∀ v ∈ boundaryVertices, a < value v) :
    ∀ v ∈ fillingVertices vertices coeff, a < value v := by
  have hstep : ∀ v ∈ fillingVertices vertices coeff, v ∉ boundaryVertices →
      ∃ w ∈ fillingVertices vertices coeff, -value v < -value w := by
    intro v hv hn
    obtain ⟨w,hvw,hwvalue⟩ := hlocal v hv hn
    obtain ⟨f,hvf,hwf⟩ := hedge v w hvw
    have hf := selected_star_of_uncut_vertex vertices near incident coeff v hcount
      (hzero v hn) (hlink v) hv f hvf
    exact ⟨w,(mem_fillingVertices vertices coeff w).2 ⟨f,hf,hwf⟩,
      neg_lt_neg hwvalue⟩
  intro v hv
  obtain ⟨b,hb,hvb⟩ := finite_maximum_on_boundary
    (fillingVertices vertices coeff) boundaryVertices (fun v => -value v) hstep v hv
  have hba := hboundary b hb
  linarith

omit [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] in
/-- Equality of face coefficients propagates along any vertex walk once
each vertex star has a constant coefficient. -/
theorem coefficients_equal_along_vertex_walk
    (vertices : F → Finset V) (coeff : F → ZMod 2) (G : SimpleGraph V)
    (hstar : ∀ v f g, v ∈ vertices f → v ∈ vertices g → coeff f = coeff g)
    (hedge : ∀ v w, G.Adj v w → ∃ f, v ∈ vertices f ∧ w ∈ vertices f)
    {u v : V} (p : G.Walk u v) :
    ∀ f g, u ∈ vertices f → v ∈ vertices g → coeff f = coeff g := by
  induction p with
  | nil => exact hstar _
  | cons h p ih =>
      intro f g hf hg
      obtain ⟨q,huq,hvq⟩ := hedge _ _ h
      exact (hstar _ f q hf huq).trans (ih q g hvq hg)

omit [Fintype V] in
omit [Fintype F] [DecidableEq F] in
/-- The same statement restricted to a designated vertex set.  This is the
form used for the connected II skeleton: a BB chain cuts none of its stars.
-/
theorem coefficients_equal_on_connected_inner_graph
    (vertices : F → Finset V) (coeff : F → ZMod 2)
    (inner : Finset V) (G : SimpleGraph {v // v ∈ inner})
    (hconnected : G.Connected)
    (hstar : ∀ v ∈ inner, ∀ f g, v ∈ vertices f → v ∈ vertices g →
      coeff f = coeff g)
    (hedge : ∀ v w, G.Adj v w →
      ∃ f, v.val ∈ vertices f ∧ w.val ∈ vertices f)
    (u v : {v // v ∈ inner}) (f g : F)
    (hf : u.val ∈ vertices f) (hg : v.val ∈ vertices g) : coeff f = coeff g := by
  let lifted : F → Finset {v // v ∈ inner} :=
    fun f => Finset.univ.filter (fun v => v.val ∈ vertices f)
  have hmem (a : {v // v ∈ inner}) (q : F) :
      a ∈ lifted q ↔ a.val ∈ vertices q := by simp [lifted]
  obtain ⟨p⟩ := hconnected.preconnected u v
  apply coefficients_equal_along_vertex_walk lifted coeff G
    (fun a q r hq hr => hstar a.val a.property q r ((hmem a q).1 hq) ((hmem a r).1 hr))
    (fun a b hab => by
      obtain ⟨q,hqa,hqb⟩ := hedge a b hab
      exact ⟨q,(hmem a q).2 hqa,(hmem b q).2 hqb⟩)
    p f g ((hmem u f).2 hf) ((hmem v g).2 hg)

end
end DiskCovering.N18.Lower.Classification.InnerDiskChains

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (dot)

open scoped BigOperators Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem Barycentric.dot_eval {c : V → Point} {s : Finset V} {x : Point}
    (b : Barycentric c s x) (d : Point) :
    dot d x = ∑ i, b.weight i * dot d (c i) := by
  dsimp [dot]
  rw [← b.first,← b.second]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Strict affine half-planes are closed under a finite convex combination;
strictness follows from mass one and a positive coefficient, even if some
of the other coefficients vanish. -/
theorem Barycentric.dot_pos {c : V → Point} {s : Finset V} {x : Point}
    (b : Barycentric c s x) (d : Point)
    (hpos : ∀ i ∈ s, 0 < dot d (c i)) : 0 < dot d x := by
  have hweight : ∃ i, 0 < b.weight i := by
    by_contra hn
    push Not at hn
    have hz : ∀ i, b.weight i = 0 := fun i => le_antisymm (hn i) (b.nonneg i)
    simpa [hz] using b.mass
  obtain ⟨i,hi⟩ := hweight
  have his : i ∈ s := by
    by_contra hn
    rw [b.supported i hn] at hi
    exact (lt_irrefl 0) hi
  rw [b.dot_eval d]
  apply Finset.sum_pos'
  · intro j _
    by_cases hj : j ∈ s
    · exact mul_nonneg (b.nonneg j) (hpos j hj).le
    · rw [b.supported j hj,zero_mul]
  · exact ⟨i,Finset.mem_univ _,mul_pos hi (hpos i his)⟩

theorem hull_avoids_zero_of_dot_pos {c : V → Point} {s : Finset V} (d : Point)
    (hpos : ∀ i ∈ s, 0 < dot d (c i)) : ¬ Hull c s (0,0) := by
  rintro ⟨b⟩
  have h := b.dot_pos d hpos
  simp [dot] at h

end
end DiskCovering.N18.Lower.Classification.ActualDisk
