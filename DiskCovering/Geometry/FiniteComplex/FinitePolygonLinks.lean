module

public import DiskCovering.Geometry.FiniteComplex.FinitePolygonFilling
public import DiskCovering.Combinatorics.RootBlockPaths

@[expose] public section

/-! Connected vertex links are proved from the cycle-filling theorem and
the actual boundary cycle.  Deleting any boundary vertex leaves a genuine
boundary path through all other vertices.  A hypothetical link separation
would give a star cochain vanishing on every face but not on a closed walk.
-/

namespace DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex.Data

open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles Combinatorics.RootBlock
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F] (C : Data n F)

theorem iterate_ne_self (_C : Data n F) (v : Fin n) {k : ℕ} (hk : 0<k) (hkn : k<n) :
    (finRotate n)^[k] v ≠ v := by
  intro he
  have hv := congrArg Fin.val he
  rw [finRotate_iterate_val] at hv
  by_cases hlt : v.val+k<n
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hv
    omega

theorem exists_shift (_C : Data n F) (v x : Fin n) (hx : x≠v) :
    ∃ k : ℕ,0<k ∧ k<n ∧ (finRotate n)^[k] v=x := by
  have hvx : v.val≠x.val := fun he => hx (Fin.ext he.symm)
  by_cases hlt : v.val<x.val
  · refine ⟨x.val-v.val,by omega,by omega,?_⟩
    apply Fin.ext
    rw [finRotate_iterate_val,show v.val+(x.val-v.val)=x.val by omega,
      Nat.mod_eq_of_lt x.isLt]
  · refine ⟨n-v.val+x.val,by omega,by omega,?_⟩
    apply Fin.ext
    rw [finRotate_iterate_val,show v.val+(n-v.val+x.val)=n+x.val by omega]
    simp [Nat.mod_eq_of_lt x.isLt]

theorem avoiding_boundary_path (v a b : Fin n) (ha : a≠v) (hb : b≠v) :
    ∃ p : C.graph.Walk a b,v∉p.support := by
  have horbit (k : ℕ) (hk : 0<k) (hkn : k<n) :
      Avoid C.graph.Adj v (finRotate n v) ((finRotate n)^[k] v) := by
    revert hk hkn
    induction k with
    | zero => intro hk hkn; omega
    | succ k ih =>
      intro hk hkn
      by_cases hk0 : k=0
      · subst k
        simpa using avoid_refl C.graph.Adj
          (next_ne (by have := C.size_ge_three; omega) v)
      · have hprev := ih (by omega) (by omega)
        rw [Function.iterate_succ_apply']
        exact hprev.tail C.graph.Adj (by
          simpa only [Function.iterate_succ_apply'] using C.iterate_ne_self v hk hkn)
          (C.boundary_step _)
  obtain ⟨ka,hka,hkan,hkaeq⟩ := C.exists_shift v a ha
  obtain ⟨kb,hkb,hkbn,hkbeq⟩ := C.exists_shift v b hb
  have hpa := horbit ka hka hkan
  have hpb := horbit kb hkb hkbn
  rw [hkaeq] at hpa
  rw [hkbeq] at hpb
  have hp := (hpa.symm C.graph.Adj (fun _ _ hh => hh.symm)).trans C.graph.Adj hpb
  exact exists_walk_of_avoid C.graph hp

def starWeight (v : Fin n) (χ : Fin n→ZMod 2) (e : C.Edge) : ZMod 2 :=
  if v∈e.val then ∑ j∈e.val,χ j else 0

theorem starWeight_edge (v : Fin n) (χ : Fin n→ZMod 2) {a b : Fin n}
    (hab : C.graph.Adj a b) :
    C.starWeight v χ (C.edgeOfAdj hab)=
      if v=a ∨ v=b then χ a+χ b else 0 := by
  simp [starWeight,edgeOfAdj,hab.1]

theorem starWeight_face_sum (v : Fin n) (χ : Fin n→ZMod 2) (hχv : χ v=0)
    (f : F)
    (hsame : v∈(C.tri f).vertices → ∀ a∈(C.tri f).vertices,
      ∀ b∈(C.tri f).vertices,a≠v→b≠v→χ a=χ b) :
    (∑ e : C.Edge,C.starWeight v χ e*C.faceBoundary f e)=0 := by
  have hsum : (∑ e : C.Edge,C.starWeight v χ e*C.faceBoundary f e)=
      ∑ i : Fin 3,C.starWeight v χ (C.faceEdge f i) := by
    simp_rw [C.faceBoundary_sum f,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    simp
  rw [hsum]
  let t := C.tri f
  have hd := C.distinct f
  by_cases hva : v=t.a
  · have he := hsame (by simp [← hva,FiniteLinkEuler.Triangle.vertices,t])
      t.b (by simp [FiniteLinkEuler.Triangle.vertices,t]) t.c (by simp [FiniteLinkEuler.Triangle.vertices,t])
      (by simpa [hva,t] using hd.1.symm) (by simpa [hva,t] using hd.2.2)
    have hz : χ t.a=0 := by simpa [hva] using hχv
    simp [Fin.sum_univ_succ,faceEdge,C.starWeight_edge,hva,t,
      hd.1,hd.2.2.symm,hz,he]
  by_cases hvb : v=t.b
  · have he := hsame (by simp [← hvb,FiniteLinkEuler.Triangle.vertices,t])
      t.a (by simp [FiniteLinkEuler.Triangle.vertices,t]) t.c (by simp [FiniteLinkEuler.Triangle.vertices,t])
      (by simpa [hvb,t] using hd.1) (by simpa [hvb,t] using hd.2.1.symm)
    have hz : χ t.b=0 := by simpa [hvb] using hχv
    simp [Fin.sum_univ_succ,faceEdge,C.starWeight_edge,hvb,t,
      hd.2.1,hd.1.symm,hz,he]
  by_cases hvc : v=t.c
  · have he := hsame (by simp [← hvc,FiniteLinkEuler.Triangle.vertices,t])
      t.a (by simp [FiniteLinkEuler.Triangle.vertices,t]) t.b (by simp [FiniteLinkEuler.Triangle.vertices,t])
      (by simpa [hvc,t] using hd.2.2.symm) (by simpa [hvc,t] using hd.2.1)
    have hz : χ t.c=0 := by simpa [hvc] using hχv
    simp [Fin.sum_univ_succ,faceEdge,C.starWeight_edge,hvc,t,
      hd.2.2,hd.2.1.symm,hz,he]
  · simp [Fin.sum_univ_succ,faceEdge,C.starWeight_edge,hva,hvb,hvc,t]

theorem link_connected (v a b : Fin n) (hva : C.graph.Adj v a)
    (hvb : C.graph.Adj v b) : (triangleLinkGraph C.tri v).Reachable a b := by
  by_contra hnot
  let χ : Fin n→ZMod 2 := fun j =>
    if j=v then 0 else if (triangleLinkGraph C.tri v).Reachable a j then 1 else 0
  have hχv : χ v=0 := by simp [χ]
  have hχa : χ a=1 := by simp [χ,hva.ne.symm]
  have hχb : χ b=0 := by simp [χ,hvb.ne.symm,hnot]
  have hχedge {x y : Fin n} (hxy : (triangleLinkGraph C.tri v).Adj x y) : χ x=χ y := by
    have he : (triangleLinkGraph C.tri v).Reachable a x ↔
        (triangleLinkGraph C.tri v).Reachable a y :=
      ⟨fun hh => hh.trans hxy.reachable,fun hh => hh.trans hxy.symm.reachable⟩
    simp only [χ,ite_eq_right hxy.2.1,ite_eq_right hxy.2.2.1,he]
  let w := C.starWeight v χ
  have hface (f : F) : (∑ e : C.Edge,w e*C.faceBoundary f e)=0 := by
    apply C.starWeight_face_sum v χ hχv f
    intro hvf x hxf y hyf hxv hyv
    by_cases hxy : x=y
    · exact congrArg χ hxy
    exact hχedge ⟨hxy,hxv,hyv,f,hvf,hxf,hyf⟩
  obtain ⟨p,hpv⟩ := C.avoiding_boundary_path v a b hva.ne.symm hvb.ne.symm
  have hp0 : C.integral w p=0 :=
    C.integral_zero_of_avoid w v (fun e he => by simp [w,starWeight,he]) p hpv
  let back : C.graph.Walk b v := .cons hvb.symm .nil
  let loop : C.graph.Walk v v := .cons hva (p.append back)
  have hzero := C.closed_integral_zero w hface loop
  have hvalue : C.integral w loop=1 := by
    rw [show loop=.cons hva (p.append back) from rfl,integral_cons,
      integral_append,hp0]
    simp [back,w,C.starWeight_edge,hχv,hχa,hχb]
  rw [hvalue] at hzero
  norm_num at hzero

end
end DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex.Data
