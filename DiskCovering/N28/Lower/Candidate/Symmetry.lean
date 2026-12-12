module

public import DiskCovering.N28.Lower.Candidate.Reaction
meta import DiskCovering.N28.Lower.Candidate.Reaction

@[expose] public section

/-! The physical rod weights commute with reflection even for the three
self-reflected interior contacts. Express each barycentric coefficient by its
opposite triangle, so the ordering of the two opposite owners is immaterial. -/
namespace DiskCovering.N28.Lower.Candidate.Symmetry
open Geometry.Basic (cross length vsmul vsub)
open Geometry.Circle (mirror mirror_involutive sqDist_mirror)
open Energy.Graph (divergence scalarDivergence weightedForce)
open Root Root.Expr Upper DiskCovering.N28.Lower.Candidate.Reaction
open scoped BigOperators
noncomputable section

def contactMirror (j : Fin 43) : Fin 43 :=
  ((List.finRange 43).find? fun k => (members (contact j)).all fun i =>
    (members (contact k)).contains (reflection i) && decide ((members (contact j)).length =
      (members (contact k)).length)).getD j

def ownerOf (e : Fin 113) := owner (contact (contactOfRod e)) (slot e)
def rodMirror (e : Fin 113) : Fin 113 :=
  ((List.finRange 113).find? fun i => decide (contactOfRod i = contactMirror (contactOfRod e) ∧
    ownerOf i = reflection (ownerOf e))).getD e

def others (e : Fin 113) : Fin 28 × Fin 28 :=
  let c := contact (contactOfRod e)
  let s := slot e
  match c with
  | .boundary a b => if s=0 then (b,b) else (a,a)
  | .interior a b c => if s=0 then (b,c) else if s=1 then (c,a) else (a,b)

private theorem map_contact : ∀ j : Fin 43,
    orbit (contactMirror j) = orbit j ∧ contactMirror (contactMirror j) = j ∧
    (∀ i ∈ members (contact j), reflection i ∈ members (contact (contactMirror j))) ∧
    isBoundary (contact (contactMirror j)) = isBoundary (contact j) ∧
    (if contactMirror j = j then isBoundary (contact j) = false else
      (j = representative (orbit j) ∧ contactMirror j ≠ representative (orbit j)) ∨
      (j ≠ representative (orbit j) ∧ contactMirror j = representative (orbit j))) := by native_decide

theorem map_rod : ∀ e : Fin 113, rodMirror (rodMirror e) = e ∧
    contactOfRod (rodMirror e) = contactMirror (contactOfRod e) ∧
    ownerOf (rodMirror e) = reflection (ownerOf e) ∧
    (others (rodMirror e) = (reflection (others e).1,reflection (others e).2) ∨
     others (rodMirror e) = (reflection (others e).2,reflection (others e).1)) := by native_decide

private theorem self_witness (j : Fin 43) (hj : contactMirror j = j) :
    witness j = mirror (witness j) := by
  have hc := (map_contact j).2.2.2.2
  rw [ite_eq_left hj] at hc
  cases he : contact j with
  | boundary a b => simp [he,isBoundary] at hc
  | interior a b c =>
    have hdet : cross (vsub (centers b) (centers a)) (vsub (centers c) (centers a)) ≠ 0 := by
      simpa [he,denExpr,centers,centerAt] using denominator_ne_zero j
    have hdist (i : Fin 28) (hi : i ∈ members (contact j)) :
        sqDist (witness j) (centers i) = radius^2 ∧
        sqDist (mirror (witness j)) (centers i) = radius^2 := by
      have hm := (map_contact j).2.2.1 i hi
      rw [hj] at hm
      have h := direct_contact_rod exactRoot_isRoot j _ hm
      rw [reflected_center] at h
      refine ⟨direct_contact_rod exactRoot_isRoot j i hi,?_⟩
      calc
        _ = sqDist (mirror (witness j)) (mirror (mirror (centers i))) := by rw [mirror_involutive]
        _ = _ := (sqDist_mirror _ _).trans h
    have ha := hdist a (by simp [he,members])
    have hb := hdist b (by simp [he,members])
    have hd := hdist c (by simp [he,members])
    apply Geometry.Rod.TriangleWitnessContainment.gap_injective hdet <;>
      simp [Geometry.Rod.TriangleWitnessContainment.gap,ha.1,ha.2,hb.1,hb.2,hd.1,hd.2]

theorem witness_mirror (j : Fin 43) : witness (contactMirror j) = mirror (witness j) := by
  by_cases he : contactMirror j = j
  · rw [he]; exact self_witness j he
  · have hh := (map_contact j).2.2.2.2
    rw [ite_eq_right he] at hh
    have hr := map_contact j |>.1
    have hroot (i : Fin 43) : witness i = pointAt exactRoot (contactWitness i) :=
      direct_witness_eq exactRoot_isRoot i
    rw [hroot,hroot]
    unfold contactWitness
    rw [hr]
    rcases hh with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [ite_eq_right h₂,ite_eq_left h₁,mirrorE_eval]
    · rw [ite_eq_left h₂,ite_eq_right h₁,mirrorE_eval,mirror_involutive]

def angular (w a b : Point) := cross w b / (cross w b-cross w a)
def triangle (w a b c : Point) := cross (vsub b w) (vsub c w) / cross (vsub b a) (vsub c a)

private theorem angular_mirror (w a b : Point) :
    angular (mirror w) (mirror a) (mirror b) = angular w a b := by
  have hc (x y : Point) : cross (mirror x) (mirror y) = -cross x y := by
    dsimp [mirror,cross]; ring
  unfold angular
  rw [hc,hc,show -cross w b - -cross w a = -(cross w b-cross w a) by ring,neg_div_neg_eq]

private theorem triangle_swap (w a b c : Point) : triangle w a c b = triangle w a b c := by
  have h (x y : Point) : cross y x = -(cross x y) := by dsimp [cross]; ring
  unfold triangle
  rw [h (vsub b w) (vsub c w),h (vsub b a) (vsub c a),neg_div_neg_eq]

private theorem triangle_mirror (w a b c : Point) :
    triangle (mirror w) (mirror a) (mirror b) (mirror c) = triangle w a b c := by
  have h (x y z : Point) : cross (vsub (mirror x) (mirror z)) (vsub (mirror y) (mirror z)) =
      -cross (vsub x z) (vsub y z) := by dsimp [mirror,vsub,cross]; ring
  simp only [triangle,h,neg_div_neg_eq]

def symmetricShare (e : Fin 113) :=
  let w := witness (contactOfRod e)
  let a := centers (ownerOf e)
  let b := centers (others e).1
  let c := centers (others e).2
  if isBoundary (contact (contactOfRod e)) then angular w a b else triangle w a b c

private theorem share_formula (e : Fin 113) :
    eval exactRoot (shareExpr (contact (contactOfRod e)) (slot e)) = symmetricShare e := by
  have hslot : ∀ e : Fin 113, if isBoundary (contact (contactOfRod e)) then slot e=0 ∨ slot e=1
      else slot e=0 ∨ slot e=1 ∨ slot e=2 := by native_decide
  have hs := hslot e
  have hd := denominator_ne_zero (contactOfRod e)
  cases h : contact (contactOfRod e) with
  | boundary a b =>
    simp only [h,isBoundary,ite_true] at hs
    rcases hs with hs | hs <;>
      simp [symmetricShare,ownerOf,others,h,hs,isBoundary,witness,shareExpr,shareCoordinates,
        shareCoefficients,owner,denExpr,centers,centerAt,angular,eval] at hd ⊢ <;>
      field_simp [hd,sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hd))] <;> ring
  | interior a b c =>
    simp only [h,isBoundary] at hs
    have heq (A B C : Point) :
        cross (vsub C B) (vsub A B) = cross (vsub B A) (vsub C A) ∧
        cross (vsub A C) (vsub B C) = cross (vsub B A) (vsub C A) := by
      constructor <;> dsimp [cross,vsub] <;> ring
    rcases hs with hs | hs | hs <;>
      simp [symmetricShare,ownerOf,others,h,hs,isBoundary,witness,shareExpr,shareCoordinates,
        shareCoefficients,owner,denExpr,centers,centerAt,triangle,eval] at hd ⊢ <;>
      (try simp only [(heq (pointAt exactRoot (centerExpr a)) (pointAt exactRoot (centerExpr b))
        (pointAt exactRoot (centerExpr c))).1,(heq (pointAt exactRoot (centerExpr a))
        (pointAt exactRoot (centerExpr b)) (pointAt exactRoot (centerExpr c))).2]) <;>
      field_simp [hd] <;> dsimp [cross,vsub] <;> ring

private theorem boundary_others : ∀ e : Fin 113, isBoundary (contact (contactOfRod e)) = true →
    (others e).1 = (others e).2 := by native_decide

theorem weight_mirror (e : Fin 113) : criticalWeight (rodMirror e) = criticalWeight e := by
  let j := contactOfRod e
  obtain ⟨_,hc,ha,ho⟩ := map_rod e
  have hr := (map_contact (contactOfRod e)).1
  have hb := (map_contact (contactOfRod e)).2.2.2.1
  have hcenter (i : Fin 28) : centers (reflection i) = mirror (centers i) := reflected_center _ i
  have hshare : symmetricShare (rodMirror e) = symmetricShare e := by
    dsimp only [symmetricShare]
    rw [hc,hb,ha,hcenter,witness_mirror]
    rcases ho with ho | ho
    · simp only [ho,hcenter,triangle_mirror,angular_mirror]
    · simp only [ho,hcenter,triangle_mirror,angular_mirror]
      by_cases h : isBoundary (contact (contactOfRod e)) = true
      · simp only [ite_eq_left h,boundary_others _ h]
      · simp only [ite_eq_right h,triangle_swap (witness _) (centers (ownerOf e))
          (centers (others e).1) (centers (others e).2)]
  have hw (k : Fin 113) : criticalWeight k = contactWeight (contactOfRod k)*symmetricShare k := by
    unfold criticalWeight weightExpr
    rw [eval_prod,share_formula]
    simp [contactWeight,eval]
  rw [hw,hw,hshare]
  simp only [contactWeight,hc,hr]

def perm : Fin 113 ≃ Fin 113 :=
  ⟨rodMirror,rodMirror,fun e => (map_rod e).1,fun e => (map_rod e).1⟩

theorem stress_mirror (e : Fin 113) : stress (rodMirror e) = mirror (stress e) := by
  have h (k : Fin 113) : stress k = vsmul (criticalWeight k)
      (vsub (witness (contactOfRod k)) (centers (ownerOf k))) := by
    simp [stress,weightedForce,rod_incidence,node_witness,actual_centers,ownerOf,witness]
  rw [h,h,weight_mirror,(map_rod e).2.1,(map_rod e).2.2.1,witness_mirror]
  change vsmul _ (vsub _ (centerAt exactRoot (reflection (ownerOf e)))) = _
  rw [reflected_center]
  change vsmul _ (vsub _ (mirror (centers (ownerOf e)))) = _
  apply Prod.ext
  · rfl
  · dsimp [vsub, vsmul, mirror]
    ring

theorem center_force (i : Fin 28) :
    force ((reflection i).castLE (by decide)) = mirror (force (i.castLE (by decide))) := by
  let f (i : Fin 28) (g : Fin 113 → ℝ) := ∑ e, if ownerOf e = i then g e else 0
  have form (v : Fin 28) : force (v.castLE (by decide)) =
      (-(f v (fun e => (stress e).1)),-(f v (fun e => (stress e).2))) := by
    have hn : ∀ e : Fin 113, ∀ v : Fin 28, (rods e).1 ≠ v.castLE (by decide) := by native_decide
    have he (e : Fin 113) :
        (rods e).2 = v.castLE (by decide) ↔ ownerOf e = v := by
      rw [rod_incidence]
      simp [ownerOf,Fin.ext_iff]
    apply Prod.ext <;>
      simp [force,divergence,scalarDivergence,f,hn,he]
  have ri : ∀ a : Fin 28, reflection (reflection a) = a := by native_decide
  have inj : Function.Injective reflection := Function.LeftInverse.injective ri
  have sum (g : Fin 113 → ℝ) : f (reflection i) g = f i (fun e => g (rodMirror e)) := by
    have h := Equiv.sum_comp perm (fun e => if ownerOf e = reflection i then g e else 0)
    simpa only [f,perm,Equiv.coe_fn_mk,fun e => (map_rod e).2.2.1,inj.eq_iff] using h.symm
  rw [form,form,sum,sum]
  have negsum : f i (fun e => -(stress e).2) = -f i (fun e => (stress e).2) := by
    dsimp only [f]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> simp
  simp only [stress_mirror,mirror,negsum,neg_neg]

end
end DiskCovering.N28.Lower.Candidate.Symmetry
