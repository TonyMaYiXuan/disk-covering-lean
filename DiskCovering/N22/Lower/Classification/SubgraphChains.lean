module

public import DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling

@[expose] public section

/-!
Restriction of finite graph chains, retaining the original vertex and edge
labels.  These elementary linear algebra facts are used for the actual
filling and its complement.  In particular, the extra complement cycle is
proved independent from its original filling coefficients; it is not an
assumed topological hole count.
-/

namespace DiskCovering.N22.Lower.Classification.SubgraphChains

open Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical
noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E]

def source (src : E → V) (S : Finset V) (T : Finset E)
    (hs : ∀ e∈T,src e∈S) : T → S := fun e => ⟨src e.val,hs e.val e.property⟩

def restrict {K : Type*} (T : Finset E) (z : E → K) : T → K := fun e => z e.val

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem source_ne (src dst : E → V) (S : Finset V) (T : Finset E)
    (hs : ∀ e∈T,src e∈S) (hd : ∀ e∈T,dst e∈S)
    (hne : ∀ e,src e≠dst e) :
    ∀ e,source src S T hs e≠source dst S T hd e := by
  intro e h
  exact hne e.val (congrArg Subtype.val h)

omit [Fintype V] [DecidableEq E] in
/-- A closed chain whose support lies in the selected edge set remains
closed after restricting to the selected vertices and edges. -/
theorem closed_restrict (src dst : E → V) (S : Finset V) (T : Finset E)
    (hs : ∀ e∈T,src e∈S) (hd : ∀ e∈T,dst e∈S)
    (z : E → ZMod 2) (hz : ∀ e∉T,z e=0)
    (hclosed : (incidence src dst).mulVecLin z=0) :
    (incidence (source src S T hs) (source dst S T hd)).mulVecLin
      (restrict T z)=0 := by
  funext v
  have hv := congrFun hclosed v.val
  change (∑ e:T,(if v=source src S T hs e ∨ v=source dst S T hd e
    then (1 : ZMod 2) else 0)*z e.val)=0
  have heq (e:T) :
      (v=source src S T hs e ∨ v=source dst S T hd e) ↔
        (v.val=src e.val ∨ v.val=dst e.val) := by
    simp only [source,Subtype.ext_iff]
  simp_rw [heq]
  rw [Finset.sum_coe_sort T (fun e => (if v.val=src e ∨ v.val=dst e then (1 : ZMod 2) else 0)*z e)]
  calc
    (∑ e∈T,(if v.val=src e ∨ v.val=dst e then (1 : ZMod 2) else 0)*z e) =
        ∑ e:E,(if v.val=src e ∨ v.val=dst e then (1 : ZMod 2) else 0)*z e := by
          apply Finset.sum_subset (Finset.subset_univ T)
          intro e _ he
          simp only [hz e he,mul_zero]
    _ = 0 := by
      simpa only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,incidence,
        Pi.zero_apply] using hv

omit [Fintype E] in
/-- Restriction loses no relation if every vector is supported on `T`. -/
theorem independent_restrict {K F : Type*} [Field K] [Fintype F]
    (T : Finset E) (v : F → E → K)
    (hv : LinearIndependent K v) (hsupport : ∀ f e,e∉T → v f e=0) :
    LinearIndependent K (fun f => restrict T (v f)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha f
  have hglobal : (∑ j,a j • v j)=0 := by
    funext e
    by_cases he : e∈T
    · have h := congrFun ha ⟨e,he⟩
      simpa only [restrict,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using h
    · simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro j _
      rw [hsupport j e he,smul_zero]
  exact (Fintype.linearIndependent_iff.mp hv) a hglobal f

omit [DecidableEq E] in
/-- Independent closed chains cannot outnumber the cycle-space rank.
The natural-number formulation avoids subtraction at empty edge sets. -/
theorem independent_cycles_card {F : Type*} [Fintype F] [Nonempty V]
    (src dst : E → V) (hne : ∀ e,src e≠dst e)
    (hconnected : LabelConnected src dst) (v : F → E → ZMod 2)
    (hv : LinearIndependent (ZMod 2) v)
    (hclosed : ∀ f,(incidence src dst).mulVecLin (v f)=0) :
    Fintype.card F+Fintype.card V≤Fintype.card E+1 := by
  let P := Submodule.span (ZMod 2) (Set.range v)
  have hP : P≤LinearMap.ker (incidence src dst).mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    exact LinearMap.mem_ker.mpr (hclosed f)
  have hrank := Submodule.finrank_mono hP
  have hspan : Module.finrank (ZMod 2) P=Fintype.card F := finrank_span_eq_card hv
  have hdim := incidence_cycle_finrank src dst hne hconnected
  omega

section Augment

variable {F K : Type*} [Fintype F] [DecidableEq F] [Field K]

/-- The complement boundaries together with the sum of a nonempty
subfamily remain independent.  The sum has coefficient one on every
selected original face and coefficient zero on every other original face.
-/
def withSubfamilySum (v : F → E → K) (S : Finset F) :
    Option {f : F // f∉S} → E → K
  | none => ∑ f∈S,v f
  | some f => v f.val

omit [Fintype E] [DecidableEq E] in
theorem withSubfamilySum_independent (v : F → E → K)
    (hv : LinearIndependent K v) (S : Finset F) (hS : S.Nonempty) :
    LinearIndependent K (withSubfamilySum v S) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  let b : F → K := fun f => if hf : f∈S then a none else a (some ⟨f,hf⟩)
  have hcomb : (∑ f,b f • v f)=
      a none • (∑ f∈S,v f)+∑ f:{f : F // f∉S},a (some f) • v f.val := by
    calc
      (∑ f,b f • v f) = (∑ f∈S,b f • v f)+∑ f∈Sᶜ,b f • v f :=
        (Finset.sum_add_sum_compl S _).symm
      _ = _ := by
        congr 1
        · rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro f hf
          simp only [b,dite_eq_left hf]
        · rw [Finset.sum_subtype (p := fun f => f ∉ S) Sᶜ (by intro f; simp) (fun f => b f • v f)]
          apply Finset.sum_congr rfl
          intro f _
          simp only [b,dite_eq_right f.property]
  have hb : ∀ f,b f=0 := by
    apply (Fintype.linearIndependent_iff.mp hv) b
    rw [hcomb]
    simpa only [Fintype.sum_option,withSubfamilySum,add_comm] using ha
  have hanone : a none=0 := by
    obtain ⟨f,hf⟩ := hS
    simpa only [b,dite_eq_left hf] using hb f
  cases i with
  | none => exact hanone
  | some f => simpa only [b,dite_eq_right f.property] using hb f.val

end Augment
end
end DiskCovering.N22.Lower.Classification.SubgraphChains
