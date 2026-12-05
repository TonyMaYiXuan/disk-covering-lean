module

public import DiskCovering.N27.Lower.B17.Area17.MarkedTriangle
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.MarkedDisk

open FiniteBoundaryIntegral MarkedTriangle
open scoped BigOperators

abbrev Tri (α : Type*) := α × α × α

def edges {α : Type*} [DecidableEq α] (t : Tri α) : Finset (α × α) :=
  {(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)}

noncomputable def cap (F M : Nat) (p : Price) : ℝ := F*tight + M*(intercept p-tight)

private theorem single {α : Type*} [DecidableEq α] (z : α → Point) (t : Tri α)
    (M : Finset (α × α)) (p : Price) (r : ℝ)
    (h₁ : t.1≠t.2.1) (h₂ : t.2.1≠t.2.2) (h₃ : t.2.2≠t.1)
    (hmark : ¬ ((t.1,t.2.1)∈M ∧ (t.2.1,t.2.2)∈M ∧ (t.2.2,t.1)∈M))
    (hub : ∃ v, sqDist v (z t.1)≤r^2 ∧ sqDist v (z t.2.1)≤r^2 ∧ sqDist v (z t.2.2)≤r^2) :
    (∑ e∈edges t, cross (z e.1) (z e.2)/2) -
      coeff p/4*(∑ e∈(edges t).filter (·∈M),sqDist (z e.1) (z e.2)) ≤
      (tight + (((edges t).filter (·∈M)).card : ℝ)*(intercept p-tight))*r^2 := by
  classical
  let a := (t.1,t.2.1)
  let b := (t.2.1,t.2.2)
  let c := (t.2.2,t.1)
  have hab : a≠b := fun h => h₁ (congrArg Prod.fst h)
  have hbc : b≠c := fun h => h₂ (congrArg Prod.fst h)
  have hac : a≠c := fun h => h₃ (congrArg Prod.fst h).symm
  have sum (f : α × α → ℝ) :
      (∑ e∈(edges t).filter (·∈M),f e) =
      weight (decide (a∈M))*f a + weight (decide (b∈M))*f b + weight (decide (c∈M))*f c := by
    change (∑ e∈({a,b,c} : Finset _).filter (·∈M),f e) = _
    rw [Finset.sum_filter]
    by_cases ha : a∈M <;> by_cases hb : b∈M <;> by_cases hc : c∈M <;>
      simp [ha,hb,hc,hab,hbc,hac,weight,add_assoc]
  have cnt := sum (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at cnt
  have ar : (∑ e∈edges t, cross (z e.1) (z e.2)/2) = orient (z t.1) (z t.2.1) (z t.2.2)/2 := by
    change (∑ e∈({a,b,c} : Finset _),cross (z e.1) (z e.2)/2)=_
    simp [hab,hbc,hac,a,b,c,cross,orient,vsub]
    ring
  obtain ⟨v,hx,hy,hz⟩ := hub
  have hnot : ¬(decide (a∈M)=true ∧ decide (b∈M)=true ∧ decide (c∈M)=true) := by
    simpa only [decide_eq_true_eq,a,b,c] using hmark
  rw [ar,sum,cnt]
  exact triangle p hx hy hz _ _ _ hnot

private theorem marked_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset β) (E : β → Finset (α × α)) (M : Finset (α × α))
    (hu : ∀ f∈F, ∀ g∈F, ∀ e, e∈E f → e∈E g → f=g) (hm : M⊆allEdges F E)
    (v : α×α → ℝ) : (∑ f∈F,∑ e∈(E f).filter (·∈M),v e)=∑ e∈M,v e := by
  classical
  let G (f : β) := (E f).filter (·∈M)
  have dis : (↑F : Set β).PairwiseDisjoint G := by
    intro f hf g hg hne
    apply Finset.disjoint_left.mpr
    intro e a b
    exact hne (hu f hf g hg e (Finset.mem_filter.mp a).1 (Finset.mem_filter.mp b).1)
  have he : F.biUnion G=M := by
    ext e
    constructor
    · intro h
      obtain ⟨_,_,a⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp a).2
    · intro h
      obtain ⟨f,hf,he⟩ := Finset.mem_biUnion.mp (hm h)
      exact Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_filter.mpr ⟨he,h⟩⟩
  exact (Finset.sum_biUnion dis).symm.trans (congrArg (fun S : Finset (α×α) => ∑ e∈S,v e) he)

theorem polygon {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset β) (T : β → Tri α) (z : α → Point) (M : Finset (α × α)) (p : Price) (r : ℝ)
    (distinct : ∀ f∈F, (T f).1≠(T f).2.1 ∧ (T f).2.1≠(T f).2.2 ∧ (T f).2.2≠(T f).1)
    (unique : ∀ f∈F, ∀ g∈F, ∀ e, e∈edges (T f) → e∈edges (T g) → f=g)
    (marked : M⊆allEdges F (fun f => edges (T f)))
    (not_three : ∀ f∈F, ¬ (((T f).1,(T f).2.1)∈M ∧ ((T f).2.1,(T f).2.2)∈M ∧
      ((T f).2.2,(T f).1)∈M))
    (hub : ∀ f∈F, ∃ v, sqDist v (z (T f).1)≤r^2 ∧ sqDist v (z (T f).2.1)≤r^2 ∧
      sqDist v (z (T f).2.2)≤r^2) :
    (∑ e∈boundaryEdges F (fun f => edges (T f)),cross (z e.1) (z e.2)/2) -
    coeff p/4*(∑ e∈M, sqDist (z e.1) (z e.2)) ≤ cap F.card M.card p*r^2 := by
  classical
  let E (f : β) := edges (T f)
  let v (e : α×α) := cross (z e.1) (z e.2)/2
  let d (e : α×α) := sqDist (z e.1) (z e.2)
  have su := sum_faces_eq_boundary F E v unique (fun e _ => by dsimp [v,cross]; ring)
  have sd := marked_sum F E M unique marked d
  have sn := marked_sum F E M unique marked (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at sn
  have hf (f) (h : f∈F) := single z (T f) M p r (distinct f h).1
    (distinct f h).2.1 (distinct f h).2.2 (not_three f h) (hub f h)
  have hl := Finset.sum_le_sum hf
  change (∑ f∈F, ((∑ e∈E f,v e)-coeff p/4*(∑ e∈(E f).filter (·∈M), d e))) ≤
    ∑ f∈F, (tight+(((E f).filter (·∈M)).card : ℝ)*(intercept p-tight))*r^2 at hl
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,su,sd,←Finset.sum_mul,Finset.sum_add_distrib,
    ←Finset.sum_mul,sn,Finset.sum_const,nsmul_eq_mul] at hl
  exact hl

end DiskCovering.N27.Classification.Area17.MarkedDisk
