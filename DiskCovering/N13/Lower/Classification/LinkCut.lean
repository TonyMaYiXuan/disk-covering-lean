module

public import DiskCovering.N13.Lower.Classification.ActualTarget
public import DiskCovering.N13.Lower.Classification.FacetGeometry

@[expose] public section

namespace DiskCovering.N13.Lower.Classification.LinkCut

open DiskCovering.N13.Lower.Energy.Metric DiskCovering.N13.Lower.Classification.ActualChart

def adj (fs : List Triple) (v i : Fin 13) : Bool :=
  decide (v ≠ i) && fs.any fun f => decide (v.val ∈ vertices f ∧ i.val ∈ vertices f)

def link (fs : List Triple) (v x y : Fin 13) : Bool :=
  decide (x ≠ y ∧ x ≠ v ∧ y ≠ v) && fs.any fun f =>
    decide (v.val ∈ vertices f ∧ x.val ∈ vertices f ∧ y.val ∈ vertices f)

theorem adj_spec {fs : List Triple} {v x : Fin 13} :
    adj fs v x = true ↔ adjacent fs v x := by
  simp only [adj,adjacent,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq]

theorem link_spec {fs : List Triple} {v x y : Fin 13} :
    link fs v x y = true ↔ linkEdge fs v x y := by
  simp only [link,linkEdge,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq]
  tauto

def separates (fs : List Triple) (v : Fin 13) (m : Nat) : Bool :=
  let all := List.finRange 13
  let side := (fun (i : Fin 13) => m.testBit i.val)
  (all.any fun i => adj fs v i && side i) &&
  (all.any fun i => adj fs v i && !side i) &&
  (all.all fun i => all.all fun j => !link fs v i j || side i == side j)

theorem separation_impossible {fs : List Triple}
    (paths : ∀ v x y, adjacent fs v x → adjacent fs v y → Relation.ReflTransGen (linkEdge fs v) x y)
    {v : Fin 13} {m : Nat} (hh : separates fs v m = true) : False := by
  unfold separates at hh
  dsimp only at hh
  obtain ⟨hpair,hst⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp hpair
  obtain ⟨x,_,hx⟩ := List.any_eq_true.mp left
  obtain ⟨y,_,hy⟩ := List.any_eq_true.mp right
  obtain ⟨hx',hsx⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨hy',hsy⟩ := Bool.and_eq_true_iff.mp hy
  have hpath := paths v x y (adj_spec.mp hx') (adj_spec.mp hy')
  have stable (p q : Fin 13) (h : linkEdge fs v p q) : m.testBit p.val = m.testBit q.val := by
    have H := List.all_eq_true.mp (List.all_eq_true.mp hst p (by simp)) q (by simp)
    simpa [link_spec.mpr h] using H
  have prop {p q : Fin 13} (h : Relation.ReflTransGen (linkEdge fs v) p q) :
      m.testBit p.val = m.testBit q.val := by
    induction h with
    | refl => rfl
    | tail _ he ih => exact ih.trans (stable _ _ he)
  rw [← prop hpath,hsx] at hsy
  contradiction

def proposed (fs : List Triple) (v : Fin 13) : Nat :=
  let pieces := (fs.filter fun f => decide (v.val ∈ vertices f)).map fun f =>
    ((vertices f).filter (· != v.val)).foldl (fun n i => n ||| 2^i) 0
  DiskCovering.N13.Lower.Combinatorics.Orbit.reach pieces 13 (pieces.headD 0)

def check (fs : List Triple) : Bool :=
  (List.finRange 13).any fun v => separates fs v (proposed fs v)

theorem impossible {s : Residual.Search.FacetSearch.Facets} (C : DiskCovering.N13.Lower.Classification.ActualTarget.Topology s)
    (h : check (DiskCovering.N13.Lower.Combinatorics.ImageIndex.faces (DiskCovering.N13.Lower.Classification.FacetGeometry.ids s)) = true) : False := by
  unfold check at h
  obtain ⟨v,_,hv⟩ := List.any_eq_true.mp h
  exact separation_impossible C.links hv

end DiskCovering.N13.Lower.Classification.LinkCut
