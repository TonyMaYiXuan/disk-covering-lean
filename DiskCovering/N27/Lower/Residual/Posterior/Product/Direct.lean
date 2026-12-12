module

public import DiskCovering.N27.Lower.Residual.Posterior.Product.Blocks

@[expose] public section

namespace DiskCovering.N27.Lower.Residual.Posterior.Product

open DiskCovering.N27.Lower.Residual.PhaseClosure PhaseClosure.ProductContext PhaseClosure.ProductCertificate
open PhaseClosure.ProductGraphBounds DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval

def coreMask (f : Factor) : Nat := intersection (f.toList.map PhaseClosure.ProductContext.OptionData.mask)

def compulsory (c : Context) (central : Nat) : Nat :=
  c.base ||| DiskCovering.Exact.Certificate.FiniteBitset.union ((List.finRange c.arity.size).map fun j =>
    if j.val=0 then central else coreMask (c.factor j.val))

theorem common_edge (c : Context) (core : Factor) (binding : c.factor 0=core)
    (q : PhaseClosure.ProductGraphBounds.Choice c.domain.toDomain) (a b : Fin 27) (h : PhaseClosure.GraphBitset.edge (compulsory c (coreMask core)) a b=true) :
    PhaseClosure.GraphBitset.edge (full c.domain.toDomain q) a b=true := by
  apply (PhaseClosure.ProductNetwork.full_edge c q a b).mpr
  rw [compulsory,PhaseClosure.GraphBitset.edge_or,Bool.or_eq_true] at h
  rcases h with hb | hu
  · exact Or.inl hb
  · right
    obtain ⟨m,hm,he⟩ := (PhaseClosure.GraphBitset.edge_union _ a b).mp hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    refine ⟨j,?_⟩
    have he' : PhaseClosure.GraphBitset.edge (coreMask (c.factor j.val)) a b=true := by
      by_cases h0 : j.val=0
      · rw [ite_eq_left h0] at he
        rwa [h0,binding]
      · simpa only [ite_eq_right h0] using he
    refine intersection_edge (masks := (c.factor j.val).toList.map PhaseClosure.ProductContext.OptionData.mask) ?_ he'
    have lt : (q j).val < (c.factor j.val).size := by
      rw [c.factor_size j]
      exact (q j).isLt
    apply List.mem_map.mpr
    refine ⟨(c.factor j.val)[(q j).val]'lt, ?_, ?_⟩
    · simp
    · simp only [PhaseClosure.ProductContext.Context.option, dite_eq_left lt]

def directCheck {n : Nat} (fetch : Nat → Option (PhaseClosure.FiniteExitBank.Entry n))
    (contexts : Nat → Context) (central : Nat) (row : Nat × Nat) : Bool :=
  match fetch row.2 with
  | none => false
  | some e => subsetBits e.mask (compulsory (contexts row.1) central)

def direct (n : Nat) (fetch : Nat → Option (PhaseClosure.FiniteExitBank.Entry n)) (contexts : Nat → Context)
    (core : Factor) (binding : ∀ k, (contexts k).factor 0=core) (rows : List (Nat × Nat))
    (ok : rows.all (directCheck fetch contexts (coreMask core)) = true) : Block n contexts := by
  refine ⟨rows.map Prod.fst, ?_⟩
  intro k hk
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
  have h := List.all_eq_true.mp ok r hr
  cases hx : fetch r.2 with
  | none => simp [directCheck,hx] at h
  | some e =>
    rw [directCheck,hx] at h
    intro q _ R C hcount l actual outer reverse mapping realization
    refine PhaseClosure.FiniteDispatch.mono ?_ e.excluded C hcount actual outer reverse mapping realization
    refine ⟨rfl,?_⟩
    intro a b edge
    exact common_edge (contexts r.1) core (binding r.1) q a b (subsetBits_edge h a b edge)

end DiskCovering.N27.Lower.Residual.Posterior.Product
