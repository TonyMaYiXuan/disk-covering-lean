module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.CachedProductCertificate
public import DiskCovering.N27.Lower.Residual.PhaseClosure.CheckedProduct
public import DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteExitBank

@[expose] public section

namespace DiskCovering.N27.Lower.Residual.Posterior.Product
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Residual.PhaseClosure PhaseClosure.CompactProductData PhaseClosure.ProductContext
open PhaseClosure.ProductCertificate

def TargetExcluded (n : Nat) (mask : Nat) : Prop :=
  PhaseClosure.FiniteDispatch.Excluded (PhaseClosure.GraphBitset.target (fun j : Fin (n+1) => PhaseClosure.CanonicalOII.label j.val) mask)

def ExitSound (n : Nat) (exits : Array Nat) : Prop :=
  ∀ i : Fin exits.size, TargetExcluded n exits[i.val]

def AtDomain (n : Nat) (d : PhaseClosure.ProductCertificate.Domain) : Prop :=
  ∀ q : Choice d, Admissible (n+1) (PhaseClosure.ProductGraphBounds.full d.toDomain q) (fullFaces d q) →
    TargetExcluded n (PhaseClosure.ProductGraphBounds.full d.toDomain q)

abbrev Block (n : Nat) (contexts : Nat → Context) :=
  {keys : List Nat // ∀ k ∈ keys, AtDomain n (contexts k).domain}

def gate (B : Nat) (exits : Array Nat) (contexts : Nat → Context) (core : Factor)
    (keys : List Nat) (code : String) : Bool :=
  match decodeCompressed B code with
  | none => false
  | some f =>
    decide (f.forests.toList.map PhaseClosure.CompactProductData.Forest.original = keys) &&
      PhaseClosure.CachedProductCertificate.familyCheck exits contexts core
        (PhaseClosure.CachedProductCertificate.cache core f.masks) f

def checked (n : Nat) (exits : Array Nat) (sound : ExitSound n exits) (contexts : Nat → Context) (core : Factor)
    (binding : ∀ k, (contexts k).factor 0 = core) (keys : List Nat) (code : String)
    (ok : gate (n+1) exits contexts core keys code = true) : Block n contexts := by
  refine ⟨keys, ?_⟩
  intro key hk
  cases hf : decodeCompressed (n+1) code with
  | none => simp [gate,hf] at ok
  | some f =>
    rw [gate,hf] at ok
    obtain ⟨hkeys, hgate⟩ := Bool.and_eq_true_iff.mp ok
    rw [← (of_decide_eq_true hkeys : f.forests.toList.map PhaseClosure.CompactProductData.Forest.original = keys)] at hk
    obtain ⟨row,member,id⟩ := List.mem_map.mp hk
    have h := PhaseClosure.CachedProductCertificate.familyCheck_sound exits contexts core
      (PhaseClosure.CachedProductCertificate.cache core f.masks) f binding hgate
    have hc := List.all_eq_true.mp h row member
    subst key
    intro q admissible
    exact PhaseClosure.CompactProductData.Forest.closed exits f.leaves (fun j => (contexts j).domain) row hc sound q admissible

def join {n : Nat} {c : Nat → Context} (groups : List (Block n c)) : Block n c :=
  ⟨groups.flatMap Subtype.val, by
    intro k h
    obtain ⟨g, _, hm⟩ := List.mem_flatMap.mp h
    exact g.property k hm⟩

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi PhaseClosure.ActualFiniteNetwork PhaseClosure.ProductNetwork

/-- Interpret only the central graph and the outer options of the actual canonical competitor. -/
theorem excludes {R : ℝ} {C : ActualCompetitor R} {n I count : Nat}
    (P : PhaseClosure.ActualCanonicalParent.Data C) (hc : C.ownerCycle.count=n+1) (hs : (n+1)+I=27) (flip : Bool)
    (cores : Fin count → Fin I → Fin I → Bool) (hcores : coreCheck hs cores=true)
    (key : Fin count) (qs : Fin P.word.length → Nat) (hq : validOptions P.word qs=true)
    (hcore : ∀ a b, cores key a b=true ↔ VoronoiAdjacent C.centers
      (physical P flip (innerLabel hs a)) (physical P flip (innerLabel hs b)))
    (houter : PhaseClosure.ActualCanonicalOuter.mapFaces (physical P flip) (outerFaces (n+1) P.word qs) =
      (Classification.ActualOuterData.outerFaces C P.D P.L).image Subtype.val)
    (closed : AtDomain n (context hs cores P.word).domain) : False := by
  have ha := actual_admissible P hc hs flip cores hcores P.word key qs hq hcore houter
  have owners : ownerLabel hs=(fun j : Fin (n+1) => PhaseClosure.CanonicalOII.label j.val) :=
    funext (ownerLabel_canonical hs)
  apply PhaseClosure.ActualFiniteDispatch.mask_excludes P hc hs flip (cores key)
    (outerFaces (n+1) P.word qs) hcore houter
      (PhaseClosure.ProductGraphBounds.full (context hs cores P.word).domain.toDomain (choice hs cores P.word key qs hq))
  · exact full_mask_binding hs (by simpa only [hc] using P.hcount) cores hcores P.word key qs hq
  · rw [owners]
    intro R' C' hcount' l actual outer reverse mapping realization
    exact closed (choice hs cores P.word key qs hq) ha (R := R') C' hcount'
      actual outer reverse mapping realization

end DiskCovering.N27.Lower.Residual.Posterior.Product
