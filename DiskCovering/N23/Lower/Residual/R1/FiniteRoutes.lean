module

public import DiskCovering.N23.Lower.Residual.R1.UncappedModel

@[expose] public section

/-! A small routing checker shared by the fixed uncapped source families.
Finite data only names a source and a dihedral map. Its soundness checks
every retained face against an original annulus or isolated-ear role. -/
namespace DiskCovering.N23.Lower.Residual.R1.FiniteRoutes

open DiskCovering.N23.Lower.Residual.R1.UncappedModel
open scoped BigOperators

structure Route (count : ℕ) where
  fan : List ℕ
  ears : List ℕ
  symmetry : Symmetry
  sourceIndex : Fin count
  deriving DecidableEq, Repr

/- A route word has eight base-four fan digits, eight ear bits, four
dihedral bits and one source index. Decoding is total; the independent
incidence checker supplies every geometric obligation. -/
def decodePacked (count : ℕ) (hpos : 0 < count) (n : ℕ) : Route count where
  fan := List.ofFn (fun i : Fin 8 => (n / 4^i.val) % 4)
  ears := (List.range 8).filter (fun i => decide ((n / 65536 / 2^i) % 2 = 1))
  symmetry :=
    { shift := ⟨(n / 16777216) % 8, Nat.mod_lt _ (by decide)⟩
      reversed := decide ((n / 134217728) % 2 = 1) }
  sourceIndex := ⟨(n / 268435456) % count, Nat.mod_lt _ hpos⟩

def Route.fanFn {count : ℕ} (r : Route count) : Fan := fun i => r.fan.getD i.val 0

def Route.rootFn {count : ℕ} (r : Route count) : RootMask :=
  fun i => decide (i.val ∉ r.ears)

def Route.source {count : ℕ} (sources : List Certificates.AreaCertificate.Source)
    (hcount : sources.length = count) (r : Route count) : Certificates.AreaCertificate.Source :=
  sources.get ⟨r.sourceIndex.val, by rw [hcount]; exact r.sourceIndex.isLt⟩

theorem Route.source_mem {count : ℕ} (sources : List Certificates.AreaCertificate.Source)
    (hcount : sources.length = count) (r : Route count) :
    r.source sources hcount ∈ sources := by
  unfold Route.source
  exact List.getElem_mem _

def Route.check {count : ℕ} (sources : List Certificates.AreaCertificate.Source)
    (hcount : sources.length = count) (r : Route count) : Bool :=
  decide (r.fan.length = 8) &&
    matchCheck r.fanFn r.rootFn r.symmetry (r.source sources hcount)

def lookup {count : ℕ} (routes : List (Route count)) (f : Fan) (root : RootMask) : Bool :=
  routes.any (fun r => decide (r.fan = List.ofFn f ∧ r.rootFn = root))

theorem classification {count : ℕ} (sources : List Certificates.AreaCertificate.Source)
    (hcount : sources.length = count) (routes : List (Route count))
    (hcheck : routes.all (Route.check sources hcount) = true)
    (f : Fan) (root : RootMask) (hfound : lookup routes f root = true) :
    ∃ a : Symmetry, ∃ s ∈ sources, Matching f root a s := by
  obtain ⟨r, hr, hword⟩ := List.any_eq_true.mp hfound
  obtain ⟨hfan, hroot⟩ := of_decide_eq_true hword
  have hfun : r.fanFn = f := by
    funext i
    rw [Route.fanFn, hfan]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
  have hc := List.all_eq_true.mp hcheck r hr
  rw [Route.check, Bool.and_eq_true_iff] at hc
  have hm := matchCheck_sound hc.2
  rw [hfun, hroot] at hm
  exact ⟨r.symmetry, r.source sources hcount, r.source_mem sources hcount, hm⟩

def complete (low bound : ℕ) (a : Fin 7 → Fin bound) (i : Fin 8) : ℕ :=
  if h : i.val < 7 then (a ⟨i.val, h⟩).val + low
  else 14 - ∑ j, ((a j).val + low)

theorem complete_of_sum (low bound : ℕ) (f : Fan)
    (hsum : (∑ i, f i) = 14) (hrange : ∀ i, low ≤ f i ∧ f i < low + bound) :
    ∃ a : Fin 7 → Fin bound, complete low bound a = f := by
  let a : Fin 7 → Fin bound := fun i =>
    ⟨f i.castSucc - low, by have hi := hrange i.castSucc; omega⟩
  refine ⟨a, ?_⟩
  funext i
  have hs := hsum
  have h0 := hrange 0
  have h1 := hrange 1
  have h2 := hrange 2
  have h3 := hrange 3
  have h4 := hrange 4
  have h5 := hrange 5
  have h6 := hrange 6
  have h7 := hrange 7
  fin_cases i <;> simp [complete, a, Fin.sum_univ_succ] at hs ⊢ <;> omega

def falseCount (root : RootMask) : ℕ :=
  ((Finset.univ : Finset (Fin 8)).filter (fun i => root i = false)).card

def threeCount (f : Fan) : ℕ :=
  ((Finset.univ : Finset (Fin 8)).filter (fun i => f i = 3)).card

end DiskCovering.N23.Lower.Residual.R1.FiniteRoutes
