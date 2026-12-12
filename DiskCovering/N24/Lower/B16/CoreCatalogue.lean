module

public import DiskCovering.N24.Lower.B16.CoreIncidence
public import DiskCovering.N24.Lower.B16.CoreData
public import Init.Data.Array.BinSearch
meta import DiskCovering.N24.Lower.B16.CoreIncidence
meta import DiskCovering.N24.Lower.B16.CoreData

@[expose] public section

namespace DiskCovering.N24.Lower.B16.CoreCatalogue
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open B13.CoreExtension DiskCovering.N24.Lower.B16.CoreLabels DiskCovering.N24.Lower.B16.CoreIncidence
open scoped BigOperators

def vertices (f : B13.CoreExtension.Face (Fin 8)) := f.image Prod.fst
def rank (f : B13.CoreExtension.Face (Fin 8)) : ℕ :=
  let s:=vertices f
  let high:=s.sup Fin.val
  let low:=7-s.sup (fun v=>7-v.val)
  low+((∑ v∈s,v.val)-high-low).choose 2+high.choose 3
def key (P : Family (Fin 8)) := ∑ f∈P,2^(rank f)
def act (a : Fin 14) (v : Fin 8) : Fin 8 :=
  if v.val<7 then ⟨(a.val%7+(if a.val<7 then v.val else 7-v.val))%7,by omega⟩ else v
def masks := DiskCovering.N24.Lower.B16.CoreData.patterns.decode.getD #[]
def routes := DiskCovering.N24.Lower.B16.CoreData.routes.decode.getD #[]

def pattern (i : Fin 12) (a : Fin 14) : Finset (Finset (Fin 8)) :=
  (Finset.univ : Finset (Fin 7)).image (fun j=>
    ((Finset.univ : Finset (Fin 8)).filter (fun v=>(masks.getD (7*i.val+j.val) 0).toNat.testBit v.val)).image (act a))

def lookup (P : Family (Fin 8)) : Bool :=
  match routes.binSearch (Int.ofNat (256*key P)) (fun x y=>decide (x.toNat/256<y.toNat/256)) with
  | none => false
  | some r =>
    let k:=r.toNat%256
    decide (P.image vertices=pattern ⟨k/14%12,by omega⟩ ⟨k%14,by omega⟩)

def leaf (P : Family (Fin 8)) := if rim P=sevenRim ∧ 4≤(incident P 7).card then lookup P else true

set_option maxRecDepth 10000 in
theorem checked : check (List.finRange 8) sevenRim (fun _ _=>true) leaf 7 ∅=true := by native_decide

theorem matched {P : Family (Fin 8)} (h : lookup P=true) : ∃ i a,P.image vertices=pattern i a := by
  unfold lookup at h
  split at h
  · contradiction
  · exact ⟨_,_,of_decide_eq_true h⟩

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : ActualAnnulus D)
noncomputable def Classified : Prop := ∃ (L : Labels D C) (i : Fin 12) (a : Fin 14),
  (family D C L).image vertices=pattern i a

theorem actual (hu : R≤comparisonRadius) (hb : D.B=16) : Classified D C := by
  obtain ⟨L⟩:=labels D C hu hb C.all_centers
  have card:=family_card D C L hu hb C.all_centers
  have rimEq:=rim_eq D C L hu hb C.all_centers
  have trace:=checked
  rw [←rimEq] at trace
  have raw:=sound (realization D C L) (keep:=fun _ _=>true) (fun _ _=>rfl) (Finset.empty_subset _)
    (by rw [Finset.card_empty,card]) trace
  have degree : 4≤(incident (family D C L) 7).card := by
    rw [incidence_card]
    exact four D C L 0
  have hit : lookup (family D C L)=true := by simpa [leaf,rimEq,degree] using raw
  obtain ⟨i,a,h⟩:=matched hit
  exact ⟨L,i,a,h⟩

end DiskCovering.N24.Lower.B16.CoreCatalogue
