module

public import DiskCovering.N24.Lower.B15.Circle.CoreIncidence
public import DiskCovering.N24.Lower.B15.Circle.CoreData
public import Init.Data.Array.BinSearch
meta import DiskCovering.N24.Lower.B15.Circle.CoreIncidence
meta import DiskCovering.N24.Lower.B15.Circle.CoreData

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.CoreCatalogue
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open B13.CoreExtension DiskCovering.N24.Lower.B15.Circle.CoreLabels DiskCovering.N24.Lower.B15.Circle.CoreIncidence
open scoped BigOperators

def vertices (f : B13.CoreExtension.Face (Fin 9)) := f.image Prod.fst
def rank (f : B13.CoreExtension.Face (Fin 9)) : ℕ :=
  let s:=vertices f
  let high:=s.sup Fin.val
  let low:=8-s.sup (fun v=>8-v.val)
  low+((∑ v∈s,v.val)-high-low).choose 2+high.choose 3
def key (P : Family (Fin 9)) := ∑ f∈P,2^(rank f)
def act (a : Fin 16) (v : Fin 9) : Fin 9 :=
  if v.val<8 then ⟨(a.val%8+(if a.val<8 then v.val else 8-v.val))%8,by omega⟩ else v
def masks := DiskCovering.N24.Lower.B15.Circle.CoreData.patterns.decode.getD #[]
def routes := DiskCovering.N24.Lower.B15.Circle.CoreData.routes.decode.getD #[]

def pattern (i : Fin 39) (a : Fin 16) : Finset (Finset (Fin 9)) :=
  (Finset.univ : Finset (Fin 8)).image (fun j=>
    ((Finset.univ : Finset (Fin 9)).filter (fun v=>(masks.getD (8*i.val+j.val) 0).toNat.testBit v.val)).image (act a))

def lookup (P : Family (Fin 9)) : Bool :=
  match routes.binSearch (Int.ofNat (1024*key P)) (fun x y=>decide (x.toNat/1024<y.toNat/1024)) with
  | none => false
  | some r =>
    let k:=r.toNat%1024
    decide (P.image vertices=pattern ⟨k/16%39,by omega⟩ ⟨k%16,by omega⟩)

def leaf (P : Family (Fin 9)) := if rim P=eightRim ∧ 4≤(incident P 8).card then lookup P else true

set_option maxRecDepth 10000 in
theorem checked : check (List.finRange 9) eightRim (fun _ _=>true) leaf 8 ∅=true := by native_decide

theorem matched {P : Family (Fin 9)} (h : lookup P=true) : ∃ i a,P.image vertices=pattern i a := by
  unfold lookup at h
  split at h
  · contradiction
  · exact ⟨_,_,of_decide_eq_true h⟩

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : DiskCovering.N24.Lower.B14.CentralGeometry D)
noncomputable def Classified : Prop := ∃ (L : Labels D C) (i : Fin 39) (a : Fin 16),
  (family D C L).image vertices=pattern i a

theorem actual (H : ActualLayer D C) (hu : R≤comparisonRadius) (hb : D.B=15) (hm : D.m=24) : Classified D C := by
  obtain ⟨L⟩:=labels D C H hu hb hm
  have card:=family_card D C L H hu hb hm
  have rimEq:=rim_eq D C L H hu hb hm
  have trace:=checked
  rw [←rimEq] at trace
  have raw:=sound (realization D C L) (keep:=fun _ _=>true) (fun _ _=>rfl) (Finset.empty_subset _)
    (by rw [Finset.card_empty,card]) trace
  have degree : 4≤(incident (family D C L) 8).card := by
    rw [incidence_card]
    exact four D C L 0
  have hit : lookup (family D C L)=true := by simpa [leaf,rimEq,degree] using raw
  obtain ⟨i,a,h⟩:=matched hit
  exact ⟨L,i,a,h⟩

end DiskCovering.N24.Lower.B15.Circle.CoreCatalogue
