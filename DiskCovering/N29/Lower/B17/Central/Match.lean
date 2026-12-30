module

public import DiskCovering.N29.Lower.B17.Central.Search
meta import DiskCovering.N29.Lower.B17.Central.Search

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Disk

def largeStar : Complex := [
  ({0,1,10}:Face),{0,9,10},{1,2,10},{2,3,10},{3,4,10},{4,5,10},{5,6,10},{6,7,10},
  {7,8,11},{7,10,11},{8,9,11},{9,10,11}].toFinset
def template (i : Nat) := if i=471 then largeStar else DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.unpack (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.patterns[i]?.getD 0)
def pos (i : Fin 40) : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose := (⟨i.val/4,by omega⟩,decide (i.val%4≥2),decide (i.val%2=1))
def inv (p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose) : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose :=
  (if p.2.1 then p.1 else ⟨(10-p.1.val)%10,by omega⟩,p.2.1,p.2.2)
def bitFace (f : Face) := f.sum (fun i=>2^i.val)
def rankMap : Array Nat := (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.triples.zipIdx).foldl (fun a row=>a.setIfInBounds (bitFace row.1) row.2) (Array.replicate 4096 220)
def valueTable (p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose) : Array Nat := DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.triples.foldl (fun a (f : Face)=>
  let k:=rankMap[bitFace (f.map (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.embedding (inv p)))]?.getD 220
  a.setIfInBounds (bitFace f) (if k<220 then 2^(219-k) else 0)) (Array.replicate 4096 0)
def tables : Vector (Array Nat) 40 := Vector.ofFn (fun i=>valueTable (pos i))
def fingerprint (s : Complex) (table : Array Nat) := s.sum (fun f=>table[bitFace f]?.getD 0)
def canonical (s : Complex) := (List.finRange 40).foldl (fun pair i=>
  let key:=fingerprint s (tables.get i)
  if pair.1<key then (key,i) else pair) (0,(0:Fin 40))
def catalogue : List (Nat × Nat) := (List.range 472).map (fun i=>(fingerprint (template i) (tables.get 0),i))
def candidate (s : Complex) : Option (Nat × DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose) :=
  let pick:=canonical s
  (catalogue.find? (fun q=>q.1=pick.1)).map (fun row=>(row.2,pos pick.2))
def locatedOf (s : Complex) (cand : Option (Nat × DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose)) : Bool :=
  match cand with
  | none => false
  | some (j,p) => decide (j<472 ∧ (template j).image (fun (f : Face)=>f.map (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.embedding p))=s)
def located (s : Complex) := locatedOf s (candidate s)
def Matches (s : Complex) := (∃ (k : Fin 471) (p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose),DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.moved (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.patterns[k.val]?.getD 0) p=s) ∨
  ∃ p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose,largeStar.image (fun f=>f.map (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.embedding p))=s

private theorem locatedOf_sound {s : Complex}
    (cand : Option (Nat × DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose))
    (hit : locatedOf s cand = true) : Matches s := by
  cases cand with
  | none => cases hit
  | some entry =>
    obtain ⟨j,p⟩ := entry
    obtain ⟨bound,h⟩ := of_decide_eq_true hit
    by_cases high : j=471
    · exact Or.inr ⟨p,by simpa only [template,ite_eq_left high] using h⟩
    · exact Or.inl ⟨⟨j,by omega⟩,p,by simpa only [template,ite_eq_right high,DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.moved] using h⟩

theorem located_sound {s : Complex} (hit : located s=true) : Matches s :=
  locatedOf_sound (candidate s) hit

theorem high_is_one : atVertex largeStar 10=10 ∧ atVertex largeStar 11=4 ∧
    ((List.finRange 40).map (fun i=>largeStar.image (fun f=>f.map (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.embedding (pos i))))).toFinset.card=20 := by native_decide
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Disk
