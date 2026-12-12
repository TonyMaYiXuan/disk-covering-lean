module

public import DiskCovering.N24.Lower.B16.OriginalSwitchEnergy
public import DiskCovering.N24.Lower.B16.ActualAnnulus

@[expose] public section

namespace DiskCovering.N24.Lower.B16.OriginalRodLabels
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N24.Lower.B16.PathExclusion
open DiskCovering.N24.Lower.Exact.Kernels.SignedBudget
abbrev V := DiskCovering.N24.Lower.B16.StressPacket.V
abbrev Site := Fin 24
abbrev Port := Fin 16
abbrev Face := Fin 40

def siteNode (j : Site) : V := ⟨j.val,by omega⟩
def faceNode (f : Face) : V := ⟨40+f.val,by omega⟩
def ownerNode (i : Port) : Site := ⟨i.val,by omega⟩
def rodList (r : DiskCovering.N24.Lower.B16.StressPacket.Row) : List (V×V) :=
  r.groups.flatMap (fun g => g.prices.map (fun x => (g.witness,x.1)))

def legal (e : V×V) : Bool := decide (24≤e.1.val ∧ e.2.val<24 ∧
    (e.1.val<40 → e.2.val=e.1.val-24 ∨ e.2.val=(e.1.val-24+1)%16))

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)

/-- Finite matching on named site indices. The original outer order is read from the
chosen boundary cycle. A partly priced face needs only its listed incidences. -/
structure Match (es : List (V×V)) where
  sites : Site → Fin D.m
  faces : Face → D.Face
  owners : ∀ i,sites (ownerNode i)=D.boundary.owner (port D hb i)
  incidence : ∀ f j,(faceNode f,siteNode j)∈es → sites j∈(faces f).val

namespace Match
variable {D hb} {es : List (V×V)} (X : Match D hb es)
noncomputable def place (v : V) : Point :=
  if h : v.val<24 then D.center (X.sites ⟨v.val,h⟩)
  else if s : v.val<40 then D.boundary.switch (port D hb ⟨v.val-24,by omega⟩)
  else D.witness (X.faces ⟨v.val-40,by omega⟩)

theorem at_site (j : Site) : X.place (siteNode j)=D.center (X.sites j) := by
  simp [place,siteNode,j.isLt]
theorem at_pin (i : Port) : X.place (pin i)=D.boundary.switch (port D hb i) := by
  have ht : 24+i.val<40 := by omega
  simp [place,pin,ht]
theorem at_face (f : Face) : X.place (faceNode f)=D.witness (X.faces f) := by
  have outer : ¬ 40 + f.val < 24 := by omega
  have inner : ¬ 40 + f.val < 40 := by omega
  simp [place, faceNode, outer, inner]

private theorem pin_end {k : Port} {v : V}
    (h : legal (pin k,v)=true) :
    X.place v=D.center (D.boundary.owner (port D hb k)) ∨
    X.place v=D.center (D.boundary.owner (D.boundary.next (port D hb k))) := by
  obtain ⟨_,hj,hl⟩ := of_decide_eq_true h
  rcases hl (by change 24+k.val<40; omega) with a|a
  · have e : v=siteNode (ownerNode k) := Fin.ext (by change v.val = k.val; simpa [pin] using a)
    rw [e,at_site,X.owners];exact Or.inl rfl
  · have e : v=siteNode (ownerNode (finRotate 16 k)) := Fin.ext (by
      change v.val = (finRotate 16 k).val
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      simpa [pin] using a)
    rw [e,at_site,X.owners,DiskCovering.N24.Lower.B16.OriginalSwitchEnergy.next_port];exact Or.inr rfl

private theorem face_end {f : Face} {v : V} (h : legal (faceNode f,v)=true)
    (he : (faceNode f,v)∈es) : ∃ j∈(X.faces f).val,X.place v=D.center j := by
  have b : v.val<24 := (of_decide_eq_true h).2.1
  let j : Site := ⟨v.val,b⟩
  have e : v=siteNode j := Fin.ext rfl
  rw [e] at he ⊢
  exact ⟨_,X.incidence f j he,X.at_site j⟩

theorem physical_rod (hlegal : es.all legal=true) (e : V×V) (he : e∈es) :
    sqDist (X.place e.1) (X.place e.2)≤D.rho^2 := by
  have h := List.all_eq_true.mp hlegal e he
  have lb := (of_decide_eq_true h).1
  by_cases b : e.1.val<40
  · let k : Port := ⟨e.1.val-24,by omega⟩
    have eq : e.1=pin k := Fin.ext (by change e.1.val=24+(e.1.val-24);omega)
    change legal (e.1,e.2)=true at h
    rw [eq] at h ⊢
    rw [at_pin]
    obtain ⟨ha,hb'⟩ := D.boundary.switch_cells (port D hb k)
    rcases X.pin_end h with a|a
    · rw [a];exact cell_distance_le D.covering ha
    · rw [a];exact cell_distance_le D.covering hb'
  · let f : Face := ⟨e.1.val-40,by have := e.1.isLt;omega⟩
    have eq : e.1=faceNode f := Fin.ext (by change e.1.val=40+(e.1.val-40);omega)
    change legal (e.1,e.2)=true at h
    change (e.1,e.2)∈es at he
    rw [eq] at h he ⊢
    obtain ⟨j,hj,ev⟩ := X.face_end h he
    rw [at_face,ev]
    exact D.witness_rods _ hj
end Match

theorem group_pins (r : DiskCovering.N24.Lower.B16.StressPacket.Row) (X : Match D hb (rodList r))
    (ok : (rodList r).all legal=true) (g : Group 80) (mem : g∈r.groups)
    (nonempty : g.prices≠[]) : PinsOnCover D X.place g := by
  have inc (v p) (h : (v,p)∈g.prices) : (g.witness,v)∈rodList r :=
    List.mem_flatMap.mpr ⟨g,mem,List.mem_map.mpr ⟨(v,p),h,rfl⟩⟩
  obtain ⟨⟨v,p⟩,hm⟩ := List.exists_mem_of_ne_nil g.prices nonempty
  have low : 24 ≤ g.witness.val := (of_decide_eq_true (List.all_eq_true.mp ok _ (inc _ _ hm))).1
  by_cases b : g.witness.val<40
  · let k : Port := ⟨g.witness.val-24,by omega⟩
    have eq : g.witness=pin k := Fin.ext (by change g.witness.val=24+(g.witness.val-24);omega)
    refine Or.inl ⟨port D hb k,by rw [eq,X.at_pin],?_⟩
    intro v p h
    have a := List.all_eq_true.mp ok _ (inc _ _ h)
    rw [eq] at a
    exact X.pin_end a
  · let f : Face := ⟨g.witness.val-40,by have := g.witness.isLt;omega⟩
    have eq : g.witness=faceNode f := Fin.ext (by change g.witness.val=40+(g.witness.val-40);omega)
    refine Or.inr ⟨X.faces f,by rw [eq,X.at_face],?_⟩
    intro v p h
    have m := inc _ _ h
    have a := List.all_eq_true.mp ok _ m
    rw [eq] at m a
    exact X.face_end a m

theorem path_excludes (hu : D.rho≤comparisonRadius) (r : DiskCovering.N24.Lower.B16.PathExclusion.Row)
    (hr : r.check=true) (legal_rods : r.rods.all legal=true) (X : Match D hb r.rods) : False :=
  DiskCovering.N24.Lower.B16.PathExclusion.refutes_original D hb hu r hr X.place X.at_pin (X.physical_rod legal_rods)

end DiskCovering.N24.Lower.B16.OriginalRodLabels
