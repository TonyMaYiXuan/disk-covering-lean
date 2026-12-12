module

public import DiskCovering.N27.Lower.Classification.TwoDeepActual
meta import DiskCovering.N27.Lower.Classification.TwoDeepActual
public import DiskCovering.N27.Lower.B15.Elimination.TenRelabel
meta import DiskCovering.N27.Lower.B15.Elimination.TenRelabel
public import DiskCovering.N27.Lower.B15.Elimination.Bundle01
meta import DiskCovering.N27.Lower.B15.Elimination.Bundle01
public import DiskCovering.N27.Lower.Residual.ActualPathFarkas
meta import DiskCovering.N27.Lower.Residual.ActualPathFarkas

@[expose] public section


/-! One physical placement for every B15 ten-shell source.
The source may retain any proved outer faces and any checked subgraph of
the same two actual deep sites. Its owner frame is composed once with
the boundary diagram frame; every source center has one shared image.
-/
namespace DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork
open DiskCovering.N27.Root (upperRadiusQ)
open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Residual.SourceGraphMap Classification.BoundarySourceRealization
open DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel

def ownerLabel (i : Fin 15) : Fin 27 := i.castAdd 12
def innerLabel (a : Fin 12) : Fin 27 := Fin.natAdd 15 a
def shellLabel (j : Fin 10) : Fin 27 := innerLabel (j.castAdd 2)

def innerAdj (g : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10) (a b : Fin 27) : Bool :=
  if ha : 15≤a.val then
    if hb : 15≤b.val then g.adj ⟨a.val-15,by have := a.isLt;omega⟩
      ⟨b.val-15,by have := b.isLt;omega⟩
    else false
  else false

def graph (r sourceFrame : DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.Data)
    (outer : Finset (Finset ℕ)) (g : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10) : Graph 15 27 where
  owner := fun i => ![ownerLabel (ownerInv r (anchor (compose r sourceFrame) i)),
    ownerLabel (ownerInv r (nextOwner (anchor (compose r sourceFrame) i)))]
  adjacency := fun a b => decide (∃ f∈outer,a.val∈f ∧ b.val∈f) || innerAdj g a b

def empty : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10 :=
  ⟨fun _ _ => false,fun _ => false,fun _ => false,false⟩

theorem empty_adj (a b : Fin 12) : empty.adj a b=false := by
  have h : ∀ a b : Fin 12,empty.adj a b=false := by native_decide
  exact h a b

noncomputable section
variable {R : ℝ} {C : ActualCompetitor R} {u : Fin 10 → Fin 15}
variable (E : ActualTwoDeepDiagram C u)

def vertex (v : Fin 27) : Fin C.siteCount :=
  if hv : v.val<15 then E.boundary.owner ⟨v.val,hv⟩
  else E.site ⟨v.val-15,by have := v.isLt;omega⟩

@[simp] theorem vertex_owner (i : Fin 15) : vertex E (ownerLabel i)=E.boundary.owner i := by
  simp [vertex,ownerLabel,i.isLt]
@[simp] theorem vertex_inner (a : Fin 12) : vertex E (innerLabel a)=E.site a := by
  have hn : ¬15+a.val<15 := by omega
  simp [vertex,innerLabel,hn]
@[simp] theorem vertex_shell (j : Fin 10) : vertex E (shellLabel j)=E.boundary.shell j := by
  rw [shellLabel,vertex_inner]
  exact E.site_shell j

def realization (r sourceFrame : DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.Data)
    (hr : E.boundary.relabel=DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.toBoundary r)
    (outer : Finset (Finset ℕ)) (g : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10)
    (hf : FacesRealized C (vertex E) outer)
    (hg : ∀ a b,g.adj a b=true → E.graph.adj a b=true) :
    FramedRealization C E.boundary.count (frame (compose r sourceFrame))
      (graph r sourceFrame outer g) where
  vertex := vertex E
  owner := by
    intro i
    constructor
    · change vertex E (ownerLabel (ownerInv r (anchor (compose r sourceFrame) i)))=_
      rw [vertex_owner,E.boundary.owner_binding,hr]
      change DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C E.boundary.count
        (owner r (ownerInv r (anchor (compose r sourceFrame) i)))=_
      rw [owner_right]
      rfl
    · change vertex E (ownerLabel (ownerInv r (nextOwner (anchor (compose r sourceFrame) i))))=_
      rw [vertex_owner,E.boundary.owner_binding,hr]
      change DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C E.boundary.count
        (owner r (ownerInv r (nextOwner (anchor (compose r sourceFrame) i))))=_
      rw [owner_right]
      rfl
  adjacency := by
    intro a b hab
    change (decide (∃ f∈outer,a.val∈f ∧ b.val∈f) || innerAdj g a b)=true at hab
    rcases Bool.or_eq_true_iff.mp hab with hout | hin
    · obtain ⟨f,hfmem,ha,hb⟩ := of_decide_eq_true hout
      exact hf f hfmem a b ha hb
    · by_cases ha : 15≤a.val
      · by_cases hb : 15≤b.val
        · let aa : Fin 12 := ⟨a.val-15,by have := a.isLt;omega⟩
          let bb : Fin 12 := ⟨b.val-15,by have := b.isLt;omega⟩
          have h : g.adj aa bb=true := by simpa only [innerAdj,dite_eq_left ha,dite_eq_left hb] using hin
          have he : a=innerLabel aa := by apply Fin.ext;dsimp [innerLabel,aa];omega
          have hf' : b=innerLabel bb := by apply Fin.ext;dsimp [innerLabel,bb];omega
          rw [he,hf',vertex_inner,vertex_inner]
          exact Or.inr ((E.graph_adj_iff aa bb).mp (hg aa bb h))
        · simp only [innerAdj,dite_eq_left ha,dite_eq_right hb,Bool.false_eq_true] at hin
      · simp only [innerAdj,dite_eq_right ha,Bool.false_eq_true] at hin

theorem ordinary_excluded (entry : DiskCovering.N27.Lower.Residual.GeneralOrdinaryPhysical.Entry 15)
    (checked : entry.check (upperRadiusQ^2)=true)
    (r sourceFrame : DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.Data) (hr : E.boundary.relabel=DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.toBoundary r)
    (outer : Finset (Finset ℕ)) (g : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10)
    (mapping : DiskCovering.N27.Lower.Residual.SourceGraphMap.Map 27)
    (hmap : mapping.check (graph r sourceFrame outer g) entry.certificate.data=true)
    (hf : FacesRealized C (vertex E) outer)
    (hg : ∀ a b,g.adj a b=true → E.graph.adj a b=true) : False := by
  let actual := realization E r sourceFrame hr outer g hf hg
  exact DiskCovering.N27.Lower.Residual.GeneralOrdinaryActual.excluded C E.boundary.count entry checked
    (frame (compose r sourceFrame)) (frame_valid _)
    (actual.incidence mapping entry.certificate.data hmap)

theorem legacy_excluded (source : Fin 574)
    (r sourceFrame : DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.Data) (hr : E.boundary.relabel=DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.toBoundary r)
    (outer : Finset (Finset ℕ)) (g : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10)
    (mapping : DiskCovering.N27.Lower.Residual.SourceGraphMap.Map 27)
    (hmap : mapping.check (graph r sourceFrame outer g) (Ordinary.Residual.B15Ordinary.allData source)=true)
    (hf : FacesRealized C (vertex E) outer)
    (hg : ∀ a b,g.adj a b=true → E.graph.adj a b=true) : False := by
  let actual := realization E r sourceFrame hr outer g hf hg
  exact DiskCovering.N27.Lower.B15.Elimination.Residual.OrdinaryActual.excluded C E.boundary.count source
    (frame (compose r sourceFrame)) (frame_valid _)
    (actual.incidence mapping (Ordinary.Residual.B15Ordinary.allData source) hmap)

theorem path_excluded (source : DiskCovering.N27.Lower.Residual.ActualPathFarkas.Certificate 15) (checked : source.check=true)
    (r sourceFrame : DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.Data) (hr : E.boundary.relabel=DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenRelabel.toBoundary r)
    (outer : Finset (Finset ℕ)) (g : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10)
    (mapping : DiskCovering.N27.Lower.Residual.SourceGraphMap.Map 27)
    (hmap : mapping.check (graph r sourceFrame outer g) source.data=true)
    (hf : FacesRealized C (vertex E) outer)
    (hg : ∀ a b,g.adj a b=true → E.graph.adj a b=true) : False := by
  let actual := realization E r sourceFrame hr outer g hf hg
  exact source.excluded checked C E.boundary.count
    (frame (compose r sourceFrame)) (frame_valid _)
    (actual.incidence mapping source.data hmap)




end
end DiskCovering.N27.Lower.B15.Elimination.Residual.B15TenNetwork
