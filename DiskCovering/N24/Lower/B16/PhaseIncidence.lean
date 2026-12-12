module

public import DiskCovering.N24.Lower.B16.PhaseOriginal
meta import DiskCovering.N24.Lower.B16.PhaseOriginal

@[expose] public section

namespace DiskCovering.N24.Lower.B16.PhaseIncidence
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N24.Lower.B16.PhaseFrameBindings DiskCovering.N24.Lower.B16.PhaseNetwork DiskCovering.Geometry.UnitDiskVoronoi

abbrev Site := Fin 24
abbrev Face := Fin 30

def siteNode (j : Site) : V := ⟨j.val,by omega⟩
def faceNode (f : Face) : V := ⟨24+f.val,by omega⟩
def ownerNode (k : Port) : Site := ⟨k.val,by omega⟩
def next (k : Port) : Port := ⟨(k.val+1)%16,by omega⟩

/-- Recover original incidence solely from the stored ordered rod endpoints. -/
def incident (n : Net) (f : Face) (j : Site) : Prop :=
  ∃ t : Fin n.rods.size,points n t=(faceNode f,siteNode j)

def headCheck (n : Net) := decide (∀ t : Fin n.rods.size,
  let p:=points n t
  24≤p.1.val ∧ p.2.val<24 ∧ (54≤p.1.val →
    p.2.val=p.1.val-54 ∨ p.2.val=(p.1.val-54+1)%16))

theorem all_heads : ∀ i,headCheck (net i)=true := by native_decide

variable {N : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover N R) (hb : D.B=16)

noncomputable def place (s : Site → Fin D.m) (g : Face → D.Face) (v : V) : Point :=
  if h : v.val<24 then D.center (s ⟨v.val,h⟩)
  else if t : v.val<54 then D.witness (g ⟨v.val-24,by omega⟩)
  else D.boundary.switch (DiskCovering.N24.Lower.B16.PathExclusion.port D hb ⟨v.val-54,by omega⟩)

theorem at_site (s) (g) (j : Site) : place D hb s g (siteNode j)=D.center (s j) := by
  simp [place,siteNode,j.isLt]

theorem at_face (s) (g) (f : Face) : place D hb s g (faceNode f)=D.witness (g f) := by
  have h : 24+f.val<54 := by omega
  simp [place,faceNode,h]

theorem at_port (s) (g) (k : Port) :
    place D hb s g (port k)=D.boundary.switch (DiskCovering.N24.Lower.B16.PathExclusion.port D hb k) := by
  have h : ¬ (54 + k.val < 24) := by omega
  simp [place,port,h]

theorem next_port (k : Port) :
    DiskCovering.N24.Lower.B16.PathExclusion.port D hb (next k)=D.boundary.next (DiskCovering.N24.Lower.B16.PathExclusion.port D hb k) := by
  apply Fin.ext
  change (k.val+1)%16=(k.val+1)%D.B
  rw [hb]

/-- A finite source-to-original face match now suffices. No numerical or analytic
hypothesis is required of the labels. The second endpoint of a switch rod is
the owner of the following boundary arc, including the wrap at 16. -/
theorem excludes {i : Fin 5} (hu : D.rho≤comparisonRadius) (s : Site → Fin D.m)
    (outer : ∀ k,s (ownerNode k)=D.boundary.owner (DiskCovering.N24.Lower.B16.PathExclusion.port D hb k))
    (faces : ∀ f,∃ g : D.Face,∀ j,incident (net i) f j → s j∈g.val) : False := by
  classical
  choose g gon using faces
  apply DiskCovering.N24.Lower.B16.PhaseOriginal.excludes D hb hu i (place D hb s g)
  · intro k
    exact at_port D hb s g k
  · intro t
    let p:=points (net i) t
    obtain ⟨ha,hbnd,hcap⟩:=of_decide_eq_true (all_heads i) t
    let j : Site := ⟨p.2.val,hbnd⟩
    have ej : p.2=siteNode j := Fin.ext rfl
    change sqDist (place D hb s g p.1) (place D hb s g p.2)≤D.rho^2
    rw [ej,at_site]
    by_cases cap : 54≤p.1.val
    · let k : Port := ⟨p.1.val-54,by have h:=p.1.isLt; omega⟩
      have ek : p.1=port k := Fin.ext (by change p.1.val=54+(p.1.val-54); omega)
      rw [ek,at_port]
      have b:=D.boundary.switch_cells (DiskCovering.N24.Lower.B16.PathExclusion.port D hb k)
      rcases hcap cap with h|h
      · have e : j=ownerNode k := Fin.ext h
        rw [e,outer]
        exact cell_distance_le D.covering b.1
      · have e : j=ownerNode (next k) := Fin.ext h
        rw [e,outer,next_port]
        exact cell_distance_le D.covering b.2
    · change 24 ≤ p.1.val at ha
      let f : Face := ⟨p.1.val-24,by omega⟩
      have ef : p.1=faceNode f := Fin.ext (by change p.1.val=24+(p.1.val-24); omega)
      have mem : incident (net i) f j := ⟨t,Prod.ext ef ej⟩
      rw [ef,at_face]
      exact D.witness_rods (g f) (gon f j mem)

end DiskCovering.N24.Lower.B16.PhaseIncidence
