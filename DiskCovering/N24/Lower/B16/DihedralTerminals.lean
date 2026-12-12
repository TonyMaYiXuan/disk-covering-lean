module

public import DiskCovering.N24.Lower.B16.OriginalTerminals
public import DiskCovering.N24.Lower.B16.CyclicClock

@[expose] public section

namespace DiskCovering.N24.Lower.B16.DihedralTerminals
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N24.Lower.B16.OriginalRodLabels DiskCovering.N24.Lower.B16.PathExclusion DiskCovering.N24.Lower.Exact.Kernels DiskCovering.N24.Lower.Exact.Kernels.SignedBudget DiskCovering.N24.Lower.B16.CyclicClock

variable {N : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover N R) (hb : D.B=16)

structure Match (es : List (V×V)) (shift : Port) (flipped : Bool) where
  sites : Site → Fin D.m
  faces : Face → D.Face
  owners : ∀ i,sites (ownerNode i)=D.boundary.owner (port D hb (owner shift flipped i))
  incidence : ∀ f j,(faceNode f,siteNode j)∈es → sites j∈(faces f).val

namespace Match
variable {D hb} {es : List (V×V)} {s : Port} {rev : Bool} (X : Match D hb es s rev)
noncomputable section

def point (v : V) :=
  if h : v.val<24 then D.center (X.sites ⟨v.val,h⟩)
  else if t : v.val<40 then physicalPin D hb s rev ⟨v.val-24,by omega⟩
  else D.witness (X.faces ⟨v.val-40,by omega⟩)
def z (v : V) := pose D hb s rev (X.point v)

theorem at_site (j : Site) : X.point (siteNode j)=D.center (X.sites j) := by
  simp [point,siteNode,j.isLt]
theorem at_pin (i : Port) : X.point (pin i)=physicalPin D hb s rev i := by
  have h : 24+i.val<40 := by omega
  simp [point,pin,h]
theorem at_face (f : Face) : X.point (faceNode f)=D.witness (X.faces f) := by
  have outer : ¬ 40 + f.val < 24 := by omega
  have inner : ¬ 40 + f.val < 40 := by omega
  simp [point, faceNode, outer, inner]
theorem pin_turn (i : Port) :
    X.z (pin i)=boundaryPoint (turn D hb s rev i.val) := by
  rw [z,X.at_pin,pin_point]

def common (w : V) : ℝ :=
  if h : w.val<40 then
    let i:=DiskCovering.N24.Lower.B16.StressRodWindows.asPort w
    sqDist (physicalPin D hb s rev i) (D.center (D.boundary.owner (port D hb (owner s rev i))))
  else
    let f:=X.faces ⟨w.val-40,by have:=w.isLt;omega⟩
    sqDist (D.witness f) (D.center (f.labels 0))

theorem cost_le (w : V) : X.common w≤D.rho^2 := by
  unfold common
  split
  · exact cell_distance_le D.covering (pin_cells D hb s rev _).1
  · exact D.witness_rods _ (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.labels_mem _ _)

theorem rod_eq (es_ok : es.all legal=true) (e : V×V) (m : e∈es) :
    sqDist (X.z e.1) (X.z e.2)=X.common e.1 := by
  have hl := List.all_eq_true.mp es_ok e m
  obtain ⟨low,hi,cap⟩ := of_decide_eq_true hl
  let j : Site:=⟨e.2.val,hi⟩
  have ej : e.2=siteNode j := Fin.ext rfl
  simp only [z,pose,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.frame_sqDist,ej,X.at_site]
  by_cases sw : e.1.val<40
  · let k : Port:=⟨e.1.val-24,by omega⟩
    have ek : e.1=pin k := Fin.ext (by change e.1.val=24+(e.1.val-24);omega)
    have hp : DiskCovering.N24.Lower.B16.StressRodWindows.asPort e.1=k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    rw [common,dite_eq_left sw,hp,ek,X.at_pin]
    rcases cap sw with h|h
    · have he : j=ownerNode k := Fin.ext h
      rw [he,X.owners]
    · have he : j=ownerNode (finRotate 16 k) := Fin.ext (by
        change e.2.val=(finRotate 16 k).val
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]; exact h)
      rw [he,X.owners]
      obtain ⟨a,b⟩ := pin_cells D hb s rev k
      exact le_antisymm (b.2 _) (a.2 _)
  · let f : Face:=⟨e.1.val-40,by have:=e.1.isLt;omega⟩
    have ef : e.1=faceNode f := Fin.ext (by change e.1.val=40+(e.1.val-40);omega)
    change (e.1,e.2)∈es at m
    rw [ef,ej] at m
    rw [common,dite_eq_right sw]
    change sqDist (X.point e.1) (D.center (X.sites j))=
      sqDist (D.witness (X.faces f)) (D.center ((X.faces f).labels 0))
    rw [ef,X.at_face]
    exact D.witness_equal_distance _ (X.incidence f j m) ((X.faces f).labels_mem 0)

theorem lengths (hu : D.rho≤comparisonRadius) (ok : es.all legal=true)
    (e : V×V) (m : e∈es) : length (vsub (X.z e.1) (X.z e.2))≤(comparisonQ:ℝ) := by
  have h := (X.rod_eq ok e m).le.trans (X.cost_le e.1)
  change sqNorm (vsub (X.z e.1) (X.z e.2)) ≤ D.rho^2 at h
  exact (length_le_of_sq_le D.radius_nonneg h).trans hu

end
end Match

noncomputable section
theorem path (hu : D.rho≤comparisonRadius) (i : Fin Paths.Block000.rows.length)
    {s : Port} {rev : Bool} (X : Match D hb (Paths.Block000.rows.get i).rods s rev) : False := by
  let r := Paths.Block000.rows.get i
  let C := physical D hb hu s rev
  have ok := List.all_eq_true.mp Paths.Block000.accepted _ (List.get_mem _ i)
  have legalR := List.all_eq_true.mp DiskCovering.N24.Lower.B16.OriginalTerminals.path_shapes _ (List.get_mem _ i)
  exact r.sound ok C.θ X.z C.order C.base_bounds X.pin_turn (X.lengths hu legalR)

theorem stress (D : RadialStrictVoronoiCover 24 R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) (S : ActualAnnulus D)
    (i : Fin DiskCovering.N24.Lower.B16.Stresses.checkedRows.val.size) {s : Port} {rev : Bool}
    (X : Match D hb (rodList (DiskCovering.N24.Lower.B16.Stresses.checkedRows.val.get i)) s rev)
    (deep : X.sites 23=S.root.val) : False := by
  let r := DiskCovering.N24.Lower.B16.Stresses.checkedRows.val.get i
  let C := physical D hb hu s rev
  obtain ⟨ax,schur⟩ := DiskCovering.N24.Lower.B16.StressPacket.checked (DiskCovering.N24.Lower.B16.Stresses.checkedRows.property i)
  have sh := DiskCovering.N24.Lower.B16.OriginalTerminals.stress_shape i
  simp only [DiskCovering.N24.Lower.B16.OriginalTerminals.shape,Bool.and_eq_true] at sh
  obtain ⟨⟨⟨legalR,_⟩,units⟩,wins⟩ := sh
  obtain ⟨m,hm,pay⟩ := DiskCovering.N24.Lower.B16.StressRodWindows.bounds_at r C.θ X.z C.order X.pin_turn
    (X.lengths hu legalR) C.base_bounds wins
  have u : D.rho^2≤(comparisonQ:ℝ)^2 :=
    (sq_le_sq₀ D.radius_nonneg (by norm_num [comparisonQ])).mpr hu
  apply DiskCovering.N24.Lower.Exact.Kernels.SignedBudget.sound r.stress schur X.z
  · intro g hg
    refine ⟨X.common g.witness,(X.cost_le _).trans u,?_⟩
    intro j p hp
    exact X.rod_eq legalR (g.witness,j) (List.mem_flatMap.mpr
      ⟨g,hg,List.mem_map.mpr ⟨(j,p),hp,rfl⟩⟩)
  · intro e he
    obtain ⟨a,b⟩ := of_decide_eq_true (List.all_eq_true.mp units e he)
    let j : Port:=⟨e.1.val-24,by omega⟩
    have eq : e.1=pin j := Fin.ext (by change e.1.val=24+(e.1.val-24);omega)
    rw [eq,X.pin_turn,boundaryPoint_sqNorm]
  · intro e he
    have ee : e=(23,r.originPrice) := List.mem_singleton.mp he
    rw [ee]
    change sqNorm ((indices s rev).frame (raw D hb) (X.point (siteNode 23)))≤_
    rw [(indices s rev).frame_norm,X.at_site,deep]
    apply le_trans _ u
    convert cell_distance_le D.covering S.at_origin using 1
    dsimp [sqNorm,sqDist]
    ring
  · intro span h
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp (show span∈r.axes.map StressPacket.Axis.span from h)
    exact DiskCovering.N24.Lower.B16.StressRodWindows.projected_at C.θ X.z X.pin_turn hm v (ax v hv) (pay v hv)
  · exact C.edge_floor X.z X.pin_turn

end
end DiskCovering.N24.Lower.B16.DihedralTerminals
