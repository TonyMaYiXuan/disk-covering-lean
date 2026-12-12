module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarSides
public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarTriangle
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length_sq sqNorm vsub)
open DiskCovering.N30.Lower.B17.FullStars.FullStarRates DiskCovering.N30.Lower.B17.FullStars.FullStarModel DiskCovering.N30.Lower.B17.FullStars.FullStarSides DeepGeometry.Flux.DeepFlux Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenWord
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Classical BigOperators Fin.NatCast

def deepOrShell (s:Site) : Option (Fin 13):=if h:s.val<13 then some ⟨s.val,h⟩ else none
def atVertex (m:Fin 1038) (w:Code) (v:Site) (f:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key→ℤ) (owner:ℤ):ℤ:=
  match deepOrShell v with
  | none=>owner
  | some i=>f (key m w i)
def angle (r:Rate) (m:Fin 1038) (w:Code) (i:Site):=atVertex m w i (Fee r) (-r.flux)
def polygon (r:Rate) (m:Fin 1038) (w:Code) (i:Site):=atVertex m w i (fun j=>(U r j:ℤ)) 0
def side (r:Rate) (m:Fin 1038) (w:Code) (i:Site):=atVertex m w i (fun j=>(B r j:ℤ)) 0
def weight (r:Rate) (m:Fin 1038) (w:Code) (t:Tile):ℤ:=100000-∑i∈t,polygon r m w i

/-- The signed shell-to-shell and shell-to-deep transfers use the opposite pair of the named corner. -/
def edgeFee (r:Rate) (m:Fin 1038) (w:Code) (t:Tile) (i:Site) : ℤ:=
  side r m w i+unitCoefficient r m t i-
    if kind t=4 ∧ i.val<11 ∧ ∃j∈t,j≠i ∧ j.val<11 ∧ 0<widthAt w (j.val:Rim) then r.interface else 0

def binds (r:Rate) (m:Fin 1038) (w:Code) (x y z:Site) (q:Faces.FullFaceGrid.Price) : Prop:=
  let t:Tile:={x,y,z}
  q.w=weight r m w t ∧ q.a 0=angle r m w x ∧ q.a 1=angle r m w y ∧ q.a 2=angle r m w z ∧
    q.b 0=edgeFee r m w t x ∧ q.b 1=edgeFee r m w t y ∧ q.b 2=edgeFee r m w t z
instance (r:Rate) (m:Fin 1038) (w:Code) (x y z:Site) (q:Faces.FullFaceGrid.Price) : Decidable (binds r m w x y z q):=by
  unfold binds;infer_instance

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (p:Placement)
local notation "D" => M.diagram
local notation "face" => original M P hk two p
local notation "v" => coord M P hk two p

def charge (r:Rate) (w:Code) (t:Tile) : ℝ:=
    (weight r p.model w t/100000:ℝ)*areaAt M P hk two p t+
      ∑i∈t, ((angle r p.model w i/100000:ℝ)*theta M P hk two p t i+
        (edgeFee r p.model w t i/100000:ℝ)*square M P hk two p i t)

/-- A checked local row charges the three actual points and their opposite original sides. -/
theorem paid (T:Chart M P hk two p) (r:Rate) (w:Code) (x y z:Site)
    (xy:x≠y) (xz:x≠z) (yz:y≠z) (member:({x,y,z}:Tile)∈tiles p.model)
    (q:Faces.FullFaceGrid.Price) (checked:Faces.FullFaceGrid.check q=true) (same:binds r p.model w x y z q):
    charge M P hk two p r w {x,y,z} ≤(q.fare:ℝ)/Faces.FullFaceGrid.den:=by
  let t:Tile:={x,y,z}
  have hit (i:Site) (h:i∈t):v i∈(face t).val:=by rw [T.face t member];exact Finset.mem_image_of_mem _ h
  have X:x∈t:=by simp [t]
  have Y:y∈t:=by simp [t]
  have Z:z∈t:=by simp [t]
  have inj:=T.distinct t member
  have rate:=Faces.FullFaceGrid.paid D (M.diagram.rho_lt.trans radius_lt_upperRadius) q checked (face t)
    (hit x X) (hit y Y) (hit z Z) (fun h=>xy (inj X Y h)) (fun h=>xz (inj X Z h)) (fun h=>yz (inj Y Z h))
  have norm (i j:Site) : B18.TwoEars.Fan.Zero.sideSq D (v i) (v j)=DeepGeometry.Flux.DeepFlux.dist M P hk two p i j:=by
    rw [B18.TwoEars.Fan.Zero.sideSq,div_pow,length_sq];dsimp only [DeepGeometry.Flux.DeepFlux.dist,sqNorm,vsub,sqDist]
  have symmetric (i j:Site) : DeepGeometry.Flux.DeepFlux.dist M P hk two p i j=DeepGeometry.Flux.DeepFlux.dist M P hk two p j i:=by dsimp only [DeepGeometry.Flux.DeepFlux.dist,sqDist];ring
  have ox:=DeepGeometry.Flux.DeepFlux.named_square M P hk two p T t member x y z rfl xy xz yz
  have oy:=DeepGeometry.Flux.DeepFlux.named_square M P hk two p T t member y x z (by ext a;simp [t,or_left_comm]) xy.symm yz xz
  have oz:=DeepGeometry.Flux.DeepFlux.named_square M P hk two p T t member z x y (by ext a;simp [t,or_comm,or_left_comm]) xz.symm yz.symm xy
  obtain ⟨W,a,b,c,d,e,f⟩:=same
  simp only [norm,W,a,b,c,d,e,f] at rate
  rw [symmetric z y,symmetric y x] at rate
  dsimp only [t] at ox oy oz rate
  change (weight r p.model w {x,y,z}/100000:ℝ)*areaAt M P hk two p {x,y,z}+_≤_
  simp only [Finset.sum_insert (show x∉({y,z}:Tile) by simp [xy,xz]),Finset.sum_pair yz,ox,oy,oz]
  dsimp only [areaAt,theta]
  linarith only [rate]

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarTriangle
