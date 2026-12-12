module

public import DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRole

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedPayment
open Root (upperRadius)
open DiskCovering.Geometry.Basic (length_vsub_swap)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.StarFaceGeometry B18.K9.Shell.Ears.NinePath B18.K9.Shell.Ears.NinePath.Ring B18.K9.Shell.Ears.TwoEars.Fan B18.TwoEars.Fan
open DiskCovering.N30.Lower.B17.FullStars.FullStarRates DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger DeepGeometry.Flux.DeepFlux Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenWord Whole.Eleven.ElevenNumbering DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open DiskCovering.N30.Lower.B17.FullStars.FullStarPort DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRole DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedFace
open scoped Classical BigOperators

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (hb:M.diagram.B=17) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (p:Placement) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
local notation "I" => ownerIndex M P hk hb p
local notation "bill₀" => DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger.bill M P hk two p
local notation "v" => coord M P hk two p

def corner (s:Fin M.diagram.m) (a b:Fin M.diagram.B) (f:M.diagram.Face) (l r:Bool):ℝ:=
  extra M s (O D a) (O D b) f l r-alpha l*eta D a b-alpha r*eta D b a

theorem reversed (s:Fin M.diagram.m) (a b:Fin M.diagram.B) (f:M.diagram.Face) (l r:Bool):
    corner M s b a f r l=corner M s a b f l r:=by
  rw [corner,corner,reverse_extra];ring

def correction {w:Code} (H:Synchronized M P hk p whole w) (z:Outer w):ℝ:=
  corner M (v (lift (DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.shellId z.1))) (I (start w z)) (I (stop w z))
    (DiskCovering.N30.Lower.B17.FullStars.FullStarPort.actual M P hk p whole H z).val (leftFlag z) (rightFlag z)

/-- The price row acts on the two normalized owners of the original port. Reversing a
near-ear price exchanges the owners, both angle marks and both legs together. -/
theorem port (hm:M.diagram.m=30) (one:ears D=1) (w:Code) (H:Synchronized M P hk p whole w)
    (reg:regular w) (pure:M.diagram.Face) (hp:pure∈layer D (Q D) 0) (z:Outer w)
    (c:Fares) (valid:∀k d l r,check (canonicalMode k l r) d (l || r) (l && r) (c k d l r)=true):
    bill₀ marked w (DiskCovering.N30.Lower.B17.FullStars.FullStarPort.actual M P hk p whole H z).val+
      (if cut w z then area pure upperRadius else 0)+DiskCovering.N30.Lower.B17.FullStars.FullStarSingleCosts.edges M P hk hb p marked w z+
      endpointCost M P hk hb p w z+correction M P hk hb two p whole H z≤(price c p.model w z:ℝ):=by
  let f:=DiskCovering.N30.Lower.B17.FullStars.FullStarPort.actual M P hk p whole H z
  let s:=DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.shellId z.1
  let a:=I (start w z); let b:=I (stop w z)
  let back:=reverseFee w z
  let l:=leftFlag z;let r:=rightFlag z
  let k:=DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRole.kind w z
  let u:=outerPort M P hk p whole H z.1 z.2
  let x:=left M P whole u.1 u.2;let y:=right M P whole u.1 u.2
  let θ:=B18.K9.Shell.Ears.NinePath.Ring.turn D x y;let V:=B18.K9.Shell.Ears.NinePath.Retained.wedge D x y
  have phys:=original_edges M P hk hb p whole hm one w H reg pure hp z
  change Edge (cut w z) θ (eta D a b) (eta D b a) V (square D a b) (outerRadius D a) (outerRadius D b) ∧
      (marked.turn/100000:ℝ)*θ-V=_ at phys
  have typeEq:isCut (mode k)=cut w z:=by
    cases c':cut w z <;> cases t':(touches w (start w z) || touches w (stop w z)) <;>
      simp [k,DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRole.kind,mode,c',t',isCut]
  have bound:Edge (isCut (mode k)) θ (eta D a b) (eta D b a) V (square D a b) (outerRadius D a) (outerRadius D b):=by
    rw [typeEq];exact phys.1
  have incidence:=atom_incidence M P whole u.1 u.2
  obtain ⟨_,_,hx,hy,ne,_⟩:=directed_edge_owners M.diagram.normalizedCover f.val incidence.2.2
  have ports:=DiskCovering.N30.Lower.B17.FullStars.FullStarPort.endpoints M P hk hb p whole H one.le z
  have members:O D a∈f.val.val ∧ O D b∈f.val.val ∧ O D a≠O D b:=by
    change O D x∈f.val.val at hx;change O D y∈f.val.val at hy;change O D x≠O D y at ne
    change x=I (if p.back then stop w z else start w z) ∧ y=I (if p.back then start w z else stop w z) at ports
    cases h:p.back <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] at ports
    · simpa only [a,b,←ports.1,←ports.2] using And.intro hx (And.intro hy ne)
    · simpa only [a,b,←ports.1,←ports.2] using And.intro hy (And.intro hx ne.symm)
  have hit:=shell_hit M P hk hb p whole H one.le two z
  have tipEq:=tip_eq M P hk hb p w z
  have use (a b:Fin M.diagram.B) (ha:O D a∈f.val.val) (hb':O D b∈f.val.val) (ab:O D a≠O D b)
      (l r:Bool) (geo:Edge (isCut (mode k)) θ (eta D a b) (eta D b a) V (square D a b) (outerRadius D a) (outerRadius D b)):
      (marked.turn/100000:ℝ)*θ-V+bill₀ marked w f.val+
        corner M (v (lift s)) a b f.val l r+tip (mode k) (outerRadius D a) (outerRadius D b)≤(c k (keyOf p.model w z) l r:ℝ):=by
    have h:=DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedFace.original M P hk two p w s f.val f.property hit a b ha hb' ab l r (mode k) _ geo
      (valid k (keyOf p.model w z) l r)
    unfold corner
    linarith only [h]
  dsimp only [DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRole.price,correction]
  change bill₀ marked w f.val+_+_+endpointCost M P hk hb p w z+corner M (v (lift s)) a b f.val l r≤
    (c k (keyOf p.model w z) (DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRole.orient back l r) (DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRole.orient back r l):ℝ)
  change tip (mode k) (outerRadius D (DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRole.orient back a b)) (outerRadius D (DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRole.orient back b a))=_ at tipEq
  rcases members with ⟨ma,mb,ab⟩
  cases rot:back
  · have h:=use a b ma mb ab l r bound
    simp only [rot,DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRole.orient,Bool.false_eq_true,ite_false] at tipEq ⊢
    linarith only [h,phys.2,tipEq]
  · have flip:square D b a=square D a b:=congrArg (fun t:ℝ=>(t/upperRadius)^2/4) (length_vsub_swap _ _)
    have h:=use b a mb ma ab.symm r l (by rw [flip];exact bound.mirror)
    rw [reversed] at h
    simp only [rot,DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRole.orient,ite_true] at tipEq ⊢
    linarith only [h,phys.2,tipEq]

end
end DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedPayment
