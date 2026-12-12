module

public import DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedEnds
public import DiskCovering.N30.Lower.B17.FullStars.FullStarSingleCosts

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRole
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length_vsub_swap)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.StarFaceGeometry B18.K9.Shell.Ears.NinePath B18.K9.Shell.Ears.NinePath.Ring B18.K9.Shell.Ears.TwoEars.Fan B18.TwoEars.Fan
open DiskCovering.N30.Lower.B17.FullStars.FullStarRates DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger DeepGeometry.Flux.DeepFlux Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenWord Whole.Eleven.ElevenNumbering DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes
open DiskCovering.N30.Lower.B17.FullStars.FullStarPort Classification.OwnerEdgeGeometry
open scoped Classical BigOperators

def leftFlag {w:Code} (z:Outer w):Bool:=decide (0<z.2.val)
def rightFlag {w:Code} (z:Outer w):Bool:=decide (z.2.val+1<widthAt w z.1)
def reverseFee (w:Code) (z:Outer w):Bool:=!cut w z && !touches w (start w z) && touches w (stop w z)
def kind (w:Code) (z:Outer w):Fin 3:=
  if cut w z then 2 else if touches w (start w z) || touches w (stop w z) then 1 else 0
def mode (k:Fin 3):Kind:=if k.val=0 then .ordinary else if k.val=2 then .cut else .nearLeft
def orient {α:Type*} (back:Bool) (a b:α):α:=if back then b else a
def canonicalMode (k:Fin 3) (l r:Bool):Kind:=
  if !l && r then DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedFace.mirrorMode (mode k) else mode k

abbrev Fares:=Fin 3→DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key→Bool→Bool→ℚ

def price (c:Fares) (m:Fin 1038) (w:Code) (z:Outer w):ℚ:=
  let sw:=reverseFee w z
  let l:=leftFlag z
  let r:=rightFlag z
  c (kind w z) (keyOf m w z) (orient sw l r) (orient sw r l)

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (hb:M.diagram.B=17) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (p:Placement) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
local notation "I" => ownerIndex M P hk hb p
local notation "E" => edgeIndex M P hk hb p
local notation "C" => DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.edgeCost M

def endpointCost (w:Code) (z:Outer w):ℝ:=
  (marked.endpoint/100000:ℝ)*∑i:Fin 17,(endCharge w z i:ℝ)*DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.fee (outerRadius D (I i))

theorem endpoints_zero (w:Code) (reg:regular w):(∑z:Outer w,endpointCost M P hk hb p w z)=0:=by
  unfold endpointCost
  rw [←Finset.mul_sum,Finset.sum_comm]
  have zero (i:Fin 17):(∑z:Outer w,(endCharge w z i:ℝ))=0:=by exact_mod_cast reg.2.2.1 i
  simp only [←Finset.sum_mul,zero,zero_mul,Finset.sum_const_zero,mul_zero]

theorem tip_eq (w:Code) (z:Outer w):
    let b:=reverseFee w z
    let a:=I (start w z)
    let e:=I (stop w z)
    DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.tip (mode (kind w z)) (outerRadius D (orient b a e)) (outerRadius D (orient b e a))=
      endpointCost M P hk hb p w z:=by
  dsimp only
  by_cases C':cut w z=true <;> by_cases L:touches w (start w z)=true <;> by_cases R:touches w (stop w z)=true <;>
    simp [DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.tip,mode,kind,orient,reverseFee,endpointCost,endCharge,C',L,R,Int.cast_ite,ite_mul,
      add_mul,mul_neg,mul_add,mul_zero,Finset.sum_add_distrib]

/-- The true oriented mixed triangle can be read in either ordering of its two owners.
Its radius, sector angle and wedge stay attached to the actual positive arc. -/
theorem original_edges (hm:M.diagram.m=30) (one:ears D=1) (w:Code) (H:Synchronized M P hk p whole w)
    (reg:regular w) (pure:M.diagram.Face) (hp:pure∈layer D (Q D) 0) (z:Outer w):
    let a:=I (start w z)
    let b:=I (stop w z)
    let u:=outerPort M P hk p whole H z.1 z.2
    let x:=left M P whole u.1 u.2
    let y:=right M P whole u.1 u.2
    let θ:=B18.K9.Shell.Ears.NinePath.Ring.turn D x y
    let V:=B18.K9.Shell.Ears.NinePath.Retained.wedge D x y
    Edge (cut w z) θ (eta D a b) (eta D b a) V (square D a b) (outerRadius D a) (outerRadius D b) ∧
      (marked.turn/100000:ℝ)*θ-V=DiskCovering.N30.Lower.B17.FullStars.FullStarSingleCosts.edges M P hk hb p marked w z+
        (if cut w z then area pure upperRadius else 0):=by
  let a:=start w z
  let u:=outerPort M P hk p whole H z.1 z.2
  let x:=left M P whole u.1 u.2
  let y:=right M P whole u.1 u.2
  have lr:=DiskCovering.N30.Lower.B17.FullStars.FullStarPort.endpoints M P hk hb p whole H one.le z
  change x=I (if p.back then stop w z else a) ∧ y=I (if p.back then a else stop w z) at lr
  have sq (v t:Fin M.diagram.B):square D v t=square D t v:=
    congrArg (fun k:ℝ=>(k/upperRadius)^2/4) (length_vsub_swap _ _)
  have flip {c:Bool} (ed:Edge c (B18.K9.Shell.Ears.NinePath.Ring.turn D x y) (eta D x y) (eta D y x) (B18.K9.Shell.Ears.NinePath.Retained.wedge D x y)
      (square D x y) (outerRadius D x) (outerRadius D y)):
      Edge c (B18.K9.Shell.Ears.NinePath.Ring.turn D x y) (eta D (I a) (I (stop w z))) (eta D (I (stop w z)) (I a))
        (B18.K9.Shell.Ears.NinePath.Retained.wedge D x y) (square D (I a) (I (stop w z))) (outerRadius D (I a)) (outerRadius D (I (stop w z))):=by
    cases b:p.back
    · simp only [b,Bool.false_eq_true,ite_false] at lr
      simpa only [←lr.1,←lr.2] using ed
    · simp only [b,ite_true] at lr
      rw [←lr.1,←lr.2,sq y x]
      exact ed.mirror
  have edge:=ports M P whole (mixed_span_seventeen D hb hm.le (M.diagram.rho_lt.trans radius_lt_upperRadius)) u.1 u.2
  dsimp only
  by_cases c:cut w z=true
  · have st:stop w z=a+2:=of_decide_eq_true c
    let j:=first M P hk hb p a
    have phys:=double_ends M P hk hb p a
    have xx:x=j ∧ y=N D (N D j):=by
      rw [st] at lr
      cases b:p.back <;> simp only [b,Bool.false_eq_true,ite_false,ite_true] at phys lr <;>
        exact ⟨lr.1.trans phys.1,lr.2.trans phys.2.1⟩
    have trueEar:=cut_face M P hk hb p whole H one.le z st
    have unique:face D j=pure:=Finset.card_le_one.mp one.le _ ((pure_iff D _).mp trueEar.pure) _ hp
    have jp:jump M P whole u.1 u.2=2:=by
      change (if y=N D x then 1 else 2:ℕ)=2
      rw [xx.1,xx.2,ite_eq_right (fun h=>next_ne D _ h.symm)]
    have sum:=Classification.OwnerTriangle.double_angle D j (M.diagram.rho_lt.trans radius_lt_upperRadius)
    have ear:=ear_identity D trueEar
    have areaEq:area pure upperRadius=B18.Caps.Quad.B18Actual.QuadLedger.wedge D j+B18.Caps.Quad.B18Actual.QuadLedger.wedge D (N D j)-
        B18.K9.Shell.Ears.NinePath.Retained.wedge D j (N D (N D j)):=by
      rw [←unique];unfold B18.Caps.Quad.B18Actual.QuadLedger.wedge B18.Caps.Quad.B18Actual.QuadLedger.norm B18.K9.Shell.Ears.NinePath.Retained.wedge
      rw [←add_div,←sub_div]
      apply (eq_div_iff (by norm_num [upperRadius,upperRadiusQ]:2*upperRadius^2≠0)).mpr
      linarith only [ear]
    have edges:DiskCovering.N30.Lower.B17.FullStars.FullStarSingleCosts.edges M P hk hb p marked w z=
        C (marked.turn/100000:ℝ) j+C (marked.turn/100000:ℝ) (N D j):=by
      simp only [DiskCovering.N30.Lower.B17.FullStars.FullStarSingleCosts.edges,DiskCovering.N30.Lower.B17.FullStars.FullStarPort.covered,c,true_and,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
        add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      rcases phys.2.2 with ⟨l,r⟩|⟨l,r⟩
      · rw [l,r]
      · rw [l,r,add_comm]
    simp only [c,ite_true]
    constructor
    · apply flip;simpa only [jp,decide_true] using edge
    · change (marked.turn/100000:ℝ)*B18.K9.Shell.Ears.NinePath.Ring.turn M.diagram x y-B18.K9.Shell.Ears.NinePath.Retained.wedge M.diagram x y=_
      rw [xx.1,xx.2,edges,areaEq]
      have eqk (k:Fin M.diagram.B):Classification.OwnerTriangle.g M.diagram k=edgeTurn M.diagram k:=by
        have pos:=(Classification.OwnerEdgeGeometry.edge_bounds M.diagram (M.diagram.rho_lt.trans radius_lt_upperRadius) k).1
        have det:=owner_gap_positive M.diagram k
        change 0≤Classification.OwnerTriangle.g M.diagram k at pos
        exact ((abs_of_nonneg pos).symm.trans (DiskCovering.Geometry.Basic.SignedAngle.abs_value _ _)).trans (ite_eq_left det.le).symm
      have hturn:B18.K9.Shell.Ears.NinePath.Ring.turn M.diagram j (N M.diagram (N M.diagram j))=edgeTurn M.diagram j+edgeTurn M.diagram (N M.diagram j):=by
        have hs:=sum.symm
        change DiskCovering.Geometry.Basic.VectorAngle.angle (Classification.OwnerTriangle.p M.diagram j) (Classification.OwnerTriangle.p M.diagram (M.diagram.boundary.next (M.diagram.boundary.next j)))=
          Classification.OwnerTriangle.g M.diagram j+Classification.OwnerTriangle.g M.diagram (N M.diagram j) at hs
        rw [←eqk j,←eqk (N M.diagram j)]
        exact hs
      rw [hturn];unfold DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.edgeCost;ring
  · have st:stop w z=a+1:=by simpa only [ite_eq_right c] using reg.1 z
    have xx:x=E a ∧ y=N D (E a):=by
      rw [st] at lr;exact ⟨lr.1,lr.2.trans (originalStep M P hk hb p a).symm⟩
    have jp:jump M P whole u.1 u.2=1:=by change (if y=N D x then 1 else 2:ℕ)=1;rw [xx.1,xx.2,ite_eq_left rfl]
    have det:=owner_gap_positive D (E a)
    have angle:edgeTurn D (E a)=B18.K9.Shell.Ears.NinePath.Ring.turn D (E a) (N D (E a)):=ite_eq_left det.le
    have edges:DiskCovering.N30.Lower.B17.FullStars.FullStarSingleCosts.edges M P hk hb p marked w z=C (marked.turn/100000:ℝ) (E a):=by
      simp [DiskCovering.N30.Lower.B17.FullStars.FullStarSingleCosts.edges,DiskCovering.N30.Lower.B17.FullStars.FullStarPort.covered,c,a,ite_mul]
    have no:cut w z=false:=by cases h:cut w z <;> simp_all
    rw [no];simp only [Bool.false_eq_true,ite_false,add_zero]
    constructor
    · rw [jp] at edge;exact flip edge
    · change (marked.turn/100000:ℝ)*B18.K9.Shell.Ears.NinePath.Ring.turn D x y-B18.K9.Shell.Ears.NinePath.Retained.wedge D x y=_
      rw [xx.1,xx.2,edges,←angle];rfl

end
end DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRole
