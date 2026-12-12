module

public import DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes
public import DiskCovering.N30.Lower.B17.FullStars.FullStarOwners
meta import DiskCovering.N30.Lower.B17.FullStars.FullStarRates

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedFace
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_vsub_swap vsub)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.B17.FullStars.FullStarRates DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger DiskCovering.N30.Lower.B17.FullStars.FullStarModel DiskCovering.N30.Lower.B17.FullStars.FullStarOwners DeepGeometry.Flux.DeepFlux Whole.Eleven.ElevenWord Whole.Eleven.ElevenCatalog
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.ShortCaps Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open B16.StarFaceGeometry B18.K9.Shell.Ears.TwoEars.Fan B18.TwoEars.Fan B18.K9.Shell.Ears.NinePath.Ring
open Chords.FullStarChordSlabs (markedRow)
open scoped Classical

noncomputable def alpha (flag:Bool):ℝ:=if flag then marked.mark/100000 else 0
noncomputable def leg (flag:Bool):ℝ:=if flag then 0 else marked.interface/100000

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (p:Placement)
local notation "D" => M.diagram
local notation "v" => coord M P hk two p

/-- The two owner angles and the two shell legs belong to this mixed original triangle.
Only an unmarked endpoint can carry an interface leg in the shared area ledger. -/
def extra (s x y:Fin M.diagram.m) (f:M.diagram.Face) (l r:Bool):ℝ:=
  alpha l*angleAt x f+alpha r*angleAt y f+leg r*B18.TwoEars.Fan.Zero.sideSq D s y+leg l*B18.TwoEars.Fan.Zero.sideSq D x s

theorem enclosed (w:Code) (i:Fin 13) (f:M.diagram.Face) (one:f∈layer D (Q D) 1) (hit:v (lift i)∈f.val)
    (x y:Fin M.diagram.B) (hx:O D x∈f.val) (hy:O D y∈f.val) (xy:O D x≠O D y) (l r:Bool) {L U:ℚ}
    (lo:(L:ℝ)≤(length (vsub (M.diagram.center (O D y)) (M.diagram.center (O D x)))/(2*upperRadius))^2)
    (hi:(length (vsub (M.diagram.center (O D y)) (M.diagram.center (O D x)))/(2*upperRadius))^2≤(U:ℝ)):
    bill M P hk two p marked w f+extra M (v (lift i)) (O D x) (O D y) f l r≤
      (Chords.FullStarChordUpper.fare (markedRow (key p.model w i) l r) L U:ℝ):=by
  let K:=key p.model w i
  let row:=markedRow K l r
  let s:=v (lift i)
  let d:=length (vsub (M.diagram.center (O D y)) (M.diagram.center (O D x)))/(2*upperRadius)
  have sb:s∈Q D:=by
    dsimp only [s];rw [DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger.name];exact Whole.Eleven.ElevenGraph.owned M P hk two _
  have ne (j:Fin M.diagram.B):s≠O D j:=fun h=>out D j (h ▸ sb)
  have q:(∀k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key,DiskCovering.N30.Lower.B17.FullStars.FullStarRates.U marked k≤100000):=by decide +kernel
  have nn:0≤(row.w/100000:ℝ):=by
    have bound:((DiskCovering.N30.Lower.B17.FullStars.FullStarRates.U marked K:ℕ):ℝ)≤100000:=by exact_mod_cast q K
    dsimp only [row,markedRow];push_cast;linarith only [bound]
  have nl:0≤(row.l/100000:ℝ):=by cases r <;> norm_num [row,markedRow,marked]
  have nr:0≤(row.r/100000:ℝ):=by cases l <;> norm_num [row,markedRow,marked]
  obtain ⟨t,T,pay⟩:=Chords.FullStarChordFace.physical D (M.diagram.rho_lt.trans radius_lt_upperRadius) f hit hx hy
    (ne x) (ne y) xy (row.w/100000:ℝ) (row.a/100000:ℝ) (row.b/100000:ℝ) (row.c/100000:ℝ)
    (row.k/100000:ℝ) (row.l/100000:ℝ) (row.r/100000:ℝ) nn nl nr
  have cap:=B18.TwoEars.Fan.Zero.circle_data D (M.diagram.rho_lt.trans radius_lt_upperRadius) f hit hx hy (ne x) (ne y) xy
  obtain ⟨z,z0,z1,_,_,sq,_,_⟩:=cap
  have sqd:B18.TwoEars.Fan.Zero.sideSq D (O D y) (O D x)=4*d^2:=by dsimp [B18.TwoEars.Fan.Zero.sideSq,d];ring
  have dd:0≤d:=div_nonneg (Real.sqrt_nonneg _) (by norm_num [upperRadius,upperRadiusQ])
  have ds:d≤1:=by
    have sn:=Real.sin_le_one (angleAt s f)
    have low:=Real.neg_one_le_sin (angleAt s f)
    have sr:(Real.sin (angleAt s f))^2≤1:=by nlinarith only [mul_nonneg (sub_nonneg.mpr sn) (show 0≤1+Real.sin (angleAt s f) by linarith only [low])]
    have zsq:=mul_nonneg (sub_nonneg.mpr z1) (add_nonneg z0 zero_le_one)
    have prod:=mul_le_mul_of_nonneg_left sr (sq_nonneg z)
    nlinarith only [sq,sqd,dd,zsq,prod]
  have last:=Chords.FullStarChordUpper.bounds row ⟨dd,ds⟩ T lo hi
  have billEq:=DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.face_formula M P hk two p marked w i f one hit
  rw [chord_of_pair D (Finset.mem_filter.mp one).2 xy hx hy (out D _) (out D _) upperRadius] at billEq
  apply le_trans _ last
  change _≤max (Chords.FullStarChordEnvelope.phi row t (Real.arcsin d)) (Chords.FullStarChordEnvelope.phi row t (Real.pi-Real.arcsin d))
  convert pay using 1
  · rw [billEq]
    cases l <;> cases r <;> simp only [extra,alpha,leg,row,markedRow,DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch.parameters,
      Bool.false_eq_true,ite_false,ite_true,sqd,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat,Rat.cast_natCast,
      Rat.cast_sub,Rat.cast_add,Rat.cast_one,Int.cast_sub,Int.cast_add,Int.cast_ofNat,Int.cast_natCast]
      <;> ring
  · rfl

def mirrorMode : DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.Kind→DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.Kind
  | .ordinary=>.ordinary | .nearLeft=>.nearRight | .nearRight=>.nearLeft | .cut=>.cut

theorem reverse_extra (s:Fin M.diagram.m) (x y:Fin M.diagram.B) (f:M.diagram.Face) (l r:Bool):
    extra M s (O D y) (O D x) f r l=extra M s (O D x) (O D y) f l r:=by
  have sym (a b:Fin M.diagram.m):B18.TwoEars.Fan.Zero.sideSq D a b=B18.TwoEars.Fan.Zero.sideSq D b a:=
    congrArg (fun t:ℝ=>(t/upperRadius)^2) (length_vsub_swap _ _)
  unfold extra
  rw [sym s (O D x),sym (O D y) s]
  ring

theorem original (w:Code) (i:Fin 13) (f:M.diagram.Face) (one:f∈layer D (Q D) 1) (hit:v (lift i)∈f.val)
    (x y:Fin M.diagram.B) (hx:O D x∈f.val) (hy:O D y∈f.val) (xy:O D x≠O D y) (l r:Bool)
    (mode:DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.Kind) {g A:ℝ} (cost:ℚ)
    (geom:Edge (DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.isCut mode) g (eta D x y) (eta D y x) A (square D x y)
      (outerRadius D x) (outerRadius D y))
    (yes:DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.check (if !l && r then mirrorMode mode else mode) (key p.model w i)
      (l || r) (l && r) cost=true):
    (marked.turn/100000:ℝ)*g-A-alpha l*eta D x y-alpha r*eta D y x+bill M P hk two p marked w f+
      extra M (v (lift i)) (O D x) (O D y) f l r+DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.tip mode (outerRadius D x) (outerRadius D y)
      ≤(cost:ℝ):=by
  let d:=fun (u v':Fin M.diagram.B)=>length (vsub (M.diagram.center (O D v')) (M.diagram.center (O D u)))/(2*upperRadius)
  have sq (u v':Fin M.diagram.B):square D u v'=(d u v')^2:=by dsimp [B18.K9.Shell.Ears.NinePath.Ring.square,B18.TwoEars.Fan.Zero.sideSq,d];ring
  have flip:d y x=d x y:=congrArg (fun t:ℝ=>t/(2*upperRadius)) (length_vsub_swap _ _)
  have sym:DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.isCut (mirrorMode mode)=DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.isCut mode:=by cases mode <;> rfl
  have vtip:DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.tip (mirrorMode mode) (outerRadius D y) (outerRadius D x)=
    DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.tip mode (outerRadius D x) (outerRadius D y):=by
    cases mode <;> simp only [mirrorMode,DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.tip,add_comm]
  rw [sq] at geom
  have left (a b:Bool) (ok:DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.check mode (key p.model w i) a b cost=true):=
    DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.physical mode _ a b cost ok geom
      (fun L U=>enclosed M P hk two p w i f one hit x y hx hy xy a b L U)
  have rev:Edge (DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.isCut (mirrorMode mode)) g (eta D y x) (eta D x y) A ((d y x)^2)
        (outerRadius D y) (outerRadius D x):=by rw [sym,flip];exact geom.mirror
  have right (a b:Bool) (ok:DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.check (mirrorMode mode) (key p.model w i) a b cost=true):=
    DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.physical (mirrorMode mode) _ a b cost ok rev
      (fun L U=>enclosed M P hk two p w i f one hit y x hy hx xy.symm a b L U)
  cases l <;> cases r
  · have h:=left false false yes
    simpa [alpha,DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.signed,add_assoc] using h
  · have h:=right true false yes
    rw [reverse_extra,vtip] at h
    simp only [alpha,DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.signed,Bool.false_eq_true,ite_false,ite_true,Rat.cast_div,
      Rat.cast_intCast,Rat.cast_ofNat,Rat.cast_zero,zero_mul,sub_zero] at h ⊢
    linarith only [h]
  · have h:=left true false yes
    simpa [alpha,DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.signed,add_assoc] using h
  · have h:=left true true yes
    simpa [alpha,DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedBoxes.signed,add_assoc] using h

end
end DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedFace
