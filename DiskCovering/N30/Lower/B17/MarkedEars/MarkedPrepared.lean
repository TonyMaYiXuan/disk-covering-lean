module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedFinite

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedPrepared
open DiskCovering.Geometry.Basic (length)
open Rings.RingMesh Whole.Eleven.ElevenGraph Caps.MarkedCapMarket
open scoped BigOperators

/-- The original inner degrees, forbidden zero shells and real cap chords are common to
every receiver word on this central disk. -/
structure Center where
  interior : Vector Nat 11
  deep : Vector Nat 2
  zeros : List Rim
  cuts : List (Rim × Bool)

def center (m : Fin 664) : Center :=
  let g:=Whole.Eleven.ElevenCatalog.base (Unmarked.Eleven.ZeroElevenBase.native m)
  ⟨Vector.ofFn (fun j=>g.inner (.inl j)),Vector.ofFn (fun j=>g.inner (.inr j)),
    (DiskCovering.N30.Lower.B17.MarkedEars.MarkedIncidence.zeroIndex.get m).get,Unmarked.Model.ZeroCutWords.chords (Unmarked.ZeroTaxAtlas.eleven m)⟩

def degree (c:Center) (v:Whole.Eleven.ElevenWord.Code) : Vertex→Nat
  | .inl j=>c.interior.get j+Whole.Eleven.ElevenWord.widthAt v j+1
  | .inr j=>c.deep.get j

theorem degree_eq (m:Fin 664) (v:Whole.Eleven.ElevenWord.Code) (j:Vertex):
    degree (center m) v j=Whole.Eleven.ElevenWord.degree (Unmarked.Eleven.ZeroElevenBase.native m) v j:=by
  cases j <;> (simp only [degree,center,Whole.Eleven.ElevenWord.degree,Vector.get,Vector.ofFn,Array.getElem_ofFn];rfl)

def cheap (c:Center) (v:Whole.Eleven.ElevenWord.Code):Bool:=
  !(c.zeros.any (fun j=>decide (Whole.Eleven.ElevenWord.advance v j=0))) &&
  (match v.ear with
  | none=>false
  | some (e,_)=>c.cuts.all (fun (s,b)=>DiskCovering.N30.Lower.B17.MarkedEars.MarkedLocalRules.agrees v e s b)) &&
  (List.finRange 13).all (fun i=>let n:=degree c v (Unmarked.ZeroTaxOriginal.decode i); decide (4≤n ∧ n≤10)) &&
  decide (Curvature.CurvatureMass.energy (fun i=>⟨min 9 (degree c v (Unmarked.ZeroTaxOriginal.decode i)-4),by omega⟩)≤21)

theorem cheap_of_feasible (m:Fin 664) (d:Motion 11) (w:Code 11)
    (ok:DiskCovering.N30.Lower.B17.MarkedEars.MarkedFinite.feasible m d w=true):cheap (center m) (DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterWord.read d w)=true:=by
  let v:=DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterWord.read d w
  have inc:DiskCovering.N30.Lower.B17.MarkedEars.MarkedIncidence.feasible m v=true:=by
    simp only [DiskCovering.N30.Lower.B17.MarkedEars.MarkedFinite.feasible,Bool.and_eq_true_iff] at ok
    exact ok.1.1.1.1
  have localRules:DiskCovering.N30.Lower.B17.MarkedEars.MarkedLocalRules.mandatory m v=true:=by
    simp only [DiskCovering.N30.Lower.B17.MarkedEars.MarkedFinite.feasible,Bool.and_eq_true_iff] at ok
    exact ok.1.1.1.2
  have stars:DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterStars.admits (Unmarked.Eleven.ZeroElevenBase.native m) d w=true:=by
    simp only [DiskCovering.N30.Lower.B17.MarkedEars.MarkedFinite.feasible,Bool.and_eq_true_iff] at ok
    exact ok.1.1.2
  simp only [DiskCovering.N30.Lower.B17.MarkedEars.MarkedIncidence.feasible,Bool.and_eq_true_iff] at inc
  have adm:=of_decide_eq_true inc.1.1.1.1
  have lo:∀j,4≤Whole.Eleven.ElevenWord.degree (Unmarked.Eleven.ZeroElevenBase.native m) v j:=adm.1
  have hi:=List.all_eq_true.mp inc.1.1.1.2
  have range:(List.finRange 13).all (fun i=>let n:=degree (center m) v (Unmarked.ZeroTaxOriginal.decode i);decide (4≤n ∧ n≤10))=true:=by
    apply List.all_eq_true.mpr
    intro j hj
    simp only [degree_eq,decide_eq_true_eq]
    exact ⟨lo _,of_decide_eq_true (hi j hj)⟩
  have curve:decide (Curvature.CurvatureMass.energy (FullStars.FullStarModel.key (Unmarked.Eleven.ZeroElevenBase.native m) v)≤21)=true:=by
    simp only [DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterStars.admits,Bool.and_eq_true_iff] at stars
    exact stars.2
  have hfun : (fun i=>(⟨min 9 (degree (center m) v (Unmarked.ZeroTaxOriginal.decode i)-4),by omega⟩ : FullStars.FullStarPolygon.Key))=
      FullStars.FullStarModel.key (Unmarked.Eleven.ZeroElevenBase.native m) v:=by
    funext i
    simp only [degree_eq,FullStars.FullStarModel.key]
  have curve':decide (Curvature.CurvatureMass.energy (fun i=>⟨min 9 (degree (center m) v (Unmarked.ZeroTaxOriginal.decode i)-4),by omega⟩)≤21)=true:=by
    rw [hfun];exact curve
  have zeros : (!(center m).zeros.any (fun j =>
      decide (Whole.Eleven.ElevenWord.advance v j = 0))) = true := by
    simpa only [center] using inc.1.2
  change cheap (center m) v = true
  simp only [cheap, Bool.and_eq_true_iff]
  exact ⟨⟨⟨zeros, localRules⟩, range⟩, curve'⟩

structure Frame where
  motion : Motion 11
  faces : List Leaves.K9.LeafNineTariff.Triangle

def frame (fs:Unmarked.ZeroTaxAtlas.Cells) (d:Motion 11) : Frame:=⟨d,DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterAngles.triangles fs d⟩

def angles (fs:List Leaves.K9.LeafNineTariff.Triangle) (w:Code 11):Bool:=
  let b:=Bare.MarkedBareBox.blank (spelling w)
  let shape:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph.shape 11 b fs
  if DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.genuine (k:=11) b ∧ shape.faces.length≤41 then Unmarked.ZeroAngles.possible shape.edges else true

def survives (m:Fin 664) (c:Center) (fs:Unmarked.ZeroTaxAtlas.Cells) (F:Frame) (w:Code 11):Bool:=
  let d:=F.motion
  let v:=DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterWord.read d w
  cheap c v &&
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedIncidence.feasible m v && DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterStars.admits (Unmarked.Eleven.ZeroElevenBase.native m) d w &&
    !DiskCovering.N30.Lower.B17.MarkedEars.MarkedFinite.areaPaid fs d w && angles F.faces w &&
    !DiskCovering.N30.Lower.B17.MarkedEars.MarkedSource.paid w (F.faces.map Eleven.MarkedElevenTail.narrow)

theorem original_survives (m:Fin 664) (d:Motion 11) (w:Code 11)
    (h:DiskCovering.N30.Lower.B17.MarkedEars.MarkedFinite.openAt m d w=true):
    survives m (center m) (Unmarked.ZeroTaxAtlas.eleven m) (frame (Unmarked.ZeroTaxAtlas.eleven m) d) w=true:=by
  have ab:=Bool.and_eq_true_iff.mp h
  have ch:=cheap_of_feasible m d w ab.1
  have fs:=ab.1
  simp only [DiskCovering.N30.Lower.B17.MarkedEars.MarkedFinite.feasible,Bool.and_eq_true_iff] at fs
  have h5 : angles (frame (Unmarked.ZeroTaxAtlas.eleven m) d).faces w=DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterAngles.possible (Unmarked.ZeroTaxAtlas.eleven m) d w:=by
    unfold angles frame DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterAngles.possible DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterAngles.triangles;rfl
  have h6 : (frame (Unmarked.ZeroTaxAtlas.eleven m) d).faces.map Eleven.MarkedElevenTail.narrow=
      Eleven.MarkedElevenTail.oriented (Unmarked.ZeroTaxAtlas.eleven m) d:=by
    unfold frame Eleven.MarkedElevenTail.oriented DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterAngles.triangles;rfl
  dsimp only [survives]
  rw [h5,h6]
  simp only [frame,ch,fs.1.1.1.1,fs.1.1.2,fs.1.2,fs.2,ab.2]
  rfl

def closed (m:Fin 664) (ws:List (List Nat)):Bool:=
  DeepGeometry.Flux.DeepFlux.coverage DeepGeometry.Flux.DeepFlux.profiles (Unmarked.Eleven.ZeroElevenBase.native m) true ||
    let c:=center m
    let fs:=Unmarked.ZeroTaxAtlas.eleven m
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedFinite.directions.all (fun d=>
      let F:=frame fs d
      ws.all (fun letters=>!survives m c fs F (digits letters)))

theorem covers (m:Fin 664) (ws:List (List Nat)) (yes:closed m ws=true):
    DiskCovering.N30.Lower.B17.MarkedEars.MarkedFinite.closedAt m ws=true:=by
  unfold closed at yes
  unfold DiskCovering.N30.Lower.B17.MarkedEars.MarkedFinite.closedAt
  rcases Bool.or_eq_true_iff.mp yes with deep|rest
  · exact Bool.or_eq_true_iff.mpr (Or.inl deep)
  · apply Bool.or_eq_true_iff.mpr
    apply Or.inr
    apply List.all_eq_true.mpr
    intro letters mem
    apply List.all_eq_true.mpr
    intro d hd
    have clear:=List.all_eq_true.mp (List.all_eq_true.mp rest d hd) letters mem
    cases h:DiskCovering.N30.Lower.B17.MarkedEars.MarkedFinite.openAt m d (digits letters) with
    | false=>rfl
    | true=>simp only [original_survives m d (digits letters) h,Bool.not_true] at clear;cases clear

end DiskCovering.N30.Lower.B17.MarkedEars.MarkedPrepared
