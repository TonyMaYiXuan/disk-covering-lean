module

public import DiskCovering.N29.Lower.B16.NetFloorData
public import DiskCovering.N29.Lower.B16.ShiftOuterArea
public import DiskCovering.N29.Lower.B17.K11.Actual

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenNet
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PairLabels PhysicalDiagram Rim cycleNext positiveOwners switchPoint tripleArea)
open Geometry.Basic (cross length vsmul vsub)
open Geometry.Rod (orient)
open B17.K10.Classification.SeventeenTen.DeepRim DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.Classification.OriginalArea Geometry.Basic.VectorAngle DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot (q)
open scoped BigOperators Classical
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n}

private theorem crossScale (a b : Point) : cross (vsmul (q:ℝ) a) (vsmul (q:ℝ) b)=(q:ℝ)^2*cross a b := by
  dsimp [cross,vsmul];ring

/-- The paper's half-chord bound, on the actual oriented SOO at this
handover and its own third vertex, before any rotation of the source. -/
theorem local_price (A : Full D Q v o) (Y : Measured A) (M : CappedMinimum 29 n r d)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=16) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) (i : Index d) :
    let a := D.owner i
    let b := D.owner (cycleNext i)
    (rate:ℝ)*angle (p d a) (p d b)-
      (q:ℝ)^2*(cross (d a) (d b)/2-Geometry.Rod.orient (d a) (d b) (d (A.third i))/2)≤fee := by
  let a:=D.owner i
  let b:=D.owner (cycleNext i)
  let k:=A.third i
  let f : Finset (Fin n) := {k,a,b}
  have hf : f∈D.labels.1 := A.rimFaces i
  have ab : a≠b := D.listed.1.ne (DiskCovering.N29.Lower.Classification.AnnularPrice.next_ne (by omega) i)
  have card : f.card=3 := (D.incidences.faces f hf).1
  have ka : k≠a := by intro h;simp [f,h,ab] at card
  have kb : k≠b := by intro h;simp [f,h,ab,ab.symm] at card
  have rim : (a,b)∈D.labels.2 := D.listed.2.2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have turn := DiskCovering.N29.Lower.Classification.B17Unit22.FanAdvance.actual_cross M D.arcs ab
  have cr : 0≤cross (p d a) (p d b) := by simp only [p,crossScale];exact mul_nonneg (sq_nonneg _) turn.le
  have rej : (q:ℝ)*r≤1 := (mul_le_mul_of_nonneg_left hu (by norm_num [q])).trans (by norm_num [q,Root.cap])
  have radi (j : Index d) : (q:ℝ)-1≤length (p d (D.owner j)) := by
    have o : D.owner j∈positiveOwners d := D.listed.2.1 ▸ Finset.mem_image_of_mem D.owner (Finset.mem_univ j)
    have h := (DiskCovering.N29.Lower.Classification.EightPrice.owner_domain_at (R:=q) (by norm_num [q]) M rej o).1
    simpa [p,Geometry.Wheel.RelativeLiftAngle.length_smul (show (0:ℝ)≤q by norm_num [q]),DiskCovering.N29.Lower.Classification.EightPrice.radialAt] using h
  obtain ⟨R,_,r0,r1,ang,edge,ar⟩:=DiskCovering.N29.Lower.Classification.AnnularPrice.original_apex D M hu T pos ka kb ab hf
  have half : edgeLength (p d a) (p d b)/2=R*Real.sin (DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f k) := by
    change length (vsub (p d a) (p d b))/2=_
    linarith only [edge]
  obtain ⟨h0,h1,price⟩:=side_area r0 r1 ⟨ang.1.le,ang.2.le⟩ half ar
  have foot (_ : false=false) : ∃ w,length w=(q:ℝ) ∧ sqDist w (p d a)≤1 ∧ sqDist w (p d b)≤1 := by
    let u:=switchPoint D.turns i
    obtain ⟨unit,tie,leg⟩:=Y.anchor i
    refine ⟨vsmul (q:ℝ) u,?_,B17.K11.Classification.SeventeenEleven.Domain.small M hu leg,B17.K11.Classification.SeventeenEleven.Domain.small M hu (tie ▸ leg)⟩
    rw [Geometry.Wheel.RelativeLiftAngle.length_smul (by norm_num [q] : (0:ℝ)≤q)]
    simp [u,length,unit]
  obtain ⟨h,m,x,E,t,c⟩:=coordinates false (p d a) (p d b) (area T d f) ⟨radi i,radi _⟩ foot cr h0 h1 price
  have paid := (chords_sound E (show Exact.Interval.Contains ⟨0,1⟩ h from ⟨by simpa using E.h0,by simpa using E.h1⟩) _ checked).le
  rw [t,c] at paid
  have perms : ({a,b,k}:Finset (Fin n))=f := by ext z;simp [f,or_left_comm,or_comm]
  have raw := DiskCovering.N29.Lower.Classification.OriginalArea.rim_raw T ab ka.symm kb.symm rim (perms.symm ▸ hf)
  rw [perms] at raw
  have scale : area T d f=(q:ℝ)^2*DiskCovering.N29.Lower.Classification.OriginalArea.raw T d f := by
    rw [area,DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left hf,dite_eq_left hf]
    simp only [tripleArea,p,scaled_orient]
    ring
  rw [scale,raw] at paid
  change (rate:ℝ)*angle (p d a) (p d b)-(q:ℝ)^2*(_-_)≤fee
  have cs : cross (p d a) (p d b)=(q:ℝ)^2*cross (d a) (d b) := crossScale _ _
  rw [cs] at paid
  linarith only [paid]

theorem original (A : Full D Q v o) (Y : Measured A) (M : CappedMinimum 29 n r d)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=16) :
    (target:ℝ)*(Root.cap:ℝ)^2≤OwnerAnnulus.Sixteen.Wide.Shift.rawNet A := by
  obtain ⟨T,positive⟩:=D.incidences.recurs.original_orientation M
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun i _ => local_price A Y M hu hb T positive i)
  have total := DiskCovering.N29.Lower.Classification.AnnularPrice.owner_turns D M (by omega)
  let O:=D.owner
  have pArea : (∑ i,cross (d (O i)) (d (O (cycleNext i)))/2)=∑ t∈D.labels.2,cross (d t.1) (d t.2)/2 := by
    rw [←D.listed.2.2,PairLabels,Finset.sum_image (fun _ _ _ _ eq => D.listed.1 (congrArg Prod.fst eq))]
  change (∑ i,((rate:ℝ)*angle (p d (O i)) (p d (O (cycleNext i)))-(q:ℝ)^2*
      (cross (d (O i)) (d (O (cycleNext i)))/2-Geometry.Rod.orient (d (O i)) (d (O (cycleNext i))) (d (A.third i))/2)))≤_ at all
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,hb,nsmul_eq_mul,pArea] at all
  change (rate:ℝ)*(∑ i,angle (p d (D.owner i)) (p d (D.owner (cycleNext i))))-
      (q:ℝ)^2*OwnerAnnulus.Sixteen.Wide.Shift.rawNet A≤16*(fee:ℝ) at all
  norm_num [rate,fee,q,target,Root.cap] at all ⊢
  linarith only [all,total,Real.pi_gt_d6]
end
end DiskCovering.N29.Lower.B16.Classification.SixteenNet
