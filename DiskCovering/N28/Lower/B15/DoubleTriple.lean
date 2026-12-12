module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B15.OwnerClusters
public import DiskCovering.N28.Lower.B15.BoundaryBand
public import DiskCovering.N28.Lower.B15.AnnularFans
public import DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing
meta import DiskCovering.N28.Lower.B15.OwnerClusters
meta import DiskCovering.N28.Lower.B15.BoundaryBand
meta import DiskCovering.N28.Lower.B15.AnnularFans
meta import DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing

@[expose] public section

namespace DiskCovering.N28.Lower.B15.DoubleTriple
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross sqNorm)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt cycle)
open Classification.AnnularReading DiskCovering.N28.Lower.B15.BoundaryBand Classification.ActualCentral B16.Classification.ActualCentral
open B16.LowDegree.ElevenShell.StarExclusion (triangleCap sharp_le_triangleCap)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Radial.BoundaryFaceOrientation
open DiskCovering.N28.Lower.Energy.Area.BandWords Geometry.Basic.OrthogonalPhase
open scoped BigOperators

def ix (i : Fin 6) : Fin 15 := ⟨i.val,by omega⟩
def half (i : Fin 6) : Fin 2 := ⟨i.val/3,by omega⟩
def mark (i : Fin 15) := siteAt i.val
def own (i : Fin 15) := siteAt (15+i.val)
def receive (j : Fin 2) := siteAt (30+j.val)
def face (i : Fin 6) := siteAt (32+i.val)
def tipSite (i : Fin 6) := receive (half i)
def negative (i : Fin 6) : List Arc :=
  [⟨own (ix i),own (finRotate 15 (ix i)),-1⟩,⟨own (finRotate 15 (ix i)),tipSite i,-1⟩,
    ⟨tipSite i,own (ix i),-1⟩]
def residual := cycle 15 15++(List.ofFn negative).flatten

def rod (a b : Site) : Prop :=
  (∃ i : Fin 15,a=mark i ∧ (b=own i ∨ b=own (finRotate 15 i))) ∨
  ∃ i : Fin 6,a=face i ∧ (b=own (ix i) ∨ b=own (finRotate 15 (ix i)) ∨ b=tipSite i)
instance (a b : Site) : Decidable (rod a b) := by unfold rod; infer_instance

def check : Charge → Bool
  | .rod a b _ l => decide (l=1 ∧ rod a b)
  | .diagonal a _ => decide (∃ i : Fin 15,a=mark i)
  | .lowerArea p _ _ => decide (p=cycle 0 15)
  | .upperArea p _ c => decide ((p=cycle 15 15 ∧ c=39*triangleCap) ∨
      (p=residual ∧ c=33*triangleCap))
  | _ => false

private theorem listed : ascii "two_triples"∈DiskCovering.N28.Lower.B15.AnnularFans.keyGroups.flatten := by native_decide
private theorem checks : DiskCovering.N28.Lower.B15.AnnularFans.blocks.all (fun b => b.2.rows.all (fun r =>
    !(r.key==ascii "two_triples") || r.charges.all check))=true := by native_decide

open scoped Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
variable (O : Reading 15 C.count false) (X : Fin 2 → Fin 28)

def point (s : Site) : Point :=
  if h : s.val<15 then C.switch (O.map ⟨s.val,h⟩)
  else if s.val<30 then d (C.owner (O.map (Fin.ofNat 15 (s.val-15))))
  else if s.val<32 then d (X (Fin.ofNat 2 (s.val-30)))
  else (ordinary A (O.map (ix (Fin.ofNat 6 (s.val-32))))).witness

private theorem anchor (i : Fin 15) : point A O X (mark i)=C.switch (O.map i) := by
  have h := i.isLt
  simp [point,mark,siteAt,Fin.ofNat,Nat.mod_eq_of_lt (show i.val<86 by omega),h]

private theorem center (i : Fin 15) : point A O X (own i)=d (C.owner (O.map i)) := by
  have h := i.isLt
  simp [point,own,siteAt,Fin.ofNat,Nat.mod_eq_of_lt (show 15+i.val<86 by omega),
    show ¬15+i.val<15 by omega,show 15+i.val<30 by omega,Nat.mod_eq_of_lt h]

private theorem hub (j : Fin 2) : point A O X (receive j)=d (X j) := by
  have h := j.isLt
  simp [point,receive,siteAt,Fin.ofNat,Nat.mod_eq_of_lt (show 30+j.val<86 by omega),
    show ¬30+j.val<15 by omega,show ¬30+j.val<30 by omega,show 30+j.val<32 by omega,Nat.mod_eq_of_lt h]

private theorem witness (i : Fin 6) : point A O X (face i)=(ordinary A (O.map (ix i))).witness := by
  have h := i.isLt
  simp [point,face,siteAt,Fin.ofNat,Nat.mod_eq_of_lt (show 32+i.val<86 by omega),
    show ¬32+i.val<15 by omega,show ¬32+i.val<30 by omega,show ¬32+i.val<32 by omega,Nat.mod_eq_of_lt h]

private theorem next_at (i : Fin 15) : O.map (finRotate 15 i)=C.next (O.map i) := by
  rw [(boundary_next_eq_finRotate C)]
  exact O.step i

private theorem legs (hn : NormalizedCover d upperRadius)
    (tips : ∀ j,tip A (O.map (ix j))=X (half j)) {a b : Site} (h : rod a b) :
    sqDist (point A O X a) (point A O X b)≤upperRadius^2 := by
  rcases h with ⟨i,rfl,h|h⟩|⟨i,rfl,h|h|h⟩
  · subst b; rw [anchor,center]; exact cell_distance_le hn.covering (C.switch_cells _).1
  · subst b; rw [anchor,center,next_at]; exact cell_distance_le hn.covering (C.switch_cells _).2
  · subst b; rw [witness,center]
    exact cell_distance_le hn.covering ((ordinary A _).witness_mem hn.no_three_collinear _ (by rw [vertices A]; simp))
  · subst b; rw [witness,center,next_at]; exact cell_distance_le hn.covering
      ((ordinary A _).witness_mem hn.no_three_collinear _ (by rw [vertices A]; simp))
  · subst b; unfold tipSite; rw [witness,hub,←tips]
    exact cell_distance_le hn.covering ((ordinary A _).witness_mem hn.no_three_collinear _ (by rw [vertices A]; simp))

def polygon (C : BoundaryCycle d) := (∑ j,cross (d (C.owner j)) (d (C.owner (C.next j))))/2

private theorem full_area : DiskCovering.N28.Lower.Energy.Area.Network.area (cycle 15 15) (point A O X)=polygon C := by
  unfold DiskCovering.N28.Lower.Energy.Area.Network.area cycle polygon
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,Int.cast_one,one_mul]
  congr 1
  rw [←O.map.sum_comp (fun j => cross (d (C.owner j)) (d (C.owner (C.next j))))]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i]
  change cross (point A O X (own i)) (point A O X (own (finRotate 15 i)))=_
  rw [center,center,next_at]

private theorem negative_area (tips : ∀ j,tip A (O.map (ix j))=X (half j)) (j : Fin 6) :
    DiskCovering.N28.Lower.Energy.Area.Network.area (negative j) (point A O X)= -Geometry.UnitDiskVoronoi.VoronoiStarArea.area (ordinary A (O.map (ix j))) := by
  unfold negative DiskCovering.N28.Lower.Energy.Area.Network.area
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Int.cast_neg,Int.cast_one,
    neg_one_mul,center,next_at,tipSite,hub,←tips]
  rw [←area_face A]
  unfold shoelace
  ring

private theorem area_append (x y : List Arc) (z : Site → Point) :
    DiskCovering.N28.Lower.Energy.Area.Network.area (x++y) z = DiskCovering.N28.Lower.Energy.Area.Network.area x z + DiskCovering.N28.Lower.Energy.Area.Network.area y z := by
  simp [DiskCovering.N28.Lower.Energy.Area.Network.area,add_div]

private theorem flatten_area (l : List (List Arc)) (z : Site→Point) :
    DiskCovering.N28.Lower.Energy.Area.Network.area l.flatten z=(l.map (fun p => DiskCovering.N28.Lower.Energy.Area.Network.area p z)).sum := by
  induction l with
  | nil => simp [DiskCovering.N28.Lower.Energy.Area.Network.area]
  | cons a l ih =>
    rw [List.flatten_cons,area_append,ih,List.map_cons,List.sum_cons]

private theorem rest_area (tips : ∀ j,tip A (O.map (ix j))=X (half j)) :
    DiskCovering.N28.Lower.Energy.Area.Network.area residual (point A O X)=polygon C-∑ j,Geometry.UnitDiskVoronoi.VoronoiStarArea.area (ordinary A (O.map (ix j))) := by
  rw [residual,area_append,full_area,flatten_area,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,negative_area A O X tips,Finset.sum_neg_distrib,sub_eq_add_neg]

private theorem budget (hn : NormalizedCover d upperRadius) (h15 : C.count=15) (ho : IsEmpty (OwnerFace d)) :
    polygon C≤39*(triangleCap:ℝ)*upperRadius^2 ∧
    polygon C-(∑ j,Geometry.UnitDiskVoronoi.VoronoiStarArea.area (ordinary A (O.map (ix j))))≤33*(triangleCap:ℝ)*upperRadius^2 := by
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have cnt := face_count C hn hh
  have nc : Fintype.card (VoronoiFace d)=39 := by rw [Fintype.card_coe]; omega
  have all : polygon C=∑ f : VoronoiFace d,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f := by
    unfold polygon; rw [Classification.FaceBudget.owner_eq_faces C hn hh,Finset.sum_div]; rfl
  have cone (f : VoronoiFace d) : Geometry.UnitDiskVoronoi.VoronoiStarArea.area f≤(triangleCap:ℝ)*upperRadius^2 := by
    have a := Classification.FaceBudget.face_bound hn f
    have t := mul_le_mul_of_nonneg_right sharp_le_triangleCap (sq_nonneg upperRadius)
    unfold Geometry.UnitDiskVoronoi.VoronoiStarArea.area; linarith only [a,t]
  let F (i : Fin 6) := ordinary A (O.map (ix i))
  let S := Finset.univ.image F
  have inj : Function.Injective F := (ordinary_inj A ho).comp (O.map.injective.comp
    (fun _ _ h => Fin.ext (congrArg (fun i : Fin 15 => i.val) h)))
  have six : S.card=6 := by rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  have nrest : Sᶜ.card=33 := by have := Finset.card_compl_add_card S; omega
  have partition := Finset.sum_add_sum_compl S Geometry.UnitDiskVoronoi.VoronoiStarArea.area
  have hh' : (∑ j,Geometry.UnitDiskVoronoi.VoronoiStarArea.area (F j))=∑ f∈S,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f :=
    (Finset.sum_image inj.injOn).symm
  have cap := Finset.sum_le_sum (s:=Sᶜ) (fun f _ => cone f)
  rw [Finset.sum_const,nrest,nsmul_eq_mul] at cap
  rw [all]
  constructor
  · have h := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => cone f)
    rw [Finset.sum_const, Finset.card_univ, nc, nsmul_eq_mul] at h
    simpa only [Nat.cast_ofNat, mul_assoc] using h
  · change (∑ f,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)-(∑ j,Geometry.UnitDiskVoronoi.VoronoiStarArea.area (F j))≤_
    rw [hh']
    change (∑ i ∈ Sᶜ, Geometry.UnitDiskVoronoi.VoronoiStarArea.area i) ≤
      33 * ((triangleCap : ℝ) * upperRadius ^ 2) at cap
    calc
      _ = ∑ i ∈ Sᶜ, Geometry.UnitDiskVoronoi.VoronoiStarArea.area i := by linarith only [partition]
      _ ≤ _ := cap.trans_eq (by ring)

/-- The two separate three-edge receivers share the same owner at index 3.
Their six actual ordinary faces realize the original archived parent row. -/
theorem excluded (hn : NormalizedCover d upperRadius) (h15 : C.count=15) (ho : IsEmpty (OwnerFace d))
    (tips : ∀ j,tip A (O.map (ix j))=X (half j)) : False := by
  obtain ⟨b,hb,r,hr,key,no⟩ := DiskCovering.N28.Lower.B15.AnnularFans.at_key _ listed
  have good := List.all_eq_true.mp (List.all_eq_true.mp checks b hb) r hr
  simp only [key,beq_self_eq_true,Bool.not_true,Bool.false_or] at good
  obtain ⟨total,cut⟩ := budget A O hn h15 ho
  apply no (point A O X)
  intro q hq
  have ok := List.all_eq_true.mp good q hq
  cases q with
  | rod a b w l =>
    obtain ⟨rfl,h⟩ := of_decide_eq_true (p:=l=1 ∧ rod a b) ok
    simpa only [DiskCovering.N28.Lower.Energy.Area.Network.Charge.Physical, DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized, U, DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal, upperRadius, Rat.cast_one, one_mul] using legs A O X hn tips h
  | diagonal a w =>
    obtain ⟨i,rfl⟩ := of_decide_eq_true (p:=∃ i : Fin 15,a=mark i) ok
    change sqNorm _=1; rw [anchor]; exact C.switch_unit _
  | upperArea arcs w c =>
    rcases of_decide_eq_true (p:=(arcs=cycle 15 15 ∧ c=39*triangleCap) ∨
      (arcs=residual ∧ c=33*triangleCap)) ok with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤_; rw [full_area]; push_cast; simpa only [mul_assoc, U, DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal, upperRadius, triangleCap, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using total
    · change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤_; rw [rest_area A O X tips]; push_cast; simpa only [mul_assoc, U, DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal, upperRadius, triangleCap, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using cut
  | lowerArea arcs w c =>
    obtain rfl := of_decide_eq_true (p:=arcs=cycle 0 15) ok
    obtain ⟨g,dom,sum,eq⟩ := B16.LowDegree.UnmarkedRing.Layout.anchor_winding O (point A O X) (anchor A O X) hn
    exact ⟨g,dom,sum,fun i => (eq i).1⟩
  | _ => simp [check] at ok

end
end DiskCovering.N28.Lower.B15.DoubleTriple
