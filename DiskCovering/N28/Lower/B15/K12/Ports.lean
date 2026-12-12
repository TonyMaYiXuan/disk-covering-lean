module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.Classification.AnnularCensus
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarExclusion
public import DiskCovering.N28.Lower.B15.K12.Areas
meta import DiskCovering.N28.Lower.B15.K12.Areas

@[expose] public section

namespace DiskCovering.N28.Lower.B15.K12.TwelvePorts
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius)
open Geometry.Basic (length sqNorm)
open Geometry.UnitDiskVoronoi (PrivateWitnesses cell_distance_le)
open Classification.AnnularReading
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization DiskCovering.N28.Lower.Classification
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open B16.LowDegree.UnmarkedRing Classification.AnnularReading Classification.OneDeepPatch
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.BandWords
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt cycle)
open DiskCovering.N28.Lower.B15.K12.TwelveWindows Windows.TwelveWindows Geometry.Basic.OrthogonalPhase
open Classification.OrientedPatch (corners)
open scoped BigOperators

def suffix (w : Window) := ":"++toString w.1.val++"_"++toString w.2.val++"_"++toString (tax w)
def scale (w : Window) := 256^(suffix w).toList.length
def key (code : Nat) (w : Window) := code*scale w+ascii (suffix w)
def before (i : Site) : Site := if i.val<42 then i else siteAt (i.val-1)
def selectedAt (w : Window) (j : Fin 2) := if j=0 then tip w else ear w
def rods (g : Fin 12→Nat) (w : Window) (a b : Site) : Prop :=
  (b.val<42 ∧ (a.val<15 ∨ (43≤a.val ∧ a.val<70)) ∧ Classification.AnnularRodRows.rod 15 g (before a) b) ∨
  ∃ j : Fin 2, a.val=70+j.val ∧ (j=0 ∨ w.2.val=2) ∧ ∃ x∈corners (selectedAt w j),b=site x
instance (g : Fin 12→Nat) (w : Window) (a b : Site) : Decidable (rods g w a b) := by unfold rods; infer_instance

def ownerCap (w : Window) : ℚ := 39*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap-max ((tax w:ℚ)/1000) (67/250)
def test (g : Fin 12→Nat) (w : Window) : Charge→Bool
  | .rod a b _ l => decide (l=1 ∧ rods g w a b)
  | .diagonal a _ => decide (a.val<15)
  | .lowerArea p _ _ => decide (p=cycle 0 15)
  | .upperArea p _ c => decide ((p=cycle 15 15 ∧ c=ownerCap w) ∨ ∃ i : Fin 4,p=source w i ∧ c=capacity w i)
  | _ => false
def check (r : DiskCovering.N28.Lower.Energy.Area.Network.Row) := steps.all (fun w=>!decide (offered w) || r.key%scale w != ascii (suffix w) ||
  r.charges.all (test (fun i=>Classification.WordKey.digit 12 (r.key/scale w) i.val) w))

private theorem allChecked : DiskCovering.N28.Lower.B15.Ports12.blocks.all (fun b=>b.2.rows.all check)=true := by
  native_decide

private theorem checked : DiskCovering.N28.Lower.B15.Ports12.blocks.Forall (fun b=>b.2.rows.all check=true) :=
  List.forall_iff_forall_mem.mpr (List.all_eq_true.mp allChecked)

private def keyIndex := Classification.AnnularCensus.lookupIndex id DiskCovering.N28.Lower.B15.Ports12.keyGroups.flatten
attribute [irreducible] keyIndex

private theorem menuHits : ∀ c∈DiskCovering.N28.Lower.B15.WholePorts.residual12,∀ w : Window,offered w →
    Classification.AnnularCensus.present (keys:=DiskCovering.N28.Lower.B15.Ports12.keyGroups.flatten) id keyIndex (key c w)=true := by native_decide
private theorem menus (c : Nat) (hc : c∈DiskCovering.N28.Lower.B15.WholePorts.residual12) (w : Window) (off : offered w) :
    key c w∈DiskCovering.N28.Lower.B15.Ports12.keyGroups.flatten :=
  Classification.AnnularCensus.present_mem (keys:=DiskCovering.N28.Lower.B15.Ports12.keyGroups.flatten) id keyIndex (menuHits c hc w off)
private theorem slots : ∀ w : Window,w∈steps ∧ ascii (suffix w)<scale w := by native_decide

open scoped Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} {rev : Bool}
variable (S : Reading 12 A.rim.size rev) (O : Reading 15 C.count rev) (D : deepSites d={A.root.val})
variable (w : Window)

def hub (t : Triple) : Point := if h : corners t∈(chart S D).patch then
  reflected rev (Classification.OrientedPatch.original S D h).witness else (0,0)
def point (a : Site) : Point :=
  if a.val<42 then Classification.AnnularRodRows.point A S O a
  else if a.val=42 then reflected rev (d A.root.val)
  else if a.val<70 then Classification.AnnularRodRows.point A S O (before a)
  else hub S D (selectedAt w (Fin.ofNat 2 (a.val-70)))

theorem coord (x : Node) : point S O D w (site x)=Classification.OrientedPatch.point S D x := by
  by_cases shx : x.val<12
  · let i : Fin 12:=⟨x.val,shx⟩
    have cut : (site x).val=30+x.val:=by simp [site,siteAt,Fin.ofNat,Nat.mod_eq_of_lt (show 30+x.val<86 by omega)]
    have eq : Classification.OneDeepPatch.shell i=x:=Fin.ext rfl
    have rim:=Classification.AnnularRodRows.rim A S O (by decide) i
    change point S O D w (site x)=reflected rev (d ((chart S D).node x))
    rw [point,ite_eq_left (by rw [cut]; omega),←eq,Classification.OneDeepPatch.onShell S D]
    exact rim
  · have eq : x=12:=Fin.ext (by have:=x.isLt; omega)
    subst x
    change reflected rev (d A.root.val) = reflected rev (d ((chart S D).node 12))
    rfl

theorem legs (hn : NormalizedCover d upperRadius) (H : Faces A S O)
    (tipTrue : corners (tip w)∈(chart S D).patch)
    (earTrue : w.2.val=2 → corners (ear w)∈(chart S D).patch)
    {a b : Site} (ok : rods (fun j=>A.advance (S.map j)) w a b) :
    sqDist (point S O D w a) (point S O D w b)≤upperRadius^2 := by
  rcases ok with ⟨b0,ar,ab⟩|⟨j,asite,jok,x,hx,rfl⟩
  · have ab':=Classification.AnnularRodRows.leg A S O H hn (before a) b ab
    rw [point,point,ite_eq_left b0]
    rcases ar with sm|⟨lo,hi⟩
    · simpa [show a.val<42 by omega,before] using ab'
    · simp only [show ¬a.val<42 by omega,ite_false,show a.val≠42 by omega,hi,ite_true]
      exact ab'
  · have m : corners (selectedAt w j)∈(chart S D).patch:=by
      by_cases p : j=0
      · simpa [selectedAt,p] using tipTrue
      · simpa [selectedAt,p] using earTrue (jok.resolve_left p)
    have jx : Fin.ofNat 2 (a.val-70)=j:=by apply Fin.ext; simp [asite]
    rw [coord,point,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),jx,hub,dite_eq_left m]
    change sqDist (reflected rev _) (reflected rev _)≤_
    rw [reflected_distance]
    let f:=Classification.OrientedPatch.original S D m
    exact cell_distance_le hn.covering (f.witness_mem hn.no_three_collinear _ (Finset.mem_map.mpr ⟨x,hx,rfl⟩))

private theorem owner_area (h15 : C.count=15) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) (h12 : A.rim.size=12) (Q : originalBlock A.root=interiorSites d)
    (afford : tax w≤B16.LowDegree.DeepPayment.amount (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d A.root.val).card) :
    area (cycle 15 15) (point S O D w)≤(ownerCap w:ℝ)*upperRadius^2 := by
  have same : area (cycle 15 15) (point S O D w)=area (cycle 15 15) (Classification.AnnularRodRows.point A S O):=by
    unfold area
    congr 2
  rw [same,Classification.AnnularRodRows.cycle_area A S O _ (Classification.AnnularRodRows.owner A S O (by decide)),area_read O (fun j=>d (C.owner j))]
  simp only [←(boundary_next_eq_finRotate C)]
  unfold ownerCap
  by_cases large : 67/250≤(tax w:ℚ)/1000
  · rw [max_eq_left large]
    have lim : (tax w:ℚ)/1000≤1:=by unfold tax; split <;> norm_num
    have slot : (tax w:ℚ)/1000≤(B16.LowDegree.DeepPayment.amount (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d A.root.val).card:ℚ)/1000:=
      div_le_div_of_nonneg_right (by exact_mod_cast afford) (by norm_num)
    have h:=DiskCovering.N28.Lower.B15.DeepPrice.twelve_budget A (Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩) h15 hu.le hp h12 Q lim slot
    simpa only [B16.LowDegree.DeepPayment.ownerArea, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h.1
  · rw [max_eq_right (le_of_not_ge large)]
    obtain ⟨v,vi,low⟩:=DiskCovering.N28.Lower.B15.StrictFrame.small A h15 hu hn hp
    have h:=B16.StarArea.owner_budget_faces C hn 39 (by omega) vi low
    have cap : 3 * Real.sqrt 3 / 4 * upperRadius^2 ≤
        (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap : ℝ) * upperRadius^2 :=
      mul_le_mul_of_nonneg_right B16.LowDegree.ElevenShell.StarExclusion.sharp_le_triangleCap (sq_nonneg upperRadius)
    dsimp [Geometry.UnitDiskVoronoi.VoronoiStarArea.A] at h
    push_cast
    linarith only [h,cap,sq_nonneg upperRadius]

theorem exclude (h15 : C.count=15) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (Q : originalBlock A.root=interiorSites d) (free : DiskCovering.N28.Lower.B15.OwnerChords.Free C h15) (hp : PrivateWitnesses d σ) :
    A.rim.size≠12 := by
  intro h12
  let D:=uniqueDeep A h15 h12 Q
  obtain ⟨rev,S,wordHit⟩:=(DiskCovering.N28.Lower.B15.StrictFrame.words A h15 hu hn hp).2.2 h12
  obtain ⟨O,H⟩:=actual_faces A S h15 (by decide) Q (DiskCovering.N28.Lower.B15.OwnerChords.no_outer_triangle h15 free)
  let T:=chart S D
  let w:=chooseWindow (mask T.patch)
  let g:=fun j : Fin 12=>A.advance (S.map j)
  have good:=actual A h15 h12 hu hn Q free hp S D
  have facts := good
  obtain ⟨mc,off,taxle,_,tipTrue,_,ears,_,_,_⟩:=facts
  obtain ⟨b,hb,r,hr,id,no⟩:=DiskCovering.N28.Lower.B15.Ports12.at_key _ (menus _ wordHit w off)
  have tests:=List.all_eq_true.mp (List.forall_iff_forall_mem.mp checked b hb) r hr
  have slot:=List.all_eq_true.mp tests w (slots w).1
  have tail : r.key%scale w=ascii (suffix w):=by rw [id,key]; simp [Nat.mod_eq_of_lt (slots w).2]
  have code : r.key/scale w=appendDigits "" (word A S):=by
    rw [id,key,Nat.mul_comm _ (scale w),Nat.mul_add_div (by dsimp [scale]; positivity),Nat.div_eq_of_lt (slots w).2,Nat.add_zero]
  have dec : (fun i : Fin 12=>Classification.WordKey.digit 12 (r.key/scale w) i.val)=g:=by
    funext i; rw [code]
    exact Classification.WordKey.of_digits g (fun j=>by have:=DiskCovering.N28.Lower.B15.OwnerClusters.advance_le_three A h15 hn Q (S.map j); dsimp [g]; omega) i
  have offeredHere : offered w := off
  simp only [offeredHere, decide_true, Bool.not_true, tail, bne_self_eq_false, Bool.false_or, dec] at slot
  let Z:=point S O D w
  apply no Z
  intro q hq
  have ok:=List.all_eq_true.mp slot q hq
  have radius : (U : ℝ) = upperRadius := rfl
  cases q with
  | rod a b p l =>
    obtain ⟨rfl,edge⟩:=of_decide_eq_true (p:=l=1 ∧ rods g w a b) ok
    simpa [Z,DiskCovering.N28.Lower.Energy.Area.Network.Charge.Physical,DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized,radius] using legs S O D w hn H tipTrue (fun h=>(ears h).1) edge
  | diagonal a p =>
    have bound : a.val<15:=of_decide_eq_true ok
    have base:=Classification.AnnularRodRows.physical A S O (by decide) h15 hu.le hn H (.diagonal a p) (decide_eq_true bound)
    change sqNorm (Classification.AnnularRodRows.point A S O a) = 1 at base
    change sqNorm (point S O D w a)=1
    simpa only [point,ite_eq_left (show a.val<42 by omega)] using base
  | lowerArea p u l =>
    obtain rfl:=of_decide_eq_true (p:=p=cycle 0 15) ok
    have ax (j : Fin 15) : Z (siteAt j.val)=reflected rev (C.switch (O.edge j)):=by
      have small : (siteAt j.val).val<42:=by simp [siteAt,Fin.ofNat,Nat.mod_eq_of_lt (show j.val<86 by omega)]; omega
      simpa [Z,point,small] using Classification.AnnularRodRows.anchor A S O (by decide) j
    obtain ⟨a,lo,tot,eq⟩:=B16.LowDegree.UnmarkedRing.Layout.anchor_winding O Z ax hn
    exact ⟨a,lo,tot,fun j=>(eq j).1⟩
  | upperArea p u c =>
    change DiskCovering.N28.Lower.Energy.Area.Network.area p Z ≤ (c : ℝ) * (U : ℝ)^2
    rw [radius]
    rcases of_decide_eq_true (p:=(p=cycle 15 15 ∧ c=ownerCap w) ∨ ∃ i : Fin 4,p=source w i ∧ c=capacity w i) ok with ⟨rfl,rfl⟩|⟨i,rfl,rfl⟩
    · have amount : tax w≤B16.LowDegree.DeepPayment.amount (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d A.root.val).card:=by
        change tax w ≤ B16.LowDegree.DeepPayment.amount (mask T.patch).card at taxle
        have mc' : (mask T.patch).card = Classification.OneDeepPatch.internal T.patch 12 := mc
        have degree : Classification.OneDeepPatch.internal T.patch 12 =
            (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d A.root.val).card := Classification.OneDeepPatch.original_degree S D
        rwa [mc', degree] at taxle
      exact owner_area S O D w h15 hu hn hp h12 Q amount
    · exact DiskCovering.N28.Lower.B15.K12.TwelveAreas.source_bound S D Z (coord S O D w) h15 hu.le hn hp good i
  | _ => simp only [test, Bool.false_eq_true] at ok

end
end DiskCovering.N28.Lower.B15.K12.TwelvePorts
