module

public import DiskCovering.N28.Lower.B17.FixedPortChecks

@[expose] public section

namespace DiskCovering.N28.Lower.B17.PortFans
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses cell_distance_le)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock DiskCovering.N28.Lower.Energy.Area.Network ClippedNinePorts.PortLinks
open Geometry.CentralPatch.CentralBarrier (deepSites)
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt)
open DiskCovering.N28.Lower.Energy.Area.Forms DiskCovering.N28.Lower.B17.TwoDeep DiskCovering.N28.Lower.B17.MarkedBase
open B18.SingleDeep.Links (site)
open Geometry.Rod.TwoLayerBoundaryCount (interiorSites mem_interiorSites)
open scoped Classical

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {hQ : originalBlock A.root=interiorSites d} {E : OwnerFace d} {w : Word}

def portPoint (L : Chart A hQ E w) (x y : Fin 28) (flip : Bool) (v : Site) : Point :=
  if v.val=43 then reflected L.reverse (d (selected x y flip false))
  else if v.val=44 then reflected L.reverse (d (selected x y flip true)) else L.point v

theorem agrees (L : Chart A hQ E w) (x y : Fin 28) (flip : Bool) {v : Site} (h:v.val<43) :
    portPoint L x y flip v=L.point v := by
  simp only [portPoint,ite_eq_right (show v.val≠43 by omega),ite_eq_right (show v.val≠44 by omega)]

private theorem same_energy (z z' : Site → Point) (same : ∀v : Site,v.val<43 → z v=z' v) (ts : List (Term 86))
    (h:ts.all unaffected=true) : energy ts z=energy ts z' := by
  unfold energy
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have v:=List.all_eq_true.mp h t ht
  cases t with
  | edge i j w | turn i j w =>
    obtain ⟨a,b⟩:=of_decide_eq_true v
    simp only [DiskCovering.N28.Lower.Energy.Area.Forms.Term.energy,same i a,same j b]
  | norm i w =>
    simp only [DiskCovering.N28.Lower.Energy.Area.Forms.Term.energy,same i (of_decide_eq_true v)]

private def Shared (z : Site → Point) (f : DiskCovering.N28.Lower.Energy.Area.FacePatch.Face) : Prop :=
  ∃ p : Point,sqDist p (z f.a)=sqDist p (z f.b) ∧ sqDist p (z f.a)=sqDist p (z f.c) ∧ sqDist p (z f.a)≤upperRadius^2

private theorem shared {x y : Fin 28} {h9 : A.rim.size=9} {R : Equiv.Perm (Fin 9)} (L : Chart A hQ E w)
    (order : ∀i,L.shellMap.map i=Fin.cast h9.symm (R i)) (hn : NormalizedCover d upperRadius)
    {flip : Bool} (t : Triangle) (geom : HasFace (d:=d) (label A h9 x y R flip) t) :
    Shared (portPoint L x y flip) t.face := by
  have loc (v : Vertex) : portPoint L x y flip v.site=reflected L.reverse (d (label A h9 x y R flip v)) := by
    cases v with
    | deep right => cases right <;> rfl
    | rim i =>
      have lim:(siteAt (34+i.val)).val<43 := by
        simp only [siteAt,Fin.ofNat,Fin.val_mk,Nat.mod_eq_of_lt (show 34+i.val<86 by omega)]; omega
      change portPoint L x y flip (siteAt (34 + i.val)) = _
      rw [agrees L x y flip lim]
      simpa only [label, site, order, DiskCovering.N28.Lower.B17.MarkedBase.shell] using L.shell_point i
  obtain ⟨i,j,k,h⟩ : ∃ i j k,t.vertices=(i,j,k) := ⟨t.vertices.1,t.vertices.2.1,t.vertices.2.2,rfl⟩
  obtain ⟨F,hF⟩:=show ∃ F : VoronoiFace d,F.val={label A h9 x y R flip i,label A h9 x y R flip j,label A h9 x y R flip k}
    by simpa only [HasFace,h] using geom
  have hi:=F.witness_mem hn.no_three_collinear (label A h9 x y R flip i) (by rw [hF]; simp)
  have hj:=F.witness_mem hn.no_three_collinear (label A h9 x y R flip j) (by rw [hF]; simp)
  have hk:=F.witness_mem hn.no_three_collinear (label A h9 x y R flip k) (by rw [hF]; simp)
  refine ⟨reflected L.reverse F.witness,?_⟩
  simp only [Triangle.face,h,loc,reflected_distance]
  exact ⟨le_antisymm (hi.2 _) (hj.2 _),le_antisymm (hi.2 _) (hk.2 _),cell_distance_le hn.covering hi⟩

/-- Every nonzero term of a localized source is paid on one configuration,
including the two original deep sites in coordinates 43 and 44. -/
theorem fixed_excludes {x y : Fin 28} (h9 : A.rim.size=9) (hd : deepSites d={x,y}) (hne : x≠y)
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (rev : Bool) (t : Fin 9) (P : Ports A h9 x y) (a b : Fin 9) (L : Chart A hQ E w)
    (order : ∀i,L.shellMap.map i=Fin.cast h9.symm (DiskCovering.N28.Lower.B17.OrientedPorts.order rev t i))
    (ends : let R:=DiskCovering.N28.Lower.B17.OrientedPorts.order rev t
        (R a=P.first ∧ R b=P.second) ∨ (R a=P.second ∧ R b=P.first))
    (digits : ∀i∈w,i≤6) {B} (hB : B∈DiskCovering.N28.Lower.B17.ClippedNinePorts.blocks) {r : Row} (hr : r∈B.2.rows)
    {e : Entry} (he : e∈entries) (kind : e.kind=2)
    (key : r.key=originalKey w e) (source : ClippedNinePorts.Domain.sourceKeys.toArray[e.rowIndex]?=some r.key)
    (H : DiskCovering.N28.Lower.B17.TwoDeep.clippedPolygon C E≤(capAt r 0:ℝ)*upperRadius^2)
    (I : B16.LowDegree.DeepPayment.outerArea A≤(capAt r 1:ℝ)*upperRadius^2) :
    let s:=shapeOf (colour A (h9:=h9) x y ∘ DiskCovering.N28.Lower.B17.OrientedPorts.order rev t) a b
    allowed s → Fits e s → False := by
  dsimp only
  intro hs fit
  let s := shapeOf (colour A (h9:=h9) x y ∘ DiskCovering.N28.Lower.B17.OrientedPorts.order rev t) a b
  change allowed s at hs
  change Fits e s at fit
  have lt : a < b := by
    have h := hs.1
    change a.val + 2 ≤ b.val at h
    change a.val < b.val
    omega
  obtain ⟨flip,actual⟩:=actual_faces A h9 hd hne hu hn hp rev t P a b lt ends
  let z:=portPoint L x y flip
  have seam (f) (hf:sound s f) : Shared z f.face := shared L order hn f (actual f hf)
  have alpha (right) : area (arcs s right) z≤(span s right:ℝ)*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2 := by
    apply area_bound s hs right z
    intro f hf
    obtain ⟨p,eq,eq',bound⟩:=seam f hf
    exact ⟨p,bound,eq ▸ bound,eq' ▸ bound⟩
  have chk:=B.2.checked_rows r hr
  have lows:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp chk).1).2
  have codes:=real_prices he kind w L.length digits key source (List.all_eq_true.mp (List.all_eq_true.mp fixed_checks _ hB) _ hr)
  apply excludes_paid r chk z
  intro q hq
  have low:=List.all_eq_true.mp lows q hq
  have code:=List.all_eq_true.mp codes q hq
  rcases Bool.or_eq_true_iff.mp code with h|add
  · rcases Bool.or_eq_true_iff.mp h with zero|ordinary
    · cases q with
      | upperArea as t c =>
        have ht:t=0:=of_decide_eq_true zero
        subst t; exact zero_area_paid as c z
      | _ => simp [zeroArea] at zero
    · obtain ⟨hg,hi⟩:=Bool.and_eq_true_iff.mp ordinary
      rw [same_energy z L.point (fun _ hv=>agrees L x y flip hv) q.terms hi]
      exact L.generic_paid hn r H I q hg low
  · apply q.paid z _ low
    cases q with
    | face i j k px py pz factor =>
      obtain ⟨f,_,hf⟩:=List.any_eq_true.mp add
      obtain ⟨known,ei,ej,ek⟩:=of_decide_eq_true hf
      have radius_eq : (U : ℝ) = upperRadius := rfl
      simpa only [DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized, radius_eq, Shared, ei, ej, ek] using
        seam f (sound_of_fit fit kind f known)
    | upperArea as price c =>
      obtain ⟨side,_,cod⟩:=List.any_eq_true.mp add
      obtain ⟨arc,cap⟩:=of_decide_eq_true cod
      obtain ⟨len,ar⟩:=span_fit fit kind side
      rw [len] at cap
      have upper : (span s side:ℝ)*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)≤(c:ℝ) := by exact_mod_cast cap
      change area as z≤(c:ℝ)*(U:ℝ)^2
      rw [arc,ar]; exact (alpha side).trans (mul_le_mul_of_nonneg_right upper (sq_nonneg _))
    | _ => simp [extra] at add

end
end DiskCovering.N28.Lower.B17.PortFans
