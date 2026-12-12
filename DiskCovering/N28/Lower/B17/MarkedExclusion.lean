module

public import DiskCovering.N28.Lower.B17.GenericPortChecks
public import DiskCovering.N28.Lower.B17.FixedExclusion
public import DiskCovering.N28.Lower.B17.FourCutActual

@[expose] public section

namespace DiskCovering.N28.Lower.B17.MarkedBase
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock DiskCovering.N28.Lower.Energy.Area.Network
open ClippedNinePorts.PortLinks ClippedNinePorts.MarkedWords DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.B17.TwoDeep
open Geometry.Rod.TwoLayerBoundaryCount (interiorSites mem_interiorSites)
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)
variable {hQ : originalBlock A.root=interiorSites d} {E : OwnerFace d} {w : Word}

private theorem caps_zero {x y : Fin 28} (h17 : C.count=17) (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hne : x≠y) (hu : σ<upperRadius) (E : OwnerFace d) :
    clippedPolygon C E≤36*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2 ∧
    B16.LowDegree.DeepPayment.outerArea A≤11*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2 := by
  have paid:=actual_polygons A h17 h9 hd hne (z:=x) (by rw [hd]; simp) hu E
  have nz : 0≤B16.LowDegree.DeepPayment.deficit d σ x := by
    apply Finset.sum_nonneg
    intro f _
    have h:=Classification.FaceBudget.face_bound A.diagram.normalized f.val
    dsimp only [Geometry.UnitDiskVoronoi.VoronoiStarArea.A,Geometry.UnitDiskVoronoi.VoronoiStarArea.area]
    linarith only [h]
  have hv:=sq_le_sq' (by linarith only [A.diagram.normalized.covering.1,hu]) hu.le
  have cap : Geometry.UnitDiskVoronoi.VoronoiStarArea.A*σ^2 ≤ (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2 :=
    mul_le_mul B16.LowDegree.ElevenShell.StarExclusion.sharp_le_triangleCap hv (sq_nonneg σ) (by norm_num [DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap])
  exact ⟨by linarith only [paid.1,nz,cap],by linarith only [paid.2,nz,cap]⟩

theorem direct_excludes {x y : Fin 28} (h17 : C.count=17) (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hne : x≠y) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (L : Chart A hQ E w)
    (digits : ∀v∈w,v≤6) {B} (hB : B∈DiskCovering.N28.Lower.B17.ClippedNineShell.blocks) {r : Row} (hr : r∈B.2.rows)
    (key : r.key=appendDigits "" w) : False := by
  have hcheck:=List.all_eq_true.mp (List.all_eq_true.mp direct_checks _ hB) _ hr
  obtain ⟨cp,cs,ok⟩:=read_direct r hcheck w L.length digits key
  have p : (36:ℝ)*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap≤capAt r 0 := by exact_mod_cast cp
  have s : (11:ℝ)*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap≤capAt r 1 := by exact_mod_cast cs
  obtain ⟨P,S⟩:=caps_zero A h17 h9 hd hne hu E
  exact DiskCovering.N28.Lower.B17.ClippedNineShell.no_realization B hB r hr L.point (fun q hq => L.physical hn r
    (P.trans (mul_le_mul_of_nonneg_right p (sq_nonneg _))) (S.trans (mul_le_mul_of_nonneg_right s (sq_nonneg _))) q
    (List.all_eq_true.mp ok q hq))

theorem base_excludes (hn : NormalizedCover d upperRadius) (L : Chart A hQ E w)
    (digits : ∀v∈w,v≤6) {B} (hB : B∈DiskCovering.N28.Lower.B17.ClippedNinePorts.blocks) {r : Row} (hr : r∈B.2.rows)
    (key : r.key=residualKey (appendDigits "" w)) {p s : ℚ} {rest : List ℚ}
    (eq : r.charges.filterMap cap=p::s::rest) (P : clippedPolygon C E≤(p:ℝ)*upperRadius^2)
    (S : B16.LowDegree.DeepPayment.outerArea A≤(s:ℝ)*upperRadius^2) : False := by
  have hcheck:=List.all_eq_true.mp (List.all_eq_true.mp port_checks _ hB) _ hr
  have ok:=read_base r hcheck w L.length digits key
  exact DiskCovering.N28.Lower.B17.ClippedNinePorts.no_realization B hB r hr L.point (fun q hq => L.physical hn r
    (by simpa [capAt,eq] using P) (by simpa [capAt,eq] using S) q (List.all_eq_true.mp ok q hq))

theorem generic_excludes (hn : NormalizedCover d upperRadius) (L : Chart A hQ E w)
    (digits : ∀v∈w,v≤6) {B} (hB : B∈DiskCovering.N28.Lower.B17.ClippedNinePorts.blocks) {r : Row} (hr : r∈B.2.rows)
    {e : Entry} (he : e∈entries) {sh : Shape} (fit : Fits e sh) (kind : e.kind=1)
    (key : r.key=originalKey w e) {p s : ℚ} {rest : List ℚ}
    (eq : r.charges.filterMap cap=p::s::rest) (P : clippedPolygon C E≤(p:ℝ)*upperRadius^2)
    (S : B16.LowDegree.DeepPayment.outerArea A≤(s:ℝ)*upperRadius^2) : False := by
  have hcheck:=List.all_eq_true.mp (List.all_eq_true.mp generic_checks _ hB) _ hr
  have ok:=read_generic he fit kind w L.length digits key hcheck
  have checked:=B.2.checked_rows r hr
  have lowers:=((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2)
  apply excludes_paid r checked L.point
  intro q hq
  exact L.generic_paid hn r (by simpa [capAt,eq] using P) (by simpa [capAt,eq] using S) q
    (List.all_eq_true.mp ok q hq) (List.all_eq_true.mp lowers q hq)

/-- With one original outer ear and two deep sites inside the nine-shell
rim, a surviving cover must contain a genuine raw fan of at least four
steps. All 8,994 direct rows, 90 baselines, 26 generic signed rows and 876
fixed-DDS rows are excluded on this diagram's points. -/
theorem true_long_fan {x y : Fin 28} (h17 : C.count=17) (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hne : x≠y) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (E : OwnerFace d) (hE : Fintype.card (OwnerFace d)=1) :
    ∃ T : Classification.OuterEar.Reading A (saturated17 A h17 h9 hd hne) E, ∃ i,4≤T.advances i := by
  obtain ⟨T⟩:=Classification.OuterEar.original_reading A (Or.inl h17) (saturated17 A h17 h9 hd hne) E hE
  refine ⟨T,?_⟩
  by_cases h : ∃ i,4≤T.advances i
  · exact h
  have small (i) : T.advances i≤3 := by by_contra! hi; exact h ⟨i,hi⟩
  obtain ⟨hl,hs,hds,hz,hmark,read⟩:=DiskCovering.N28.Lower.B17.OriginalMarked.actual_word T h17 h9 hE hu hn small
  let g:=mark (DiskCovering.N28.Lower.B17.OriginalMarked.raw T h9) (DiskCovering.N28.Lower.B17.OriginalMarked.slot T h9) (DiskCovering.N28.Lower.B17.OriginalMarked.tag T)
  have hw : g.length=9 := by simp [g,mark,hl]
  have digs (a) (ha : a∈g) : a≤6 := by
    rcases List.mem_or_eq_of_mem_set ha with hv|eq
    · have ds:=hds a hv; simp [DiskCovering.N28.Lower.Energy.Area.IndexedWords.digits] at ds; omega
    · rw [eq]; unfold DiskCovering.N28.Lower.B17.OriginalMarked.tag; split_ifs <;> decide
  obtain ⟨m,hm,direct|⟨remain,_⟩⟩:=at_marked _ hl hs hds hz (DiskCovering.N28.Lower.B17.OriginalMarked.slot T h9) (DiskCovering.N28.Lower.B17.OriginalMarked.tag T) hmark
  · have ht:m.turn<9 := by change m.turn<g.length at hm; simpa only [hw] using hm
    obtain ⟨L⟩:=original_chart h17 h9 T small m ht
    obtain ⟨B,hB,r,hr,key,_⟩:=direct
    exact False.elim (direct_excludes A h17 h9 hd hne hu hn L (DiskCovering.N28.Lower.B17.OrientedPorts.digits_act digs m) hB hr key)
  · have ht:m.turn<9 := by change m.turn<g.length at hm; simpa only [hw] using hm
    obtain ⟨L,_,position⟩:=original_chart_ordered h17 h9 T small m ht
    obtain ⟨P,a,f,hend,e,he,B,hB,r,hr,hs0,hfit,key,source,ex,p,s,rest,caps,Hp,Hs⟩:=
      DiskCovering.N28.Lower.B17.OrientedPorts.transported A h17 h9 hd hne hu hn hp E m ht g hw digs remain read
    have kind:e.kind=2 := by
      rcases hfit.2 with k|⟨k,_⟩|⟨k,_⟩
      · exact False.elim (base_excludes A hn L (DiskCovering.N28.Lower.B17.OrientedPorts.digits_act digs m) hB hr
          (by simpa [originalKey,k] using key) caps Hp Hs)
      · exact False.elim (generic_excludes A hn L (DiskCovering.N28.Lower.B17.OrientedPorts.digits_act digs m) hB hr he hfit k key caps Hp Hs)
      · exact k
    exact False.elim (DiskCovering.N28.Lower.B17.PortFans.fixed_excludes h9 hd hne hu hn hp m.flip ⟨m.turn,ht⟩ P a f L position hend
      (DiskCovering.N28.Lower.B17.OrientedPorts.digits_act digs m) hB hr he kind key source (by simpa [capAt,caps] using Hp)
      (by simpa [capAt,caps] using Hs) hs0 hfit)

theorem true_four_or_five {x y : Fin 28} (h17 : C.count=17) (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hne : x≠y) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (E : OwnerFace d) (hE : Fintype.card (OwnerFace d)=1) :
    ∃ T : Classification.OuterEar.Reading A (saturated17 A h17 h9 hd hne) E,
      ∃ i,T.advances i=4 ∨ T.advances i=5 := by
  obtain ⟨T,i,h⟩:=true_long_fan A h17 h9 hd hne hu hn hp E hE
  have hi:=DiskCovering.N28.Lower.B17.FanSpan.at_most_five A hn h17 T i
  exact ⟨T,i,by omega⟩

theorem true_four {x y : Fin 28} (h17 : C.count=17) (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hne : x≠y) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (E : OwnerFace d) (hE : Fintype.card (OwnerFace d)=1) :
    ∃ T : Classification.OuterEar.Reading A (saturated17 A h17 h9 hd hne) E,∃ i,T.advances i=4 := by
  obtain ⟨T,i,hi|hi⟩:=true_four_or_five A h17 h9 hd hne hu hn hp E hE
  · exact ⟨T,i,hi⟩
  · exact False.elim (DiskCovering.N28.Lower.B17.FanSpan.no_five A T hn h17 i hi)

/-- One outer ear with nine shell and two deep sites is impossible for the
original normalized cover at any strict comparison radius. -/
theorem no_single_ear {x y : Fin 28} (h17 : C.count=17) (h9 : A.rim.size=9) (hd : deepSites d={x,y})
    (hne : x≠y) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (E : OwnerFace d) (hE : Fintype.card (OwnerFace d)=1) : False := by
  obtain ⟨T,i,h⟩:=true_four A h17 h9 hd hne hu hn hp E hE
  exact DiskCovering.N28.Lower.B17.FourCut.no_four A T hn h17 hE i h

end
end DiskCovering.N28.Lower.B17.MarkedBase
