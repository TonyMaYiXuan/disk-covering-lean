module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroDeficit
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxMount
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.BareCollar
open B15.Annulus (Site)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- The tag sends every exterior owner to 13 and keeps the thirteen original inner labels.
This detects repeated faces even when several true rim supports are the same owner. -/
structure Framing (family : Cells) (T : Finset D.Face) (lookup : ℕ→Fin D.m) where
  tagAt : Fin D.m→ℕ
  agrees : ∀v,v∈family.biUnion id→tagAt (lookup v)=tag v
  realizes : ∀f∈family,∃g∈T,g.val=f.image lookup

theorem debit {family : Cells} {T : Finset D.Face} {lookup : ℕ→Fin D.m}
    (r : Fin 214) (names : List ℕ) (F : Framing D family T lookup)
    (rows : ∀t∈(faces r.val).map (project names),t∈family)
    (distinct : (((faces r.val).map (project names)).map (Finset.image tag)).Nodup) :
    (DiskCovering.N30.Lower.B17.BareCollar.debit r.val:ℝ)≤∑f∈T,B16.TwoFiveStars.tax D.rho f:=by
  let fs:=faces r.val
  let actualName:=fun j : Site=>lookup (names.getD j.val 99)
  let t:=fun i : Fin fs.length=>project names (fs.get i)
  have lead (i : Fin fs.length) : t i∈family:=rows _ (List.mem_map.mpr ⟨_,fs.get_mem i,rfl⟩)
  let f (i : Fin fs.length):=Classical.choose (F.realizes _ (lead i))
  have spec (i : Fin fs.length) : f i∈T ∧ (f i).val=(t i).image lookup:=(F.realizes _ (lead i)).choose_spec
  have tagEq (i : Fin fs.length) : (f i).val.image F.tagAt=(t i).image tag:=by
    rw [(spec i).2,Finset.image_image]
    apply Finset.image_congr
    intro v vm
    exact F.agrees _ (Finset.mem_biUnion.mpr ⟨_,lead i,vm⟩)
  have inj:Function.Injective f:=by
    intro i j eq
    have row: (t i).image tag=(t j).image tag:=(tagEq i).symm.trans (eq ▸ tagEq j)
    apply Fin.ext
    apply (distinct.getElem_inj_iff (i:=i.val) (j:=j.val) (hi:=by simpa only [List.length_map] using i.isLt)
      (hj:=by simpa only [List.length_map] using j.isLt)).mp
    simpa only [List.getElem_map,t,fs,List.get_eq_getElem] using row
  apply Model.ZeroDeficit.debit_on D actualName T r ⟨f,inj⟩ _ (fun i=>(spec i).1)
  intro i
  change (f i).val=_
  rw [(spec i).2]
  simp [t,project,Model.ZeroFaceOrientation.vertices,actualName,fs]

theorem base {k : ℕ} {fs : Cells} (h : TrueAtlas k fs) {T : Finset D.Face} {lookup : ℕ→Fin D.m}
    (F : Framing D (baseFaces k fs) T lookup) :
    (DiskCovering.N30.Lower.B17.BareCollar.debit (bare (find k fs)).val:ℝ)≤∑f∈T,B16.TwoFiveStars.tax D.rho f:=by
  obtain ⟨eq,nd,_,_⟩:=h
  exact debit D _ _ F (fun t hm=>eq ▸ List.mem_toFinset.mpr hm) nd

theorem plusRow {k : ℕ} {fs : Cells} (h : TrueAtlas k fs) {T : Finset D.Face} {lookup : ℕ→Fin D.m}
    (F : Framing D (collarCells k fs) T lookup) :
    (DiskCovering.N30.Lower.B17.BareCollar.debit (plus (find k fs)).val:ℝ)≤∑f∈T,B16.TwoFiveStars.tax D.rho f:=by
  obtain ⟨_,_,nd,mem⟩:=h
  exact debit D _ _ F mem nd

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxMount
