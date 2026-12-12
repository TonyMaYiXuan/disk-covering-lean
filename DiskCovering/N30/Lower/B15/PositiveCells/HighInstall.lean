module

public import DiskCovering.N30.Lower.B15.HighDeep.Seeds
public import DiskCovering.N30.Lower.B15.HighCore.OriginalFaces
meta import DiskCovering.N30.Lower.B15.HighDeep.Seeds
meta import DiskCovering.N30.Lower.B15.HighCore.OriginalFaces

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.HighInstall
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.MinimumStress DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.B15.Annulus DiskCovering.N30.Lower.B15.PositiveCells.HighLabels DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows
open HighDeep.Seeds Fin.NatCast
noncomputable section

abbrev base := DiskCovering.N30.Lower.B15.PositiveCells.ResidualRows.bandRow Phases.Block001.cert
variable {ρ : ℝ} (M : StrictModel ρ)

def originalSite (P : DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.Placement M base) (d : Fin 4→Fin (original M).val.m) (i : ℕ) :=
  if i<11 then P.center (shell i) else d (((i-11 : ℕ):Fin 4))

structure Shared (s : Fin 16) (j : Fin 22) where
  annulus : DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.Placement M base
  deep : Fin 4 ↪ Fin (original M).val.m
  separate : ∀ i x,centerSlot base x=true → deep i≠annulus.center x
  faces : ∀ t∈boundFaces s j,∃ f : (original M).val.Face,∀ x∈t,originalSite M annulus deep x∈f.val

def put (P : DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.Placement M base) (d : Fin 4→Fin (original M).val.m) (x : Site) :=
  if 52≤x.val ∧ x.val<56 then d (((x.val-52 : ℕ):Fin 4)) else P.center x

private theorem base_range (x : Site) : centerSlot base x=true ↔ 15≤x.val ∧ x.val<41 := by
  simp [centerSlot,base,DiskCovering.N30.Lower.B15.PositiveCells.ResidualRows.bandRow,Phases.Block001.word_eq,secondResidual]

private theorem outer (P : DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.Placement M base) (d : Fin 4→Fin (original M).val.m)
    {x : Site} (hx : centerSlot base x=true) : put M P d x=P.center x := by
  have lim:=(base_range x).mp hx
  simp [put,show ¬(52≤x.val ∧ x.val<56) by omega]

private theorem put_source (P : DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.Placement M base) (d : Fin 4→Fin (original M).val.m)
    (x : ℕ) (h : x<15) :
    put M P d (site (if x<11 then 30+x else 52+(x-11)))=originalSite M P d x := by
  by_cases lo : x<11
  · have hx : centerSlot base (shell x)=true:=(base_range _).mpr (by simp [shell,site,Nat.mod_eq_of_lt (by omega : 30+x<73)];omega)
    simpa only [lo,ite_true,shell,originalSite] using outer M P d hx
  · have lim : 52+(x-11)<73:=by omega
    simp [put,site,Nat.mod_eq_of_lt lim,originalSite,lo,show 52≤52+(x-11) ∧ 52+(x-11)<56 by omega]

private theorem row_range (i : Fin 99) {x : Site} (h : centerSlot (DiskCovering.N30.Lower.B15.HighDeep.entry i).physical x=true) :
    centerSlot base x=true ∨ 52≤x.val ∧ x.val<56 := by
  have word := (DiskCovering.N30.Lower.B15.HighDeep.facts _ (DiskCovering.N30.Lower.B15.HighDeep.table.property (i.cast DiskCovering.N30.Lower.B15.HighDeep.table_size.symm))).2
  have m:=of_decide_eq_true h
  change (15≤x.val ∧ x.val<30+_) ∨ _≠[] ∧ _ at m
  change (DiskCovering.N30.Lower.B15.HighDeep.entry i).physical.word=secondResidual at word
  rw [word] at m
  rcases m with a|b
  · exact Or.inl ((base_range _).mpr a)
  · exact Or.inr b.2

private theorem named_inj (P : DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.Placement M base) (d : Fin 4 ↪ Fin (original M).val.m)
    (sep : ∀ k x,centerSlot base x=true → d k≠P.center x) (i : Fin 99) :
    Set.InjOn (put M P d) {x | centerSlot (DiskCovering.N30.Lower.B15.HighDeep.entry i).physical x=true} := by
  intro x hx y hy eq
  rcases row_range i hx with a|a <;> rcases row_range i hy with b|b
  · rw [outer M P d a,outer M P d b] at eq;exact P.injective a b eq
  · rw [outer M P d a] at eq
    simp only [put,b] at eq
    exact (sep _ _ a eq.symm).elim
  · rw [outer M P d b] at eq
    simp only [put,a] at eq
    exact (sep _ _ b eq).elim
  · simp only [put,a,b] at eq
    have v:=congrArg Fin.val (d.injective eq)
    simp only [Fin.coe_natCast_eq_mod,Nat.mod_eq_of_lt (by omega : x.val-52<4),
      Nat.mod_eq_of_lt (by omega : y.val-52<4)] at v
    apply Fin.ext;omega

private theorem band_labels : ∀ t∈band secondResidual,∀ x∈DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.vertices t,centerSlot base x=true := by
  native_decide

private theorem ends : ∀ j,centerSlot base (DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.left j)=true ∧ centerSlot base (DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.right j)=true := by
  native_decide

/-- All 352 shell bindings of the sixteen fan seeds retain their fifteen
actual labelled switches. The only free renaming is a permutation of the
four original deep sites. -/
theorem excluded (hB : M.diagram.B=15) {s : Fin 16} {j : Fin 22} (C : Shared M s j) : False := by
  let P:=C.annulus
  obtain ⟨i,perm,rule⟩:=binding s j
  let d : Fin 4 ↪ Fin (original M).val.m:=perm.trans C.deep
  let r:=(DiskCovering.N30.Lower.B15.HighDeep.entry i).physical
  have word : r.word=secondResidual:=(DiskCovering.N30.Lower.B15.HighDeep.facts _ (DiskCovering.N30.Lower.B15.HighDeep.table.property (i.cast DiskCovering.N30.Lower.B15.HighDeep.table_size.symm))).2
  have old : base.word=secondResidual:=Phases.Block001.word_eq
  have sep (k : Fin 4) (x : Site) (hx : centerSlot base x=true) : d k≠P.center x:=C.separate _ _ hx
  let L : DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.Placement M r := {
    reversed:=P.reversed,number:=P.number,center:=put M P d,
    injective:=named_inj M P d sep i,order:=P.order,
    owner:=by intro k;simpa only [outer M P d (ends k).1,outer M P d (ends k).2] using P.owner k
    faces:=by
      intro t ht
      rcases List.mem_append.mp ht with hband|hcore
      · rw [word] at hband
        have orig : t∈DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.triangles base:=List.mem_append.mpr (Or.inl (old.symm ▸ hband))
        obtain ⟨f,hf⟩:=(DiskCovering.N30.Lower.B15.PositiveCells.BandLabels.unordered P rfl).faces t orig
        exact ⟨f,fun x hx=>by rw [outer M P d (band_labels t hband x hx)];exact hf x hx⟩
      · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hcore
        obtain ⟨len,bounded,t,hit,eqn⟩:=rule u hu
        obtain ⟨f,belongs⟩:=C.faces t hit
        have label (a : ℕ) (ha : a∈u) :
            put M P d (site (if a<11 then 30+a else 52+(a-11)))∈f.val:=by
          rw [put_source M P d a (bounded a ha)]
          let rename (v : ℕ):=if v<11 then v else 11+(perm (((v-11 : ℕ):Fin 4))).val
          have mk : rename a∈t:=eqn.mem_iff.mp (List.mem_map_of_mem ha)
          have good:=belongs _ mk
          by_cases h : a<11
          · simpa [originalSite,rename,h] using good
          · have bind : (((perm (((a-11 : ℕ):Fin 4))).val:ℕ):Fin 4)=perm (((a-11 : ℕ):Fin 4)):=
              Fin.ext (Nat.mod_eq_of_lt (perm _).isLt)
            simpa [originalSite,rename,h,d,bind] using good
        have lengths : ∃ a b c,u=[a,b,c]:=⟨_,_,_,List.eq_getElem_of_length_eq_three u len⟩
        obtain ⟨a,b,c,rfl⟩:=lengths
        refine ⟨f,?_⟩
        intro x hx
        simp only [DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.vertices,List.getElem?_cons_zero,List.getElem?_cons_succ,
          Option.getD_some,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl
        · exact label a (by simp)
        · exact label b (by simp)
        · exact label c (by simp) }
  obtain ⟨w,H⟩:=Classification.LocalBalance.minimum_resolved M
  exact DiskCovering.N30.Lower.B15.PositiveCells.HighLabels.placement_excluded M hB H.toBalanced i ⟨L⟩

/-- Use a single transport of the entire original annulus, all the deep
centers, and all original face witnesses at the first frozen trace. -/
structure AtCover {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (s : Fin 16) (j : Fin 22) where
  chart : DiskCovering.N30.Lower.B15.PositiveCells.BandOccurrence.Chart D base
  deep : Fin 4 ↪ Fin D.m
  separate : ∀ i x,centerSlot base x=true → deep i≠chart.center x
  faces : ∀ t∈boundFaces s j,∃ f : D.Face,∀ x∈t,
    (if x<11 then chart.center (shell x) else deep (((x-11 : ℕ):Fin 4)))∈f.val

theorem cover_excluded (hB : M.diagram.B=15) {s : Fin 16} {j : Fin 22} (C : AtCover M.diagram s j) : False := by
  let A : AtCover (original M).val s j:=M.trace_initial.symm ▸ C
  let L:=DiskCovering.N30.Lower.B15.PositiveCells.BandOccurrence.fromOriginal M DiskCovering.N30.Lower.B15.PositiveCells.ResidualRows.second.labels A.chart
  exact excluded M hB (s:=s) (j:=j) ⟨L,A.deep,A.separate,A.faces⟩

/-- No B15 competitor with thirty centers has an eleven-shell original
main block. Both the core and the complete annulus come from this cover. -/
theorem eleven_excluded (hB : M.diagram.B=15) (hn : M.count=30)
    (P : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data M.diagram.center (DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock M.root)) (size : P.size=11) : False := by
  let full:=Classification.ShortCaps.fifteen_block M hB (M.same_count.trans hn).le
  obtain ⟨b,rev,fit⟩:=DiskCovering.N30.Lower.B15.PositiveCells.ResidualRows.only_second M P full hB hn.le size
  have hit : DiskCovering.N30.Lower.B15.Annulus.Fits (DiskCovering.N30.Lower.B15.PositiveCells.ShellFan.word M P full) base.word b rev:=by
    change DiskCovering.N30.Lower.B15.Annulus.Fits _ Phases.Block001.cert.word _ _
    rw [Phases.Block001.word_eq];exact fit
  obtain ⟨C,names,_,_⟩:=DiskCovering.N30.Lower.B15.PositiveCells.ShellFan.chart_names M P full hB base rfl DiskCovering.N30.Lower.B15.PositiveCells.ResidualRows.second.small
    (DiskCovering.N30.Lower.B15.PositiveCells.ShellFan.window_of_fits M P full hit)
  obtain ⟨v,⟨A⟩⟩:=DiskCovering.N30.Lower.B15.PositiveCells.FourCensus.mothers M hB hn P size
  let X:=DiskCovering.N30.Lower.B15.HighCore.frame M P size b rev full A
  obtain ⟨m,tip,H⟩:=DiskCovering.N30.Lower.B15.HighCore.arrangement M hB hn P size b rev A
  obtain ⟨s,j,perm,source⟩:=DiskCovering.N30.Lower.B15.HighCore.original_faces M X H full
  let d : Fin 4 ↪ Fin M.diagram.m:=perm.trans X.deep
  have outer_site (x : ℕ) (hx : x<11) : C.center (shell x)=X.shell (x:Fin 11):=by
    rw [names,DiskCovering.N30.Lower.B15.PositiveCells.ShellFan.shell_name M P hB b rev (by omega : x≤12)]
    change P.vertex (DiskCovering.N30.Lower.B15.PositiveCells.ShellFan.shifted M P b rev x)=P.vertex (DiskCovering.N30.Lower.B15.PositiveCells.ShellFan.shifted M P b rev (x:Fin 11).val)
    rw [Fin.coe_natCast_eq_mod,Nat.mod_eq_of_lt hx]
  refine cover_excluded M hB (s:=s) (j:=j) ⟨C,d,?_,?_⟩
  · intro i x active
    have range:=(base_range x).mp active
    rw [names]
    by_cases lo : x.val<30
    · change X.deep (perm i)≠DiskCovering.N30.Lower.B15.PositiveCells.ShellFan.centerName M P hB b rev x
      simp only [DiskCovering.N30.Lower.B15.PositiveCells.ShellFan.centerName,lo,ite_true,DiskCovering.N30.Lower.B15.PositiveCells.ShellFan.physicalOwner]
      intro eq
      have deep:=(Finset.mem_sdiff.mp (X.low (perm i))).1
      exact (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp deep) (eq.symm ▸ M.diagram.boundary.owner_boundary _)
    · have bound : x.val-30<11:=by omega
      have h : X.shell (((x.val-30 : ℕ):Fin 11))=DiskCovering.N30.Lower.B15.PositiveCells.ShellFan.physicalShell M P b rev (x.val-30):=by
        change P.vertex (DiskCovering.N30.Lower.B15.PositiveCells.ShellFan.shifted M P b rev (((x.val-30 : ℕ):Fin 11)).val)=P.vertex (DiskCovering.N30.Lower.B15.PositiveCells.ShellFan.shifted M P b rev (x.val-30))
        rw [Fin.coe_natCast_eq_mod,Nat.mod_eq_of_lt bound]
      simp only [DiskCovering.N30.Lower.B15.PositiveCells.ShellFan.centerName,lo,ite_false,←h]
      exact X.separate (perm i) _
  · intro t ht
    obtain ⟨f,face⟩:=source t ht
    refine ⟨f,?_⟩
    intro x hx
    by_cases lo : x<11
    · simpa only [lo,ite_true,outer_site x lo,DiskCovering.N30.Lower.B15.HighCore.location] using face x hx
    · simpa only [lo,ite_false,DiskCovering.N30.Lower.B15.HighCore.location,d,Function.Embedding.trans_apply] using face x hx

end
end DiskCovering.N30.Lower.B15.PositiveCells.HighInstall
