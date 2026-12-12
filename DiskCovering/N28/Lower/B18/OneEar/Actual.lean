module

public import DiskCovering.N28.Lower.B18.OneEar.Incidence

@[expose] public section

/-! A real clipped owner chart, with the original switch immediately after
the cut used as its starting label. All prices use the same 17 retained
owners, both endpoints of the removed owner ear and the true shell ears. -/

namespace DiskCovering.N28.Lower.B18.OneEar.Actual
open Root (upperRadius)
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral Classification.AnnularReading
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N28.Lower.B18.PortShape
open K9.Shell.NineShell.Actual (shellOrder)
open DiskCovering.N28.Lower.B18.OneEar.OriginalCut
open DiskCovering.N28.Lower.Energy.Area.BandWords DiskCovering.N28.Lower.B18.OrientedLink
open scoped Classical
noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem excluded (h18 : C.count=18) (h9 : A.rim.size=9) (hd : (deepSites d).card=1)
    (one : Fintype.card (OwnerFace d)=1) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)
    (small : ∀ i,T.advances i≤3) (low : (neighbors d A.root.val).card≤7) : False := by
  obtain ⟨o,L,key,hk,s,hs,hw,cut,full,credit,holes⟩ := DiskCovering.N28.Lower.B18.OneEar.OriginalCut.original T h18 h9 hd one hu hn small low
  let ms := s.marks.map (Fin.ofNat 9)
  have add (j n : Nat) : Fin.ofNat 9 (j+n) = Fin.ofNat 9 j + Fin.ofNat 9 n := by
    apply Fin.ext
    simp [Fin.ofNat,Fin.val_add,Nat.add_mod]
  have miss (i : Fin 9) (hi : i∈ms) : SingleDeep.Links.neighbor (mask A h9 o) (i+1)=false := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    change K9.Shell.NineShell.Links.neighbor (mask A h9 o) (Fin.ofNat 9 j + Fin.ofNat 9 1) = false
    rw [←add j 1]
    exact holes j hj
  have Ears : ears s = ms.map (fun j => [shellCode j,shellCode (j+1),shellCode (j+2)]) := by
    simp only [ears,ms,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro j _
    change [36+j%9,36+(j+1)%9,36+(j+2)%9]=_
    simp only [shellCode,Fin.val_add,Fin.ofNat,Fin.val_one,Nat.mod_add_mod]
    rfl
  have eq : DiskCovering.N28.Lower.B18.PortShape.faces s=DiskCovering.N28.Lower.B18.PortShape.clippedFaces L.g L.cut ms := by
    have rd : (fun i : Fin 9 => s.word.getD i.val 0)=L.g := by
      funext i
      rw [hw, DiskCovering.N28.Lower.B18.OneEar.OriginalCut.wordAt]
      let f (j : Fin 9) := A.advance ((shellOrder A h9 o).map j)
      change (List.ofFn f).getD i.val 0 = f i
      have hi : i.val < (List.ofFn f).length := by simp
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]
    have fi : Fin.ofNat 17 L.cut.val=L.cut := Fin.ext (Nat.mod_eq_of_lt L.cut.isLt)
    simp only [DiskCovering.N28.Lower.B18.PortShape.faces,bandFaces,cut,full,Option.isSome_some,Bool.false_eq_true,
      ite_true,ite_false,List.append_nil,fi,rd,DiskCovering.N28.Lower.B18.PortShape.clippedFaces,Ears]
  let D : DiskCovering.N28.Lower.B18.OriginalDeployment.Chart s C o.flip :=
    ⟨L.shifted,L.label,fun i => by
      have hi := i.isLt
      rw [L.shifted_eq]
      unfold OriginalCut.Chart.label
      rw [ite_eq_left (show 18+i.val<36 by omega), Nat.add_sub_cancel_left]
      have label : Fin.ofNat 18 i.val = i := Fin.ext (Nat.mod_eq_of_lt hi)
      rw [label],
    fun f hf => by
      have orig := L.original h18 one hd hu hn ms miss (eq ▸ hf)
      simpa only [DiskCovering.N28.Lower.B18.OriginalDeployment.Original,OriginalCut.Chart.sites,first,full,
        Bool.false_eq_true,ite_false] using orig⟩
  have labels : DiskCovering.N28.Lower.B18.ShellFilling.Labels A (shellOrder A h9 o) D := fun i => L.shell_id i
  exact DiskCovering.N28.Lower.B18.ShellFilling.excluded A _ D labels (clipped:=true) hk hs hn (Or.inl credit)

end
end DiskCovering.N28.Lower.B18.OneEar.Actual
