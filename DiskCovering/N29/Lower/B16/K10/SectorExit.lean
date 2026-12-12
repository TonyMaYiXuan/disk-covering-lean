module

public import DiskCovering.N29.Lower.B16.K10.SectorEars

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.Energy.Schur.Exact.HermitianSchur Fin.NatCast
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl}
theorem eliminate (R : SectorRoute D Q W L) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (ten : P.size=10) (A : Full D Q v o) (Y : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A) (B : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P)
    (M : CappedMinimum 29 n r d) (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (auto : Autonomous d mark r D.labels Q) (none : ∀t∈D.labels.1,¬t⊆positiveOwners d)
    (size : (onBlock D.labels.1 Q).card=14) (identity : ∀T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) : False := by
  obtain ⟨S⟩:=selected R P ten A B M cap auto none size identity
  obtain ⟨Z⟩:=realize_sector S M
  have old : S.sheet.word=R.row.word := S.sites.1.trans S.source.symm
  let U:ℝ:=Root.cap
  have up : 0≤U:=M.covering.1.trans cap
  have square : r^2≤U^2:=pow_le_pow_left₀ M.covering.1 cap 2
  have raise {g : ℚ} (pos:0≤g) : (g:ℝ)*r^2≤(g:ℝ)*U^2:=mul_le_mul_of_nonneg_left square (by exact_mod_cast pos)
  have rate {q p : ℚ} (h:q≤p) : (q:ℝ)*r^2≤(p:ℝ)*r^2:=mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
  have fees:=S.fees
  obtain ⟨_,_,_,lt,_,_,_,rods,book⟩:=fees
  apply DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.reject_choice S.read up le_rfl (⟨?_,Z.units,Z.winding,?_⟩ : Placement S.sheet Z.z U)
  · intro rod h
    exact (Z.rods rod h).trans (raise ((rods rod h).1.le))
  · intro g hg
    obtain ⟨fee,_,permit,scaled⟩:=book g hg
    have stamp : areaStamp W.g R.route R.flip R.start S.sheet.word := old.symm ▸ R.chart.2
    have cut (fs : List Face96) (hit : ∀t∈fs,t∈S.layout.faces)
        (distinct : ((fs.map (mapTri (vertex R.model S.layout))).map nodes).Nodup) :
        eval Z.z (cutForm S.sheet.word 1 fs)≤((14-(fs.length:ℚ))*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℚ)*r^2 ∧
        (fs.length=14 → eval Z.z (cutForm S.sheet.word (-1) fs)=0) := by
      obtain ⟨remain,all⟩:=cut_bounds S Z M hit distinct
      constructor
      · simp [cutForm,value_add,area_values,triangles_value,sub_eq_add_neg] at remain ⊢
        linarith only [remain]
      · intro full
        norm_num [cutForm,value_add,area_values,triangles_value,all full]
    have total:=cut S.layout.faces (fun _ h=>h) S.sites.2.2.2.1
    cases fee with
    | floor i=>exact (pure_norms S Z M hn auto cap g.1 i).1 permit
    | interior i weak=>exact (pure_norms S Z M hn auto cap g.1 i).2 weak permit
    | annular=>
      rcases scaled with rad|pos
      · exact radial_paid_at_cap W Z.toFrame M cap g.1 rad
      · apply le_trans _ (raise pos)
        rcases permit with rad|aff|area
        · exact radial_paid W Z.toFrame M cap g.1 rad
        · exact affine_paid W Z.toFrame A Y auto M coarse cap none g.1 aff
        · exact area_paid W Z.toFrame A Y M cap auto none size.le identity stamp g.1 area
    | link j=>
      obtain ⟨used,mode,cost,terms⟩:=permit
      apply le_trans _ (raise scaled)
      rw [equal_value Z.z terms,polygon_price]
      simpa only [Rat.cast_one,one_mul] using (link_loss S Z P ten A M auto none used mode).trans (rate cost)
    | owner=>
      obtain ⟨cost,terms⟩:=permit
      apply le_trans _ (raise scaled)
      rw [equal_value Z.z terms,area_values]
      simpa using (owner_loss S Z P ten A M hn auto none).trans (rate cost)
    | «prefix»=>
      obtain ⟨cost,terms⟩:=permit
      let fs:=S.layout.faces.take S.layout.ears.length
      have some : ((fs.map (mapTri (vertex R.model S.layout))).map nodes).Nodup := by
        simpa [fs,named,List.map_take] using (List.take_sublist S.layout.ears.length _).nodup S.sites.2.2.2.1
      have amount:fs.length=S.layout.ears.length:=by simp [fs,Nat.min_eq_left lt]
      have charged:=(cut fs (fun _ h=>List.mem_of_mem_take h) some).1
      rw [amount] at charged
      apply le_trans _ (raise scaled)
      rw [equal_value Z.z terms]
      exact charged.trans (rate cost)
    | all=>
      obtain ⟨cost,terms⟩:=permit
      rw [equal_value Z.z terms]
      exact (total.1.trans (rate cost)).trans (raise scaled)
    | reverse=>
      obtain ⟨full,pos,terms⟩:=permit
      rw [equal_value Z.z terms,total.2 full]
      exact mul_nonneg (by exact_mod_cast pos) (sq_nonneg _)
def Chosen {m : Nat} [NeZero m] {v o : Fin m→Fin n} (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (k : m=10) : Prop := by
  subst m
  exact ∃L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl,Nonempty (SectorRoute D Q W L)

theorem eliminate_at {m : Nat} [NeZero m] {v o : Fin m→Fin n}
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (ten : P.size=10) (A : Full D Q v o) (Y : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A)
    (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (B : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (M : CappedMinimum 29 n r d)
    (hn : n=29) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (auto : Autonomous d mark r D.labels Q)
    (none : ∀t∈D.labels.1,¬t⊆positiveOwners d) (size : (onBlock D.labels.1 Q).card=14)
    (identity : ∀T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) (k : m=10)
    (selected : Chosen (Q:=Q) W k) : False := by
  subst m
  obtain ⟨L,⟨R⟩⟩:=selected
  exact eliminate R P ten A Y B M hn coarse cap auto none size identity

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
