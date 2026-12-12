module

public import DiskCovering.N29.Lower.B17.K10.Single.SevenRuns
public import DiskCovering.N29.Lower.B17.K10.Zero.Faces

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cycleNext positiveOwners switchPoint)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (outside)
open Geometry.Basic (sqNorm vsmul)
open Geometry.Radial (sqDist_vsmul)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength.ZeroSource Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open scoped Classical Fin.NatCast
noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv}

theorem face_of_step (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (E:EarOffset (origins D hb) C.frame C.cumulative)
    (p:Central.Classification.SeventeenCentral.Catalog.Pose) (j:Fin 17) (t:Slot) (outside:sector C.cumulative p t≠E.marked)
    (lo:cut C.cumulative p t.val≤j.val) (hi:j.val<cut C.cumulative p (t.val+1)) :
    ({indexAt C p (Central.Classification.SeventeenCentral.Annular.o j),indexAt C p (Central.Classification.SeventeenCentral.Annular.o (j+1)),indexAt C p (Central.Classification.SeventeenCentral.Annular.sh t)}:Finset (Fin n))∈D.labels.1 := by
  let V:=C.cumulative;let s:=sector V p t;let q:=edge V p j
  obtain ⟨k,ku,id⟩:=old_interval V p j t lo hi
  let l:=Central.Classification.SeventeenCentral.Annular.cuts V s.val
  have bound : Central.Classification.SeventeenCentral.Annular.cuts V (s.val+1)≤17:=by
    unfold Central.Classification.SeventeenCentral.Annular.cuts Central.Classification.SeventeenCentral.Annular.beforeCount
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have step : Central.Classification.SeventeenCentral.Annular.cuts V (s.val+1)=l+Central.Classification.SeventeenCentral.Annular.run V s:=C.differences s
  change k<Central.Classification.SeventeenCentral.Annular.run V s at ku
  have take : l+k<17:=by omega
  let i : Fin 17:=⟨l+k,take⟩
  have so : q=V.start+i:=by
    rw [show q=_ from id];change (V.start+(l:Fin 17))+(k:Fin 17)=V.start+i
    have add : i=(l:Fin 17)+(k:Fin 17):=by
      have cast := Nat.cast_add (R:=Fin 17) l k
      rw [←cast]
      exact Fin.ext (Nat.mod_eq_of_lt take).symm
    rw [add];abel
  have inSector : holds V s i:=⟨by change l≤l+k;omega,by change l+k<_ ;omega⟩
  have excl (x:Fin 17) (hit:holds V E.marked (x-V.start)) : q≠x:=by
    intro same
    have ix : x-V.start=i:=by rw [←same,so];abel
    rw [ix] at hit
    exact outside ((C.segments i).unique inSector hit)
  have ej:=excl E.origin E.first
  have et:=excl (tip E.origin) E.second
  have inactive:q∉origins D hb:=by simpa [E.sole] using ej
  have prev:q-1∉origins D hb:=by
    intro h;have u:q-1=E.origin:=by simpa [E.sole] using h
    apply et;change q=E.origin+1;rw [←u];abel
  have live:q∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb):=by simp [K11.Classification.SeventeenEleven.Ear.Many.kept,E.sole,et]
  have part:=C.same_fan s i inSector.1 inSector.2
  rw [←so] at part
  have pos:C.frame.side q=Central.Classification.SeventeenCentral.Annular.cell V s:=by simpa only [Central.Classification.SeventeenCentral.Annular.side,Central.Classification.SeventeenCentral.Annular.source,prev,ite_false] using part
  have shell:C.ears.w q=indexAt C p (Central.Classification.SeventeenCentral.Annular.sh t):=by rw [shell_at_pose,←C.bound.fan q live,pos]
  have old:K11.Classification.SeventeenEleven.Ear.Many.ends (origins D hb) q={q,q+1}:=by rw [K11.Classification.SeventeenEleven.Ear.Many.ends,K11.Classification.SeventeenEleven.Ear.Many.next,ite_eq_right inactive];rfl
  have endpoints:=old_endpoints V p j
  have real:=C.ears.actual q live
  rw [old,show ({q,q+1}:Finset (Fin 17))=_ from endpoints,shell] at real
  simp only [Finset.image_insert,Finset.image_singleton,owner_at_pose] at real ⊢
  convert real using 1
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The very same true switch is equidistant from both owners and is
nearest to them among all 29 original disk centers. -/
theorem switch (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ)) (i:Fin 17) :
    ∃ p:Point,sqNorm p=(q:ℝ)^2 ∧ sqDist p (scaled d (ownerAt D hb i))≤1 ∧
      sqDist p (scaled d (ownerAt D hb i))=sqDist p (scaled d (ownerAt D hb (tip i))) ∧
      ∀ k,sqDist p (scaled d (ownerAt D hb i))≤sqDist p (scaled d k):=by
  let j:=finCongr hb.symm i
  have shift {b:Nat} (h:b=17) (v:Fin 17) : cycleNext (finCongr h.symm v)=finCongr h.symm (tip v):=by
    subst b;exact (by decide : ∀ i:Fin 17,cycleNext i=tip i) v
  let x:=switchPoint D.turns j
  obtain ⟨rad,tie,leg⟩:=D.arcs.closed_arcs.switch_incidence M.covering j
  obtain ⟨left,_⟩:=D.arcs.closed_arcs.switch_cells j
  rw [shift hb i] at tie
  refine ⟨vsmul (q:ℝ) x,?_,K11.Classification.SeventeenEleven.Domain.small M cap leg,?_,?_⟩
  · have scale : sqNorm (vsmul (q:ℝ) x)=(q:ℝ)^2*sqNorm x:=by dsimp [sqNorm,vsmul];ring
    rw [scale,show sqNorm x=1 from rad,mul_one]
  · simp only [scaled,sqDist_vsmul];exact congrArg (fun z:ℝ=>(q:ℝ)^2*z) tie
  · intro k;simp only [scaled,sqDist_vsmul];exact mul_le_mul_of_nonneg_left (left.2 k) (sq_nonneg _)

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
