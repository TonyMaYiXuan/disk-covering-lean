module

public import DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapMarket
meta import DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapMarket

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapField
open Rings.RingMesh DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapMarket DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket Unmarked.ZeroTaxAtlas Unmarked.ZeroTaxPhysical
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.B17.BareCollar
open scoped Classical BigOperators
variable {k : Nat} [NeZero k]

theorem cap_mem {fs : Cells} {s : Motion k} {j : Nat} (hit : j∈tipPositions fs s) :
    shellCell s j∈fs:=by
  obtain ⟨a,_,atA⟩:=List.mem_filterMap.mp hit
  split at atA
  next h=>exact Option.some.inj atA ▸ h
  next=>contradiction

theorem in_bank {cs : List Price} {ix : Nat} {r : Price} (h:cs.toArray[ix]?=some r) : r∈cs:=by
  exact List.mem_of_getElem? (by simpa using h)

theorem from_tip {v : List Nat} {bank : Prices} {b h : ℚ} {j : Nat}
    (hit:j∈(prepare (k:=k) bank b h v).tips) :
    ∃ (i : Nat), ∃ r,bank.tips[i]?=some r ∧ r.tip=j+1 ∧ DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.fits (digits (k:=k) v) r=true ∧
      (r.baseTax:ℚ)/r.taxUnit≤b ∧ (r.collarTax:ℚ)/r.taxUnit≤h:=by
  obtain ⟨i,atI,step⟩:=List.mem_filterMap.mp hit
  have fits:=(List.mem_filter.mp atI).2
  cases row:bank.tips[i]? with
  | none=>simp [row] at step
  | some r=>
    rw [row] at step
    dsimp only [Bind.bind,Option.bind,Pure.pure] at step
    split at step
    next charges=>
      have eq:=Option.some.inj step
      exact ⟨i,r,row,by omega,by simpa only [row,Option.any_some] using fits,charges.2⟩
    next=>contradiction

theorem from_short {v : List Nat} {bank : Prices} {b h : ℚ}
    (hit:(prepare (k:=k) bank b h v).wordPass=true) :
    ∃ (i : Nat), ∃ r,bank.short[i]?=some r ∧ DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.fits (digits (k:=k) v) r=true:=by
  let req:=(bank.direct.getD v []).filter fun i=>bank.short[i]?.any (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.fits (digits (k:=k) v))
  change (!req.isEmpty)=true at hit
  cases result:req with
  | nil=>simp [result] at hit
  | cons i rest=>
    have member:i∈req:=result ▸ List.mem_cons_self
    have yes:=(List.mem_filter.mp member).2
    cases a:bank.short[i]? with
    | none=>simp [a] at yes
    | some r=>exact ⟨i,r,a,by simpa only [a,Option.any_some] using yes⟩

theorem refl_eq (w : Code k) (tag:w.ear=some (0,0)) (eq:twoWays w=true) : DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.reflect w=w:=by
  have same:=of_decide_eq_true eq
  cases w with
  | mk st e=>
    change e=some (0,0) at tag;subst e
    exact congrArg (fun f : Fin k→Fin 4=>Rings.RingMesh.Code.mk f (some (0,0))) (funext fun j=>(same j).symm)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=k)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
variable (p : Motion k) {fs : Cells} {inside : Fin 13→Fin M.diagram.m} (N : Network M P hk p fs inside)
local notation "D" => M.diagram

include hm hb whole N in
theorem closed (sz:k=10 ∨ k=11) (S : Classification.OriginalShape.Shape M P) (ear : ears D=1)
    (low : ∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    (cs ts : {rs : List Price // rs.all (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.check k)=true}) (fsRows : List Price)
    (shorts : cs.val.all (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.plain (k:=k))=true)
    (tips : ts.val.all (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.geometry (k:=k))=true)
    (atlas : TrueAtlas k fs) (caps : (shellCaps k fs).Nonempty)
    (w : Code k) (q : Motion k) (sync : Synchronized M P hk q whole w) (tag : w.ear=some (0,0))
    (bound : ∀j,advance w j≤2) (at0 : advance w 0=2) (normal : canonical w=true)
    (ready : DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapMarket.check (k:=k) (book cs.val ts.val fsRows) fs=true) : False:=by
  let bank:=book cs.val ts.val fsRows
  let s:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative p q
  have sites:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relabel p q
  have limit:k≤13:=by omega
  have taxes:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedJointLimit.eligible M P hk hm hb whole S ear p N atlas limit
  have record:fs.card=24-k:=by
    by_contra bad
    simp [DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapMarket.check,bad] at ready
  have deg:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.deep_rules M P hk hm hb whole p N S record sz ear q s sites w sync
  have good:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.rules M P hk hm hb whole p N S record limit q s sites w sync low
  have mesh:=Rings.RingMesh.mesh M P hk hb q whole sync ear.le
  let b:=debit (bare (find k fs)).val
  let h:=joint (find k fs)
  let v:=spelling w
  have wm:v∈domain k:=in_domain w tag sync.total bound at0 normal
  have vw:digits v=w:=decode_spelling tag
  have cond : (shellCaps k fs).Nonempty ∧ licit k fs ∧ joint (find k fs)<277/100 := ⟨caps,deg,taxes⟩
  have pass : (Unmarked.ZeroMarket.rotations k).all (checkFrame bank fs b h ((domain k).map (prepare bank b h)))=true:=by
    simpa only [DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapMarket.check,ne_eq,record,not_true_eq_false,ite_false,ite_eq_left cond] using ready
  have frame:=List.all_eq_true.mp pass s (frames s)
  have checked:=List.all_eq_true.mp frame (prepare bank b h v) (List.mem_map_of_mem wm)
  let tr:=DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFrames.faces fs s (DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFrames.best fs s)
  have ways:=Bool.or_eq_true_iff.mp checked
  rcases ways with general|full
  · rcases Bool.or_eq_true_iff.mp general with first|impossible
    · rcases Bool.or_eq_true_iff.mp first with sh|ti
      · obtain ⟨i,r,idx,same⟩:=from_short sh
        have mem:r∈cs.val:=in_bank idx
        have forbidden:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.forbidden M P hk hm hb whole sz S ear low cs shorts q w mesh
        have yes:DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarWords.accepts cs.val w=true:=List.any_eq_true.mpr ⟨r,mem,vw ▸ same⟩
        simp [yes] at forbidden
      · obtain ⟨j,jm,used⟩:=List.any_eq_true.mp ti
        obtain ⟨i,r,ri,tip,same,base,collar⟩:=from_tip jm
        have mem:r∈ts.val:=in_bank ri
        have price:=vw ▸ same
        have forbid (u a : Motion k) (mapU : ∀j,u.site j=p.site (a.site j))
            (net : Mesh M P hk hb u w) (atJ:j∈tipPositions fs a) : False:=by
          have hit : DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket.accepted ts.val fs a w=true:=by
            apply List.any_eq_true.mpr
            refine ⟨r,mem,Bool.and_eq_true_iff.mpr ⟨price,decide_eq_true ?_⟩⟩
            refine ⟨Or.inr ?_,base,collar⟩
            simpa only [tip,Nat.add_sub_cancel] using cap_mem atJ
          have no:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket.forbidden M P hk hm hb whole sz S ear low ts tips p a u mapU N atlas w net
          simp [hit] at no
        rcases Bool.or_eq_true_iff.mp used with std|reverse
        · exact forbid q s sites mesh (List.contains_iff_mem.mp std)
        · obtain ⟨symm,hit⟩:=Bool.and_eq_true_iff.mp reverse
          have sameWord:=refl_eq w tag (vw ▸ symm)
          have other:Mesh M P hk hb (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip q) w:=sameWord ▸
            (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.original M P hk hm hb whole ear q w tag sync at0).2
          exact forbid (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip q) (DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.flip s)
            (fun j=>by rw [DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.site_flip,DiskCovering.N30.Lower.B17.MarkedEars.MarkedReverse.site_flip,sites]) other (List.contains_iff_mem.mp hit)
    · have yes:decide (DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.feasible fs s (digits v))=true:=decide_eq_true (vw.symm ▸ good)
      change (!decide (DiskCovering.N30.Lower.B17.MarkedEars.MarkedDegree.feasible fs s (digits v)))=true at impossible
      rw [yes] at impossible
      exact Bool.noConfusion impossible
  · obtain ⟨i,_,chosen⟩:=List.any_eq_true.mp full
    cases row:bank.full[i]? with
    | none=>simp [row] at chosen
    | some r=>
      have hcode : (prepare bank b h v).code = w := vw
      have priced:DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFrames.offered tr fs w r=true:=by
        simpa only [row,Option.any_some,hcode,DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFrames.offered,b,h,tr] using chosen
      exact DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFrames.physical M P hk hm hb whole sz S ear low p q s sites N atlas
        (DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapFrames.best fs s) w mesh r priced

end
end DiskCovering.N30.Lower.B17.MarkedEars.Caps.MarkedCapField
