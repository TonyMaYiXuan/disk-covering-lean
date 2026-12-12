module

public import DiskCovering.N30.Lower.B17.MarkedEars.Eleven.MarkedElevenFront
public import DiskCovering.N30.Lower.B17.FullStars.FullStarOneRates
public import DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarked

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterWord
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog
open scoped Classical BigOperators

def undo (d:Rings.RingMesh.Motion 11) (j:Rim):Rim:=if d.back then d.start-j else j-d.start
theorem undo_laws (d:Rings.RingMesh.Motion 11) (j:Rim):
    d.site (undo d j)=j ∧ undo d (d.site j)=j:=by
  cases b:d.back <;> simp [Rings.RingMesh.Motion.site,undo,b]

def tip (d:Rings.RingMesh.Motion 11) (w:Rings.RingMesh.Code 11):Fin 3:=
  ⟨if d.back then Rings.RingMesh.advance w 0-2 else 0,by
    have h:=(w.step 0).isLt
    unfold Rings.RingMesh.advance;split <;> omega⟩

def read (d:Rings.RingMesh.Motion 11) (w:Rings.RingMesh.Code 11):Whole.Eleven.ElevenWord.Code:=
  ⟨fun j=>w.step (undo d j),some (d.site 0,tip d w)⟩

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (p:Placement) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
local notation "U" => Unmarked.ZeroTaxOriginal.motion p

/-- The unique actual two-step port determines the ear location and offset in the
central model's frame, including the final slot when that frame is reflected. -/
theorem original (hm:M.diagram.m=30) (hb:M.diagram.B=17) (one:ears D=1) (q:Rings.RingMesh.Motion 11)
    (w:Rings.RingMesh.Code 11) (H:Rings.RingMesh.Synchronized M P hk q whole w) (rooted:w.ear=some (0,0)):
    Whole.Eleven.ElevenWord.Synchronized M P hk p whole (read (DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative U q) w):=by
  let d:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative U q
  obtain ⟨v,V⟩:=Whole.Eleven.ElevenWord.physical M P hk p whole hm hb one.le
  have atSite (j:Rim):Rings.RingMesh.receiver hk q (undo d j)=Whole.Eleven.ElevenWord.receiver hk p j:=by
    change (q.site (undo d j)).cast hk.symm=(((Unmarked.ZeroTaxOriginal.motion p).site) j).cast hk.symm
    rw [DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relabel U q,show (DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative U q).site (undo d j)=j from (undo_laws d j).1]
  have step (j:Rim):v.step j=w.step (undo d j):=by
    apply Fin.ext
    change Whole.Eleven.ElevenWord.advance v j=Rings.RingMesh.advance w (undo d j)
    rw [V.steps,H.steps,atSite]
  have present:v.ear.isSome.toNat=1:=V.flag.trans one
  have has:∃m,v.ear=some m:=by cases e:v.ear <;> simp_all
  obtain ⟨⟨j,t⟩,et⟩:=has
  obtain ⟨_,u,pu,recv,slot⟩:=V.location j t et
  obtain ⟨short,z,pz,first,off⟩:=H.location 0 0 rooted
  have eq:z=u:=Finset.singleton_inj.mp (pz.symm.trans pu)
  subst z
  have jEq:j=d.site 0:=by
    apply p.rimEquiv.injective
    simp only [Whole.Eleven.ElevenCatalog.site_equiv]
    have sites:=congrArg (fun i:Fin P.size=>i.cast hk) (recv.symm.trans first)
    change p.site j=q.site 0 at sites
    exact sites.trans (DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relabel U q 0)
  have w0:Whole.Eleven.ElevenWord.advance v j=Rings.RingMesh.advance w 0:=by
    have h:=congrArg Fin.val (step j)
    simpa only [jEq,(undo_laws d 0).2,Whole.Eleven.ElevenWord.advance,Rings.RingMesh.advance] using h
  have room:u.2.val+2≤Rings.RingMesh.advance w 0:=by
    have lw:B15.PositiveCells.ShellFan.width M P whole u.1=Rings.RingMesh.widthAt w 0:=by rw [first,←H.widths]
    have l:=lt_of_lt_of_eq u.2.isLt lw
    simp only [Rings.RingMesh.widthAt,Rings.RingMesh.fee,rooted,ite_true] at l
    omega
  have offset:t=tip d w:=by
    apply Fin.ext
    rw [w0] at slot
    change (if q.back then Rings.RingMesh.advance w 0-2-u.2.val else u.2.val)=0 at off
    cases a:p.back <;> cases b:q.back <;>
      simp only [d,DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative,Unmarked.ZeroTaxOriginal.motion,tip,a,b,Bool.false_eq_true,ite_false,
        ite_true,Bool.xor_false,Bool.xor_true,Bool.not_true,Bool.not_false] at slot off ⊢ <;> omega
  have eq:v=read d w:=by
    cases v with
    | mk steps ear=>
      change ∀i,steps i=w.step (undo d i) at step
      have h:=funext step
      have flag:ear=some (d.site 0,tip d w):=by simpa only [jEq,offset] using et
      simp [read,h,flag]
  exact eq ▸ V

end
end DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterWord
