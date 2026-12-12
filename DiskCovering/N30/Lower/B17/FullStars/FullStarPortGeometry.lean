module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarPort

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarPort
open DiskCovering.Geometry.Basic (cross)
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenWord Whole.Eleven.ElevenNumbering
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs Classification.BoundaryFacePrices DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical BigOperators
noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (hb:M.diagram.B=17) (p:Placement)
variable (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
local notation "I" => ownerIndex M P hk hb p
local notation "E" => edgeIndex M P hk hb p

def first (a:Fin 17):Fin M.diagram.B:=if p.back then E (a+1) else E a

theorem forward (a:Fin 17):N D (I a)=I (if p.back then a-1 else a+1):=by
  cases b:p.back
  · simpa [edgeIndex,b] using originalStep M P hk hb p a
  · simpa [edgeIndex,b] using originalStep M P hk hb p (a-1)

theorem simple_ends (a:Fin 17):
    (I a=E a ∨ I a=N D (E a)) ∧ (I (a+1)=E a ∨ I (a+1)=N D (E a)):=by
  have n:=originalStep M P hk hb p a
  cases b:p.back <;> simp [edgeIndex,b] at n ⊢ <;> tauto

theorem double_ends (a:Fin 17):
    let j:=first M P hk hb p a
    (if p.back then I (a+2) else I a)=j ∧
    (if p.back then I a else I (a+2))=N D (N D j) ∧
    ((E a=j ∧ E (a+1)=N D j) ∨ (E (a+1)=j ∧ E a=N D j)):=by
  have step:=forward M P hk hb p
  have f (a:Fin 17):a+1+1=a+2:=by abel
  cases b:p.back
  · simp [first,edgeIndex,b,step,f]
  · simp [first,edgeIndex,b,step,f,show ∀a:Fin 17,a+2-1=a+1 from by decide +kernel]

theorem ordinary_face {w:Code} (H:Synchronized M P hk p whole w) (few:ears D≤1)
    (z:Outer w) (step:stop w z=start w z+1):
    face D (E (start w z))=(actual M P hk p whole H z).val:=by
  let u:=outerPort M P hk p whole H z.1 z.2
  obtain ⟨l,r⟩:=endpoints M P hk hb p whole H few z
  rw [step] at l r
  have hl:left M P whole u.1 u.2=E (start w z):=l
  have hr:right M P whole u.1 u.2=N D (E (start w z)):=
    r.trans (originalStep M P hk hb p _).symm
  rcases jump_shape M P whole few u.1 u.2 with ⟨_,_,same⟩|⟨_,bad,_⟩
  · change face D (E (start w z))=atom M P whole u.1 u.2
    simpa only [←hl] using same
  · rw [hl,hr] at bad
    exact (next_ne D _ bad).elim

theorem cut_face {w:Code} (H:Synchronized M P hk p whole w) (few:ears D≤1)
    (z:Outer w) (step:stop w z=start w z+2):
    Ear D (actual M P hk p whole H z).val (first M P hk hb p (start w z)):=by
  let u:=outerPort M P hk p whole H z.1 z.2
  obtain ⟨l,r⟩:=endpoints M P hk hb p whole H few z
  rw [step] at l r
  let i:=first M P hk hb p (start w z)
  have geom:=double_ends M P hk hb p (start w z)
  have cross (a b:Fin 17):I (if p.back then a else b)=(if p.back then I a else I b):=by cases p.back <;> rfl
  rw [cross] at l r
  have li:left M P whole u.1 u.2=i:=l.trans geom.1
  have ri:right M P whole u.1 u.2=N D (N D i):=r.trans geom.2.1
  rcases jump_shape M P whole few u.1 u.2 with ⟨_,bad,_⟩|⟨_,_,real⟩
  · rw [li,ri] at bad;exact (next_ne D _ bad.symm).elim
  · change Ear D (atom M P whole u.1 u.2) i
    exact li ▸ real

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarPort
