module

public import DiskCovering.N29.Lower.B17.Central.Atlas
public import DiskCovering.N29.Lower.B17.K10.HighExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Disk
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Marked K11.Classification.SeventeenEleven.Ear
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {hb : (positiveOwners d).card=17}

def Catalogue (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) : Prop := ∃ (P : ShellPatch (positiveOwners d) Q D.labels.1) (L : Labels D Q P hb),
    P.size=10 ∧ OriginalShellAngles L ∧ required L.faces ∧ ∃ (k : Fin 471) (p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose),DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.agrees L k p ∧ DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.RealizedShape L cover k p ∧
    ∀ x∈Q\shell Q (positiveOwners d) D.labels.1,(neighbors D.labels.1 x).card+(origins D hb).card≤9

theorem original_catalogue (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hb : (positiveOwners d).card=17) (hn : n=29)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (indexed : Indexed D Q hb M.covering) : Catalogue D Q hb M.covering := by
  obtain ⟨R,L,sz,turn,system,h⟩:=indexed
  have deg (x : Fin n) := K10.Classification.SeventeenTen.original_upper D M A P hb hn coarse cap (x:=x)
  rcases h with ⟨k,p,belongs,real⟩|⟨p,eq,all,x,y,ne,xd,yd,ten,four⟩
  · exact ⟨R,L,sz,turn,system,k,p,belongs,real,fun x h=>deg x h⟩
  · have high:=deg x xd
    rw [ten] at high;omega

end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Disk
