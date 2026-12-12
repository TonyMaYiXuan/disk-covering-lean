module

public import DiskCovering.N29.Lower.B15.Four.CutLinks
public import DiskCovering.N29.Lower.B18.TwoFans

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim onBlock positiveOwners)
open Geometry.Basic (cross)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin 10→Fin n}

def DeepConnected (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) :=
  let Z:=Q \ shell Q (positiveOwners d) D.labels.1
  ∀ good : Fin n→Prop,(∀ x∈Z,∀ y∈Z,y∈neighbors D.labels.1 x → good x → good y) →
    ∀ x∈Z,good x → ∀ y∈Z,good y

theorem deep_connected (A : Autonomous d mark r D.labels Q) (attach : n<(positiveOwners d).card+Q.card+4)
    (complete : Q∪positiveOwners d=Finset.univ)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (base : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Chord.OnlyEars D Q v) (trim : Trimmed D Q v) : DeepConnected D Q := by
  let F:=onBlock D.labels.1 Q
  let S:=shell Q (positiveOwners d) D.labels.1
  let Z:=Q\S
  intro good cross x xZ seed y yZ
  let settled (f : Finset (Fin n)):=∀ z∈f,z∈Z → good z
  let paint (f : Finset (Fin n)):=settled f ∧ (f⊆S → ∀ g∈F,Share f g → settled g)
  have take {f} (fF : f∈F) {u} (uf : u∈f) (uz : u∈Z) (win : good u) : settled f := by
    intro z zf zz
    by_cases eq : z=u
    · exact eq.symm ▸ win
    exact cross u uz z zz (adjacent_of_face (Finset.mem_filter.mp fF).1 (Ne.symm eq) uf zf) win
  have empty {f} (all : f⊆S) : settled f:=fun z zf zz=>((Finset.mem_sdiff.mp zz).2 (all zf)).elim
  have incident {u} (uz : u∈Z) : ∃ f∈F,u∈f := by
    obtain ⟨lo,cnt⟩:=block_degree D A complete uz
    change (F.filter (fun f => u ∈ f)).card = (neighbors D.labels.1 u).card at cnt
    obtain ⟨f,fm⟩:=Finset.card_pos.mp (by omega : 0<(F.filter (fun f=>u∈f)).card)
    exact ⟨f,(Finset.mem_filter.mp fm).1,(Finset.mem_filter.mp fm).2⟩
  have step (f) (ff : f∈F) (g) (gg : g∈F) (share : Share f g) (q : paint f) : paint g := by
    by_cases eq : f=g
    · exact eq ▸ q
    by_cases ge : g⊆S
    · refine ⟨empty ge,?_⟩
      intro _ h hh reach
      by_cases same : g=h
      · exact empty (same ▸ ge)
      have id:=ear_leaf A L gg ff hh trim.1 ge (Ne.symm eq) same (Share.symm share) reach
      exact id ▸ q.1
    · refine ⟨?_,fun bad=>(ge bad).elim⟩
      by_cases fe : f⊆S
      · exact q.2 fe g gg share
      obtain ⟨z,zz,zf,zg⟩:=kept_link A L base ff gg eq fe ge share
      exact take gg zg zz (q.1 z zf zz)
  obtain ⟨f,fF,xf⟩:=incident xZ
  obtain ⟨g,gF,yg⟩:=incident yZ
  have init : paint f:=⟨take fF xf xZ seed,fun all=>((Finset.mem_sdiff.mp xZ).2 (all xf)).elim⟩
  exact (propagate A attach paint step fF gF init).1 y yg yZ

theorem original_deep {m : ℕ} {v o : Fin m→Fin n}
    (A : Autonomous d mark r D.labels Q) (hn : n=29) (hb : (positiveOwners d).card=15) (hq : Q.card=14)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (ears : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Chord.Actual D Q v) (trim : Actual D Q v) (size : m=10) : DeepConnected D Q := by
  subst m
  have complete : Q∪positiveOwners d=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_union_of_disjoint A.nonowners,hq,hb,Finset.card_univ,Fintype.card_fin,hn])
  exact deep_connected A (by omega) complete L (ears rfl) (trim rfl)

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.EarRemoval
