module

public import DiskCovering.N29.Lower.B16.Ear.Ten334Word
meta import DiskCovering.N29.Lower.B16.Ear.Ten334Word

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore
open Ear.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore (Face V Word cards fits pattern separate source_words)
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim onBlock)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators

abbrev Inner := Fin 13
def coreRow (f : Fin 14) : Face:=⟨f.val,by omega⟩
def rimRowId (j : Fin 10) : Face:=⟨14+j.val,by omega⟩
def sh (j : Fin 10) : Inner:=⟨j.val,by omega⟩
def dd (j : Fin 3) : Inner:=⟨10+j.val,by omega⟩
def lift (x : Inner) : V:=⟨x.val,by omega⟩
def supp (j : Fin 10) : V:=⟨13+j.val,by omega⟩
def raw (f : Face) : Finset V := let t:=cards.get f; {t.1,t.2.1,t.2.2}
def coreSet (f : Fin 14) : Finset Inner:=Finset.univ.filter (fun x=>lift x∈raw (coreRow f))

theorem table_format : Function.Injective coreSet ∧
    (∀ f,(coreSet f).image lift=raw (coreRow f)) ∧
    (∀ j,raw (rimRowId j)={lift (sh j),lift (sh (j+1)),supp j}) ∧
    (∀ f,(∃ j,coreSet f={sh j,sh (j+1),dd (pattern.get j)}) ∨
      (∃ j,pattern.get (j-1)≠pattern.get j ∧ coreSet f={sh j,dd (pattern.get (j-1)),dd (pattern.get j)}) ∨
      coreSet f={dd 0,dd 1,dd 2}):=by
  unfold Function.Injective;native_decide

open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r}

structure CommonPlacement {n:ℕ} (F:FaceSet n) (v:Fin 10↪Fin n) (sites:Fin 3↪Fin n) where
  shift : Fin 10
  perm : Fin 3↪Fin 3
  lab : Inner↪Fin n
  shell : ∀ j,lab (sh j)=v (shift+j)
  deep : ∀ j,lab (dd j)=sites (perm j)
  faces : Finset.univ.image (fun f=>(coreSet f).image lab)=F

theorem matched_of_tour (v:Fin 10↪Fin n) (sites:Fin 3↪Fin n) (w:Word)
    (dis:∀ j t,v j≠sites t) (side:∀ j,({v j,v (j+1),sites (w j)}:Finset (Fin n))∈onBlock D.labels.1 Q)
    (sizes:fits w) (turns:separate w) (inner:∀ c,sites c∈Q)
    (clique:∀ a b,a≠b→sites b∈neighbors D.labels.1 (sites a))
    (card:(onBlock D.labels.1 Q).card=14):Nonempty (CommonPlacement (onBlock D.labels.1 Q) v sites):=by
  have src:=source_words w (decide_eq_true ⟨sizes,turns⟩)
  obtain ⟨s,_,first⟩:=List.any_eq_true.mp src
  obtain ⟨a,_,second⟩:=List.any_eq_true.mp first
  obtain ⟨b,_,third⟩:=List.any_eq_true.mp second
  obtain ⟨c,_,found⟩:=List.any_eq_true.mp third
  obtain ⟨ab,ac,bc,agree⟩:=of_decide_eq_true found
  let u : Fin 3→Fin 3:=![a,b,c]
  have ui : Function.Injective u:=by intro j k eq;fin_cases j <;> fin_cases k <;> simp [u,ab,ac,bc,ab.symm,ac.symm,bc.symm] at eq ⊢
  let name (x : Inner) : Fin n:=if h:x.val<10 then v (s+⟨x.val,h⟩) else sites (u ⟨x.val-10,by omega⟩)
  have shv (j : Fin 10) : name (sh j)=v (s+j):=by simp [name,sh,j.isLt]
  have dp (j : Fin 3) : name (dd j)=sites (u j):=by simp [name,dd]
  have ids : ∀ x : Inner,(∃ j,x=sh j) ∨ ∃ j,x=dd j:=by native_decide
  have inj : Function.Injective name:=by
    intro x y eq
    rcases ids x with ⟨z,rfl⟩|⟨z,rfl⟩ <;> rcases ids y with ⟨t,rfl⟩|⟨t,rfl⟩
    · rw [shv,shv] at eq;exact congrArg sh ((Equiv.addLeft s).injective (v.injective eq))
    · rw [shv,dp] at eq;exact ((dis _ _) eq).elim
    · rw [dp,shv] at eq;exact ((dis _ _) eq.symm).elim
    · rw [dp,dp] at eq;exact congrArg dd (ui (sites.injective eq))
  let lab : Inner↪Fin n:=⟨name,inj⟩
  let C:=onBlock D.labels.1 Q
  have shellSide (j : Fin 10) : ({name (sh j),name (sh (j+1)),name (dd (pattern.get j))}:Finset (Fin n))∈C:=by
    have word : w (s+j)=u (pattern.get j) := agree j
    rw [shv,shv,dp,←word]
    simpa only [add_assoc] using side (s+j)
  have adjacent (j : Fin 10) (k : Fin 3) (h : k=pattern.get (j-1) ∨ k=pattern.get j) :
      name (dd k)∈neighbors D.labels.1 (name (sh j)):=by
    have diff : name (sh j)≠name (dd k):=by rw [shv,dp];exact dis _ _
    rcases h with rfl|rfl
    · have old:=(Finset.mem_filter.mp (shellSide (j-1))).1
      rw [sub_add_cancel] at old
      exact adjacent_of_face old diff (by simp) (by simp)
    · exact adjacent_of_face (Finset.mem_filter.mp (shellSide j)).1 diff (by simp) (by simp)
  have deepQ (j : Fin 3):name (dd j)∈Q:=(dp j).symm ▸ inner (u j)
  have shellQ (j : Fin 10) : name (sh j)∈Q:=(Finset.mem_filter.mp (shellSide j)).2 (by simp)
  have deeplink {j k : Fin 3} (ne:j≠k) : name (dd k)∈neighbors D.labels.1 (name (dd j)):=by
    rw [dp,dp];exact clique _ _ (ui.ne ne)
  have real (f : Fin 14) : (coreSet f).image lab∈C:=by
    change (coreSet f).image name∈C
    rcases table_format.2.2.2 f with ⟨j,eq⟩|⟨j,dif,eq⟩|eq
    · rw [eq];simpa only [Finset.image_insert,Finset.image_singleton] using shellSide j
    · rw [eq];simp only [Finset.image_insert,Finset.image_singleton]
      exact Finset.mem_filter.mpr ⟨original_three D (adjacent j _ (Or.inl rfl)) (deeplink dif)
        (neighbor_symm (adjacent j _ (Or.inr rfl))),by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨shellQ j,deepQ _,deepQ _⟩⟩
    · rw [eq];simp only [Finset.image_insert,Finset.image_singleton]
      exact Finset.mem_filter.mpr ⟨original_three D (deeplink (by decide : (0:Fin 3)≠1))
        (deeplink (by decide : (1:Fin 3)≠2)) (deeplink (by decide : (2:Fin 3)≠0)),by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨deepQ _,deepQ _,deepQ _⟩⟩
  have fi : Function.Injective (fun f=>(coreSet f).image lab):=(Finset.image_injective lab.injective).comp table_format.1
  exact ⟨⟨s,⟨u,ui⟩,lab,shv,dp,Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr (fun f _=>real f)) (by rw [Finset.card_image_of_injective _ fi,card];simp)⟩⟩
end
end DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore
