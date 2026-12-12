module

public import DiskCovering.N29.Lower.B17.Central.NetworkExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch diskEdges ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network
open scoped Classical
noncomputable section
abbrev ShellSlot:=Fin 10
structure Frame where
  side : Slot→ShellSlot
  port : ShellSlot→Slot

def o (i : Slot) : Fin 29:=Fin.castAdd 12 i
def inner (j : Fin 12) : Fin 29:=Fin.natAdd 17 j
def sh (j : ShellSlot) : Fin 29:=inner (Fin.castAdd 2 j)
def low (S : Finset Slot) (F : Frame) (i : Slot) : Finset (Fin 29) :=
  insert (sh (F.side i)) ((K11.Classification.SeventeenEleven.Ear.Many.ends S i).image o)
def outer (S : Finset Slot) (F : Frame) (i : Slot) : Finset (Fin 29) :=
  if i∈S then (start i).image o else if i-1∈S then low S F (i-1) else low S F i
def seam (F : Frame) (j : ShellSlot) : Finset (Fin 29) := {sh j,sh (j+1),o (F.port j)}
def core (k : Fin 471) (p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose) (j : Fin 12) := (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.faceAt k j).image (inner ∘ DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.permute p)
def rows (S : Finset Slot) (F : Frame) (k : Fin 471) (p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose) :=
  DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.select (outer S F) (seam F) (core k p)

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}

structure Bound (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (size : P.size=10) (F : Frame) : Prop where
  fan : ∀ i∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb),P.vertices (finCongr size.symm (F.side i))=E.w i
  link : ∀ j,P.supporter (finCongr size.symm j)=ownerAt D hb (F.port j)

theorem from_original (P : ShellPatch (positiveOwners d) Q D.labels.1) (size : P.size=10)
    (full : Q=Finset.univ\positiveOwners d) (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) : ∃ F : Frame, Bound E P size F := by
  let S:=origins D hb
  let K:=K11.Classification.SeventeenEleven.Ear.Many.kept S
  have owns (i : Slot) : ownerAt D hb i∈positiveOwners d:=(rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have fit (i : Slot) : ∃ j : ShellSlot,i∈K → P.vertices (finCongr size.symm j)=E.w i := by
    by_cases kept : i∈K
    · let a:=E.w i;let u:=ownerAt D hb i
      have ao : a∉positiveOwners d:=E.non i kept
      have aq : a∈Q:=by rw [full];exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ao⟩
      let f:=K11.Classification.SeventeenEleven.Ear.Many.face E i
      have am : a∈f:=Finset.mem_insert_self _ _
      have um : u∈f:=Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _))
      have ne : a≠u:=fun e=>ao (e.symm ▸ owns i)
      have nbr:=adjacent_of_face (E.actual i kept) ne am um
      have on : a∈shell Q (positiveOwners d) D.labels.1:=Finset.mem_filter.mpr ⟨aq,u,owns i,mem_neighbors.mp nbr⟩
      have member : a ∈ ownerShell Q (positiveOwners d) (diskEdges D.labels.1) := on
      rw [←P.vertex_set] at member
      obtain ⟨j,_,id⟩ := Finset.mem_image.mp member
      exact ⟨finCongr size j,fun _=>by simpa [a] using id⟩
    · exact ⟨0,fun m=>(kept m).elim⟩
  choose s hs using fit
  have ports (j : ShellSlot) : ∃ i : Slot,P.supporter (finCongr size.symm j)=ownerAt D hb i := by
    have h:=P.genuine_owner (finCongr size.symm j)
    have inImage := (congrArg (fun (s : Finset (Fin n)) => P.supporter (finCongr size.symm j) ∈ s)
      (rim17 D hb).2.1.symm).mp h
    obtain ⟨i,_,id⟩ := Finset.mem_image.mp inImage
    exact ⟨i,id.symm⟩
  choose port hp using ports
  exact ⟨⟨s,port⟩,hs,hp⟩

theorem mapped (P : ShellPatch (positiveOwners d) Q D.labels.1) (sz : P.size=10)
    (L : Labels D Q P hb) (E : K11.Classification.SeventeenEleven.Ear.Many.Packet D hb) (F : Frame) (B : Bound E P sz F)
    (k : Fin 471) (p : DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.Pose) (j : Fin 39) :
    (rows (origins D hb) F k p j).map L.centers=DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.faces E L sz k p j := by
  let S:=origins D hb
  have shellId (v : ShellSlot) : L.centers (sh v)=P.vertices (finCongr sz.symm v) := by
    rw [sh,inner,L.inner_at]
    exact L.shell_at (finCongr sz.symm v)
  have ownerId (i : Slot) : L.centers (o i)=ownerAt D hb i:=L.owner_at i
  have next (v : ShellSlot) : finRotate P.size (finCongr sz.symm v)=finCongr sz.symm (v+1) := by
    have H {m : ℕ} (h : m=10) (i : ShellSlot) :
        finRotate m (finCongr h.symm i)=finCongr h.symm (i+1) := by subst m;exact (by decide : ∀ i : ShellSlot,finRotate 10 i=i+1) i
    exact H sz v
  have lowId (i : Slot) (mem : i∈K11.Classification.SeventeenEleven.Ear.Many.kept S) : (low S F i).map L.centers=K11.Classification.SeventeenEleven.Ear.Many.face E i := by
    rw [low,K11.Classification.SeventeenEleven.Ear.Many.face,Finset.map_insert,shellId,B.fan i mem,Finset.map_eq_image,Finset.image_image]
    simp only [S,Function.comp_def,ownerId]
  have outerId (i : Slot) : (outer S F i).map L.centers=DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.outer E i := by
    dsimp only [S]
    by_cases a : i∈origins D hb
    · simp only [outer,DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.outer,ite_eq_left a,triangle,Finset.map_eq_image,ownerId,Finset.image_insert,Finset.image_singleton,start]
    by_cases b : i-1∈origins D hb
    · simpa only [outer,DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.outer,ite_eq_right a,ite_eq_left b,S] using lowId _ (K11.Classification.SeventeenEleven.Ear.Many.starts_kept D hb b)
    · have kept : i∈K11.Classification.SeventeenEleven.Ear.Many.kept S:=by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
        rintro hm;obtain ⟨j,js,rfl⟩:=Finset.mem_image.mp hm
        have id : tip j-1=j:=(by decide : ∀ j : Slot,tip j-1=j) j
        exact b (id.symm ▸ js)
      simpa only [outer,DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.outer,ite_eq_right a,ite_eq_right b,S] using lowId _ kept
  have seamId (v : ShellSlot) : (seam F v).map L.centers=DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.shellFace P sz v := by
    simp only [seam,DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.shellFace,Finset.map_insert,Finset.map_singleton,shellId,ownerId,next,B.link]
  have coreId (v : Fin 12) : (core k p v).map L.centers=DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.central L k p v := by
    simp only [core,DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.central,DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.sites,DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.embedding,Finset.map_eq_image,
      Finset.image_image,Function.comp_def,inner,L.inner_at]
    rfl
  unfold rows DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.faces DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Network.select
  split
  · exact outerId _
  · split
    · exact seamId _
    · exact coreId _

end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
