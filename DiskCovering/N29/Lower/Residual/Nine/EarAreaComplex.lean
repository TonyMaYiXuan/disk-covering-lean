module

public import DiskCovering.N29.Lower.Residual.Nine.EarAreaPrice
meta import DiskCovering.N29.Lower.Residual.Nine.EarAreaPrice

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex
open DiskCovering.N29.Lower.Residual.Receiver (outer shell)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (action)
open Bridge.Receiver.BridgeLeaf (Slot nextOwner ownerAt rim17)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows
open scoped BigOperators Classical
noncomputable section

abbrev TList := Vector Triple 26
def vtx (t : TList) (j : Face) (h : Fin 3) := atSite (t.get j) h
def motif (t : TList) (j : Face) := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.vertices (t.get j)
def rimLink (p q : Site) := ∃ i : Slot,p=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O i ∧ q=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O (i+1)
instance (p q) : Decidable (rimLink p q) := by unfold rimLink;infer_instance
def base (t : TList) (j : Face) := decide (∃ k : Fin 3,rimLink (vtx t j k) (vtx t j (k+1)))
def adjacent (t : TList) (k j : Face) (a b : Fin 3) :=
  k≠j ∧ vtx t k a=vtx t j (b+1) ∧ vtx t k (a+1)=vtx t j b
instance (t k j a b) : Decidable (adjacent t k j a b) := by unfold adjacent;infer_instance
def mark (t : TList) : ℕ→Vector Bool 26
 | 0 => Vector.ofFn (base t)
 | n+1 =>
   let prev:=mark t n
   Vector.ofFn fun j => prev.get j || decide (∃ k : Face,prev.get k=true ∧ ∃ a b : Fin 3,adjacent t k j a b)

def shape (w : Slot→ℕ) (t : TList) : Prop :=
  realFaces w t ∧ Function.Injective (motif t) ∧ (∀ j : Face,Function.Injective (vtx t j)) ∧
    ∀ j : Face,(mark t 3).get j=true
instance (w t) : Decidable (shape w t) := by unfold shape;infer_instance

def sourceSite (a : OwnerAction) (v : S) (flip : Bool) (k : Site) : Bridge.Receiver.BridgeLeaf.Window.Site :=
  if h : k.val<17 then Bridge.Receiver.BridgeLeaf.Window.outer (own a ⟨k.val,h⟩)
  else Bridge.Receiver.BridgeLeaf.Window.inner (Bridge.Receiver.BridgeLeaf.Trace.shell (siteTurn v flip ⟨k.val-17,by omega⟩))
private theorem labeled : ∀ a v f,Function.Injective (sourceSite a v f) := by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {marking : Fin n→Rim} {A : PhysicalDiagram d marking r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {P : ShellPatch (positiveOwners d) Q A.labels.1}
variable {hs : P.size=9} {B : Placed A Q hb P hs}

theorem label_inj (K : Canonical B) : Function.Injective K.label := by
  have eq : K.label=B.physical.l∘sourceSite K.action K.read.origin K.read.flip := by
    funext i;unfold DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.label sourceSite
    by_cases h : i.val<17
    · simp only [Function.comp_apply,dite_eq_left h]
      exact (B.physical.rim _).symm
    · simp only [Function.comp_apply,dite_eq_right h,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.s]
  rw [eq];exact B.physical.l.injective.comp (labeled _ _ _)

theorem rim (K : Canonical B) (i : Slot) : edgeDir K.action.1 (K.o i) (K.o (i+1))∈A.labels.2 := by
  rw [(rim17 A hb).2.2]
  refine Finset.mem_image.mpr ⟨side K.action i,Finset.mem_univ _,?_⟩
  have pair := (by decide : ∀ a : OwnerAction,∀ i : Slot,edgeDir a.1 (own a i) (own a (i+1))=
    (side a i,nextOwner (side a i))) K.action i
  have e:=congrArg (Prod.map (ownerAt A hb) (ownerAt A hb)) pair
  cases k : K.action.1 <;> simpa [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.o,edgeDir,k] using e.symm

def f (K : Canonical B) (t : TList) (j : Face) := (motif t j).image K.label
def site (K : Canonical B) (t : TList) (j : Face) (h : Fin 3) := K.label (vtx t j h)

theorem rotated (K : Canonical B) (t : TList) (j : Face) (h : Fin 3) :
    f K t j={site K t j h,site K t j (h+1),site K t j (h+2)} := by
  rcases eq : t.get j with ⟨x,y,z⟩
  fin_cases h <;> simp [f,site,motif,vtx,eq,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.vertices,atSite,Finset.ext_iff,Matrix.cons_val,Fin.add_def] <;> tauto

private theorem complete_dir (K : Canonical B) (t : TList) (T : Orientation A.labels)
    {j : Face} (inj : Function.Injective (vtx t j)) (h : Fin 3)
    (one : Directed T (f K t j) K.action.1 (site K t j h) (site K t j (h+1))) :
    ∀ k : Fin 3,Directed T (f K t j) K.action.1 (site K t j k) (site K t j (k+1)) := by
  have s : Function.Injective (site K t j) := (label_inj K).comp inj
  have distinct := (by decide : ∀ h : Fin 3,h≠h+1 ∧ h≠h+2 ∧ h+1≠h+2) h
  have tri:=rotated K t j h
  have extra:=rotate_dir T (s.ne distinct.1) (s.ne distinct.2.1) (s.ne distinct.2.2) (tri ▸ one)
  rw [←tri] at extra
  intro k
  have cases := (by decide : ∀ h k : Fin 3,k=h ∨ k=h+1 ∨ k=h+2) h k
  rcases cases with x|x|x
  · exact x.symm ▸ one
  · rw [x,(by decide : ∀ h : Fin 3,h+1+1=h+2) h];exact extra.1
  · rw [x,(by decide : ∀ h : Fin 3,h+2+1=h) h];exact extra.2

private theorem rimmed (K : Canonical B) (t : TList) (T : Orientation A.labels) (j : Face) (k : Fin 3)
    (real : f K t j∈A.labels.1) (cut : rimLink (vtx t j k) (vtx t j (k+1))) :
    Directed T (f K t j) K.action.1 (site K t j k) (site K t j (k+1)) := by
  obtain ⟨i,p,q⟩:=cut
  have a : site K t j k=K.o i := by unfold site;rw [p,K.atOwner]
  have b : site K t j (k+1)=K.o (i+1) := by unfold site;rw [q,K.atOwner]
  let z:=site K t j (k+2)
  have tri : f K t j={K.o i,K.o (i+1),z} := by rw [rotated K t j k,a,b]
  have border:=rim K i
  have ne : K.o i≠K.o (i+1) := ((rim17 A hb).1.comp ((by decide : ∀ a : OwnerAction,Function.Injective (own a)) K.action)).ne
    ((by decide : ∀ i : Slot,i≠i+1) i)
  rw [a,b,tri]
  have face : ({K.o i,K.o (i+1),z}:Finset (Fin n))∈A.labels.1 := tri ▸ real
  cases rev : K.action.1
  · exact ⟨face,by simpa [edgeDir,rev] using rim_directed T ne (by simpa [edgeDir,rev] using border) face⟩
  · have face' : ({K.o (i+1),K.o i,z}:Finset (Fin n))∈A.labels.1 := by simpa only [Finset.insert_comm] using face
    have hit:=rim_directed T ne.symm (by simpa [edgeDir,rev] using border) face'
    have eq : (⟨{K.o (i+1),K.o i,z},face'⟩:↥A.labels.1)=⟨{K.o i,K.o (i+1),z},face⟩ :=
      Subtype.ext (Finset.insert_comm _ _ _)
    exact ⟨face,by simpa only [edgeDir,ite_true,eq] using hit⟩

theorem oriented (K : Canonical B) (T : Orientation A.labels) (t : TList) (ok : shape K.w t) :
    ∀ j : Face,∀ k : Fin 3,Directed T (f K t j) K.action.1 (site K t j k) (site K t j (k+1)) := by
  have actual (j : Face) : f K t j∈A.labels.1 := K.faces (ok.1 j)
  have inject : Function.Injective (f K t) := (Finset.image_injective (label_inj K)).comp ok.2.1
  have advance (s : ℕ) (j : Face) (yes : (mark t s).get j=true) :
      ∀ k : Fin 3,Directed T (f K t j) K.action.1 (site K t j k) (site K t j (k+1)) := by
    induction s generalizing j with
    | zero =>
      have H : ∃ k : Fin 3,rimLink (vtx t j k) (vtx t j (k+1)) := of_decide_eq_true (by simpa only [mark,Exact.Certificate.FiniteTable.vector_get_ofFn,base] using yes)
      obtain ⟨k,rim⟩:=H
      exact complete_dir K t T (ok.2.2.1 j) k (rimmed K t T j k (actual j) rim)
    | succ s ih =>
      have H : (mark t s).get j=true ∨ ∃ u : Face,(mark t s).get u=true ∧ ∃ a b : Fin 3,adjacent t u j a b := by
        simpa only [mark,Exact.Certificate.FiniteTable.vector_get_ofFn,Bool.or_eq_true,decide_eq_true_eq] using yes
      rcases H with same|⟨u,earlier,a,b,ne,p,q⟩
      · exact ih j same
      · have prev:=ih u earlier a
        have a' := congrArg K.label p
        have b' := congrArg K.label q
        change site K t u a=site K t j (b+1) at a'
        change site K t u (a+1)=site K t j b at b'
        rw [a',b'] at prev
        have sep := ((label_inj K).comp (ok.2.2.1 j)).ne ((by decide : ∀ b : Fin 3,b+1≠b) b)
        have rotate:=rotated K t j b
        have next:=neighbor_dir T prev (actual j) (inject.ne ne) sep
          (by rw [rotate];simp) (by rw [rotate];simp)
        exact complete_dir K t T (ok.2.2.1 j) b next
  exact fun j => advance 3 j (ok.2.2.2 j)

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex
