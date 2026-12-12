module

public import DiskCovering.N29.Lower.B17.K10.Single.SevenLaws

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Cash
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot sqNorm vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OriginalArea B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Central.Classification.SeventeenCentral Zero.Classification.SeventeenTen.FanLength.ZeroSource K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Geometry.Basic.OrthogonalPhase DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf
open scoped Classical BigOperators
noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r} {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv}
def provider (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (j:Slot):=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j
def stationSite (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (j:Slot):=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster.sites C (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j)
private theorem rho_scaled (i : Fin n) : B17Unit22.SecondFrontier.rho d i = scaled d i := by
  have qeq : B17Unit22.DeepCircle.Q = (B18.Classification.Eighteen.Chord.q : ℝ) := by
    norm_num [B17Unit22.DeepCircle.Q,B18.Classification.Eighteen.Chord.q]
  rw [B17Unit22.SecondFrontier.rho,scaled,qeq]

theorem raw_provider (W:Drawn C) (j:Slot):
    W.V (ownerNode j)=Geometry.Basic.OrthogonalPhase.reflected W.direction (scaled d (provider C j)):=by
  rw [W.raw _ (lt_trans (node_index.1 j).1 (by decide)),(original_sites C).1,rho_scaled];rfl
theorem raw_station (W:Drawn C) (j:Slot):
    W.V (shellNode j)=Geometry.Basic.OrthogonalPhase.reflected W.direction (scaled d (stationSite C j)):=by
  change W.V (coreNode (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j))=_;rw [deep_nodes];rfl
theorem pushed (W:Drawn C) (i:Base) (hi:i.val<22):
    W.V i=Geometry.Basic.OrthogonalPhase.reflected W.direction (scaled d (label C i)):=by simpa only [rho_scaled] using W.raw i hi

def outside (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (j:Slot):Trio (Fin n):=(stationSite C j,provider C (j-1),provider C j)
theorem outside_real (j:Slot) (trueFace:Contact C j):verts (outside C j)∈D.labels.1:=by
  have original:=trueFace.1
  have eq:indexAt C C.pose (Central.Classification.SeventeenCentral.Annular.sh j)=stationSite C j:=center_at_pose C C.pose (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j)
  simpa only [eq,outside,stationSite,verts,provider,Finset.insert_comm,Finset.pair_comm] using original

theorem real_area (W:Drawn C) (A:Autonomous d m r D.labels S) (j:Slot) (t:Contact C j) :
    value W.V (shellNode j,ownerNode (j-1),ownerNode j)=DiskCovering.N29.Lower.Classification.OriginalArea.area W.T d (verts (outside C j)):=by
  let f:=outside C j;let g:=side C j
  have hf:=outside_real j t;have hg:=side_real C j
  obtain ⟨bf,sf⟩:=sign_exists W.T f hf
  obtain ⟨bg,sg⟩:=sign_exists W.T g hg
  have own (k:Slot):provider C k∈positiveOwners d:=by
    unfold provider Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner
    rw [owner_at_pose,←(rim17 D hb).2.1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have no (k:Slot):stationSite C k∉positiveOwners d:=by
    apply Finset.disjoint_left.mp A.nonowners
    exact (congrArg (fun s : Finset (Fin n) => stationSite C k ∈ s) C.labels.core_set).mp
      (Finset.mem_image_of_mem C.labels.core (Finset.mem_univ (Central.Classification.SeventeenCentral.Catalog.embedding C.pose (Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex k))))
  have diff:verts f≠verts g:=by
    intro eq
    have prev:provider C (j-1)∈verts g:=eq ▸ (by simp [f,verts,outside])
    have distinct:provider C (j-1)≠provider C j:=by
      intro same;have card:=(D.incidences.faces _ hf).1
      have vertices : verts f={stationSite C j,provider C j}:=by
        ext x
        simp [f,outside,verts,same]
      change (verts f).card=3 at card
      rw [vertices] at card
      have bound:({stationSite C j,provider C j}:Finset (Fin n)).card≤2:=Finset.card_le_two;omega
    have either:provider C (j-1)=stationSite C (j+1) ∨ provider C (j-1)=stationSite C j ∨ provider C (j-1)=provider C j:=by
      simpa only [g,side,verts,Finset.mem_insert,Finset.mem_singleton,stationSite,provider] using prev
    rcases either with eq|eq|eq
    · exact no _ (eq ▸ own _)
    · exact no _ (eq ▸ own _)
    · exact distinct eq
  have same:bf=bg:=connected_sign W.T sf sg diff (u:=provider C j) (z:=stationSite C j)
    (by simp [f,outside,edges]) (by simp [g,side,edges,provider,stationSite])
  have slot:named C.key (faceSide j)=(shellNode (j+1),shellNode j,ownerNode j):=by
    have ii:=node_index.2.2.2.2.2.1 j;simp [named,ii]
  have old := W.area (faceSide j)
  have positive:=SinglePair.Seam.positive W (faceSide j)
  rw [slot] at old positive
  have gval:value W.V (shellNode (j+1),shellNode j,ownerNode j)=directed W.direction (value (p d) g):=by
    change orient _ _ _/2=_
    rw [raw_station,raw_station,raw_provider];exact DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.transfer W.direction d g
  have gface:(originalFace C (faceSide j)).val=verts g:=by
    have ii:=node_index.2.2.2.2.2.1 j
    simp [originalFace,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.realizedFace,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.outsideFace,g,ii,side,verts]
  rw [gval,gface] at old;rw [gval] at positive
  have id:bg=W.direction:=by
    have fee:=sg.oriented d
    cases b:W.direction <;> cases bg <;> simp_all [directed] <;> linarith
  have shift:=sf.oriented d;rw [same,id] at shift
  calc
    _ = directed W.direction (value (p d) f):=by
      change orient _ _ _/2=_;rw [raw_station,raw_provider,raw_provider];exact DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.transfer W.direction d f
    _ = _:=shift

theorem normal_sign {s x y w p:Point} (side:0<orient s x y)
    (a:sqDist w x=sqDist w y) (b:sqDist p x=sqDist p y) (c:sqDist w x=sqDist w s)
    (d:sqDist p x≤sqDist p s) : 0≤cross (vsub y x) (vsub w p):=by
  let e:=vsub y x;let u:=vsub w p;let v:=vsub s x
  have right:0<cross e v:=by dsimp [e,v,vsub,cross];dsimp [orient,vsub,cross] at side;nlinarith only [side]
  have orth:dot e u=0:=by dsimp [e,u,dot,vsub];dsimp [sqDist] at a b;nlinarith only [a,b]
  have non:0≤dot u v:=by dsimp [u,v,dot,vsub];dsimp [sqDist] at c d;nlinarith only [c,d]
  have law:=SinglePair.Seam.turn_dot e u v;rw [orth,zero_mul,add_zero] at law
  exact nonneg_of_mul_nonneg_left (law.symm ▸ mul_nonneg (by dsimp [sqNorm];positivity) non) right

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.Cash
