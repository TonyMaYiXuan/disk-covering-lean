module

public import DiskCovering.N30.Lower.B15.PositiveCells.OriginalCaps
meta import DiskCovering.N30.Lower.B15.PositiveCells.OriginalCaps
public import DiskCovering.N30.Lower.B16.LongCells.Anchors
meta import DiskCovering.N30.Lower.B16.LongCells.Anchors
public import DiskCovering.N30.Lower.B16.OneEar.Data
meta import DiskCovering.N30.Lower.B16.OneEar.Data
public import DiskCovering.N30.Lower.B17.Base16.Geometry009
meta import DiskCovering.N30.Lower.B17.Base16.Geometry009
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.Classification.EighteenFan.OuterLedger
meta import DiskCovering.N30.Lower.Classification.EighteenFan.OuterLedger
public import DiskCovering.N30.Lower.Classification.OriginalMarks
meta import DiskCovering.N30.Lower.Classification.OriginalMarks
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open DiskCovering.N30.Lower.B16.LongCells (Anchors minimum_anchors originalRuns runInterior)
open DiskCovering.Geometry.Basic (vsmul)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.N30.Lower.Classification Classification.MinimumStress Classification.FaceStressModel Classification.MinimumWeights
open Classification.LocalBalance B15.PositiveCells
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

private theorem physical_radius {x y : Point} (h : sqDist (vsmul (Q M) x) (vsmul (Q M) y)=1) :
    sqDist x y=(optimalRadius M.count)^2:=by
  rw [sqDist_scale] at h
  have hr : 0<optimalRadius M.count:=by linarith only [M.above_fifth]
  apply mul_left_cancel₀ (sq_pos_of_pos (zero_lt_one.trans (admissible M).1)).ne'
  change (Q M)^2*sqDist x y=(Q M)^2*(optimalRadius M.count)^2
  rw [h,Q,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]

structure CommonRadii (w : Leg (original M).val→ℝ) : Prop where
  anchors : Anchors M w
  roots : OriginalRoots M w
  pins : ∀ i,i∉(originalRuns M w).biUnion (runInterior M) → ∀ b : Bool,
    sqDist (originalPin M i) (originalCenter M (site (.inr (i,b))))=(optimalRadius M.count)^2
  exact_faces : ∀ f : (original M).val.Face,(∃ j : Vertex f,0<faceWeight w f j) → ∀ j : Vertex f,
    sqDist (originalWitness M f) (originalCenter M j.val)=(optimalRadius M.count)^2
  reference : ∀ i,i∉(originalRuns M w).biUnion (runInterior M) → ∀ b : Bool,
    ∀ f : (original M).val.Face,(∃ j : Vertex f,0<faceWeight w f j) → ∀ j : Vertex f,
    sqDist (originalPin M i) (originalCenter M (site (.inr (i,b))))-
      sqDist (originalWitness M f) (originalCenter M j.val)=0

  positive_transport : ∀ f g : (original M).val.Face,(∃ a : Vertex f,0<faceWeight w f a) →
    (∃ a : Vertex g,0<faceWeight w g a) → (scaled M).w f=(scaled M).w g →
    ∀ i : Vertex f,0<faceWeight w f i → ∃ j : Vertex g,j.val=i.val ∧ 0<faceWeight w g j
  shared_diameter : ∀ f g : (original M).val.Face,f≠g → (∃ a : Vertex g,0<faceWeight w g a) →
    (scaled M).w f=(scaled M).w g → ∀ i : Vertex f,0<faceWeight w f i →
    ∃ j : Vertex f,j≠i ∧ i.val∈g.val ∧ j.val∈g.val ∧ 0<faceWeight w f j ∧
      faceWeight w f i=faceWeight w f j ∧
      2*((scaled M).w f).1=((scaled M).c i.val).1+((scaled M).c j.val).1 ∧
      2*((scaled M).w f).2=((scaled M).c i.val).2+((scaled M).c j.val).2

/-- All island and rim equalities use one multiplier, one set of points and
one radius, including a face with a zero multiplier at one of its corners. -/
theorem common_radii (hb : M.diagram.B=16) (hn : M.count≤30) :
    ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ CommonRadii M w := by
  obtain ⟨w,S,A⟩:=minimum_anchors M hb hn
  have F : OriginalRoots M w:=
    ⟨all_unit M S.pins.balanced,fun f h _ _=>witness_side M S.pins.balanced f h,
      fun f h g _ _ _=>reflected M S.pins.balanced f h g⟩
  have pin (i) (hi : i∉(originalRuns M w).biUnion (runInterior M)) (b : Bool) :
      sqDist (originalPin M i) (originalCenter M (site (.inr (i,b))))=(optimalRadius M.count)^2:=
    physical_radius M ((Finset.mem_filter.mp (A.outside i hi)).2 b)
  have face (f : (original M).val.Face) (h : ∃ j : Vertex f,0<faceWeight w f j) (j : Vertex f) :
      sqDist (originalWitness M f) (originalCenter M j.val)=(optimalRadius M.count)^2:=
    physical_radius M (F.radii f h j)
  exact ⟨w,S,A,F,pin,face,(fun i hi b f hf j=>by rw [pin i hi b,face f hf j,sub_self]),
    Coincident.shared_positive M S.pins.balanced,Coincident.diameter M S.pins.balanced⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.FourTwo.Block000
open DiskCovering.N30.Lower.B16.LongCells (check)

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨76, #[⟨76, r"0^8S*0]]U[BOe(NQ$#2w1?@f8?]WG55&(/&!]*ETHe$FK^L~TW&X?WIv9Z3SN8~iMw^iR?u/Bt(3I507fBi3t2.A;rO(&A9R,OsFrb1%dZl6k-;tv#W)yl7:0^v2WOJ-ktJv0Q$0S2QVelSm/s^)kz2BH8j]8pd/uP]C[2CqWGDJ~BIYu6iO57c+-zrL!%MtGFLVvFiM=ZV~gpL+#cT]KHMERsSv+C+]kNT_x)8&y:s-hGsOY&Brx*IZ@Js:aa@h,V!%ZB9$n,LNy)8OnQFhkCw:D$(V:8t$mL8MLGbjDg^f8pL1T1$.BtfYnc5-m$%_Kx$&&TdsjH0s~v]CTi-n+vN%@f&*Cx*+lM#bJ3]2AlBoGn5[_#jLG$3K*6k9K5m2~xRT=_K*6thd8^OCqNxMR3eGSfRO+HnWv2ytsPRgI/end@00"⟩]⟩
set_option maxRecDepth 100000 in
theorem accepted : proof payload=true := by native_decide
attribute [irreducible] payload

theorem checked : ∃ r,check r=true:=by
  have yes:=accepted
  cases h : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode payload with
  | none => simp [proof,h] at yes
  | some rows =>
    cases rows with
    | nil => simp [proof,h] at yes
    | cons r rs =>
      cases rs with
      | nil => exact ⟨r,by simpa only [proof,h] using yes⟩
      | cons h' t => simp [proof,h] at yes

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.FourTwo.Block000
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell loadedPins minimum_anchors)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (cross vadd vsmul vsub)
open DiskCovering.N30.Lower.Classification Classification.MinimumStress Classification.FaceStressModel Classification.MinimumWeights
open Classification.LocalBalance B15.PositiveCells
noncomputable section

private theorem sided {u v e : Point} (turn : 0≤cross v u) (cone : InRodCone u v e) :
    cross u e≤0 ∧ cross e v≤0 := by
  obtain ⟨a,b,ha,hb,rfl⟩:=cone
  have top : cross u (vadd (vsmul a u) (vsmul b v))= -(b*cross v u):=by
    dsimp [cross,vadd,vsmul];ring
  have bot : cross (vadd (vsmul a u) (vsmul b v)) v= -(a*cross v u):=by
    dsimp [cross,vadd,vsmul];ring
  rw [top,bot]
  exact ⟨neg_nonpos.mpr (mul_nonneg hb turn),neg_nonpos.mpr (mul_nonneg ha turn)⟩

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

structure Facing (C : MinimumCell M w) : Prop where
  first : ∀ e : Fin (2*C.pairs),e.val=0 →
    C.points e.succ=(scaled M).c (site (.inr (C.first,true)))
  last : ∀ e : Fin (2*C.pairs),e.val+1=2*C.pairs →
    C.points e.castSucc=(scaled M).c (site (.inr (afterPin M C.first (C.inside+2),false)))

/-- On the actual stress chain, the facing neighbours are the original
clockwise owner after the first pin and the one before the last pin. -/
theorem facing_sites (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C : MinimumCell M w) : Facing M C := by
  let i:=C.first
  let j:=afterPin M i (C.inside+2)
  let s:=scaled M
  let H:=S.pins.balanced
  have two : 2≤(original M).val.B:=by rw [show (original M).val=M.diagram from M.trace_initial,hb];decide
  have uq:=(Finset.mem_filter.mp C.isolatedL).2
  have vr:=(Finset.mem_filter.mp C.isolatedR).2
  have turn:=turn_of_isolated_ends M H i (C.inside+2) C.room two uq vr (S.gap i _ C.room C.gap).1 C.loadL C.loadR C.gap
  have wedge (k : Fin (original M).val.B) (h : 0<radialWeight s w k)
      (uni : ∀ l,s.q l=s.q k → l=k) :
      0<cross (vsub (s.c (site (.inr (k,true)))) (s.q k)) (vsub (s.c (site (.inr (k,false)))) (s.q k)):=by
    have out:=outside_of_load M H k two uni h
    let a:=s.c (site (.inr (k,false)))
    let b:=s.c (site (.inr (k,true)))
    let p:=s.q k
    have idn : cross (vsub b p) (vsub a p)= -(orient a b p):=by dsimp [cross,vsub,orient];ring
    rw [idn]
    exact neg_pos.mpr out
  constructor
  · intro e ez
    have zero : e.castSucc=0:=Fin.ext ez
    have atLeft : C.points e.castSucc=s.q i:=by rw [zero];exact C.ends.1
    have leg:=C.legs e
    rw [atLeft] at leg
    rcases pin_neighbours M H i uq _ leg with wrong|right
    · have limit:=(sided turn (C.cone e)).1
      rw [atLeft,wrong] at limit
      exact ((wedge i C.loadL uq).not_ge limit).elim
    · exact right
  · intro e ez
    have last : e.succ=Fin.last (2*C.pairs):=Fin.ext ez
    have atRight : C.points e.succ=s.q j:=by rw [last];exact C.ends.2
    have leg:=C.legs e
    rw [atRight] at leg
    rcases pin_neighbours M H j vr _ (loaded_symm leg) with left|wrong
    · exact left
    · have limit:=(sided turn (C.cone e)).2
      rw [atRight,wrong] at limit
      let p:=s.q j
      let a:=s.c (site (.inr (j,false)))
      let b:=s.c (site (.inr (j,true)))
      have flip : cross (vsub p b) (vsub p a)=cross (vsub b p) (vsub a p):=by
        dsimp [cross,vsub];ring
      change cross (vsub p b) (vsub p a)≤0 at limit
      rw [flip] at limit
      exact ((wedge j C.loadR vr).not_ge limit).elim

structure PaidBoundary (w : Leg (original M).val→ℝ) : Prop where
  facing : ∀ C : MinimumCell M w,Facing M C
  caps : ∀ i∈loadedPins M w,∀ (f : (original M).val.Face) (x : Fin (original M).val.m),
    (original M).val.boundary.owner i∈f.val →
    (original M).val.boundary.owner ((original M).val.boundary.next i)∈f.val →
    x∈f.val → x≠(original M).val.boundary.owner i → x≠(original M).val.boundary.owner ((original M).val.boundary.next i) →
    let s:=scaled M
    let a:=s.c (site (.inr (i,false)))
    let b:=s.c (site (.inr (i,true)))
    sqDist (s.c x) (b.1+a.1-(s.q i).1,b.2+a.2-(s.q i).2)≤1

theorem paid_boundary (hb : M.diagram.B=16) (hn : M.count≤30) :
    ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ Anchors M w ∧ PaidBoundary M w := by
  obtain ⟨w,S,A⟩:=minimum_anchors M hb hn
  have two : 2≤(original M).val.B:=by rw [show (original M).val=M.diagram from M.trace_initial,hb];decide
  exact ⟨w,S,A,facing_sites M hb S,fun i hi=>cap_of_load M S.pins.balanced i two (fun _ h=>A.injective h)
    (Finset.mem_filter.mp hi).2⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram

def cap := six 0 32 false
def baseFaces := cap.faces++cap.roots.map Double.RootFace.tri
def rootRods := cap.roots.flatMap (fun f=>faceRods f.w f.tri)
def capRods := cap.faces.zipIdx.flatMap (fun e=>faceRods (37+e.2) e.1)
def seedRods := rootRods++capRods++cap.roots.map Double.Layout.mirror
def startFace (k : ℕ) : Tri:=(16+k%16,16+(k+1)%16,16+(k+2)%16)
def reflected (j v : ℕ) : Vec:=[(pin (j+1),1),(own v,1),(own j,-1),(own (j+1),-1)]
def legs (k : ℕ) := pinRods.map Prod.snd++seedRods++[reflected k (k+2),reflected (k+1) k]
def cut := SixRing.Bank.cut
def wall := SixRing.Bank.wall
def fixed := (pinRods.filter (fun p=>decide (p.1=0 ∨ p.1=4))).map Prod.snd
def noReturn := (fixed.drop 1)++rootRods
def negative (t : Tri) : Charge:=⟨neg (triangle t),0,0,false⟩
def reference := formRod (distVec 0 16)
def emptyRoot (f : RootFace) : Charge:=⟨reference++neg (formRod (distVec f.w f.opposite)),0,0,false⟩
def Common (k : ℕ) : List Charge:=
  [cut baseFaces,⟨neg ((cut baseFaces).form),0,0,false⟩,cut []]++
  baseFaces.map negative++(cap.roots.flatMap Double.Layout.support).map negative++
  cap.roots.map emptyRoot++(List.range 16).map (fun j=>wall (16+j) (if j=0 ∨ j=3 then 5 else 1))++
  cap.radial.map (fun p=>wall p.1 p.2)++noReturn.map SixRing.Bank.unitRow++
  (cornersOfChain cap.chain).map (fun t=>(⟨triangle t,0,0,false⟩:Charge))++
  [cut (baseFaces++[startFace k])]
def bills (k : ℕ) := (legs k).map chargeRod++(List.range 16).map chargePin++Common k
def threshold : ℚ:=304/100
def checkRow (r : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row) := Eight.TwoSite.checkObjective (cycle pin) threshold (bills r.shape) r
def accepts (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) : Bool:=
  match DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p with
  | none=>false
  | some rows=>decide (rows.map Double.Row.word=ws) && rows.all checkRow
def acceptsScaled (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) : Bool:=
  match DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decodeScaled p with
  | none=>false
  | some rows=>decide (rows.map Double.Row.word=ws) && rows.all checkRow
abbrev Checked:={rows : List DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row//rows.all checkRow=true}
def checked (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) (h : accepts p ws=true) : Checked:=by
  refine ⟨(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p).getD [],?_⟩
  cases hr : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p with
  | none=>simp [accepts,hr] at h
  | some rows=>rw [accepts,hr] at h;exact (Bool.and_eq_true_iff.mp h).2
def checkedScaled (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) (h : acceptsScaled p ws=true) : Checked:=by
  refine ⟨(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decodeScaled p).getD [],?_⟩
  cases hr : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decodeScaled p with
  | none=>simp [acceptsScaled,hr] at h
  | some rows=>rw [acceptsScaled,hr] at h;exact (Bool.and_eq_true_iff.mp h).2
theorem checked_words (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) (h : accepts p ws=true) :
    (checked p ws h).val.map Double.Row.word=ws:=by
  cases hr : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p with
  | none=>simp [accepts,hr] at h
  | some rows=>
    have ok:=h
    rw [accepts,hr] at ok
    simpa [checked,hr] using (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1 : rows.map Double.Row.word=ws)
theorem checkedScaled_words (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (ws : List (List ℕ)) (h : acceptsScaled p ws=true) :
    (checkedScaled p ws h).val.map Double.Row.word=ws:=by
  cases hr : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decodeScaled p with
  | none=>simp [acceptsScaled,hr] at h
  | some rows=>
    have ok:=h
    rw [acceptsScaled,hr] at ok
    simpa [checkedScaled,hr] using (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1 : rows.map Double.Row.word=ws)

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
end

section

namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank.Block000
open DiskCovering.Geometry.Basic (length)

def words : List (List Nat) := DiskCovering.N30.Lower.B17.Base16.OriginalText.decodeWords ⟨121, r"00C1&1Oozj4GIVbL]uUY00jUu]zVS_LoW~lAbUj~(J(!uFK9?~h8wg*[$9zaL~pcAzKB2]FQ6oV1Lz7Mum]l;L;jQQK8QjeD18)!LLmAfK8PFi0(_I53/8=Z[U;Vmg_+3N&[4A0Rr)1wNCL?kkOh-BAPXlFKo(9SfGnI$09iP_K(cWQA!OqMLdnJi0O["⟩
def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨6087, #[⟨6087, r"0^8S*2LUg~92OH0MJOd905d~E4+8)NIZu,M2sHr0tRy!0fI+JBPZPueJA?FY@6ODF4QNFTH]iqq4~M-X2xzw^ne$CB=Le3nRcj+K[+l3l5nz_ZNXNJuw1#C6QAd7y7tGd7]C.]jHgM0JVJbG4/6LYO0-Ri(SPD[(DEN6g-jf%N93=18xfMiLp%+zvz(J[V=n#[+cHi2Gym^0J.hRTqo7tGtB7g~~P1fUd=1$1i165qc&D(^n2pWn8.KEmb,-6A?!hnNP:I$LL:9hnI@y*%ZP7H[JC)sP6&~T:%@AQ;HSs~*l=*VpYN-~-T,HFZ-$*t8iP$r1gCnc#qy4m?(R%!Ky69.d7Tzqtz3nr_=WCm]oA52FMc5SHo1YjgYPgbg/BHF0ZRAkJqhGlSW+5+nw8w.(7diR1pg;I-og~pzzxE^[!0),^C1(QzW8:E5zj;.^-*aRA_!^zwv[)bN2+R[?Xxmq,=h1+860.979y,qT3Q#he[*G-V/LLp50CU-Pykgx7JY!jO0[2/),B4sxOXAVJG;KilwvVxrrSm$TRoFS+ek?BiVyW?5-f%D+%(spB0,Iwo7%JrJ4po9b()l#W!uLD3pCL.vVaL[Q!O~ujaz(K5:B(scAum%lVKm(q+sh_[x9[.,.tZNfHZz8PnVAqvnK;Hrk0^vGQ1_7u#6~UaDPAy)j1fRLgnydrXbo)dYa7vI@uZOzHeQdZAykr?u!yG4zzY@s]]A2@g*MN.FSK_ZcvHLZx2A~[UOf9hiYH1uX9@=~^ByUL(=wAIR070%Pud[.5$.]g;amsRBn%QwG(lkky6bWoMyvY*OS~ZGI:F-KMk&rp;6g?O%SqGmgItPhI0i12PoNjUFYshy,5Y^D*?%&AxCNs5QQZ~dqY^bo*-w6s5Ak:jKyCqg2C3!&bJNhCv)nySJb$crXjn6bJ8*M6m/^,6%*xCliP&g1ZtE8%WKfl01++l8[(Jt]^bZA!$;%9%1=a0$iWlRqB+QJLthtLL@,5^N-Sssfpm*pXBf[~ty[%8r:;qn3Kl_hJeJHpT*GJCrvDOnN-q,55vqBZftKmqlM*&)K$,bsQZE-k)hhf0KM$[WHgGa39YA=c:K=Gm6r1n:@4Q,ttuL^QN[:7Q6^&C5!UhVFt0$:wl@k#=YV.axg*C~xN.hO:#,XQ1$QjFkby:8emf]FY%8#0A:5vgphO[M=HBX!Rlj@lzus:wdL@C8]Gojnoj5wE[%%j_ywgg:fC.JdmJ!EOU^[uH?LMfP+.tk]=I!$OIbB&=J2D(I6nzFQSs=2h~:D9-I18p$RKdV~+X#q)ZA8YG5]-Wrg5CK[j*pLeeM.VATV::sxR=0^vJfXS3UabPjxXRMw)1AwWZlY*UNe5THc:tw1Gwzo.bu@]v!#qDhNp!rKoenp+vX0u6saHEBeE01#[Soy+PZ591vDY/DDMoe)sU#0MwTw]_mnCl~UktG*L15QKn1&fFmnFFsb++i~m]e([=U+n:d%+Fxq6iDX2;dl)8qQ5&sD;atlOX;.ishB4]!akvJsi)a,[c$t^:fTFghpvxKZMx^Bm4pu~%(rVm)79%NYw!2EU5H.[tYSnt%5Na@@S]VJ1q_!^-pYf7jSI;a/d.@qPpJmLj0/T!PG6*M0,5)J%4M7UuL,Q&E5NkwgbviS!0E1MsR)Xk:v-,QcKiGh+Wu,1yBu1SdZ^J_aWPr2@y+6s0p(L0pQ,&*AzDe~R6jdU[1bA+Tm^urN)Q@yOB04$#+lZ.taIY]Yy?MhvuKkeHPGu5yuN-^0XLG9G.tnU:qSct+mkQ6(PBc4G6-mC3uLeLm=DB+4kvC5QMnj@nS)lae5:2e:rp2ZmAK=-P-$T$z99F5j:ZxHo@]QeU]0q)YD4pKr8c?2nGK(]6pCn!2Jv#_=4KOZRHow.[hgxmcy=yTGTBe^ItbCC1(N:,pYs,nz#pP~^VSyYVscCs-0YVBD$n2/.g&vhIrs:OAApr)o=eV0lK=qjtKtZi+jdZbWGy)BIb~nh9;cX0V*5%@p%$JzS)FnmaKJXM8)qCbuN3KACTtf4X:7*&g!Ku+R*Uy7M1[Su9x9)rz:#tZUvn/gEq3*SAGJ.x~1OoBG!Y/z2[4I#I(.(7!i~^cQIVZSrRQ9noL9FyD[)o,70u5t?5A$M3V8+Ma5NZlO?Rt^g2acA8LHzc.,EVY#et[tja0oRnC)jSasYJx2hN/#KV10mPbHW%4d:JGW[mDyeAPBNpU56rK0_Bb%uk0g_F53UOFsNjEZ5BN7E$A6S$w%$95fbRUY5~/h6*#m.#!e#%4dCSQoHGm6HBAsi0lr8G@t$G2g$Q7u4n#1VGRir]V!Z^2h)#+1EOtWu,=~yqPy[KVaGI-S!hj%a7&]$_MSlbA5*Qyd2nUxo63V3:WEF=:HEo8,61$8hUt+$@mjHuOjPtt~*whFb)p?$+$w:e_7CRx.EP*,I)&A*rQrDS)bqnD~os7dVa9OhvUUdtfNoHoMBBC8Z;I,#lgsf+CK,&,XQD%Zs8D)WI95KjA7R!KcHI+4k9)pD00?QVHsiJ^D]bf@fUs39npu4AqOmyxfaOa59:EyX0gE1Xe7lM12OR2ti8D4T2T7%!G7h$Z2$Rxr0#an+hbLXygpWhiULst2BHBm&#3:TOPL8,yl)~j0p0u6Widz+dV6w~uaALtCyWymZRc9?LU$Jc6cEcmXg]hov^N%~8#t(GAWhLG4Ito_TPAEWf%H@#,=]s:[3fsX/9?~Cufb4csv3@F-Q3RqS#z(J~BS=Ok78UhV:O-URGP-ek:8;]lX[Jz!3.=/8kjZ6Pt15&$#=rvmJ3:xAD-kDKL:yX4h(Kqr0zmOHT7jZQ53~Jq@IYiiz(Jl*C0@H+(Y_Rg-d7ayEMg7DOi%PH-sT!duH[auq=$;pe4kI#;TWUNBBl3KA$K$%_2R:kytWXeYlc7$Oi]&[~@2L/#M?L(t8mu[Q[*sinND$+#vPzV~CDJmXNLK(o?yrQIB]rxO/9r23A%4P)Up[6Sn3HCU0-m;[fGmmRh3y5v-mWq~Ewl#d)(Ov)F(fjOUpCGh2(HA^K!AV]h&C/b$Yy!$#Q@GZ:lH*v3u1Wsg_WO-PQCBkp)qjD(eC*S2+?RH@8%E2fvkn-.Y+-@1Px~$m!m[uRDQ!tvghY6?4PjF1xR=SL950L@!$lW%^uc?EJkwY0vL*Z@OK9ZR9CuN#G!zL8u2;]qnN,1Q6I$&LwtXA)gB,UL.LI()L@NG,pG,v(snv4qcN?D=9H=!HsLfQxdy;.#O(-tL!JF+3O,vwlI-.(.gGU:U$^sGd^]Rtz,PE=LSaPXfZ?FIX9fDItv^Xop;NBy!Bq[vzhsMf&8(?x5NOm_yd&AXy3Z5CuA&&iU&1~az3CS_F.o=YD;C!n(*YG0#vID;5W*]y)0mO;r^a_Ul:sZOWoI5R*O=66=+g?XYr@P$IM!jZQTaHh/J!u.6+&7SxF=jk@7LLlVeA?=#vBKU*E$E+s5ms3&XKin!eh.]Kw=wqchr[,xbqIM1LiYJ*.nH,C6Gr[Q2-=%QlU[A.I(~RP4_^(!QU.JUlZXo7^^4E8tdPqZx/8OVAb0.D2Ioj9I!fkNl$xwd)p4Jc^gIcQWMI)?U4MdxW_%yz)~$[ZWg],z!5fYZQiozc.ct;LL?_%N!1jSX~b/*@kfI44T(TKcWxT%tWW^CYVFRA4Pt-0J~/gIP!f]=Dpr7lyrnzzc~1Y#yQ0O9#4$KAAk?gSV8kpy,NheCl;),^IHr&[3PZNzlyiq#brym7y8-;0KA2e]h4Lm%T5#j?8j3p]qp?U-Y-[;]@H[N(BpcuG(Wo*+YKgvplT?Y+znYp!GrA_.8S@+!YH@c_MJmt[f~67k$&oW%ut/II@^-/-ce)iz5uH662:6dnil1Z/qy!r2X$l3~*T5jwIsftVo)QbfpK@*VkPpnU9[a/7thNI$Lz[M_7h*$@2pOZVtfKQb%R)q:=L6q]n0,cz60!^zVg#0?M.guICNq-x#po-),PEHF.xOW%Xs1drEtD!M:6q9_(1Ps*Gf7$E0?Whdz3_XZ-.(hW-Mbvt-ZZoz?U^tCga$QP2@;eEE*2vV!%]mT0mU(8B#H9R9+_[C).e8xINaweXi!c)%ZCtI:rWMtmns_]4+hJu0.v0a3EDdQ+;.((%#B]1Aw%=*JX5Z65DO#]RdX6f/o7t(8L5/l)O2Ip%xRr6x)x?t+2Al&wN$*isv!M:evz9Se@i&[yNe4)81c*fw+Ugsd-_V$om^dkFd!h+vkgt@iFN=7[QeyiU@-C@QlB#kf:(*;4SZ5IUV/ahKx:iRnLaTPbafcj6sY%wN4sMW]6HYpq;Vtc2-u.,lpT*pg/_(x8**?haUK*F?fidIbL:w_!KxLQ]Gp:S5z)5H1!_TJ,L%BJ2D;;qY-!:Y2sQp[8:?ZKf*c&*L8uuCj,=NWAVyk?r@U)!+%)--OilFr76J[K$W;fWYbVDiq?gi1K!tI-tWli@1f/VS)EkAYxajcA8qCkp+CsJc7LD9_fC6+dVl%OqCz!u1;D~!use(Ot48[D^[P?2x=!AAK7Z+;!Rcu5(yoCB,wJ[w^M!W.XX/dUw1WrK,-wLc/wO@VydWO5,)la!6S^n%1;byPG0tU6?MDDE@hzK.fUhNvMIB%.u?n6QMY,.$);0;sK5Ku[n5:H_7EEFhFBH$+Z7_xgWh,GA#1%@AgG0m;HnU17I%3;-j7zTvUS%!/&gWw2t[T)@3iRF[M6QNvoxf6ZNa_e:ds2!!(aTAimW/m;P&=a]%G#waHpQEY:ASX3%V8d0L[Wu.rF68uz-j%1w]asSBt*~jD5.!.l47twQv3V*&b%e=t+rVTDyaT~JOb5u%7)%I)oEGx4LojhJ4mmEGu?nB$Baj5UzCn31U9$=hvys!jT.5u/1$Se5#q;aJ#Qk#4PDEd3/0g_yIsDYomb$IETGy%yVy]?ur7Wz3u_~]uc2fnt9+MZyE65ntqf]#bJU3LkB-lL)oV[rvUdk?:j3O&9b0;n^EfC*D)-1j.9V=?f2B=j0q?wy12sN,ha&e[&&xG+!rZ=gP3.)*w$&JURJO&L)h3pK&xUe8.8COtrN*ooUFawmiK,J1nYXyOz0tUZVY=93&5AakKP?]WX9TG,!isec%j9ahOr2&InNLJ5ayzAu+8Zh(TCrGC$Am__o2naRkAbu-VP(VSh#dLF:Zaf0u=nQlEGiCJ17eChW]%OxXMaYCbgHxFkC5/,6F)?iHPej5:jO8x,+?S-4KBj0HI27txBw7NE5e*u&6fsVqQ6*-22cmE@KN6GT%ZLnFd0?Es&t@ce#h4(aAg@y^espMNq#enqG]VE?[fE[Xtj$MHcCi5lDt%H/0S:__=P_rnuU%)Cw4yi*0aM@x&&i7U=HQVlK!L2M1za7.QUnc9/P~B)+XNazfd:=&qajjm&TB/bI0y(lL@g%Q1_&ju+yRJhkr$8-Jg1GO+DaKnf*qSVYbP1rSmxWtF86.!e*Edaerq-KZzne3GW2p*NGmZ:wjeR.8XA:?XA&ij4Zzkk=2)zcWi(FPTySe/j8f+yCP=O?W[u:)4a2&nIcosZBV?+aXBcs@n5GzD-NDr@(Y#HgSIh[,Tb0HMJ7%HRiZdEIyR5mm9-a3oB5tnW.:PFsIe61lTx[u;2ivp~rGUDbTbFZ$v;P^V/G7%vuFE5UDh:;st(p=AQNVrFl9=Sn2p0Cv6fYwuS6Zfz-kfF3%)C9E?FdLZ?_ZixnTHz%py%dkGzBAVhCm;JpuaK~)II;QHFDj~Uw()P^Mpo0c4Ys-ikIZ@ye)c-1[THz-GL&303d3WUH1Y#bA]X/yOgN?)kpgoKJtKI2Ck1HO81llEj$6vEW-2I%^[D#.q(0GyNP$/wSt;es[bE?qa[n7G2b#[L7l-rX@$5-2sQ5Y3rS)qKtZTvYut+w%n0b+0u4Y&O4$]1atSi.06xHb@&%.-%M&$V%YcJhXk,5Jsg:.&Qkf2RS&bG_B_W,b1B7Epj%vKP&A@B_3AWZK%3y^C-t%C4c%bHP;bj&/rGhD=4shU.]pD^#21fwa$qmq2#4e[/Pb8jDKvDF0?nBj@8l695ejelmY,v_&(IiSsTCycFHC/Q3Xp)IDUujVl-nO9s$B=]JG6Dv%e7eT95FijWjS2c.E/[OAzXh&gYXb=JX#GQ5OC:9ekp%dbMh@&%vtKKmVS9j9/W$vW^Ii,_jx=H(xi-Rbw/v3bWZ-JxZ~o;.LN2jgKxhDJ?mpYJ/)bPdZ%0t8gGva~Dk.0BAJ^IA(n3hDdaj?=d^y0GJI+Pk)/SNw.8btJfH(ubQ[(!vMtn%gqv)Siwifhp+mOkh?$h*5i!d5~lz0t!M_T,2VSuZdC4?wFQ1/c.UN~@GM,6E%poAYIW^E+sRi0i9G=jI(W$rzpS^(*$hf[Wc+_xPTtI0X9av_P#5-4mRLYP%#2$$~K!360/3n%585G.RvcIC9:7yX*H,PzPaRNzM/ob+.P5KcE7C?FGDyu-58F$l&pqK9~d#]_MEn)xY-sf;ac2#:%)4P?WxL$u=q5NgFFmIs@L5LA=CFqETDnY=lp5%26+z+l$rK%x9x#]vet1K3DQ7Dj-~$RN$44Q&vq4BgNI5NeUnTqf:,%GyT~vd]uR!,Q()uF]Ac+qll$t_yE_B^C;Ni%_@/L6YWwUAH_kl(D@B070&qy^PSEhyo2[kJF_N0jO_FY%maNnQXff2nC+Bc0J+ow~$2k8lJ8k$+4&eIB#H$2wRd]JUYJ&bh./8eHLT!.l^yab#km^7A/#s4bw0~!NH-xO)(/,-J~[XMXJvoHRQ@L5b915cj2L:6REQXtf0Y9ViG3lZ39E3a_s)NKu,~GgHyw,l#*e91;=(@RKSTYT_.SiCnzFD*7Q8v#Hy)fHxV,-.,Wx9FbFlOph[+7?ngLGMC?WuKmq~]YhAIkd/XF(gHjdh2a/.JHj?Phw8Qk$a0DRND^4S?mEJx54@(V,/1^*U+HIKyH#9ok2!]~%o#(-JQe^A^O9i6.#)5Ye(PJ%Kp.ox$8R+6uujoPEr.OU8?raC?C5hZZl7ocHS;cmw9gC]dKD@_5;IFh(cjqv_8N5j6(k@*uLGS9ZhQz~LXOh]lmd%53$Q$GdgnhSy$*@1AAypU~%mtO?/1m!e#419v9a:qrMZpy4qm)!!-iEz8!Ij!^&+TPqDFkvkz?;6wHiq#.oLifRP$O)N$/F;?ed(6%rogl.P&VAgh.8zTPW5%F#A5JMKJrveaKe]zDL1g2]R%h-joAjz4v$E[^B9;elM/VV9KgUGXE;-u1:C=rAk]m)4dy1G0S2PujYaTss0cO8+V1PSGhrG@4B;BZMrRyiLRZ-]$Y4,vR1Up*6*z(eu,?Z[ju?JDzf4Z#0tTdTE,3*lU/THwT=#oIBbgDTgb/py!8#8cx=$iBB,3vwVse+y3kcJokGc4j,w4M+*oY2xdE1PV1^T5Uu7K[e@%Q(nj~BIjH2~T,xK@]zL9No/!#n@hRwmTPwtI.b):#Mf0tToNAXT6VNvrDM%$($o1k0Ac1avIv7itURNo^F2&,8?e4()0h=NO]=gDX-p/OU$I7ig);]NLvw?*;Z!ZXorX4q$Vn0^+nbf#,F:LIu3Spt-=]&=Zm^$YHnG7B!(~9#(B$U.i(f^CS+C29-lVd90Ul!IomVAk/T.p+LJpWC:Ppv=IpoXsa?nzPRR_&LzG,6F[i5$]6q$sPW29S(/ZqUm64rYMjme]00yp15[EcSK=+!2pW.eN-1?MfFRbb$g;NpEgg0%jdne/IpQlBOI:mfHF3pHSOd.=9akiMha/!71.57a0XsyHXf=L&W]=sPBGhHqEXGDO2i^^~R5;4]1b.E/YLbHtI-:&e4~llAe)ml[uwE:^4Iv?=p+oBL*E@VDzl8&[GnLH%X3aEDu~IUF4%JQy$]1%4l62[yr%Dw-!:DO9PlE7mIFADGE[tWOae4*I1kxkk;1mqt:fFxFO3.po,*V+_99@Q(+1DlB=21UYtmI_),FDCT2?IgO+U9UQqL~#/#SD0^dch0R?E.OMdS33)#ZDWo2IdG5I;HMvToL..+t_uyQ(=k+7f6^zNGVrrfCL)Krq8:ij?H5Gpc:$wNcjN.K80.NG5$w3@PIp;KtZpj.wms73.M2UNtj/rm*6047kAXY@Hl5:-RxdpP,9i#8nmj/(P*Ryv896qJe-xDd-hdfD&uKD!Kwq=dxz7&1[Tf^@O;Kt93E+^]#jrS-7kfw89o!yj)7@7A%M8dP7TD%RV+a~qZQIyFTcS,paZdFL9HQo,MK-l0u5WWJpsxPWFAH[5NbcJoBrFN)DM_)MsO_*kL7YW!KUyAMF9q_oR11CV:h#SW8OxE*v[JQKKh~Jdcv#;5N(8Y7;GqpguZGO)KGH&!EZMSH]5J:&jH95W33f_OgbqWt/&htH6^X:YSc&Q:k/DO4vbGU:Z0gA2RH-iAk=]&@+58EZ;8%)MM)vNe0C7u]HN,&:CQAQg[_Ec*EqQ%x+GS[4)6#ys%1RB!*2jVs7S~Z&%W!l7c832BDe$a@[qI%vU$lFA0%,ci#M#?r[WH][x9xE4MB*;fbbYv;g=vDg(XONC+fX]Wyqb[hT6#r+m8qLl0__:?R3z;/d4CxbmF]P5(Sjrt5uOThC8nl2(z!dd!@9@SQU5=gKQ_9yAFbGm2X;N+?_$53^ql@c2]I$U]=Cm:A)awa/B+F!6nbt,nILNzU;IHq$gJKIh.]8Vc.RHJH*]SC4BEZ$)B(ckZ~,6aRi_%,8K!79%xTdb76rh=Y3vy*]t4=y;a5p.6HGamE/-Q(WGb##kqNTcwJ6XB#eT/ngK^Q6gi-[[odTxvY&1U&^pD.%I:SU5/~,~O#)oTK7;[x2.pd#oGF,+mG%%v1x5_@dkLrOJ)L6j(UqoD-LP9Y7~ljN).fU,O1R)4o+V:#B?g1JN,BgAxVlM!4Of^ayeqZ@AZqcejiRb:r8X8aq=uRG6_4lrAOIlMwO(g+sQ:]6]9hw.q_vi?#:j81Cn3v8n3):OvMgWQ+:p+sWftmoP@R+QOY(Lx83ruFHNZRWCsFVSL8]dDGy0E!Bgn&34N:&Xtv!eWCUPX8KMhm3NH,6#+GTnYzz_MLNG1R!Q)E6!tyk0Lks2:X/H)FE.DWLhbHBodK@nI+v^*bx?O@hjh6)Bdi71zdBYivxfHXc^6bngq)-t(W2gInwYp~Zph5Mv+^A?.Bqk5:+MS34kH9V&[gx(+s:s0EJRLHRDT*O$)UiyLY2qg!K5yG0_$Wlb(H8Zk(&-kv6b/(]u[p?(,6IFA+w/$RqPae~!]s8zXAf/+,0z)D0WTK_Z(MvEDwl,fqda.hkK,yg]6b&]z9Y&$gp=-E)oyl:^FU9IgUn)rtf=^#c@6NKKw@Zb%HP/Bc+a1.WzBrdsHvd~(e#)7VY6onT/FZACk.tow[4h9dbn__-Pu+T&87iDq9-bk~J7FZ0@xVKct]uwzEU;5!aK?#YE]l6*Mrh7js:1?mjdkirV(p0=Yw+qw%?*V-#m?Tg*Rw87F9DV==b3ikFqLz:&31q-u4l1+XRz1;((n3qVn+c,NeyQ0Nwx-7D;rGuw7$(OY9ou+l3Qem#Sn)c@S.Zh?0/dM[r52Gj)H9-3r*?rOSJRNi.NRc5:yggqQXH5T1ALP4B@^oNOcTbpio0DP;Y-49Zcnug&0?f#pCpI/Rj9,4^6;Zxr^(8a-V@-b6M$WGk_9%*bq!8Zwv$)*xiHpU]R!!P5c)^U-QW1HA0?k&IbS(fva##Ob/~9l+~Hj+q=MBd/!ilX4(V^YK*d/LpIPLnaQ]+$z2f_Ok_KrhZ@=I2thkY1S[PQcqC!8L5tQL0;)dMN=k1_F?O$rcKy9:kaz+OYb,o:T!X+6=,oxJRQ(fB+FJmFtn(qtpYWkn]n=zB8LSxx1R9@xFRNNio7CW$zTQFvq6zY;(Ffg$PtrqC@/hXM(H_(zUW@@*!x$7bQl)~~UN1+fE/L)*[!rGR30~l4$1uv0HIQ60V,$5YaNOk!*+=Tv/!nY&gMAxOHKUY4EtRkcGf)Xi0mz2I&_2ilaoSoiL,hq^=_80$$4o-H,9NJY[T[Anw4HBlZr~7V6Za9o,sfgv)JM~[egOA)9pksUTx~lZhHZx&7n07nf+ePrU-&LeMl+V;CLZ/O0hyDmucKK%-wC?rPH~vvZp.OYwV@u6fP+()u5nJy=B^vJv9f7((V!sLGGUxq[CO^+7I3yK?!a-63%EXSrx!p?#v^LC*YBd;t%X.;UJbj1h.[rH3BiJQ0dk$nkJ-fxg7d+tLXI7ZaoTy9C7U*JJT0?gjlsMuX%=yrYSNa2hAOI~;E-rtnNx4x#A6Y0iABadQzrdE,U/vfbDjn7=kSD!sn,b62qD6kTVj[lXR^fS/)dgwoWlm#+/bQUE4ViAPBp&4Ndg%RLZr/U070o=ox!^Jp3SCbU!!QPm034N%5tbP@PrM=2(vCPQ-doib/(loD-U$Cj=Z!D5C;&x!Ux2Gx,^.=9R-=Bpp7oo.oyH?T!6tUN9H^4V:e8.?JS^P1RAC=DUcu(fFRWepXG6@*8v8-Z/n+phavg4!4lSvD-]XrHFR4_5V-s2fvR)A$x?,m$V?~X=[Fj~8ceCussMvj?As2x,B1J;?ZXIOUpQ8[8BqwcvPAqx-=Zn14B0SljzU9DlkZAvzewU7vmC2FGQh/3)U=1;Y$Jdm2ET^$L_45OFC&NiH6hh9))lx2smNnL@soE^x-W.W%u[YH0u4uASvh#hXLHzK-0Y22F~.1?O/gZNiV$eSzQF^WGbO=ZES%v]-GSXy9VR3z-7wP/+#cM,3-jqYKB18cwC-Qx(g+jrEuZIJE]:Mq96(^K7KVZv3)A;aP9u~[xCk^SEGq?DmMd9POK!_Fjx@$n2YO5DnraN)Lm8?NrUWv^s63gvI]QFD4Pm.ie4&s6=IwX-c64cD*V:8FfqB3lRl]F).2*@Zs+]T2gv7z+@8u(3A&oBO!tJ4lDS](ObbFl22x^ULfX/+0(+Am7!NcN^[kxBJ7swoq=LYj+dy88]oxH^YMVin5M$p)CR[$5X7YNaa71H[=;CiUPpqYl[jG[Rr3*2#~;28/RB[iL](Yb?9RvNVM8S_)NQmhhwTRST_TpWMNuo]S!,_@dv1t3Xh0t,I;Y)2%25i#z/0[rdo&l2ztBMJLEuD~a]G4s$eID1$Xo5o^#B-jd0@7v)X[fN8;qCLztsU.RXh-n#UyFQJU/w]_.s&@AXBKD!KoU~t01]1atlk.wfLYP8Uuu#t_$k)1.r^cjG#F!2:ss!91oe9iE5!fjhI9l]%FOf9Ra2@Ie#Zckb06=krF)Bl~+19piYM/,-sdB4;+j4+GRjAt$q#j]f9Hu=;=b5vL1[TkP!Vo98upnx&[yTGB-II2A+ZRJo5=2A^sn88gXp-j5EW!NL&UkXl.0zY#B*S~zEC04G7jh#^*r3f^5FDH;fi_sd#yT*r79/+~:8x+MIv=x&u2D1wG0?_)$jRU0N@5Pte_V!H=.:e?y!ziLt],VW8gDOtgIF&!B=a0OP%:*xS9yh*n(4uSxR9OT8A583Al0$q3Byc6kcYB)1_LCQdf:O_P?YcXH9rDyh@r[G]Egl4t?4qms2?A.$0M*)q9JX#0i-6~I:c03&/Z1Yk%JL;a6mz+lGaTxL?x0aA^A~&)KGk]C@I(lG]J_9f+X;$B?***4M9(jJAvQ/5Nlzko&EjLW4-!igS),W@QEO$3p36D:TVke#~JC3En2DYzZeM,b%6nScD7nPO#EhiUl!a?LE2fJNtcyt/yz80O2m0oxCwT/7T%9XAbMyBT(OiKX$l/[MJX9f$riIGW)@TcA7GegQgPcKv(1YYC95%2&lA~_ns(-&E5U11[ceC%7UWVAEfwu,xp=G^8ge9CI~oIKvPw/GG3!JMG789w17LMpqvf%$FUegN%ILK8l3^BTGR8(35K^Ar=Gl(j6+BN4xIcpmX6x;4![6LNZcP4P7-(E5@b07E&9DlSqnee:Q6mC)0pD/4v,(V1AX82EX?+Z_6vT8x8^qwUNpEp(/q^JPtc79;=:ZE8xuR$OG1y8JJK/X!mhq*R1b3z+2_!D2*O:M#T0lC1);eQ?+3mM2nakHAaK:5(D&^I[nn69YSO@)I)LWe=a]xi9mSueTz[_P)@TzJy6m)-yYN,KHOl:eQ15;eb.L7Px[bj&)00xZU0^uqsknvNGco-PvUm_8_/%~!*U7cjMH]I;sMS^qkZM6bwa:M~dahq@7@4ZKDBL,XO8yK]zL%tMZ0E1s2Q!jR(@yih*7lEU+)W_4QKp=nA7d8G;eHMi$N[u-Xs9D44LYXm4(hvwWL*k5ZHAyjJ8z=EdC!#0t#*j=!d~KMA&^I:Dz1@pNjR.z-ML96p^2EdxijGL(Fkz(5m~xq-9K3dF2)u*3d_iZvm.t%Oi$T:W7%#D.da8FED4$J-0u4&s)r-X^&wDgabLnCl&LnXS)Fy7W9?c7B.;T+VPtj/,S[XQ5qi@I&8sq@Ie;s5]GY5T-%zaa)(O+;k-7kGKt#nBP[~I;KKp=?7RYMYGfM(?kXwb!C:t1p_yChlbGY)6$bshB=lyZCVJ(V:aoL]7x#UvKvKDLvPEPO4@:$s*,s-P#+3iC,C0Y)7*dG3HnI($!YPQgSJnQL*TSjmFwu)~LXFw7Xmystum1viiFH#TeL!)7sG*GAx.77V:)s]A,%HLVkpBu[]$T[=T-D[8n8F~Z^!?G?a1WFAp#9EJlx,!B1SEg@CQWIf;JRA*4aLJONNEST0r8DDrRCa]v4Rz4c]0Nl2hE7Tl#a=.B?8K6X,P9z:/3H$y!!EQ@4/ylj~v5sXq=)uD!XAC2ZtfC0_o42OQn~I5#$(/y_%/Ua;EUq2#z(iBKk.3.b6QB=kR8.1:.1zq)8j4S0j9usiu]yViM]=~=GxTOJG_G%PC?b#xV8AJ[0RgK/ZMz#oI1E%lr;T%s7kUToINzGF+6~O^ol_v/URANf.Brh6qaSf%@Yj+P;c@!ecPRmfBT7TSW0l6epzCAIfLQEc5NlZH(cF^?0E1Ozm/ffpnFrC&1R9U,AbAep6,T9N=@gA$XuGAMTlh0-1Tg=EY%w:;2.wtn+C8FptlbEIhmypGKZgx-UL]77Wbl,8u-DS9nsW0hk(spnW,G/SRAjok#N:wv!O$kTP/yYP)uI&k[RVY6ENdH%G4s2bV]IOSnFMwofDmd]+2qt4$DHz^WA!^c*I?O_DmqnlG~+@5n#.(fVbq_=8pYlN@oOrkAl6EP#UA];09q-Z*JuUl=lerfjlQx0z7rsC8BZWU@o/Nb!UpWTSh$xg8!F324Gol!EU:*hD!!UEZ3h[cB=z9tbt@v3@!~YY=k##uarihmH4Nwv&uw5c1!~MkU^FqSPy$9DO0q~IQyJoR26hlkl+IIC-:o3yorXa4v(]/too&&+=d$[EXA3W]?nIJ*dzw76Abn=@(vuby$!eUfAj41_lK?-e1Hr0(HZYbLAhR5T=Gm&.KJZTh%[hKB%jO?.U1yXUVKj,vw4%ga%r3oGsrQ(:F?wI[KcC5iaiSfSup%(MhCYqy9QV!3QE$CiYUeJ+JVBwB*rfYK.j^zgaV!]RZgd9xB#9EoZjtWyEj-/qUF_Seupss*UJpF(f-hRuW+gd=iEhMh4l&$U!b.#FUxiq)KtZge]0O$qW&#aZIhGQ.JP-6Sdr[$05+A@#XRF%65IT~]8kPI$uwHNsK,DwaG10AnF@b@5dAVcj%O1P$qWvumHsXGJ+4J3X%)A]+ZfD(D)DXxkQqZ=FU*?Wxm?jY#N,cs85HUshBK]1c0gV*7Yr@R]5S9WBYkhgD-DoRc[Z4wmQhl:1XkP$:oTE@X%gc58S-q4ZnLDDU1R9O+BU?:s,jB0t@hL]y*T0e!5df/E3c93vw/w5USang_K7.RKAJ=Ul)Q)!^4yE_=e;:-6K1oA[*JGBtG#ukIjmig90x)cE&$q@zm^Q?t$OZqzCugw~GRH?!-1FvDzq7pSCST:ElXH0ynugJcAAX0GKB=9bljU+nVvKIE8qC+nOMqYqAk?7Lb*ej]1t/+Iw?T*-:S.ZF;Yz.f)e_js8fxE_WY5B5W/;#)oFtao#h!J:6%/=OMY3JRWkM%ySwOK4EiWig92Nix5#mhVTtp.~lK9pQ@FpZMK2hW]9cb(Jm@S?8aj:LZqu~IyeFUC5#N6Q06BKnwaJjL/*[VpD8!1Gp7o^jx@1Fp//!k.)7[441c?me:k+6nyg+6NQq/c]@uQXJB98-/Xf0vCmicG!~W$:X?Hw#,Ziy^5imUs,QH,dN.8G!&AUwHu&y&X38/=uS82IfD!VRqZKPmXwx3f-iI1bu1o].9Fk&npP/O_7NQ-([68][sW#?~mVlyl5a6Bx9n^L[83BCd1=GiJ2?.6P26L1=M,vNjCBRG-.VJ*QrPvykFEYXoQztlkDNcF[Ucj2WGci8Q7#rinA3=(#mk+Al6PLMN~]60S2tAFqtY@$Otu:Zdk/N1JDumm=17yBapghX7qe]DI5k3YXD?s3HJaXtQvT4&+GDzUjZ)6KtR=iSxa69G6Dv/gQb_8;hUzAxZ*6y5rZB?H1gtys-irt0H?:[8j_7a7L+sP]W3ALmMzj/$qUC+dSD1Os1w@j:(c-1Xx~m/NB+!&d3FK~a?+r#MpVz]7hCZ=Wq;V25NgSa&O]V^p3I0zNo6FnRPTm3$Ycm61rtYrE-ARvf&[3Xjrg?UB)V%2W~+TgSpkr.6#]NniS(wlM&oOevmvTRs^anHM&%!yy=Q3c8NB%J9YOn#hmjCPrp%,7b?-A[hruj$7f%g!3$i+*rVqSnLn$Vvq?#H55*@dHY)aC~gIU3*(Y*Hn1RBp3l1j%Qr/kYuk.51);RP*#hyF^faosv!0+s$E3tXR9[qtf(upE#s82Pm8Znh/B%6J(VByu^favBQchjMx@ED3HCRUa88M[.RcNeuE~/CIZliuC)B]w.L&qFkmtzuvf3?;hrCHzE/oUlZe(u%jirfE+usY./?lGedrsm3eY,uz?~/n(DCPSg%*%r[B0cof/5E/TUgIXRLUOkD(-)Hg-81t%k.3g(Z!UENp;sP-7&g-6o,j#k=x+OH2bGQ.ccWjH8w(sd4w:3@jx?z+EgsBIrAU&,I#LWSJW~AV[+TuIXr6Pr=4lBiy*pJJtO/a[Xq38ow__P[/=$3Ul8o!D++28+~13To8ieO-fe:2%=7U5Z[W?:_Bb7p7M2:,SWOT[r:][dTtUG(Nk1_4Ho&yiW0~bK=HQV0S2XnbxbQ_FbFkCp+Hk_V;aTxw=1*Q?OkgTi:LfrmU3FeQ~U.kN*V%#8ma~xj1&^QOotS8G?/9jTLQm@1,7B3z^R-[IKrH@W5dLk1nlb_dFQ+m&@[U4ILgm$TN=Qhq#&OZs_Nx%5Bo+y#KubkwUJkHYf1qIH8;8eV@HxMfgK&csQ(#^?l!jH9!iwL(m)5A?V%3EXxGQU5Nd3K@=@sJfGW5Ik[A?@,;t3-ABtHVVn,u]N+KN2K$~pFN%,l8f+LG/!O=!?EP1xlEVZ&r]jwTE8c57AX@&XNM_x&xp/nI4489QRAgY!*C_4^Ey9THZVJDeqk-u^y=DOUw(IM:n)Hb80YBPP1X5=sN6XG2NmQ1dV?Az7tXM=rwug=]qTPXqtHP_lsEZ?[5Nr-]Xnhx0#eH/Zlz1#!a4Ai.lmdv7wh_2%i8;;~_A1s:NN_%8Ew:EMK@yjQ[7WNq.w1jqH*^]EnsYRlVq^Qn2JV]om/0Gz#V:Z9DrflPP3~c0Qn.Ia?:PD#DLH5A5kVL#%#L^A]4~v+$!faIRoFQqK6tP8zMa?3b5o3+XkTFeE3baSZXrpb(Rd~s~HQV?qmQV+qd[o_nx%Ek~#o;uF$&j3TgyP.$8xV6056O-.co&*=u$gCpAg?J7-TR;T.*;*fa#T&AG:]-$XHg8D25133T0U/9M%DWgSQ%)4x=,)ha=xElPzl/chm=wTYohVXJADvkYUpV*?&m7RP1frL1nLDXMRamJPYMJ8oB0T2dC,t5.NE%?VO(_Si$_hG55*8Zo9EAaZUn%@K]-*_dAPmG=OBg6qW~b+xhwle98&/XHS~bbO,?74D^0D8jN:m.Qk1iI?-@4A1[T:-Oeq7,-2:(O[^W2c%3z2S6EyBT*Ky@vsiR-Z2B67iV=(;Y8~i7TtqQ*k4Yw;qiku0SYs1/HLM;SCUl1Jzl&Q+1c_z1W.SliEc@hZm2DDy=*o#U52sOrfzXV!PfO-NYfI+HfpmGnds%)A:SVzhzScVJJin0PWuAm?)f]AOgC_&@=amiHbtO&i,.sQH&._kAYkqFat/2Gls[Yw&&v/Pzq8XkxJ;KMg%CMLrVDTtF(K1r#%zTVKrJRxMlNI_9BT(H;iKsQv%T8Xf-BRM9bQ]pj,.;skK)6H+O$Ynh8#4?.&:ZH_)O$*UtB9,e%5/fXoA+bta1PyN5-aC0!Fd%9bag$%LBqhre+nB82*pO#T5zUVGUNQ7%p992D=W!7K+d#mVODP+f#)%u%Q7gkOg2he2(S-&f2Zmq,[rHBc=;09PEb&?^B&hc1K:uSOK$(EJwAP,QLf.X[;BrPGMmgY!oJ@Pa2=cuw$aW#?+.fU-PU&htJnBss%2AMmZb0Vx:dRT%pLxxsvM$WNq[4fQSt@eiF[zZk/@prHLb]2:A,UU[N8xxYuM+t9GXd~4=I8W-V&q7yFNGYzMohtCtk@Y@UT~O70La75[L]fS4=_y.j!a*Y,t]tJ?Tp2n?h,3*gmJ=54Pk?N;-eyJc]3QM4P1PSQq#,$#oc^E1*c!c3d+PH)p[i6XQKV(o1Abs8iA)Ve~a3tC&wvvIyjDw?y(m($Otuko)RHA3jjf:YCcOgOWXntV/~i;;e%,]/?OPEbk7%u8unoc@Pdw_AlIw:K7SjaxKuc?DJdz!Nlh[,4_gKGcr5sdN@+$jsIJs3!0skJ4IjB#SCJ+O,nq4!B&6qdk?w]WN-%/T5SE6ok3J,0$ShBpYtxiN;Svo=gI@2^L~J1dN1?EB8iVVY2~Ow)3gmbS9BhraBwT@38JQ8Rz(K5Vn)B$~$r[UJ@Qg_+#/,+5%i~[@p?(48[T*b/)=3dLMYRcY$b-QRr5Qkx]bN:XjfCKjun;WNiE6MMkH_Fh-bjgNMMFiD5La.d=^=1eD+h?BV.v$K2CYt99#Oghh$@$co(T~dWH?YFO^4NheaN942&~fd-Q$E4Y]m9Az.[0Sd/ebSKgI$Lqh6rh/[1d*TG7lC%[*[_@gOq4f2emNl/lY5?l~c^F[sB.Cr-ZkL$~GJr;,uJq32&+%-OJU-~Ms=lxVP6Gv+V]6iJmaoUXhJ!;5C$RpSYUX:Mc2V$]5-afsQgqyGwHdT]Ktm~^M;l%W0ZBA[*k&4jYAzE)GZ;2b]*FmcE[2R1L,-o+Z!8/Wo?BY$LsrIa)@l.KyL!6RMZl7A,m[8GYjH68L38_k),o,md0KZdQ~P*cKSoza^@=2%wLt:n,*BGJImp~U,MXY3_Zy=;c7H6Tojh,le_aURyRNdLJrVi%SjtmHK9$Rq;!RElP,[x1ljtFPAzm$igQk(FCU[i..CHE;$)XTjo,#9Fc@l%=DCI@X)%3eGvHJ:KR+E.7S7)f/TqhExerz(K42SgT%*i~.dItUIGXP4EzE7+N@#vYKK5,3^zr5+uNyq-h_i68!/OHKKmt)+Z1MH89=.=niC1W9O+KdH@MGX$8N79nb-^Iom*diligt3[y,,#*(cXLey2Po(^e~+o.WQWf5C+2]+9cXrGiZ?j0Q-HS3D#NkTvfL8#Nu]E89)L(t4u4MX)zG&ODlMsmQ[J]hyAOD9KJ@++NqkPvDj3O$Nfa#o+hg-0c-u+8Dgy#E#C6kHBMNJ$YAhFy0dzLXA)hAypG6SkcBVFT.w2=43WA:zQmeSo-)L/hvaRqG8mK=xd)XtQX.rgU,0+Sq43++t1#Se]tMFKz,2v.81z!XmxJIT3F!qMn_GLqX=O*[.z;UlBEH:_-E!fdgOSA$@iaoCF%4q[q#-q,8aPd2_c%)*!dyr(Sd1k4vj/Z2T@pAGRgmPRJ%bm0BMW].]wb:JY&:J~9n.Nml6[RgzZt;AN4SKcavD=.8jNa?nsFsY(06w32q3GKb1jF^qqKRo+Z$JX+!DpSlDeRQ.0k[Fp&8RZX6cuCzhQl@b&mQ_-Hku%Gj1+Ln@bh(XTp^9(_Bto4zc.N!YhgVkOf1zQ&,wuP?eUI.)jYY5~GqvPEg#@1YrnMKAo3*n9~cn6ty@8OOhK~3p?Y;g3aZlDSRpb42If^[-7onyKn*YOzn7#nVd+PyfR3]^Ju!L:W(GDFBhOV)?e.O,i/K3VO?&yh5qul-M1F$SQbe*uy85thh54qUbgWx,L_[7&ge6oHB%w;io?F;H?/4jZ3c%-Dw)[Acj0vP*CFe1LJ(uMUfJUx]g^Zgv6.Yer1f8;/xRgIww/RRC=Px=i27n3Hb3oaPV1]p&hAAYjz3LpEFi?8p65L+w(uWFx[yaZ2!^G+G1/Yt6]Sk)qHbq)+)O%!Pp^&^n]-uQ8g5yPg3p)HrXqH#i9ddQh:53$66TJp.SSs%~OQgI@*&BQhcY1R91kwK.Uxz[YJ1Ak+t3&5zc/z_+uX.K3T*F#UB^vnI?segOuhhD$_nq/&pq3j18$/.Nb=%@!s:v;)pAA5t?.&S(~NBDR68eW5Vrin@2l0!-85BKJTZ4Crmol2N&uts$]u.98td%P&71g9[^Rz;_=B.U?ROn.Fuj1RBw-nf3D69JML8DW#+~PrU*gr4LO.gr.swNj%^7@P#13y:&v?!3hEeH9#*@.[@s2#0@^IR=o!.o?l6tW^FK(QIl]M-t~70)jlay1Q%&y/1lE($(kVfyGlD4Yye)+,[$(^A!WoNEB:PRIkRjRS6~k:mFaQU%_h!B]HE78@#+d%oXd~-ud?Svas13hES^@r&cof+-$*=7PE~n+KlQ?19Fd?5Ms=wMW0Z7foO//uTwjawvMXoF/-uC8xUo;HxQU~.sa41Y5*qhkmRNae!?&I)%#Mt*,8:(Rh~#[LfcP4h!+_((F89W9,VQhmMmP$[USSA=b1MKo1PW2mHOoqSj4;F!STb?t.wb;d3q3kCt!EPpWkFj+ET%gOiC8+atO00(Ny^nqFhHcD++A_Su1]?dfFNo&yHL9kJY8)a.A)#Db54UZx+,l.)A_6!pTPWdcjK_QSL/5n:kR-d8nBnPXE;+JAl0d:xfK0C%;cua4k+(Z#3op$4HQ3N0D,H%k@hZE@5ux3Ug7(D#/;LtOfVdUFlvRwJ6Nkg0fSoV.=rTgiNP*h$X07unPUSU#c0FiLhZ;wPN(s2%fOw0r8V,3EEu2i6AE~Y5bA~N90VHr60yv2h~Oa9d+(29I-Iuqy8#BFYN1g-N3)UnkozAMfPfV]H9B)PLQEJ4OdSR-:A$4pjB.ZMGJ,xU12pGXh[1DMSBe)$K#EbMsAg$)iU?E&G!L5PONS+PB5$!td7EetM5$sAy,:XXn.-b;FN#0iEdC5MgKGxnyCR8/j8cT=@1FkCRGU(P$Z?[XggGg)3WiVwtq3K=ij?7/qD3-O+=jnMfv6=wxi5l%1PxA$5EFV7bfyD(B?A@.5l;4/(8tMxI@,Z_Oz(ZQa_#DQXu)MEh+vgR%d@-&d&S@M,x[Oq@uS8#1R[5JzR7GrG0mUeug._khpT]pH-~5[I?E:TZCQFhZ^YMJwEWA;1+rPzbxD$BQmqu^-Jp~YNI3ppoNb.v4C2*x%^HqT:$]#pO6aJWwIm(ru]Y_/:d(iS&UdG0Pvz[~77^%-tD%-mHTjJa[n.HR.qugY]uxiz9iz$f1nGk.9G[_GlL78A,T]KC&sy:9ewe&_EUbUdT**uM@O_SKed8aaif.PemnAfx!d3oz8iR3kOs$#/$Q,~[:*MEeb3QuX6laiIRhp=!3/tIK!K9Q[U]E&RCGvQ(6khB$h#9~VR5CEZ*Iu=B-nM9@*1vO5?KP)516uEJ4A&i$5bR$2]Z=CXq#z*GqGN5&ay9[5HN,w,q)#vi%r_Y:@wx;92JQOI00u*j1PxtTE(o!#&/6_pILdh+em+zpGHUQrx4:Z4t3*-;]k]VRd.z2F&o:jo1]goA:baGNz2J)1gNvN^CLpGtr4ldf2;nRo*Rv!s,$o:=HTZHHFd9e*L8#$:dqC1a1W=I40u4kwJ^uZ&P+$@@kv:P0o=X[yR6[;wvH*isz#DRtGMq]ELF%oL2]P5Vk/lF-w@-@FnGd]^3$$WJ%eNP]yF+rC3M_%QsDnam8VZY%d_LV:;ri3SMzg_L47S!Gwjpym2Gm]vPgqH%Aw-E^)qW9qVC!?/fQuJmHGj@G5!ILoe$!~_(g-ofRAeV1cG@x&22BZhF*1yAc+5r%GX1e2:-esHNM1w,e?3x:88KO1#K!y0+Ge.*a0LQdC)@/9,sfk@kXVjVk=2T~$&yj6;)nUMxgiaU@,(6vD_@xWibwHaQsg]cuX;ef@yg:0v8?HGZ2!RI9!AeS%EcFwD=_35YUeSDM)ZMY!;C2mbNc/an5zOSAwMZNOvp+TB=Jbh(anz697Fpuggum@j$&VH%eK5^vG(X0fO-Fs1h003(ga9jbyHUsXlmsHSMl@?kD1^eYa24Z((q7&j]=+^CxcS(m;(EJx9E[Kmi=chGpjgYWY_PjnXYnd#!AVWZN;LxRGz-c;K;EjqmuAwclI3rLNx:@BNf&zhtdRs2IM+PDdKsd)FJmE=!V[:lp_FANF1r]6h2a57jxqX-r2Z(.@&%1jiW5s00cNdVmSYk2XWnN07cH[yyDo-Ap^c+H89T,A%r*xL8!bS=qSc*0u53MNkNZx!LnmpLK1YB6$7VrG]=do1P~g&.07zYIKW[nKc)IZLv^f(KSarEL91FD*x0?60u58IuO!9t-@irExv%H&+ww?9%JbH#-Cpa/qIHrCFAa$R-20$b/rI8ID(h4OglvxHPzW]J)_sGXl7K.2:RcK6P&=.h8,=Z6)9iZTS0ib!2RKwecyQC05NbyBZlc&/Hkh$&oI~zSO?GChVYw*ViE.U[U^uCNhI(W-+S!EYLv$gkVfzr2&/K72.2rif*zZZk@dSwecu&U)unooB9Ig!/q/d_Fg;m)4oQ&(HPbv[N*7U=BcwivZUVNHSAz$o$5U?Gn:J!cClrlMrx-=hXVIK37cEg635H*vay0A#,z/5n][7IuXb2m(9;~KVlLfNTItZ_m]tG8y70kaz)Ckz6DaVvwlH-x4_$[B7sQ_ZugA9:z$6J0N@L2u_*1XKG#a0k-,O*,#VwuRM6@IsR=:57bQUh_y238MI,wyr^mIb+TO/jfRtH97ejqorJNZU8hTAAd@EC2_BQ*n)Uha[YHJSyYgOPC.08:?y&6FRG6~jVdvfI4&$Fp-VVuKuQdTIN2ru(/Y,71xhyeCnNlC0@bL5K;8DT9IbH@Wv^t9Z@)/WaeFLf3rFCFD;CXI$M-SvP,-gGxqCI_gOf-&ck_evKpt*q7QGm50mA5l;SQmNB8tqQWaiq~O@BF~m3BpAm]XEx/_!m^gN$;]M&uVl8%*Ic4-+vD2TlDi6Ob7v;-?Qp3v4jTjb/66BpEQd9T~%XU.fs5eC&ghhJZn=aHOm3r,A^v=3VXSXyjv]5175+5PD2lKx#Al.~)!P0Rvmbg2QKd@H~fe;B+6tv6MB+@a6cVHQJMI*SPo)!/[T(XcEwX&At=HjzC3@Lzz1GvDw6XsF0%MB?iyX$-9Af!Nk%r]8lUOHQ(P8BH_-=L920uqgN6DBk.vU4MF!z[rUd0YchEgKORG%%%)SwqZvk[fP+vlc*uytpROVxD,/Bg1l.A4mIzhuan.09Zs-RMpp72~!zT+E(dXS6nd-#d3XTWE2=c7Dxy3*!f=:p5VhE*R-vGsBYkVs_6P:Mbi-u^[pPB_xB25vD)XQx6&6l7cBSi4q9wFePn,K8C25HET:l7xdy81]E)d3fNvWCQB=DMeZ6yGQqzJNifY-jn;;IR]kQ3I=mb%PoVlG*P?xdmnO@O]-_l+Paddrp:oO]$~*PUn+H=I~t_0xL!YH(f4zl9g~Mg:AOe=OC0-h5+:MEDaP/lI:^3:;ZSzhA[;!%Z!9H/bhu5FD)QjyliuQUA/JBs3eZ5kB:f1TPX6CtiH=vx)ca7xdrCh)$P:JGUPg*vEapK)YPlGjyCR&ZWw0eaZ-2_Lxt^DVuNmt/Q2#(NM@:/R!G!5ufTUqF[anq4kMThq]J;S@=.0$AboTi&vY5^VuN~gjZbwPq2@%]iL!RxYB;VQQkE%[?+Drl-1zO;@iso3DajSA5KqmuX*;m7R4bB3YXo&czd/Hh%a[5N1k$493bNip(]mGrS3Vkbm:w_W2Ct@l*x_We+r:DEGh&/WfvGNJD7m;gD~SLcSuO-YQx*aZYEnUNB@n@kgI43DEzwy3fDd8d5YXDQolRfb!,siTpn%kz8,eFS@5ud6?@=8qZym*./_*fc4Ot6uuRCr65NaLf/-@-V:#M+;s;DNs$mDZ_FQh#dm$six4TR;Ny:b[=mlY?.(Ta5TSK#ZZv?k71fI+VG766HpoB^D6pL[Td3E(4!yigEop2bC4y%,paxgTlzy#IzWgHo6yTpc,pBw&AbN0-T5X0SdZoM4hV7Ep]Am[y[tW/q2ih~)=zFW8S5cOz9Knn4Jk:4V?pM0(aT%:bL*VO:=uZJ=g:jSO4_:LA+YKpe[G%1JYp,3m/;vq~]hrxXMlsa/y2L=Jy9q7[8&B^bS97KMZGt4C(ZXd]of9N2)R0tT~SK,v_o01!12U91?U=-Ms~Of#RFnZD~;Q%+BLyMVPWJfOl)#g?CFxlu9h&Pd=Hs$_;[r3LnW#!N_$k$sa36*&LYrDVk+y3rJ0@AsRGsB3%yeG*u^/8M#71&KLeR&L8;?].z1=U,U=,ir]^;E92h-KF(h$(&2ZH3:nwa:)]7AKI$nsxbsa]N:@SC9*n4ayJkbA[:J/T@bDpkg@wOVp)2FE8a&Y+~KNr[+E&cCQH2,UFgNvTy3qU8TnocMpfV*EIwc/?A1bE7/s!Y!6[N2@R?ysX]?@MT:T(sCVqEMI4j5hAk8dd.f5#8[O5CN4TXW,ecnrutotB:+CLIGMip#1(:@DLD:_Jmn#/kEV,y]6w%0i7#Nh*p9C/5kK@H?d41:mJ=1Q3TC?)~9W_HCa2C95u]%Ck5Ha/]7xm@_F&.Xe]+[vJqb/vbKOvnNaY6zgS.r;4+[f2[H6$7L1&QR6LDSsyu6dIbr]5EJfz+l!2V(39Xo0#%6*hzT;tH;B34Zpxa4Mm(~h-9A;r,-[HSrr5!kCA$/!5wpwHruBKAtXY9fFl7#X38?uV%d3QUF.B7Z^W:l5Not:qNyZMfP+_c=fpb;cnC4PJOmn/nW,xmgvL828&IBVWaTZTldc3.Twoy8X.R5y;515KHEU$A6~]x.JT@+*fec!)5hoL6guc@hu#VWVL3T=7k]hm3EDQ=[@Wc)O+&d[E%kM2t$Y&w8RI+;nSwtnQSx65y([W-%Tn&)0sZ:?gTSzKm.1E$lFR8N~s?-PgaI;Tc;!Ce,4n(xOc5+)TG%?(YSAPHe-fcA@CxI+l5RK=@t4X7@x7&b$4NC,N/di*A5NbN62N3kYfP+~AzK08_00bJ:&[?]zIlnYG0q(niAl45/(?2YRWh?u?;%Oh@?ltEOKLxgSW@5^H!*Z0T?-eC_HRHrVforTW9=Ml20DV3X@lQ&nqU#itZ:1MrCn4f%(NWOwH~$$XdyHQ=l.$&_udluNk9Rwym-uDm9Z,W-kH~JZBd#cHVZzyZ&fmX3Gkef32h3.mEj)2#yxxW]E]7,ahllB0!i9F3b,7-:J7Ey&[AR*5@8ODn$)69%gAW[mr+^G^F=iOlZ~o%UZ.KXd]Tf07zUPU@Vkd?l7q+HsR.Bs0JDyHytwMl4,0YTZx#uPZR@=p(XlaBT#k8qDVluGhorU7P/v3r[@(_)t?RW.rtoh?9m$-+Q&R9;i7&c)Vdf%@cDb*2K:q/[mO,INBuWu.tun/n[SMA!cH7Da5+dz];B).RAotkR=Ur=#,2sNASzbCTjKtZbMg4;B^E(8s5GgMB#;B?2Q@bbDZDiVMzkS#Nha-yv**1_=XrEnlXz9hF:n:PUPw.H(&z/5pUj7K^T9s~@SW5_c1v:FRpIMG=a5Z[ZY[n&%4R&L(iDF3XKLVMv1ttv=n)eSxnipmNTuChpxUIGnnz4vh]Qt%LJhgM8E7Ac7P#sUp,M3RCVK);[dz=4QO[[kmi/AhvU0S2)7mReqvopYmt1?jldQUN[[Sstr4#bg]CdWD][hIIBu=PtajG[ExN5:w)%YK8(%fiC:FAiLMBUwf:%&TY%IP#]%0tB8(t)yR1.tu](d#@1tynQ_9brP2_5CSb)&o%V)]JYXQyN3I.qBMl1yk%(_5X/VsCbQra[idskNISDoA,j+lC2B5CZ#-zR#2sIv-&JgDK6+#Xv9m~o_dJcia,vlcF%;k)Qn_~pa.R,xPJ/yDeSGh?#p:./05s;MZr4D4ss!/b~wd#N8C*~3.Jj0wZ0v(feTwfj.,E%r03I%YIDb~Hhp).t#4m4S^Bnn^kWZ#uDirfMXYAY*i:%fp8gI7V)#KhPD56s,M81[W9[d,Z$8V8Rh9zV]9+&e^agzg)*M$n$,kl~(^OWC2aidKW%%&dXTtr%s?=SZ.cI64UkSjh$yCvC(7m9S!V=ST0G8r/3?COdYMLn4BTt7TBMOK^)V;h8tDBomrjD;R6[9U0ps.l9ct+PoI1eBnF[u8WKz$;2aduu^8SmHC#*4Qn@Ci^if(+v5=IQ]n%.#oK?[xWCLE0eW%^C-%YW+PB/]$=,_T(g6mgt@6-c%4i5R4R2Jo!)EDUFj3xonVjJVEUSp,D]u4h&;xVYSQ3=gr:RheN:K=NH!PMUN!F2Gpkj^*khVBD9qY.Wi^~#AOMlX.G5+J]75,togHzwURgAO%1RBSd5NFc,U;A0lVc-m/TV@(y)BZKw2~vk%t&i7D%:e.bW4Xf@iLwL=f/Wp^kHfdE;+jj/2pZIV]6.8CAVAc:X0eha%]gy;G?)X)*K&J+F(C6[qJg6*-DE?qg(Ai+wJAa[iWNJIdZ-.JJRpJp5]Uq!e^OC]zI1OgB@DD7L9C+1pbGfF0u4:GIg=_C.Jtzhx+khC4NuRGOVFSKH-J)4ht]5D-K+%T+D6;Z;PSt^Lv55is%#cx8@Ac!fz19mDR9Eh6?-:82)mJb)!88vThU~K!u-K(YWVs9iyI:=u~?[^7)=2B)Y]ntu+Mud(WD(P=?PV:NCmj8U;A1KbmGN4A.~-o5+k=GSom&]CcUw$WLz&)8z_rb#[n@!HOGB!b9XQZL8yk3oZYQJIb30OuC;ie%dkF1SJfN;RWsdx347-9++F#*UmOd$Rzm1Je?8E7QBrQ6JiSQ0E:A#1NicvMfs%qnshfG6/.E/,fC90=d6ivzBOt=$(VW1I&~rkogF)fo6#,m]*/VLV./^QSR2sMc?PR~k3I0%V7V[k-f%c:^(EH@CtLQTiGPS):Hhm?kwr^$)G]Dk#x?Z!m&NQf6x&u%0I=kZ#H~_Uyf:$xs.,91+WcoSM=0-Y9l.at9@$/heMPMYX3BuKD),/Yx(I(xaHtiizat3__LBf&??)e;M=Dd]uyzuWHE,-pJGXZ9ODxOm/W:YPdW+Q9c@,F@.&moBIB3aSdXFhwADMV6$GKPN,v4Ax.2CwlOYz(FpWWlB#&0LHneIcnNnXWa-4tWK*8I/V.)Xb-HIts^[kTR%Yg_Zf,Q_j^VU):dk1(e9e35u~g)+m!TRL+)xs,E-Xbz7G$P1)A1ipAblD%@X9GM;avpa;bIbQ?RMalk:Th~rPST9,%#o;sw)trEG=Rl,Jlvho3g8qHrL!.xJZE(R4IDN_]JoC9?U&.Hh35j@Dfet.!&CH8npqC]T.s07O-/x8@*mddiAs_pAL3OG-%MB,EsKN/qiBzg/(#fo7.bO6!p.c0zbYWPSp7bGwc[,c0]ViqY7S(E^^(sZiwM3pXGcP=fI4,a.gAk;GDF*htAYvP7m/5Syqpwf+x0!BiwF1EiyoC;8hs0Gv]AffKM8A_xcNr*jD?Xmiy..!d%;,CmkXR=J@cbpHPD8r1y*WoCL0*KRoQKqul%_2C^)DRr~afb@-fI+F+PUQ,6PlQ6Ws$~F066(+*IcS+w)Lpk^Bfrr!7,p(MK?;jUf6=XCYZ;7uEL)%u4jM2luCAqA#L1yc66XN%i0&n$UCF=V4lredOJ1R-LZo*NX/9AtF6R&Z96V]J5PI+UoPi4vA55M[Mp?!3/9?]J0Lvdapuw1_aWkG_x?4huLYE^sGBizqlAdLG+(PXC.E&Y9sa1TbG1863b.Yr0KUIi+Lp.--/nE4GuohXzo+_e~&_on3%3Psy)H,at+;[;?;Nk2LQAW^oesdo#JT6Fyc4t3Heh0xI3%y-r1:/Sq3-r2ei$DusBZ*FS,E~@FaG^fn$pU)m6V(@[DU80zRi9PZ;Vt_XFAOjg#Jo$u!fj6TLRsgic@KtgB0-gj^J9$Fr~w3zGs%xbBHyvm6c(/,l7fM9?vMd2m5o?A6H0K~O5;wz04tyru2^vBjBinLzK;s]aN9hS.xU_v=zPCm(0ot6Dg#nN1V1!4O9&0CPfItKd/v;Hs~Qu/ZxgQHc5tyHZd_/Rt-9QV7CUdRDg:R3142_)YtrG*wDs?1gISOHgn8kBAFEcS(9i#dn]#!$%n#Q1fMD0U5Wrfz!U6[gBM12KL83x7naO=05H%h=5am?.K!LA:@uQ(j#EuO$4XYzyy:U?D9~TXQekc(EmIet7:g&!d9/Sp2j28(/?uW0wK#19h0u6dfb&yVmFc4_iG-I/e88G]T0u5#sX+c4Flate:BtECjWM0:KU*cwGcAyYz0&j/$A~Tcj$MZu4gUFD(X1=Rugft*5&J]^9j6N9kXl(pszcGdmvb:WlbPBiIxdr61(4(wNu2Od=4H5vnqvDf0ML$DYAozueo]3f-TJ%.f-SM9jSA7;XZva88uX-PDMDG;JB6/78Q;~OsXf?d#w7%B8k]uhXB?/O;4M9&E[vuMd5Nf&Dz/j,f.((3-%d#x5=yYp8Ao.4ti8$@0%3aS[mkwIZ4tL=:]23R/d?7Wm]TJsX-S@c/AS)kC0~Zz(]s+vVI(b_+1!6b(pvDNjK*xYEbtxyU$--0tKj.7P715M$5aWX4/L[DEB*k!bjDUk*h/Jy/PvX,Ead&5*&@A.&A&$,Pfm!gj)Bb6J=ryUYl*H[FkLKP1;O9Gm1L9tNVvD7[xkLK83s?jq-NukIE8BY&d89p?5l9r;7(V5s.8/_DXV:1smaoGB!D@6A+z_*z#Codz$=JCQ]l=UYhVZ(!s_H$Wr43XA$ymt%25[n]9;jrl#uC.dw%*WUgT;SDW$+NisMNdNn%WFvRGNtdM~B6f2,noyE~xN6oR.e4X=l1=HxDqe,en;].w+tsZD$n0Iq1zvSCYH7S1n&,.]8k6M0^W),:iITP9j57&/GF^fY=9e!jsrgK]=3~2@%HHr+rKsn0MbZGRDeq4+kz$5qGKI??0K(RJOV1pEkVazz_QQBoZK1-edl*P:y(yrcdcxC#NGrleb*!8o^Y?ljEEWK,PG(M=zWi[.~WjFVBu9uZ[;zj2]99H7I+vENJ)-Eu.M(Wh,!=GBLLS;(]f3tK2C^#t2LUeP%b=i9fuN@;Nr8gxQdbnn]QV4Sr~HOjKk75Nmu-lLDh4g8Po&4RBT^Jn?Uk5%Rd$Kd7n6Mt(e[gJz3rfP+_IQp1)[Oe0Oz2VdQ;9@/^=tg2xf[NIZbXGG@.4VgW;I7miuMa=PV,5hX#ZW+J~6tl_P)7Z$6xj)%XGDZWjwGhroizjb)3n50cie88P23u!fPUXlWaOl,[Dy0JJ2BnUG4s@H3E!uzHcljQ0d:oHRFQ,j*UZJ4Bf8[Uc?opIwh#d=$1Pw[=0jAb6U/V6[Gw6Hnz*e~sMeCm]0P~=43eWxr;b!(Z/B(el4xb%GXC2V.nK2xObgvjwJ&/o=Pmr0p#NAeT$!xB~yQZ%u@jy6fu@^uHdt.KCy$g4B?mh+8EKJFhUX%-pp?2YU1,/uR8p3dEv$2E(Ak.zRb?5.x0S2f+avV3WTP9iC;/g^#On(R7gcMIaH6tIL!BkU[;A9yspWbCgfQA*@g#_YVClrBln(4At9AuR%n]qyX[g0T$Qdg1.EAzXF2_xktF5yS-CGl*E5dEqt:N6[fBUv*vvj3Bp]k?u7Fh!,85W1K^/!P%lIMI[+@U]F#p*YV1dmzIIL^32shzF9caIV3KfFN&e-?;_I@(24T8vuh:w8-UQ%q_$mARyL.F6Oqz90#b:0S2X.Vu$j.$OtvWe4x_xz6dr5&f0d:Jl(+gt)$LxFW8#wy;Bl,FXh%2Gf.QDcgdU?LBuE-&.h0%#S*Bem!EVE/:,BBf!I?TC%18^0$ltLOge3(cqx$_wa?f1QC(Hkhur]!8k.u/xP#mT+S^/IdS,3x)Or2gDA*$0oDdq_$*io9dSF1-IwOg(9Z3Bm*PR(l!Kzr^.?4^p1[T#US4Hf2(pdN&fv!_nM@aeR5$FaB/snssMjy$Hj4~zfDN8V]Oo5#7@I+M7@E[;L4M?bQZ=:xy5Nd4)8@obw3j2zc4PjO(csY~-sgnGUPVMxrm7GJ]#wlBo0S2]zGcwj*:m[dSC#puI!V,.Fv)6+z!Viq6D,tD(whRG-wQNz_[/:Rbj1o]KP%oA+2g*Z?qW_N,&zvA65XVjtBzhu&Y5drP9por0X#Of/aM_pIur7g4E^-UJgIJ7%Dh*[,67@JMnnZ_CkVHgRnMbJF:3dLir_1f$=-!tnJy_X;tOOc@utZpIc%UHED/rz)R*bne;uu7wjsfFZ+SVVTW2Qe*/-ge,j.X&b.jxxy2N,n!EoLNw(t$fmUoi$Ja%RZ~IY(;mknH7BrBi:3g?FFqO&oWO!Jv/z*VDuOgp4ArCKZ/nrFDVxcN%=XR14XEs5,ZqXGCH,,=kF76LE3K3QW)^$uZ%$WuLds)%-t*ZD-Z6kPZddh_~HP@1jft5l1JIT_7!QP02r@kr([+DI3(@BoAYW7c?z)!,XhzPMU+Lmn.:E&An$3(imAUBz@L7yS$J#Vo5KVA$,lxMF3ggk2+qRDKzOSOTa7)&f~.q+2F#I35vD_w~v8#hs@=kb(_E?3$KzB6i5]IGp@u*!hhNAoFY:OcW9GJ.Q!/V)_h=R6$V/C4EvU!S0Rs$pkQE%#7oSJm-/UtKfq3oYHEXg&Vf#@7a_46%y(EwRl7/6sGEtPr(Vxc5_;r;-$fqP32$:DgFS-[Y,R)OpWi;bK+6iUfP,AOJmCwaAOsr0#&#~ZBwJhB]I7a!IftM$rX1V)oaF,sHLUx*6wZJUS(iv$Rj9Z&Fltd?Ki9Yb0fSoLmb5,VIdDEWxeL#nxXdw:0hXJw(dZT+o*)am[=f7*yi$qg7.Cx)usndp:2jMA1RC=8g.SzCKp=rVA_h!VQvx:_1RCHpDab..:T4#*K72!bO&5IGS!U;NbpZyd.~y^vu$[3iLNZK7vqi^x5+yKuZGmzIYZtUf-4#u5hNz1kPe;8w42)ldyl*t(0J6$NFl315*~pCJQ.j+K.TM?~5VnW~e]o_E26iGkE,.F5Lo9U(2sJUmWJq/:upQG_C?5)sOB6&kLU($W&vumy*yn1LU)UZ-XQczN3-F?LYk^ELQ!hXeeiNTDwm_0N7@!b^GClzO4lrX!EJ?(xl(M0xan#([[6$**b/=I9CK=9zNrAvEzmL]ll_3JEUbqNlKwK(Z//1Qd,F)?ld@E:mp[VTZwEb05j%@yyeRge*%tBm(kV1r]LZA;9T$GkECU_5=8t+LQW/r=4Erj$O#6Ap_k.h/$9J%W:djWD~vh^YHGp91f2K(-zUNFq$JW&TOY3hwd;:yu#64b%_A]x+I]GTjBXo0PyD)!en4*xd=TK(Cm9cU_n5!p@9E4Hfd4JuX4cT1pERy?P*,WBlN-jGSO,=F$Po54I29KijJeY,7-%;%s1I99tc?7v!*&qNK)x:.:8:?#BxO:$Vx&/6]mf^t;;4uFGNkBiy&a$)L,gmGr$yUnP1%QT=.3~SM14?!~tR&m]ko&?foP/KDQfC=t/e;@opB4zH^h_&m7WC~n6stwhxOQxnkaX-zdq:nCOuaxypmOs3A5Nc^+=2,]*fP+-xT!]Eazyun))J^F?@yf1OsleJhP,eCWr~5BAdT#]/HDJ/;b~xZ5V~#G^XE/9Y!+hJmnK:6Z6%]K^L9fOTWhq=sl^L(SpjuENJZp5c86_caru&TFBTAg8sYXyh#D*ZSkm]?H4*:;gV7oK^5O=eR$B&W73zWct#]mYourj7vD3%mCGxwibW.Ct_tel~,n&Uu0#W4%5#x@a0i6wJFJvC&a??6kJ&+%ChZ]a:Tm@nJabjjk$ghomv6txOVk~W@KFD/8Om:Ex_DaFAIc:)uF3s@j;SmMXM6ZLTI4sv;rOJJCId+?Mijsgu^vN[Ut7e]ne3$gaHt3or-L?WMvq^N(Bl7D^P:@,~_16f(nS7H(Y2pa4y?@19j8m.QRnC-:SKJ0.tCB/(;4WEm$:B@zVb+n*B,10[d^Gf0G*Uqw-fO2ic@FK5i*^m]dbWH-;!xeSzn(^1hG8WI?HX:MNam;s(5B3c4?iAoVa@YPgDQW5R(5hk[gIe4#6gZUt1RBlmbML#*fI!!Zw+f[,YWEf^K-^Q%d85fzx&TvhuNR@/bG4ali:@EFXLVhbtpLQ=Dcxd-?W#)TaRKbO7TVi75Tdx$3lt&yE~U?9j.?n2S?jlJ0eiQT=RH:P.s[C3N^%jOo#^+*$klm42%r/^#)d2ok-3VmN56P334xDz#1CPZ$hfwViq:_JC2t3Yb9,4:/m^9rS[]XAm@r%jBxvpJ5Neg0b0?yX0E1s+!CHS1p!rbYF]bbE&AlwdJXu6lS#tEtkFetv1:KC_bqfIB;4K]UFhe*D#js&PwxZe9K&v8KZr42nZvl3P[#-d~iJu%)*2gjt/MOuU!R&Bso@C,~ARyKTJA9;gPyq(7Y#-]_mly~&yV:16!?TZenU6;zsV.(^7&Yh)zwW2#K!K@Q,fEue(8E++Z8QAvzvqQ#ZlamIbbzfcn_vZxHx~)T.w5X0*x74)M-Qd^w4/dbl[s_p)Wk8ZPR=YLZ&.BV*J=qc+d/:!2C7[0?x6-skT;fl))8[$ml;ny89&(Y[ki9Qa@m-)F$rpU2sI^_b:(Yl?@pc/:+Z2hrVe9/aLEk^U)ovRrkMPOK)(_Ag2.$AVds%v(M1svXVNcSL=wVn[YZ?6:[-l4,]Z(ElqX+7UHIpzyA^F9:8T9ngpTyIB1~!#Vk1tlX8;m-WZJ:ohXx?CLxk0!t!TP7Q6&lJsjlh#WVq(S+Y!x%K,OAf;+N1o0S2wXujxYRwVpxgt~)4sPaX5ZsbE)d0*J2fVF_%#HpuSsO=^UaZO?~d.=RiDZc@*=l7scq(.:Tc)XyIv&Ce5C*pZh92K)4#tpsx:fVj]p2i^hXGOx]YFY7s$T%rL$a7u2r(l.2tHmD]c*_?_(l%+^@Qpw~Lj5vF,^EoGFr;OIG7mU@vA~JS23.Iv*$;?.kJbK_.ylc)hbFcnMa%8[ucumbj13bbCgW30[]#9:$/m9H!66+rs6O*~Qo2_kcwO%3$PhHhLimb+:!zspfPBW~JIhgAR[U4LbMvOjW!aRGxz/Dk](V&fN5pqK/;bi_-D,v([(*PUKW8VmX]W5#)#?:D;()x:G08n:8#Y1NALn_GyX/e7U$4FUDGi5H*HS=#GqL^^#SRK~pbqkED+OhYmZbt@u;y&;vX5Q!:VRkaE&/a[:U@-J?elXJP1,~3UsFRyLzU@$m.5hy!/lbFi2vDpX1RBe(odkItpdi-ChF;BN!2t%P6&L1/2!WOUqtKBueoC^XN%kgBuOJ2uY87ibAa@t8F%W&]-s(^CHc30^U;A5JMI[6?-]gV:En]0h;+q_V85%6Wq2tv=.f7lK,RC/WK.dSjFW[OCws.Aw[-s!dwlPYt#MUr50-mWz1Oghj"⟩]⟩
set_option maxRecDepth 100000 in
theorem accepted : accepts payload words = true := by native_decide
attribute [irreducible] payload

def block : Checked := checked payload words accepted
theorem word_map : block.val.map Double.Row.word = words := checked_words payload words accepted
theorem size_eq : block.val.length = 40 := by
  have hw : words.length = 40 := by native_decide
  simpa only [List.length_map, hw] using congrArg List.length word_map

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank.Block000
end

section

namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank.Block001
open DiskCovering.Geometry.Basic (length)

def words : List (List Nat) := DiskCovering.N30.Lower.B17.Base16.OriginalText.decodeWords ⟨100, r"00C1&1@T0R5)lmwB_O6[0001E/7;Vab3@E78KMFp7c=YL3z]$:0;iPRfLWrX5DPR&3.BnZivY7kKu9iVAR!ktL[X%NXn[oR%=86M3C$5J0%nK?KupmRhzXhsg8;%=ivd1p(E:tdnjk@.d7;s3B6*=xK!DkzM1bEkG#Cx=Z!_16AGrKN3WPC"⟩
def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨5302, #[⟨5302, r"0^8S*2:~g#92XN2G$.t=05d_~Cj$Tgk.eb[-2SJ_fsg@WT0ohMUFxi6/]=6)O=U#JgEtHyXVNEteYQYV=J9)~o0wn~vKD@!oCNeqghELsmq30Xu[27wYJ6QL&ks!:84,xN&9Sgp2vQ#yAy$mVFCdd%LQvi(hkqYvAr5mzqR1tx]Tnbr&1i*U9Ev3HKnOF!4Z[vMO36QQC6a:_w~i1=56JL7k~c*c%Q5pWp#Lbc4APPK(Qn[a5N8Nl%C+8b5,L,;FvFl~lZ$:)@.xWCCz,^g7sl_0NMEo6JC33f[LUiN)K@f%nwd6;S&4Gqll!!W!YF#ZEGdDjT+kZsDzDZic19)hRV0p=Bf4uA64i=OljCft9Mvmg%3LvLqOb9L*&&:3ClO_0TN?HAYPt;5!YuTf#BmdoH[%(Ru_D2f%5?x(:2MUjdn8XpK3GuAA;[5Zx=(W?TnAZ&c$(dTVUs!wt/EbgU%FTRNd.6A#*#_63QHz#hS7SDrXaNNcUDP_/xc#$dQjfkP_85D44YRv@]g~-!:@(=#^F3wfDS(lj&%.z(N-nwoFe@5w^d?MUhO]SRqy:,cB$5wR1*D]S80$!mGlp4K9Z0TGk+:SQcp-F,$&jaEe@l7+MM_6U+xNe!D_jcFC:Mx5R,bFWGt=.a7uOixQfqrpJYyc#SvEHZEpE%Fi$Z[1#d]06]=pGsR_B?w=MCActtQF7zi?d8sYQe(ZE5P[+$k;6F344GWOO,lH+D0GLVDHtpL)H8JdQbdO1iGfXuUCu0O-81-VtbeSi91^I&Wj0sujq=)[,/=DKtFc%S?LVBk5FNb3/i.O+S4I]6U~7+Uj2e6QOMQC*h-T8&kmTrDifz)Wod:+:MI-FJOkW(mJ8/LDb,7fQCNfMBu$#$X6DZ;-ItEz]p&rYo#Elve&f4BZ@f&!+$a$FwAhi^Oc-&:,GbH8D#327jHQUq;UHOa?fn$WV1!EkOye[Opz*kY99K#cY8uE#DlIuzYd~sKR_42#aW9b26Sn:=2kj7jY1=kWc(7Ak4*C$ar_tJ8=MOFJuH]gE.%zM2lts?=n7DknM#$bg^,_HaIZlN8FgojSh,B$_;bx6?;;qKoB!Ll#Xoy$3TIcT7BnI)b/-66(kb^Kn?M0;rMzGJz6wWy5;8kr?RiqYy2!0T[eHXhmO%%Bf^]Cy8yV~,l=2.CSvWBphzDJz!J8*?8UPlZ!OSFcO]~8y)5!nnJQmYQq#VT;)~ZYSLlSLjDEHh7J;L@V#O27O_Xo[bV-6b5z/&d.0O+#0[6(8:540fu_/FNMt:L5mb=bJp(vyCyS~:O8JLmJQ[hS:Kw!XbU~oe%)jkevWT5:%q!AT7#,u(7j,%Z0-0#%om,&OWO!MNpCdLyBDL~RmeiBJDemWUqh~fEBa07:5lqzl#B?Y2P3oJh^X/a23ODh2uM.wp9YN^tBfe,C9!yAcCDKe&08(qoFbf.FtZa_q?g]7QOF!G,WUw/rP$[XQNR0LWtQGl&*E:W]tWUn_+k~KNFhR$=onM]~F@MA+1Wc]Dq@.Q43QAQ0~M06:%4J!;(CR-QX7oRKNTQ8j?yZdYs88uHma0oN,gW(ZLwm;Cca#kN.;q*~rKqWC.8uD0/XE.TMI?b^X12G2ZRU2o4ZqmcnHrw$x,,s@jH30?8puw9FiKqxO.eWY*r$ED~AP90+C?Om_H(?kwEB:=m3p~DI:EKQ$&_S-uQX14u1l8@WkNmV+X.#7EaNN[Q!%G1Mw5bHA1])9^Yyg8a*)nWI:G:cAQ]hA1/q~xj&e$3w:#%;z0$7l0a(-.Eq3gRGu/N4qDUK6HwIPe7E:r~x]QH)3$i%MCQ];IpL3y[[)Un?@OJx_QjPfxGL+-]xU@)W:9jV9[DJATqSu/!-Q6ryhR4UGCU.UCaAOQhVAk4nhO%VG4m#N;C4r*aFW[cN^cOD6%Cg&gz:HnFL.WSS4XP/-$Tm%fxxhf&XqOc%mR5m2SPk4yuevS0R5Cg8$#bQxYy~Vkk+&~+52%2B4ThqgE]hXCz661cCT$UNvFubh0)b.^$/2g$H9GO8,[J[KaEN]@1Oh=FA#^nXPoWGw4XZe=qr[a/6iO^a^Fx+f:SN*u]pjeG7Zi@~Q8VNmbRU0z3$BHGsJG!dqaUBhct;mqUtP&_A5/f!y%bl_~tK3rKeoPzjtn3/e&8RG;GwE,vgr81.o^P9!tFVEjsDOo)V.ytIat#z/0cKoCQ6Ey_x&djFnr6byHWo]wkdS@Z&gF221,Jph43i4y:y1IculJ%EP;[^s]G%JbC8a)wEnXJIck1k9.4iT^5TBP(8SlU&R2BmBKYl3(SJ6Xau,Cb.+sO1dls!KK71z.^5Uq-v$IA~E-D[f)=bowBzEd_Sh?H:JZTUgRXo8uPO=EOSRaC2.)Yxz01=UX:d#q%s;^jTqe$f!N$=DTnIkQDH0S10KEVa=m$OtnE,#Ds]/PGZ?;A.Go)/TD++.:Oh-G@r)W-q8T!BMa.;Nn7F,p8zUJw!U5U;9%+,hMDus]saVF;../yct;NA+U:*2SHY(p)0]XeUgYjYH&--9U=O9Y^*-8M@O[~o8Gw9bk.SmI0PBXa2-EvDZn7jnl):?vE~Et5D-g8D9$3C9_eN)-w*EOW%Pecn2!Rb[IrP5-:(xg47Yu=Sn7T[]vuuA*j9[Qw8$~%c$KK,$#O1/7@UYW9.pK:f*8(@Lj)f3]umO6f;kT%DL-tfBSa?w-E5[uuDt.;evI@7N1/t-l8ppTHJ4)W8N%vmn4;4l6Zy=/AdD^^x-7W;ZXYXR+?:Sdqi=Fd0E_VoK7i2Y:-VRA)??4s^6m9+tj&WU]K*l#Dsj;XHS%l4I9CAeTna;0-%3Dd(sQ0kRU_nJm(zJGNkT-pev^g$;[8?$eicfuH4k;rPI8@pm(O#[Lq;)XWMzqd^H-sbEw+weQ!UPRNUzyV)jMnLQaxsGbE$]h!~@^Vrhw@RK7b(4caG5k2m%5I1;Slk5,tNfnclMr1UPKJy.7t:v:F@-y/GjZXDt)Kce?:SR6]e^hoH;@ODRv93;%:P@uLjCRtgX91+Ey:3xd9IP7p~_mQ4wIo$&ms!3_)v:c*s-m8V#VRZDmFynZL-rFRvJc9A$6t@8#h1h=&u6@pFeh=t*y#Q/r]^9KR&HERh(zxrcSE+MNz/GI)h]*K1fJl!J5zyukgtB4xTBj6y,weYy/8(0UTCi-E2AWL:u3d7upz:S[/vu(6?@HjR8di_zz7E5PrHfs:X7t%Xe.S15/^8-HNQg~ZC0A770v%-_RO3JEb&5*S84j5BNEhee:4A~XKhUT6E5N5U$5Mc#;fde_t#cyi;!I~PH%LRV/H?+K5O2plg&I1N*dJy-K+lUY^jtNH+RU(/z8!&j!gSZz_Q/L~vyboGd/4gdibu@XeLXgmqrKd=Ex7#)%I2$zzYc&l[dklWpuWy;6IT1^tAOZ_=+(1BXaR3l!M&I&7Sn;70-0QB:LW7+;WqCSnw&p!fU!@.+ngiS!rOLoTApjIP!Y$stWgB7UNk~xSCoQ2xK5L$6*pQZPsV*4hRee6ZI=f4O7&+Ye:JCIw-.em~2/OUw3BMdsuLyc:k,nk,yCQabhgJmNgh&9-&mz;#6[@#QAYm,,n@Z5YsdoTDgM;AAtitf$V@^!gUh,i4f4C%Uf*faFICc[rH,![_pb%#Y1)krW&wzt7?]?8M4,USPkV.8E@$4%:h2.$@1#.t#fM-@)IvEtSQP]pj$h&TNi,@?nO&Jcnhnx@yQl7c-rCg65X~Dr?HJI1rZDo]:f3leom5(t,5Tnka06=9p.wbR*Dnma1cq~R1?x6+n0,~IwlEj]OutImDp9A~)jl^QV@;2~Syf@=)T@xOJ[7UK-T=]M.DmL#sxpp9-07;_ia&k5L/jNFWSi!eCw82:z+x0nP%ordMsDA]z1W^k&Pzl9$&OtE3j%jF.S;GOsZX4ydL@kFW2XuOY$V3Vv(R]N?Sce#_8t(=OaNB;!0jbc+I^GoYGofsMp/KCRwXgHTzz_AJ;iEjPl:O(;J&u!%hF^6?=zEg%Epy3bU(e+Lz4oa:Csf%8IF1@0Y=Tx~O$Fk^;Y)+/cL@OIH:S8/7R7=2*&xU8+CGiumLx(WAc5N%Je9@L/0N41hud1$ZN@5p?5^1FZE]ap:eR44v-W)B8~_qioyc;32;PWg%uyClKN^obV6ty@Xw+VC-Go=whA!&)4B~&W8fM,GAZFbsJIwTOoG4;Q:vr+v03gig,nm6u&-bT&g%ArX5GDy6OuGr#g%2SkVj5a9KIvr2BeBIgqj]QF[-(_V?=)H2UC=S;Ey()[KtY~Psn;IwngR?^%7Vy#9x6Ww0S0P^mCB3gAP6%C2_lOOXR#22jl8:J2s1QaMMT+vq#Gx~v)Z/0n]uMpNYniUax)5qg&B~,F~pS@23%hkoD6zA7ccmv))(Tu8_lL5I;1UqU%zsebT!n(W$m(0&X#So8G-#n2Ue(Ag7ut1SB=%_-7bcoeyfiFS3n3ebN%2vSYnnE%rUHhUP#rsp9GIt:x_0sPQr9JQle8M0u0[GS:4l^-1FgNS.PO@]EG=%f2?!Z%%n(%xzc+;jn&&^;oC&]dHt0$sTXuo7aMvyd5ALiUL3NKj93,$YS!k=uOB5@)jEfy-[kJb5]i.cHw#M^PYky.$od4@Q[MW]d^I)o.llC&gJ*cD&K?;+VqyV5Tjt;x8XBf?mKOIrZU^Dv2,uw-/C0Q&@?k+rx%]sut0TsOjaUSlrM*h[;AYI-qF$cEX%I%&8wt.kA^WF*5eU_!eoR:[ka=TtnGBvNLk_n81WEJUwcA2HV4JM2f5?7z;KEj^qf38okU,o)Z6!wGp_1K1+ydc86NZC?9A:_[5tpw[Ws4u4x$@.ogEQr:G5n4Ia6XY^C06XQ$RLSWg0/A!!GEQc.(aF~00#9la&$[S$h:YO2x3S_$6^~_qU)&7hhMY%57mz!(-&eUATHw^RJu=R5-Mn,B+lm4f#CdK:~YSV]69HISBzwrnJsdfWAeB#XiSWfvn*D;8NHkc%/rWaAkVLH-7(_(0S06RR%(CR4yr^UT[L=VSZp9FR6FKZ5HM#BU[JPorhx,IB%07QjNkGTW*6Gm;B4+fGxi2v2WI#Pn@+vsQb.8FIT]NL3DhVA!:SO@D/iUA+PQXqLggn85u(y9GWx7M2ulXo=dFyB(v^[YXK,(p7L:3M@(r_xNLcY9rf3K//%nZ6pR52jMCRB#tD:f74BtG!omyrBL?y4G&l~Q+6-UcM7bZMU$-9O4(KHjRFot^?A4#-6Wi1XTd*1]cqXG8C.@S3DeAoetFm)OU2]#.bZ=~-KtYH(RfH/1,5;!nG5ufluH~gYeL3V,=R/g]Yd7vQ7*ZPH)VT^&pFvtP]/-9ATiSAS:7m-XO9TLJ1XKAFiq5/%:OnT@+IdBkWS[hSN]TNa~R;ZZr^8$_57[!_8zx=Om!K97]43hJby-B$8gco,tk=BB~/5T6q5N!t)PHmSXJ6S$%lC([d0eM3ZGxLt3Qr3uFy0Rm4UI@!K81eO(!?tjBt_&d]$)4fUiSn&Y1,h~l)X@VP4P91QJ.SfOK!m0IM5SPHk~K_1%j6BURIsa2Av8h]N&K3^HczrykxH;G7_;*3PkfiD&?X9iZ,;+xaDAy2SR^3yKKnFpQ43=%A+-#LICmOP37C_++wDf1yf0r?)F2pb/i+gM8nJ_IW5g6Q2y*u:6KE4?z%C;k7+g4YwGIH),nE4h[5LLp+K.ZANV(=GO+baBJhA,ggm%R?9Sf,*:;xRx:4DrPcf[+8;wU;e7h$u9Lr]]*A,&fggO~H7I)B5P%gz@oFnkgcd5qX%6f;+59hXg2!X[vS(oqvW4q[[xI*RSbUIeiH8kU^iUyftAB1uZJTSbmq;+5,3pb%#B9ZU06sQ[mLvmG&**H8o*)_JY[$$wn3ASP(5+^48Ennypq9b,Vj4Bjx(3)tEOPK?4A#-z732pNdwel1;006=&:w7jbIg#3Agv3Xj3#C~LALzC&yrAKqrWDzjbAxc!C9DP3htQx%y@Bhs60R:!20u1p3eITBcpb%zJc!@lMIAQn)0E0FbPeEAan$!,c&Lh9eeTL]u8Ndr_NMIn$UsHW!zKFz[V^:t.j8tPW)b1JTa%fO.%.xKyN2J(_JAn[P?BMF6w_hg:L~)lh/.x?,O7ggbxbx?O7t]p5/EqN$z;jkF4UU$-3W]jKtLUP~IIiRcWTS=geozQA@B@4CSYxjT%rY^r3N[@Bk$Z]@G]jfCz%sPwX6z^h:wtqjw=G+twx9$VRixydma)oq4U!8g2mvVuJ_u8n;$t8L12AhHxQamKu,C/TdquP4q.V#rQ9wF2g=^*7Wz!]~(iK0%Cz:BfqgGw4L?S/Us%3Py3OTc-[_B9!cao;M$!+Z24oUb:c]lRVEhVFfyLbWJeYxkXZNiJI).x!w&qEIXJnJ9sS8oRyJTV^G!Caz/m9lzIW2+4R@5j$wFwwyh=/abd:br&T13X2pz~5ajZN9#ZyKzJR(e5B8SVbowpi8Absv_T~VH2z7UnVxKUnPdLg=&zq])bb/0*_mhbSr@oWxx&w%m[dKp^pDdy99HP[0XkgvHR_2F9[C8nZ(A9$Bq:&W/AB[obkd3yBrlYmnY39yIWNarCW-ScxQo(%#SY_Q_vTxe66=D1nxl(l(q)rLQZ;lT_x(Ry*N~)y8HPo3]bo57rUMQ;*j^:x/YTZPWN.pFsvDTe2F1zC2AR3wdF=c)4)NS*6uAJ:Z$;?W.*7sA]_rLcUV;ks,33r.6W)bH_1~vV9fMw+t74i0tS1EliWsqCj.7Ch/.P$rUVSc#c:#d6)+%Y&UHRSKZ2f:Fz-BjC_C.M::.Yz]-Hy6QE%])mYwxc1ONV:y4C.lB?ypT3OECJKLG_MJ[/m$:G%jUBHN_Ota$;bGz1yIOBfwXsWhE*hHM.dEku$Z%oETr6]Vmc?NmZ5=$u@OzY-[WPB#vBNenkYBmGRiFU8PFF5E%fdJ3cyGKAC@xy1(EB$h*9nj+D7(EKPSi1f!U7pM,jlfrDUP-wJ!.v^#=RYo!^W+S,74Q60)gEm/JFsNpLN+$uR*R6%B@-kYC*JR^F/.=JDye_BX-z?8[Bq6T%JOmku(e?[UQ]W)YzxCQ;fexsAZfwa_9m!JzL4HU4hj%v%tf)qh=VNah7f:)l+AnfGBVhVlz?QmEwz7CE$^tV/WlD1q+#a;ddBNB!5@e22dY*:m;Xgi#TfF)b8TgyDFI$.6mnD_RT#U(5qg6FE4W.(sD]qs)#o[iWm.(x9o;2X8Y~g(FtZbCnh)c?]tpc?Bi#*rldliUqbr.:)M7o![oE(S@?s;QIi55Mthd[..Ysk#XG-doGUHkT-u^$#IKACi23/cE-cpd?!X4svYxNGy:GNJSZP[+t:4GZa&Ol]6&UL^uwo6-OB!:$5w2DU/+$PNM!%G#s:+Hp_~b&+j~7alCl=kz(9nrO/l%eHK;H9XUMbfY+~?Pp#nnazSmT5^O_D~Xe;yO.cU=#=5X8[4%]l)Jy5j3Z_-(,)K5iriXbO9%mwK?tWOIjq5)B@0rRwJ#mBQCsnnUU.Hid6+JlCip0U[?MMlQ6Z&gL7UH4-GvB[0u1Hsp=_enun/Y@))BMq/VOIee5A8ae8k&e&!Xu$?[HzH&(P!t70N(B]=&xEOyNZZ!I*n6$&wxb1[OK0$rh0COe]DfpOWq.c-,fvISS1SRTlFkmX,ji:ISM7yHOb+6oq)Fo5Zav$]rH5gFQ+vSMw!+1R2N]Zqu18MSc,94AE9R!A+O~BfC9ij+C%wKT&6PC;#K=0E06dUsl2wB3=l1SekwsU!ugG6ih_kodz$f%slvF&uemud?THToYgT/uO5@CY$k.)Ng^Sb2v$uTQv&XSHk/352qbY#sZ,IbM,!9Gp0h_3b]yYg49kFg=kARVfFRBp.tWs,VRUuUvPx26[eGWe;vE*Gv0:8s*x^-vJ(*@oGY+G;E*5^YL7S4?sh@8SGqH5h=~;6Bg(_?~o*B;m*d~Jc#~%n,hDsyNV3RRr@jW!2xM!GNtFA_QG+48&U7_07OoNy/DgerJ*c80!)W1@EL$s6M:ZD;=#.iWCFmMOK(+)5I2YK&32]?3cg-6g@d7zs1Vh+LTf5TO/8i0T2Oxei&oBef;A3qb[KGu;atj@6A30BMU7jb0OBgNEgMo90Y)zRR:rc?qmg;GKte&0UeQ1QGsyuHEpl)hk[mHhl3EkQ:$X+6eWP!ZF2nn95w]bvK=1,LHEC3pRJzi^TT0aFPpau+Z_EMRlBM*$&$hui^.4dsPnP8$kvmds~d%S(HRsF4]K/Py:V(3Vuc+K$GOS_Dp:o#!S.mGo@6FGO.)?hpNqCS~iX/TUMyQRF.XHL)GR1T3o[G~=?R;G3!*dt(Rsx5t*@,.3lDB;gIav&h1vI6/jDTy[L!Z]W-t.3-.4SgU8.YSgCY/^,fQuvNWTZ(T=nMl_HjGgZ#Lx*[w/L7Tw&dv,N^b;rsPlDw/^.%g*F;?l6iFfeA#O=sLtwE+V%EWz/#ge[!pVRQ3ez;/gHGfM3E]tVz4-pd$CQsqHG0U0J@F4Qp1)rt@_Sn/Of7q8B!P&~!$B-TI]2^H?Ij1tR6JaueNO]V~Z8IOF0LTxw%juCcP-2J!D1AGDudW~/&O-Fjkkxc#$NjX?KgETsjAlr.9P/H)0SS1@l#y.~&9E_+W6==c.h=$O@0L=1*ML%MqZM;]+&:Wp1hTHRXzPEfdQlb$Bh5D#V1QRGB*Tmh~6,kTW90GoUtzaP/5*jPwLbLF2CJ.eeK**7w]qP7g@G*3[7([Q[tRg?2,psp/*9_.lo0O8UhRgKW[k]rp0u0z~vh_TeFc4-37i7b0-zik5fsD5;=VI*$vL@l2wsD6fQC-+:Z~&Dz#F[WCsxLf(Yio.R9Ro1a((Lyk9/a)2*E!G6K(QFaby~%/Iz-_fM4xYn)oJXQ:&nCYwnQ_Q(/w@Sl%@X5J^9XIY)AJg@qVVbrIOH9D^N!D?j)[XGVpB(P+O7dRzH&3NtG09n7YcQ/u#-skj~^eGs0LT]:SL=1)s7HS!NTvLv~LY8~8BLyNne,pr5-=Xe#06DtY3R0vy+KJrsa3(lSGl;_L*yW6u^:I7/!vW+?p,GnIlfQ^AU4*En@jTm.3wq:W:S6WeqP;k37RMrM~rcTvGJIdzQIYbzNQH3(-7$TlHQ?b(di8x*fV[3D6&L=dOV^E,%q7V;4ZUyBXW$.OlxRxtJ,Z$aa5HTtL7)Rp%ndPmrU*rO@yqcexCBVWv7N@hVa(VjYZYIE8mOd36)$;n(Y@YBcqw1WO&(q?BnQ3uo1(7+I9HI^mgtdoF)8KET87B*M_saD;KrB*zxRzLS#om)*Q0h.v,w7w-Q1[Nb8]G(XtVLvNYRno![mJoS-CrL(]6y~:Qftxu%f]r_mXaNB28RQ~~X#N1gf5RcB//]~lrKka&i9uNj(/l(QMG*.0L7hf-]fSh70u1/E=AgWhKtTxh25.^WXamRr=I91/2ZMc0mcW4/pew6tKtY~L4?d(Ywen?IfNp4^3BI:Tv/U$vmgWG9*n]L3j:.wXJtB$uQarhPG781/NdeeZG$SG*Q6QuwM~pd;CyeoGmQ1B2LmMiPW?+k1gb#f7kx[K-G~~:zfzlCgL7FMdNx,rI-*+uIgCxQX,!fqbc02W.Fz2](fnYp@EOsVV$:Qw[Z7:jKFsSs13uS.VTI/!?ow!XvZ7)$_*0L1D%cO3KA-MG^k)%60%DJH:bPerj2;yn.nZYXRP.cSf;ktS*%7~]*[Xp6F8YC;[BpgDaptj*h/W!wM^2AAUEt3].h*lhV56LX6HKi$%N;PolM2ZC6D+rhDXdz@FTMI6UmW(^,F,PMYUAq~(Y_H4Xt5b2&1sQpg9QM;eRU^.pJpy2+k~koq:M5)2yZM/e-=drsD.JL*Q;L65RZCa(W:.;T:dOq[Ny4!M*R^Mn&)eaV:fU1njgPA]=?Q[1aGWenhJ9u7Ullr[efAC/-nx8-18O7KV8zodhakm!%-cE*gqZiF9wtISKDOCcp3^#E)jbt8R@P]::2f?EG4E@;zEik&ZDFdm6$10@+kB(S,=.+%6u&1#!=*bR/4GX!ZV/D_(Kk^m:(U7%AAmkgw1AnOpQZN;U0Rs%.1;O0&9ZmE&P?vlWu=2ka%eC~NOtoHwM&qpH43DZPzZp73XJBxb/c%$wO_C6xb$W%)j6.U4dKNonQ40X(^D.NfZPTQXCQ^G+mt]c#a1(MvUzZ$%S4?F8mv]55xln].+(HmbS5-c/I#kWB9%@V:X=_sstFn[Rhf4%^6vI5+Twp]DJ5dC!e:Vmb2-zN)i4leH^]!9o~eL;LOhezBIk&ZGJrvvXn@k=5^cuYGFLJ4lZ,SRW]I?6pmWd/PQYT0D[z(ijfvt!F3A*@#?8y98:$,b1l7_&$[XFhVrANlZ-8FLBAm=us#7RP:w_KuYC$zZvnz]W?h!,aSw*0FYm!D0L-gY[hJv67Bta+xkr:0Gc%(8/UdjOm4rkPl(+gHf9fh!!9nxTjeBob!b8/8#[k3]]-IuGbfI*u-o8ld^cmfQ.4n-](-,Hf%/ERj)NmEPfkw4;H4InoLWqss=Oax@hch6u~8*XBL6Jasrcrj$Mjm6t[ghmp4Fb~!CF1L&^jCUk_MI@Siq*f4D!.a%gF6::4FAQW5ProfRY7iXw;-Vn:1p!Vrx=j1r7rdL0,[0+l.44,MB$jVm,ICqwHXKV3zp4JH@I,5fa,K[r^7d:=Lf=r;!hs~Om%VS!A2(H/=wbPaH?L0ONMQXSH2*!KfogqwV#vmO,0l*^mM?I]Zo)RshV^MV4rV/9n$dNzRBD8!6eTROKC:BIaP+[Q0mKj69^sV)Z^EC-D,OOaqGa^2PDXbvi-gX#24oz$Z/eeS/lw22:K2S@HG?~3Xkmn3Gn,sW-[%[_pb3=ech[f1F#vv5sQ:8dhIzR8@7K&)/Oxv]Q,u9.SV0O1J]b,JiF;gUkvx7Q]^$e,qp.L+?d3#Y0(+qBO_D.kOrCdg&U[Iq6O#^oYn#g*,%^0K9Dsu~?4r7mSQG:q&sp%bm~:zuP=ryABH+4[aj6+aJx?+I4AU7xeG1M7AZCbKVm#$w=QGIw;yTpaXFQ%?3E&]jXB-I,NKXL.Tq*rsYoI2W!/4ifVBtZIJ#Bcs=cC1k%Z12v:El9D85&nf?b2[m@~KV[XT&IJ:Ls8MgEIvMvC%C65.*U,ngeHumodOWD^;/e(ov.vC*pU(LxDJt0u0q]Z/)D-qiGp!jf0,XmduelNEd9Jt,kO^8b;eZH!^VIQ-[c8Bzz291JkHvqXsZkQ3OYCUP@JMJ1tqXVcCRUEF0/fdh*a,/*_qk7P0_w1-x[*HWC39!$94@jsgtKyOIdE525+^2iR%Wtppas!_nW9.JJvLGVE&zs5wmOgEVi7EWdAn1R1LvdbQJhG0]~@,l-#IHuYPX@]T9dZ[bO*Q&FSCzW0r-9EE5;6-o1wi0g?:*:h0svXwcn1?KGP8:Ex.6#8Sz,~HmMmp%)qaCs@a-VO6sb!l&~V.c,qfvx^mUtu;s&mzp9-.Oel-V1D~mW&@7#DwHg%XFJ.DTq&PSbxqfO+UasOc_4hF.ZO~*[uokL)(z0LM@Q3M0tO7t~.K-Q#uKySAt!@-o?2rd;p0Y#(!Wbb3S39&k-1i7),y~z[)s!IZ,i5%x@+Sj-(hsqSvXiu%^;zIsKiq92EtH9?nGva1(/[04~5KNhl$S6xzN;CM5+tf7DS!;ho!Fa4xzuO@_Y-x]sqy=L3[0rL1E[AYrMq#S?d~5F7iaGl6:gtkv%!f*!$5)TW]1te,,)2u*X?*lz4&=Nq=kPW~#Z7l/iK6P[kl7r?79[=U9=+LV+q99?51yGmMxrEU,qPlTF=Ic7jR??N3+Tn=NyCjka,yX^s2:2L=$nxQ[@Kq)]$y//)-L#uwWd-8t$DNNF!8Jps:4:x!aV9txNNFDd!dNjX(9apV_y/(A4lz:5+%;vw=ZlnSXS-K_d-Rrx,i98UHjn#tj8+t-CRY*M-3b=u7EEQ%-OnW.Z)*!Np=in_yoI%@BvcL#4ouz)BHI=KDVIB1L0fWQ]IshQexLqI6y9w91l44,*Cl_z]GugBR3Cjow[X-B$:[J;sjfRs1V1:$R!RtB5Kr&3qK$ya-#FgT3Fm^m+D_=vi[O7v,JV?.81u[e0*ofkZxNS@G8XSeVpvYDnJ%GW!f^58gaqw2FsaOd3n1p27)=&B/A)Ry[0u26nt7QS8v;d)cUq1E@KixwJG0%syCU?J6TWfaYG7gxtG$.12V2J;(8JTa3R)^ChzE$-Pr!SzO!^?hx4kaa6:_t0[S3%m~%KjyDCli8](t98PQX[e;Fo0,F*g3_0SC:/?GAy:z@IS[H1UPf6hv@CdnR5/5BQImGP_#*%sr7+w96zqGg(P#YBj/PvyI]fH*_u[@+wQ$r0T1yMl,nW@q=z1]:,;;$/y3#_%XXQKtk^5WZpGJXZb@9UAjuU(d53A(JM:pgI2nr$f--3R-(~eiCfQW&-1j8Q*Q_7sPz1*h2/nl5!l#]-jG%BNB9*ZgsulHY)pjf1KNusjjx_@,+Xcz?-Tgdi1B4y?EWjyns3?$*#ePj%2tYhp)Ov^I-wj)sNtsc$%OyGWs$@c;YttPk#yG=YKVqVg6VQOewx5cO3G]b$9zb^sf=I3?L+gPBJ#aCh:vdMv.9D!?S+.xV&$7Hr@Jse3AeG[a9t8bf.VjNG9ex,dP@7E4QIyxW3a-OhCJyea;]E+06no0z:28$%T1#pwEk43WP!MOc-@rDtUjTzPf[!ugFx(FmLtoO9;c~m[&v%3-BWvJ*25k#2W9l~ph86!F;Z,l)Iukh390CmPjhX7(/,;1%!@k4(^G~6aL)~ny5O8cNi/vq?C[0Ik7NBv$n]!--QBHfR-?m/f3CQ$E+rxvjmH.JV(4$D2)UW~!fsam50_lX0O:huqKTi8wr~,h41TUcxWo_3y(Sg-IL.AX-C^5)((Lb*VGB-z~i4qn.R?+)rg6=SlHJ0a~7$ClBe$_~M/$lD[:=,yTMXV,*6Dn/]WZw&)OX$-yCa@#D.(c_AVKz)_kI:x4W$:@-Q7K7g!*GNp2]IA)X41zETRm@Px$7U[EikzNf^y*ugnfHG-jScpEng[Z;zxsqqRByupa:bEXkzSOq(DH.t)c/e4r/f?x:MbGBMAtgYK]PSk,Rmn?UaA$)w:n^8bdWbj[&/JQ0!Ke@i$5+Zs6w^p)QM=i5ps1idr)MW2-5mE^HJ+;FZUF5YGi7SRf=I+%Q1P@6j@_qw~,q3vC,F4,(^DfE/amUgR)G]BZo*jhwQ2K+mKx(FoZ.N:(=)oraalC=1%(FW%h5Y!MbIpoBr..gNHizNAz~PUtE&loxFN+*a@WNbIK9e3wug)z0LBGr9z,@ReIL3#!]#OFdzp8C3Nt@3Bob=upX_GQGxVuLF754CYq;i*tosPy[Fzgze)H4#YoWbml0r#k@**ZNO@vX.#sB8Fz(b*Q9_0g]$6&n).+u[6H%0qS2qflvDBn+YAuOo2E!AaU_.Jg./IvMOzfIeJJg;CP.Nfb:!Q?@xX7QvgwX;Nh5Wmi6G&XGtIaa$J1:?1xho;2!a70ij_YP-lX,]JrjiQ*=3vY*Y9wsNCX+W*6b&Y/RhFLY/Jxv*_(w=xm%NCqpQ^.tL6wLyy?*00h]qneE%B(1[OuEaNDMke!9vBhueGB+up2y?ppr0%,drFzoei*ou6jifs,S;QSzt6K!XeHFvFHv9bL-s.fzp;PF!xm7NrYKv?_h/NJ_0m?&3up)Q$oSW,P8ZUZijk[9,**fLSsDzL*FzY$St3BFK=3.aus6T25dn48Uw*X=GzNZu#xBh3merzJW!Gt%flZ#RS~~o*W4.i4rK:P?^@55y-,ym-DmcgDje)9ht/[A$vn.k@N5zlsF,IIu#Qf.A8MEhX@poWWZ-Q=_2fg/saH9#y=2,SV0&zrUDGhrfKgh66SP034U)jpqTk.!VYY^.L&i=F]vkwC~K1(gEn:-.wx[Y1R4Alt$GijrIS~kZ=Mf~zY^8H@%p[EbkB_;0BGD:QfLr7L%.LdbWKupuHvzf!ya%$cJEl#Sr$R@-CEt189Fyh5,Z)Y6EJ9/.4NBYwT%&;u/DlXlA3U3)Fb)#42b87r&UsjT&6V!$g8h~.df;T!#:tP.FJZCr8Lk1V@N4q[StNqUhTU1s@s2kh:Qb$,6fq$f)YrJqt+H+$P]9SZry4AdNsk8tSo8OQtR4av%v,M]dID@#?CI$TDr0FB#qk~KN]&9VS7kR?@X.L#;SDn,vuOq1aKTC%.;kd/Zm^LHu=(HfRlh6ynq1+G]^Xy(kOK.E;jL+Tx~C*V~:]bKPnMz/32#QQ?;!7aZNH,g0Z_$PkzbOB[kVN&D=F&!^I48XP,QqgJ-.68S*v2yb?FJCQ1;Q=d;.l%-=:d2AeG@5v5sOqH#A;q;4mJ:i?g9=EiV24cultP)Hj0b3d,:@3+2hh^-2!rP^_0)*_AYitxBbU.4W2i~rsLeV[!Dqpnv]uNA$(,?Qh1#A&gg+FIo+b~pwMXRV&^:?:k6-[UPtz7xFh!gQruju,+AXWc$O3~-~=Tfs2JqcOrFqBo$Jr:JT(w&x,pG5bo5[DYYtr?YqZK?4/w5DQt)=R.t0+wD~@Ehq#T&nb]95otgm=_8pth@YfMjc?cV)8dpXF9a7j$rIRjZjW1g8Gz10#PLW3oZ)NvQjd:ie%Q1~lXDVxDHU+9VShp*o!goUP$KA4QjvLT50ag@IM=Y!UZ;Fu9X8Q2)-Rh&h^9[0xCbtI4A0?s+Q~z#Vr*1jmeA7dp-8DPA,4%u254s:fwtEHW]z7SY/aB*sELLFrUA;Z)Q-f8v?DYFRG;UcbBh!]JHSDk?q]f5MYaMA3R($L7qsL;sxj)?z(V2szfz4H@jK+tDNQVn*pc,kzb9+!EhhW2-5v%%B96#2?=TW9&Lyx.r9cr,B6T.^/CV0QB$*.BwI9PYYV+OD9.4^0eSBkgLVWPOT7+ln2x7?_[1dMvvC_-^p!]M!T1JEfYku@3MV90mgw^9T*f0RQx+v0iq3A4n],wcnKwka*b~?!4)d]I6*?gNiJ.MTe[D/ZRfiPHY#.(c5@aAtdCRYCiS$F0R:8V70mJ0Gm+NG8s04lJ:SP/ThtRPEebJW$VCaql6&1Ya_-pTvu8,^~5BJdP&&/$=BbpDuMIfqP+Qu.B#E]*v$nBgKXH?e^eM[^L=fE5qWBtL/L=CO(N=z)-Eyn$4.X3a&Qj5LVjO^O%d8~H0hUS3l~gIS3Z$JL&_p#WzW-H.Qt%$i:8lXW?d)Z8p8jvfz9ohRXAq.o?B=X:74ke4AT&o,pE9]+OaB_FxvHMi?mlZMgFyYAJj2s7E2:?o[bKtY_4QSkkF5x-F^Zc4Nx)os!VcWJt=j0@pH&?ba7fM7t)$^lyR/GS:nn@16SupdA]4COC(GlKd8fVit.6vKc*7)FFt[i&5dWU]17iE83fwyqGbR2,5;RXV9,4!8;0Q4+m,J#a#nktqO!8HgL:Fo]S6enO?e%^((Fnwvl%2c;(Z[BjkT8j-TkgFV.K2r~@c632;TNK2x$0q%X.LQ%znp.%?JWQXht7YrDDp-,JPUv&xp.jI(aU4s@mK_Xlg*Dw,9m]R__E~::-C/5QKViMlLls_B(uuAs/6%@yyZjfSz-N7BOGFTP30S0n9sNd4smbH#WQz#P,gJ!*lvQ.aQ?OP])Yvh/5MOS^qn=&D7U%h_q4DE)@.W,UaU8/*m+FoIlF[n[Cxs+nz2nS3bv[*v$Cchxp*Vm1yqNzHsabw=AnFmufi7@()Av%e^E&(S7eI!=[A[.=Jbf992G5?SfDk-Q-T*OCUkvE=r&r4#/w)5Kni,qG;SHbFb=?+Qi5Cg747hYtHIVGsxoII#4nD-GD(cX&8g0Fp+CNl++Cf4Ue/5UVX2(9oBIaeN~;!&zz6CWfi$xx!T/2YhJ[jZa;s9*c+65C4EoGUO(Nb1o/46f~:5!S%8SH[tAY$DJfB^unJ?RN0[D;-HZL#Ocvg:ay,I0eEF01%i7ZO9BQ$4v[Np~!+5##RSs%.YGvm/zF;J!sEf!~=Ws1tJr$]&i9G/~A(.s!N_pP;KbGavWphcgNay[?pfzAMzHo7EbezW[y:?aE@ScOl@~wZ6Kl8;0p9RMP;J)rH7:XAMmNAzE4=KXc(k=dZ,Fm7wD8ovq?KLLYF71,oFzPO4xFG:N;gt8U0w(!8v3EAkP~n-MN:~^75u61x%6iqsh+3(5A*_1[OFWZ%kZ#z#wL6mG[4y#5CPx)yOt+gJ3^+VN]&QJsScBtdW?60mL7mBP08Z,iW)#&LSs_S0$-O)%N7ZhU*dhP8)5hQRR]I32ED-AQ*C_Qouo-.G.QyLY4vyAQKkhLdgU@3_6su(I*gr,F.:l%t#D$u$9;!2s8b,QQGTZjb:2N,$F?Exm17OEQC[M@XIslGvX^L$GrOl%0gPd-TCKj;:RfS7+vUxp50F8?w6$zLn^xAf:~ltJMRWA%o!&L%JmQlGBnpm-((K909fmZiTlm3Gj&?00Cq446Lv2,dRS@eIqWrlj@yNcmLCL*75j^dP7J^;6)B?*1@TV^5NR4=K0pv:THdU1BDV7Pb!+z6BNqh!IyNG-Pm?:ewVkV;Kn+MsNzU*M9+fJn99#-EG$M;/7fuuo2[ZD.BbpDEf*dVLX%;uRpim8yO/uO4oH*.+([riIkW*U2m?.EW,c:]JO&xxl79=]vA1s=dH(*GBHjbHQ1]]__/W$z46L,ah-ik4_HmxDQP80ems#u!wX_~!]*TKwEA6byv%1Oji:2m./uufaC@$l4IA7Qw]R*OHX,7xBgk$%ZpVNyq6X^[w3b4zr3u,~i0JcKp=[z.*3jX3W.,v/?fIB?710O6Ot2y6u$%mzdNq$H+/J)0nd891^sG)0CyR1@-,giiqebq4XD!VMF!6lG*yZ;jb5l7HYVYLHMjvJ3/M90#60Let@(l/&iy;g@OB+Z?q_]DYb$aWIX*r6=6@!dmAC?pfYK6dqpek,w=wc?V(dp2Q6!y$Kq7u2$&MO@YJv!*JA6l80J%dc)XclZscDtpI~Rz*&7whm,?vmj*J~@/$!TJFI*sC:y.WGa~2s,6K#KfuBYGzW0&.jP1G6H5J2(0Ru6L5S+9Yum~CWcJd]lpo@;H4BswnCPl/I2%-?D!l#CY5wIZfqXmvtDvhZ8)r^,uRVSuBek,ww070Igj0e$Chyo1LPWViUCLq5l0S0I**uFc,aXJ0uQU:?dP&=RU8b__:RzN^T1r+Yq.l3SQIUy2dqeop_C]aOsAeu!Kg,FyDpQ0[?xFtgRtim+IAkv1Q0NnTRw^gN9-~1+)^GqQ_i48F$#CXOh!81&YI^5R=#8W8;;op2P1PMr7.j6NiWPpP,MwFHvg+M/N!lS*V.)(gQa8c.F*w$V.tYhX^9:.C!8HbKq$+PGLAkTUvL?)l6bqK1jO~_quAA4%/(7q+E3DflorRrj5QN[WA/M:*3V=FbU4PxiXBTzVcjAGXXdHDcy@AugTWtwO)RU*1pNNWI.Oo+.DYP5(2s&9xy$NXEXatLuNP#LSLk!lpMi?tibjV5g&OOlz)nGftl4ZRd3LU4:cf!6g6M1/@mW?IYSS&CdewQ6$FqZHy-zvC01(%umScbJC~NHt:KmL3O=cDNo,f_PYu@v(!obHxjZV!zwv*D=8Jqa/sOS+Y#S+YR[*AFPwfn6@tEHX~=c8%G75k31o.XcxxNN#;E.0Ve?tX[li]iIMvOIXLB*.feI:rg/Xx!43lmYUTjULV~^zRQPMdyP8~ubeZuag/;tGv4Emxojd_gQ6.1paHn4wt#j&nMZAtv[vofjSBWQ?Z9yRD?1(w.KKV49R_SU$o~qxN#gwSt3L+1_T1fdsVgaWI=gc+i)CY,L[5(n4Ol?u;I%_hPSub4XIOV;YFc4:zYO^z6bby02l96G4s3@zj?5[W#oL0$&Wp*1+W)%YlGn=*$YJm6.HnnPKVR%~aFlHq4@H0KGfrCECo;zlQ5rKAi=.i,%!Ap?!6yu3RRTu!N5~R%P1!)SAZPf)O%ucIl:AM)B1k/Q;AkT?qHYSQ70S0jlBepbAfnSh;2s0IAWXc9e8w_]uFgkyRQ.7#3+(2sI/mHGasSFP/cA[F*9Sgo)WJ==*9N!%k1&X#R!jfmIMZ2m+!2p5Cm!ZLv%Ekczt09&g##;U=wu$@(mLb7JFDm?(1ZzuA]FWxt6BH^q=:u5bcW?]7A#B8cCrrcphX,*V@DBdb@k7367+O*cj4f9m9!aaQ&jh4CB8()Zrq(v~]GBR%upnoz%VD9w0)YcOx7x1;5IroKI.^K%Hn;mZ)8XF&z,hqYNyJ;esp:[~PNY_4C!CuO7yWcufAD50j&YDCNf(y/4t@s)/s7b.6e^F,AH6NG:s2mu@&n&]e(tuQ1nSkq=_8MZVyb*U)/dA4n8);Hzz(&+waiKbP*kjF1iD/298/^iXnBm[wp[N7tNE(aGV~,=-+m_4fE+@&QR*P@*ixP^U*m.#qI?Z-eYXo9sjmxyx_fp)(.h~DzSW_gB!/k@uUgdk2[dU(tNa(+wj5C7+,B=bGX[BI4S@b_g1ziLbc/y/QNS(+=BoRxX,B^ejyc_iEo1#AW8%3p,q*G*(Pye$bt4^pb@zRvG9c)yzgAOuXJZEW15yuVubj.8AFy6lXqWD-fcb-A.@NvIGb8(mCWUZin#]_WD4syEdDEK-%qX9Y4=?Z]-XvZen3p.,9ygZ!j#FsW:8O$Zs?&M;DLVxkU/Oqf@C+.8)vQV:,+&,d8aN0upY-]RZ~K5j=oHP#bT.YS6D1%TR*F&q8L=a(h0NFtK+c(u@XbL!gVf2S+0=_pfWerBkDYDqbOsFm3niIv=JiYk8bTKx6B3^C1W%5Y9#kq5,8K:PqlgA8!ZXyC:c@s_tpMinW.RY203gp/#@DnDNC5@T,@Kc(lMo_60E09J2XS9vA*vR?+asy/f]WZp5U:(dWB;$]fmQC5Veebi57Z88;2!=jM:jfj5TwCSoUp=K]7gwvPDrsON32:Ekg/E[+MpK/3jM$j/:S+z?D/,vyky9y%UzBh8/.3x@=M;lXb@nO*(,+,d.5:u1^qP62s12v?/0l55z_.)BbZn^l8!7N@NyMD7)SRDv+YxlR_rMi*B(Bh.%$9fX35mduFNnH&R089(B1J1oN3s8[cV_XT&TpqBxHn^qW?:4sUK/z5KF_WXI6qh$!EAiySap21R-O$8cy2YBx5rq7X^:*7m$,Ew9n&ajj/@rZ2^R/&sPw&Z&%!rf^XOHlC&igb$ivut&1[dgSPQ#j.SLm+FW10kZ^skQ:6^TgxM2nU)2vPsro4m+4a3_qrRHchNO:=yuj5H9ec3~o2f6a/Hr_j&je8Rd*akj$^^CUDz[*;umgaK-Bn5%Zp?kEkka(Y]M*2$[s%iBpe:TRNqILA$+mO*5=aw,-jR$gCjq!YWWvJX5%b0ZiE8A4=9s!IQ.m7MVdNm,30aYI5c=iy(@[7(z~YXF0(wxzr%/SX;_=Z+?UyLmK[#PZk7e5)ZXI2MWG.-g#Q,vOhEoNgJ.,)Cn3Q11witPQ4.8CnyW~&@#h1!4R@Ef9O~j3a(U4YWa3]Z~y2bhQhNDgo?$x),RAswHnYqvyqEA3U4E_Nq.MuiN5NE]Wstt-ed?J(~=_E2Rxmlt38/v:^1O]rmlX~NO2pBW6JW-F*9.;B?pqEUBW=IqhCgh+HgE(Q~p0@0c3%(_6q#fuJ-X)[mIVS~sQQOz#@l5A_2?Xu0cTfH55-MGc5U9lKF832igE~,!WV5M&1R1VHmpPqGK!Q/E4A2)$;a7/1lbc]bk6&hTGl7!BAV!4a0E05+QKuG~wcFka2Y1F.gpS_xO?]d;iXvFWyrFUCE;We_.T50MUFRf%aBA/bw=!$l%$w,Ez#0,84eDT2xlI!@otH6Xk074(rR2wlDIR?Hsp5]ASVmMRN(FIYgEhy1qw(heuP.Vq&e4PE)v&;#WuEAw;alDIA8R.w7]iQ)XLQOF8~[BAbQFNY3*Z3-.sTx.kSt9QS5vOcyS)tRZ:y%oOSoB^U]0qa/sU8NvrDgLl52G4w?LreT1faGqbZUA02+M@6d&x]EEhz+G!;=VW_ub,4G~:)7E,ZkjG*cv8Ej(v[6csmjnZNf0yM=xGgrjxslup!ghTQ_/37Xvg4CE~S?q-2zBLqL[TiQQwH1vLT/#y5!-Bw?JdzZVd_o,Nr]lXFQxkTH)$UwEe,#&aoGlyQO=qnxi3$0;&P&hoAynK5!&SgZV.(g0+6M?Eije]8M1,@0:7PmLP)_kZ5qJ[YxH-i2hT#VQf&wRk((KXUtapBFQcNilOYKPBdJZvC(TYG&*#jQKD$:^^arnlXjfO9F1_K[PP&$#U#9]FKI?.8Farp8FW?5C~Vk#W)TUx7elY6o#;s+lZGX?/K1Iw]V@(cN/9px[XW_jI9w0k_*HL=bDkg*=fH,9(i)Z:6Ly5iaMsVRBuWtD0AGlpb=4uC.NOk~DFn$C0-Fc4;A(a9zIgPmYroMM(#?v;@Dq6,%nt?):WOx9.Vlt2(Ot/&Dpio-9?0%=aH5N5nqY(dsgfP+1Z[*x195#0V!p+w/NRvh9CCRw%7(A5&_#SXYqa~3j?cM)^7=UgK=HEo++^C9%zpa;UqCx/72)c[=5I7hpkT@8v#fC3D_Nbh:::mf:86n2kY?Ts9,HV=EP6E1**W:j]!to6MpAaZ6ef2T*qRHFOwSeHNS5;mR;zC/oN=iXQV)U/G9BO%ftlZXc8*AGMiP?,oSsA9HJ21Z3VkrPQGwZeyG#vJgRCAPo=SMqsqC*b6fAkXh^SnikrpZ(E1;:u3/POmWD3!wRll(jq?8CO0)h.y7JW_AwJUw8-Jn/xEj8_q.Htw#Ge.uBu~KzW+dy=X;6^LYLM($BV6G*pRBJQrN0:/NWpq=QYR*PXmWCs8[*#Ly&(LWQ@A#Qcx)vBYa!%-u#8rE$gZ-Aa3T1c[3.S79#WqNPLxoC?Hw.[Cx;/$K-Jnp~DSw*l_2xBI2V7^4Os(v?:v=;#wv1+UcHBC,~8z))x1=q^XiD-wu&.2@lRuPnK:!LOT;y1[*Tui$][OMFXw$wMg:Lp?UGEWtt]uVYEfw-3Me5]@lEX&N68KwVM^h()cCX+C]/?Xnqd1xRxV5GV;az,^.9aICmVe!GB=vog=6ovR%x:YSp-ETXtfX/RdDH;uR=CNHz^C5(DM-~Hak8E&;TqTb[^8Sn%00)anUvCGLvp)gZDh[Cgf1T,+k;h2F_JLnlmgNy[6/9/;8B+:X8)#ESxZXMr[Bv/-V84,OxSmpDRFz1HRqePIJn~eXMq]Xsu%?4jP1A,okpdii?bOxwz9sve:)Zj[aT^fvk2:R:C9z-W&m6mBND-G.kW/eEW;Y&Si132XAp%+]M#2~oeWai7&/F3#W3h)FO%-KF#SXY1[cZ](SNYMnnkZ^nLk?ckRQXu^;Z3.fFRJSWDsMDojzvX7B;a/4~y5&TmAkU]JsVHgy0S0+PO-1BmfFzKC2r~h+PRVXCl+.lils&o4:tV&/-,I8Jv-qvo)Ekt,/&8aaCnw-fP:+5Z[W$DKU/q4M&%OvlWLT8bdA_?LoV[~MjgXSIaj6O!WLV[8C7d%ULlv~5:hTEmO)viZZ=o&Tx=s7adPr,FGg!eTkWd4Y.AnysgF6%GG!^n3m~ULTlIeu+,PXc+hM4G0U!3r-?LM!L(Lii;TPC??eV[!CZh$ujdh7uP#W~bfkoTD%fWJM9D&k6?3#fslS?_m2S?0O9N&32.A]T4flA%vdoy3;*=$uzYpXSymMv?:&sNjeu4,R~0CXUpdiLiJ$H/4DE]c&c/G(Vv%kfDtKZ?Ff/H$m8#9R7Dpcd%@Hya461+c*]W(3VcdXR9TtdBtJ=wSNovVy~HTkpo(+F5xnpS$#Y(6FvRXcxSdxl+.U!x@0a$/.RKrkZg?)AmO-/5hw(Vn5M60HC8nVAIEdg2c8ln;#5O)I0mCGgecdlqGUw1VT~%o!B!m(6QCMa-72yNXeQhgA#y,06.o)%;8pc&T-~gyIM%;wt%zF;D$D*4tE#~FXI,,eIpWg.,c4+N-1*t-5Dx@x@Qo:#AIHWB7#-&DYMrixY0GUYwQTt+Zm[dJBYu1,Z,^JP?Pw$jp:OEw8quud3/ArgFceoI7G+QfvKul/+~%5.Ig;SyJkj5l@?0?H$v~F^-2@Qf:9EQQQUL~e%B6z:tyl-%Dv#)(1A#Ps3i(_0=N!acXGT.C4x6ArgE)a5ZS@_yczUSL?:8*pfv=i!?Z?EI*1aP3x1b0!V+q2S0O2D@B4T.:!ccmow&Fu9hJW21!lIIx1(,zO&BA82Z[[o[u[A9N)zMj?+IR:vnzkTPR=1-iWIs!Uz+oT/-hq8v+a!^Y#s+35DM-y$8zj3SgEXyBNt!^cM]qQ6/D:q!jbb4iEXmW6)Zsmjl:48B;EfR6aG@lWU_(#aN[c$as7Ok4]k=?66CrekkuZ9Eqt1mOIT5j:(Tv5ZERGowJS!2%-H;k_[rZRC9:YhV/XK(p,JSvroHqZS))n7jOA7Zbcc!]jiNm#lALK+EC$dKKAE,Jffde#^B0l90WC$79r(AcaYf;oOwnQ!GOeh)_qQ(x9J7xC36vdraKWdOHQZZps)BFK?Z,pCR;=B_t+7WLI?7wJd8T0bx;FJD[Wms@;[DIepgNr;f#&l%Ih]UIqh7#3A(bc!#Z%6q)rL/6-%Vd@O1C/&&X]AK)w168?o^Zb08qWn(;jS9HX*pxq?$NFZg!H/A=N!=9KkAlcLnypXT8]~^a43nI&XtbTtM+%JZP1cN:JnU+n*ZAN@X1usVPj@c9)%t$PXQg^H~&v+pj=5x6_Z!uu$[s_crZw-0-2.V90/xjTLr6vMKrht+jBXgN&tfX2TAX^wq5V24M!CKn3?=w6Y,X~mp09n.R-OQ!!#Df*z$c-KL7Au$ReHUMls?QG_UP?9&PqnQ-kIQ*GlUZGoyVPMhS.Em[m]!i2Of+$Do2&9[Jo%sI_uuQ4!u$2:7Hj-H[(LzL~nUz-js0OvXySGqs/Er8SB3KLmjfhzK)hIH?Mb%YZ;g(I-0Q6;6g&Gf!3o0Uc:sEHx@Yn$8l+12mAK/gcyK3:l+%+5h1%)ZG:qNw*l-xW:P;c@0uonX]^a:&XCtlN~]+[8x+/sQU,9dO:*wm:UZF4%_9v%~W5=rQIkyK]uv-xU*JJx+Sb$dh+fQqe_q:Gw/pVl?R$G]U&+Zpe(q6n]Wgf??#9#zV_:nGVQ[1RTsNr24~pOKz=P&@d=E5TN$*GFHYv8S#cuGS:.GQh5pasQBsHH*xy98&nST?6WeSQ3rrauKQSmCmw?OBNg=8xJtwuWkF.&mU*eH/4WVXAXe:6R.q]z44WkcVsB3q1h@,D68b1F^v^ELdW6,hC0S0D6OCaRjCsW/%6clR[lkY:xK9TVZ[lJ3jn%]@Z*.jO[,Ox-O0tRNW%@~nJU/TCBX=Xer@&[CM:mJW4x#^K8XI;kYIx-]ILz3,CQ&gHRyp;c$$m*VuUpC=.D3vJY!ijNgsT]_azOfePz9b*kHFpHcA0t]#(3FEZ2aPm?geM,=FMm/m*ZuaUU(,kTCu-wU:m/Mh9Higjmt(Y)17OFn7[T9yXI]qzWoiU0tt52O4ftYLh~K2OHE(a~v=vxfG(!T3),X:S9eIIZ4kfa4864CDJ#21T$sZJzP$9F1qC]qvvAUMc=#v*EHHueqZ4eZQS^o?OWd-okbxsEoR-UvDIu;t;usHjqJP0As@Xy1nfZQ1C0~vxt!?BQtoiP$uM4!*3F3KFNQon;mMV8QXGa+#QleF-5[m9yC8;klLF,+~X77U6PV]_A+1X!!,$flSxQ!323w;!HgCpzM&lcWDfC&3!)EMh@jU3_~-,x*1@E((iVvgsU~$D%4D!9J_B&3dIm7rw)GNkBoK$FluWZD-_vGe5XDUyj,bWk,&x3EkfJ8T$uQ46VcjK+lnYW%Nj3(,?F%ky^j7d7B?E=c38VKtY+$w]AliG*VV=1%+O6T7y-J8mt]B2:_B%!zlY1%t#0saQv^3c+@~OEP)[EhB_Jm&1Q%g6=X_=Xjmnyt_@_T;Cnn$4b7H~:L#ZvaodaU-3EMBGj47qPXQPR]Q(Ktn2Rh3TXjG^2W_9k/L,Neu@jHSk@[hjL7x/@!sV;%t5A_Jd:Gv_5^w_+a[Q?$Py.03kfNhBZGvq+K_r/cEDBvhs_d&&TgXOvHyOni(DdzOrca%]c%4Z;T#b,W?%ip-WwcZ2=SPGbC,aX+.WyGf*BKziq@FhTLkA/gc[,BR^CERWKtY:0&,U6imQE9bO6TCn&%=aCWm@B:cXMAV0;)xVydP(kl0MN$O9BRKI#$nK@_CCLn]3kOvb8[#48f!_j9Ll/5N4~q1s2i_CZP~OI~KQD,?W.^6MDn5t0L~:^AiW0Jv4[Cuy(Sd0H&Q1Y.[4/Sf*1@ru6XoCrnK1RJ?Z8]ULrmrc%)uWQxFSgAZ$~&+EaalaB-fkA*s[9dE83PZp$ryWWd?.*6tn9?d,)G,h~KEx)9Y#eB#()X[$^2?i&y60b;wHF=7Y&M%sdsUmf]gN&4?/U)[%G9kb^qFYhI=x)YVh:!I.C./V$;In3~?z=2n*+=bQT~bZgF]x/OlA]Q9qT-H@5!PIiz1%B!jstLGfDGCRt)~)55=G]M;;HMr2?Ijt768zD54kXbp%mqdc&nyJP9;,yE?F?2M?WQ6@Tu75zAjKV()Qpql5om54y;#9HUya(Ra^4V/t;Nj]XGhqL_5L@tQ^Ha6N87+vSaa;I5Oz9Vm.*d,0~j(g*[+nhp?Zn8SVX3thDF?Ak9kmT^d~MR[n)4TBf,-=4rf4ibx1EovZ93ys$t)4EBrFH//3-uqrN1QWow.@ksy_QTw):Ak2pO2[4mQW+Sx%Rbee.C&Bhg=-7qp1Ps^dWdC]K03c:8RPd^c(D?_#u1+pK7eV_rpr#UhvMSygNpQo=mMBiy-ZmBgB3bB[mqS6v,rR*;fCL%d/yTIx1OOn-9XFpltgs98(E$cvl(ObrnJi)*-Q:dG6#ZP(Y,IvOc+LR?;A*RaPXBmFNtVCbD7rWGA;(=+n68L=*zx_(]3cYx*UM&(3Paf)FL=1YO8Rs$NXC_oe]x_#43Rxpgh=e:4dB33P[jzzpgi8C*glZV)Q8-VHlUOvEXU_^3!I[(KtY.ke$.w9gKdA7L2AUtc%AC//[wsFakt+!TvfqcLPBdOukTQgRssfS+AKk-:W~mKogCJuKs,P_49_ugXI.z55N4lZ4B6qpTNM:9mr^V@kX4To[jXBTI/Oc8t^,u$:U~J7P_~xC]@2z!UoIqgcQyn4xwUP@DaUxFGwjuA9ghatYh0V.GB&Wr2e/DW5OP[;VlrE9v6bj1Q.!k#l0XjBMxunj&N*AB*zoegj!USQ(pi1CO5bHgBDK1~&83V%1l@D#c90uTVF)@:[@a1!OvCbriZ,n@*i[&~g&&O&hg-DjvYfO[F[r7T6f=aH:D~5!90kb+0B^hpov7Zax$nBv!8C/!1TGbpoG[X=fn40+uu5.njc=:B:P!eY;,,Mn6/p/EN(iyiY[-=IzS~Jav1S2Eq&oKak~j#ku8ih%Dbu0ytkoZ1aP?9CscYP7&~f7eG76Al9Oq.7]4r)_E(m+Q3lL+k1Lp8h@]Q5ka9u/c=%PGEUjA@%%GGPoYu^7[j[gsLQUVO_q$EaeTR-$Iofc_Hf5?C3sErj.1R3;V=FFaTKp=P$moE,fNdg97[%n]FiQT1TEu(2ZO,K!%^H+.R*su@0*9~v%hw38#tehgtB6NWvWC-JfoK*w]Gbn=eoa(3[&*d(oU3,A)*%aRrf,o]iVGJTgQMth#4]Wu2%~k/E*YR[N!)doHmRL&(4DqVn-?0C85N7q^e^G]90y+V6gD=Ich0.gIpJuiY1I/JIFltpiiW(n!fFR5rkTM1ny6XV~yo]MFvAxYnV;x7mW*M+R:/t7*H#g%XjY:jSlx-HS5JxmX&b%[2YdsQVndZuFyg;8#.ZPnEO?o?-Jq/yJ8My@Uc[1]eSwsltR~xYurpv~8Gj@^,B?E#kadLjB1(.Q&GAubl6TV(!FxLpLl=pI1$JWGY]r93hIs?:c9rGHrP~aeDF@C$2CU1a)8G/euc9XaSAk03Un9S,R@V:A&m2jd(qH+@O+6)0]AuDR-f?@Jbc$^%WZ6Hl?D9x([!BU+!o5K?x/1fDD6z4R/=~HFGIJ=Bj2ng--OKHI[)d7n/kI[G!IG/oKlme^OjxtRqya46=,_!]uVZtX)kQT+SK*o93b[pFusUKwNEx=;00f9R-[Ok)j5qg(HlLE(&Blsu5fu]apt[4?NgyioE4/uj0r8BUgEp;5%L(9$zM1-*]Va^Gcj$b0NB(T,.5hy3k]yTLdjenM((Wow=L3JTw4FxDj0OZ#L7ZeX1o*+qpG?mqgbcxlbDG,U*v9V6vz+up$OKQ!q.nF%nUmuPFa7St-$5-ixx-%o#^FB_E-W[wyG?TBwh/n)@mdyQdjp/GZxVj;i#niU2ZjjHtsOcYyF9DU/0TFKuRW,M5CzReqcYNlxAkQc)iE,s10S0=PGN7)ry)vma2s1Eiv@Zh^xT^a:4CFJkE-673AZCU34]zjffP*xaGEpN/d-_SSg.l#sPpN/M97L9MX(eT+X1?(lD]_+_Gcawvg3:=3H7onFcNDCgr4o#9Fd%2R:[hY934sGYD2Nl6OUCnbshb%hVHbdOWu)NkCZE&d3(HLr-n_?p,.Vv~$VkVP3jh1SggjZ2VSpgaXHQ1zQw#wHph=~W0d-?Nu80UTZM8VK:deCw.PK&([By26498=E8d+Kb)d,N0im:+49-%kwCZRzE:;/b72o^8?S-QPAxFWG]-70et0Y3p@@?=b%7uP~2)XdH?).O@&+Hfcm=Q@bMENH^;DM?8obOzC6S^Qy08uP,E5JY0l!~_u9C!zujeGB;d.]LZgOAWA,Uy,)ilfk-NBjXZ.@Atsj-pmuD0RuN1NqG@)ln5E^SA5m.pI])(bH=3u9^]5nGd,qpg=T^63T*--Rzz%$1~loh?N$)~:D$Z+o)^WrZ?a4Nb5fMmySlV[G/by6Ynx(!;4qnCi*GHr0I9cCA?6QbLL0p4Aur)A!oh~BkI40KH:$d&P)%UhzP@s@ya46I+)RtM/]n!uY&%7#6,J~qwaEIpE%D2;wU&CXYau@.$.#ZE5ojdlf;eZJ3:Q@wdPw(Sk$wpHMcoeyK^8-Q#W$q2RDMKE9OXs^qMA)~gX_40i1[Al!*QQ?/)F5[tvqjt-=b(A(Tdkl,B5/XE(S0P9ykHX001zEDc8(Kb@:!~e9*k&mpznd.N-1z7%X0vIc?WiZ+@!Dn7~QWX:HRXVq)Uh,a!~w*Mw7wlt:,tFIuc]Jo/g1.:[aOnpNP($oX_ReM_fv]DB@c)W5^G*Gla(2)!C&wMd.~t5.v~[Bz,1XU+(Dy^hpegEPguKx/1!i7b/J8JUC#4^se86!&=Ob$%A~TdV-FGsXr5S_Jf5L7I-O?2b^10u0#_VAJ2c%PS(MkIH+ElILzjFkYZu5&]D-$6,/vC%6b1m97IiD^d%Lm$f?)5Hs0Z?nVFZfPtKX?!E5l!#y$.&ai~&S6GTtB20SFmnmpq:mi5oj~2,VEkSBmS!0G&LVPUXld(=~fP*p~Fc,]&90VEPG]n+mKUjGhAFL@7R(J;AZIj!o#X5?;mXj4a4JA$wGhY3NYC^9p##JIN0S0,D+WZ)6qRqMisB3)5IJu8~,SWDFxC;4Xm@%QrLV_P^*Ksa9e88fSr3k+X4IcuAODG2#ifsSF5T^n4D,?zTdgt0$D?akkShqeBVa##bJC;4X7?_:j%i/hS:pMC7tW6]n?T0uz&rk7.Naa/67lx?LXmO7TsU?uRfZzP;AHIJ,jDsaiyn5J9z+lYKKmn0P*#ZW4ui(Zxh1etQtH9#w;&AQ!&;&,T0K:z-OHb$V+aHq1i^s5D)1q;:R3f:642MQUc9Km7?CovCSSe0gv/pLPN^JhIXf=Tvunl0)AmFfaE%2Eca4/:TWy(&S:4AeWqU4Xg!bI3qWDFURA##rU(10M%VYS+,tkD4mGfb_*kvGs7fUHe8Vs?6?tg-QaP%vi=Db4TCV*rCR&*0.C75D=h%,T)r%lm*_QY39KdkU@x?0fm7GnjFo2flz9+EEFw:/nY1VxU!_ZsBk!58xJ@HVQ(QQ~RVvb*~8_0%zyQfi]b(8)BM9W997[TPrd5SPRU!U0D6V4%ow8IWkS(:kW^X/5TrTCAt*T3K*e963=p#zD=wr3PGWC(*Q+vmeQ*UR^8L^j+Gd+zU^_&S08Xgegm6568F9wy7U7N8VZS-4K8Ecjn~z*.iyS8[%&vXm[X.5+HGw&Sa=+BwgL:.ZFz~AF,oqxqyenV*6%2@:0u7~5UD;iN0~_HXQ0i&Flyis12UTQzoxPQ3:mOJGdMJ0S9,OD^Lt&j7VZ*_Wnce3j53M!/7aR#9.az4LZ/-=]iY9oI2tYHI%5;CVKQAvv.8a*P?bJ[lCOcN-[K(Dn)m3/n~4Cy4D^=6HLSu2FlXYT.EBDDfrB++sjvf.1LW^_aqQejN8(sJJR~H4%/UnT%%&NW[8q$Dg2V(F&iPB4=,pBcvmmm$C=&F%-3[%(#ifjqvSCeoLj0tHCaD(D4-;Z_7l~0i+!2_&O?v86Y!g]33wChsl%28Qn[K56O[^5F05"⟩]⟩
set_option maxRecDepth 100000 in
theorem accepted : accepts payload words = true := by native_decide
attribute [irreducible] payload

def block : Checked := checked payload words accepted
theorem word_map : block.val.map Double.Row.word = words := checked_words payload words accepted
theorem size_eq : block.val.length = 33 := by
  have hw : words.length = 33 := by native_decide
  simpa only [List.length_map, hw] using congrArg List.length word_map

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank.Block001
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple
open DiskCovering.Geometry.Basic (length)

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨721, #[⟨721, r"0^8S*009Nj9vc/BMJOgB03$Or!vtq/0mNVc!cM[Q;wT7(oFwcSzMZACxn744(zg/B4k$Y05?/&t20=Q#@*bted]I=s2Y;]Y/ApO(wp0QP/&1dUU7[NL7V@?!+^~QwdKp:2WlSMNG@-ex:WhIc9crdVJZk9W%YHpV:+pw(:Wv4tH)2;&2ojw_/++nuc_b.f)F]x6n!EzUvO4Ax/FC8#/K;RmC98.P&_g&/TM6O?B7/rnQ(-4LGWg^k@R41r-k@lf.pRY+:tCi/0u28MX=b%evhaIKL7YND1!X[0+JO$LXNTUo+Em~W4?E9rXvuZu?ds4O*,sjtj)4$m564nz.F1_*nG&KD97kQ]E7)bIhf8WWurL]jBE&Sx/&DgIDjI@%W9(yuFp$K2*,CDSnn_/wW%^1fbML^o-$T3^EFn.le)BkR,fak]m#5/!5&]10skXdK]h!*bC-,)Tz~0wlVI8gB0L(AAu(/t4Zo)EvDq@)V86~Tq2s4~[GirDkfP+0YmZMOCe@R0IW_M.4E$~rylOUHvBIh)s.52ZHk6kQKa1:+6W3Xo$5Ah)?#ybXieE.?=?gwJs)0%)$t0s=D:.(H8.uE]:Z4x~mRd_WPpHLCvM$o[P8RPA)HQ=*ZXApQ!4KYYbRfmtv&bW*2%8w&;T/57RDt?AYg!a)7*$OICTyqW6B~p.aV_)S;uL=Vn+o@Tp6nshPWCH[4)nHXkrnBXmshqelB@F^FaAHHmfPhO=cHCYJYl8w*RvZ(:wb7:$T#@F~lkC]=KA&es2s7a^7AL#ViH9x&27Zj+F=zZbmypq@o:#B(zXJe4m!D=nGtCaZ,LPN;edh+W=+)SnjwS*ON%h7k$*5Jiq~kJcW,Jocuwzx%Ly3RTO*j@_np34Q#aP&p.JWhcw5/JDe#Y?LC^ZYpM~s94Mzv,;K;?F0Hl%Fzg0mFJ8N_zM!5^/K5z)9kjAboGfU#YZLe&qkmyk0OUp9,!O$Qiz8,yA*gp&2FI;;bhy2pFF7$vO1@S/IoO0:z&)#0jaZ*=8&LagI=hmQg$6J3NP)=Y#*P6o%-Uuw/I*ccyW$lAv385c65.3[@g:Bx2r&X_q1]+x$kujeYh$YK8lk4ejp&/.N2B#GM)[@;@r5l[b2p&9#vApnCuotC$1k[M;pp!Pl]dq:Z6]1J?Bd;(#15.Kxfbg!r+JLKazxh#Y^C&.YLu;?MoOOvnD-O+38F6SU:@o[!w)gU7/J3(3:t!!$FyBen1:GNx)&QH2kkGDgtAtSFIxHM0piBnc,Pu:3^GY_[:f4:(%P8FK,3tN6;p3GuHX.UFo3owBpLWCo9E=~MShcHkkgFD%z]oe[z12k8h&m]OaEJ2@kaYJ*pgE-GQ]IG@ABZe+5&m^J!#Uh]_d6G^Tyv;?jYn.HHzlA^9y_mU=.~Wwo;9+B8,]m$Dwq/b-K%qBzQHs0R5P%zBOvr&+.xp6zjjTDAdab%,(w__,1PtR!.$LZXslS6_+p2MqqqZ@etm@gd(ArV6w(=G/-jSMTRgIGJva1bU8!MtW,X~79Brqb-tIGEW+^:7zO,k]UDC1J_7Xk?z@m39Uo+g$j;WaCP$e9KtO1wAOZ;6GeVUdnXmco#oV9qpj[PICKb[1AZL7iL3=LK-*-?@t,7U/VM&.KTKJ.mBo)9VAe$[CP6gFc^(a%Uj[2s4klHMVjPB*~/?*&2G3,6SmE/pyX55GxmB47!&^.U[Q)jCw%n2_aw*%nj1k:$]4Y&Nmb;2g0F7w(f;sOG/!n+*4F@-wbBUn@0AgUU;@#*:I/LuG/]~pj$r8dSZI5M?Fh-m?e;*mq2r=nC]B1uLD,y$r/Ga%mf+i$(huBds4MF:s]~ntC7l#:V,TyymRl^q/1IN0S0%MkWvj5NnUupL7qweJr+Yi1@tZj&/6,U/pF=,hO%%;1R3O;Ow/e-e@W8kQrDR8C9MBtsHqpa*@5=0#gY#axjTApwvbe&jI-/[ArY?JS&!_EN_zp-8&rRw=z4T?bu31#2pPtc9CO4:cDsc4:a?n@Zfs-N9#dGbv2mWha%;P[P.b&SP5_5Nw*0nCoQkY8&)+VH2Z7f*WDeq(lkO6As6XPH^DM5#55G92f#TjS#M1zHwC_NF6D3ypSAgk:@253GGBN_#gK[0)8ODx/M~9H;!JWG+?mus/3t!gq]~*KuT?=JLxB.*.x#oR^pt_]vIQ%L4XVe^o%/91,27aE8]LexGL=cO,Lr+:bq;8Z1&F9AZC=oK-XOovn$V1S%jC(jK-E1($s:k(V;lwxPOgL^8SLqc#4:ICHYc_8CTqk[~;~bVJ:[~UMHnjfq#7$V$$mdU*.92d)K?%b4aD/jPOeg3jpf_4Rly%i::k/,?q2LzK0u1(KWq3N~yvn.5U$?~,2+[ERZhCFNOU#j-+HN/VuMnwgqMR13&hsD0L871@whtzR$v@cg*k_kdnn;3%5N9M)Ce?Ue$wR~88RVb^2sBg#B(Xa+*O:NYto(KoqTA]va&(5Mcn1:MTgq-z.wU2.$Z#O2Rd3m+mqJRP200s4;5y#=#*/-$%uEOwMIF#j-~_.+WH#IkaMrwRoy#].OQ;a94N4~6Oi*!K;g1-F&65,Ts^[3KtD,2WTu!rL:RK(FHz.z86I4r8OHD~3lgO%Z%wxs5%Za7]BWd3=vL-H*=~-9X#OuI@2xMdo54j[&*fWhClxGhi9fLdpnZ^JP]1(5qXpVu0E-:B#4iG;o6nma%pQ-8.,7cL%0S0^RZ~4zcAP]GfMh~3yqDbRTlzKGvZ=Ni4W-@wxbdq-F3zU$F40/R8q,e*p0y;l;hg8*VH=z6oPV%aYj*CD/5GQWBY%ud$6*jd2j.s0HYP!5;J)K1zg-Q%![K&rBCE%Gfj@]W!)wi*R-^63WFKeJT4$PDN&VHo?XR]:((bq5#-;:E0zw6HkldGJ~$06[WG?UF:b:bX~+In;sRmn5gC8[LmTF_v5dfbU]fP*]C)*1$iK/QB.AkQTL;F(U[3wC=Z!$3it6AaoGfFKRUP!MO5N~18**ohp+S:s+~IF@?T8lt8XOH@$/!w%RyHr2/_uD@LL(kW$9fx8Mu@Qk6@263d[4)YTNV;krvQ#i.N8yO9(RNMj9Hrzx7cM,hMWc==B8QTpv2OdmN6bCK.I0-RYDaxx2#AnN*C$wE^DY-8Ec$%UriduQr%,nv]2R$Aw)jUlwZd*;I77-R5MYVVlW@Ml$1qP^"⟩]⟩
attribute [irreducible] payload

def bank := (DiskCovering.N30.Lower.B17.Base16.OriginalText.parseChunked payload (DiskCovering.Exact.Certificate.CompactStream.readList (DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readInt))).getD []
attribute [irreducible] bank

def accepts (xs : List (List ℤ)) : Bool :=
  decide (xs.length=6) && (List.range 6).all (fun i=>paidCheck (2+i) ((xs[i]?).getD []))

set_option maxRecDepth 100000 in
theorem checked : accepts bank=true := by native_decide

theorem present (k : ℕ) (lo : 2≤k) (hi : k≤7) :
    paidCheck k ((bank[k-2]?).getD [])=true := by
  have h:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 (k-2)
    (List.mem_range.mpr (by omega))
  simpa only [show 2+(k-2)=k by omega] using h

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
open DiskCovering.Geometry.Basic (length)
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram LongCells.Double
open DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice (wrapOwner rowCheck)

structure Terms where
  legs : List Vec
  faces : List Tri

def concat (x y : Terms) : Terms := ⟨x.legs++y.legs,x.faces++y.faces⟩

def shell (size j : ℕ) : ℕ :=
  if j=0 then 33 else if j=1 then 36 else if j+1=size then 35 else 39+(j-2)

def sso (w : ℕ) (f : Tri) : Terms := ⟨faceRods w f,[f]⟩
def soo (s j : ℕ) : Terms := ⟨[[(pin (j+1),1),(node s,1),(own j,-1),(own (j+1),-1)]],[(wrapOwner j,wrapOwner (j+1),s)]⟩

def start : Terms := ⟨pinRods.map Prod.snd++[DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.firstMirror,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.secondMirror]++
    faceRods 32 (16,18,33),[(16,17,18),(16,18,33)]⟩

def prefixFrom (base : Terms) (d : ℕ) : Terms :=
  concat (concat (concat base (if d=1 then soo 33 2 else ⟨[],[]⟩))
    (sso 37 (35,16,33))) (sso 38 (33,wrapOwner (2+d),36))

def «prefix» := prefixFrom start

/-- Slot j enumerates a nonroot shell starting with source R. The
intermediate shell sites are allocated before any SSO circumcenter. -/
def segment (d : ℕ) (w : List ℕ) (j : ℕ) : Terms :=
  let size:=w.length+1
  let s:=shell size (j+1)
  let o:=2+d+(w.take j).sum
  let dgt:=(w[j]?).getD 0
  let fans:=(List.range dgt).map (fun t=>soo s (o+t))
  let rim:=if j+1<w.length then sso (39+(size-3)+j) (s,wrapOwner (o+dgt),shell size (j+2)) else ⟨[],[]⟩
  ⟨fans.flatMap Terms.legs++rim.legs,fans.flatMap Terms.faces++rim.faces⟩

def sourceFrom (base : Terms) (d : ℕ) (w : List ℕ) : Terms :=
  let list:=(List.range w.length).map (segment d w)
  concat (prefixFrom base d) ⟨list.flatMap Terms.legs,list.flatMap Terms.faces⟩

def source := sourceFrom start

def trim (p : Terms) : Terms := ⟨p.legs.drop 37,p.faces⟩
def seed : Terms := ⟨[],start.faces⟩

theorem sourceTrim (d : ℕ) (w : List ℕ) : trim (source d w)=sourceFrom seed d w := by
  dsimp only [trim,source,sourceFrom,prefixFrom,concat,seed]
  congr 1

def chargesOf (model : Terms) : List Charge :=
  let cuts:=cycle own++neg (model.faces.flatMap triangle)
  model.legs.map chargeRod++(List.range 16).map chargePin++
    (pinRods.drop 1).map (fun p=>⟨formRod p.2++neg (formRod (distVec 0 16)),0,0,true⟩)++
    (List.range 16).map (fun i=>⟨diag (own i)++neg (diag (pin 0)),0,-1,false⟩)++
    [⟨cycle own,0,42*triCap,false⟩,⟨cuts,0,(42-(model.faces.length:ℚ))*triCap,false⟩,⟨neg cuts,0,0,false⟩]++
    model.faces.map (fun f=>⟨neg (triangle f),0,0,false⟩)

def charges (d : ℕ) (w : List ℕ) := chargesOf (source d w)

structure Row where
  flank : ℕ
  digits : List ℕ
  weights : List ℤ

def shellCycle (size : ℕ) : QForm := (List.range size).flatMap
  (fun j=>side (node (shell size j)) (node (shell size ((j+1)%size))))

def cut (r : Row) := cycle own++neg ((source r.flank r.digits).faces.flatMap triangle)

def Row.check (row : Row) := rowCheck (charges row.flank row.digits) row.weights &&
  decide (Energy.Graph.IntegerGram.table (cut row)=Energy.Graph.IntegerGram.table (shellCycle (row.digits.length+1)) ∧
    (source row.flank row.digits).faces.length=16+(row.digits.length+1))

abbrev Read (α : Type) := StateT DiskCovering.Exact.Certificate.CompactStream.Cursor Option α
def readRow : Read Row := do
  return ⟨←DiskCovering.Exact.Certificate.CompactStream.readNat,←DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readNat,←DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readInt⟩

def readScaledRow : Read Row := do
  let sc←DiskCovering.Exact.Certificate.CompactStream.readNat
  if sc==0 then StateT.lift (none : Option Row) else do
    let fl←DiskCovering.Exact.Certificate.CompactStream.readNat
    let ds←DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readNat
    let ws←DiskCovering.Exact.Certificate.CompactStream.readList DiskCovering.Exact.Certificate.CompactStream.readInt
    return ⟨fl,ds,ws.map (· * (sc : ℤ))⟩

def decode (code : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) := DiskCovering.N30.Lower.B17.Base16.OriginalText.parseChunked code (DiskCovering.Exact.Certificate.CompactStream.readList readRow)
def decodeScaled (code : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) := DiskCovering.N30.Lower.B17.Base16.OriginalText.parseChunked code (DiskCovering.Exact.Certificate.CompactStream.readList readScaledRow)

end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

/-- The raw SOO word, the outer-ear count and all marks refer to one and the
same original sixteen-owner triangulation. The nonowner block is full. -/
structure Trace (P : Data M.diagram.center (originalBlock M.root)) : Prop where
  marked : Classification.OriginalMarks.Marked M P
  full : originalBlock M.root=interiorSites M.diagram.center
  ledger : RunLedger M P full
  ears_le_one : ears M.diagram≤1
  partition : P.size+(deepSites M.diagram.center).card=14
  sizes : 10≤P.size ∧ P.size≤12
  mothers : (P.size=10 ∧ (deepSites M.diagram.center).card=4) ∨
    (P.size=11 ∧ (deepSites M.diagram.center).card=3) ∨ (P.size=12 ∧ (deepSites M.diagram.center).card=2)
  face_count : M.diagram.faces.card=42

theorem physical (hm : M.diagram.m=30) (hb : M.diagram.B=16) : ∃ P,Trace M P := by
  obtain ⟨P,A⟩:=Classification.OriginalMarks.physical M hm ⟨hb.ge,by omega⟩
  have full:=DiskCovering.N30.Lower.B17.Base16.B16.Leaf.original_block M hb hm.le
  have ears:=A.ear16 hb
  have sum:=A.shape.total
  rw [DiskCovering.N30.Lower.B17.Base16.B16.Leaf.no_annex M hb hm.le,Finset.card_empty] at sum
  have shapes:=A.owner16 hb
  have faces:=(diagram_faces M.diagram).2
  have no13:=DiskCovering.N30.Lower.B17.Base16.B16.OneDeep.thirteen_excluded M hm.le hb P
  have lo:=shapes.1
  have hi:=shapes.2.1
  exact ⟨P,A,full,runs M P full ears,ears,by omega,⟨lo,by omega⟩,by omega,by omega⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace
end
