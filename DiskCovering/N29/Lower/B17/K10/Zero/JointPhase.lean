module

public import DiskCovering.N29.Lower.B17.K10.Zero.MomentExit
public import DiskCovering.Exact.Root.IntegerDifferenceClosure
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N29.Lower.Exact.CirclePhaseSupport
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths
open Geometry.Basic (length length_nonneg length_vsub_swap length_vsub_triangle vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.ChordWalk Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped Classical BigOperators
noncomputable section
variable {g : Central.Classification.SeventeenCentral.Annular.ShellSlot → Nat} {r : ℝ}
abbrev Site:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Site
abbrev Shell:=Central.Classification.SeventeenCentral.Annular.ShellSlot
abbrev T:=Array (Array Int)
abbrev scale:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.den
abbrev box:=DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixOfFn (B:=17)
abbrev get (t : T) (i j : Slot) :=DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixGet (2*scale) t i j
def ends (i : Slot) : Finset Site:={Central.Classification.SeventeenCentral.Annular.o i,Central.Classification.SeventeenCentral.Annular.o (i+1)}
def enlarge (faces : Finset (Finset Site)) (reached : Finset Site) :=
  reached ∪ faces.biUnion (fun f=>if Disjoint reached f then ∅ else f)
def reach (fs : Finset (Finset Site)) (i : Slot) : Nat→Finset Site
  | 0=>ends i
  | k+1=>enlarge fs (reach fs i k)
def first (sets : Array (Finset Site)) (j : Slot) :=(List.finRange 4).find? (fun k=>decide (¬Disjoint (sets.getD k.val ∅) (ends j)))
def radius (k : Option (Fin 4)) :=k.elim scale DiskCovering.N29.Lower.Classification.SeventeenTen.FanLength.ZeroSource.Window.boundInt
def short (g : Shell→Nat) : T:=
  let fs:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.faces g
  Array.ofFn fun i : Slot=>
    let sets:=Array.ofFn (fun k : Fin 4=>reach fs i k.val)
    Array.ofFn fun j : Slot=>radius (first sets j)

theorem short_entry (g : Shell→Nat) (i j : Slot) :
    get (short g) i j=radius (first (Array.ofFn (fun k : Fin 4=>reach (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.faces g) i k.val)) j):=by
  simp [short,get,DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixGet,i.isLt,j.isLt]

attribute [local irreducible] DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.faces in
theorem reach_rod (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (i : Slot) (k : Nat) (x : Site) (hit : x∈reach (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.faces g) i k) :
    length (vsub (P.points i.val) (P.sites x))≤(2*(k:ℝ)+1)*r:=by
  induction k generalizing x with
  | zero=>simp only [reach,ends,Finset.mem_insert,Finset.mem_singleton] at hit;simpa using P.tips i x hit
  | succ k ih=>
    have hr:0≤r:=(length_nonneg _).trans (P.tips i (Central.Classification.SeventeenCentral.Annular.o i) (Or.inl rfl))
    simp only [reach, enlarge, Finset.mem_union] at hit
    rcases hit with old|new
    · have h:=ih x old;push_cast;linarith only [h,hr]
    obtain ⟨f,hf,inc⟩:=Finset.mem_biUnion.mp new
    by_cases dis:Disjoint (reach (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.faces g) i k) f
    · simp [dis] at inc
    have fx:x∈f:=by simpa only [ite_eq_right dis] using inc
    obtain ⟨y,haveY,yf⟩:=Finset.not_disjoint_iff.mp dis
    have h:=ih y haveY
    have edge:=P.edges y x (Or.inr ⟨f,hf,yf,fx⟩)
    have triangle:=length_vsub_triangle (P.points i.val) (P.sites y) (P.sites x)
    push_cast;linarith only [triangle,edge,h]

theorem increasing (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) : Monotone P.turn:=monotone_nat_of_le_succ (fun k=>sub_nonneg.mp (P.lift.gap k).1)
theorem span_range (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (i j : Slot) (order : i≤j) :
    0≤P.turn j.val-P.turn i.val ∧ P.turn j.val-P.turn i.val≤1:=by
  have hi:=increasing P (show j.val≤ i.val+17 by omega)
  rw [P.lift.period] at hi
  exact ⟨sub_nonneg.mpr (increasing P order),by linarith only [hi]⟩
def delta (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (j : Nat) :=(scale:ℝ)*P.turn j
theorem two_sides (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (cap : r≤(Root.cap:ℝ)) {i j : Slot} (order : i≤j) :
    delta P j.val-delta P i.val≤(get (short g) i j:ℝ) ∨
    (scale:ℝ)-(get (short g) i j:ℝ)≤delta P j.val-delta P i.val:=by
  have turn:=span_range P i j order
  let sets:=Array.ofFn (fun k : Fin 4=>reach (DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.faces g) i k.val)
  simp only [short_entry];change _≤(radius (first sets j):ℝ) ∨ _
  cases eq:first sets j with
  | none=>left;change (scale:ℝ)*P.turn j.val-(scale:ℝ)*P.turn i.val≤(scale:ℝ);norm_num [scale,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.den];linarith only [turn.2]
  | some k=>
    let pred : Fin 4 → Bool := fun k => decide (¬Disjoint (sets.getD k.val ∅) (ends j))
    have found : (List.finRange 4).find? pred=some k := eq
    have paid : pred k=true := List.find?_some (p:=pred) found
    have hit:¬Disjoint (sets.getD k.val ∅) (ends j) := of_decide_eq_true
      (show decide (¬Disjoint (sets.getD k.val ∅) (ends j))=true from paid)
    obtain ⟨x,start,last⟩:=Finset.not_disjoint_iff.mp hit
    have used:=reach_rod P i k.val x (by simpa [sets,Array.getD,k.isLt] using start)
    have tip:=P.tips j x (by simpa only [ends,Finset.mem_insert,Finset.mem_singleton,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.touches] using last)
    rw [length_vsub_swap] at tip
    have walk:=length_vsub_triangle (P.points i.val) (P.sites x) (P.points j.val)
    have rod:length (vsub (boundaryPoint (P.turn i.val)) (boundaryPoint (P.turn j.val)))≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Scale k:ℝ)*r:=by
      rw [←P.lift.point,←P.lift.point,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt]
      dsimp only [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Scale,Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17.scale];push_cast;linarith only [walk,tip,used]
    have rows : ∀ h : Fin 4,0≤DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Bound h ∧ DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Bound h≤1/2 ∧ (DiskCovering.N29.Lower.Classification.SeventeenTen.FanLength.ZeroSource.Window.boundInt h:ℚ)=(scale:ℚ)*DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Bound h:=by
      intro h
      fin_cases h <;> norm_num [DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Bound,DiskCovering.N29.Lower.Classification.SeventeenTen.FanLength.ZeroSource.Window.boundInt,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.den,Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17.bound]
    have l:(0:ℝ)≤(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Bound k:ℝ):=by exact_mod_cast (rows k).1
    have h:(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Bound k:ℝ)≤(1:ℝ)/2:=by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr (rows k).2.1
    have p:(DiskCovering.N29.Lower.Classification.SeventeenTen.FanLength.ZeroSource.Window.boundInt k:ℝ)=(scale:ℝ)*(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Bound k:ℝ):=by exact_mod_cast (rows k).2.2
    change _≤(DiskCovering.N29.Lower.Classification.SeventeenTen.FanLength.ZeroSource.Window.boundInt k:ℝ) ∨ (scale:ℝ)-(DiskCovering.N29.Lower.Classification.SeventeenTen.FanLength.ZeroSource.Window.boundInt k:ℝ)≤_;rw [p]
    by_cases branch:P.turn j.val-P.turn i.val<1-(DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Bound k:ℝ)
    · have cut:=Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length _ _ _ _ _ _ l h cap turn.1 turn.2 branch rod (Residual.Receiver.BridgeLeaf.Twelve.Irregular.Census17.margin k)
      left;unfold delta;norm_num [scale,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.den];linarith only [cut]
    · right;unfold delta;norm_num [scale,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.den];linarith only [le_of_not_gt branch]
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22
open scoped Classical BigOperators
noncomputable section
variable {g : Central.Classification.SeventeenCentral.Annular.ShellSlot → Nat} {r : ℝ}

def initial : T:=box fun i j=>if i=j then 0 else if j=i+1 then 71150021-DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.wall i j else if i=j+1 then DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.wall j i else 2*scale
def Bounds (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (m : T) :=∀ i j : Slot,delta P j.val-delta P i.val≤(get m i j:ℝ)
theorem initial_bound (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (cap : r≤(Root.cap:ℝ)) : Bounds P initial:=by
  intro i j;simp only [initial,get,box,DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixOfFn_get]
  split_ifs with id front rear
  · simp [id]
  · let l : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Leg:=⟨i,j,0,0⟩
    have edge:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.exact_price P cap l (by simpa [l,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.legal] using front)
    simpa [delta,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.weight,l,mul_sub] using edge
  · let l : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Leg:=⟨i,j,1,0⟩
    have edge:=DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.exact_price P cap l (by simpa [l,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.legal] using rear)
    simpa [delta,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.weight,l,mul_sub] using edge
  · have top:=span_range P 0 j (Fin.zero_le _);have bot:=span_range P 0 i (Fin.zero_le _)
    change (scale:ℝ)*P.turn j.val-(scale:ℝ)*P.turn i.val≤_;norm_num [scale,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.den] at top bot ⊢;linarith only [top.2,bot.1]

def narrow (s m : T) : T:=box fun i j=>
  let x:=get m i j
  if i<j then let c:=get s i j;if c<x ∧ x<scale-c then c else x
  else if j< i then let c:=get s j i;if c< -x ∧ -x<scale-c then c-scale else x
  else x

theorem narrow_bound (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (cap : r≤(Root.cap:ℝ)) (m : T) (prev : Bounds P m) :
    Bounds P (narrow (short g) m):=by
  intro i j;simp only [narrow,get,box,DiskCovering.Exact.Root.IntegerDifferenceClosure.matrixOfFn_get]
  by_cases front:i<j
  · simp only [ite_eq_left front]
    split
    next cut=>
      have hi:(get m i j:ℝ)<(scale:ℝ)-(get (short g) i j:ℝ):=by exact_mod_cast cut.2
      rcases two_sides P cap front.le with h|h
      · exact h
      · linarith only [prev i j,hi,h]
    next=>exact prev i j
  · simp only [ite_eq_right front]
    by_cases back:j< i
    · simp only [ite_eq_left back]
      split
      next cut=>
        have lo:(get (short g) j i:ℝ)< -(get m i j:ℝ):=by exact_mod_cast cut.1
        rcases two_sides P cap back.le with h|h
        · linarith only [prev i j,lo,h]
        · rw [Int.cast_sub];linarith only [h]
      next=>exact prev i j
    · simpa only [ite_eq_right back] using prev i j

def close (m : T):=DiskCovering.Exact.Root.IntegerDifferenceClosure.closeFrom 17 (2*scale) m
theorem close_bound (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) {m : T} (ok : Bounds P m) : Bounds P (close m):=DiskCovering.Exact.Root.IntegerDifferenceClosure.closeFrom_sound _ _ _ ok

def pass (s : T) : Nat→T
  | 0=>close initial
  | k+1=>let old:=pass s k;let tight:=narrow s old;if tight=old then old else close tight

theorem pass_bound (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (cap : r≤(Root.cap:ℝ)) (k : Nat) : Bounds P (pass (short g) k):=by
  induction k with
  | zero=>exact close_bound P (initial_bound P cap)
  | succ k ih=>simp only [pass];split;exact ih;exact close_bound P (narrow_bound P cap _ ih)

def upper (m : T) (i j : Slot) : ℚ:=(get m i j:ℚ)/(scale:ℚ)
def lower (m : T) (i j : Slot) : ℚ:= -(get m j i:ℚ)/(scale:ℚ)

theorem window (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (cap : r≤(Root.cap:ℝ)) (n : Nat) (i j : Slot) :
   let m:=pass (short g) n
   (lower m i j:ℝ)≤P.turn j.val-P.turn i.val ∧ P.turn j.val-P.turn i.val≤(upper m i j:ℝ):=by
  let m:=pass (short g) n
  have lo:=pass_bound P cap n j i;have hi:=pass_bound P cap n i j
  change (lower m i j:ℝ)≤_ ∧ _≤(upper m i j:ℝ)
  simp only [lower,upper,Rat.cast_div,Rat.cast_neg,Rat.cast_intCast]
  have positive:0<(scale:ℝ):=by norm_num [scale,DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.den]
  constructor
  · apply (div_le_iff₀ positive).mpr
    change (scale:ℝ)*P.turn i.val-(scale:ℝ)*P.turn j.val≤(get m j i:ℝ) at lo
    linarith only [lo]
  · apply (le_div_iff₀ positive).mpr
    change (scale:ℝ)*P.turn j.val-(scale:ℝ)*P.turn i.val≤(get m i j:ℝ) at hi
    linarith only [hi]
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths
def chargedFloor : ℚ := 167877359381114394744716576365719/50000000000000000000000000000000
def sinLower : ℚ := 451552082733941185930893245229/1250000000000000000000000000000
def cosUpper : ℚ := 93247222940435580457311589182183/100000000000000000000000000000000
def rounds : Nat := 1
def sampleId : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Prior.Id := 390
def sampleEntries : Array Nat := #[26,78,134,199,262,307,360,411,470,526,533,557,607,634,672,693,26,78,134,199,244,307,359,411,470,477,495,557,583,634,670,26,78,134,180,244,305,359,411,417,443,495,518,583,632,26,78,118,180,242,305,359,364,387,443,492,554,601,26,65,118,180,244,305,311,332,387,440,492,551,15,65,118,180,242,246,281,332,385,440,489,15,65,118,180,186,222,283,331,386,438,15,65,118,123,159,222,279,331,383,26,78,82,111,172,231,293,343,26,30,56,111,167,231,291,5,8,56,107,167,228,5,8,56,111,170,5,8,56,111,5,8,56,5,42,5]
def windowsPayload : DiskCovering.Exact.Certificate.CompactStream.Payload := ⟨4887, r"2;0^:,~lF/rj(e@gxA=Pp_&L700i-ZA08bGh$tr^fK@E;zaeIXocaB944Tc$Cq/_3P%Z~:G4R1Oo!dDV*?7Yq&U]h1FDg=^P%=z^+m^8og!yXn*(.aQJjKL(/stZ+M*&a5SNU,txKE;W)BAW,z-0a!E(7ZF?=NctelZt8ahST:T!,2:;k67jSd_gl7a8_WyXs,)-Giz7sfb+%E-I3M[8.c(d5D)u3xNE$er:]kM@vWMvgtoKpRBlIiOLCbXt+.:r^*CXB,.ifa4rM*N&IECdOt*$XUmNK)@,1%wUe5~JQCtRa39_G=BbyKzrear+?75[-5%48%*5Qs:doMZz.vq:6l:.K3C+%a$bKe8Hv4Ri(]0jz$bLOYMoX~G&rQI7&VEO+Xxlceyp70y&VGw(kWvKg8,h08?xQ_3$LYcm,/rqoQrxHNN9*efPvF4a?xS9cXYUCHG5/EB*xbkQ4e=^-e-I9D):rMu4a^Qde:JarW!/rpt/NA;e=wGPMW?k;&BlLtf11=Tyml;lDN5g-+,Ld][@=Z3A*kI4+$a1y]Nb=;ht%E2+$a4-]$v?k^N7vKGcw43(tZ&^6S&u6M!sq-Vk_4DN8%]YTRNF7cr0h)/i-t]Z;;!SAJ2m0a=2lRer9Kq+cu)u.X$dlEa&E!/IkszFPSbU2,4=G#D03#gE2ZXJYL/^[fJkZ!qk44eyTz)wbJt1jw3FtEl29s:)+X4zObbt)[G_:qb^n@BJFwze%#dv9Lo~cLf(GvF7S^V;,V!agCi][L2~dN$bSNh3g&XsCW63!z.(QiG52R-3zFD:tuHid/krnFTP)_,W!/K[BF2A4FHXS?@4QmWAUiAvET]Kf@k:!0c/)#:YSP4ip)ZMza[:bNFOr+9[ZERcEck)NaSur=wi5Yr&!dZ%,vnI(oKom45*I@,OuL#kMd2f%8xLx6uDK2@mjDAcPF#McOOOPaUfhLxc;~2m0)[+CAQosM-~)V:ZPP9T00%XtDh#8SS%425!GQPxpavL#yBM?~5X1sbzyQnuxvww9ufMJ=wK$[HFacwS0D~Y5A:Qk7F#wZ:voTN?04p#6=r%qC3xEV1&m;fe05HG?fM~#c064&W$wUK8.w27L-vxY=AhI+z;P+sw:D)H+P_y%vAVzgGr6d7n9$F?k0H#w/W&jvqpd4fa(%/CGli~~&W]YqDV/0Dv04Oj3DKG%=5CH/K0_v81:v53*!.#*@LvYgoH;l=(e0C$m%a7Fa4KW4dZ~(JF$?3geG5_*S0s]aKK^m2Q6L0]7gOc,Ew6kyk0+Xm]HvkMVJQazY9_y5AEf5hf3=[xmFaom:X14$yYkfmIx9LxcKG)JQ1Ct.S0_u)@5C.?.A20%wFahHr0h1sQF(70!G+utU$zyX~Z#nDfKuo^3G^UE!0;c#(USEyCB,_=HBK;R#E*5#Q-q6W++;2q[[R=!Y0;YtBWPo@YaLf)2NCZrP48V,Sz%-_NEx,cINBa^)d:2719HnyNMAt4be$wTo3(jJ%]j$qY1WprDOn=_Ne8xx!OazU.%)p$&Xkx;wEJi@O/DEQJbN4~QT^0&=F6qMQp^UQXngZ%*RAyH#&]PYIjnn[re9TM)3k+lc48WMsyu(lh%-aQ11hT]o0_h2hcC50%9pNsoRI/,RVJ@LOa@%6Qrs[z3gJmp)$4F@g1kFIu6aXy1!%PKE0_TL#EC9gJ:1b;v5G+8fB.zuz6p$.cdSdT25H9.yV)59IFD2w6a?v+pi~uah(xSiu0;yvzK!nOf%nS]L4pe^VT*?!bj5I@*fVjj6N:BuhVPo:h#03u81epu+&qLKOEC49*?K!mbKZh2w7C6,_zP@?dp8+pvILCJ(zyl0[BE4;%R!jp/%s;2(0879Gu_~o_lG6es01&cL0dvQX9O=9UJ7$a001G[s%B;]Q!JufphRh4zifFzKYzyg67]0b-A;.x54Ke[pk?sXH888Pm5HJ8k6=:)/h+1+:OCTXVzA,rx.tkl#B(MQv3+.tM9@F%uEf5Sb=/?e!0Zafw02IPV#6Sa#rSUl82gC+X5X1pYg9Lm4wJ~S@0R~$kj)2e2mI4fl!B.23e-foEG74g:7cMXe5McoViV,^u03gS%6S-4e/^Dk*4j^Zlb5VeU25ABu5&Oge0t?C[,crS81Q,&T[R68tNC+[,Hg0kYj35wX$P4/YGngPCL5xhAy3y)DfP)38dVOY2n*jzeREEHhPUr#*8BrDQ9I2252r,G0o3KL&=DO8SK#FWTH?3mwo:A6~UGKm@gAR*3%oX2&0R_Wr96uYr3@&T5C5bKq1Q_:.dx4=.*a$IDWb(E$rGOA*$%+a%R#$)?L5,G3aLKKJg9l2fx1:w_0S0tjp@t)]6aox(aVvnIG9UyQGppG:,7Sa+5M&nd?[8hZARx(ZlhEhT,atW*0jgsdETsU01@/;?r6e~20t?O^4Py:woCFyiGuRC(G30e65F4Nf5M^;VjSI&RAi=.uhK490KtY]YH[U)u6o7*e6D$tp&S;P#4NkOMHbw#r7!b)H8%TTv2s5a67T$nJN#Z/k$Ksma*KcuOq5xKSU.4Risin(2fS;F7JV&FKF&sRI(OF0TQ2Odn]q9Ktd6AGF0R~,&$,-bGvH_burS4pYYy/r%(app;F+]f2+t6;b5M[IX9cXZ%3*30kkLbU-;uyfF4j)nM5M@E1R[gX+z#z!TRe&9+z(Is94A9nt&21t5#y[ss@.7fqFhht3KtZ0VuJkJpLGNMzWIuDa:P)]N)[$3q2/Keha0eN,U9DvvAZ=]A,]Mrvd_CFdz?dB$;O1MObEth~3#JUTG[tQ/mgD!#vxt0ES7ab:b+P#2,E*6hXZ!k!uGfdkwm**):Gut1(bX#Ha00?;0MO_#wo-/,C=l-i+GR@3Hn(4jFK%^^0F)WziqBTCi^V~YOkTp+e_mH?drNl!fcpI4z:j,iY@BQ-%3LAv[rNZ@:HunDgNrfE)hyir;aM;K5BwuoDY^)!v+qhl$BI]LY+wJ6*K1^mwg,TA-2Lg,R=,kmu5CP^Z]*x.=R8XF:]/pq@=$)W35_&qen$kQN.k?StZv.J;T7vmup5x=wy9p:jqX^;/mZ:D[MP:DSmE_1B]edMsBvNOMh^?gd![#_tN.kl&dXX/;ati:OsMRo4(st,.prUHI7VGQao2rUPj&3p/q$%y8Q^IAtv&)a%iwCgumeNYJ/c;~J1t#QKn+Y?U66mhRy*T[e$FBBzG0/@bk0*B?ud-nlr&aJN*CU[ite,M!oCx^.[qA&&y-o/q@VAR;/rf5llOMai+1Cm=C?6EUv0OXk,-fKFoAYUB:#z13o7kv.2Jya6Q0fhDXrw5Pbm^/0%L2Nw:q+L-Ljbi.(qa/jf;-3WtTj/d7A#,y!sHQHpKM$*3Rgy;t/E60S0.6kIwM_6aoyX7o)8X/r]x!p2y#9pePGDLgbU=Ak70_jcmd^EIP6vZtLXbDW32#,=VBo!?m?6!k@aIS:pg8]XH!%c2-Y2$Otoy4xzLNqi@&o!Bkev*GzyQL6kl~Sall!fYjtqbRPAb0S0$FWRII8QUVMIO0YYW?t1#RF#mmBp?69yVJ_W0dUrq&cG[HaH2Sh4oCF!/?:sCHhzKxbDuM^;#6S:Zdf7^Ly]iq%b?_kW&v.IEe,qBRqdw01[C.93ZUPJ-3nxlQWhev~?hA!qo8SmAJ(-:Giqa8F=^dUXlD[i+8jt[%gB^dPmlUG@0R_zYzu/ci40YK#U@7P*1Q.@ud0QE52r.SkKz+nG5D-Vg@YoG!5_+W(ieuaju@eGkgDlO&(UZ4-0R_z4Mha;H,U19mKFF/0W/sSaG5w~[Af(U-F3LT;KoDVz7D#fYz#zs_twnGVKtYA2]XVlN0E0PK,fh]wivb1_uO?&VXFLK78P~KThO)Q:2ry6R8c2p1U/U;Zo]AAX3--Gap;Kl~7-2?wXTl5w2r?f@Xb,%I5D-g7v*(.e)L.aRnjnW9(ds_!g9T~2l(AWW1]9@D/Dx=Q40U&h=h/Pl1Q,[s4Ts*8SO@rQC_6;WJ5Ug1!FBOb3lLx+L5N[Ga1,KygBxw,H~;9I0R_(Wavy28X+5!:fp!8685%6Vwch*$F$CnZcm]w75M/tRLoST~z#zqT.Op22EC4_+2j@C%nBIVc23NnWs~?V!0t^tehSbHNL.AXX:/3_CKnD)CVE_?+zu(vF0R^Yl0;2jI0t~gWTZC.vI0P75M:sQg/7.O~eVu6o6kZ;+ya5IPvG[OI@lN/vh65=iKtX?7Y!r&K/m3K;cJ!o+qR]~c47KLnl~bYuUTgk7K&Xfi&&:e@A&HKFr/kK37%B=)o._;c2r%xp@i!F)-1FRB6,c?V7ZcK#l~EKE;GPR~b&3KE7]4mmhHpRw2s7r917pTua1dl?@.7uXARx$:JI8dkV1bSB@M31J/K0qlxCk%+nYflD7y%1;hf%NuFjhqM8dW$55Mp1j;goia*jCjsuK+4JfP(,O**E_Mr2z&%H,lmK%^,$Y8KMYrM9z2wF&D3Bi)4rh2%7tdWB~:Mq4Ea0bOH/]$LL6hCWHhSF:LwgeZ)8j5M%p5g+V*O03gdB]5%1d7ywjd2i[-k2s6L5G~&EiAn^:93.Ma8SG]M#o8SmC8Exj:0R]jGBd_RYf&vT;(_,wdDBJ[YFjW.?JKInQWX(GubLbEdAji4r8W)ZrfI*63YXCb=3ES~n/?!A%/QsQky;6!ffPLNp2CLfBAj4d~WyL7K2EFfhaG(%in7tin5MUt7h+yRlv:U)dyvNxU0KvQf)PMpE,tUAs0R]kVWRII8G6D.,!:DZn3.MaWrawEx*_w%30yY[o,39GFI[8yf8OTXM%MZ.M/soK]Tc@=Jd~33?U[@xO/Kyh/[G%Ky9eq50or9pWa1QgC@auO(([,+Ex$N$W*Y=))yIRRSMQ;)2#hBi_yFP$H]CK5ySEzAWsaH:Z]W!LcmvOOw%SSqAjC_fFp6o,+HteOrU;%s/3cDcxfTv%@zyeTbrJjXa@Qh!kSZ,6Sl6@@EplnE7wcrJ3omn?uua4Q.7tX*[;=$9%y@(KC4,VUI&Km)@dt.,[-,7HVfVy6;6t35Yz*:)wlh77:/YVIkI/gMW?+VlxT-UmX*Z@g[^H3tnx(%(cird;r%4hrfE2rk=ziiI)H-(~^,RVdrP57mx]F]xXEZZRs%S0B]8(/b*@;0sVh-aIk83F6iJ/lktyL*cM=]wD]boRNl,jsq.Syr]=EI);QZ:seUdCvgTEXOw6P4of^O^m%,hqJmX;]Y]A4bA2?jswAX)S-rX=/p/.;4K0YU?=4J!6[yx,~*;Tw[DF6I$.7JW6;k~/Qk$n#]eHXi~FFxaPlDj2s8Y^7T$nJ1CxBkUz[s*o9qxD2paGo!44oC0S0/c(bk6wC-^+O5$NUMNPGktGpKhP;omhx5MeUFYZ!Ad03gWd6clkw7(hXj8x,AwAhdvkW5Z@Whn-y$5Ab;lUukaO+CzaB&z2vWZ$ZEyrS=L;un/I8$:nTiOn=NBtW1#QgTO(B]S467F7P7zpa;JtL^45#oPY%#5MUC4y$Zw7AjaS8.-ZIwL5;b37W0_wfP)jQ1ZZA3fJ~RF(-=&tgF3yFa5PGQ0R_1$hQN/T0HQBcC&d7RHrz@!d^UwrZz9RUfP(-[cdYn9iU9?ocA/Qzi7o-R8E9=L:oRl%2r+_x8xOrGV5up=?of8F9]!7#fCw,O1nyhqU=0gmG?%hAAjHpL$8=$JfI*O3hY!Z=,vEOnc_H3@oWTJG3_R%@Blm~[RbB,uzX1jTIxOvXhkgPK8Hf:0zhejl2r:fx#aRA0un/Sv/owusY)aDlI[n%ovfozGx?3PU.T-Gk1^;SpWYBLECh?9UImXH,U~_0Yp##/Vd[^=Aoz+w1J7+hNNc#JQl&]R=wg((024:UzdebEV1/^*TzL3YNWoY?tjO=qqAosPHRzV._dufIr0S0XBI4n9BRssx+;0@lspu7YbZ:lM#;aNv?sI77T5.DaQfa9KOZz%4Ex9IRarWPB&wg(*q1MqL0QG09iMxY;hg%t61kd8n:q4EkGQ8bh8w.iod#~q!n]n3Y]B8u4iLLb]P[[U#OBeRSHo+N*+8B.+O%18tR2rzhRh+MEJ01#pZWN)0Y2::9-h!nYoT?4]rgAx/DBGoQ]EJM&@oFPP&Ajgr?S%RYgz(I@Fu-&E?fP)BJHPDnOVgUwCQvUMd]:lOj89;=RT$q#uFg2QCuwz&V5M%:Zi]R$qz#z*f01+zBrGP/4ITj1E57K~xS-RYWVQPp0H)k*qAi,w-!HbT,KtY.$0$Jdp&H#fA32w4+c&Gse48$o?qTf?k1Q^SxSj%+Kzz8z:HHZVbU/U=Fua_2&#S+@A!LMK,L6(S+L?a.)0D_UwN!zhTtpNsJf*4zr*.Jz+89)pY(;swD2r&[bnIzI!5Mc_eyN1[GARy1q0idWc-y?*2A(HmA/^zBp22UL(f@YQ]0t[a@ZWZw!NCX)-SZv+06vzlOEP,YD3t$jr%Z]T/,B,XML4wz:c~9?FfP*uR9QQ.EK&slvVx0j73=mjY$TL0yOAB#_g6ISoGU9uSy2cO)5MgosbNJja-2@DZ7_&S.a/.~KIRvSzWoQ6]23&3,]f*H90u1.#ARAAjfCYwmnC$:TRDGDm.N$*T9&87#O348R3_]8@s~egE7((If3MWJa2s07r/36d?5MYncl5*?zpdiC#,NA)bE5Jd9cNW(]R)B*q==0wtxB&)Ww!p!$,,,eZ8LX))+V3a;2s1bd)@hJ@=DOAYAQ$mGARxmO&X7U+06~quv2Io@gBNRXc*W%a0R~eFS/nmNoB^Bw%$:~=+c*RnFe$Ac%FW-iWa[8aQmp@GAjl$ODmHk)E~YUXvj9Pe#g=2mAix1T!IL?5KtY-Y3Eg,y0xQZ#+8[jnc:z_qVp-%B02kg.ywCv#3/9uz]#_p)1Q_&4=_jQzKnO6:5u1SJiXaeR7%#^53-+x/If0%6TDz!&h$P:7p8*CGxW(id$2bBE7$v&Nkv^XwFjYx%5WWZq5N5L0$3=GKARxrzfdqrPv-aYne,Q6:/zxPNmI)t#7vAXb14ZBmU/U&GMS^;.046=(Yjy$*7=/@F2FBn72r_CPEy~5fa1dq^BHrP.Kp=AGS?:+pD;mYoV1?duMgW5yUP-=rT7m%vud3IQ0D_M[M;e42paBL,gk1N8a@^BS,kHe?1]8oZuK/n6CvX07fP)G^H~G6c0S0u7f@h./.N?$-fNGuKePjd_FaYdB0(n:n5Mu?oEp[GBAT:Rs=g4#U88~hgSTU:wzP.sg0t@V(a9DIM1Q?:GD?cP!KnO8ov]z6A=DO0krCuAw$)F(3oEy$r*rz~2g9]x-$f;VK1^HK^O[n(n4B0GR3WE];Vqef2NC5=@K&8wu7y/AE3EHo?5.mnPFydvl)^?NPWUMk;zEuzqAkQvs7%NGD06~/sCL8;HgB?Bw[41m_0S09tr-DmJP6u%)^9LLH3Ngh10Q.kN*gOIZ83_ScepKuP2r?,L?4yr]Ul/^Chv(Fflo0_Thz8~R4gw!_IzDIzHbKjLF06t.aKI2_b^?AZ9wE.gFgg$HQS~x[h[mJXM?w@;PEGT!9&;S90R]jY!.,Zwz(6l=tl9%H0#kojF&Wv8%#rVFO(^cQWt+s/gSy(U*n[&foRlDcW],*B;oa?%C561PAP]8*rgfKa6h#Pr4%@c)iz&H_[#@QD;TpbIWMDf.M~x=]9COV/wHs(K9,STTKPG?5QIkQv@D9DW??/$!D?v/2Rd8,1Ch.UG6R$@Je~tJ(3KjLLF4:ES?oBi9%tx5I)wTavJfyyEI-Q5FJ(s^C(GdMQ),wt0InQl:,k*~^uVtIVlukX[Ij(b!A^_*~owJ*aEIoa~7z^qg5x5bnOlyVqTtSQva(VeRS)w8O,D)n(;8Q1e*CVQE,&WvxJ:D0x)o_(d.=b5yF1w8[wSxa3I-JWaC_~=Rx0amLYlZd;*y;*s[@?9pfWx!Xdx09Urw/JFCjcHfrG95JqIIP71=6RN?:JuF74?Uq(k*xO^8Z4(eXo=Eg*#?VJVg5YmZrL$9-g/VP:K3OJO:/_BY$WSjO;eH9QU/DRzV._oVEs?0S0hy;N]9lE&:b#7I0W_fP=4YS7ggwB&lJX?7G*e9#MO1rYaY=Tl.4LJWv:w/RE)@r2p)To0#nJ2cDR+-&:+^;y8:;fzEuCi:Z@eqa07p07Ux$c~_TA%Kl:lMDfWxfv1td[LzEnCD+NkYDJ&#Q?pY!gxH73rvNHBVzX!rL!R9I)Hm2X2r(5U)s&D3zz^?Q7&20D3-+=~m^&0s1Q:ryu7sgP$OtlJ[Ot:;0zeRFk,7@^z=Q+:hx#FM1qQ%DgB).=l1(Lm6ym:$[YQnj4D~/17gTBj1Q.@GVZY5F&.HbrI)TfgCLj/E#UJl3Zq8sJL4vLRA%kAP0D~-itQTiXoB-,L5#40tQA7d?YXkWSX)pvBcAY~7[zQ!7Wc%6I4R@EG%aENBF5o~QL7gn;mgL7k0KD(d@y]p1N)M3nRS*znpB[.#4FDj*lCfPtgBrj/gCE+pr+7I41_LAJl3IcR0Yj.Rl:i]XfF?DO*rNbJX:R20g9u4Vf_q5J0S0r1HwyTVECLLhQv~$GL4W~AjW8]M0D~;1&v9?Fz5xbXGrXv)0t_g*Ya*vE1Q.I=rBULbXb3Y52*TW=yKoR:!V/!$,B,XML4voh;ba_W0D_up:.6vn$?ix)%:s72m7oF)8E;3SEtf.D2s7k!fNegAfDmEa99xx(GvFZ1miWAbTk3#8gC^jxVA$LM0R~#&IpsgV0t@k5u74YbBm=~VofoMqPFM&rWD3=ND4h=x$]aVKu#x~Eizf3e*rz~2g9@b8d%]ov0a;MWAP]3HodD(Aw@qT[DfbRW=c//G6jvz^x8i@.25PEGe/f)Y3~jNN!,bdv17.3.bU-CXedB*)fP)rX[zprf&jAKEK::dgKn8D(4o??XwPyf:263$HoWRck0u0kZ9=lxG,~t8~5MTghDr(%Y![&V+yIKGsBfn?O?guzCJzXG!m1qEi20)V%NA_JE3,1YQfP*$fg9Nr$0S0u:cH$qUoB^Ao%AL&:L.AU93;Ptq;*I+HyUaia0ZQ/%PzW%=D5s2G7yway(*oE8gTCLW=CB0q2rvNF%8i~d01li!vA6*S47I;)EXQa91R3ha8y5b&00+.Cu^=!c23?V9XM%+R0t@./0TQhI1Q.)c2xVsQ2r@kE+UO-C0LOmXiev-BGCZ:UyJV0E5N4:?q_;d6pdiW9IwBhH9e@cBHC/,j2R8tN23WjbI]#$:0t_yfkc(8h.OCT%9HGewL3ju/XG~K~tujy$Ai,C+ds/ZIL6oqmg9=ua2m8%;yaG1xEw2!,0D_ua@1reSf)f_03/#lAgAeI*799(K08z!909%:Jc~k)gZ9)Em;r-JO.BMVdn3Mz.F@vLm-GozD5Mz!UZ/A6JpdiUq[XO;@;Be^Am!Ip1=]8MFk8Los*cyGEPn%EjQ=W~rQ4^?SV]g5vEz:]]R]Pmw2na9(/+%?vNTRhkLofEsa![4^sV*mij6EedJMZ7@2R(@vC=o~:6M%[Cn(B1%,[nzfYflRe-UDcqm80lhcFpg_9[*MMImXH,lw]BEP:J!z+y=,.+m?I*)dJoB,[@_M-()_eCKQi7v2)y*oyc.-yf0.G//NjVc;cqPaoGDN5[vC$)cF.!uwNYHzyu]tPF%^3NSZ#VybNF%:h_$c-4qMa4#ghQC89;OXn!DK01AI0z/BTRg8+?wv.R8:l=tL4YwrFH0tszX$pMZv!f_RXdA.Y?vte$r2qXo^!bgIH.6t]t=CZmJ&cx[-kkOk+97zB[+m30cKw%^j/gbs[AD+Pk#ogq:4TTf~WC4VY:z$O52x(3GMFmL0oNH7J@(swYxm.t2@y]DWwlsU;NU#bd0Ysn:8guOAAMk;L2Kfs_VJ*WyhhoG4i,~2e;EwN%sh-Z:gs_]ELo;%nT6*uOt+=ypvxvHR1[.9w$bOkvL@e#A1SEn^by*i!0HrdK]a7GLQdO=&Fp?~yK)4aWPEK,7WME+[!B52.!cEt_x]WEo3Os7bLV?T]#%@l64vc2N9BKjyqRCLk0utmovv41HZS5Ta9MBXb=*$(h2uWd1t=A[sRE7EY*I+P_=%TC+-R2),JNU~jRg&AIpKd@]Qfkv^fP^VoGa^,hd^Qd1q%8sod%Bxv1QK#csLRkQ-nn+HS:13Tn)-^vKoCgNqE?B;P8ATZAd^=Iu~,Cf#f:$&+8[k(NV6g4L?+Kss42k$8Gs#+fdrqQ-ft,8C:9#WJ[w]7v2q+V0un&z&j@IqED.407z[vEVnv^_NctQOev@CO9^a4mkT8*=Eb2t&A-[VPzL#KO#n_W!z[]XDK(:7t*AS0CwL_1]jbac$(EyaNun:;kkRA6QD~3;AFX*6w!]nMQ0K!!Z-%I#-0TOYFhaxD1C!1m2qGt$jh%VII1[=CZl[[P4@=JpK6GxyRnM6GcC[!c%m+q/ihrT,el8J4tP*6ZnH7,[z-9)BW[e%GdR0Czt,M=gs.ff(QZv+~q2G-[c2_yG1+eEknNQ]VDhaM1)X#4g43;/.kAsyy)Vzzs($QVe5g@MCWltg^:sr@Ie00n]=03jtOn:jKEQxVh=*5v?L8)$2k0)(wKq$M:ZNlJr_A@W8qQ@0Mg1[,%mi/YqM]8YlPeHNr3hD6^LAW9ceq.9Ocb.ovzuMiNFb;t~]Ap;![P5XUKTf@(_CXm3wGJ-ghRc%HkngWENim(2q2[+wLB*07qY!ClP5+#L.nj2UIqFwNrXcQ!HT818@NvmKpa@JBlN=u,pzz~-!;;SNoAZ86j]6XNMiqvA8K^),RLh5(gt*i06Q6K:XZ+ok?0SQWX$bwMckeeiUVITs,BI,/w3TEF8f(0r&93BjyiiqVwp~Zp(2v(z~0tr7Q3!hq;pb;Y26bKR@rld,JB^z1IRP*o*Ih#TkAV=^i-y)HpkqjLTa/.]6;OjA+fgyvOYO;g-OSnCTfI;TgY=^.*W~ZUw9sq/_h_aKt2_NQwrM$ERc,D+w@y!P2sxYO-5G42^O-VA@Scu*eAovJLgLva]k&dC+dN+VD]p+u+AfYIZA$2;LS/IR6L],4TmBt.BmuqGrBV7T6f(y?71POamXPvT?tRLM/F471Rr?VXK1SRNOn=7f+AWGgG,M^/1%SsRPl-~n3H*ZiNomL.~U^_F/VgaK+SAZ;M/,vRr@pZLNgq:bHHxdtk9vC,]6$A+Y+:7Y865;9ssYv7qL~jYE=C+d/RAEbxFhdASh!nMUhjWQ9v[rhZ-O5vMVJMQ3x~HFjfy~+v2Y~[lu+xrV1hf:@5_!o?HDGC_2?O=/pIV#(5tF.N2ofpWj,H1Wl$0S@-K~Rgj#LrBU.gU=lz/=1hU5n)VF2Rr:Qy^,#7V&o6A*=9fWkt7mxAHTowSaN.!gcj6A_e]q3V[0m0*AYmAixy)!gmvmVkjG(Tmi#!c=-1bC*bff^EV#tpbFUYf!@~32STy%;+#qQ7,sQ1[-W=kV$_-jM?Xm(x40?7@KIVXhPv93Rkk]tMh+Fv+zKW,tI&%K[&]!2z)bORGUtL$pJ!KosMyogrWl0n:4opJP7Kc0ts%Min4OD@MSy3EC:;emd[t7CA2=fG,vD#3Ab!ONI-Ze(^+Gmk_(PjWv:tr?L6crpn)o@+L7QcqL*V-F2KS?vIvWP1hWx~vdgrB7isZ!fB[X+eq~?wgQ;7;M_Q$HA~plu!a.m//0sJ%A/Snm00IPuWMm3%JdHxq=Hqtu!d/,EybyX78(a&):Q&8]+xQG5N=[w:7)a[JY7O~,HK,~#Bycd3/lwIjp(kO&u%MuTkcwQbZ2,bi.+R#[gn@B.HG57028AcLiUSEPzPSh^)!YH8ZV)M9h%401AS?8O:?Tuc0YKXhC;H9OCW]ODOS1U+8pI%hq5&ykVJ=D.03L=R4pWZZ[~d/45KXJ[1hWmEq.@(ZUdIqI5CsV_k+Tej5b[tM5Sh$YY,~6j0z;L-B_jom6-$$bLji/i%t*8$2?2&DG(Hjo:9KMgUIY:@ABHZrBy;J9[huJg?@T(J5J-8DX!pzTU:r$oKoFB=UnPnwDoJNzB!a*_gW$/&LPID;VUT,(i4WiW=qz=dV?hcJ2;ibZ]Yx^j]l67o&-_A1@E3bRdsUcI)z_Oq;5w.wOJ]LX)c&v#hyuY4Adv]uMqYtX;!VgYg[hztcT-TiN34l2cOw9T-s)[=fdq-LSof*cHW807kT;MeprqN!5^wO?PcnuC-DQDjWC$dvPhhn;NTCOaN(~qoQUCjkldjCAnVP?5aG!:sfMFnont?a5G~B%8a//0k6*@z6f&]mSw?8URBSsCrAFBijib_QU0uoN6x~z+/gjAVG9/Hr7;P3C*AWPZuD9PR?1rNWNl%Oz?((3S/!3tw.E;_lw76b4f=Y#04kHy[wj9GSY6iNXECqB+V2]Ns6aYP3NhGZyOgb*!k7:Wv!%P82W2D_g=/__yhC[ps_3s9n9F,1+7sjwiB,_OM!p($g,$ed#U*_USBC@qA1yJ5^$go&7Hg[xa[cz[MVkO8r!?KB3irKDMq-R9VJJNU~j6-k[7IL=.zjM@tyzW][^jO.Q~2;[oC0gg2Sa)xHfkOmUMu69yIC5.[nM_mY1WIJNQ7)YmsI8b^V.6X^I-1H9nk(4/_BCk,.Wkmo%[uo3w0RmZ+),B8Gp^?i-P&NUCqCYW80^[$jULx4z;827P4rmGzc=WX$B,*s8+hODkHpiUwkRVG,#DUEjh(YpVK$A)Bm1X1*%[%Dj@~2nAyXp^kNFo,#UYNjwrB78p0R)D.DB1Ki5(FL2;JffeaFFa#1QIAE7zA,fct+2pWXK35lEhEV7)s+fi=XeA66*I2vS*No@a@~X0HGoXI8(Olr%%)tVgNXGkmw8~Ae]Mv#n(IBXy7PFYI2xlm8:ufoC5GLcy?_!@yGb)(A$A(0$ESzT,7sy4j44_jsk;LrzwU-2_S@Mv*:C92s=ln+y)Xts_2+%BpBIqEf3=j!~sv@AV_9EdeB0EV!WXZ&F~.Wn+tV^EIp20[T[OF](j@uB=s2?cjiO]bFfvI2pCDqGGB~d]IKxH0tAH:=VTmI+#E1zV*&]nJyiL6F,Z26Q9/R^Rof12B;ExNsq!ocWWG7c2pCCYGGB~dl#uYpLu3#j-Z1h@z=aLM73CglRGN:et!zMo;;s-%d-_&B[ms*dJiHap[H/w$:/kAmfDoXZ4Y(GsdJzD9Bhf]FNDrVPUN7hFz[^QooAz)E-347K5J&)cgpUOXw$OIPF=R8(aY*D&K[ZR-Cn*#lfa]p4)j+~rYwW1G1gVERtFE~LXrVpb$N~vHbINAK63[Xtv3b4(&9h,]*bF4aeh!Frlu,:lA.!5^K]=jUFq2on2xfe6:t9].W.Y=_ixLMk!dyqm%1E*RCw/wKq+tX*ss.v00SR@CT~.Zbwku4exflcz5I2rH2qY]sG.)Uv02U-+XE9hoz~FE~Adst(t%P/fszF~w?.aT6NmjiBR5;@Ut!zMo;;s-%0fe~?*t=]St_icek:~+YW#kY*LW%g5AYmY@/cd~aSlQM*%8CGjb=zV-fdqi6WPrySd?y82Dw@fcJ?xe.5/HPmN1&z%8aDdfKmsSNA%p/!x8!WYgq~83Hal@vA(JMfegO$q8Q7f_5Lh*7,z$~?Kt!q2AwUo%P/:u^5K2j69B/6-lZC0B2mloxMB@Tnay4lVD3_ToQ)U9x:Kk,Zyda8@XMY)GN)l&uCJlHX0otOu00^nPq%8sod%Bxv2og9.;0rE@wE)Zj])[YLIDw5L2ub;@nLvV/a^mcwkU*5qwA&_!B(H:-/Gq[3i%7E_K*C,P-t_3wS_bR_0R)P1&Oj7OTyrNrfgA$~/Ook%1[-Od-;jdgy-?@%pi~GX@PbG+5K0rf7[oYb0fDT38pI%k-sGgPfT1X5t+1e/N^6d&eJ-Sl%d!ZI0fd-6#L)UwWG7/4%GU%5CL]]?5-ZDmTAnfliNq(c3;w/LaM1Wj8;wd75-z!2bN,p%mCC?ZEsiiSNo?(KKw&G))!]cOddDB7B$5DL/4P,2WGCUL7!XRy7,c,lO0$]:L0_+_=MPZ,VJjr=EeKG+(O[2D[~d.~5KXJ[lvxg*,.Sb_f_;hz0HMHKa?NtKqUGSYVJdBN?lsn4loC=;B&9U3?;,sz76=*q1f88gN^6GBEh*&YIRgnEcIW[~ql$N&pn)I&+L7QcKo_!cLu&wn%f1scCj:YZLK%M%&cFvuXafmM[zS(E9emL#9EhS2tZj#OgLoiVFgCasAV[a^K&IdTq+KRPuMiNIb;t~]p(##tF!d[y+##CO44]Gzr9m7X0faA#j45&c33Cr:so!Y=#:VLj@y!Wfp$n:cC0s7e2_67Y?pWEtxEM.6!=S6fkfd@BOa#C%Api7&OyL3N1/?c*LR5iq2e?*@vf4y!?)!S9pshFU2?75)&Rrq]6HNE576/kZT8?HFBnYe@Qjy3IyxtQ]P#]TInvp5/4:O(yI;y1M.@jM6C7.GPsb+woI0CEx0K!].+nT+n.Aj2fNt6Jrr,8?Q,V*M_V4#68%%??31D*sKUdx=K&fOF#Edc?cqZg=fgeIT$QwRqaz*s5f6$A,3+:7Y8v$kU906[!D:h07:E*~4,0D;-]0@WDJwT5Kx5)Xicm?Y3$1qmo73#s2_Cc4Jyb3g[f1ddNo&e/,:7w)CA8CD2)*-_^l0un-!AP+$pK=,X4LO/os8-J+Nk.1&%P5_gi,UZLC33orq,]KDikyfJ/63x*nY^[8Y0wb!15F^PkNR-^0dRGHY8?9P!@1D%tAeJ_IKsRqtZ0%McG~gj5=Z]P)0$78#)hQf,i-dwl#exK/R,:n(2]S8*&Rrq]7).xA)Y1=Qg0$ba3;zhLYi$zX$#ya!,4i%NglTrBFff#c&=G/vA!XCgvh5&&I(%KM0K!WLzOm=uivl.9DUt$&Ejt^J32;v))ja$IJ!a5@EC:/#md[t7AS@q9OONmj2!B*zln@9~s3U]HP:;5l7.!eUu5it2ULYYO:)Q~?f*+m6Yk@z,F+TGHhaxD1G#g:v0^?+@pHfD-o.]]2SOgLk=R?z$B=H=ZJO$Jc%yzp]Kp05MTul$9lH*P:,%GGCW6Xjg04Db$7)bVHfN0Oy7lUrt2:/eA9?yO!XlxO%&IS=f=X][%Bv8(6tUhoA*HJsrfCtSHyMF.MQ@V_!1PNj/(P4i=:X-uSoYDpo]KcI_BucGs[R;EhY3,#4AWC!znykGzBc2aoz%Y:u?ny$T1p^;vOX#&B5V9u&[#]1+Rq/EI1iGsnDXq!?1wqi)M*^5)f73hS5=y?[zT==+cotFv%nT)Yh1I[FOJF~Sq41CxZ[+XJb,-r*[k@H*VIXMh#T]f^O#uN.Ab,LJ%N%4a0tA?pO*rC6VGG?!kT;Mex1[z05~W~aj4oIRpPj3yB[Z;?:VH=WlmTFdASg(hD]Lqzg@TpsVH(6BqSX-8W#B.3(fDHPf:1?98F~dkD1WQ9jsb*$lIjJ(2?JE3fGCs#Fj0M+1[-hoWgtuPjRoLg3K$F_4q[:2NN3yd?#wQ_&tL.w&:)f#skVATA@mvX,!H&HafPv;02FSRB,#:kDXAb7tRRgcKtZ$tdKM-+i/e[o2!IfiDrR??At3ANA;Dg3hpWi*GC)E]51El-1e_D1**=HYNT/1NiUA2aLlwSg5-9,i&@7lPAQYo(jiewL?#6nK2ueu-#OTZL)r-89.4@/%rfiTHp(3hj9zf/Rz]HWQ0K!e75~f=hR0CS&w_cj4jPK(t2=YKGxDUJmrwoPJtO634R/TW.A!O*o6cr,~7;qGQQ9uw%ZtvjPsVqgu#,JdOtpyBWBUgx:Bv_AqLOTa#z/Bjng8+?wS+_CJ1c6CG:;5/RLy,Wbb?]3xAA@PD5]wmfewkPX#6gG1&/4dDJ;?o7LD(06c)Prq/4+CG&F~.V,wSn%VI=KHA!vUfRXTG2OMt:xc6$@igsv.zLo;%nU;cD,AOi?zS!@EN5-!m2!ANul7~oEPFbpIlvdP]COVHF*:)DtHXM6+z01%KzNpmZUDk/EkPmy3j39-=;o.a;Toc2D+gu8[HQW;@#el0d^rUMB~/OV[c5^*-(J,Yw^61lGNd.,S]gq0V=NTTO502#m@rX-HCFhG)Ic&qhEA&3hm20j2[S:D0Lz(PvG[(_H)unt$0H&lWI=O[U[1qm/BVf^kr&QazguKEZPwOz_yBoid##4ZdFnneuB(r7?.(pFy=Fp=?8kIQf%guVPQzo0/aw3h8n!e5(1!L?uxmL[lWh/K&1H)K--33zH^uWbMYQzd!ECI%98TwxI9B#/vW=^64#R%j#O00:EuC)/(Cm!%iRhur[WDD^CN)nN?3OmU]zLSGZ]d@Wh#fEu,xq!WZW08tu?1PNU.R=:+aTv]m,Vh_+oaOxZPC3zI#-O3MFv5BixAQ(uPHH+gMlAs:B%XQ!&l9jW$AVDZfp-R3YLxd3tc9wvGGF#]R1cy$Z.8^.Ya0[9?tpW*mz).!b5^nwFfiWNibCfLS$OI+u-Zr&pN~4T-HIu*y,s)2t&=hppa!_jTD1c[P#:xO-r)@PqJOT&I&%zy]1gD4#AQv+McU:^E/mZH:o@8A75&$ObeK!aOY//(5KnNvJtcp(zB_*R@AW7tPpDn96LKi4G8Q:6.DpRS=A[nRjgMMIPB;pXw[~n_6Dn-j]1dX)4c]26?Zjq1u-]gd-*?D9o4IV%70O_YJ(ZlxpNE9V$ygdfsO94MF?ZJMg:v7a:5I~i8cpZG0D9s2(QHX$]zMCh,09JfV3;y2joWc^A7zN?OrK7+:ET6^b=GzIw6&9:&E?gqKCFh[FdhzgqfkIms&Q3Xslm^iXWeS3X!A(Td0^@kz54rez1lPn392N/?Wz%vXC1dS%OCtabWrM%^M7Gp-(r?$,V6X]H5R/D;XGS)V!GnZ[(+PnEc7zJ~Oad2By;9fJ1eQF$52c3zT%]6H(*p=VnTOR%60GOY3Eh+gKmaui3;xHr,.ur@n_hbtnHVTYu^Pxf=Prjd:$s]1FG/ws5vhQII!_YC0769s@.Mt4kdnhJHBAA85wSj61qoAFxK8@O@M/p%Jb(%kEZ?%xB=1~z56W_^9xiwR@y^ba..+I^mw:bCDYHN=(st#*pg^;V60#@Ft-K=a!cZ!.%F?FJpY[2mZvcd!Wm;u1!ru=EegX*+2K?[Y5,8hV+gT6,JIBABB;KX[DI0KzAWC_F7(*C%w;Hckb,)mm1tfp*AtYtwYEHml0aS.zm-i!Zp22Dygsz/M!N0WuShj1XkO5)cLot9*n0,KT0+kXY32Ss/h#B7vj]O1vg%AC)0)(wSH/KT!o-~ukWdR8gzA?!+5:^Klkv!%CD#3?d3;w25Pi4$_[@Ax#.!BH^8&1ihaDx!uxD+G-)TA,3V8DSZdHSpwSSJNd2K4_f0Ri;hf&]$~e.#YVBO*5RBUS@n/,8C,2oj2l;O[vHwDn^I=n]GnV,=HaNW^*PJMusneyt^TFq3b9h~E2.FYCovAtl.=yj~]2*t7XZQh:rq4xw#.1doLA9n=6-TCxHQNCXLb)E:6:5&&^F]-Dzp:opL]JRv$r1I/z!Nq7U1VHofrmj?aWlc^hUW5u8#EsR&7n!yAsJwDJP0!hJ^tR;b6o~(,.s]#a;Y)W@$2~0(FREdiL[qYpPw2TnaPV;^*5:f~+dCUYQgAfrS-6MmfopdD^k@K:r8kSHHf1BeVBG#2hAEkhye60/V0tG2g]jrYyGChS4C9TnfAZL6u*&zrF=8&w!1[.k8wODbW(NW0mm1GblTw^^=7)wL,vcoIb*CiD.y)Yn?wZS)/JzPU@1QGx/@ptZEnRPej5F_c/[94)@ff2W(5K0I?s8TlJfDo0n]O-PwFQMK&];EWcYrx-6LPaYZYYMl32tzWho[Hmk$HD_c2@9Z+W9/~kejRCT1QHdVLC7eKfyR.U7+4S[w*BcqAV^P.Ui9zql)H$zo_dttrcQE=Dwe04$aR2$Y$QW/!dy7mZGlpNgz*lcj]*ddb7Zy/64Oa/n/_InCvIE.0up#Fb!mJ)G%otN%5(%IE@eYCNcFNFzDx)pgd)5SpdgpVL1Vg#KZ]mC1QGxy#I2d~4W7sbZ%@y%5FcY87)Y4_L~nh@clF^^WKO@=gN.X;At#%t&H]yC*6jh?iA(^+zP)%-1RZ9)E9Xom8$wzTRuTdU@fmOh0umlX%-;6@=Gx+YX*dWauvi497)Vped0VeAg[gV(eBdCFwB47IVGn3d#8fscrp]])f(0x(n&TKGmjN^@a_=%FgWa5*2]6zOYR0bv;+Ia11[-W9&S44m+ye17v.xNFBh_x)Ly6B,&JwWDKo?;smf$d!=?xIbVCpV-qjQyS0#VwK6bnbe1k%wCNPyJfqg2osi5nB-P]4r&AGg:CK@;ELUQE4!+r(r4r2GO7y(&fLfrP%aG6oI#;=1IMlLHA7t_uvlZIC9q7%T/7g1w]d2qgW7ePf+uLD3p]&:%/:Bu:JTk+v/@g3B,.=,WnvpkXIWv*l=T8@)XgBRt,MlEs$Z0fdiFkJq,D)Ku+*BLxX-C.uOYAqJ[Tt.VS(**xww2qmCRIRLqsgTCpI-3!D-^8Xygl%,Pk&rcu@R*$?;58(?pL)URsQm&K&N_E7_3GDijfrOepn6QU&e^V).y+8p8j&Oh~b/jtA=;ZoKmL[[[3;x~e#qo^1pc7o0*bqs=JxJ#xmvP)[DdezFIPmr5pg_7FTBipz7KN,$Lw=W+BOERrw:X3q7RT7U0SOHNnrG5vtkio/(@.tMi%t.mPy]4hw[M;wLAx8gDsyZw#jfkkk&7.P%2V(@X[qjTp(a/bwU/uE*dX(ZK:^g&vMH:=WVN#![v8QwW7RD/2n]pe,^0Si+QoOSn3Mt%6vHKo3;%KV5N.i::NCEpD1Zn]oNcvYK$At5tMy4R$SWpz5&$+eIs,fcBIQbT3;yoils5GAupPo&bI1=&z=X:kK$izgClI(W:Uk71)gXZ]A8O*w!b1rB!L?ux7N(3WzJdggS90vD6uvp@,bDooqEzlp5@K:#$S%YN7@)M%yaXiWPqt?fN(k+F-R$Fc(^8(wpdgS@q0izjCTUbn$mIZmMQLlQ0D=49obV.jT8]FC!vTbwSTrDo30N6%5]cFX+.cx;X+5zJ@WTACN6d[x1SP$bSHuB)7!9jgSSU#Zb@JdKl2uHZ4l:X%kr+/C0D&OqtE:QLQWDsb4155:Grfa~0tAbNpb3x9c5F$?=t*;-%%LSk0upq)!ANIJasIT~o-(mFQohvH4z;/Xgp5E3ep[V7CvV^^2?hMDWrgYkbah!V1[=T,l*)DL[M:QrOq2v9%6)mBC[-JgOB16&=ClHIUZ60LRg)H2VJ/5UCLCp-&mu6MkwHR6l]/Gn1h5RKU#dxhLD=6K1qm8_wwIw)fPp/+zCsET%tpid1%;o*tHA.5UqB4_goT0R2PzkWR2rs^]]aa,%LW]XzgCtkfKZa&4wffI6Ce]I:0qHFW!M&XMlcmJ5kvq&?y6),grG;*V_H]DTJ!Uf]]aaJ%LW]X5L%WjjS^ra]hH9]VgMi?[E#@$5GYGAS2#KAk+(8DLAn4yr^;Iwp(mb!fy#y8l;JJ#$v]F=r[MU_;?6yOBzm]6&&s;I9!2y3s2EAW-![QtA9nw/1PK5S./Iz#jC9(r9P^bf,&Ke/1SB~fPi8rYN()E^m1_=Q&I6+3F%W^1E%F5wVJ$_8w&rO,7Z@lB$U#Cxh_eHugsGJ^qggxv4]oI~0^?qA2:iDKuuk8=0KNhe)vT,H5G8m9P)a9QJ9YATvk(^a(S;]cK$3#oifb@tEquo8zjh%Ht[[oW0YX?O[,yx]m#Y[IIZ1(pT~[/H1PL$]I8ZGgHWf/mAOsQ:).q^VB&C&#-O3MFy=](,C[yDFI63PO*D?d-8SpTa$[VvxDln@e1[.60jPLgRd6h=ZE*K0Yiou_,2uhgGY^nRiG2,%]:X1N^54CY,AtpqQSgDCXn$b)$!9qy2*OaG]&k1A0*f-/0DBR?+lgwtcdF/2Ih.QM$V1X?-W/.h+N!2naIUc_*V?Qiy0)(Rv+e?==CP5z9eFJ(3,k,$qAOfR?k.TDOZvum#o.ay6:$mz(Lt8Q3gppERhTfim1h[9*@5le=$EsR$BdTb/z(F7Zfyf2STb;&e2K:OnN)H(W0fddEs?zS/26a!9w=CsCEeMRb5_8b-9BiNl(010@cmyP*l.IT@NQzC$Cw5Q_7y#5Tkxnep%2V(@iJ*?zfMF!%),Q~3M*!O7uTTI&.D4K00tC34JB=2_cNBI]o^Eth)%2+s@68CtHqK!QB!md=rfE0[(Xdzq2p~zzybiuhl/hq/lJn3o]do95U@mGAf?Ro?r3YnexWK^jt4vr!hf%!_GWG!k5s&;O0SQ!aW?[j^#2YwBPzVyamb$EtAXvCoi:Ag%gBqM7l0Xa3e3$@QrHQ4~0tpRh:P0GT!1gDzvIG(,Jif8cAQ0_2@5su^6SIfy60p!fFPiSoAd,u)mUUqu#BX&c5&#r9u*&uZ&qYn@VK5-%(1Bk%rk5HTC[g2qL,Uy!MPIQ%sh_]FHYdwQVIwO,uKop_&f2LSBmfj_56W_^DlT]d=DNH0H^amKlIHsGB2^z-6=iYv37Ox(5uR?B38KqyfkH#Q&Q3Xs9*6.%rxKV1di]FvMC/GhIMzLO0ut7Xb!mJ)j5hkYvLFN[kAFM17(qab!$Ml!mhvWd0ySVj]*8%GU;C~U3TjTkK*98gC!D_SSTO+,0fdZ(roq3pR$R7g=3]jBy-X:f0ur.VYgkph+(-RfC]z;A3Th?s5K1?Q#z5Ynf+!$9vp@JAcICh+0,S:agh41Fmmx?oj]O1y#Si@lf&]3(J6KEPL@gUUsbv8P[Mxp%5__rR+3Dm0Fwys)3;#Fpe620;q7PlxK5!67T5ik96[iC%0SPjI;r-..j/N^Mneqe=$Ogo%Bywq@kF:,D40WZo*dRzsNAi5CmV!HP!-Jti,bZz+!3NqYKF_hXbAmcO2qXYD7NN.2[S=AvC[o0-dB?Esv.E9g#h=USj8~vzAtK9dYEHml0rZFpXaLRqk-&/~U]s(md@$-PAVDHQZ+j1X7_wK&wf0Ctl]=*4NB_@CG2+k/zQ!xiz)+R,hVzfoCJ4;_-@HARND4?*S,L%rLVAEgZkajCgok1u0MxR8J?bGpNCOFXq_fM)5Y[mc/C:*ycp1on*&q,lD?PmdAW9+LwS:M%1bvZXW4_Ox0aO2MC;Nv=NZW)#!e5tx0H)0VjY,:/hXDkN5:gMP2^Zz=rpgrs6M~wFhzb(;vV2t,B#7hb;xLs&;T[:yKp09/CdxbVkg%q$:EGZ$/Mi$fAubWgi4)FX!z:tpQh:r&4xw#.1iA(:coC_tQ1om]qX,y.@,IR85^Ufa+gT6,k-lKCd-_$/a@Z9fLxC~%3UMibcjwoyVxUlzd$W?]BNJkPUM9dHbNNTSf.m:KN&TOI2p7S:PJo1x&j2C$2@HyB2[=bZ;AVWl0tgZ)uLG_:,c7v,9;XCQBOU^?-O5C_0n@TSdVoP7fcqH(LQoOl#SF#)kfHSfhk?v1FtLO&[T8=1gus9RLIr&3VI:JWEm+my+o6mq)IdUC&ZBpqiE0EJs*Hey%^tT42u]B~fkHqhe#aWyyaEy,m1^g4C1h$FhIs%K3_L@4P$)=wJ-Ha_lBJTRh_6J94JX0WAR#TI49.*g3tgva.t,ipEG9lV2;B(@*N33o2:~/?==4D,[6D0t2nG?lPQraRB?0cOa=_^cprvf;00:G-FWasKh1Lk:zBQ!K;52dQR1e@[LZjDlf:g1DO&2Rbt1#Mjgr#a&KRJ.tTzeD*P67#D76B/m5;%#uVF~sIF7Y.bPrxA*(xhH[AW3@@xYoBo=-@wrI6yF!a%&gHfgr;v2b8Da)bl^fz[]kf]rR!bFpB[Jz&eHmdUSoh0^?X(WDFbgvXwVHT+9R#oX8x23;xiB!Xe5[uy?jbPCx:U0EC,D=b;D7pM8wk3k3,@:A4UNaX72b^Hc9m.Fgn-1SL&7:U0KptGc$7v;qW/fqD2t05Fl^w%FrkC#Y%0(9S;1qvr~lK!Q$KwN4Icj3ZduwtxbJlf2@s1PKKPGI0xocBjrn,BJh/b?5L:2qnx+&jMmVP@Ham*ceH)XnoJaj.DV+&=htAa!_jTBZHl(!;mD6!_uy5:@Q72u3bZZ1gs:]Q(1@DckMUi;*R!?RPCAWB^eVV!Uz%,@y3L8YluVRS%;fIbi&LV7)g1KaY2uOR7q#ZkSQoFJTU+ug-vrj03j][tZ3FxMA9qC[T][$41^=oRfG,^vBsNY30PxEYHj=jen@gfLJAT=M#K8PBpr;D]ZdR2klDg2z#vLEs@Ot5k~4-?5C!lMw:=QF03j:vI/2tHQPI-YEx:=nI[G0jfrOnXlA[#_EPaPn(1ijC@tT:y1QOcT=jbf$bdmYW]+J9TE1,)T2uMjd1tFa.afFL!;NE?AF5x_a:aSD,#K[R+Z&/^WtqB&q[kR[0LycP**]5$p4R=r^s+;j%goiq#UxS?^w6lZ#QDF9Mp$QInMblvZLHcyXrrVFv8#)pkur~^+#Qf-IITRm0&Jds?c+?/ZoDi$8KyiqP*IVCsKyf23GQG[TK!D/)Zv[_d080c4CmL:%K@S6ZnkeasnC-a@LYI?Eeu4vrt=GMk.#n?^MUpUPW&;)//-:MLU0LtK2thT9gSH6]]f8l_N9pUr9Mq(6bGc#;Y7aNY4/C4bBso!pt/EAp^E)/55CrRBz(]atl:9jeM()nR5,b%/0ML,(#=Y40t03^!%ZPmlVv4~5;YdQz:HkX(1A!VlLwZ3%EJwhFou7F$1BV$t7,GnKXW:$194#f/zzGgg$bg)*(hXeWTpW%kX;PMGTT]RjttlC=IPqnS#ybQg[U(E@3dBJ$bSFXBv#:~U0gp%Q,:]t6-31X:B1RyPMM-(G!R@5MA-7PMX5(f,5v;Gw:e_uS1B.)SqT!1^NbmXKO~oga1P2hiy*1*G)zrK_Uilh^2=Vjf.8D?Z6PLPuu)HE%Y7!ibX&?%b&xzFTO^+)vvLGZmCS+6:WU?kcaiB[j[pW/FP,X/3j?W:wkm9G2Y;!6su5tB;9GNk90U?tPeltUBw1jaOpHl!/0z-Fv:h%1bHZ$.Ks%Uc6wuFZqe]heo4nBp*LS~X)8,fWAn,i1vaBkkG92D$Xg30(0+!e^6Jwb3uAUUY?xQZI^gGLU&mm]Qlh(K[/3QWQ+A]O3cXT0#Ty^9qsdXAmH/XuxR%8#vwJDMRO2Cn$UK;0w~kvvW3;WRIQp.3Wq/,:X8hYvJJ/[c(LJR^m_.M=Q%2=XM4e;ys*YQ^w9l9*gn9Fbk9qp!FSLh-~zPRhA_AUI4?#.1?1RR19w2u%^ZNDI!-m-;t7PQZ(lj_%;s.PaRZ9H=bbnVN@h8XC.3fvJetfEySn8EAp2nVygv8XYJBfvK2;02,X:A^eS6oll:7)@#L=8T!?&A-SZ6-OBH.Ea3lFSUsC.KyH2%nG@&66G,oA?&l,b4cpH(%y&Qz0sR2r1Cu4O06I7k5CgL=c^bce+:ryrJpep2J5vMG?I1SXKsAs9f)X51p4E/T-;B*usbY6[fMf@J2nSj~d~qWpfCS!vn[nXg0r7^*A0El5f%(*+mY5!xnF$VTYk?.3fBII1JkcYg2l4~sI7o98MXwvy/ALUpR:pp&[iLJJohbp~0pWli9vm*]x^qJW9+;60f$?rO+JHuz9~y!A83CDqnTUuP7=A0dzzGfj$bg)*(hXeWTpW%k2lN9Y$ixiHzy!;zl/MK%&.zh(4NL$[i~tz;1cwX@)#::.Y,izfRM6$B7y,Gtfq8%t-D8XBA(#ZIn1PvyfuV:ZsenwGz._WaPox%4f//MBN3rS)vj8+b5H&CgHZcRUFacvA5F9W!p3:v/t)Fdgk%KoY2IhJ!1^c3~f.uG]$ZH@&dhowtDI5]]ump!SU]5cs9r-BDs(Bdhh#Y~=3IW,Ofsh#/pc$9^8At]J2=XgYw#kZKdgmWl0m+jWkR0Q.(IEsp(h3k9J@ITo[?lkVX36yI!b5,rEqLCsH1k:#wlnoNH!vUCP!b%@JgF4d:7b^A;GgI.ogg%4%1i.S=26lzUPp:9hcXBbSrRb:nkr1MCJ%1u2=VB(kRgG!#Oil6+Ea4p0DAwX#sCy(0[hDJ1B;g-qT!1^NbmXKO~ogaga-723WoH8XjqSdeLFt#2=YJc6$R]wm#hhy60]jC!2.JWVv4~5;YdQz:HkX(U^^^NU/-:]Mq/P%AR2B4WN,#%VnF7gMy3E_G(tmwUGa)]1wV[p@;ymx3Cuvy48YLD1P25Pcqyau0$3nZIMZ~9nSmjpkEwu(5t!?q0m7t+1yy;i,Qoi#C24p900"⟩
attribute [irreducible] windowsPayload
def windows : Array (Int × Int × Int × Int × Int × Int × Int) :=
  let xs := windowsPayload.decode.getD #[]
  let n := (xs.getD 0 0).toNat
  Array.ofFn fun i : Fin n =>
    (xs.getD (1 + i.val) 0, xs.getD (1 + n + i.val) 0, xs.getD (1 + 2 * n + i.val) 0,
     xs.getD (1 + 3 * n + i.val) 0, xs.getD (1 + 4 * n + i.val) 0, xs.getD (1 + 5 * n + i.val) 0,
     xs.getD (1 + 6 * n + i.val) 0)
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths
open Geometry.Basic (cross dot)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22 Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped Classical BigOperators
noncomputable section
variable {g : Central.Classification.SeventeenCentral.Annular.ShellSlot → Nat} {r : ℝ}
abbrev Phase := DiskCovering.N29.Lower.Exact.CirclePhaseSupport.Phase
abbrev Phase.intercept (p : Phase) := DiskCovering.N29.Lower.Exact.CirclePhaseSupport.Phase.intercept p
abbrev supported := DiskCovering.N29.Lower.Exact.CirclePhaseSupport.supported

def phaseAt (k : Nat) : Phase:=
  let (a,b,c,s,ex,ey,w):=windows.getD k (0,0,0,0,0,0,0)
  ⟨(a:ℚ)/10^9,(b:ℚ)/10^9,(c:ℚ)/10^12,(s:ℚ)/10^12,(ex:ℚ)/10^32,(ey:ℚ)/10^32,(w:ℚ)/10^32⟩

theorem support (p : Phase) (ok : supported p=true) {v : ℝ} (a : (p.lo:ℝ)≤v) (b : v≤(p.hi:ℝ)) :
    -(p.cosine:ℝ)*Real.cos (2*Real.pi*v)-(p.sine:ℝ)*Real.sin (2*Real.pi*v)≤(p.intercept:ℝ) :=
  DiskCovering.N29.Lower.Exact.CirclePhaseSupport.support p ok a b

def fits (m : T) (i j : Slot) (p : Phase) :=p.lo≤lower m i j ∧ upper m i j≤p.hi
instance (m : T) (i j : Slot) (p : Phase):Decidable (fits m i j p):=by unfold fits;infer_instance

theorem frame (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (i j : Slot) :
    (dot (P.points i.val) (P.points j.val),cross (P.points i.val) (P.points j.val))=boundaryPoint (P.turn j.val-P.turn i.val):=by
  have pt (t : Slot) : P.points t.val=boundaryPoint (P.turn t.val):=by simpa only [Nat.mod_eq_of_lt t.isLt] using P.lift.point t.val
  simp only [pt];ext <;> dsimp [cross,dot,boundaryPoint] <;>
    rw [show 2*Real.pi*(P.turn j.val-P.turn i.val)=2*Real.pi*P.turn j.val-2*Real.pi*P.turn i.val by ring] <;>
    simp only [Real.cos_sub,Real.sin_sub] <;> ring

theorem actual (P : DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (cap : r≤(Root.cap:ℝ)) (fuel : Nat) (i j : Slot) (p : Phase)
    (ok : supported p=true) (nested : fits (pass (short g) fuel) i j p) :
    -(p.cosine:ℝ)*dot (P.points i.val) (P.points j.val)-(p.sine:ℝ)*cross (P.points i.val) (P.points j.val)≤(p.intercept:ℝ):=by
  have w:=window P cap fuel i j
  have lo : (p.lo:ℝ) ≤ (lower (pass (short g) fuel) i j:ℝ) := (Rat.cast_le (K:=ℝ)).mpr nested.1
  have hi : (upper (pass (short g) fuel) i j:ℝ) ≤ (p.hi:ℝ) := (Rat.cast_le (K:=ℝ)).mpr nested.2
  have h := support p ok (lo.trans w.1) (w.2.trans hi)
  have id:=frame P i j
  change -(p.cosine:ℝ)*(dot (P.points i.val) (P.points j.val),cross (P.points i.val) (P.points j.val)).1-
    (p.sine:ℝ)*(dot (P.points i.val) (P.points j.val),cross (P.points i.val) (P.points j.val)).2≤_
  rw [id];exact h
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths
