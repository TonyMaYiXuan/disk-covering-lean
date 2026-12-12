module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleCore
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleGateBlocks.Block000
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleGateBlocks.Block001
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleGateBlocks.Block002
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleGateBlocks.Block003
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleGateBlocks.Block004
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleGateBlocks.Block005
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleGateBlocks.Block006
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleGateBlocks.Block007
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleGateBlocks.Block008
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleGateBlocks.Block009
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleGateBlocks.Block010
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleGateBlocks.Block011
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleGateBlocks.Block012
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleGateBlocks.Block013
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleGateBlocks.Block014
public import DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleGateBlocks.Block015

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Role
open DiskCovering.N29.Lower.B17.K10.Single.OrbitFansRoleGateBlocks
def fees (j:Bool) (r:Fin 4) (a b:Fin 64):ℤ:=
  if a.val<4 then entry Block000.rows (a.val-0) j b r else
  if a.val<8 then entry Block001.rows (a.val-4) j b r else
  if a.val<12 then entry Block002.rows (a.val-8) j b r else
  if a.val<16 then entry Block003.rows (a.val-12) j b r else
  if a.val<20 then entry Block004.rows (a.val-16) j b r else
  if a.val<24 then entry Block005.rows (a.val-20) j b r else
  if a.val<28 then entry Block006.rows (a.val-24) j b r else
  if a.val<32 then entry Block007.rows (a.val-28) j b r else
  if a.val<36 then entry Block008.rows (a.val-32) j b r else
  if a.val<40 then entry Block009.rows (a.val-36) j b r else
  if a.val<44 then entry Block010.rows (a.val-40) j b r else
  if a.val<48 then entry Block011.rows (a.val-44) j b r else
  if a.val<52 then entry Block012.rows (a.val-48) j b r else
  if a.val<56 then entry Block013.rows (a.val-52) j b r else
  if a.val<60 then entry Block014.rows (a.val-56) j b r else
  entry Block015.rows (a.val-60) j b r
theorem on_rows (j:Bool) (a b:Fin 128) : rowOK j a b (fun r=>fees j r (parent a) (parent b))=true:=by
  have top := (parent a).isLt
  by_cases h4 : (parent a).val<4
  · have bound : 0≤(parent a).val ∧ (parent a).val<4 := by omega
    simp only [fees,ite_eq_left h4]
    exact sound_rows 0 4 Block000.rows Block000.certified j a b bound
  by_cases h8 : (parent a).val<8
  · have bound : 4≤(parent a).val ∧ (parent a).val<8 := by omega
    simp only [fees,ite_eq_right h4,ite_eq_left h8]
    exact sound_rows 4 4 Block001.rows Block001.certified j a b bound
  by_cases h12 : (parent a).val<12
  · have bound : 8≤(parent a).val ∧ (parent a).val<12 := by omega
    simp only [fees,ite_eq_right h4,ite_eq_right h8,ite_eq_left h12]
    exact sound_rows 8 4 Block002.rows Block002.certified j a b bound
  by_cases h16 : (parent a).val<16
  · have bound : 12≤(parent a).val ∧ (parent a).val<16 := by omega
    simp only [fees,ite_eq_right h4,ite_eq_right h8,ite_eq_right h12,ite_eq_left h16]
    exact sound_rows 12 4 Block003.rows Block003.certified j a b bound
  by_cases h20 : (parent a).val<20
  · have bound : 16≤(parent a).val ∧ (parent a).val<20 := by omega
    simp only [fees,ite_eq_right h4,ite_eq_right h8,ite_eq_right h12,ite_eq_right h16,ite_eq_left h20]
    exact sound_rows 16 4 Block004.rows Block004.certified j a b bound
  by_cases h24 : (parent a).val<24
  · have bound : 20≤(parent a).val ∧ (parent a).val<24 := by omega
    simp only [fees,ite_eq_right h4,ite_eq_right h8,ite_eq_right h12,ite_eq_right h16,ite_eq_right h20,ite_eq_left h24]
    exact sound_rows 20 4 Block005.rows Block005.certified j a b bound
  by_cases h28 : (parent a).val<28
  · have bound : 24≤(parent a).val ∧ (parent a).val<28 := by omega
    simp only [fees,ite_eq_right h4,ite_eq_right h8,ite_eq_right h12,ite_eq_right h16,ite_eq_right h20,ite_eq_right h24,ite_eq_left h28]
    exact sound_rows 24 4 Block006.rows Block006.certified j a b bound
  by_cases h32 : (parent a).val<32
  · have bound : 28≤(parent a).val ∧ (parent a).val<32 := by omega
    simp only [fees,ite_eq_right h4,ite_eq_right h8,ite_eq_right h12,ite_eq_right h16,ite_eq_right h20,ite_eq_right h24,ite_eq_right h28,ite_eq_left h32]
    exact sound_rows 28 4 Block007.rows Block007.certified j a b bound
  by_cases h36 : (parent a).val<36
  · have bound : 32≤(parent a).val ∧ (parent a).val<36 := by omega
    simp only [fees,ite_eq_right h4,ite_eq_right h8,ite_eq_right h12,ite_eq_right h16,ite_eq_right h20,ite_eq_right h24,ite_eq_right h28,ite_eq_right h32,ite_eq_left h36]
    exact sound_rows 32 4 Block008.rows Block008.certified j a b bound
  by_cases h40 : (parent a).val<40
  · have bound : 36≤(parent a).val ∧ (parent a).val<40 := by omega
    simp only [fees,ite_eq_right h4,ite_eq_right h8,ite_eq_right h12,ite_eq_right h16,ite_eq_right h20,ite_eq_right h24,ite_eq_right h28,ite_eq_right h32,ite_eq_right h36,ite_eq_left h40]
    exact sound_rows 36 4 Block009.rows Block009.certified j a b bound
  by_cases h44 : (parent a).val<44
  · have bound : 40≤(parent a).val ∧ (parent a).val<44 := by omega
    simp only [fees,ite_eq_right h4,ite_eq_right h8,ite_eq_right h12,ite_eq_right h16,ite_eq_right h20,ite_eq_right h24,ite_eq_right h28,ite_eq_right h32,ite_eq_right h36,ite_eq_right h40,ite_eq_left h44]
    exact sound_rows 40 4 Block010.rows Block010.certified j a b bound
  by_cases h48 : (parent a).val<48
  · have bound : 44≤(parent a).val ∧ (parent a).val<48 := by omega
    simp only [fees,ite_eq_right h4,ite_eq_right h8,ite_eq_right h12,ite_eq_right h16,ite_eq_right h20,ite_eq_right h24,ite_eq_right h28,ite_eq_right h32,ite_eq_right h36,ite_eq_right h40,ite_eq_right h44,ite_eq_left h48]
    exact sound_rows 44 4 Block011.rows Block011.certified j a b bound
  by_cases h52 : (parent a).val<52
  · have bound : 48≤(parent a).val ∧ (parent a).val<52 := by omega
    simp only [fees,ite_eq_right h4,ite_eq_right h8,ite_eq_right h12,ite_eq_right h16,ite_eq_right h20,ite_eq_right h24,ite_eq_right h28,ite_eq_right h32,ite_eq_right h36,ite_eq_right h40,ite_eq_right h44,ite_eq_right h48,ite_eq_left h52]
    exact sound_rows 48 4 Block012.rows Block012.certified j a b bound
  by_cases h56 : (parent a).val<56
  · have bound : 52≤(parent a).val ∧ (parent a).val<56 := by omega
    simp only [fees,ite_eq_right h4,ite_eq_right h8,ite_eq_right h12,ite_eq_right h16,ite_eq_right h20,ite_eq_right h24,ite_eq_right h28,ite_eq_right h32,ite_eq_right h36,ite_eq_right h40,ite_eq_right h44,ite_eq_right h48,ite_eq_right h52,ite_eq_left h56]
    exact sound_rows 52 4 Block013.rows Block013.certified j a b bound
  by_cases h60 : (parent a).val<60
  · have bound : 56≤(parent a).val ∧ (parent a).val<60 := by omega
    simp only [fees,ite_eq_right h4,ite_eq_right h8,ite_eq_right h12,ite_eq_right h16,ite_eq_right h20,ite_eq_right h24,ite_eq_right h28,ite_eq_right h32,ite_eq_right h36,ite_eq_right h40,ite_eq_right h44,ite_eq_right h48,ite_eq_right h52,ite_eq_right h56,ite_eq_left h60]
    exact sound_rows 56 4 Block014.rows Block014.certified j a b bound
  have bound : 60≤(parent a).val ∧ (parent a).val<64 := by omega
  simp only [fees,ite_eq_right h4,ite_eq_right h8,ite_eq_right h12,ite_eq_right h16,ite_eq_right h20,ite_eq_right h24,ite_eq_right h28,ite_eq_right h32,ite_eq_right h36,ite_eq_right h40,ite_eq_right h44,ite_eq_right h48,ite_eq_right h52,ite_eq_right h56,ite_eq_right h60]
  exact sound_rows 60 4 Block015.rows Block015.certified j a b bound
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleOrbitFans.Role
