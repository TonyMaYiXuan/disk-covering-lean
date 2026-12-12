module

public import DiskCovering.N30.Lower.Candidate.Angles.Check
public import DiskCovering.N30.Lower.Candidate.Angles.DataShards.Shard00
meta import DiskCovering.N30.Lower.Candidate.Angles.DataShards.Shard00
public import DiskCovering.N30.Lower.Candidate.Angles.DataShards.Shard01
meta import DiskCovering.N30.Lower.Candidate.Angles.DataShards.Shard01
public import DiskCovering.N30.Lower.Candidate.Angles.DataShards.Shard00
meta import DiskCovering.N30.Lower.Candidate.Angles.DataShards.Shard00
public import DiskCovering.N30.Lower.Candidate.Angles.DataShards.Shard01
meta import DiskCovering.N30.Lower.Candidate.Angles.DataShards.Shard01
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Angles
open DiskCovering.N30.Lower.Candidate.Angles.DataShards (responseCode0 responseCode1 responseCode2 responseCode3 responseCode4 responseCode5)

def responseCodes : Array Exact.Certificate.CompactStream.Payload := #[responseCode0, responseCode1, responseCode2, responseCode3, responseCode4, responseCode5]
def code (i : Fin 6) : Exact.Certificate.CompactStream.Payload := responseCodes.getD i.val ⟨0, r"00C1&3.v,KAQ%)70000e0000000"⟩
def referenceFaces : Array (Array Face) := #[#[(0, 1, 20), (1, 20, 21), (2, 21, 22), (4, 22, 23), (5, 6, 24), (5, 23, 24), (7, 24, 25), (8, 9, 25), (9, 25, 26), (10, 26, 27), (12, 27, 28), (13, 14, 29), (13, 28, 29), (15, 20, 29), (16, 17, 21), (16, 19, 28), (16, 20, 21), (16, 20, 29), (16, 28, 29), (17, 18, 23), (18, 19, 26), (18, 23, 24), (18, 24, 25), (18, 25, 26)],
  #[(0, 1, 20), (1, 20, 21), (2, 21, 22), (4, 22, 23), (5, 6, 24), (5, 23, 24), (7, 24, 25), (8, 9, 25), (9, 25, 26), (10, 26, 27), (12, 27, 28), (13, 14, 29), (13, 28, 29), (15, 20, 29), (16, 17, 20), (16, 19, 29), (16, 20, 29), (17, 18, 23), (17, 20, 21), (18, 19, 26), (18, 23, 24), (18, 24, 25), (18, 25, 26), (19, 28, 29)],
  #[(0, 1, 20), (1, 20, 21), (2, 21, 22), (4, 22, 23), (5, 6, 24), (5, 23, 24), (7, 24, 25), (8, 9, 25), (9, 25, 26), (10, 26, 27), (12, 27, 28), (13, 14, 29), (13, 28, 29), (15, 20, 29), (16, 17, 20), (16, 19, 29), (16, 20, 29), (17, 18, 24), (17, 20, 21), (17, 23, 24), (18, 19, 25), (18, 24, 25), (19, 25, 26), (19, 28, 29)],
  #[(0, 1, 20), (1, 20, 21), (2, 21, 22), (4, 22, 23), (5, 6, 24), (5, 23, 24), (7, 24, 25), (8, 9, 25), (9, 25, 26), (10, 26, 27), (12, 27, 28), (13, 14, 29), (13, 28, 29), (15, 20, 29), (16, 17, 20), (16, 19, 29), (16, 20, 29), (17, 18, 24), (17, 20, 21), (17, 23, 24), (18, 19, 26), (18, 24, 25), (18, 25, 26), (19, 28, 29)],
  #[(0, 1, 20), (1, 20, 21), (2, 21, 22), (4, 22, 23), (5, 6, 24), (5, 23, 24), (7, 24, 25), (8, 9, 25), (9, 25, 26), (10, 26, 27), (12, 27, 28), (13, 14, 29), (13, 28, 29), (15, 20, 29), (16, 17, 20), (16, 19, 28), (16, 20, 29), (16, 28, 29), (17, 18, 23), (17, 20, 21), (18, 19, 26), (18, 23, 24), (18, 24, 25), (18, 25, 26)],
  #[(0, 1, 20), (1, 20, 21), (2, 21, 22), (4, 22, 23), (5, 6, 24), (5, 23, 24), (7, 24, 25), (8, 9, 25), (9, 25, 26), (10, 26, 27), (12, 27, 28), (13, 14, 29), (13, 28, 29), (15, 20, 29), (16, 17, 20), (16, 19, 28), (16, 20, 29), (16, 28, 29), (17, 18, 24), (17, 20, 21), (17, 23, 24), (18, 19, 26), (18, 24, 25), (18, 25, 26)],
  #[(0, 1, 20), (1, 20, 21), (2, 21, 22), (4, 22, 23), (5, 6, 24), (5, 23, 24), (7, 24, 25), (8, 9, 25), (9, 25, 26), (10, 26, 27), (12, 27, 28), (13, 14, 29), (13, 28, 29), (15, 20, 29), (16, 17, 20), (16, 19, 28), (16, 20, 29), (16, 28, 29), (17, 18, 23), (17, 20, 21), (18, 19, 25), (18, 23, 24), (18, 24, 25), (19, 25, 26)]]
def permutations : Array (Array Nat) := #[#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29],
 #[6, 5, 4, 3, 2, 1, 0, 15, 14, 13, 12, 11, 10, 9, 8, 7, 18, 17, 16, 19, 24, 23, 22, 21, 20, 29, 28, 27, 26, 25],
 #[14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 15, 16, 19, 18, 17, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20],
 #[8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7, 18, 19, 16, 17, 25, 26, 27, 28, 29, 20, 21, 22, 23, 24]]
def maskChoice : Array (Nat × Nat) := #[(0, 0), (4, 0), (4, 2), (1, 0), (4, 1), (5, 0), (6, 1), (3, 0), (4, 3), (6, 0), (5, 2), (3, 2), (1, 1), (3, 1), (3, 3), (2, 0)]
def positiveSwitches : Array Nat := #[3, 4, 5, 7]

end DiskCovering.N30.Lower.Candidate.Angles
