module

public import DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Rows
meta import DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Rows
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Block007

def rows : List Receipt := [
  packet .paw 0 0 20 216 r"00C1&0^EdG1Ox-G01@Ys00000&dLw~2x=cO",
  packet .paw 0 0 20 228 r"00C1&0^EdG1Ox-G01@Ys00000JIW9M5VX$c",
  packet .paw 0 0 2 228 r"00C1&0^EdG1Ox-G01@Ys00000%,RqD5S8aW",
  packet .paw 0 0 2 216 r"00C1&0^EdG1Ox-G01@Ys00000IqDDq2uo&n",
  packet .paw 0 0 19 216 r"00C1&0^EdG1Ox-G01@Ys00000/5^m32t!kz",
  packet .paw 0 0 19 228 r"00C1&0^EdG1Ox-G01@Ys00000Io;nJ5QV09",
  packet .paw 0 0 1 228 r"00C1&0^EdG1Ox-G01@Ys00000;q.*c5QMKe",
  packet .paw 0 0 1 216 r"00C1&0^EdG1Ox-G01@Ys00000xzA7l2tr#k",
  packet .paw 0 0 18 216 r"00C1&0^EdG1Ox-G03sj+AOHXWY9l280dVUn",
  packet .paw 0 0 18 228 r"00C1&0^EdG1Ox-G03k30FaQ7m=*.=G0eEek",
  packet .paw 0 0 4 228 r"00C1&0^EdG1Ox-G03k30FaQ7mp;GBg6%mu2",
  packet .paw 0 0 4 216 r"00C1&0^EdG1Ox-G03sj+AOHXWP[G6P84--V",
  packet .paw 0 0 0 228 r"00C1&0^EdG1Ox-G03k30FaQ7mjGXNN0eEGo",
  packet .paw 0 0 11 228 r"00C1&0^EdG1Ox-G03k30FaQ7mp;GZo6P[p/",
  packet .paw 0 0 0 216 r"00C1&0^EdG1Ox-G03sj+AOHXW8kDsF0dUKa",
  packet .paw 0 0 11 216 r"00C1&0^EdG1Ox-G03sj+AOHXWP[Gsf5^*Me"]

theorem verified : rows.all correct=true := by native_decide
def provider : {rs : List Receipt // rs.all correct=true} := ⟨rows,verified⟩
attribute [irreducible] rows

end DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Block007
