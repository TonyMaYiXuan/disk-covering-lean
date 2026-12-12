module

public import DiskCovering.Exact.Interval.IntervalCheckRow
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Part00
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Bounds.Part01

@[expose] public section

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb0 sb1 sb10 sb11 sb12 sb13 sb14 sb15 sb16 sb17 sb18 sb19 sb2 sb20 sb21 sb22 sb3 sb4 sb5 sb6 sb7 sb8 sb9)

namespace SC000

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .subset sb0 sb0,
  .subset sb1 sb1,
  .subset sb2 sb2,
  .subset sb3 sb3,
  .subset sb4 sb4,
  .subset sb5 sb5,
  .subset sb6 sb6,
  .subset sb7 sb7,
  .mul sb0 sb0 sb8,
  .add sb8 sb0 sb9,
  .subset sb10 sb10,
  .add sb9 sb10 sb11,
  .subset sb12 sb12,
  .mul sb12 sb1 sb13,
  .mul sb13 sb1 sb14,
  .add sb10 sb14 sb15,
  .subset sb16 sb16,
  .add sb0 sb16 sb17,
  .mul sb0 sb17 sb18,
  .inv sb11 sb19,
  .mul sb18 sb19 sb20,
  .mul sb17 sb19 sb21,
  .neg sb20 sb22]

end SC000

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb1 sb10 sb12 sb14 sb15 sb16 sb20 sb22 sb23 sb24 sb25 sb26 sb27 sb28 sb29 sb3 sb30 sb31 sb32 sb33 sb34 sb35 sb36 sb37 sb38 sb39 sb40 sb41 sb42 sb43 sb44 sb45 sb46)

namespace SC001

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add sb10 sb22 sb23,
  .inv sb16 sb24,
  .mul sb23 sb24 sb25,
  .neg sb14 sb26,
  .add sb10 sb26 sb27,
  .inv sb15 sb28,
  .mul sb27 sb28 sb29,
  .add sb25 sb29 sb30,
  .neg sb10 sb31,
  .add sb20 sb31 sb32,
  .mul sb32 sb24 sb33,
  .mul sb16 sb1 sb34,
  .mul sb34 sb28 sb35,
  .add sb33 sb35 sb36,
  .neg sb30 sb37,
  .add sb22 sb37 sb38,
  .mul sb12 sb36 sb39,
  .add sb38 sb39 sb40,
  .mul sb12 sb3 sb41,
  .mul sb41 sb3 sb42,
  .neg sb42 sb43,
  .add sb10 sb43 sb44,
  .add sb10 sb42 sb45,
  .inv sb45 sb46]

end SC001

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb10 sb12 sb16 sb2 sb21 sb3 sb4 sb44 sb46 sb47 sb48 sb49 sb50 sb51 sb52 sb53 sb54 sb55 sb56 sb57 sb58 sb59 sb60 sb61 sb62 sb63 sb64 sb65 sb66 sb67 sb68 sb69)

namespace SC002

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .mul sb44 sb46 sb47,
  .mul sb16 sb3 sb48,
  .mul sb48 sb46 sb49,
  .mul sb12 sb2 sb50,
  .mul sb50 sb2 sb51,
  .neg sb51 sb52,
  .add sb10 sb52 sb53,
  .add sb10 sb51 sb54,
  .inv sb54 sb55,
  .mul sb53 sb55 sb56,
  .mul sb16 sb2 sb57,
  .mul sb57 sb55 sb58,
  .add sb21 sb56 sb59,
  .mul sb4 sb47 sb60,
  .add sb10 sb60 sb61,
  .mul sb4 sb49 sb62,
  .mul sb61 sb61 sb63,
  .mul sb12 sb62 sb64,
  .mul sb64 sb62 sb65,
  .add sb63 sb65 sb66,
  .mul sb16 sb61 sb67,
  .mul sb67 sb61 sb68,
  .inv sb66 sb69]

end SC002

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb12 sb16 sb20 sb21 sb30 sb31 sb36 sb4 sb40 sb58 sb59 sb62 sb67 sb68 sb69 sb70 sb71 sb72 sb73 sb74 sb75 sb76 sb77 sb78 sb79 sb80 sb81 sb82 sb83 sb84 sb85 sb86 sb87 sb88 sb89 sb90 sb91 sb92 sb93)

namespace SC003

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .mul sb68 sb69 sb70,
  .add sb70 sb31 sb71,
  .mul sb67 sb62 sb72,
  .mul sb72 sb69 sb73,
  .neg sb59 sb74,
  .add sb30 sb74 sb75,
  .mul sb4 sb75 sb76,
  .add sb71 sb76 sb77,
  .neg sb73 sb78,
  .neg sb36 sb79,
  .add sb58 sb79 sb80,
  .mul sb4 sb80 sb81,
  .add sb78 sb81 sb82,
  .mul sb4 sb40 sb83,
  .mul sb4 sb20 sb84,
  .mul sb4 sb30 sb85,
  .mul sb4 sb36 sb86,
  .mul sb4 sb21 sb87,
  .mul sb77 sb71 sb88,
  .mul sb12 sb82 sb89,
  .mul sb89 sb78 sb90,
  .add sb88 sb90 sb91,
  .mul sb16 sb91 sb92,
  .mul sb77 sb77 sb93]

end SC003

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb100 sb101 sb102 sb103 sb104 sb105 sb106 sb107 sb108 sb109 sb110 sb111 sb112 sb113 sb114 sb115 sb16 sb4 sb58 sb59 sb61 sb62 sb71 sb73 sb77 sb78 sb82 sb83 sb84 sb85 sb86 sb87 sb89 sb92 sb93 sb94 sb95 sb96 sb97 sb98 sb99)

namespace SC004

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .mul sb89 sb82 sb94,
  .add sb93 sb94 sb95,
  .inv sb95 sb96,
  .mul sb92 sb96 sb97,
  .mul sb97 sb77 sb98,
  .neg sb71 sb99,
  .add sb98 sb99 sb100,
  .mul sb97 sb82 sb101,
  .neg sb78 sb73,
  .add sb101 sb73 sb102,
  .mul sb16 sb4 sb103,
  .add sb61 sb85 sb104,
  .mul sb4 sb59 sb105,
  .neg sb105 sb106,
  .add sb104 sb106 sb107,
  .add sb62 sb86 sb108,
  .mul sb4 sb58 sb109,
  .neg sb109 sb110,
  .add sb108 sb110 sb111,
  .add sb83 sb4 sb112,
  .neg sb4 sb113,
  .add sb87 sb113 sb114,
  .neg sb84 sb115]

end SC004

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb10 sb115 sb116 sb117 sb118 sb119 sb12 sb120 sb121 sb122 sb123 sb16 sb3 sb4 sb41 sb46 sb48 sb49)

namespace SC005

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add sb4 sb115 sb116,
  .subset sb117 sb117,
  .mul sb117 sb3 sb117,
  .mul sb12 sb117 sb117,
  .add sb117 sb117 sb117,
  .mul sb41 sb117 sb117,
  .neg sb117 sb117,
  .mul sb117 sb46 sb117,
  .mul sb4 sb117 sb117,
  .mul sb12 sb10 sb12,
  .add sb117 sb12 sb12,
  .mul sb41 sb10 sb41,
  .add sb41 sb41 sb118,
  .add sb117 sb118 sb118,
  .mul sb118 sb46 sb119,
  .mul sb119 sb46 sb120,
  .neg sb120 sb121,
  .mul sb117 sb49 sb117,
  .mul sb16 sb117 sb117,
  .mul sb48 sb117 sb117,
  .mul sb16 sb10 sb16,
  .add sb117 sb16 sb16,
  .mul sb16 sb46 sb122,
  .mul sb48 sb121 sb123]

end SC005

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb0 sb10 sb117 sb122 sb123 sb124 sb125 sb126 sb127 sb128 sb129 sb130 sb131 sb132 sb133 sb134 sb135 sb136 sb137 sb17 sb18 sb19 sb24 sb4 sb49)

namespace SC006

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add sb122 sb123 sb124,
  .mul sb4 sb124 sb125,
  .add sb117 sb125 sb125,
  .mul sb10 sb49 sb49,
  .add sb49 sb117 sb49,
  .mul sb10 sb17 sb17,
  .add sb10 sb117 sb10,
  .mul sb0 sb10 sb126,
  .add sb17 sb126 sb127,
  .mul sb127 sb19 sb128,
  .mul sb10 sb0 sb126,
  .add sb126 sb126 sb129,
  .add sb129 sb10 sb130,
  .add sb130 sb117 sb130,
  .mul sb130 sb19 sb131,
  .mul sb131 sb19 sb132,
  .neg sb132 sb133,
  .mul sb18 sb133 sb134,
  .add sb128 sb134 sb135,
  .neg sb135 sb136,
  .add sb117 sb136 sb136,
  .mul sb136 sb24 sb137,
  .mul sb117 sb24 sb117]

end SC006

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb0 sb1 sb10 sb117 sb13 sb137 sb138 sb139 sb140 sb141 sb142 sb143 sb144 sb17 sb18 sb19 sb2 sb23 sb27 sb28 sb50 sb55)

namespace SC007

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .mul sb23 sb117 sb117,
  .add sb137 sb117 sb137,
  .mul sb117 sb1 sb117,
  .mul sb13 sb117 sb117,
  .mul sb117 sb28 sb117,
  .mul sb27 sb117 sb117,
  .mul sb117 sb2 sb117,
  .mul sb50 sb117 sb117,
  .mul sb117 sb55 sb117,
  .mul sb117 sb17 sb117,
  .mul sb0 sb117 sb117,
  .mul sb117 sb19 sb117,
  .mul sb117 sb0 sb117,
  .mul sb18 sb117 sb117,
  .mul sb13 sb10 sb13,
  .add sb13 sb13 sb138,
  .neg sb138 sb139,
  .add sb117 sb139 sb139,
  .mul sb139 sb28 sb140,
  .add sb117 sb138 sb138,
  .mul sb138 sb28 sb141,
  .mul sb141 sb28 sb142,
  .neg sb142 sb143,
  .mul sb27 sb143 sb144]

end SC007

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb10 sb117 sb135 sb137 sb140 sb144 sb145 sb146 sb147 sb148 sb149 sb150 sb151 sb152 sb153 sb154 sb155 sb156 sb16 sb20 sb4 sb50 sb55 sb57)

namespace SC008

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add sb140 sb144 sb145,
  .add sb117 sb145 sb145,
  .mul sb4 sb145 sb146,
  .add sb117 sb146 sb146,
  .mul sb50 sb10 sb50,
  .add sb50 sb50 sb147,
  .add sb117 sb147 sb147,
  .mul sb147 sb55 sb148,
  .mul sb148 sb55 sb149,
  .neg sb149 sb150,
  .mul sb57 sb117 sb117,
  .mul sb4 sb137 sb151,
  .add sb117 sb151 sb151,
  .mul sb16 sb55 sb152,
  .mul sb57 sb150 sb153,
  .add sb152 sb153 sb154,
  .mul sb4 sb154 sb155,
  .add sb117 sb155 sb155,
  .mul sb117 sb20 sb117,
  .mul sb4 sb135 sb156,
  .add sb117 sb156 sb156,
  .mul sb10 sb20 sb20,
  .add sb20 sb117 sb20]

end SC008

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb10 sb107 sb111 sb117 sb157 sb158 sb159 sb160 sb161 sb162 sb163 sb164 sb30 sb31 sb58 sb61 sb62)

namespace SC009

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .mul sb117 sb30 sb117,
  .mul sb10 sb30 sb30,
  .add sb30 sb117 sb30,
  .mul sb117 sb58 sb117,
  .mul sb10 sb58 sb58,
  .add sb58 sb117 sb58,
  .mul sb10 sb107 sb107,
  .add sb117 sb107 sb107,
  .subset sb31 sb31,
  .mul sb31 sb61 sb157,
  .add sb107 sb157 sb158,
  .mul sb10 sb111 sb111,
  .add sb117 sb111 sb111,
  .mul sb31 sb62 sb159,
  .add sb111 sb159 sb160,
  .subset sb161 sb161,
  .mul sb161 sb158 sb162,
  .mul sb117 sb160 sb117,
  .add sb162 sb117 sb162,
  .mul sb117 sb158 sb117,
  .subset sb163 sb163,
  .mul sb163 sb160 sb164,
  .add sb117 sb164 sb164,
  .add sb164 sb117 sb164]

end SC009

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb103 sb107 sb111 sb117 sb158 sb16 sb160 sb161 sb163 sb165 sb166 sb167 sb168 sb169 sb170 sb171 sb172 sb173 sb174 sb175 sb176 sb31 sb85 sb86)

namespace SC010

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .mul sb16 sb158 sb165,
  .add sb165 sb117 sb165,
  .subset sb166 sb166,
  .mul sb166 sb160 sb167,
  .add sb117 sb167 sb167,
  .add sb167 sb117 sb167,
  .neg sb103 sb168,
  .add sb117 sb168 sb168,
  .mul sb31 sb85 sb169,
  .add sb107 sb169 sb170,
  .mul sb31 sb86 sb171,
  .add sb111 sb171 sb172,
  .mul sb117 sb170 sb117,
  .mul sb117 sb172 sb117,
  .mul sb161 sb170 sb173,
  .add sb173 sb117 sb173,
  .mul sb163 sb172 sb174,
  .add sb117 sb174 sb174,
  .add sb174 sb117 sb174,
  .mul sb16 sb170 sb175,
  .add sb175 sb117 sb175,
  .mul sb166 sb172 sb176,
  .add sb117 sb176 sb176]

end SC010

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb10 sb105 sb107 sb109 sb111 sb117 sb157 sb159 sb16 sb161 sb166 sb176 sb177 sb178 sb179 sb180 sb181 sb182 sb183 sb184 sb185 sb31 sb77 sb82)

namespace SC011

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add sb176 sb117 sb176,
  .mul sb31 sb77 sb177,
  .add sb107 sb177 sb178,
  .mul sb10 sb82 sb82,
  .add sb111 sb82 sb179,
  .mul sb117 sb178 sb117,
  .mul sb117 sb179 sb117,
  .mul sb161 sb178 sb180,
  .add sb180 sb117 sb180,
  .mul sb166 sb179 sb181,
  .add sb117 sb181 sb181,
  .add sb181 sb117 sb181,
  .mul sb16 sb178 sb182,
  .add sb182 sb117 sb182,
  .mul sb10 sb105 sb105,
  .add sb117 sb105 sb105,
  .add sb105 sb157 sb183,
  .mul sb10 sb109 sb109,
  .add sb117 sb109 sb109,
  .add sb109 sb159 sb184,
  .mul sb161 sb183 sb185,
  .mul sb117 sb184 sb117,
  .add sb185 sb117 sb185,
  .mul sb117 sb183 sb117]

end SC011

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb105 sb109 sb117 sb16 sb161 sb163 sb166 sb169 sb171 sb183 sb184 sb186 sb187 sb188 sb189 sb190 sb191 sb192 sb193 sb194 sb195 sb31 sb87)

namespace SC012

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .mul sb163 sb184 sb186,
  .add sb117 sb186 sb186,
  .add sb186 sb117 sb186,
  .mul sb16 sb183 sb187,
  .add sb187 sb117 sb187,
  .mul sb166 sb184 sb188,
  .add sb117 sb188 sb188,
  .add sb188 sb117 sb188,
  .add sb105 sb169 sb189,
  .add sb109 sb171 sb190,
  .mul sb117 sb189 sb117,
  .mul sb117 sb190 sb117,
  .mul sb161 sb189 sb191,
  .add sb191 sb117 sb191,
  .mul sb163 sb190 sb192,
  .add sb117 sb192 sb192,
  .add sb192 sb117 sb192,
  .mul sb16 sb189 sb193,
  .add sb193 sb117 sb193,
  .mul sb166 sb190 sb194,
  .add sb117 sb194 sb194,
  .add sb194 sb117 sb194,
  .mul sb31 sb87 sb195]

end SC012

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb10 sb105 sb109 sb112 sb117 sb12 sb16 sb161 sb166 sb195 sb196 sb197 sb198 sb199 sb200 sb201 sb202 sb203 sb204 sb205 sb206 sb207 sb208 sb24 sb31 sb83)

namespace SC013

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add sb105 sb195 sb196,
  .mul sb117 sb196 sb117,
  .mul sb117 sb109 sb117,
  .mul sb161 sb196 sb197,
  .add sb197 sb117 sb197,
  .mul sb16 sb196 sb198,
  .add sb198 sb117 sb198,
  .mul sb166 sb109 sb199,
  .add sb117 sb199 sb199,
  .add sb199 sb117 sb199,
  .subset sb200 sb200,
  .mul sb200 sb112 sb201,
  .add sb117 sb201 sb201,
  .subset sb24 sb24,
  .mul sb24 sb83 sb202,
  .add sb201 sb202 sb203,
  .mul sb117 sb203 sb117,
  .mul sb10 sb203 sb203,
  .mul sb12 sb203 sb204,
  .add sb203 sb204 sb205,
  .add sb205 sb117 sb205,
  .mul sb31 sb203 sb206,
  .subset sb207 sb207,
  .mul sb207 sb203 sb208]

end SC013

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb10 sb114 sb117 sb161 sb166 sb169 sb200 sb201 sb206 sb207 sb208 sb209 sb210 sb211 sb212 sb213 sb214 sb215 sb216 sb217 sb218 sb219 sb24 sb31 sb84 sb86)

namespace SC014

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add sb206 sb208 sb209,
  .add sb209 sb117 sb209,
  .add sb201 sb169 sb210,
  .mul sb10 sb86 sb86,
  .add sb201 sb86 sb211,
  .mul sb117 sb210 sb117,
  .mul sb117 sb211 sb117,
  .mul sb161 sb210 sb212,
  .add sb212 sb117 sb212,
  .mul sb166 sb211 sb213,
  .add sb117 sb213 sb213,
  .add sb213 sb117 sb213,
  .mul sb31 sb210 sb214,
  .mul sb207 sb211 sb215,
  .add sb214 sb215 sb216,
  .add sb216 sb117 sb216,
  .mul sb10 sb114 sb114,
  .add sb117 sb114 sb114,
  .mul sb24 sb84 sb217,
  .add sb114 sb217 sb218,
  .mul sb200 sb84 sb219,
  .add sb117 sb219 sb219,
  .mul sb117 sb218 sb117]

end SC014

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb10 sb114 sb116 sb117 sb16 sb161 sb195 sb200 sb207 sb217 sb218 sb219 sb220 sb221 sb222 sb223 sb224 sb225 sb226 sb227 sb228 sb229 sb230 sb24)

namespace SC015

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .mul sb117 sb219 sb117,
  .mul sb10 sb218 sb218,
  .mul sb207 sb219 sb220,
  .add sb218 sb220 sb221,
  .add sb221 sb117 sb221,
  .mul sb16 sb218 sb222,
  .add sb222 sb117 sb222,
  .add sb114 sb195 sb223,
  .mul sb117 sb223 sb117,
  .mul sb117 sb117 sb117,
  .mul sb161 sb223 sb224,
  .add sb224 sb117 sb224,
  .mul sb16 sb223 sb225,
  .add sb225 sb117 sb225,
  .mul sb24 sb116 sb226,
  .add sb117 sb226 sb226,
  .add sb226 sb217 sb227,
  .mul sb200 sb116 sb228,
  .add sb117 sb228 sb228,
  .add sb228 sb219 sb229,
  .mul sb117 sb227 sb117,
  .mul sb117 sb229 sb117,
  .mul sb10 sb227 sb227,
  .mul sb207 sb229 sb230]

end SC015

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb10 sb117 sb157 sb159 sb161 sb163 sb169 sb171 sb207 sb226 sb227 sb228 sb230 sb231 sb232 sb233 sb234 sb235 sb236 sb237 sb238 sb239 sb240)

namespace SC016

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add sb227 sb230 sb231,
  .add sb231 sb117 sb231,
  .add sb226 sb169 sb232,
  .add sb228 sb171 sb233,
  .mul sb117 sb232 sb117,
  .mul sb117 sb233 sb117,
  .mul sb161 sb232 sb234,
  .add sb234 sb117 sb234,
  .mul sb163 sb233 sb235,
  .add sb117 sb235 sb235,
  .add sb235 sb117 sb235,
  .mul sb10 sb232 sb232,
  .mul sb207 sb233 sb236,
  .add sb232 sb236 sb237,
  .add sb237 sb117 sb237,
  .add sb10 sb157 sb238,
  .add sb117 sb159 sb159,
  .mul sb161 sb238 sb239,
  .mul sb117 sb159 sb117,
  .add sb239 sb117 sb239,
  .mul sb117 sb238 sb117,
  .mul sb163 sb159 sb240,
  .add sb117 sb240 sb240]

end SC016

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb10 sb117 sb157 sb159 sb16 sb161 sb163 sb166 sb177 sb240 sb241 sb242 sb243 sb244 sb245 sb246 sb247 sb248 sb249 sb71 sb73 sb82)

namespace SC017

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add sb240 sb117 sb240,
  .mul sb10 sb71 sb71,
  .add sb117 sb71 sb71,
  .add sb71 sb157 sb241,
  .mul sb10 sb73 sb73,
  .add sb117 sb73 sb73,
  .add sb73 sb159 sb242,
  .mul sb161 sb241 sb243,
  .mul sb117 sb242 sb117,
  .add sb243 sb117 sb243,
  .mul sb117 sb241 sb117,
  .mul sb163 sb242 sb244,
  .add sb117 sb244 sb244,
  .add sb244 sb117 sb244,
  .mul sb16 sb241 sb245,
  .add sb245 sb117 sb245,
  .mul sb166 sb242 sb246,
  .add sb117 sb246 sb246,
  .add sb246 sb117 sb246,
  .add sb71 sb177 sb247,
  .add sb73 sb82 sb248,
  .mul sb117 sb247 sb117,
  .mul sb117 sb248 sb117,
  .mul sb161 sb247 sb249]

end SC017

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb10 sb100 sb102 sb117 sb16 sb161 sb163 sb166 sb177 sb247 sb248 sb249 sb250 sb251 sb252 sb253 sb254 sb255 sb256 sb257 sb258 sb31 sb82)

namespace SC018

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add sb249 sb117 sb249,
  .mul sb166 sb248 sb250,
  .add sb117 sb250 sb250,
  .add sb250 sb117 sb250,
  .mul sb16 sb247 sb251,
  .add sb251 sb117 sb251,
  .mul sb10 sb100 sb100,
  .add sb117 sb100 sb100,
  .add sb100 sb177 sb252,
  .mul sb10 sb102 sb102,
  .add sb117 sb102 sb102,
  .mul sb31 sb82 sb253,
  .add sb102 sb253 sb254,
  .mul sb117 sb252 sb117,
  .mul sb117 sb254 sb117,
  .mul sb161 sb252 sb255,
  .add sb255 sb117 sb255,
  .mul sb163 sb254 sb256,
  .add sb117 sb256 sb256,
  .add sb256 sb117 sb256,
  .mul sb16 sb252 sb257,
  .add sb257 sb117 sb257,
  .mul sb166 sb254 sb258]

end SC018

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb10 sb100 sb102 sb117 sb12 sb16 sb166 sb202 sb258 sb259 sb260 sb261 sb262 sb263 sb264 sb265 sb266 sb267 sb71 sb73)

namespace SC019

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add sb117 sb258 sb258,
  .add sb258 sb117 sb258,
  .add sb100 sb202 sb259,
  .add sb102 sb202 sb260,
  .mul sb117 sb259 sb117,
  .mul sb117 sb260 sb117,
  .mul sb10 sb259 sb259,
  .mul sb12 sb260 sb261,
  .add sb259 sb261 sb262,
  .add sb262 sb117 sb262,
  .mul sb16 sb259 sb263,
  .add sb263 sb117 sb263,
  .mul sb117 sb71 sb117,
  .mul sb117 sb73 sb117,
  .mul sb16 sb71 sb264,
  .add sb264 sb117 sb264,
  .mul sb166 sb73 sb265,
  .add sb117 sb265 sb265,
  .add sb265 sb117 sb265,
  .mul sb117 sb100 sb117,
  .mul sb117 sb102 sb117,
  .mul sb16 sb100 sb266,
  .add sb266 sb117 sb266,
  .mul sb166 sb102 sb267]

end SC019

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb10 sb117 sb180 sb181 sb182 sb197 sb198 sb205 sb209 sb213 sb216 sb222 sb224 sb267)

namespace SC020

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add sb117 sb267 sb267,
  .add sb267 sb117 sb267,
  .mul sb10 sb117 sb117,
  .mul sb10 sb180 sb180,
  .add sb117 sb180 sb180,
  .mul sb10 sb181 sb181,
  .mul sb10 sb182 sb182,
  .add sb117 sb182 sb182,
  .mul sb10 sb197 sb197,
  .add sb117 sb197 sb197,
  .mul sb10 sb198 sb198,
  .add sb117 sb198 sb198,
  .mul sb10 sb205 sb205,
  .add sb117 sb205 sb205,
  .mul sb10 sb209 sb209,
  .add sb117 sb209 sb209,
  .mul sb10 sb213 sb213,
  .mul sb10 sb216 sb216,
  .add sb117 sb216 sb216,
  .mul sb10 sb222 sb222,
  .add sb117 sb222 sb222,
  .mul sb10 sb224 sb224,
  .add sb117 sb224 sb224]

end SC020

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
open Bounds.Upper.StressChart.Circuit (sb10 sb117 sb174 sb176 sb185 sb225 sb231 sb235 sb237 sb239 sb243 sb245 sb246 sb264 sb265 sb266 sb267 sb31)

namespace SC021

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .mul sb10 sb225 sb225,
  .add sb117 sb225 sb225,
  .mul sb10 sb231 sb231,
  .add sb117 sb231 sb231,
  .mul sb10 sb235 sb235,
  .mul sb10 sb237 sb237,
  .add sb117 sb237 sb237,
  .mul sb10 sb239 sb239,
  .add sb117 sb239 sb239,
  .mul sb10 sb243 sb243,
  .add sb117 sb243 sb243,
  .mul sb10 sb245 sb245,
  .add sb117 sb245 sb245,
  .mul sb10 sb246 sb246,
  .mul sb10 sb264 sb264,
  .add sb117 sb264 sb264,
  .mul sb10 sb265 sb265,
  .mul sb10 sb266 sb266,
  .add sb117 sb266 sb266,
  .mul sb10 sb267 sb267,
  .mul sb10 sb185 sb185,
  .add sb117 sb185 sb185,
  .mul sb31 sb117 sb117,
  .mul sb31 sb174 sb176]

end SC021

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Rows.Upper.StressChart.Circuit
end
