module

public import DiskCovering.N27.Upper.Ranges.Part01
meta import DiskCovering.N27.Upper.Ranges.Part01
public import DiskCovering.N27.Upper.RangeData.Part01
meta import DiskCovering.N27.Upper.RangeData.Part01

@[expose] public section

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b1111 b1113 b1121 b1122 b1131 b1133 b1141 b1142 b1151 b1153 b1213 b1223 b1224 b124 b1304 b1306 b141 b1417 b1419 b1556 b1557 b156 b160 b1658 b166 b169 b172 b1735 b1741 b1747 b175 b1805 b1806 b1815 b1821 b1822 b185 b1866 b1880 b1882 b1896 b1901 b1991 b1992 b1997 b1998 b1999 b201 b2011 b2012 b2048 b2049 b2050 b2051 b2052 b2053 b2054 b2055 b2056 b2057 b2058 b2059 b2060 b2061 b2062 b2063 b2064 b2065 b2066 b2067 b2068 b2069 b207 b2070 b2071 b2072 b2073 b2074 b2075 b2076 b2077 b2078 b2079 b2080 b2081 b2082 b2083 b2084 b2085 b2086 b2087 b2088 b2089 b2090 b2091 b2092 b2093 b2094 b2095 b2096 b2097 b2098 b2099 b2100 b2101 b2102 b2103 b2104 b2105 b2106 b2107 b2108 b2109 b2110 b2111 b2112 b2113 b2114 b2115 b2116 b2117 b2118 b2119 b2120 b2121 b2122 b2123 b2124 b2125 b2126 b2127 b2128 b2129 b2130 b2131 b2132 b2133 b2134 b2135 b2136 b2137 b2138 b2139 b2140 b2141 b2142 b2143 b2144 b2145 b2146 b2147 b2148 b2149 b2150 b2151 b2152 b2153 b2154 b2155 b2156 b2157 b2158 b2159 b2160 b2161 b2162 b2163 b2164 b2165 b2166 b2167 b2168 b2169 b2170 b2171 b2172 b2173 b2174 b2175 b250 b290 b292 b804 b806 b878 b880 b916 b917)
open DiskCovering.N27.Upper.Circuit (u2048 u2049 u2050 u2051 u2052 u2053 u2054 u2055 u2056 u2057 u2058 u2059 u2060 u2061 u2062 u2063 u2064 u2065 u2066 u2067 u2068 u2069 u2070 u2071 u2072 u2073 u2074 u2075 u2076 u2077 u2078 u2079 u2080 u2081 u2082 u2083 u2084 u2085 u2086 u2087 u2088 u2089 u2090 u2091 u2092 u2093 u2094 u2095 u2096 u2097 u2098 u2099 u2100 u2101 u2102 u2103 u2104 u2105 u2106 u2107 u2108 u2109 u2110 u2111 u2112 u2113 u2114 u2115 u2116 u2117 u2118 u2119 u2120 u2121 u2122 u2123 u2124 u2125 u2126 u2127 u2128 u2129 u2130 u2131 u2132 u2133 u2134 u2135 u2136 u2137 u2138 u2139 u2140 u2141 u2142 u2143 u2144 u2145 u2146 u2147 u2148 u2149 u2150 u2151 u2152 u2153 u2154 u2155 u2156 u2157 u2158 u2159 u2160 u2161 u2162 u2163 u2164 u2165 u2166 u2167 u2168 u2169 u2170 u2171 u2172 u2173 u2174 u2175)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block016

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add b201 b880 b2048,
  .mul b1999 b1998 b2049,
  .mul b2048 b1997 b2050,
  .neg b2050 b2051,
  .add b2049 b2051 b2052,
  .add b172 b878 b2053,
  .add b175 b880 b2054,
  .mul b1999 b2054 b2055,
  .mul b2048 b2053 b2056,
  .neg b2056 b2057,
  .add b2055 b2057 b2058,
  .add b172 b1304 b2059,
  .add b175 b1306 b2060,
  .mul b1821 b2060 b2061,
  .mul b1822 b2059 b2062,
  .neg b2062 b2063,
  .add b2061 b2063 b2064,
  .add b172 b1880 b2065,
  .add b175 b1882 b2066,
  .mul b1991 b2066 b2067,
  .mul b1992 b2065 b2068,
  .neg b2068 b2069,
  .add b2067 b2069 b2070,
  .mul b2011 b1992 b2071,
  .mul b2012 b1991 b2072,
  .neg b2072 b2073,
  .add b2071 b2073 b2074,
  .mul b2011 b2066 b2075,
  .mul b2012 b2065 b2076,
  .neg b2076 b2077,
  .add b2075 b2077 b2078,
  .add b166 b804 b2079,
  .add b169 b806 b2080,
  .add b172 b804 b2081,
  .add b175 b806 b2082,
  .mul b2079 b2082 b2083,
  .mul b2080 b2081 b2084,
  .neg b2084 b2085,
  .add b2083 b2085 b2086,
  .mul b916 b2048 b2087,
  .mul b917 b1999 b2088,
  .neg b2088 b2089,
  .add b2087 b2089 b2090,
  .mul b916 b2054 b2091,
  .mul b917 b2053 b2092,
  .neg b2092 b2093,
  .add b2091 b2093 b2094,
  .add b172 b1417 b2095,
  .add b175 b1419 b2096,
  .mul b1556 b2096 b2097,
  .mul b1557 b2095 b2098,
  .neg b2098 b2099,
  .add b2097 b2099 b2100,
  .mul b1741 b1822 b2101,
  .mul b1896 b1821 b2102,
  .neg b2102 b2103,
  .add b2101 b2103 b2104,
  .mul b1741 b2060 b2105,
  .mul b1896 b2059 b2106,
  .neg b2106 b2107,
  .add b2105 b2107 b2108,
  .neg b185 b2109,
  .add b207 b2109 b2110,
  .add b172 b1805 b2111,
  .add b175 b2109 b2112,
  .mul b1815 b2112 b2113,
  .mul b2110 b2111 b2114,
  .neg b2114 b2115,
  .add b2113 b2115 b2116,
  .add b250 b1304 b2117,
  .add b292 b1306 b2118,
  .mul b2117 b1866 b2119,
  .mul b2118 b1735 b2120,
  .neg b2120 b2121,
  .add b2119 b2121 b2122,
  .add b124 b1304 b2123,
  .add b141 b1306 b2124,
  .mul b2117 b2124 b2125,
  .mul b2118 b2123 b2126,
  .neg b2126 b2127,
  .add b2125 b2127 b2128,
  .add b124 b1131 b2129,
  .add b141 b1133 b2130,
  .mul b1141 b2130 b2131,
  .mul b1142 b2129 b2132,
  .neg b2132 b2133,
  .add b2131 b2133 b2134,
  .add b124 b1151 b2135,
  .add b141 b1153 b2136,
  .mul b1223 b2136 b2137,
  .mul b1224 b2135 b2138,
  .neg b2138 b2139,
  .add b2137 b2139 b2140,
  .mul b1747 b1224 b2141,
  .mul b1901 b1223 b2142,
  .neg b2142 b2143,
  .add b2141 b2143 b2144,
  .mul b1747 b2136 b2145,
  .mul b1901 b2135 b2146,
  .neg b2146 b2147,
  .add b2145 b2147 b2148,
  .add b201 b2109 b2149,
  .add b124 b1805 b2150,
  .add b141 b2109 b2151,
  .mul b1806 b2151 b2152,
  .mul b2149 b2150 b2153,
  .neg b2153 b2154,
  .add b2152 b2154 b2155,
  .add b290 b1306 b2156,
  .mul b1658 b2118 b2157,
  .mul b2156 b2117 b2158,
  .neg b2158 b2159,
  .add b2157 b2159 b2160,
  .add b156 b1304 b2161,
  .add b160 b1306 b2162,
  .mul b1658 b2162 b2163,
  .mul b2156 b2161 b2164,
  .neg b2164 b2165,
  .add b2163 b2165 b2166,
  .add b156 b1111 b2167,
  .add b160 b1113 b2168,
  .mul b1121 b2168 b2169,
  .mul b1122 b2167 b2170,
  .neg b2170 b2171,
  .add b2169 b2171 b2172,
  .add b156 b1131 b2173,
  .add b160 b1133 b2174,
  .mul b1213 b2174 b2175]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block016

theorem range2048 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2048 (u2048 z) :=
  Exact.Interval.add (Block016.row_sound (0 : Fin 128)) (range201 z hz) (range880 z hz)

theorem range2049 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2049 (u2049 z) :=
  Exact.Interval.mul (Block016.row_sound (1 : Fin 128)) (range1999 z hz) (range1998 z hz)

theorem range2050 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2050 (u2050 z) :=
  Exact.Interval.mul (Block016.row_sound (2 : Fin 128)) (range2048 z hz) (range1997 z hz)

theorem range2051 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2051 (u2051 z) :=
  Exact.Interval.neg (Block016.row_sound (3 : Fin 128)) (range2050 z hz)

theorem range2052 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2052 (u2052 z) :=
  Exact.Interval.add (Block016.row_sound (4 : Fin 128)) (range2049 z hz) (range2051 z hz)

theorem range2053 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2053 (u2053 z) :=
  Exact.Interval.add (Block016.row_sound (5 : Fin 128)) (range172 z hz) (range878 z hz)

theorem range2054 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2054 (u2054 z) :=
  Exact.Interval.add (Block016.row_sound (6 : Fin 128)) (range175 z hz) (range880 z hz)

theorem range2055 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2055 (u2055 z) :=
  Exact.Interval.mul (Block016.row_sound (7 : Fin 128)) (range1999 z hz) (range2054 z hz)

theorem range2056 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2056 (u2056 z) :=
  Exact.Interval.mul (Block016.row_sound (8 : Fin 128)) (range2048 z hz) (range2053 z hz)

theorem range2057 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2057 (u2057 z) :=
  Exact.Interval.neg (Block016.row_sound (9 : Fin 128)) (range2056 z hz)

theorem range2058 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2058 (u2058 z) :=
  Exact.Interval.add (Block016.row_sound (10 : Fin 128)) (range2055 z hz) (range2057 z hz)

theorem range2059 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2059 (u2059 z) :=
  Exact.Interval.add (Block016.row_sound (11 : Fin 128)) (range172 z hz) (range1304 z hz)

theorem range2060 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2060 (u2060 z) :=
  Exact.Interval.add (Block016.row_sound (12 : Fin 128)) (range175 z hz) (range1306 z hz)

theorem range2061 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2061 (u2061 z) :=
  Exact.Interval.mul (Block016.row_sound (13 : Fin 128)) (range1821 z hz) (range2060 z hz)

theorem range2062 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2062 (u2062 z) :=
  Exact.Interval.mul (Block016.row_sound (14 : Fin 128)) (range1822 z hz) (range2059 z hz)

theorem range2063 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2063 (u2063 z) :=
  Exact.Interval.neg (Block016.row_sound (15 : Fin 128)) (range2062 z hz)

theorem range2064 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2064 (u2064 z) :=
  Exact.Interval.add (Block016.row_sound (16 : Fin 128)) (range2061 z hz) (range2063 z hz)

theorem range2065 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2065 (u2065 z) :=
  Exact.Interval.add (Block016.row_sound (17 : Fin 128)) (range172 z hz) (range1880 z hz)

theorem range2066 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2066 (u2066 z) :=
  Exact.Interval.add (Block016.row_sound (18 : Fin 128)) (range175 z hz) (range1882 z hz)

theorem range2067 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2067 (u2067 z) :=
  Exact.Interval.mul (Block016.row_sound (19 : Fin 128)) (range1991 z hz) (range2066 z hz)

theorem range2068 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2068 (u2068 z) :=
  Exact.Interval.mul (Block016.row_sound (20 : Fin 128)) (range1992 z hz) (range2065 z hz)

theorem range2069 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2069 (u2069 z) :=
  Exact.Interval.neg (Block016.row_sound (21 : Fin 128)) (range2068 z hz)

theorem range2070 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2070 (u2070 z) :=
  Exact.Interval.add (Block016.row_sound (22 : Fin 128)) (range2067 z hz) (range2069 z hz)

theorem range2071 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2071 (u2071 z) :=
  Exact.Interval.mul (Block016.row_sound (23 : Fin 128)) (range2011 z hz) (range1992 z hz)

theorem range2072 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2072 (u2072 z) :=
  Exact.Interval.mul (Block016.row_sound (24 : Fin 128)) (range2012 z hz) (range1991 z hz)

theorem range2073 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2073 (u2073 z) :=
  Exact.Interval.neg (Block016.row_sound (25 : Fin 128)) (range2072 z hz)

theorem range2074 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2074 (u2074 z) :=
  Exact.Interval.add (Block016.row_sound (26 : Fin 128)) (range2071 z hz) (range2073 z hz)

theorem range2075 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2075 (u2075 z) :=
  Exact.Interval.mul (Block016.row_sound (27 : Fin 128)) (range2011 z hz) (range2066 z hz)

theorem range2076 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2076 (u2076 z) :=
  Exact.Interval.mul (Block016.row_sound (28 : Fin 128)) (range2012 z hz) (range2065 z hz)

theorem range2077 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2077 (u2077 z) :=
  Exact.Interval.neg (Block016.row_sound (29 : Fin 128)) (range2076 z hz)

theorem range2078 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2078 (u2078 z) :=
  Exact.Interval.add (Block016.row_sound (30 : Fin 128)) (range2075 z hz) (range2077 z hz)

theorem range2079 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2079 (u2079 z) :=
  Exact.Interval.add (Block016.row_sound (31 : Fin 128)) (range166 z hz) (range804 z hz)

theorem range2080 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2080 (u2080 z) :=
  Exact.Interval.add (Block016.row_sound (32 : Fin 128)) (range169 z hz) (range806 z hz)

theorem range2081 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2081 (u2081 z) :=
  Exact.Interval.add (Block016.row_sound (33 : Fin 128)) (range172 z hz) (range804 z hz)

theorem range2082 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2082 (u2082 z) :=
  Exact.Interval.add (Block016.row_sound (34 : Fin 128)) (range175 z hz) (range806 z hz)

theorem range2083 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2083 (u2083 z) :=
  Exact.Interval.mul (Block016.row_sound (35 : Fin 128)) (range2079 z hz) (range2082 z hz)

theorem range2084 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2084 (u2084 z) :=
  Exact.Interval.mul (Block016.row_sound (36 : Fin 128)) (range2080 z hz) (range2081 z hz)

theorem range2085 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2085 (u2085 z) :=
  Exact.Interval.neg (Block016.row_sound (37 : Fin 128)) (range2084 z hz)

theorem range2086 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2086 (u2086 z) :=
  Exact.Interval.add (Block016.row_sound (38 : Fin 128)) (range2083 z hz) (range2085 z hz)

theorem range2087 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2087 (u2087 z) :=
  Exact.Interval.mul (Block016.row_sound (39 : Fin 128)) (range916 z hz) (range2048 z hz)

theorem range2088 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2088 (u2088 z) :=
  Exact.Interval.mul (Block016.row_sound (40 : Fin 128)) (range917 z hz) (range1999 z hz)

theorem range2089 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2089 (u2089 z) :=
  Exact.Interval.neg (Block016.row_sound (41 : Fin 128)) (range2088 z hz)

theorem range2090 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2090 (u2090 z) :=
  Exact.Interval.add (Block016.row_sound (42 : Fin 128)) (range2087 z hz) (range2089 z hz)

theorem range2091 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2091 (u2091 z) :=
  Exact.Interval.mul (Block016.row_sound (43 : Fin 128)) (range916 z hz) (range2054 z hz)

theorem range2092 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2092 (u2092 z) :=
  Exact.Interval.mul (Block016.row_sound (44 : Fin 128)) (range917 z hz) (range2053 z hz)

theorem range2093 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2093 (u2093 z) :=
  Exact.Interval.neg (Block016.row_sound (45 : Fin 128)) (range2092 z hz)

theorem range2094 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2094 (u2094 z) :=
  Exact.Interval.add (Block016.row_sound (46 : Fin 128)) (range2091 z hz) (range2093 z hz)

theorem range2095 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2095 (u2095 z) :=
  Exact.Interval.add (Block016.row_sound (47 : Fin 128)) (range172 z hz) (range1417 z hz)

theorem range2096 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2096 (u2096 z) :=
  Exact.Interval.add (Block016.row_sound (48 : Fin 128)) (range175 z hz) (range1419 z hz)

theorem range2097 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2097 (u2097 z) :=
  Exact.Interval.mul (Block016.row_sound (49 : Fin 128)) (range1556 z hz) (range2096 z hz)

theorem range2098 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2098 (u2098 z) :=
  Exact.Interval.mul (Block016.row_sound (50 : Fin 128)) (range1557 z hz) (range2095 z hz)

theorem range2099 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2099 (u2099 z) :=
  Exact.Interval.neg (Block016.row_sound (51 : Fin 128)) (range2098 z hz)

theorem range2100 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2100 (u2100 z) :=
  Exact.Interval.add (Block016.row_sound (52 : Fin 128)) (range2097 z hz) (range2099 z hz)

theorem range2101 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2101 (u2101 z) :=
  Exact.Interval.mul (Block016.row_sound (53 : Fin 128)) (range1741 z hz) (range1822 z hz)

theorem range2102 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2102 (u2102 z) :=
  Exact.Interval.mul (Block016.row_sound (54 : Fin 128)) (range1896 z hz) (range1821 z hz)

theorem range2103 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2103 (u2103 z) :=
  Exact.Interval.neg (Block016.row_sound (55 : Fin 128)) (range2102 z hz)

theorem range2104 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2104 (u2104 z) :=
  Exact.Interval.add (Block016.row_sound (56 : Fin 128)) (range2101 z hz) (range2103 z hz)

theorem range2105 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2105 (u2105 z) :=
  Exact.Interval.mul (Block016.row_sound (57 : Fin 128)) (range1741 z hz) (range2060 z hz)

theorem range2106 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2106 (u2106 z) :=
  Exact.Interval.mul (Block016.row_sound (58 : Fin 128)) (range1896 z hz) (range2059 z hz)

theorem range2107 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2107 (u2107 z) :=
  Exact.Interval.neg (Block016.row_sound (59 : Fin 128)) (range2106 z hz)

theorem range2108 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2108 (u2108 z) :=
  Exact.Interval.add (Block016.row_sound (60 : Fin 128)) (range2105 z hz) (range2107 z hz)

theorem range2109 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2109 (u2109 z) :=
  Exact.Interval.neg (Block016.row_sound (61 : Fin 128)) (range185 z hz)

theorem range2110 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2110 (u2110 z) :=
  Exact.Interval.add (Block016.row_sound (62 : Fin 128)) (range207 z hz) (range2109 z hz)

theorem range2111 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2111 (u2111 z) :=
  Exact.Interval.add (Block016.row_sound (63 : Fin 128)) (range172 z hz) (range1805 z hz)

theorem range2112 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2112 (u2112 z) :=
  Exact.Interval.add (Block016.row_sound (64 : Fin 128)) (range175 z hz) (range2109 z hz)

theorem range2113 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2113 (u2113 z) :=
  Exact.Interval.mul (Block016.row_sound (65 : Fin 128)) (range1815 z hz) (range2112 z hz)

theorem range2114 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2114 (u2114 z) :=
  Exact.Interval.mul (Block016.row_sound (66 : Fin 128)) (range2110 z hz) (range2111 z hz)

theorem range2115 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2115 (u2115 z) :=
  Exact.Interval.neg (Block016.row_sound (67 : Fin 128)) (range2114 z hz)

theorem range2116 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2116 (u2116 z) :=
  Exact.Interval.add (Block016.row_sound (68 : Fin 128)) (range2113 z hz) (range2115 z hz)

theorem range2117 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2117 (u2117 z) :=
  Exact.Interval.add (Block016.row_sound (69 : Fin 128)) (range250 z hz) (range1304 z hz)

theorem range2118 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2118 (u2118 z) :=
  Exact.Interval.add (Block016.row_sound (70 : Fin 128)) (range292 z hz) (range1306 z hz)

theorem range2119 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2119 (u2119 z) :=
  Exact.Interval.mul (Block016.row_sound (71 : Fin 128)) (range2117 z hz) (range1866 z hz)

theorem range2120 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2120 (u2120 z) :=
  Exact.Interval.mul (Block016.row_sound (72 : Fin 128)) (range2118 z hz) (range1735 z hz)

theorem range2121 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2121 (u2121 z) :=
  Exact.Interval.neg (Block016.row_sound (73 : Fin 128)) (range2120 z hz)

theorem range2122 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2122 (u2122 z) :=
  Exact.Interval.add (Block016.row_sound (74 : Fin 128)) (range2119 z hz) (range2121 z hz)

theorem range2123 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2123 (u2123 z) :=
  Exact.Interval.add (Block016.row_sound (75 : Fin 128)) (range124 z hz) (range1304 z hz)

theorem range2124 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2124 (u2124 z) :=
  Exact.Interval.add (Block016.row_sound (76 : Fin 128)) (range141 z hz) (range1306 z hz)

theorem range2125 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2125 (u2125 z) :=
  Exact.Interval.mul (Block016.row_sound (77 : Fin 128)) (range2117 z hz) (range2124 z hz)

theorem range2126 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2126 (u2126 z) :=
  Exact.Interval.mul (Block016.row_sound (78 : Fin 128)) (range2118 z hz) (range2123 z hz)

theorem range2127 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2127 (u2127 z) :=
  Exact.Interval.neg (Block016.row_sound (79 : Fin 128)) (range2126 z hz)

theorem range2128 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2128 (u2128 z) :=
  Exact.Interval.add (Block016.row_sound (80 : Fin 128)) (range2125 z hz) (range2127 z hz)

theorem range2129 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2129 (u2129 z) :=
  Exact.Interval.add (Block016.row_sound (81 : Fin 128)) (range124 z hz) (range1131 z hz)

theorem range2130 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2130 (u2130 z) :=
  Exact.Interval.add (Block016.row_sound (82 : Fin 128)) (range141 z hz) (range1133 z hz)

theorem range2131 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2131 (u2131 z) :=
  Exact.Interval.mul (Block016.row_sound (83 : Fin 128)) (range1141 z hz) (range2130 z hz)

theorem range2132 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2132 (u2132 z) :=
  Exact.Interval.mul (Block016.row_sound (84 : Fin 128)) (range1142 z hz) (range2129 z hz)

theorem range2133 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2133 (u2133 z) :=
  Exact.Interval.neg (Block016.row_sound (85 : Fin 128)) (range2132 z hz)

theorem range2134 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2134 (u2134 z) :=
  Exact.Interval.add (Block016.row_sound (86 : Fin 128)) (range2131 z hz) (range2133 z hz)

theorem range2135 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2135 (u2135 z) :=
  Exact.Interval.add (Block016.row_sound (87 : Fin 128)) (range124 z hz) (range1151 z hz)

theorem range2136 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2136 (u2136 z) :=
  Exact.Interval.add (Block016.row_sound (88 : Fin 128)) (range141 z hz) (range1153 z hz)

theorem range2137 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2137 (u2137 z) :=
  Exact.Interval.mul (Block016.row_sound (89 : Fin 128)) (range1223 z hz) (range2136 z hz)

theorem range2138 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2138 (u2138 z) :=
  Exact.Interval.mul (Block016.row_sound (90 : Fin 128)) (range1224 z hz) (range2135 z hz)

theorem range2139 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2139 (u2139 z) :=
  Exact.Interval.neg (Block016.row_sound (91 : Fin 128)) (range2138 z hz)

theorem range2140 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2140 (u2140 z) :=
  Exact.Interval.add (Block016.row_sound (92 : Fin 128)) (range2137 z hz) (range2139 z hz)

theorem range2141 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2141 (u2141 z) :=
  Exact.Interval.mul (Block016.row_sound (93 : Fin 128)) (range1747 z hz) (range1224 z hz)

theorem range2142 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2142 (u2142 z) :=
  Exact.Interval.mul (Block016.row_sound (94 : Fin 128)) (range1901 z hz) (range1223 z hz)

theorem range2143 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2143 (u2143 z) :=
  Exact.Interval.neg (Block016.row_sound (95 : Fin 128)) (range2142 z hz)

theorem range2144 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2144 (u2144 z) :=
  Exact.Interval.add (Block016.row_sound (96 : Fin 128)) (range2141 z hz) (range2143 z hz)

theorem range2145 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2145 (u2145 z) :=
  Exact.Interval.mul (Block016.row_sound (97 : Fin 128)) (range1747 z hz) (range2136 z hz)

theorem range2146 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2146 (u2146 z) :=
  Exact.Interval.mul (Block016.row_sound (98 : Fin 128)) (range1901 z hz) (range2135 z hz)

theorem range2147 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2147 (u2147 z) :=
  Exact.Interval.neg (Block016.row_sound (99 : Fin 128)) (range2146 z hz)

theorem range2148 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2148 (u2148 z) :=
  Exact.Interval.add (Block016.row_sound (100 : Fin 128)) (range2145 z hz) (range2147 z hz)

theorem range2149 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2149 (u2149 z) :=
  Exact.Interval.add (Block016.row_sound (101 : Fin 128)) (range201 z hz) (range2109 z hz)

theorem range2150 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2150 (u2150 z) :=
  Exact.Interval.add (Block016.row_sound (102 : Fin 128)) (range124 z hz) (range1805 z hz)

theorem range2151 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2151 (u2151 z) :=
  Exact.Interval.add (Block016.row_sound (103 : Fin 128)) (range141 z hz) (range2109 z hz)

theorem range2152 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2152 (u2152 z) :=
  Exact.Interval.mul (Block016.row_sound (104 : Fin 128)) (range1806 z hz) (range2151 z hz)

theorem range2153 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2153 (u2153 z) :=
  Exact.Interval.mul (Block016.row_sound (105 : Fin 128)) (range2149 z hz) (range2150 z hz)

theorem range2154 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2154 (u2154 z) :=
  Exact.Interval.neg (Block016.row_sound (106 : Fin 128)) (range2153 z hz)

theorem range2155 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2155 (u2155 z) :=
  Exact.Interval.add (Block016.row_sound (107 : Fin 128)) (range2152 z hz) (range2154 z hz)

theorem range2156 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2156 (u2156 z) :=
  Exact.Interval.add (Block016.row_sound (108 : Fin 128)) (range290 z hz) (range1306 z hz)

theorem range2157 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2157 (u2157 z) :=
  Exact.Interval.mul (Block016.row_sound (109 : Fin 128)) (range1658 z hz) (range2118 z hz)

theorem range2158 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2158 (u2158 z) :=
  Exact.Interval.mul (Block016.row_sound (110 : Fin 128)) (range2156 z hz) (range2117 z hz)

theorem range2159 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2159 (u2159 z) :=
  Exact.Interval.neg (Block016.row_sound (111 : Fin 128)) (range2158 z hz)

theorem range2160 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2160 (u2160 z) :=
  Exact.Interval.add (Block016.row_sound (112 : Fin 128)) (range2157 z hz) (range2159 z hz)

theorem range2161 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2161 (u2161 z) :=
  Exact.Interval.add (Block016.row_sound (113 : Fin 128)) (range156 z hz) (range1304 z hz)

theorem range2162 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2162 (u2162 z) :=
  Exact.Interval.add (Block016.row_sound (114 : Fin 128)) (range160 z hz) (range1306 z hz)

theorem range2163 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2163 (u2163 z) :=
  Exact.Interval.mul (Block016.row_sound (115 : Fin 128)) (range1658 z hz) (range2162 z hz)

theorem range2164 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2164 (u2164 z) :=
  Exact.Interval.mul (Block016.row_sound (116 : Fin 128)) (range2156 z hz) (range2161 z hz)

theorem range2165 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2165 (u2165 z) :=
  Exact.Interval.neg (Block016.row_sound (117 : Fin 128)) (range2164 z hz)

theorem range2166 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2166 (u2166 z) :=
  Exact.Interval.add (Block016.row_sound (118 : Fin 128)) (range2163 z hz) (range2165 z hz)

theorem range2167 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2167 (u2167 z) :=
  Exact.Interval.add (Block016.row_sound (119 : Fin 128)) (range156 z hz) (range1111 z hz)

theorem range2168 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2168 (u2168 z) :=
  Exact.Interval.add (Block016.row_sound (120 : Fin 128)) (range160 z hz) (range1113 z hz)

theorem range2169 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2169 (u2169 z) :=
  Exact.Interval.mul (Block016.row_sound (121 : Fin 128)) (range1121 z hz) (range2168 z hz)

theorem range2170 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2170 (u2170 z) :=
  Exact.Interval.mul (Block016.row_sound (122 : Fin 128)) (range1122 z hz) (range2167 z hz)

theorem range2171 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2171 (u2171 z) :=
  Exact.Interval.neg (Block016.row_sound (123 : Fin 128)) (range2170 z hz)

theorem range2172 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2172 (u2172 z) :=
  Exact.Interval.add (Block016.row_sound (124 : Fin 128)) (range2169 z hz) (range2171 z hz)

theorem range2173 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2173 (u2173 z) :=
  Exact.Interval.add (Block016.row_sound (125 : Fin 128)) (range156 z hz) (range1131 z hz)

theorem range2174 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2174 (u2174 z) :=
  Exact.Interval.add (Block016.row_sound (126 : Fin 128)) (range160 z hz) (range1133 z hz)

theorem range2175 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2175 (u2175 z) :=
  Exact.Interval.mul (Block016.row_sound (127 : Fin 128)) (range1213 z hz) (range2174 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b1001 b1003 b1011 b1012 b1021 b1023 b105 b1087 b1102 b1111 b1113 b1192 b120 b1204 b1213 b1214 b1304 b1306 b1314 b1315 b1336 b1337 b138 b139 b141 b1417 b1419 b1427 b1428 b1517 b1519 b1541 b156 b1575 b160 b1805 b1806 b185 b189 b195 b196 b201 b2109 b2129 b2130 b2149 b2167 b2168 b2173 b2174 b2175 b2176 b2177 b2178 b2179 b2180 b2181 b2182 b2183 b2184 b2185 b2186 b2187 b2188 b2189 b2190 b2191 b2192 b2193 b2194 b2195 b2196 b2197 b2198 b2199 b2200 b2201 b2202 b2203 b2204 b2205 b2206 b2207 b2208 b2209 b2210 b2211 b2212 b2213 b2214 b2215 b2216 b2217 b2218 b2219 b2220 b2221 b2222 b2223 b2224 b2225 b2226 b2227 b2228 b2229 b2230 b2231 b2232 b2233 b2234 b2235 b2236 b2237 b2238 b2239 b2240 b2241 b2242 b2243 b2244 b2245 b2246 b2247 b2248 b2249 b2250 b2251 b2252 b2253 b2254 b2255 b2256 b2257 b2258 b2259 b2260 b2261 b2262 b2263 b2264 b2265 b2266 b2267 b2268 b2269 b2270 b2271 b2272 b2273 b2274 b2275 b2276 b2277 b2278 b2279 b2280 b2281 b2282 b2283 b2284 b2285 b2286 b2287 b2288 b2289 b2290 b2291 b2292 b2293 b2294 b2295 b2296 b2297 b2298 b2299 b2300 b2301 b2302 b2303 b258 b287 b288 b289 b290 b368 b372 b613 b615 b647 b649)
open DiskCovering.N27.Upper.Circuit (u2176 u2177 u2178 u2179 u2180 u2181 u2182 u2183 u2184 u2185 u2186 u2187 u2188 u2189 u2190 u2191 u2192 u2193 u2194 u2195 u2196 u2197 u2198 u2199 u2200 u2201 u2202 u2203 u2204 u2205 u2206 u2207 u2208 u2209 u2210 u2211 u2212 u2213 u2214 u2215 u2216 u2217 u2218 u2219 u2220 u2221 u2222 u2223 u2224 u2225 u2226 u2227 u2228 u2229 u2230 u2231 u2232 u2233 u2234 u2235 u2236 u2237 u2238 u2239 u2240 u2241 u2242 u2243 u2244 u2245 u2246 u2247 u2248 u2249 u2250 u2251 u2252 u2253 u2254 u2255 u2256 u2257 u2258 u2259 u2260 u2261 u2262 u2263 u2264 u2265 u2266 u2267 u2268 u2269 u2270 u2271 u2272 u2273 u2274 u2275 u2276 u2277 u2278 u2279 u2280 u2281 u2282 u2283 u2284 u2285 u2286 u2287 u2288 u2289 u2290 u2291 u2292 u2293 u2294 u2295 u2296 u2297 u2298 u2299 u2300 u2301 u2302 u2303)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block017

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .mul b1214 b2173 b2176,
  .neg b2176 b2177,
  .add b2175 b2177 b2178,
  .mul b2129 b1214 b2179,
  .mul b2130 b1213 b2180,
  .neg b2180 b2181,
  .add b2179 b2181 b2182,
  .mul b2129 b2174 b2183,
  .mul b2130 b2173 b2184,
  .neg b2184 b2185,
  .add b2183 b2185 b2186,
  .add b189 b368 b2187,
  .neg b141 b2188,
  .add b201 b2188 b2189,
  .add b156 b368 b2190,
  .add b160 b2188 b2191,
  .mul b2187 b2191 b2192,
  .mul b2189 b2190 b2193,
  .neg b2193 b2194,
  .add b2192 b2194 b2195,
  .add b185 b2188 b2196,
  .mul b372 b2189 b2197,
  .mul b2196 b2187 b2198,
  .neg b2198 b2199,
  .add b2197 b2199 b2200,
  .mul b372 b2191 b2201,
  .mul b2196 b2190 b2202,
  .neg b2202 b2203,
  .add b2201 b2203 b2204,
  .add b156 b1805 b2205,
  .add b160 b2109 b2206,
  .mul b1806 b2206 b2207,
  .mul b2149 b2205 b2208,
  .neg b2208 b2209,
  .add b2207 b2209 b2210,
  .add b289 b1419 b2211,
  .add b258 b1417 b2212,
  .add b290 b1419 b2213,
  .mul b1541 b2213 b2214,
  .mul b2211 b2212 b2215,
  .neg b2215 b2216,
  .add b2214 b2216 b2217,
  .add b138 b1417 b2218,
  .add b139 b1419 b2219,
  .mul b1541 b2219 b2220,
  .mul b2211 b2218 b2221,
  .neg b2221 b2222,
  .add b2220 b2222 b2223,
  .add b138 b1021 b2224,
  .add b139 b1023 b2225,
  .mul b1087 b2225 b2226,
  .mul b1102 b2224 b2227,
  .neg b2227 b2228,
  .add b2226 b2228 b2229,
  .add b138 b1111 b2230,
  .add b139 b1113 b2231,
  .mul b1336 b2231 b2232,
  .mul b1337 b2230 b2233,
  .neg b2233 b2234,
  .add b2232 b2234 b2235,
  .mul b1192 b2231 b2236,
  .mul b1204 b2230 b2237,
  .neg b2237 b2238,
  .add b2236 b2238 b2239,
  .add b138 b1304 b2240,
  .add b139 b1306 b2241,
  .mul b1314 b2241 b2242,
  .mul b1315 b2240 b2243,
  .neg b2243 b2244,
  .add b2242 b2244 b2245,
  .mul b2167 b1204 b2246,
  .mul b2168 b1192 b2247,
  .neg b2247 b2248,
  .add b2246 b2248 b2249,
  .mul b2167 b2231 b2250,
  .mul b2168 b2230 b2251,
  .neg b2251 b2252,
  .add b2250 b2252 b2253,
  .add b189 b647 b2254,
  .add b201 b649 b2255,
  .add b138 b647 b2256,
  .add b139 b649 b2257,
  .mul b2254 b2257 b2258,
  .mul b2255 b2256 b2259,
  .neg b2259 b2260,
  .add b2258 b2260 b2261,
  .mul b1427 b2211 b2262,
  .mul b1428 b1541 b2263,
  .neg b2263 b2264,
  .add b2262 b2264 b2265,
  .mul b1427 b2219 b2266,
  .mul b1428 b2218 b2267,
  .neg b2267 b2268,
  .add b2266 b2268 b2269,
  .add b289 b1519 b2270,
  .add b138 b1517 b2271,
  .add b139 b1519 b2272,
  .mul b1575 b2272 b2273,
  .mul b2270 b2271 b2274,
  .neg b2274 b2275,
  .add b2273 b2275 b2276,
  .add b287 b1517 b2277,
  .add b288 b1519 b2278,
  .mul b2277 b2270 b2279,
  .mul b2278 b1575 b2280,
  .neg b2280 b2281,
  .add b2279 b2281 b2282,
  .mul b2277 b2272 b2283,
  .mul b2278 b2271 b2284,
  .neg b2284 b2285,
  .add b2283 b2285 b2286,
  .add b138 b1001 b2287,
  .add b139 b1003 b2288,
  .mul b1011 b2288 b2289,
  .mul b1012 b2287 b2290,
  .neg b2290 b2291,
  .add b2289 b2291 b2292,
  .add b195 b613 b2293,
  .add b196 b615 b2294,
  .add b287 b613 b2295,
  .add b288 b615 b2296,
  .mul b2293 b2296 b2297,
  .mul b2294 b2295 b2298,
  .neg b2298 b2299,
  .add b2297 b2299 b2300,
  .add b105 b613 b2301,
  .add b120 b615 b2302,
  .mul b2293 b2302 b2303]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block017

theorem range2176 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2176 (u2176 z) :=
  Exact.Interval.mul (Block017.row_sound (0 : Fin 128)) (range1214 z hz) (range2173 z hz)

theorem range2177 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2177 (u2177 z) :=
  Exact.Interval.neg (Block017.row_sound (1 : Fin 128)) (range2176 z hz)

theorem range2178 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2178 (u2178 z) :=
  Exact.Interval.add (Block017.row_sound (2 : Fin 128)) (range2175 z hz) (range2177 z hz)

theorem range2179 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2179 (u2179 z) :=
  Exact.Interval.mul (Block017.row_sound (3 : Fin 128)) (range2129 z hz) (range1214 z hz)

theorem range2180 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2180 (u2180 z) :=
  Exact.Interval.mul (Block017.row_sound (4 : Fin 128)) (range2130 z hz) (range1213 z hz)

theorem range2181 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2181 (u2181 z) :=
  Exact.Interval.neg (Block017.row_sound (5 : Fin 128)) (range2180 z hz)

theorem range2182 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2182 (u2182 z) :=
  Exact.Interval.add (Block017.row_sound (6 : Fin 128)) (range2179 z hz) (range2181 z hz)

theorem range2183 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2183 (u2183 z) :=
  Exact.Interval.mul (Block017.row_sound (7 : Fin 128)) (range2129 z hz) (range2174 z hz)

theorem range2184 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2184 (u2184 z) :=
  Exact.Interval.mul (Block017.row_sound (8 : Fin 128)) (range2130 z hz) (range2173 z hz)

theorem range2185 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2185 (u2185 z) :=
  Exact.Interval.neg (Block017.row_sound (9 : Fin 128)) (range2184 z hz)

theorem range2186 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2186 (u2186 z) :=
  Exact.Interval.add (Block017.row_sound (10 : Fin 128)) (range2183 z hz) (range2185 z hz)

theorem range2187 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2187 (u2187 z) :=
  Exact.Interval.add (Block017.row_sound (11 : Fin 128)) (range189 z hz) (range368 z hz)

theorem range2188 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2188 (u2188 z) :=
  Exact.Interval.neg (Block017.row_sound (12 : Fin 128)) (range141 z hz)

theorem range2189 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2189 (u2189 z) :=
  Exact.Interval.add (Block017.row_sound (13 : Fin 128)) (range201 z hz) (range2188 z hz)

theorem range2190 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2190 (u2190 z) :=
  Exact.Interval.add (Block017.row_sound (14 : Fin 128)) (range156 z hz) (range368 z hz)

theorem range2191 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2191 (u2191 z) :=
  Exact.Interval.add (Block017.row_sound (15 : Fin 128)) (range160 z hz) (range2188 z hz)

theorem range2192 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2192 (u2192 z) :=
  Exact.Interval.mul (Block017.row_sound (16 : Fin 128)) (range2187 z hz) (range2191 z hz)

theorem range2193 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2193 (u2193 z) :=
  Exact.Interval.mul (Block017.row_sound (17 : Fin 128)) (range2189 z hz) (range2190 z hz)

theorem range2194 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2194 (u2194 z) :=
  Exact.Interval.neg (Block017.row_sound (18 : Fin 128)) (range2193 z hz)

theorem range2195 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2195 (u2195 z) :=
  Exact.Interval.add (Block017.row_sound (19 : Fin 128)) (range2192 z hz) (range2194 z hz)

theorem range2196 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2196 (u2196 z) :=
  Exact.Interval.add (Block017.row_sound (20 : Fin 128)) (range185 z hz) (range2188 z hz)

theorem range2197 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2197 (u2197 z) :=
  Exact.Interval.mul (Block017.row_sound (21 : Fin 128)) (range372 z hz) (range2189 z hz)

theorem range2198 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2198 (u2198 z) :=
  Exact.Interval.mul (Block017.row_sound (22 : Fin 128)) (range2196 z hz) (range2187 z hz)

theorem range2199 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2199 (u2199 z) :=
  Exact.Interval.neg (Block017.row_sound (23 : Fin 128)) (range2198 z hz)

theorem range2200 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2200 (u2200 z) :=
  Exact.Interval.add (Block017.row_sound (24 : Fin 128)) (range2197 z hz) (range2199 z hz)

theorem range2201 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2201 (u2201 z) :=
  Exact.Interval.mul (Block017.row_sound (25 : Fin 128)) (range372 z hz) (range2191 z hz)

theorem range2202 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2202 (u2202 z) :=
  Exact.Interval.mul (Block017.row_sound (26 : Fin 128)) (range2196 z hz) (range2190 z hz)

theorem range2203 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2203 (u2203 z) :=
  Exact.Interval.neg (Block017.row_sound (27 : Fin 128)) (range2202 z hz)

theorem range2204 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2204 (u2204 z) :=
  Exact.Interval.add (Block017.row_sound (28 : Fin 128)) (range2201 z hz) (range2203 z hz)

theorem range2205 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2205 (u2205 z) :=
  Exact.Interval.add (Block017.row_sound (29 : Fin 128)) (range156 z hz) (range1805 z hz)

theorem range2206 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2206 (u2206 z) :=
  Exact.Interval.add (Block017.row_sound (30 : Fin 128)) (range160 z hz) (range2109 z hz)

theorem range2207 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2207 (u2207 z) :=
  Exact.Interval.mul (Block017.row_sound (31 : Fin 128)) (range1806 z hz) (range2206 z hz)

theorem range2208 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2208 (u2208 z) :=
  Exact.Interval.mul (Block017.row_sound (32 : Fin 128)) (range2149 z hz) (range2205 z hz)

theorem range2209 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2209 (u2209 z) :=
  Exact.Interval.neg (Block017.row_sound (33 : Fin 128)) (range2208 z hz)

theorem range2210 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2210 (u2210 z) :=
  Exact.Interval.add (Block017.row_sound (34 : Fin 128)) (range2207 z hz) (range2209 z hz)

theorem range2211 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2211 (u2211 z) :=
  Exact.Interval.add (Block017.row_sound (35 : Fin 128)) (range289 z hz) (range1419 z hz)

theorem range2212 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2212 (u2212 z) :=
  Exact.Interval.add (Block017.row_sound (36 : Fin 128)) (range258 z hz) (range1417 z hz)

theorem range2213 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2213 (u2213 z) :=
  Exact.Interval.add (Block017.row_sound (37 : Fin 128)) (range290 z hz) (range1419 z hz)

theorem range2214 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2214 (u2214 z) :=
  Exact.Interval.mul (Block017.row_sound (38 : Fin 128)) (range1541 z hz) (range2213 z hz)

theorem range2215 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2215 (u2215 z) :=
  Exact.Interval.mul (Block017.row_sound (39 : Fin 128)) (range2211 z hz) (range2212 z hz)

theorem range2216 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2216 (u2216 z) :=
  Exact.Interval.neg (Block017.row_sound (40 : Fin 128)) (range2215 z hz)

theorem range2217 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2217 (u2217 z) :=
  Exact.Interval.add (Block017.row_sound (41 : Fin 128)) (range2214 z hz) (range2216 z hz)

theorem range2218 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2218 (u2218 z) :=
  Exact.Interval.add (Block017.row_sound (42 : Fin 128)) (range138 z hz) (range1417 z hz)

theorem range2219 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2219 (u2219 z) :=
  Exact.Interval.add (Block017.row_sound (43 : Fin 128)) (range139 z hz) (range1419 z hz)

theorem range2220 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2220 (u2220 z) :=
  Exact.Interval.mul (Block017.row_sound (44 : Fin 128)) (range1541 z hz) (range2219 z hz)

theorem range2221 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2221 (u2221 z) :=
  Exact.Interval.mul (Block017.row_sound (45 : Fin 128)) (range2211 z hz) (range2218 z hz)

theorem range2222 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2222 (u2222 z) :=
  Exact.Interval.neg (Block017.row_sound (46 : Fin 128)) (range2221 z hz)

theorem range2223 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2223 (u2223 z) :=
  Exact.Interval.add (Block017.row_sound (47 : Fin 128)) (range2220 z hz) (range2222 z hz)

theorem range2224 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2224 (u2224 z) :=
  Exact.Interval.add (Block017.row_sound (48 : Fin 128)) (range138 z hz) (range1021 z hz)

theorem range2225 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2225 (u2225 z) :=
  Exact.Interval.add (Block017.row_sound (49 : Fin 128)) (range139 z hz) (range1023 z hz)

theorem range2226 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2226 (u2226 z) :=
  Exact.Interval.mul (Block017.row_sound (50 : Fin 128)) (range1087 z hz) (range2225 z hz)

theorem range2227 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2227 (u2227 z) :=
  Exact.Interval.mul (Block017.row_sound (51 : Fin 128)) (range1102 z hz) (range2224 z hz)

theorem range2228 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2228 (u2228 z) :=
  Exact.Interval.neg (Block017.row_sound (52 : Fin 128)) (range2227 z hz)

theorem range2229 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2229 (u2229 z) :=
  Exact.Interval.add (Block017.row_sound (53 : Fin 128)) (range2226 z hz) (range2228 z hz)

theorem range2230 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2230 (u2230 z) :=
  Exact.Interval.add (Block017.row_sound (54 : Fin 128)) (range138 z hz) (range1111 z hz)

theorem range2231 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2231 (u2231 z) :=
  Exact.Interval.add (Block017.row_sound (55 : Fin 128)) (range139 z hz) (range1113 z hz)

theorem range2232 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2232 (u2232 z) :=
  Exact.Interval.mul (Block017.row_sound (56 : Fin 128)) (range1336 z hz) (range2231 z hz)

theorem range2233 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2233 (u2233 z) :=
  Exact.Interval.mul (Block017.row_sound (57 : Fin 128)) (range1337 z hz) (range2230 z hz)

theorem range2234 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2234 (u2234 z) :=
  Exact.Interval.neg (Block017.row_sound (58 : Fin 128)) (range2233 z hz)

theorem range2235 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2235 (u2235 z) :=
  Exact.Interval.add (Block017.row_sound (59 : Fin 128)) (range2232 z hz) (range2234 z hz)

theorem range2236 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2236 (u2236 z) :=
  Exact.Interval.mul (Block017.row_sound (60 : Fin 128)) (range1192 z hz) (range2231 z hz)

theorem range2237 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2237 (u2237 z) :=
  Exact.Interval.mul (Block017.row_sound (61 : Fin 128)) (range1204 z hz) (range2230 z hz)

theorem range2238 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2238 (u2238 z) :=
  Exact.Interval.neg (Block017.row_sound (62 : Fin 128)) (range2237 z hz)

theorem range2239 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2239 (u2239 z) :=
  Exact.Interval.add (Block017.row_sound (63 : Fin 128)) (range2236 z hz) (range2238 z hz)

theorem range2240 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2240 (u2240 z) :=
  Exact.Interval.add (Block017.row_sound (64 : Fin 128)) (range138 z hz) (range1304 z hz)

theorem range2241 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2241 (u2241 z) :=
  Exact.Interval.add (Block017.row_sound (65 : Fin 128)) (range139 z hz) (range1306 z hz)

theorem range2242 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2242 (u2242 z) :=
  Exact.Interval.mul (Block017.row_sound (66 : Fin 128)) (range1314 z hz) (range2241 z hz)

theorem range2243 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2243 (u2243 z) :=
  Exact.Interval.mul (Block017.row_sound (67 : Fin 128)) (range1315 z hz) (range2240 z hz)

theorem range2244 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2244 (u2244 z) :=
  Exact.Interval.neg (Block017.row_sound (68 : Fin 128)) (range2243 z hz)

theorem range2245 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2245 (u2245 z) :=
  Exact.Interval.add (Block017.row_sound (69 : Fin 128)) (range2242 z hz) (range2244 z hz)

theorem range2246 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2246 (u2246 z) :=
  Exact.Interval.mul (Block017.row_sound (70 : Fin 128)) (range2167 z hz) (range1204 z hz)

theorem range2247 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2247 (u2247 z) :=
  Exact.Interval.mul (Block017.row_sound (71 : Fin 128)) (range2168 z hz) (range1192 z hz)

theorem range2248 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2248 (u2248 z) :=
  Exact.Interval.neg (Block017.row_sound (72 : Fin 128)) (range2247 z hz)

theorem range2249 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2249 (u2249 z) :=
  Exact.Interval.add (Block017.row_sound (73 : Fin 128)) (range2246 z hz) (range2248 z hz)

theorem range2250 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2250 (u2250 z) :=
  Exact.Interval.mul (Block017.row_sound (74 : Fin 128)) (range2167 z hz) (range2231 z hz)

theorem range2251 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2251 (u2251 z) :=
  Exact.Interval.mul (Block017.row_sound (75 : Fin 128)) (range2168 z hz) (range2230 z hz)

theorem range2252 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2252 (u2252 z) :=
  Exact.Interval.neg (Block017.row_sound (76 : Fin 128)) (range2251 z hz)

theorem range2253 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2253 (u2253 z) :=
  Exact.Interval.add (Block017.row_sound (77 : Fin 128)) (range2250 z hz) (range2252 z hz)

theorem range2254 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2254 (u2254 z) :=
  Exact.Interval.add (Block017.row_sound (78 : Fin 128)) (range189 z hz) (range647 z hz)

theorem range2255 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2255 (u2255 z) :=
  Exact.Interval.add (Block017.row_sound (79 : Fin 128)) (range201 z hz) (range649 z hz)

theorem range2256 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2256 (u2256 z) :=
  Exact.Interval.add (Block017.row_sound (80 : Fin 128)) (range138 z hz) (range647 z hz)

theorem range2257 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2257 (u2257 z) :=
  Exact.Interval.add (Block017.row_sound (81 : Fin 128)) (range139 z hz) (range649 z hz)

theorem range2258 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2258 (u2258 z) :=
  Exact.Interval.mul (Block017.row_sound (82 : Fin 128)) (range2254 z hz) (range2257 z hz)

theorem range2259 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2259 (u2259 z) :=
  Exact.Interval.mul (Block017.row_sound (83 : Fin 128)) (range2255 z hz) (range2256 z hz)

theorem range2260 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2260 (u2260 z) :=
  Exact.Interval.neg (Block017.row_sound (84 : Fin 128)) (range2259 z hz)

theorem range2261 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2261 (u2261 z) :=
  Exact.Interval.add (Block017.row_sound (85 : Fin 128)) (range2258 z hz) (range2260 z hz)

theorem range2262 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2262 (u2262 z) :=
  Exact.Interval.mul (Block017.row_sound (86 : Fin 128)) (range1427 z hz) (range2211 z hz)

theorem range2263 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2263 (u2263 z) :=
  Exact.Interval.mul (Block017.row_sound (87 : Fin 128)) (range1428 z hz) (range1541 z hz)

theorem range2264 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2264 (u2264 z) :=
  Exact.Interval.neg (Block017.row_sound (88 : Fin 128)) (range2263 z hz)

theorem range2265 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2265 (u2265 z) :=
  Exact.Interval.add (Block017.row_sound (89 : Fin 128)) (range2262 z hz) (range2264 z hz)

theorem range2266 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2266 (u2266 z) :=
  Exact.Interval.mul (Block017.row_sound (90 : Fin 128)) (range1427 z hz) (range2219 z hz)

theorem range2267 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2267 (u2267 z) :=
  Exact.Interval.mul (Block017.row_sound (91 : Fin 128)) (range1428 z hz) (range2218 z hz)

theorem range2268 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2268 (u2268 z) :=
  Exact.Interval.neg (Block017.row_sound (92 : Fin 128)) (range2267 z hz)

theorem range2269 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2269 (u2269 z) :=
  Exact.Interval.add (Block017.row_sound (93 : Fin 128)) (range2266 z hz) (range2268 z hz)

theorem range2270 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2270 (u2270 z) :=
  Exact.Interval.add (Block017.row_sound (94 : Fin 128)) (range289 z hz) (range1519 z hz)

theorem range2271 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2271 (u2271 z) :=
  Exact.Interval.add (Block017.row_sound (95 : Fin 128)) (range138 z hz) (range1517 z hz)

theorem range2272 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2272 (u2272 z) :=
  Exact.Interval.add (Block017.row_sound (96 : Fin 128)) (range139 z hz) (range1519 z hz)

theorem range2273 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2273 (u2273 z) :=
  Exact.Interval.mul (Block017.row_sound (97 : Fin 128)) (range1575 z hz) (range2272 z hz)

theorem range2274 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2274 (u2274 z) :=
  Exact.Interval.mul (Block017.row_sound (98 : Fin 128)) (range2270 z hz) (range2271 z hz)

theorem range2275 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2275 (u2275 z) :=
  Exact.Interval.neg (Block017.row_sound (99 : Fin 128)) (range2274 z hz)

theorem range2276 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2276 (u2276 z) :=
  Exact.Interval.add (Block017.row_sound (100 : Fin 128)) (range2273 z hz) (range2275 z hz)

theorem range2277 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2277 (u2277 z) :=
  Exact.Interval.add (Block017.row_sound (101 : Fin 128)) (range287 z hz) (range1517 z hz)

theorem range2278 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2278 (u2278 z) :=
  Exact.Interval.add (Block017.row_sound (102 : Fin 128)) (range288 z hz) (range1519 z hz)

theorem range2279 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2279 (u2279 z) :=
  Exact.Interval.mul (Block017.row_sound (103 : Fin 128)) (range2277 z hz) (range2270 z hz)

theorem range2280 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2280 (u2280 z) :=
  Exact.Interval.mul (Block017.row_sound (104 : Fin 128)) (range2278 z hz) (range1575 z hz)

theorem range2281 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2281 (u2281 z) :=
  Exact.Interval.neg (Block017.row_sound (105 : Fin 128)) (range2280 z hz)

theorem range2282 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2282 (u2282 z) :=
  Exact.Interval.add (Block017.row_sound (106 : Fin 128)) (range2279 z hz) (range2281 z hz)

theorem range2283 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2283 (u2283 z) :=
  Exact.Interval.mul (Block017.row_sound (107 : Fin 128)) (range2277 z hz) (range2272 z hz)

theorem range2284 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2284 (u2284 z) :=
  Exact.Interval.mul (Block017.row_sound (108 : Fin 128)) (range2278 z hz) (range2271 z hz)

theorem range2285 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2285 (u2285 z) :=
  Exact.Interval.neg (Block017.row_sound (109 : Fin 128)) (range2284 z hz)

theorem range2286 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2286 (u2286 z) :=
  Exact.Interval.add (Block017.row_sound (110 : Fin 128)) (range2283 z hz) (range2285 z hz)

theorem range2287 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2287 (u2287 z) :=
  Exact.Interval.add (Block017.row_sound (111 : Fin 128)) (range138 z hz) (range1001 z hz)

theorem range2288 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2288 (u2288 z) :=
  Exact.Interval.add (Block017.row_sound (112 : Fin 128)) (range139 z hz) (range1003 z hz)

theorem range2289 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2289 (u2289 z) :=
  Exact.Interval.mul (Block017.row_sound (113 : Fin 128)) (range1011 z hz) (range2288 z hz)

theorem range2290 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2290 (u2290 z) :=
  Exact.Interval.mul (Block017.row_sound (114 : Fin 128)) (range1012 z hz) (range2287 z hz)

theorem range2291 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2291 (u2291 z) :=
  Exact.Interval.neg (Block017.row_sound (115 : Fin 128)) (range2290 z hz)

theorem range2292 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2292 (u2292 z) :=
  Exact.Interval.add (Block017.row_sound (116 : Fin 128)) (range2289 z hz) (range2291 z hz)

theorem range2293 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2293 (u2293 z) :=
  Exact.Interval.add (Block017.row_sound (117 : Fin 128)) (range195 z hz) (range613 z hz)

theorem range2294 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2294 (u2294 z) :=
  Exact.Interval.add (Block017.row_sound (118 : Fin 128)) (range196 z hz) (range615 z hz)

theorem range2295 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2295 (u2295 z) :=
  Exact.Interval.add (Block017.row_sound (119 : Fin 128)) (range287 z hz) (range613 z hz)

theorem range2296 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2296 (u2296 z) :=
  Exact.Interval.add (Block017.row_sound (120 : Fin 128)) (range288 z hz) (range615 z hz)

theorem range2297 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2297 (u2297 z) :=
  Exact.Interval.mul (Block017.row_sound (121 : Fin 128)) (range2293 z hz) (range2296 z hz)

theorem range2298 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2298 (u2298 z) :=
  Exact.Interval.mul (Block017.row_sound (122 : Fin 128)) (range2294 z hz) (range2295 z hz)

theorem range2299 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2299 (u2299 z) :=
  Exact.Interval.neg (Block017.row_sound (123 : Fin 128)) (range2298 z hz)

theorem range2300 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2300 (u2300 z) :=
  Exact.Interval.add (Block017.row_sound (124 : Fin 128)) (range2297 z hz) (range2299 z hz)

theorem range2301 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2301 (u2301 z) :=
  Exact.Interval.add (Block017.row_sound (125 : Fin 128)) (range105 z hz) (range613 z hz)

theorem range2302 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2302 (u2302 z) :=
  Exact.Interval.add (Block017.row_sound (126 : Fin 128)) (range120 z hz) (range615 z hz)

theorem range2303 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2303 (u2303 z) :=
  Exact.Interval.mul (Block017.row_sound (127 : Fin 128)) (range2293 z hz) (range2302 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b1001 b1003 b1011 b1012 b1021 b1023 b105 b113 b114 b120 b1304 b1306 b1314 b1315 b132 b1417 b1419 b1427 b1428 b144 b1471 b1472 b1517 b1519 b195 b196 b214 b215 b2224 b2225 b2277 b2278 b2287 b2288 b2293 b2294 b2301 b2302 b2303 b2304 b2305 b2306 b2307 b2308 b2309 b2310 b2311 b2312 b2313 b2314 b2315 b2316 b2317 b2318 b2319 b2320 b2321 b2322 b2323 b2324 b2325 b2326 b2327 b2328 b2329 b2330 b2331 b2332 b2333 b2334 b2335 b2336 b2337 b2338 b2339 b2340 b2341 b2342 b2343 b2344 b2345 b2346 b2347 b2348 b2349 b2350 b2351 b2352 b2353 b2354 b2355 b2356 b2357 b2358 b2359 b2360 b2361 b2362 b2363 b2364 b2365 b2366 b2367 b2368 b2369 b2370 b2371 b2372 b2373 b2374 b2375 b2376 b2377 b2378 b2379 b2380 b2381 b2382 b2383 b2384 b2385 b2386 b2387 b2388 b2389 b2390 b2391 b2392 b2393 b2394 b2395 b2396 b2397 b2398 b2399 b2400 b2401 b2402 b2403 b2404 b2405 b2406 b2407 b2408 b2409 b2410 b2411 b2412 b2413 b2414 b2415 b2416 b2417 b2418 b2419 b2420 b2421 b2422 b2423 b2424 b2425 b2426 b2427 b2428 b2429 b2430 b2431 b278 b282 b285 b286 b450 b451 b613 b615 b617 b618 b945 b955 b965 b972 b981 b983 b991 b992)
open DiskCovering.N27.Upper.Circuit (u2304 u2305 u2306 u2307 u2308 u2309 u2310 u2311 u2312 u2313 u2314 u2315 u2316 u2317 u2318 u2319 u2320 u2321 u2322 u2323 u2324 u2325 u2326 u2327 u2328 u2329 u2330 u2331 u2332 u2333 u2334 u2335 u2336 u2337 u2338 u2339 u2340 u2341 u2342 u2343 u2344 u2345 u2346 u2347 u2348 u2349 u2350 u2351 u2352 u2353 u2354 u2355 u2356 u2357 u2358 u2359 u2360 u2361 u2362 u2363 u2364 u2365 u2366 u2367 u2368 u2369 u2370 u2371 u2372 u2373 u2374 u2375 u2376 u2377 u2378 u2379 u2380 u2381 u2382 u2383 u2384 u2385 u2386 u2387 u2388 u2389 u2390 u2391 u2392 u2393 u2394 u2395 u2396 u2397 u2398 u2399 u2400 u2401 u2402 u2403 u2404 u2405 u2406 u2407 u2408 u2409 u2410 u2411 u2412 u2413 u2414 u2415 u2416 u2417 u2418 u2419 u2420 u2421 u2422 u2423 u2424 u2425 u2426 u2427 u2428 u2429 u2430 u2431)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block018

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .mul b2294 b2301 b2304,
  .neg b2304 b2305,
  .add b2303 b2305 b2306,
  .add b105 b1517 b2307,
  .add b120 b1519 b2308,
  .mul b2277 b2308 b2309,
  .mul b2278 b2307 b2310,
  .neg b2310 b2311,
  .add b2309 b2311 b2312,
  .add b105 b1001 b2313,
  .add b120 b1003 b2314,
  .mul b2287 b2314 b2315,
  .mul b2288 b2313 b2316,
  .neg b2316 b2317,
  .add b2315 b2317 b2318,
  .mul b1011 b2314 b2319,
  .mul b1012 b2313 b2320,
  .neg b2320 b2321,
  .add b2319 b2321 b2322,
  .add b105 b1021 b2323,
  .add b120 b1023 b2324,
  .mul b2224 b2324 b2325,
  .mul b2225 b2323 b2326,
  .neg b2326 b2327,
  .add b2325 b2327 b2328,
  .add b214 b613 b2329,
  .add b215 b615 b2330,
  .mul b2329 b2294 b2331,
  .mul b2330 b2293 b2332,
  .neg b2332 b2333,
  .add b2331 b2333 b2334,
  .mul b2329 b2302 b2335,
  .mul b2330 b2301 b2336,
  .neg b2336 b2337,
  .add b2335 b2337 b2338,
  .add b105 b1417 b2339,
  .add b120 b1419 b2340,
  .mul b1427 b2340 b2341,
  .mul b1428 b2339 b2342,
  .neg b2342 b2343,
  .add b2341 b2343 b2344,
  .mul b617 b2330 b2345,
  .mul b618 b2329 b2346,
  .neg b2346 b2347,
  .add b2345 b2347 b2348,
  .mul b617 b2302 b2349,
  .mul b618 b2301 b2350,
  .neg b2350 b2351,
  .add b2349 b2351 b2352,
  .add b105 b1304 b2353,
  .add b120 b1306 b2354,
  .mul b1314 b2354 b2355,
  .mul b1315 b2353 b2356,
  .neg b2356 b2357,
  .add b2355 b2357 b2358,
  .add b278 b1517 b2359,
  .add b286 b1519 b2360,
  .mul b2359 b2278 b2361,
  .mul b2360 b2277 b2362,
  .neg b2362 b2363,
  .add b2361 b2363 b2364,
  .add b113 b1517 b2365,
  .add b114 b1519 b2366,
  .mul b2359 b2366 b2367,
  .mul b2360 b2365 b2368,
  .neg b2368 b2369,
  .add b2367 b2369 b2370,
  .add b113 b981 b2371,
  .add b114 b983 b2372,
  .mul b991 b2372 b2373,
  .mul b992 b2371 b2374,
  .neg b2374 b2375,
  .add b2373 b2375 b2376,
  .add b113 b1001 b2377,
  .add b114 b1003 b2378,
  .mul b1471 b2378 b2379,
  .mul b1472 b2377 b2380,
  .neg b2380 b2381,
  .add b2379 b2381 b2382,
  .mul b2313 b1472 b2383,
  .mul b2314 b1471 b2384,
  .neg b2384 b2385,
  .add b2383 b2385 b2386,
  .mul b2313 b2378 b2387,
  .mul b2314 b2377 b2388,
  .neg b2388 b2389,
  .add b2387 b2389 b2390,
  .add b195 b450 b2391,
  .neg b120 b2392,
  .add b196 b2392 b2393,
  .add b114 b2392 b2394,
  .mul b2391 b2394 b2395,
  .mul b2393 b451 b2396,
  .neg b2396 b2397,
  .add b2395 b2397 b2398,
  .add b214 b450 b2399,
  .add b215 b2392 b2400,
  .mul b2399 b2393 b2401,
  .mul b2400 b2391 b2402,
  .neg b2402 b2403,
  .add b2401 b2403 b2404,
  .mul b2399 b2394 b2405,
  .mul b2400 b451 b2406,
  .neg b2406 b2407,
  .add b2405 b2407 b2408,
  .add b113 b1417 b2409,
  .add b114 b1419 b2410,
  .mul b1427 b2410 b2411,
  .mul b1428 b2409 b2412,
  .neg b2412 b2413,
  .add b2411 b2413 b2414,
  .add b282 b1517 b2415,
  .add b285 b1519 b2416,
  .mul b2415 b2360 b2417,
  .mul b2416 b2359 b2418,
  .neg b2418 b2419,
  .add b2417 b2419 b2420,
  .add b132 b1517 b2421,
  .add b144 b1519 b2422,
  .mul b2415 b2422 b2423,
  .mul b2416 b2421 b2424,
  .neg b2424 b2425,
  .add b2423 b2425 b2426,
  .add b132 b945 b2427,
  .add b144 b965 b2428,
  .mul b955 b2428 b2429,
  .mul b972 b2427 b2430,
  .neg b2430 b2431]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block018

theorem range2304 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2304 (u2304 z) :=
  Exact.Interval.mul (Block018.row_sound (0 : Fin 128)) (range2294 z hz) (range2301 z hz)

theorem range2305 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2305 (u2305 z) :=
  Exact.Interval.neg (Block018.row_sound (1 : Fin 128)) (range2304 z hz)

theorem range2306 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2306 (u2306 z) :=
  Exact.Interval.add (Block018.row_sound (2 : Fin 128)) (range2303 z hz) (range2305 z hz)

theorem range2307 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2307 (u2307 z) :=
  Exact.Interval.add (Block018.row_sound (3 : Fin 128)) (range105 z hz) (range1517 z hz)

theorem range2308 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2308 (u2308 z) :=
  Exact.Interval.add (Block018.row_sound (4 : Fin 128)) (range120 z hz) (range1519 z hz)

theorem range2309 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2309 (u2309 z) :=
  Exact.Interval.mul (Block018.row_sound (5 : Fin 128)) (range2277 z hz) (range2308 z hz)

theorem range2310 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2310 (u2310 z) :=
  Exact.Interval.mul (Block018.row_sound (6 : Fin 128)) (range2278 z hz) (range2307 z hz)

theorem range2311 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2311 (u2311 z) :=
  Exact.Interval.neg (Block018.row_sound (7 : Fin 128)) (range2310 z hz)

theorem range2312 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2312 (u2312 z) :=
  Exact.Interval.add (Block018.row_sound (8 : Fin 128)) (range2309 z hz) (range2311 z hz)

theorem range2313 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2313 (u2313 z) :=
  Exact.Interval.add (Block018.row_sound (9 : Fin 128)) (range105 z hz) (range1001 z hz)

theorem range2314 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2314 (u2314 z) :=
  Exact.Interval.add (Block018.row_sound (10 : Fin 128)) (range120 z hz) (range1003 z hz)

theorem range2315 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2315 (u2315 z) :=
  Exact.Interval.mul (Block018.row_sound (11 : Fin 128)) (range2287 z hz) (range2314 z hz)

theorem range2316 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2316 (u2316 z) :=
  Exact.Interval.mul (Block018.row_sound (12 : Fin 128)) (range2288 z hz) (range2313 z hz)

theorem range2317 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2317 (u2317 z) :=
  Exact.Interval.neg (Block018.row_sound (13 : Fin 128)) (range2316 z hz)

theorem range2318 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2318 (u2318 z) :=
  Exact.Interval.add (Block018.row_sound (14 : Fin 128)) (range2315 z hz) (range2317 z hz)

theorem range2319 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2319 (u2319 z) :=
  Exact.Interval.mul (Block018.row_sound (15 : Fin 128)) (range1011 z hz) (range2314 z hz)

theorem range2320 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2320 (u2320 z) :=
  Exact.Interval.mul (Block018.row_sound (16 : Fin 128)) (range1012 z hz) (range2313 z hz)

theorem range2321 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2321 (u2321 z) :=
  Exact.Interval.neg (Block018.row_sound (17 : Fin 128)) (range2320 z hz)

theorem range2322 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2322 (u2322 z) :=
  Exact.Interval.add (Block018.row_sound (18 : Fin 128)) (range2319 z hz) (range2321 z hz)

theorem range2323 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2323 (u2323 z) :=
  Exact.Interval.add (Block018.row_sound (19 : Fin 128)) (range105 z hz) (range1021 z hz)

theorem range2324 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2324 (u2324 z) :=
  Exact.Interval.add (Block018.row_sound (20 : Fin 128)) (range120 z hz) (range1023 z hz)

theorem range2325 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2325 (u2325 z) :=
  Exact.Interval.mul (Block018.row_sound (21 : Fin 128)) (range2224 z hz) (range2324 z hz)

theorem range2326 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2326 (u2326 z) :=
  Exact.Interval.mul (Block018.row_sound (22 : Fin 128)) (range2225 z hz) (range2323 z hz)

theorem range2327 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2327 (u2327 z) :=
  Exact.Interval.neg (Block018.row_sound (23 : Fin 128)) (range2326 z hz)

theorem range2328 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2328 (u2328 z) :=
  Exact.Interval.add (Block018.row_sound (24 : Fin 128)) (range2325 z hz) (range2327 z hz)

theorem range2329 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2329 (u2329 z) :=
  Exact.Interval.add (Block018.row_sound (25 : Fin 128)) (range214 z hz) (range613 z hz)

theorem range2330 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2330 (u2330 z) :=
  Exact.Interval.add (Block018.row_sound (26 : Fin 128)) (range215 z hz) (range615 z hz)

theorem range2331 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2331 (u2331 z) :=
  Exact.Interval.mul (Block018.row_sound (27 : Fin 128)) (range2329 z hz) (range2294 z hz)

theorem range2332 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2332 (u2332 z) :=
  Exact.Interval.mul (Block018.row_sound (28 : Fin 128)) (range2330 z hz) (range2293 z hz)

theorem range2333 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2333 (u2333 z) :=
  Exact.Interval.neg (Block018.row_sound (29 : Fin 128)) (range2332 z hz)

theorem range2334 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2334 (u2334 z) :=
  Exact.Interval.add (Block018.row_sound (30 : Fin 128)) (range2331 z hz) (range2333 z hz)

theorem range2335 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2335 (u2335 z) :=
  Exact.Interval.mul (Block018.row_sound (31 : Fin 128)) (range2329 z hz) (range2302 z hz)

theorem range2336 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2336 (u2336 z) :=
  Exact.Interval.mul (Block018.row_sound (32 : Fin 128)) (range2330 z hz) (range2301 z hz)

theorem range2337 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2337 (u2337 z) :=
  Exact.Interval.neg (Block018.row_sound (33 : Fin 128)) (range2336 z hz)

theorem range2338 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2338 (u2338 z) :=
  Exact.Interval.add (Block018.row_sound (34 : Fin 128)) (range2335 z hz) (range2337 z hz)

theorem range2339 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2339 (u2339 z) :=
  Exact.Interval.add (Block018.row_sound (35 : Fin 128)) (range105 z hz) (range1417 z hz)

theorem range2340 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2340 (u2340 z) :=
  Exact.Interval.add (Block018.row_sound (36 : Fin 128)) (range120 z hz) (range1419 z hz)

theorem range2341 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2341 (u2341 z) :=
  Exact.Interval.mul (Block018.row_sound (37 : Fin 128)) (range1427 z hz) (range2340 z hz)

theorem range2342 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2342 (u2342 z) :=
  Exact.Interval.mul (Block018.row_sound (38 : Fin 128)) (range1428 z hz) (range2339 z hz)

theorem range2343 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2343 (u2343 z) :=
  Exact.Interval.neg (Block018.row_sound (39 : Fin 128)) (range2342 z hz)

theorem range2344 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2344 (u2344 z) :=
  Exact.Interval.add (Block018.row_sound (40 : Fin 128)) (range2341 z hz) (range2343 z hz)

theorem range2345 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2345 (u2345 z) :=
  Exact.Interval.mul (Block018.row_sound (41 : Fin 128)) (range617 z hz) (range2330 z hz)

theorem range2346 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2346 (u2346 z) :=
  Exact.Interval.mul (Block018.row_sound (42 : Fin 128)) (range618 z hz) (range2329 z hz)

theorem range2347 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2347 (u2347 z) :=
  Exact.Interval.neg (Block018.row_sound (43 : Fin 128)) (range2346 z hz)

theorem range2348 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2348 (u2348 z) :=
  Exact.Interval.add (Block018.row_sound (44 : Fin 128)) (range2345 z hz) (range2347 z hz)

theorem range2349 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2349 (u2349 z) :=
  Exact.Interval.mul (Block018.row_sound (45 : Fin 128)) (range617 z hz) (range2302 z hz)

theorem range2350 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2350 (u2350 z) :=
  Exact.Interval.mul (Block018.row_sound (46 : Fin 128)) (range618 z hz) (range2301 z hz)

theorem range2351 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2351 (u2351 z) :=
  Exact.Interval.neg (Block018.row_sound (47 : Fin 128)) (range2350 z hz)

theorem range2352 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2352 (u2352 z) :=
  Exact.Interval.add (Block018.row_sound (48 : Fin 128)) (range2349 z hz) (range2351 z hz)

theorem range2353 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2353 (u2353 z) :=
  Exact.Interval.add (Block018.row_sound (49 : Fin 128)) (range105 z hz) (range1304 z hz)

theorem range2354 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2354 (u2354 z) :=
  Exact.Interval.add (Block018.row_sound (50 : Fin 128)) (range120 z hz) (range1306 z hz)

theorem range2355 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2355 (u2355 z) :=
  Exact.Interval.mul (Block018.row_sound (51 : Fin 128)) (range1314 z hz) (range2354 z hz)

theorem range2356 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2356 (u2356 z) :=
  Exact.Interval.mul (Block018.row_sound (52 : Fin 128)) (range1315 z hz) (range2353 z hz)

theorem range2357 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2357 (u2357 z) :=
  Exact.Interval.neg (Block018.row_sound (53 : Fin 128)) (range2356 z hz)

theorem range2358 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2358 (u2358 z) :=
  Exact.Interval.add (Block018.row_sound (54 : Fin 128)) (range2355 z hz) (range2357 z hz)

theorem range2359 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2359 (u2359 z) :=
  Exact.Interval.add (Block018.row_sound (55 : Fin 128)) (range278 z hz) (range1517 z hz)

theorem range2360 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2360 (u2360 z) :=
  Exact.Interval.add (Block018.row_sound (56 : Fin 128)) (range286 z hz) (range1519 z hz)

theorem range2361 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2361 (u2361 z) :=
  Exact.Interval.mul (Block018.row_sound (57 : Fin 128)) (range2359 z hz) (range2278 z hz)

theorem range2362 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2362 (u2362 z) :=
  Exact.Interval.mul (Block018.row_sound (58 : Fin 128)) (range2360 z hz) (range2277 z hz)

theorem range2363 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2363 (u2363 z) :=
  Exact.Interval.neg (Block018.row_sound (59 : Fin 128)) (range2362 z hz)

theorem range2364 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2364 (u2364 z) :=
  Exact.Interval.add (Block018.row_sound (60 : Fin 128)) (range2361 z hz) (range2363 z hz)

theorem range2365 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2365 (u2365 z) :=
  Exact.Interval.add (Block018.row_sound (61 : Fin 128)) (range113 z hz) (range1517 z hz)

theorem range2366 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2366 (u2366 z) :=
  Exact.Interval.add (Block018.row_sound (62 : Fin 128)) (range114 z hz) (range1519 z hz)

theorem range2367 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2367 (u2367 z) :=
  Exact.Interval.mul (Block018.row_sound (63 : Fin 128)) (range2359 z hz) (range2366 z hz)

theorem range2368 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2368 (u2368 z) :=
  Exact.Interval.mul (Block018.row_sound (64 : Fin 128)) (range2360 z hz) (range2365 z hz)

theorem range2369 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2369 (u2369 z) :=
  Exact.Interval.neg (Block018.row_sound (65 : Fin 128)) (range2368 z hz)

theorem range2370 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2370 (u2370 z) :=
  Exact.Interval.add (Block018.row_sound (66 : Fin 128)) (range2367 z hz) (range2369 z hz)

theorem range2371 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2371 (u2371 z) :=
  Exact.Interval.add (Block018.row_sound (67 : Fin 128)) (range113 z hz) (range981 z hz)

theorem range2372 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2372 (u2372 z) :=
  Exact.Interval.add (Block018.row_sound (68 : Fin 128)) (range114 z hz) (range983 z hz)

theorem range2373 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2373 (u2373 z) :=
  Exact.Interval.mul (Block018.row_sound (69 : Fin 128)) (range991 z hz) (range2372 z hz)

theorem range2374 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2374 (u2374 z) :=
  Exact.Interval.mul (Block018.row_sound (70 : Fin 128)) (range992 z hz) (range2371 z hz)

theorem range2375 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2375 (u2375 z) :=
  Exact.Interval.neg (Block018.row_sound (71 : Fin 128)) (range2374 z hz)

theorem range2376 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2376 (u2376 z) :=
  Exact.Interval.add (Block018.row_sound (72 : Fin 128)) (range2373 z hz) (range2375 z hz)

theorem range2377 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2377 (u2377 z) :=
  Exact.Interval.add (Block018.row_sound (73 : Fin 128)) (range113 z hz) (range1001 z hz)

theorem range2378 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2378 (u2378 z) :=
  Exact.Interval.add (Block018.row_sound (74 : Fin 128)) (range114 z hz) (range1003 z hz)

theorem range2379 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2379 (u2379 z) :=
  Exact.Interval.mul (Block018.row_sound (75 : Fin 128)) (range1471 z hz) (range2378 z hz)

theorem range2380 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2380 (u2380 z) :=
  Exact.Interval.mul (Block018.row_sound (76 : Fin 128)) (range1472 z hz) (range2377 z hz)

theorem range2381 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2381 (u2381 z) :=
  Exact.Interval.neg (Block018.row_sound (77 : Fin 128)) (range2380 z hz)

theorem range2382 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2382 (u2382 z) :=
  Exact.Interval.add (Block018.row_sound (78 : Fin 128)) (range2379 z hz) (range2381 z hz)

theorem range2383 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2383 (u2383 z) :=
  Exact.Interval.mul (Block018.row_sound (79 : Fin 128)) (range2313 z hz) (range1472 z hz)

theorem range2384 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2384 (u2384 z) :=
  Exact.Interval.mul (Block018.row_sound (80 : Fin 128)) (range2314 z hz) (range1471 z hz)

theorem range2385 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2385 (u2385 z) :=
  Exact.Interval.neg (Block018.row_sound (81 : Fin 128)) (range2384 z hz)

theorem range2386 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2386 (u2386 z) :=
  Exact.Interval.add (Block018.row_sound (82 : Fin 128)) (range2383 z hz) (range2385 z hz)

theorem range2387 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2387 (u2387 z) :=
  Exact.Interval.mul (Block018.row_sound (83 : Fin 128)) (range2313 z hz) (range2378 z hz)

theorem range2388 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2388 (u2388 z) :=
  Exact.Interval.mul (Block018.row_sound (84 : Fin 128)) (range2314 z hz) (range2377 z hz)

theorem range2389 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2389 (u2389 z) :=
  Exact.Interval.neg (Block018.row_sound (85 : Fin 128)) (range2388 z hz)

theorem range2390 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2390 (u2390 z) :=
  Exact.Interval.add (Block018.row_sound (86 : Fin 128)) (range2387 z hz) (range2389 z hz)

theorem range2391 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2391 (u2391 z) :=
  Exact.Interval.add (Block018.row_sound (87 : Fin 128)) (range195 z hz) (range450 z hz)

theorem range2392 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2392 (u2392 z) :=
  Exact.Interval.neg (Block018.row_sound (88 : Fin 128)) (range120 z hz)

theorem range2393 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2393 (u2393 z) :=
  Exact.Interval.add (Block018.row_sound (89 : Fin 128)) (range196 z hz) (range2392 z hz)

theorem range2394 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2394 (u2394 z) :=
  Exact.Interval.add (Block018.row_sound (90 : Fin 128)) (range114 z hz) (range2392 z hz)

theorem range2395 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2395 (u2395 z) :=
  Exact.Interval.mul (Block018.row_sound (91 : Fin 128)) (range2391 z hz) (range2394 z hz)

theorem range2396 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2396 (u2396 z) :=
  Exact.Interval.mul (Block018.row_sound (92 : Fin 128)) (range2393 z hz) (range451 z hz)

theorem range2397 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2397 (u2397 z) :=
  Exact.Interval.neg (Block018.row_sound (93 : Fin 128)) (range2396 z hz)

theorem range2398 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2398 (u2398 z) :=
  Exact.Interval.add (Block018.row_sound (94 : Fin 128)) (range2395 z hz) (range2397 z hz)

theorem range2399 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2399 (u2399 z) :=
  Exact.Interval.add (Block018.row_sound (95 : Fin 128)) (range214 z hz) (range450 z hz)

theorem range2400 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2400 (u2400 z) :=
  Exact.Interval.add (Block018.row_sound (96 : Fin 128)) (range215 z hz) (range2392 z hz)

theorem range2401 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2401 (u2401 z) :=
  Exact.Interval.mul (Block018.row_sound (97 : Fin 128)) (range2399 z hz) (range2393 z hz)

theorem range2402 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2402 (u2402 z) :=
  Exact.Interval.mul (Block018.row_sound (98 : Fin 128)) (range2400 z hz) (range2391 z hz)

theorem range2403 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2403 (u2403 z) :=
  Exact.Interval.neg (Block018.row_sound (99 : Fin 128)) (range2402 z hz)

theorem range2404 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2404 (u2404 z) :=
  Exact.Interval.add (Block018.row_sound (100 : Fin 128)) (range2401 z hz) (range2403 z hz)

theorem range2405 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2405 (u2405 z) :=
  Exact.Interval.mul (Block018.row_sound (101 : Fin 128)) (range2399 z hz) (range2394 z hz)

theorem range2406 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2406 (u2406 z) :=
  Exact.Interval.mul (Block018.row_sound (102 : Fin 128)) (range2400 z hz) (range451 z hz)

theorem range2407 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2407 (u2407 z) :=
  Exact.Interval.neg (Block018.row_sound (103 : Fin 128)) (range2406 z hz)

theorem range2408 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2408 (u2408 z) :=
  Exact.Interval.add (Block018.row_sound (104 : Fin 128)) (range2405 z hz) (range2407 z hz)

theorem range2409 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2409 (u2409 z) :=
  Exact.Interval.add (Block018.row_sound (105 : Fin 128)) (range113 z hz) (range1417 z hz)

theorem range2410 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2410 (u2410 z) :=
  Exact.Interval.add (Block018.row_sound (106 : Fin 128)) (range114 z hz) (range1419 z hz)

theorem range2411 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2411 (u2411 z) :=
  Exact.Interval.mul (Block018.row_sound (107 : Fin 128)) (range1427 z hz) (range2410 z hz)

theorem range2412 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2412 (u2412 z) :=
  Exact.Interval.mul (Block018.row_sound (108 : Fin 128)) (range1428 z hz) (range2409 z hz)

theorem range2413 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2413 (u2413 z) :=
  Exact.Interval.neg (Block018.row_sound (109 : Fin 128)) (range2412 z hz)

theorem range2414 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2414 (u2414 z) :=
  Exact.Interval.add (Block018.row_sound (110 : Fin 128)) (range2411 z hz) (range2413 z hz)

theorem range2415 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2415 (u2415 z) :=
  Exact.Interval.add (Block018.row_sound (111 : Fin 128)) (range282 z hz) (range1517 z hz)

theorem range2416 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2416 (u2416 z) :=
  Exact.Interval.add (Block018.row_sound (112 : Fin 128)) (range285 z hz) (range1519 z hz)

theorem range2417 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2417 (u2417 z) :=
  Exact.Interval.mul (Block018.row_sound (113 : Fin 128)) (range2415 z hz) (range2360 z hz)

theorem range2418 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2418 (u2418 z) :=
  Exact.Interval.mul (Block018.row_sound (114 : Fin 128)) (range2416 z hz) (range2359 z hz)

theorem range2419 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2419 (u2419 z) :=
  Exact.Interval.neg (Block018.row_sound (115 : Fin 128)) (range2418 z hz)

theorem range2420 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2420 (u2420 z) :=
  Exact.Interval.add (Block018.row_sound (116 : Fin 128)) (range2417 z hz) (range2419 z hz)

theorem range2421 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2421 (u2421 z) :=
  Exact.Interval.add (Block018.row_sound (117 : Fin 128)) (range132 z hz) (range1517 z hz)

theorem range2422 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2422 (u2422 z) :=
  Exact.Interval.add (Block018.row_sound (118 : Fin 128)) (range144 z hz) (range1519 z hz)

theorem range2423 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2423 (u2423 z) :=
  Exact.Interval.mul (Block018.row_sound (119 : Fin 128)) (range2415 z hz) (range2422 z hz)

theorem range2424 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2424 (u2424 z) :=
  Exact.Interval.mul (Block018.row_sound (120 : Fin 128)) (range2416 z hz) (range2421 z hz)

theorem range2425 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2425 (u2425 z) :=
  Exact.Interval.neg (Block018.row_sound (121 : Fin 128)) (range2424 z hz)

theorem range2426 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2426 (u2426 z) :=
  Exact.Interval.add (Block018.row_sound (122 : Fin 128)) (range2423 z hz) (range2425 z hz)

theorem range2427 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2427 (u2427 z) :=
  Exact.Interval.add (Block018.row_sound (123 : Fin 128)) (range132 z hz) (range945 z hz)

theorem range2428 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2428 (u2428 z) :=
  Exact.Interval.add (Block018.row_sound (124 : Fin 128)) (range144 z hz) (range965 z hz)

theorem range2429 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2429 (u2429 z) :=
  Exact.Interval.mul (Block018.row_sound (125 : Fin 128)) (range955 z hz) (range2428 z hz)

theorem range2430 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2430 (u2430 z) :=
  Exact.Interval.mul (Block018.row_sound (126 : Fin 128)) (range972 z hz) (range2427 z hz)

theorem range2431 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2431 (u2431 z) :=
  Exact.Interval.neg (Block018.row_sound (127 : Fin 128)) (range2430 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b1032 b132 b136 b1371 b1433 b1439 b144 b1445 b1462 b148 b1517 b1519 b152 b1521 b1522 b1529 b1536 b1573 b1581 b1582 b1652 b1653 b1684 b1686 b195 b196 b200 b2371 b2372 b2415 b2416 b2421 b2422 b2427 b2428 b2429 b2431 b2432 b2433 b2434 b2435 b2436 b2437 b2438 b2439 b2440 b2441 b2442 b2443 b2444 b2445 b2446 b2447 b2448 b2449 b2450 b2451 b2452 b2453 b2454 b2455 b2456 b2457 b2458 b2459 b2460 b2461 b2462 b2463 b2464 b2465 b2466 b2467 b2468 b2469 b2470 b2471 b2472 b2473 b2474 b2475 b2476 b2477 b2478 b2479 b2480 b2481 b2482 b2483 b2484 b2485 b2486 b2487 b2488 b2489 b2490 b2491 b2492 b2493 b2494 b2495 b2496 b2497 b2498 b2499 b2500 b2501 b2502 b2503 b2504 b2505 b2506 b2507 b2508 b2509 b2510 b2511 b2512 b2513 b2514 b2515 b2516 b2517 b2518 b2519 b2520 b2521 b2522 b2523 b2524 b2525 b2526 b2527 b2528 b2529 b2530 b2531 b2532 b2533 b2534 b2535 b2536 b2537 b2538 b2539 b2540 b2541 b2542 b2543 b2544 b2545 b2546 b2547 b2548 b2549 b2550 b2551 b2552 b2553 b2554 b2555 b2556 b2557 b2558 b2559 b278 b280 b282 b284 b285 b501 b504 b576 b578 b945 b946 b947 b948 b965 b981 b983)
open DiskCovering.N27.Upper.Circuit (u2432 u2433 u2434 u2435 u2436 u2437 u2438 u2439 u2440 u2441 u2442 u2443 u2444 u2445 u2446 u2447 u2448 u2449 u2450 u2451 u2452 u2453 u2454 u2455 u2456 u2457 u2458 u2459 u2460 u2461 u2462 u2463 u2464 u2465 u2466 u2467 u2468 u2469 u2470 u2471 u2472 u2473 u2474 u2475 u2476 u2477 u2478 u2479 u2480 u2481 u2482 u2483 u2484 u2485 u2486 u2487 u2488 u2489 u2490 u2491 u2492 u2493 u2494 u2495 u2496 u2497 u2498 u2499 u2500 u2501 u2502 u2503 u2504 u2505 u2506 u2507 u2508 u2509 u2510 u2511 u2512 u2513 u2514 u2515 u2516 u2517 u2518 u2519 u2520 u2521 u2522 u2523 u2524 u2525 u2526 u2527 u2528 u2529 u2530 u2531 u2532 u2533 u2534 u2535 u2536 u2537 u2538 u2539 u2540 u2541 u2542 u2543 u2544 u2545 u2546 u2547 u2548 u2549 u2550 u2551 u2552 u2553 u2554 u2555 u2556 u2557 u2558 u2559)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block019

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add b2429 b2431 b2432,
  .add b132 b981 b2433,
  .add b144 b983 b2434,
  .mul b1433 b2434 b2435,
  .mul b1462 b2433 b2436,
  .neg b2436 b2437,
  .add b2435 b2437 b2438,
  .mul b2371 b1462 b2439,
  .mul b2372 b1433 b2440,
  .neg b2440 b2441,
  .add b2439 b2441 b2442,
  .mul b2371 b2434 b2443,
  .mul b2372 b2433 b2444,
  .neg b2444 b2445,
  .add b2443 b2445 b2446,
  .add b195 b576 b2447,
  .add b196 b578 b2448,
  .add b132 b576 b2449,
  .add b144 b578 b2450,
  .mul b2447 b2450 b2451,
  .mul b2448 b2449 b2452,
  .neg b2452 b2453,
  .add b2451 b2453 b2454,
  .mul b1521 b2416 b2455,
  .mul b1522 b2415 b2456,
  .neg b2456 b2457,
  .add b2455 b2457 b2458,
  .mul b1521 b2422 b2459,
  .mul b1522 b2421 b2460,
  .neg b2460 b2461,
  .add b2459 b2461 b2462,
  .add b285 b1573 b2463,
  .add b144 b1573 b2464,
  .mul b2415 b2464 b2465,
  .mul b2463 b2421 b2466,
  .neg b2466 b2467,
  .add b2465 b2467 b2468,
  .add b284 b1573 b2469,
  .mul b2415 b2463 b2470,
  .mul b2469 b2415 b2471,
  .neg b2471 b2472,
  .add b2470 b2472 b2473,
  .add b148 b1517 b2474,
  .add b152 b1573 b2475,
  .mul b2415 b2475 b2476,
  .mul b2469 b2474 b2477,
  .neg b2477 b2478,
  .add b2476 b2478 b2479,
  .add b148 b945 b2480,
  .add b152 b947 b2481,
  .mul b946 b2481 b2482,
  .mul b948 b2480 b2483,
  .neg b2483 b2484,
  .add b2482 b2484 b2485,
  .add b152 b965 b2486,
  .mul b1439 b2486 b2487,
  .mul b1536 b2480 b2488,
  .neg b2488 b2489,
  .add b2487 b2489 b2490,
  .mul b2427 b1536 b2491,
  .mul b2428 b1439 b2492,
  .neg b2492 b2493,
  .add b2491 b2493 b2494,
  .mul b2427 b2486 b2495,
  .mul b2428 b2480 b2496,
  .neg b2496 b2497,
  .add b2495 b2497 b2498,
  .neg b144 b2499,
  .add b200 b2499 b2500,
  .add b152 b2499 b2501,
  .mul b504 b2501 b2502,
  .mul b2500 b501 b2503,
  .neg b2503 b2504,
  .add b2502 b2504 b2505,
  .add b196 b2499 b2506,
  .mul b504 b2500 b2507,
  .mul b2506 b504 b2508,
  .neg b2508 b2509,
  .add b2507 b2509 b2510,
  .mul b2506 b501 b2511,
  .neg b2511 b2512,
  .add b2502 b2512 b2513,
  .add b152 b1519 b2514,
  .mul b1521 b2514 b2515,
  .mul b1522 b2474 b2516,
  .neg b2516 b2517,
  .add b2515 b2517 b2518,
  .add b278 b1684 b2519,
  .add b280 b1686 b2520,
  .add b282 b1684 b2521,
  .add b284 b1686 b2522,
  .mul b2519 b2522 b2523,
  .mul b2520 b2521 b2524,
  .neg b2524 b2525,
  .add b2523 b2525 b2526,
  .add b132 b1684 b2527,
  .add b136 b1686 b2528,
  .mul b2519 b2528 b2529,
  .mul b2520 b2527 b2530,
  .neg b2530 b2531,
  .add b2529 b2531 b2532,
  .add b136 b1032 b2533,
  .mul b1371 b2533 b2534,
  .mul b1445 b2433 b2535,
  .neg b2535 b2536,
  .add b2534 b2536 b2537,
  .add b136 b947 b2538,
  .mul b1652 b2538 b2539,
  .mul b1653 b2427 b2540,
  .neg b2540 b2541,
  .add b2539 b2541 b2542,
  .mul b1439 b2538 b2543,
  .mul b1529 b2427 b2544,
  .neg b2544 b2545,
  .add b2543 b2545 b2546,
  .add b136 b1573 b2547,
  .mul b1581 b2547 b2548,
  .mul b1582 b2421 b2549,
  .neg b2549 b2550,
  .add b2548 b2550 b2551,
  .mul b2480 b1529 b2552,
  .mul b2481 b1439 b2553,
  .neg b2553 b2554,
  .add b2552 b2554 b2555,
  .mul b2480 b2538 b2556,
  .mul b2481 b2427 b2557,
  .neg b2557 b2558,
  .add b2556 b2558 b2559]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block019

theorem range2432 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2432 (u2432 z) :=
  Exact.Interval.add (Block019.row_sound (0 : Fin 128)) (range2429 z hz) (range2431 z hz)

theorem range2433 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2433 (u2433 z) :=
  Exact.Interval.add (Block019.row_sound (1 : Fin 128)) (range132 z hz) (range981 z hz)

theorem range2434 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2434 (u2434 z) :=
  Exact.Interval.add (Block019.row_sound (2 : Fin 128)) (range144 z hz) (range983 z hz)

theorem range2435 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2435 (u2435 z) :=
  Exact.Interval.mul (Block019.row_sound (3 : Fin 128)) (range1433 z hz) (range2434 z hz)

theorem range2436 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2436 (u2436 z) :=
  Exact.Interval.mul (Block019.row_sound (4 : Fin 128)) (range1462 z hz) (range2433 z hz)

theorem range2437 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2437 (u2437 z) :=
  Exact.Interval.neg (Block019.row_sound (5 : Fin 128)) (range2436 z hz)

theorem range2438 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2438 (u2438 z) :=
  Exact.Interval.add (Block019.row_sound (6 : Fin 128)) (range2435 z hz) (range2437 z hz)

theorem range2439 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2439 (u2439 z) :=
  Exact.Interval.mul (Block019.row_sound (7 : Fin 128)) (range2371 z hz) (range1462 z hz)

theorem range2440 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2440 (u2440 z) :=
  Exact.Interval.mul (Block019.row_sound (8 : Fin 128)) (range2372 z hz) (range1433 z hz)

theorem range2441 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2441 (u2441 z) :=
  Exact.Interval.neg (Block019.row_sound (9 : Fin 128)) (range2440 z hz)

theorem range2442 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2442 (u2442 z) :=
  Exact.Interval.add (Block019.row_sound (10 : Fin 128)) (range2439 z hz) (range2441 z hz)

theorem range2443 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2443 (u2443 z) :=
  Exact.Interval.mul (Block019.row_sound (11 : Fin 128)) (range2371 z hz) (range2434 z hz)

theorem range2444 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2444 (u2444 z) :=
  Exact.Interval.mul (Block019.row_sound (12 : Fin 128)) (range2372 z hz) (range2433 z hz)

theorem range2445 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2445 (u2445 z) :=
  Exact.Interval.neg (Block019.row_sound (13 : Fin 128)) (range2444 z hz)

theorem range2446 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2446 (u2446 z) :=
  Exact.Interval.add (Block019.row_sound (14 : Fin 128)) (range2443 z hz) (range2445 z hz)

theorem range2447 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2447 (u2447 z) :=
  Exact.Interval.add (Block019.row_sound (15 : Fin 128)) (range195 z hz) (range576 z hz)

theorem range2448 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2448 (u2448 z) :=
  Exact.Interval.add (Block019.row_sound (16 : Fin 128)) (range196 z hz) (range578 z hz)

theorem range2449 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2449 (u2449 z) :=
  Exact.Interval.add (Block019.row_sound (17 : Fin 128)) (range132 z hz) (range576 z hz)

theorem range2450 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2450 (u2450 z) :=
  Exact.Interval.add (Block019.row_sound (18 : Fin 128)) (range144 z hz) (range578 z hz)

theorem range2451 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2451 (u2451 z) :=
  Exact.Interval.mul (Block019.row_sound (19 : Fin 128)) (range2447 z hz) (range2450 z hz)

theorem range2452 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2452 (u2452 z) :=
  Exact.Interval.mul (Block019.row_sound (20 : Fin 128)) (range2448 z hz) (range2449 z hz)

theorem range2453 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2453 (u2453 z) :=
  Exact.Interval.neg (Block019.row_sound (21 : Fin 128)) (range2452 z hz)

theorem range2454 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2454 (u2454 z) :=
  Exact.Interval.add (Block019.row_sound (22 : Fin 128)) (range2451 z hz) (range2453 z hz)

theorem range2455 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2455 (u2455 z) :=
  Exact.Interval.mul (Block019.row_sound (23 : Fin 128)) (range1521 z hz) (range2416 z hz)

theorem range2456 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2456 (u2456 z) :=
  Exact.Interval.mul (Block019.row_sound (24 : Fin 128)) (range1522 z hz) (range2415 z hz)

theorem range2457 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2457 (u2457 z) :=
  Exact.Interval.neg (Block019.row_sound (25 : Fin 128)) (range2456 z hz)

theorem range2458 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2458 (u2458 z) :=
  Exact.Interval.add (Block019.row_sound (26 : Fin 128)) (range2455 z hz) (range2457 z hz)

theorem range2459 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2459 (u2459 z) :=
  Exact.Interval.mul (Block019.row_sound (27 : Fin 128)) (range1521 z hz) (range2422 z hz)

theorem range2460 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2460 (u2460 z) :=
  Exact.Interval.mul (Block019.row_sound (28 : Fin 128)) (range1522 z hz) (range2421 z hz)

theorem range2461 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2461 (u2461 z) :=
  Exact.Interval.neg (Block019.row_sound (29 : Fin 128)) (range2460 z hz)

theorem range2462 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2462 (u2462 z) :=
  Exact.Interval.add (Block019.row_sound (30 : Fin 128)) (range2459 z hz) (range2461 z hz)

theorem range2463 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2463 (u2463 z) :=
  Exact.Interval.add (Block019.row_sound (31 : Fin 128)) (range285 z hz) (range1573 z hz)

theorem range2464 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2464 (u2464 z) :=
  Exact.Interval.add (Block019.row_sound (32 : Fin 128)) (range144 z hz) (range1573 z hz)

theorem range2465 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2465 (u2465 z) :=
  Exact.Interval.mul (Block019.row_sound (33 : Fin 128)) (range2415 z hz) (range2464 z hz)

theorem range2466 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2466 (u2466 z) :=
  Exact.Interval.mul (Block019.row_sound (34 : Fin 128)) (range2463 z hz) (range2421 z hz)

theorem range2467 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2467 (u2467 z) :=
  Exact.Interval.neg (Block019.row_sound (35 : Fin 128)) (range2466 z hz)

theorem range2468 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2468 (u2468 z) :=
  Exact.Interval.add (Block019.row_sound (36 : Fin 128)) (range2465 z hz) (range2467 z hz)

theorem range2469 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2469 (u2469 z) :=
  Exact.Interval.add (Block019.row_sound (37 : Fin 128)) (range284 z hz) (range1573 z hz)

theorem range2470 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2470 (u2470 z) :=
  Exact.Interval.mul (Block019.row_sound (38 : Fin 128)) (range2415 z hz) (range2463 z hz)

theorem range2471 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2471 (u2471 z) :=
  Exact.Interval.mul (Block019.row_sound (39 : Fin 128)) (range2469 z hz) (range2415 z hz)

theorem range2472 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2472 (u2472 z) :=
  Exact.Interval.neg (Block019.row_sound (40 : Fin 128)) (range2471 z hz)

theorem range2473 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2473 (u2473 z) :=
  Exact.Interval.add (Block019.row_sound (41 : Fin 128)) (range2470 z hz) (range2472 z hz)

theorem range2474 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2474 (u2474 z) :=
  Exact.Interval.add (Block019.row_sound (42 : Fin 128)) (range148 z hz) (range1517 z hz)

theorem range2475 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2475 (u2475 z) :=
  Exact.Interval.add (Block019.row_sound (43 : Fin 128)) (range152 z hz) (range1573 z hz)

theorem range2476 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2476 (u2476 z) :=
  Exact.Interval.mul (Block019.row_sound (44 : Fin 128)) (range2415 z hz) (range2475 z hz)

theorem range2477 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2477 (u2477 z) :=
  Exact.Interval.mul (Block019.row_sound (45 : Fin 128)) (range2469 z hz) (range2474 z hz)

theorem range2478 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2478 (u2478 z) :=
  Exact.Interval.neg (Block019.row_sound (46 : Fin 128)) (range2477 z hz)

theorem range2479 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2479 (u2479 z) :=
  Exact.Interval.add (Block019.row_sound (47 : Fin 128)) (range2476 z hz) (range2478 z hz)

theorem range2480 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2480 (u2480 z) :=
  Exact.Interval.add (Block019.row_sound (48 : Fin 128)) (range148 z hz) (range945 z hz)

theorem range2481 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2481 (u2481 z) :=
  Exact.Interval.add (Block019.row_sound (49 : Fin 128)) (range152 z hz) (range947 z hz)

theorem range2482 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2482 (u2482 z) :=
  Exact.Interval.mul (Block019.row_sound (50 : Fin 128)) (range946 z hz) (range2481 z hz)

theorem range2483 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2483 (u2483 z) :=
  Exact.Interval.mul (Block019.row_sound (51 : Fin 128)) (range948 z hz) (range2480 z hz)

theorem range2484 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2484 (u2484 z) :=
  Exact.Interval.neg (Block019.row_sound (52 : Fin 128)) (range2483 z hz)

theorem range2485 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2485 (u2485 z) :=
  Exact.Interval.add (Block019.row_sound (53 : Fin 128)) (range2482 z hz) (range2484 z hz)

theorem range2486 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2486 (u2486 z) :=
  Exact.Interval.add (Block019.row_sound (54 : Fin 128)) (range152 z hz) (range965 z hz)

theorem range2487 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2487 (u2487 z) :=
  Exact.Interval.mul (Block019.row_sound (55 : Fin 128)) (range1439 z hz) (range2486 z hz)

theorem range2488 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2488 (u2488 z) :=
  Exact.Interval.mul (Block019.row_sound (56 : Fin 128)) (range1536 z hz) (range2480 z hz)

theorem range2489 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2489 (u2489 z) :=
  Exact.Interval.neg (Block019.row_sound (57 : Fin 128)) (range2488 z hz)

theorem range2490 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2490 (u2490 z) :=
  Exact.Interval.add (Block019.row_sound (58 : Fin 128)) (range2487 z hz) (range2489 z hz)

theorem range2491 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2491 (u2491 z) :=
  Exact.Interval.mul (Block019.row_sound (59 : Fin 128)) (range2427 z hz) (range1536 z hz)

theorem range2492 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2492 (u2492 z) :=
  Exact.Interval.mul (Block019.row_sound (60 : Fin 128)) (range2428 z hz) (range1439 z hz)

theorem range2493 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2493 (u2493 z) :=
  Exact.Interval.neg (Block019.row_sound (61 : Fin 128)) (range2492 z hz)

theorem range2494 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2494 (u2494 z) :=
  Exact.Interval.add (Block019.row_sound (62 : Fin 128)) (range2491 z hz) (range2493 z hz)

theorem range2495 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2495 (u2495 z) :=
  Exact.Interval.mul (Block019.row_sound (63 : Fin 128)) (range2427 z hz) (range2486 z hz)

theorem range2496 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2496 (u2496 z) :=
  Exact.Interval.mul (Block019.row_sound (64 : Fin 128)) (range2428 z hz) (range2480 z hz)

theorem range2497 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2497 (u2497 z) :=
  Exact.Interval.neg (Block019.row_sound (65 : Fin 128)) (range2496 z hz)

theorem range2498 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2498 (u2498 z) :=
  Exact.Interval.add (Block019.row_sound (66 : Fin 128)) (range2495 z hz) (range2497 z hz)

theorem range2499 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2499 (u2499 z) :=
  Exact.Interval.neg (Block019.row_sound (67 : Fin 128)) (range144 z hz)

theorem range2500 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2500 (u2500 z) :=
  Exact.Interval.add (Block019.row_sound (68 : Fin 128)) (range200 z hz) (range2499 z hz)

theorem range2501 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2501 (u2501 z) :=
  Exact.Interval.add (Block019.row_sound (69 : Fin 128)) (range152 z hz) (range2499 z hz)

theorem range2502 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2502 (u2502 z) :=
  Exact.Interval.mul (Block019.row_sound (70 : Fin 128)) (range504 z hz) (range2501 z hz)

theorem range2503 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2503 (u2503 z) :=
  Exact.Interval.mul (Block019.row_sound (71 : Fin 128)) (range2500 z hz) (range501 z hz)

theorem range2504 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2504 (u2504 z) :=
  Exact.Interval.neg (Block019.row_sound (72 : Fin 128)) (range2503 z hz)

theorem range2505 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2505 (u2505 z) :=
  Exact.Interval.add (Block019.row_sound (73 : Fin 128)) (range2502 z hz) (range2504 z hz)

theorem range2506 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2506 (u2506 z) :=
  Exact.Interval.add (Block019.row_sound (74 : Fin 128)) (range196 z hz) (range2499 z hz)

theorem range2507 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2507 (u2507 z) :=
  Exact.Interval.mul (Block019.row_sound (75 : Fin 128)) (range504 z hz) (range2500 z hz)

theorem range2508 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2508 (u2508 z) :=
  Exact.Interval.mul (Block019.row_sound (76 : Fin 128)) (range2506 z hz) (range504 z hz)

theorem range2509 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2509 (u2509 z) :=
  Exact.Interval.neg (Block019.row_sound (77 : Fin 128)) (range2508 z hz)

theorem range2510 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2510 (u2510 z) :=
  Exact.Interval.add (Block019.row_sound (78 : Fin 128)) (range2507 z hz) (range2509 z hz)

theorem range2511 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2511 (u2511 z) :=
  Exact.Interval.mul (Block019.row_sound (79 : Fin 128)) (range2506 z hz) (range501 z hz)

theorem range2512 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2512 (u2512 z) :=
  Exact.Interval.neg (Block019.row_sound (80 : Fin 128)) (range2511 z hz)

theorem range2513 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2513 (u2513 z) :=
  Exact.Interval.add (Block019.row_sound (81 : Fin 128)) (range2502 z hz) (range2512 z hz)

theorem range2514 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2514 (u2514 z) :=
  Exact.Interval.add (Block019.row_sound (82 : Fin 128)) (range152 z hz) (range1519 z hz)

theorem range2515 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2515 (u2515 z) :=
  Exact.Interval.mul (Block019.row_sound (83 : Fin 128)) (range1521 z hz) (range2514 z hz)

theorem range2516 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2516 (u2516 z) :=
  Exact.Interval.mul (Block019.row_sound (84 : Fin 128)) (range1522 z hz) (range2474 z hz)

theorem range2517 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2517 (u2517 z) :=
  Exact.Interval.neg (Block019.row_sound (85 : Fin 128)) (range2516 z hz)

theorem range2518 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2518 (u2518 z) :=
  Exact.Interval.add (Block019.row_sound (86 : Fin 128)) (range2515 z hz) (range2517 z hz)

theorem range2519 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2519 (u2519 z) :=
  Exact.Interval.add (Block019.row_sound (87 : Fin 128)) (range278 z hz) (range1684 z hz)

theorem range2520 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2520 (u2520 z) :=
  Exact.Interval.add (Block019.row_sound (88 : Fin 128)) (range280 z hz) (range1686 z hz)

theorem range2521 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2521 (u2521 z) :=
  Exact.Interval.add (Block019.row_sound (89 : Fin 128)) (range282 z hz) (range1684 z hz)

theorem range2522 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2522 (u2522 z) :=
  Exact.Interval.add (Block019.row_sound (90 : Fin 128)) (range284 z hz) (range1686 z hz)

theorem range2523 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2523 (u2523 z) :=
  Exact.Interval.mul (Block019.row_sound (91 : Fin 128)) (range2519 z hz) (range2522 z hz)

theorem range2524 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2524 (u2524 z) :=
  Exact.Interval.mul (Block019.row_sound (92 : Fin 128)) (range2520 z hz) (range2521 z hz)

theorem range2525 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2525 (u2525 z) :=
  Exact.Interval.neg (Block019.row_sound (93 : Fin 128)) (range2524 z hz)

theorem range2526 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2526 (u2526 z) :=
  Exact.Interval.add (Block019.row_sound (94 : Fin 128)) (range2523 z hz) (range2525 z hz)

theorem range2527 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2527 (u2527 z) :=
  Exact.Interval.add (Block019.row_sound (95 : Fin 128)) (range132 z hz) (range1684 z hz)

theorem range2528 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2528 (u2528 z) :=
  Exact.Interval.add (Block019.row_sound (96 : Fin 128)) (range136 z hz) (range1686 z hz)

theorem range2529 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2529 (u2529 z) :=
  Exact.Interval.mul (Block019.row_sound (97 : Fin 128)) (range2519 z hz) (range2528 z hz)

theorem range2530 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2530 (u2530 z) :=
  Exact.Interval.mul (Block019.row_sound (98 : Fin 128)) (range2520 z hz) (range2527 z hz)

theorem range2531 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2531 (u2531 z) :=
  Exact.Interval.neg (Block019.row_sound (99 : Fin 128)) (range2530 z hz)

theorem range2532 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2532 (u2532 z) :=
  Exact.Interval.add (Block019.row_sound (100 : Fin 128)) (range2529 z hz) (range2531 z hz)

theorem range2533 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2533 (u2533 z) :=
  Exact.Interval.add (Block019.row_sound (101 : Fin 128)) (range136 z hz) (range1032 z hz)

theorem range2534 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2534 (u2534 z) :=
  Exact.Interval.mul (Block019.row_sound (102 : Fin 128)) (range1371 z hz) (range2533 z hz)

theorem range2535 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2535 (u2535 z) :=
  Exact.Interval.mul (Block019.row_sound (103 : Fin 128)) (range1445 z hz) (range2433 z hz)

theorem range2536 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2536 (u2536 z) :=
  Exact.Interval.neg (Block019.row_sound (104 : Fin 128)) (range2535 z hz)

theorem range2537 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2537 (u2537 z) :=
  Exact.Interval.add (Block019.row_sound (105 : Fin 128)) (range2534 z hz) (range2536 z hz)

theorem range2538 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2538 (u2538 z) :=
  Exact.Interval.add (Block019.row_sound (106 : Fin 128)) (range136 z hz) (range947 z hz)

theorem range2539 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2539 (u2539 z) :=
  Exact.Interval.mul (Block019.row_sound (107 : Fin 128)) (range1652 z hz) (range2538 z hz)

theorem range2540 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2540 (u2540 z) :=
  Exact.Interval.mul (Block019.row_sound (108 : Fin 128)) (range1653 z hz) (range2427 z hz)

theorem range2541 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2541 (u2541 z) :=
  Exact.Interval.neg (Block019.row_sound (109 : Fin 128)) (range2540 z hz)

theorem range2542 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2542 (u2542 z) :=
  Exact.Interval.add (Block019.row_sound (110 : Fin 128)) (range2539 z hz) (range2541 z hz)

theorem range2543 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2543 (u2543 z) :=
  Exact.Interval.mul (Block019.row_sound (111 : Fin 128)) (range1439 z hz) (range2538 z hz)

theorem range2544 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2544 (u2544 z) :=
  Exact.Interval.mul (Block019.row_sound (112 : Fin 128)) (range1529 z hz) (range2427 z hz)

theorem range2545 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2545 (u2545 z) :=
  Exact.Interval.neg (Block019.row_sound (113 : Fin 128)) (range2544 z hz)

theorem range2546 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2546 (u2546 z) :=
  Exact.Interval.add (Block019.row_sound (114 : Fin 128)) (range2543 z hz) (range2545 z hz)

theorem range2547 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2547 (u2547 z) :=
  Exact.Interval.add (Block019.row_sound (115 : Fin 128)) (range136 z hz) (range1573 z hz)

theorem range2548 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2548 (u2548 z) :=
  Exact.Interval.mul (Block019.row_sound (116 : Fin 128)) (range1581 z hz) (range2547 z hz)

theorem range2549 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2549 (u2549 z) :=
  Exact.Interval.mul (Block019.row_sound (117 : Fin 128)) (range1582 z hz) (range2421 z hz)

theorem range2550 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2550 (u2550 z) :=
  Exact.Interval.neg (Block019.row_sound (118 : Fin 128)) (range2549 z hz)

theorem range2551 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2551 (u2551 z) :=
  Exact.Interval.add (Block019.row_sound (119 : Fin 128)) (range2548 z hz) (range2550 z hz)

theorem range2552 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2552 (u2552 z) :=
  Exact.Interval.mul (Block019.row_sound (120 : Fin 128)) (range2480 z hz) (range1529 z hz)

theorem range2553 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2553 (u2553 z) :=
  Exact.Interval.mul (Block019.row_sound (121 : Fin 128)) (range2481 z hz) (range1439 z hz)

theorem range2554 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2554 (u2554 z) :=
  Exact.Interval.neg (Block019.row_sound (122 : Fin 128)) (range2553 z hz)

theorem range2555 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2555 (u2555 z) :=
  Exact.Interval.add (Block019.row_sound (123 : Fin 128)) (range2552 z hz) (range2554 z hz)

theorem range2556 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2556 (u2556 z) :=
  Exact.Interval.mul (Block019.row_sound (124 : Fin 128)) (range2480 z hz) (range2538 z hz)

theorem range2557 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2557 (u2557 z) :=
  Exact.Interval.mul (Block019.row_sound (125 : Fin 128)) (range2481 z hz) (range2427 z hz)

theorem range2558 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2558 (u2558 z) :=
  Exact.Interval.neg (Block019.row_sound (126 : Fin 128)) (range2557 z hz)

theorem range2559 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2559 (u2559 z) :=
  Exact.Interval.add (Block019.row_sound (127 : Fin 128)) (range2556 z hz) (range2558 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b1032 b1049 b105 b1055 b1057 b1080 b110 b113 b119 b1273 b1282 b1288 b1289 b1304 b1305 b1308 b132 b136 b1387 b1573 b1581 b1582 b1684 b1685 b1686 b1688 b1695 b1782 b189 b193 b200 b210 b213 b2323 b2353 b2365 b2371 b2433 b2519 b2520 b2527 b2528 b2533 b2560 b2561 b2562 b2563 b2564 b2565 b2566 b2567 b2568 b2569 b2570 b2571 b2572 b2573 b2574 b2575 b2576 b2577 b2578 b2579 b2580 b2581 b2582 b2583 b2584 b2585 b2586 b2587 b2588 b2589 b2590 b2591 b2592 b2593 b2594 b2595 b2596 b2597 b2598 b2599 b2600 b2601 b2602 b2603 b2604 b2605 b2606 b2607 b2608 b2609 b2610 b2611 b2612 b2613 b2614 b2615 b2616 b2617 b2618 b2619 b2620 b2621 b2622 b2623 b2624 b2625 b2626 b2627 b2628 b2629 b2630 b2631 b2632 b2633 b2634 b2635 b2636 b2637 b2638 b2639 b2640 b2641 b2642 b2643 b2644 b2645 b2646 b2647 b2648 b2649 b2650 b2651 b2652 b2653 b2654 b2655 b2656 b2657 b2658 b2659 b2660 b2661 b2662 b2663 b2664 b2665 b2666 b2667 b2668 b2669 b2670 b2671 b2672 b2673 b2674 b2675 b2676 b2677 b2678 b2679 b2680 b2681 b2682 b2683 b2684 b2685 b2686 b2687 b270 b273 b276 b280 b500 b502 b504 b505 b535 b536 b538)
open DiskCovering.N27.Upper.Circuit (u2560 u2561 u2562 u2563 u2564 u2565 u2566 u2567 u2568 u2569 u2570 u2571 u2572 u2573 u2574 u2575 u2576 u2577 u2578 u2579 u2580 u2581 u2582 u2583 u2584 u2585 u2586 u2587 u2588 u2589 u2590 u2591 u2592 u2593 u2594 u2595 u2596 u2597 u2598 u2599 u2600 u2601 u2602 u2603 u2604 u2605 u2606 u2607 u2608 u2609 u2610 u2611 u2612 u2613 u2614 u2615 u2616 u2617 u2618 u2619 u2620 u2621 u2622 u2623 u2624 u2625 u2626 u2627 u2628 u2629 u2630 u2631 u2632 u2633 u2634 u2635 u2636 u2637 u2638 u2639 u2640 u2641 u2642 u2643 u2644 u2645 u2646 u2647 u2648 u2649 u2650 u2651 u2652 u2653 u2654 u2655 u2656 u2657 u2658 u2659 u2660 u2661 u2662 u2663 u2664 u2665 u2666 u2667 u2668 u2669 u2670 u2671 u2672 u2673 u2674 u2675 u2676 u2677 u2678 u2679 u2680 u2681 u2682 u2683 u2684 u2685 u2686 u2687)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block020

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add b200 b536 b2560,
  .add b136 b536 b2561,
  .mul b538 b2561 b2562,
  .mul b2560 b535 b2563,
  .neg b2563 b2564,
  .add b2562 b2564 b2565,
  .mul b1685 b2520 b2566,
  .mul b1688 b2519 b2567,
  .neg b2567 b2568,
  .add b2566 b2568 b2569,
  .mul b1685 b2528 b2570,
  .mul b1688 b2527 b2571,
  .neg b2571 b2572,
  .add b2570 b2572 b2573,
  .add b280 b1782 b2574,
  .add b132 b1304 b2575,
  .add b136 b1782 b2576,
  .mul b1305 b2576 b2577,
  .mul b2574 b2575 b2578,
  .neg b2578 b2579,
  .add b2577 b2579 b2580,
  .add b276 b1782 b2581,
  .mul b1387 b2574 b2582,
  .mul b2581 b1305 b2583,
  .neg b2583 b2584,
  .add b2582 b2584 b2585,
  .mul b1387 b2576 b2586,
  .mul b2581 b2575 b2587,
  .neg b2587 b2588,
  .add b2586 b2588 b2589,
  .add b132 b1055 b2590,
  .add b136 b1057 b2591,
  .mul b1288 b2591 b2592,
  .mul b1289 b2590 b2593,
  .neg b2593 b2594,
  .add b2592 b2594 b2595,
  .add b189 b500 b2596,
  .add b193 b502 b2597,
  .add b273 b500 b2598,
  .add b276 b502 b2599,
  .mul b2596 b2599 b2600,
  .mul b2597 b2598 b2601,
  .neg b2601 b2602,
  .add b2600 b2602 b2603,
  .add b113 b500 b2604,
  .add b119 b502 b2605,
  .mul b2596 b2605 b2606,
  .mul b2597 b2604 b2607,
  .neg b2607 b2608,
  .add b2606 b2608 b2609,
  .add b113 b1304 b2610,
  .add b119 b1782 b2611,
  .mul b1387 b2611 b2612,
  .mul b2581 b2610 b2613,
  .neg b2613 b2614,
  .add b2612 b2614 b2615,
  .add b113 b1055 b2616,
  .add b119 b1057 b2617,
  .mul b2590 b2617 b2618,
  .mul b2591 b2616 b2619,
  .neg b2619 b2620,
  .add b2618 b2620 b2621,
  .mul b1288 b2617 b2622,
  .mul b1289 b2616 b2623,
  .neg b2623 b2624,
  .add b2622 b2624 b2625,
  .add b119 b1032 b2626,
  .mul b2433 b2626 b2627,
  .mul b2533 b2371 b2628,
  .neg b2628 b2629,
  .add b2627 b2629 b2630,
  .add b210 b500 b2631,
  .add b213 b502 b2632,
  .mul b2631 b2597 b2633,
  .mul b2632 b2596 b2634,
  .neg b2634 b2635,
  .add b2633 b2635 b2636,
  .mul b2631 b2605 b2637,
  .mul b2632 b2604 b2638,
  .neg b2638 b2639,
  .add b2637 b2639 b2640,
  .add b113 b1684 b2641,
  .add b119 b1686 b2642,
  .mul b1685 b2642 b2643,
  .mul b1688 b2641 b2644,
  .neg b2644 b2645,
  .add b2643 b2645 b2646,
  .mul b504 b2632 b2647,
  .mul b505 b2631 b2648,
  .neg b2648 b2649,
  .add b2647 b2649 b2650,
  .mul b504 b2605 b2651,
  .mul b505 b2604 b2652,
  .neg b2652 b2653,
  .add b2651 b2653 b2654,
  .add b119 b1573 b2655,
  .mul b1581 b2655 b2656,
  .mul b1582 b2365 b2657,
  .neg b2657 b2658,
  .add b2656 b2658 b2659,
  .add b270 b1782 b2660,
  .mul b1308 b2581 b2661,
  .mul b2660 b1387 b2662,
  .neg b2662 b2663,
  .add b2661 b2663 b2664,
  .add b110 b1782 b2665,
  .mul b1308 b2665 b2666,
  .mul b2660 b2353 b2667,
  .neg b2667 b2668,
  .add b2666 b2668 b2669,
  .add b110 b1080 b2670,
  .mul b1049 b2670 b2671,
  .mul b1273 b2323 b2672,
  .neg b2672 b2673,
  .add b2671 b2673 b2674,
  .add b105 b1055 b2675,
  .add b110 b1057 b2676,
  .mul b1282 b2676 b2677,
  .mul b1695 b2675 b2678,
  .neg b2678 b2679,
  .add b2677 b2679 b2680,
  .mul b2616 b1695 b2681,
  .mul b2617 b1282 b2682,
  .neg b2682 b2683,
  .add b2681 b2683 b2684,
  .mul b2616 b2676 b2685,
  .mul b2617 b2675 b2686,
  .neg b2686 b2687]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block020

theorem range2560 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2560 (u2560 z) :=
  Exact.Interval.add (Block020.row_sound (0 : Fin 128)) (range200 z hz) (range536 z hz)

theorem range2561 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2561 (u2561 z) :=
  Exact.Interval.add (Block020.row_sound (1 : Fin 128)) (range136 z hz) (range536 z hz)

theorem range2562 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2562 (u2562 z) :=
  Exact.Interval.mul (Block020.row_sound (2 : Fin 128)) (range538 z hz) (range2561 z hz)

theorem range2563 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2563 (u2563 z) :=
  Exact.Interval.mul (Block020.row_sound (3 : Fin 128)) (range2560 z hz) (range535 z hz)

theorem range2564 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2564 (u2564 z) :=
  Exact.Interval.neg (Block020.row_sound (4 : Fin 128)) (range2563 z hz)

theorem range2565 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2565 (u2565 z) :=
  Exact.Interval.add (Block020.row_sound (5 : Fin 128)) (range2562 z hz) (range2564 z hz)

theorem range2566 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2566 (u2566 z) :=
  Exact.Interval.mul (Block020.row_sound (6 : Fin 128)) (range1685 z hz) (range2520 z hz)

theorem range2567 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2567 (u2567 z) :=
  Exact.Interval.mul (Block020.row_sound (7 : Fin 128)) (range1688 z hz) (range2519 z hz)

theorem range2568 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2568 (u2568 z) :=
  Exact.Interval.neg (Block020.row_sound (8 : Fin 128)) (range2567 z hz)

theorem range2569 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2569 (u2569 z) :=
  Exact.Interval.add (Block020.row_sound (9 : Fin 128)) (range2566 z hz) (range2568 z hz)

theorem range2570 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2570 (u2570 z) :=
  Exact.Interval.mul (Block020.row_sound (10 : Fin 128)) (range1685 z hz) (range2528 z hz)

theorem range2571 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2571 (u2571 z) :=
  Exact.Interval.mul (Block020.row_sound (11 : Fin 128)) (range1688 z hz) (range2527 z hz)

theorem range2572 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2572 (u2572 z) :=
  Exact.Interval.neg (Block020.row_sound (12 : Fin 128)) (range2571 z hz)

theorem range2573 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2573 (u2573 z) :=
  Exact.Interval.add (Block020.row_sound (13 : Fin 128)) (range2570 z hz) (range2572 z hz)

theorem range2574 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2574 (u2574 z) :=
  Exact.Interval.add (Block020.row_sound (14 : Fin 128)) (range280 z hz) (range1782 z hz)

theorem range2575 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2575 (u2575 z) :=
  Exact.Interval.add (Block020.row_sound (15 : Fin 128)) (range132 z hz) (range1304 z hz)

theorem range2576 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2576 (u2576 z) :=
  Exact.Interval.add (Block020.row_sound (16 : Fin 128)) (range136 z hz) (range1782 z hz)

theorem range2577 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2577 (u2577 z) :=
  Exact.Interval.mul (Block020.row_sound (17 : Fin 128)) (range1305 z hz) (range2576 z hz)

theorem range2578 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2578 (u2578 z) :=
  Exact.Interval.mul (Block020.row_sound (18 : Fin 128)) (range2574 z hz) (range2575 z hz)

theorem range2579 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2579 (u2579 z) :=
  Exact.Interval.neg (Block020.row_sound (19 : Fin 128)) (range2578 z hz)

theorem range2580 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2580 (u2580 z) :=
  Exact.Interval.add (Block020.row_sound (20 : Fin 128)) (range2577 z hz) (range2579 z hz)

theorem range2581 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2581 (u2581 z) :=
  Exact.Interval.add (Block020.row_sound (21 : Fin 128)) (range276 z hz) (range1782 z hz)

theorem range2582 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2582 (u2582 z) :=
  Exact.Interval.mul (Block020.row_sound (22 : Fin 128)) (range1387 z hz) (range2574 z hz)

theorem range2583 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2583 (u2583 z) :=
  Exact.Interval.mul (Block020.row_sound (23 : Fin 128)) (range2581 z hz) (range1305 z hz)

theorem range2584 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2584 (u2584 z) :=
  Exact.Interval.neg (Block020.row_sound (24 : Fin 128)) (range2583 z hz)

theorem range2585 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2585 (u2585 z) :=
  Exact.Interval.add (Block020.row_sound (25 : Fin 128)) (range2582 z hz) (range2584 z hz)

theorem range2586 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2586 (u2586 z) :=
  Exact.Interval.mul (Block020.row_sound (26 : Fin 128)) (range1387 z hz) (range2576 z hz)

theorem range2587 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2587 (u2587 z) :=
  Exact.Interval.mul (Block020.row_sound (27 : Fin 128)) (range2581 z hz) (range2575 z hz)

theorem range2588 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2588 (u2588 z) :=
  Exact.Interval.neg (Block020.row_sound (28 : Fin 128)) (range2587 z hz)

theorem range2589 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2589 (u2589 z) :=
  Exact.Interval.add (Block020.row_sound (29 : Fin 128)) (range2586 z hz) (range2588 z hz)

theorem range2590 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2590 (u2590 z) :=
  Exact.Interval.add (Block020.row_sound (30 : Fin 128)) (range132 z hz) (range1055 z hz)

theorem range2591 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2591 (u2591 z) :=
  Exact.Interval.add (Block020.row_sound (31 : Fin 128)) (range136 z hz) (range1057 z hz)

theorem range2592 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2592 (u2592 z) :=
  Exact.Interval.mul (Block020.row_sound (32 : Fin 128)) (range1288 z hz) (range2591 z hz)

theorem range2593 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2593 (u2593 z) :=
  Exact.Interval.mul (Block020.row_sound (33 : Fin 128)) (range1289 z hz) (range2590 z hz)

theorem range2594 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2594 (u2594 z) :=
  Exact.Interval.neg (Block020.row_sound (34 : Fin 128)) (range2593 z hz)

theorem range2595 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2595 (u2595 z) :=
  Exact.Interval.add (Block020.row_sound (35 : Fin 128)) (range2592 z hz) (range2594 z hz)

theorem range2596 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2596 (u2596 z) :=
  Exact.Interval.add (Block020.row_sound (36 : Fin 128)) (range189 z hz) (range500 z hz)

theorem range2597 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2597 (u2597 z) :=
  Exact.Interval.add (Block020.row_sound (37 : Fin 128)) (range193 z hz) (range502 z hz)

theorem range2598 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2598 (u2598 z) :=
  Exact.Interval.add (Block020.row_sound (38 : Fin 128)) (range273 z hz) (range500 z hz)

theorem range2599 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2599 (u2599 z) :=
  Exact.Interval.add (Block020.row_sound (39 : Fin 128)) (range276 z hz) (range502 z hz)

theorem range2600 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2600 (u2600 z) :=
  Exact.Interval.mul (Block020.row_sound (40 : Fin 128)) (range2596 z hz) (range2599 z hz)

theorem range2601 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2601 (u2601 z) :=
  Exact.Interval.mul (Block020.row_sound (41 : Fin 128)) (range2597 z hz) (range2598 z hz)

theorem range2602 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2602 (u2602 z) :=
  Exact.Interval.neg (Block020.row_sound (42 : Fin 128)) (range2601 z hz)

theorem range2603 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2603 (u2603 z) :=
  Exact.Interval.add (Block020.row_sound (43 : Fin 128)) (range2600 z hz) (range2602 z hz)

theorem range2604 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2604 (u2604 z) :=
  Exact.Interval.add (Block020.row_sound (44 : Fin 128)) (range113 z hz) (range500 z hz)

theorem range2605 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2605 (u2605 z) :=
  Exact.Interval.add (Block020.row_sound (45 : Fin 128)) (range119 z hz) (range502 z hz)

theorem range2606 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2606 (u2606 z) :=
  Exact.Interval.mul (Block020.row_sound (46 : Fin 128)) (range2596 z hz) (range2605 z hz)

theorem range2607 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2607 (u2607 z) :=
  Exact.Interval.mul (Block020.row_sound (47 : Fin 128)) (range2597 z hz) (range2604 z hz)

theorem range2608 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2608 (u2608 z) :=
  Exact.Interval.neg (Block020.row_sound (48 : Fin 128)) (range2607 z hz)

theorem range2609 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2609 (u2609 z) :=
  Exact.Interval.add (Block020.row_sound (49 : Fin 128)) (range2606 z hz) (range2608 z hz)

theorem range2610 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2610 (u2610 z) :=
  Exact.Interval.add (Block020.row_sound (50 : Fin 128)) (range113 z hz) (range1304 z hz)

theorem range2611 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2611 (u2611 z) :=
  Exact.Interval.add (Block020.row_sound (51 : Fin 128)) (range119 z hz) (range1782 z hz)

theorem range2612 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2612 (u2612 z) :=
  Exact.Interval.mul (Block020.row_sound (52 : Fin 128)) (range1387 z hz) (range2611 z hz)

theorem range2613 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2613 (u2613 z) :=
  Exact.Interval.mul (Block020.row_sound (53 : Fin 128)) (range2581 z hz) (range2610 z hz)

theorem range2614 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2614 (u2614 z) :=
  Exact.Interval.neg (Block020.row_sound (54 : Fin 128)) (range2613 z hz)

theorem range2615 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2615 (u2615 z) :=
  Exact.Interval.add (Block020.row_sound (55 : Fin 128)) (range2612 z hz) (range2614 z hz)

theorem range2616 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2616 (u2616 z) :=
  Exact.Interval.add (Block020.row_sound (56 : Fin 128)) (range113 z hz) (range1055 z hz)

theorem range2617 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2617 (u2617 z) :=
  Exact.Interval.add (Block020.row_sound (57 : Fin 128)) (range119 z hz) (range1057 z hz)

theorem range2618 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2618 (u2618 z) :=
  Exact.Interval.mul (Block020.row_sound (58 : Fin 128)) (range2590 z hz) (range2617 z hz)

theorem range2619 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2619 (u2619 z) :=
  Exact.Interval.mul (Block020.row_sound (59 : Fin 128)) (range2591 z hz) (range2616 z hz)

theorem range2620 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2620 (u2620 z) :=
  Exact.Interval.neg (Block020.row_sound (60 : Fin 128)) (range2619 z hz)

theorem range2621 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2621 (u2621 z) :=
  Exact.Interval.add (Block020.row_sound (61 : Fin 128)) (range2618 z hz) (range2620 z hz)

theorem range2622 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2622 (u2622 z) :=
  Exact.Interval.mul (Block020.row_sound (62 : Fin 128)) (range1288 z hz) (range2617 z hz)

theorem range2623 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2623 (u2623 z) :=
  Exact.Interval.mul (Block020.row_sound (63 : Fin 128)) (range1289 z hz) (range2616 z hz)

theorem range2624 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2624 (u2624 z) :=
  Exact.Interval.neg (Block020.row_sound (64 : Fin 128)) (range2623 z hz)

theorem range2625 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2625 (u2625 z) :=
  Exact.Interval.add (Block020.row_sound (65 : Fin 128)) (range2622 z hz) (range2624 z hz)

theorem range2626 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2626 (u2626 z) :=
  Exact.Interval.add (Block020.row_sound (66 : Fin 128)) (range119 z hz) (range1032 z hz)

theorem range2627 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2627 (u2627 z) :=
  Exact.Interval.mul (Block020.row_sound (67 : Fin 128)) (range2433 z hz) (range2626 z hz)

theorem range2628 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2628 (u2628 z) :=
  Exact.Interval.mul (Block020.row_sound (68 : Fin 128)) (range2533 z hz) (range2371 z hz)

theorem range2629 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2629 (u2629 z) :=
  Exact.Interval.neg (Block020.row_sound (69 : Fin 128)) (range2628 z hz)

theorem range2630 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2630 (u2630 z) :=
  Exact.Interval.add (Block020.row_sound (70 : Fin 128)) (range2627 z hz) (range2629 z hz)

theorem range2631 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2631 (u2631 z) :=
  Exact.Interval.add (Block020.row_sound (71 : Fin 128)) (range210 z hz) (range500 z hz)

theorem range2632 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2632 (u2632 z) :=
  Exact.Interval.add (Block020.row_sound (72 : Fin 128)) (range213 z hz) (range502 z hz)

theorem range2633 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2633 (u2633 z) :=
  Exact.Interval.mul (Block020.row_sound (73 : Fin 128)) (range2631 z hz) (range2597 z hz)

theorem range2634 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2634 (u2634 z) :=
  Exact.Interval.mul (Block020.row_sound (74 : Fin 128)) (range2632 z hz) (range2596 z hz)

theorem range2635 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2635 (u2635 z) :=
  Exact.Interval.neg (Block020.row_sound (75 : Fin 128)) (range2634 z hz)

theorem range2636 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2636 (u2636 z) :=
  Exact.Interval.add (Block020.row_sound (76 : Fin 128)) (range2633 z hz) (range2635 z hz)

theorem range2637 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2637 (u2637 z) :=
  Exact.Interval.mul (Block020.row_sound (77 : Fin 128)) (range2631 z hz) (range2605 z hz)

theorem range2638 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2638 (u2638 z) :=
  Exact.Interval.mul (Block020.row_sound (78 : Fin 128)) (range2632 z hz) (range2604 z hz)

theorem range2639 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2639 (u2639 z) :=
  Exact.Interval.neg (Block020.row_sound (79 : Fin 128)) (range2638 z hz)

theorem range2640 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2640 (u2640 z) :=
  Exact.Interval.add (Block020.row_sound (80 : Fin 128)) (range2637 z hz) (range2639 z hz)

theorem range2641 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2641 (u2641 z) :=
  Exact.Interval.add (Block020.row_sound (81 : Fin 128)) (range113 z hz) (range1684 z hz)

theorem range2642 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2642 (u2642 z) :=
  Exact.Interval.add (Block020.row_sound (82 : Fin 128)) (range119 z hz) (range1686 z hz)

theorem range2643 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2643 (u2643 z) :=
  Exact.Interval.mul (Block020.row_sound (83 : Fin 128)) (range1685 z hz) (range2642 z hz)

theorem range2644 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2644 (u2644 z) :=
  Exact.Interval.mul (Block020.row_sound (84 : Fin 128)) (range1688 z hz) (range2641 z hz)

theorem range2645 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2645 (u2645 z) :=
  Exact.Interval.neg (Block020.row_sound (85 : Fin 128)) (range2644 z hz)

theorem range2646 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2646 (u2646 z) :=
  Exact.Interval.add (Block020.row_sound (86 : Fin 128)) (range2643 z hz) (range2645 z hz)

theorem range2647 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2647 (u2647 z) :=
  Exact.Interval.mul (Block020.row_sound (87 : Fin 128)) (range504 z hz) (range2632 z hz)

theorem range2648 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2648 (u2648 z) :=
  Exact.Interval.mul (Block020.row_sound (88 : Fin 128)) (range505 z hz) (range2631 z hz)

theorem range2649 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2649 (u2649 z) :=
  Exact.Interval.neg (Block020.row_sound (89 : Fin 128)) (range2648 z hz)

theorem range2650 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2650 (u2650 z) :=
  Exact.Interval.add (Block020.row_sound (90 : Fin 128)) (range2647 z hz) (range2649 z hz)

theorem range2651 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2651 (u2651 z) :=
  Exact.Interval.mul (Block020.row_sound (91 : Fin 128)) (range504 z hz) (range2605 z hz)

theorem range2652 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2652 (u2652 z) :=
  Exact.Interval.mul (Block020.row_sound (92 : Fin 128)) (range505 z hz) (range2604 z hz)

theorem range2653 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2653 (u2653 z) :=
  Exact.Interval.neg (Block020.row_sound (93 : Fin 128)) (range2652 z hz)

theorem range2654 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2654 (u2654 z) :=
  Exact.Interval.add (Block020.row_sound (94 : Fin 128)) (range2651 z hz) (range2653 z hz)

theorem range2655 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2655 (u2655 z) :=
  Exact.Interval.add (Block020.row_sound (95 : Fin 128)) (range119 z hz) (range1573 z hz)

theorem range2656 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2656 (u2656 z) :=
  Exact.Interval.mul (Block020.row_sound (96 : Fin 128)) (range1581 z hz) (range2655 z hz)

theorem range2657 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2657 (u2657 z) :=
  Exact.Interval.mul (Block020.row_sound (97 : Fin 128)) (range1582 z hz) (range2365 z hz)

theorem range2658 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2658 (u2658 z) :=
  Exact.Interval.neg (Block020.row_sound (98 : Fin 128)) (range2657 z hz)

theorem range2659 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2659 (u2659 z) :=
  Exact.Interval.add (Block020.row_sound (99 : Fin 128)) (range2656 z hz) (range2658 z hz)

theorem range2660 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2660 (u2660 z) :=
  Exact.Interval.add (Block020.row_sound (100 : Fin 128)) (range270 z hz) (range1782 z hz)

theorem range2661 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2661 (u2661 z) :=
  Exact.Interval.mul (Block020.row_sound (101 : Fin 128)) (range1308 z hz) (range2581 z hz)

theorem range2662 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2662 (u2662 z) :=
  Exact.Interval.mul (Block020.row_sound (102 : Fin 128)) (range2660 z hz) (range1387 z hz)

theorem range2663 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2663 (u2663 z) :=
  Exact.Interval.neg (Block020.row_sound (103 : Fin 128)) (range2662 z hz)

theorem range2664 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2664 (u2664 z) :=
  Exact.Interval.add (Block020.row_sound (104 : Fin 128)) (range2661 z hz) (range2663 z hz)

theorem range2665 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2665 (u2665 z) :=
  Exact.Interval.add (Block020.row_sound (105 : Fin 128)) (range110 z hz) (range1782 z hz)

theorem range2666 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2666 (u2666 z) :=
  Exact.Interval.mul (Block020.row_sound (106 : Fin 128)) (range1308 z hz) (range2665 z hz)

theorem range2667 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2667 (u2667 z) :=
  Exact.Interval.mul (Block020.row_sound (107 : Fin 128)) (range2660 z hz) (range2353 z hz)

theorem range2668 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2668 (u2668 z) :=
  Exact.Interval.neg (Block020.row_sound (108 : Fin 128)) (range2667 z hz)

theorem range2669 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2669 (u2669 z) :=
  Exact.Interval.add (Block020.row_sound (109 : Fin 128)) (range2666 z hz) (range2668 z hz)

theorem range2670 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2670 (u2670 z) :=
  Exact.Interval.add (Block020.row_sound (110 : Fin 128)) (range110 z hz) (range1080 z hz)

theorem range2671 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2671 (u2671 z) :=
  Exact.Interval.mul (Block020.row_sound (111 : Fin 128)) (range1049 z hz) (range2670 z hz)

theorem range2672 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2672 (u2672 z) :=
  Exact.Interval.mul (Block020.row_sound (112 : Fin 128)) (range1273 z hz) (range2323 z hz)

theorem range2673 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2673 (u2673 z) :=
  Exact.Interval.neg (Block020.row_sound (113 : Fin 128)) (range2672 z hz)

theorem range2674 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2674 (u2674 z) :=
  Exact.Interval.add (Block020.row_sound (114 : Fin 128)) (range2671 z hz) (range2673 z hz)

theorem range2675 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2675 (u2675 z) :=
  Exact.Interval.add (Block020.row_sound (115 : Fin 128)) (range105 z hz) (range1055 z hz)

theorem range2676 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2676 (u2676 z) :=
  Exact.Interval.add (Block020.row_sound (116 : Fin 128)) (range110 z hz) (range1057 z hz)

theorem range2677 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2677 (u2677 z) :=
  Exact.Interval.mul (Block020.row_sound (117 : Fin 128)) (range1282 z hz) (range2676 z hz)

theorem range2678 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2678 (u2678 z) :=
  Exact.Interval.mul (Block020.row_sound (118 : Fin 128)) (range1695 z hz) (range2675 z hz)

theorem range2679 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2679 (u2679 z) :=
  Exact.Interval.neg (Block020.row_sound (119 : Fin 128)) (range2678 z hz)

theorem range2680 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2680 (u2680 z) :=
  Exact.Interval.add (Block020.row_sound (120 : Fin 128)) (range2677 z hz) (range2679 z hz)

theorem range2681 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2681 (u2681 z) :=
  Exact.Interval.mul (Block020.row_sound (121 : Fin 128)) (range2616 z hz) (range1695 z hz)

theorem range2682 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2682 (u2682 z) :=
  Exact.Interval.mul (Block020.row_sound (122 : Fin 128)) (range2617 z hz) (range1282 z hz)

theorem range2683 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2683 (u2683 z) :=
  Exact.Interval.neg (Block020.row_sound (123 : Fin 128)) (range2682 z hz)

theorem range2684 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2684 (u2684 z) :=
  Exact.Interval.add (Block020.row_sound (124 : Fin 128)) (range2681 z hz) (range2683 z hz)

theorem range2685 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2685 (u2685 z) :=
  Exact.Interval.mul (Block020.row_sound (125 : Fin 128)) (range2616 z hz) (range2676 z hz)

theorem range2686 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2686 (u2686 z) :=
  Exact.Interval.mul (Block020.row_sound (126 : Fin 128)) (range2617 z hz) (range2675 z hz)

theorem range2687 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2687 (u2687 z) :=
  Exact.Interval.neg (Block020.row_sound (127 : Fin 128)) (range2686 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b105 b1080 b110 b1111 b1131 b1135 b1161 b1162 b1177 b1185 b119 b1198 b1260 b1304 b1308 b138 b143 b162 b163 b1658 b1673 b1684 b1685 b1686 b1688 b1741 b1753 b1754 b1782 b1784 b1805 b1807 b181 b189 b193 b198 b210 b213 b2224 b2230 b2240 b2323 b250 b254 b258 b262 b2660 b2670 b2685 b2687 b2688 b2689 b2690 b2691 b2692 b2693 b2694 b2695 b2696 b2697 b2698 b2699 b2700 b2701 b2702 b2703 b2704 b2705 b2706 b2707 b2708 b2709 b2710 b2711 b2712 b2713 b2714 b2715 b2716 b2717 b2718 b2719 b2720 b2721 b2722 b2723 b2724 b2725 b2726 b2727 b2728 b2729 b2730 b2731 b2732 b2733 b2734 b2735 b2736 b2737 b2738 b2739 b2740 b2741 b2742 b2743 b2744 b2745 b2746 b2747 b2748 b2749 b2750 b2751 b2752 b2753 b2754 b2755 b2756 b2757 b2758 b2759 b2760 b2761 b2762 b2763 b2764 b2765 b2766 b2767 b2768 b2769 b2770 b2771 b2772 b2773 b2774 b2775 b2776 b2777 b2778 b2779 b2780 b2781 b2782 b2783 b2784 b2785 b2786 b2787 b2788 b2789 b2790 b2791 b2792 b2793 b2794 b2795 b2796 b2797 b2798 b2799 b2800 b2801 b2802 b2803 b2804 b2805 b2806 b2807 b2808 b2809 b2810 b2811 b2812 b2813 b2814 b2815 b450 b452 b576 b577 b613 b617)
open DiskCovering.N27.Upper.Circuit (u2688 u2689 u2690 u2691 u2692 u2693 u2694 u2695 u2696 u2697 u2698 u2699 u2700 u2701 u2702 u2703 u2704 u2705 u2706 u2707 u2708 u2709 u2710 u2711 u2712 u2713 u2714 u2715 u2716 u2717 u2718 u2719 u2720 u2721 u2722 u2723 u2724 u2725 u2726 u2727 u2728 u2729 u2730 u2731 u2732 u2733 u2734 u2735 u2736 u2737 u2738 u2739 u2740 u2741 u2742 u2743 u2744 u2745 u2746 u2747 u2748 u2749 u2750 u2751 u2752 u2753 u2754 u2755 u2756 u2757 u2758 u2759 u2760 u2761 u2762 u2763 u2764 u2765 u2766 u2767 u2768 u2769 u2770 u2771 u2772 u2773 u2774 u2775 u2776 u2777 u2778 u2779 u2780 u2781 u2782 u2783 u2784 u2785 u2786 u2787 u2788 u2789 u2790 u2791 u2792 u2793 u2794 u2795 u2796 u2797 u2798 u2799 u2800 u2801 u2802 u2803 u2804 u2805 u2806 u2807 u2808 u2809 u2810 u2811 u2812 u2813 u2814 u2815)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block021

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add b2685 b2687 b2688,
  .add b189 b576 b2689,
  .neg b119 b2690,
  .add b193 b2690 b2691,
  .add b110 b2690 b2692,
  .mul b2689 b2692 b2693,
  .mul b2691 b577 b2694,
  .neg b2694 b2695,
  .add b2693 b2695 b2696,
  .add b210 b576 b2697,
  .add b213 b2690 b2698,
  .mul b2697 b2691 b2699,
  .mul b2698 b2689 b2700,
  .neg b2700 b2701,
  .add b2699 b2701 b2702,
  .mul b2697 b2692 b2703,
  .mul b2698 b577 b2704,
  .neg b2704 b2705,
  .add b2703 b2705 b2706,
  .add b105 b1684 b2707,
  .add b110 b1686 b2708,
  .mul b1685 b2708 b2709,
  .mul b1688 b2707 b2710,
  .neg b2710 b2711,
  .add b2709 b2711 b2712,
  .add b262 b1782 b2713,
  .mul b1658 b2660 b2714,
  .mul b2713 b1308 b2715,
  .neg b2715 b2716,
  .add b2714 b2716 b2717,
  .add b143 b1782 b2718,
  .mul b1658 b2718 b2719,
  .mul b2713 b2240 b2720,
  .neg b2720 b2721,
  .add b2719 b2721 b2722,
  .add b143 b1177 b2723,
  .mul b1185 b2723 b2724,
  .mul b1260 b2230 b2725,
  .neg b2725 b2726,
  .add b2724 b2726 b2727,
  .add b143 b1080 b2728,
  .mul b1198 b2728 b2729,
  .mul b1673 b2224 b2730,
  .neg b2730 b2731,
  .add b2729 b2731 b2732,
  .mul b2323 b1673 b2733,
  .mul b2670 b1198 b2734,
  .neg b2734 b2735,
  .add b2733 b2735 b2736,
  .mul b2323 b2728 b2737,
  .mul b2670 b2224 b2738,
  .neg b2738 b2739,
  .add b2737 b2739 b2740,
  .add b189 b450 b2741,
  .add b193 b452 b2742,
  .add b138 b450 b2743,
  .add b143 b452 b2744,
  .mul b2741 b2744 b2745,
  .mul b2742 b2743 b2746,
  .neg b2746 b2747,
  .add b2745 b2747 b2748,
  .mul b1741 b2713 b2749,
  .mul b1784 b1658 b2750,
  .neg b2750 b2751,
  .add b2749 b2751 b2752,
  .mul b1741 b2718 b2753,
  .mul b1784 b2240 b2754,
  .neg b2754 b2755,
  .add b2753 b2755 b2756,
  .add b258 b1805 b2757,
  .add b262 b1807 b2758,
  .add b138 b1805 b2759,
  .add b143 b1807 b2760,
  .mul b2757 b2760 b2761,
  .mul b2758 b2759 b2762,
  .neg b2762 b2763,
  .add b2761 b2763 b2764,
  .add b250 b1805 b2765,
  .add b254 b1807 b2766,
  .mul b2765 b2758 b2767,
  .mul b2766 b2757 b2768,
  .neg b2768 b2769,
  .add b2767 b2769 b2770,
  .add b162 b1805 b2771,
  .add b163 b1807 b2772,
  .mul b2765 b2772 b2773,
  .mul b2766 b2771 b2774,
  .neg b2774 b2775,
  .add b2773 b2775 b2776,
  .add b162 b1131 b2777,
  .add b163 b1161 b2778,
  .mul b1135 b2778 b2779,
  .mul b1162 b2777 b2780,
  .neg b2780 b2781,
  .add b2779 b2781 b2782,
  .add b162 b1111 b2783,
  .add b163 b1177 b2784,
  .mul b1753 b2784 b2785,
  .mul b1754 b2783 b2786,
  .neg b2786 b2787,
  .add b2785 b2787 b2788,
  .mul b2230 b1754 b2789,
  .mul b2723 b1753 b2790,
  .neg b2790 b2791,
  .add b2789 b2791 b2792,
  .mul b2230 b2784 b2793,
  .mul b2723 b2783 b2794,
  .neg b2794 b2795,
  .add b2793 b2795 b2796,
  .add b181 b613 b2797,
  .neg b143 b2798,
  .add b198 b2798 b2799,
  .add b162 b613 b2800,
  .add b163 b2798 b2801,
  .mul b2797 b2801 b2802,
  .mul b2799 b2800 b2803,
  .neg b2803 b2804,
  .add b2802 b2804 b2805,
  .add b193 b2798 b2806,
  .mul b617 b2799 b2807,
  .mul b2806 b2797 b2808,
  .neg b2808 b2809,
  .add b2807 b2809 b2810,
  .mul b617 b2801 b2811,
  .mul b2806 b2800 b2812,
  .neg b2812 b2813,
  .add b2811 b2813 b2814,
  .add b162 b1304 b2815]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block021

theorem range2688 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2688 (u2688 z) :=
  Exact.Interval.add (Block021.row_sound (0 : Fin 128)) (range2685 z hz) (range2687 z hz)

theorem range2689 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2689 (u2689 z) :=
  Exact.Interval.add (Block021.row_sound (1 : Fin 128)) (range189 z hz) (range576 z hz)

theorem range2690 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2690 (u2690 z) :=
  Exact.Interval.neg (Block021.row_sound (2 : Fin 128)) (range119 z hz)

theorem range2691 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2691 (u2691 z) :=
  Exact.Interval.add (Block021.row_sound (3 : Fin 128)) (range193 z hz) (range2690 z hz)

theorem range2692 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2692 (u2692 z) :=
  Exact.Interval.add (Block021.row_sound (4 : Fin 128)) (range110 z hz) (range2690 z hz)

theorem range2693 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2693 (u2693 z) :=
  Exact.Interval.mul (Block021.row_sound (5 : Fin 128)) (range2689 z hz) (range2692 z hz)

theorem range2694 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2694 (u2694 z) :=
  Exact.Interval.mul (Block021.row_sound (6 : Fin 128)) (range2691 z hz) (range577 z hz)

theorem range2695 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2695 (u2695 z) :=
  Exact.Interval.neg (Block021.row_sound (7 : Fin 128)) (range2694 z hz)

theorem range2696 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2696 (u2696 z) :=
  Exact.Interval.add (Block021.row_sound (8 : Fin 128)) (range2693 z hz) (range2695 z hz)

theorem range2697 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2697 (u2697 z) :=
  Exact.Interval.add (Block021.row_sound (9 : Fin 128)) (range210 z hz) (range576 z hz)

theorem range2698 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2698 (u2698 z) :=
  Exact.Interval.add (Block021.row_sound (10 : Fin 128)) (range213 z hz) (range2690 z hz)

theorem range2699 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2699 (u2699 z) :=
  Exact.Interval.mul (Block021.row_sound (11 : Fin 128)) (range2697 z hz) (range2691 z hz)

theorem range2700 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2700 (u2700 z) :=
  Exact.Interval.mul (Block021.row_sound (12 : Fin 128)) (range2698 z hz) (range2689 z hz)

theorem range2701 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2701 (u2701 z) :=
  Exact.Interval.neg (Block021.row_sound (13 : Fin 128)) (range2700 z hz)

theorem range2702 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2702 (u2702 z) :=
  Exact.Interval.add (Block021.row_sound (14 : Fin 128)) (range2699 z hz) (range2701 z hz)

theorem range2703 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2703 (u2703 z) :=
  Exact.Interval.mul (Block021.row_sound (15 : Fin 128)) (range2697 z hz) (range2692 z hz)

theorem range2704 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2704 (u2704 z) :=
  Exact.Interval.mul (Block021.row_sound (16 : Fin 128)) (range2698 z hz) (range577 z hz)

theorem range2705 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2705 (u2705 z) :=
  Exact.Interval.neg (Block021.row_sound (17 : Fin 128)) (range2704 z hz)

theorem range2706 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2706 (u2706 z) :=
  Exact.Interval.add (Block021.row_sound (18 : Fin 128)) (range2703 z hz) (range2705 z hz)

theorem range2707 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2707 (u2707 z) :=
  Exact.Interval.add (Block021.row_sound (19 : Fin 128)) (range105 z hz) (range1684 z hz)

theorem range2708 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2708 (u2708 z) :=
  Exact.Interval.add (Block021.row_sound (20 : Fin 128)) (range110 z hz) (range1686 z hz)

theorem range2709 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2709 (u2709 z) :=
  Exact.Interval.mul (Block021.row_sound (21 : Fin 128)) (range1685 z hz) (range2708 z hz)

theorem range2710 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2710 (u2710 z) :=
  Exact.Interval.mul (Block021.row_sound (22 : Fin 128)) (range1688 z hz) (range2707 z hz)

theorem range2711 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2711 (u2711 z) :=
  Exact.Interval.neg (Block021.row_sound (23 : Fin 128)) (range2710 z hz)

theorem range2712 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2712 (u2712 z) :=
  Exact.Interval.add (Block021.row_sound (24 : Fin 128)) (range2709 z hz) (range2711 z hz)

theorem range2713 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2713 (u2713 z) :=
  Exact.Interval.add (Block021.row_sound (25 : Fin 128)) (range262 z hz) (range1782 z hz)

theorem range2714 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2714 (u2714 z) :=
  Exact.Interval.mul (Block021.row_sound (26 : Fin 128)) (range1658 z hz) (range2660 z hz)

theorem range2715 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2715 (u2715 z) :=
  Exact.Interval.mul (Block021.row_sound (27 : Fin 128)) (range2713 z hz) (range1308 z hz)

theorem range2716 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2716 (u2716 z) :=
  Exact.Interval.neg (Block021.row_sound (28 : Fin 128)) (range2715 z hz)

theorem range2717 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2717 (u2717 z) :=
  Exact.Interval.add (Block021.row_sound (29 : Fin 128)) (range2714 z hz) (range2716 z hz)

theorem range2718 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2718 (u2718 z) :=
  Exact.Interval.add (Block021.row_sound (30 : Fin 128)) (range143 z hz) (range1782 z hz)

theorem range2719 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2719 (u2719 z) :=
  Exact.Interval.mul (Block021.row_sound (31 : Fin 128)) (range1658 z hz) (range2718 z hz)

theorem range2720 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2720 (u2720 z) :=
  Exact.Interval.mul (Block021.row_sound (32 : Fin 128)) (range2713 z hz) (range2240 z hz)

theorem range2721 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2721 (u2721 z) :=
  Exact.Interval.neg (Block021.row_sound (33 : Fin 128)) (range2720 z hz)

theorem range2722 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2722 (u2722 z) :=
  Exact.Interval.add (Block021.row_sound (34 : Fin 128)) (range2719 z hz) (range2721 z hz)

theorem range2723 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2723 (u2723 z) :=
  Exact.Interval.add (Block021.row_sound (35 : Fin 128)) (range143 z hz) (range1177 z hz)

theorem range2724 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2724 (u2724 z) :=
  Exact.Interval.mul (Block021.row_sound (36 : Fin 128)) (range1185 z hz) (range2723 z hz)

theorem range2725 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2725 (u2725 z) :=
  Exact.Interval.mul (Block021.row_sound (37 : Fin 128)) (range1260 z hz) (range2230 z hz)

theorem range2726 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2726 (u2726 z) :=
  Exact.Interval.neg (Block021.row_sound (38 : Fin 128)) (range2725 z hz)

theorem range2727 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2727 (u2727 z) :=
  Exact.Interval.add (Block021.row_sound (39 : Fin 128)) (range2724 z hz) (range2726 z hz)

theorem range2728 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2728 (u2728 z) :=
  Exact.Interval.add (Block021.row_sound (40 : Fin 128)) (range143 z hz) (range1080 z hz)

theorem range2729 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2729 (u2729 z) :=
  Exact.Interval.mul (Block021.row_sound (41 : Fin 128)) (range1198 z hz) (range2728 z hz)

theorem range2730 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2730 (u2730 z) :=
  Exact.Interval.mul (Block021.row_sound (42 : Fin 128)) (range1673 z hz) (range2224 z hz)

theorem range2731 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2731 (u2731 z) :=
  Exact.Interval.neg (Block021.row_sound (43 : Fin 128)) (range2730 z hz)

theorem range2732 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2732 (u2732 z) :=
  Exact.Interval.add (Block021.row_sound (44 : Fin 128)) (range2729 z hz) (range2731 z hz)

theorem range2733 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2733 (u2733 z) :=
  Exact.Interval.mul (Block021.row_sound (45 : Fin 128)) (range2323 z hz) (range1673 z hz)

theorem range2734 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2734 (u2734 z) :=
  Exact.Interval.mul (Block021.row_sound (46 : Fin 128)) (range2670 z hz) (range1198 z hz)

theorem range2735 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2735 (u2735 z) :=
  Exact.Interval.neg (Block021.row_sound (47 : Fin 128)) (range2734 z hz)

theorem range2736 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2736 (u2736 z) :=
  Exact.Interval.add (Block021.row_sound (48 : Fin 128)) (range2733 z hz) (range2735 z hz)

theorem range2737 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2737 (u2737 z) :=
  Exact.Interval.mul (Block021.row_sound (49 : Fin 128)) (range2323 z hz) (range2728 z hz)

theorem range2738 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2738 (u2738 z) :=
  Exact.Interval.mul (Block021.row_sound (50 : Fin 128)) (range2670 z hz) (range2224 z hz)

theorem range2739 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2739 (u2739 z) :=
  Exact.Interval.neg (Block021.row_sound (51 : Fin 128)) (range2738 z hz)

theorem range2740 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2740 (u2740 z) :=
  Exact.Interval.add (Block021.row_sound (52 : Fin 128)) (range2737 z hz) (range2739 z hz)

theorem range2741 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2741 (u2741 z) :=
  Exact.Interval.add (Block021.row_sound (53 : Fin 128)) (range189 z hz) (range450 z hz)

theorem range2742 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2742 (u2742 z) :=
  Exact.Interval.add (Block021.row_sound (54 : Fin 128)) (range193 z hz) (range452 z hz)

theorem range2743 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2743 (u2743 z) :=
  Exact.Interval.add (Block021.row_sound (55 : Fin 128)) (range138 z hz) (range450 z hz)

theorem range2744 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2744 (u2744 z) :=
  Exact.Interval.add (Block021.row_sound (56 : Fin 128)) (range143 z hz) (range452 z hz)

theorem range2745 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2745 (u2745 z) :=
  Exact.Interval.mul (Block021.row_sound (57 : Fin 128)) (range2741 z hz) (range2744 z hz)

theorem range2746 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2746 (u2746 z) :=
  Exact.Interval.mul (Block021.row_sound (58 : Fin 128)) (range2742 z hz) (range2743 z hz)

theorem range2747 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2747 (u2747 z) :=
  Exact.Interval.neg (Block021.row_sound (59 : Fin 128)) (range2746 z hz)

theorem range2748 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2748 (u2748 z) :=
  Exact.Interval.add (Block021.row_sound (60 : Fin 128)) (range2745 z hz) (range2747 z hz)

theorem range2749 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2749 (u2749 z) :=
  Exact.Interval.mul (Block021.row_sound (61 : Fin 128)) (range1741 z hz) (range2713 z hz)

theorem range2750 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2750 (u2750 z) :=
  Exact.Interval.mul (Block021.row_sound (62 : Fin 128)) (range1784 z hz) (range1658 z hz)

theorem range2751 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2751 (u2751 z) :=
  Exact.Interval.neg (Block021.row_sound (63 : Fin 128)) (range2750 z hz)

theorem range2752 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2752 (u2752 z) :=
  Exact.Interval.add (Block021.row_sound (64 : Fin 128)) (range2749 z hz) (range2751 z hz)

theorem range2753 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2753 (u2753 z) :=
  Exact.Interval.mul (Block021.row_sound (65 : Fin 128)) (range1741 z hz) (range2718 z hz)

theorem range2754 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2754 (u2754 z) :=
  Exact.Interval.mul (Block021.row_sound (66 : Fin 128)) (range1784 z hz) (range2240 z hz)

theorem range2755 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2755 (u2755 z) :=
  Exact.Interval.neg (Block021.row_sound (67 : Fin 128)) (range2754 z hz)

theorem range2756 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2756 (u2756 z) :=
  Exact.Interval.add (Block021.row_sound (68 : Fin 128)) (range2753 z hz) (range2755 z hz)

theorem range2757 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2757 (u2757 z) :=
  Exact.Interval.add (Block021.row_sound (69 : Fin 128)) (range258 z hz) (range1805 z hz)

theorem range2758 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2758 (u2758 z) :=
  Exact.Interval.add (Block021.row_sound (70 : Fin 128)) (range262 z hz) (range1807 z hz)

theorem range2759 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2759 (u2759 z) :=
  Exact.Interval.add (Block021.row_sound (71 : Fin 128)) (range138 z hz) (range1805 z hz)

theorem range2760 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2760 (u2760 z) :=
  Exact.Interval.add (Block021.row_sound (72 : Fin 128)) (range143 z hz) (range1807 z hz)

theorem range2761 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2761 (u2761 z) :=
  Exact.Interval.mul (Block021.row_sound (73 : Fin 128)) (range2757 z hz) (range2760 z hz)

theorem range2762 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2762 (u2762 z) :=
  Exact.Interval.mul (Block021.row_sound (74 : Fin 128)) (range2758 z hz) (range2759 z hz)

theorem range2763 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2763 (u2763 z) :=
  Exact.Interval.neg (Block021.row_sound (75 : Fin 128)) (range2762 z hz)

theorem range2764 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2764 (u2764 z) :=
  Exact.Interval.add (Block021.row_sound (76 : Fin 128)) (range2761 z hz) (range2763 z hz)

theorem range2765 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2765 (u2765 z) :=
  Exact.Interval.add (Block021.row_sound (77 : Fin 128)) (range250 z hz) (range1805 z hz)

theorem range2766 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2766 (u2766 z) :=
  Exact.Interval.add (Block021.row_sound (78 : Fin 128)) (range254 z hz) (range1807 z hz)

theorem range2767 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2767 (u2767 z) :=
  Exact.Interval.mul (Block021.row_sound (79 : Fin 128)) (range2765 z hz) (range2758 z hz)

theorem range2768 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2768 (u2768 z) :=
  Exact.Interval.mul (Block021.row_sound (80 : Fin 128)) (range2766 z hz) (range2757 z hz)

theorem range2769 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2769 (u2769 z) :=
  Exact.Interval.neg (Block021.row_sound (81 : Fin 128)) (range2768 z hz)

theorem range2770 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2770 (u2770 z) :=
  Exact.Interval.add (Block021.row_sound (82 : Fin 128)) (range2767 z hz) (range2769 z hz)

theorem range2771 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2771 (u2771 z) :=
  Exact.Interval.add (Block021.row_sound (83 : Fin 128)) (range162 z hz) (range1805 z hz)

theorem range2772 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2772 (u2772 z) :=
  Exact.Interval.add (Block021.row_sound (84 : Fin 128)) (range163 z hz) (range1807 z hz)

theorem range2773 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2773 (u2773 z) :=
  Exact.Interval.mul (Block021.row_sound (85 : Fin 128)) (range2765 z hz) (range2772 z hz)

theorem range2774 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2774 (u2774 z) :=
  Exact.Interval.mul (Block021.row_sound (86 : Fin 128)) (range2766 z hz) (range2771 z hz)

theorem range2775 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2775 (u2775 z) :=
  Exact.Interval.neg (Block021.row_sound (87 : Fin 128)) (range2774 z hz)

theorem range2776 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2776 (u2776 z) :=
  Exact.Interval.add (Block021.row_sound (88 : Fin 128)) (range2773 z hz) (range2775 z hz)

theorem range2777 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2777 (u2777 z) :=
  Exact.Interval.add (Block021.row_sound (89 : Fin 128)) (range162 z hz) (range1131 z hz)

theorem range2778 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2778 (u2778 z) :=
  Exact.Interval.add (Block021.row_sound (90 : Fin 128)) (range163 z hz) (range1161 z hz)

theorem range2779 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2779 (u2779 z) :=
  Exact.Interval.mul (Block021.row_sound (91 : Fin 128)) (range1135 z hz) (range2778 z hz)

theorem range2780 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2780 (u2780 z) :=
  Exact.Interval.mul (Block021.row_sound (92 : Fin 128)) (range1162 z hz) (range2777 z hz)

theorem range2781 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2781 (u2781 z) :=
  Exact.Interval.neg (Block021.row_sound (93 : Fin 128)) (range2780 z hz)

theorem range2782 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2782 (u2782 z) :=
  Exact.Interval.add (Block021.row_sound (94 : Fin 128)) (range2779 z hz) (range2781 z hz)

theorem range2783 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2783 (u2783 z) :=
  Exact.Interval.add (Block021.row_sound (95 : Fin 128)) (range162 z hz) (range1111 z hz)

theorem range2784 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2784 (u2784 z) :=
  Exact.Interval.add (Block021.row_sound (96 : Fin 128)) (range163 z hz) (range1177 z hz)

theorem range2785 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2785 (u2785 z) :=
  Exact.Interval.mul (Block021.row_sound (97 : Fin 128)) (range1753 z hz) (range2784 z hz)

theorem range2786 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2786 (u2786 z) :=
  Exact.Interval.mul (Block021.row_sound (98 : Fin 128)) (range1754 z hz) (range2783 z hz)

theorem range2787 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2787 (u2787 z) :=
  Exact.Interval.neg (Block021.row_sound (99 : Fin 128)) (range2786 z hz)

theorem range2788 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2788 (u2788 z) :=
  Exact.Interval.add (Block021.row_sound (100 : Fin 128)) (range2785 z hz) (range2787 z hz)

theorem range2789 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2789 (u2789 z) :=
  Exact.Interval.mul (Block021.row_sound (101 : Fin 128)) (range2230 z hz) (range1754 z hz)

theorem range2790 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2790 (u2790 z) :=
  Exact.Interval.mul (Block021.row_sound (102 : Fin 128)) (range2723 z hz) (range1753 z hz)

theorem range2791 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2791 (u2791 z) :=
  Exact.Interval.neg (Block021.row_sound (103 : Fin 128)) (range2790 z hz)

theorem range2792 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2792 (u2792 z) :=
  Exact.Interval.add (Block021.row_sound (104 : Fin 128)) (range2789 z hz) (range2791 z hz)

theorem range2793 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2793 (u2793 z) :=
  Exact.Interval.mul (Block021.row_sound (105 : Fin 128)) (range2230 z hz) (range2784 z hz)

theorem range2794 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2794 (u2794 z) :=
  Exact.Interval.mul (Block021.row_sound (106 : Fin 128)) (range2723 z hz) (range2783 z hz)

theorem range2795 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2795 (u2795 z) :=
  Exact.Interval.neg (Block021.row_sound (107 : Fin 128)) (range2794 z hz)

theorem range2796 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2796 (u2796 z) :=
  Exact.Interval.add (Block021.row_sound (108 : Fin 128)) (range2793 z hz) (range2795 z hz)

theorem range2797 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2797 (u2797 z) :=
  Exact.Interval.add (Block021.row_sound (109 : Fin 128)) (range181 z hz) (range613 z hz)

theorem range2798 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2798 (u2798 z) :=
  Exact.Interval.neg (Block021.row_sound (110 : Fin 128)) (range143 z hz)

theorem range2799 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2799 (u2799 z) :=
  Exact.Interval.add (Block021.row_sound (111 : Fin 128)) (range198 z hz) (range2798 z hz)

theorem range2800 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2800 (u2800 z) :=
  Exact.Interval.add (Block021.row_sound (112 : Fin 128)) (range162 z hz) (range613 z hz)

theorem range2801 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2801 (u2801 z) :=
  Exact.Interval.add (Block021.row_sound (113 : Fin 128)) (range163 z hz) (range2798 z hz)

theorem range2802 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2802 (u2802 z) :=
  Exact.Interval.mul (Block021.row_sound (114 : Fin 128)) (range2797 z hz) (range2801 z hz)

theorem range2803 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2803 (u2803 z) :=
  Exact.Interval.mul (Block021.row_sound (115 : Fin 128)) (range2799 z hz) (range2800 z hz)

theorem range2804 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2804 (u2804 z) :=
  Exact.Interval.neg (Block021.row_sound (116 : Fin 128)) (range2803 z hz)

theorem range2805 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2805 (u2805 z) :=
  Exact.Interval.add (Block021.row_sound (117 : Fin 128)) (range2802 z hz) (range2804 z hz)

theorem range2806 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2806 (u2806 z) :=
  Exact.Interval.add (Block021.row_sound (118 : Fin 128)) (range193 z hz) (range2798 z hz)

theorem range2807 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2807 (u2807 z) :=
  Exact.Interval.mul (Block021.row_sound (119 : Fin 128)) (range617 z hz) (range2799 z hz)

theorem range2808 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2808 (u2808 z) :=
  Exact.Interval.mul (Block021.row_sound (120 : Fin 128)) (range2806 z hz) (range2797 z hz)

theorem range2809 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2809 (u2809 z) :=
  Exact.Interval.neg (Block021.row_sound (121 : Fin 128)) (range2808 z hz)

theorem range2810 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2810 (u2810 z) :=
  Exact.Interval.add (Block021.row_sound (122 : Fin 128)) (range2807 z hz) (range2809 z hz)

theorem range2811 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2811 (u2811 z) :=
  Exact.Interval.mul (Block021.row_sound (123 : Fin 128)) (range617 z hz) (range2801 z hz)

theorem range2812 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2812 (u2812 z) :=
  Exact.Interval.mul (Block021.row_sound (124 : Fin 128)) (range2806 z hz) (range2800 z hz)

theorem range2813 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2813 (u2813 z) :=
  Exact.Interval.neg (Block021.row_sound (125 : Fin 128)) (range2812 z hz)

theorem range2814 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2814 (u2814 z) :=
  Exact.Interval.add (Block021.row_sound (126 : Fin 128)) (range2811 z hz) (range2813 z hz)

theorem range2815 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2815 (u2815 z) :=
  Exact.Interval.add (Block021.row_sound (127 : Fin 128)) (range162 z hz) (range1304 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end

section
namespace DiskCovering.N27.Upper.Ranges.Circuit
open RangeData.Circuit (b1151 b1161 b117 b1233 b1235 b124 b1243 b1244 b1253 b128 b163 b1741 b1759 b1760 b1769 b1770 b1782 b1784 b1805 b1807 b1809 b181 b1815 b1816 b185 b1860 b1861 b1880 b1882 b1884 b1890 b1891 b198 b204 b207 b2109 b2129 b2135 b2150 b235 b238 b242 b246 b250 b254 b2777 b2778 b2815 b2816 b2817 b2818 b2819 b2820 b2821 b2822 b2823 b2824 b2825 b2826 b2827 b2828 b2829 b2830 b2831 b2832 b2833 b2834 b2835 b2836 b2837 b2838 b2839 b2840 b2841 b2842 b2843 b2844 b2845 b2846 b2847 b2848 b2849 b2850 b2851 b2852 b2853 b2854 b2855 b2856 b2857 b2858 b2859 b2860 b2861 b2862 b2863 b2864 b2865 b2866 b2867 b2868 b2869 b2870 b2871 b2872 b2873 b2874 b2875 b2876 b2877 b2878 b2879 b2880 b2881 b2882 b2883 b2884 b2885 b2886 b2887 b2888 b2889 b2890 b2891 b2892 b2893 b2894 b2895 b2896 b2897 b2898 b2899 b2900 b2901 b2902 b2903 b2904 b2905 b2906 b2907 b2908 b2909 b2910 b2911 b2912 b2913 b2914 b2915 b2916 b2917 b2918 b2919 b2920 b2921 b2922 b2923 b2924 b2925 b2926 b2927 b2928 b2929 b2930 b2931 b2932 b2933 b2934 b2935 b2936 b2937 b2938 b2939 b2940 b2941 b2942 b2943 b368 b370 b372 b402 b404 b95)
open DiskCovering.N27.Upper.Circuit (u2816 u2817 u2818 u2819 u2820 u2821 u2822 u2823 u2824 u2825 u2826 u2827 u2828 u2829 u2830 u2831 u2832 u2833 u2834 u2835 u2836 u2837 u2838 u2839 u2840 u2841 u2842 u2843 u2844 u2845 u2846 u2847 u2848 u2849 u2850 u2851 u2852 u2853 u2854 u2855 u2856 u2857 u2858 u2859 u2860 u2861 u2862 u2863 u2864 u2865 u2866 u2867 u2868 u2869 u2870 u2871 u2872 u2873 u2874 u2875 u2876 u2877 u2878 u2879 u2880 u2881 u2882 u2883 u2884 u2885 u2886 u2887 u2888 u2889 u2890 u2891 u2892 u2893 u2894 u2895 u2896 u2897 u2898 u2899 u2900 u2901 u2902 u2903 u2904 u2905 u2906 u2907 u2908 u2909 u2910 u2911 u2912 u2913 u2914 u2915 u2916 u2917 u2918 u2919 u2920 u2921 u2922 u2923 u2924 u2925 u2926 u2927 u2928 u2929 u2930 u2931 u2932 u2933 u2934 u2935 u2936 u2937 u2938 u2939 u2940 u2941 u2942 u2943)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block022

def rows : Array Exact.Interval.IntervalCheckRow.Row := #[
  .add b163 b1782 b2816,
  .mul b1741 b2816 b2817,
  .mul b1784 b2815 b2818,
  .neg b2818 b2819,
  .add b2817 b2819 b2820,
  .add b246 b1882 b2821,
  .add b250 b1880 b2822,
  .add b254 b1882 b2823,
  .mul b1884 b2823 b2824,
  .mul b2821 b2822 b2825,
  .neg b2825 b2826,
  .add b2824 b2826 b2827,
  .add b124 b1880 b2828,
  .add b128 b1882 b2829,
  .mul b1884 b2829 b2830,
  .mul b2821 b2828 b2831,
  .neg b2831 b2832,
  .add b2830 b2832 b2833,
  .add b128 b1253 b2834,
  .mul b1759 b2834 b2835,
  .mul b1760 b2135 b2836,
  .neg b2836 b2837,
  .add b2835 b2837 b2838,
  .add b128 b1161 b2839,
  .mul b1860 b2839 b2840,
  .mul b1861 b2129 b2841,
  .neg b2841 b2842,
  .add b2840 b2842 b2843,
  .mul b1769 b2839 b2844,
  .mul b1770 b2129 b2845,
  .neg b2845 b2846,
  .add b2844 b2846 b2847,
  .add b128 b1807 b2848,
  .mul b1815 b2848 b2849,
  .mul b1816 b2150 b2850,
  .neg b2850 b2851,
  .add b2849 b2851 b2852,
  .mul b2777 b1770 b2853,
  .mul b2778 b1769 b2854,
  .neg b2854 b2855,
  .add b2853 b2855 b2856,
  .mul b2777 b2839 b2857,
  .mul b2778 b2129 b2858,
  .neg b2858 b2859,
  .add b2857 b2859 b2860,
  .add b181 b402 b2861,
  .add b198 b404 b2862,
  .add b124 b402 b2863,
  .add b128 b404 b2864,
  .mul b2861 b2864 b2865,
  .mul b2862 b2863 b2866,
  .neg b2866 b2867,
  .add b2865 b2867 b2868,
  .mul b1890 b2821 b2869,
  .mul b1891 b1884 b2870,
  .neg b2870 b2871,
  .add b2869 b2871 b2872,
  .mul b1890 b2829 b2873,
  .mul b1891 b2828 b2874,
  .neg b2874 b2875,
  .add b2873 b2875 b2876,
  .add b242 b1805 b2877,
  .add b246 b2109 b2878,
  .add b128 b2109 b2879,
  .mul b2877 b2879 b2880,
  .mul b2878 b2150 b2881,
  .neg b2881 b2882,
  .add b2880 b2882 b2883,
  .add b238 b2109 b2884,
  .mul b1809 b2878 b2885,
  .mul b2884 b2877 b2886,
  .neg b2886 b2887,
  .add b2885 b2887 b2888,
  .mul b1809 b2879 b2889,
  .mul b2884 b2150 b2890,
  .neg b2890 b2891,
  .add b2889 b2891 b2892,
  .add b124 b1233 b2893,
  .add b128 b1235 b2894,
  .mul b1243 b2894 b2895,
  .mul b1244 b2893 b2896,
  .neg b2896 b2897,
  .add b2895 b2897 b2898,
  .add b185 b370 b2899,
  .add b235 b368 b2900,
  .add b238 b370 b2901,
  .mul b372 b2901 b2902,
  .mul b2899 b2900 b2903,
  .neg b2903 b2904,
  .add b2902 b2904 b2905,
  .add b95 b368 b2906,
  .add b117 b370 b2907,
  .mul b372 b2907 b2908,
  .mul b2899 b2906 b2909,
  .neg b2909 b2910,
  .add b2908 b2910 b2911,
  .add b95 b1805 b2912,
  .add b117 b2109 b2913,
  .mul b1809 b2913 b2914,
  .mul b2884 b2912 b2915,
  .neg b2915 b2916,
  .add b2914 b2916 b2917,
  .add b95 b1233 b2918,
  .add b117 b1235 b2919,
  .mul b2893 b2919 b2920,
  .mul b2894 b2918 b2921,
  .neg b2921 b2922,
  .add b2920 b2922 b2923,
  .mul b1243 b2919 b2924,
  .mul b1244 b2918 b2925,
  .neg b2925 b2926,
  .add b2924 b2926 b2927,
  .add b95 b1151 b2928,
  .add b117 b1253 b2929,
  .mul b2135 b2929 b2930,
  .mul b2834 b2928 b2931,
  .neg b2931 b2932,
  .add b2930 b2932 b2933,
  .add b204 b368 b2934,
  .add b207 b370 b2935,
  .mul b2934 b2899 b2936,
  .mul b2935 b372 b2937,
  .neg b2937 b2938,
  .add b2936 b2938 b2939,
  .mul b2934 b2907 b2940,
  .mul b2935 b2906 b2941,
  .neg b2941 b2942,
  .add b2940 b2942 b2943]

theorem checked :
    Exact.Certificate.IndexedBlocks.checkArrayBlock Exact.Interval.IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : Exact.Certificate.IndexedBlocks.CheckedArrayBlock Exact.Interval.IntervalCheckRow.check 128 :=
  Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    Exact.Interval.IntervalCheckRow.Condition (checkedBlock.get i) :=
  Exact.Interval.IntervalCheckRow.sound (checkedBlock.get_check i)

end Block022

theorem range2816 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2816 (u2816 z) :=
  Exact.Interval.add (Block022.row_sound (0 : Fin 128)) (range163 z hz) (range1782 z hz)

theorem range2817 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2817 (u2817 z) :=
  Exact.Interval.mul (Block022.row_sound (1 : Fin 128)) (range1741 z hz) (range2816 z hz)

theorem range2818 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2818 (u2818 z) :=
  Exact.Interval.mul (Block022.row_sound (2 : Fin 128)) (range1784 z hz) (range2815 z hz)

theorem range2819 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2819 (u2819 z) :=
  Exact.Interval.neg (Block022.row_sound (3 : Fin 128)) (range2818 z hz)

theorem range2820 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2820 (u2820 z) :=
  Exact.Interval.add (Block022.row_sound (4 : Fin 128)) (range2817 z hz) (range2819 z hz)

theorem range2821 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2821 (u2821 z) :=
  Exact.Interval.add (Block022.row_sound (5 : Fin 128)) (range246 z hz) (range1882 z hz)

theorem range2822 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2822 (u2822 z) :=
  Exact.Interval.add (Block022.row_sound (6 : Fin 128)) (range250 z hz) (range1880 z hz)

theorem range2823 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2823 (u2823 z) :=
  Exact.Interval.add (Block022.row_sound (7 : Fin 128)) (range254 z hz) (range1882 z hz)

theorem range2824 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2824 (u2824 z) :=
  Exact.Interval.mul (Block022.row_sound (8 : Fin 128)) (range1884 z hz) (range2823 z hz)

theorem range2825 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2825 (u2825 z) :=
  Exact.Interval.mul (Block022.row_sound (9 : Fin 128)) (range2821 z hz) (range2822 z hz)

theorem range2826 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2826 (u2826 z) :=
  Exact.Interval.neg (Block022.row_sound (10 : Fin 128)) (range2825 z hz)

theorem range2827 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2827 (u2827 z) :=
  Exact.Interval.add (Block022.row_sound (11 : Fin 128)) (range2824 z hz) (range2826 z hz)

theorem range2828 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2828 (u2828 z) :=
  Exact.Interval.add (Block022.row_sound (12 : Fin 128)) (range124 z hz) (range1880 z hz)

theorem range2829 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2829 (u2829 z) :=
  Exact.Interval.add (Block022.row_sound (13 : Fin 128)) (range128 z hz) (range1882 z hz)

theorem range2830 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2830 (u2830 z) :=
  Exact.Interval.mul (Block022.row_sound (14 : Fin 128)) (range1884 z hz) (range2829 z hz)

theorem range2831 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2831 (u2831 z) :=
  Exact.Interval.mul (Block022.row_sound (15 : Fin 128)) (range2821 z hz) (range2828 z hz)

theorem range2832 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2832 (u2832 z) :=
  Exact.Interval.neg (Block022.row_sound (16 : Fin 128)) (range2831 z hz)

theorem range2833 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2833 (u2833 z) :=
  Exact.Interval.add (Block022.row_sound (17 : Fin 128)) (range2830 z hz) (range2832 z hz)

theorem range2834 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2834 (u2834 z) :=
  Exact.Interval.add (Block022.row_sound (18 : Fin 128)) (range128 z hz) (range1253 z hz)

theorem range2835 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2835 (u2835 z) :=
  Exact.Interval.mul (Block022.row_sound (19 : Fin 128)) (range1759 z hz) (range2834 z hz)

theorem range2836 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2836 (u2836 z) :=
  Exact.Interval.mul (Block022.row_sound (20 : Fin 128)) (range1760 z hz) (range2135 z hz)

theorem range2837 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2837 (u2837 z) :=
  Exact.Interval.neg (Block022.row_sound (21 : Fin 128)) (range2836 z hz)

theorem range2838 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2838 (u2838 z) :=
  Exact.Interval.add (Block022.row_sound (22 : Fin 128)) (range2835 z hz) (range2837 z hz)

theorem range2839 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2839 (u2839 z) :=
  Exact.Interval.add (Block022.row_sound (23 : Fin 128)) (range128 z hz) (range1161 z hz)

theorem range2840 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2840 (u2840 z) :=
  Exact.Interval.mul (Block022.row_sound (24 : Fin 128)) (range1860 z hz) (range2839 z hz)

theorem range2841 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2841 (u2841 z) :=
  Exact.Interval.mul (Block022.row_sound (25 : Fin 128)) (range1861 z hz) (range2129 z hz)

theorem range2842 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2842 (u2842 z) :=
  Exact.Interval.neg (Block022.row_sound (26 : Fin 128)) (range2841 z hz)

theorem range2843 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2843 (u2843 z) :=
  Exact.Interval.add (Block022.row_sound (27 : Fin 128)) (range2840 z hz) (range2842 z hz)

theorem range2844 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2844 (u2844 z) :=
  Exact.Interval.mul (Block022.row_sound (28 : Fin 128)) (range1769 z hz) (range2839 z hz)

theorem range2845 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2845 (u2845 z) :=
  Exact.Interval.mul (Block022.row_sound (29 : Fin 128)) (range1770 z hz) (range2129 z hz)

theorem range2846 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2846 (u2846 z) :=
  Exact.Interval.neg (Block022.row_sound (30 : Fin 128)) (range2845 z hz)

theorem range2847 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2847 (u2847 z) :=
  Exact.Interval.add (Block022.row_sound (31 : Fin 128)) (range2844 z hz) (range2846 z hz)

theorem range2848 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2848 (u2848 z) :=
  Exact.Interval.add (Block022.row_sound (32 : Fin 128)) (range128 z hz) (range1807 z hz)

theorem range2849 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2849 (u2849 z) :=
  Exact.Interval.mul (Block022.row_sound (33 : Fin 128)) (range1815 z hz) (range2848 z hz)

theorem range2850 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2850 (u2850 z) :=
  Exact.Interval.mul (Block022.row_sound (34 : Fin 128)) (range1816 z hz) (range2150 z hz)

theorem range2851 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2851 (u2851 z) :=
  Exact.Interval.neg (Block022.row_sound (35 : Fin 128)) (range2850 z hz)

theorem range2852 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2852 (u2852 z) :=
  Exact.Interval.add (Block022.row_sound (36 : Fin 128)) (range2849 z hz) (range2851 z hz)

theorem range2853 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2853 (u2853 z) :=
  Exact.Interval.mul (Block022.row_sound (37 : Fin 128)) (range2777 z hz) (range1770 z hz)

theorem range2854 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2854 (u2854 z) :=
  Exact.Interval.mul (Block022.row_sound (38 : Fin 128)) (range2778 z hz) (range1769 z hz)

theorem range2855 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2855 (u2855 z) :=
  Exact.Interval.neg (Block022.row_sound (39 : Fin 128)) (range2854 z hz)

theorem range2856 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2856 (u2856 z) :=
  Exact.Interval.add (Block022.row_sound (40 : Fin 128)) (range2853 z hz) (range2855 z hz)

theorem range2857 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2857 (u2857 z) :=
  Exact.Interval.mul (Block022.row_sound (41 : Fin 128)) (range2777 z hz) (range2839 z hz)

theorem range2858 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2858 (u2858 z) :=
  Exact.Interval.mul (Block022.row_sound (42 : Fin 128)) (range2778 z hz) (range2129 z hz)

theorem range2859 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2859 (u2859 z) :=
  Exact.Interval.neg (Block022.row_sound (43 : Fin 128)) (range2858 z hz)

theorem range2860 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2860 (u2860 z) :=
  Exact.Interval.add (Block022.row_sound (44 : Fin 128)) (range2857 z hz) (range2859 z hz)

theorem range2861 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2861 (u2861 z) :=
  Exact.Interval.add (Block022.row_sound (45 : Fin 128)) (range181 z hz) (range402 z hz)

theorem range2862 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2862 (u2862 z) :=
  Exact.Interval.add (Block022.row_sound (46 : Fin 128)) (range198 z hz) (range404 z hz)

theorem range2863 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2863 (u2863 z) :=
  Exact.Interval.add (Block022.row_sound (47 : Fin 128)) (range124 z hz) (range402 z hz)

theorem range2864 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2864 (u2864 z) :=
  Exact.Interval.add (Block022.row_sound (48 : Fin 128)) (range128 z hz) (range404 z hz)

theorem range2865 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2865 (u2865 z) :=
  Exact.Interval.mul (Block022.row_sound (49 : Fin 128)) (range2861 z hz) (range2864 z hz)

theorem range2866 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2866 (u2866 z) :=
  Exact.Interval.mul (Block022.row_sound (50 : Fin 128)) (range2862 z hz) (range2863 z hz)

theorem range2867 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2867 (u2867 z) :=
  Exact.Interval.neg (Block022.row_sound (51 : Fin 128)) (range2866 z hz)

theorem range2868 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2868 (u2868 z) :=
  Exact.Interval.add (Block022.row_sound (52 : Fin 128)) (range2865 z hz) (range2867 z hz)

theorem range2869 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2869 (u2869 z) :=
  Exact.Interval.mul (Block022.row_sound (53 : Fin 128)) (range1890 z hz) (range2821 z hz)

theorem range2870 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2870 (u2870 z) :=
  Exact.Interval.mul (Block022.row_sound (54 : Fin 128)) (range1891 z hz) (range1884 z hz)

theorem range2871 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2871 (u2871 z) :=
  Exact.Interval.neg (Block022.row_sound (55 : Fin 128)) (range2870 z hz)

theorem range2872 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2872 (u2872 z) :=
  Exact.Interval.add (Block022.row_sound (56 : Fin 128)) (range2869 z hz) (range2871 z hz)

theorem range2873 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2873 (u2873 z) :=
  Exact.Interval.mul (Block022.row_sound (57 : Fin 128)) (range1890 z hz) (range2829 z hz)

theorem range2874 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2874 (u2874 z) :=
  Exact.Interval.mul (Block022.row_sound (58 : Fin 128)) (range1891 z hz) (range2828 z hz)

theorem range2875 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2875 (u2875 z) :=
  Exact.Interval.neg (Block022.row_sound (59 : Fin 128)) (range2874 z hz)

theorem range2876 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2876 (u2876 z) :=
  Exact.Interval.add (Block022.row_sound (60 : Fin 128)) (range2873 z hz) (range2875 z hz)

theorem range2877 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2877 (u2877 z) :=
  Exact.Interval.add (Block022.row_sound (61 : Fin 128)) (range242 z hz) (range1805 z hz)

theorem range2878 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2878 (u2878 z) :=
  Exact.Interval.add (Block022.row_sound (62 : Fin 128)) (range246 z hz) (range2109 z hz)

theorem range2879 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2879 (u2879 z) :=
  Exact.Interval.add (Block022.row_sound (63 : Fin 128)) (range128 z hz) (range2109 z hz)

theorem range2880 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2880 (u2880 z) :=
  Exact.Interval.mul (Block022.row_sound (64 : Fin 128)) (range2877 z hz) (range2879 z hz)

theorem range2881 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2881 (u2881 z) :=
  Exact.Interval.mul (Block022.row_sound (65 : Fin 128)) (range2878 z hz) (range2150 z hz)

theorem range2882 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2882 (u2882 z) :=
  Exact.Interval.neg (Block022.row_sound (66 : Fin 128)) (range2881 z hz)

theorem range2883 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2883 (u2883 z) :=
  Exact.Interval.add (Block022.row_sound (67 : Fin 128)) (range2880 z hz) (range2882 z hz)

theorem range2884 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2884 (u2884 z) :=
  Exact.Interval.add (Block022.row_sound (68 : Fin 128)) (range238 z hz) (range2109 z hz)

theorem range2885 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2885 (u2885 z) :=
  Exact.Interval.mul (Block022.row_sound (69 : Fin 128)) (range1809 z hz) (range2878 z hz)

theorem range2886 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2886 (u2886 z) :=
  Exact.Interval.mul (Block022.row_sound (70 : Fin 128)) (range2884 z hz) (range2877 z hz)

theorem range2887 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2887 (u2887 z) :=
  Exact.Interval.neg (Block022.row_sound (71 : Fin 128)) (range2886 z hz)

theorem range2888 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2888 (u2888 z) :=
  Exact.Interval.add (Block022.row_sound (72 : Fin 128)) (range2885 z hz) (range2887 z hz)

theorem range2889 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2889 (u2889 z) :=
  Exact.Interval.mul (Block022.row_sound (73 : Fin 128)) (range1809 z hz) (range2879 z hz)

theorem range2890 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2890 (u2890 z) :=
  Exact.Interval.mul (Block022.row_sound (74 : Fin 128)) (range2884 z hz) (range2150 z hz)

theorem range2891 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2891 (u2891 z) :=
  Exact.Interval.neg (Block022.row_sound (75 : Fin 128)) (range2890 z hz)

theorem range2892 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2892 (u2892 z) :=
  Exact.Interval.add (Block022.row_sound (76 : Fin 128)) (range2889 z hz) (range2891 z hz)

theorem range2893 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2893 (u2893 z) :=
  Exact.Interval.add (Block022.row_sound (77 : Fin 128)) (range124 z hz) (range1233 z hz)

theorem range2894 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2894 (u2894 z) :=
  Exact.Interval.add (Block022.row_sound (78 : Fin 128)) (range128 z hz) (range1235 z hz)

theorem range2895 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2895 (u2895 z) :=
  Exact.Interval.mul (Block022.row_sound (79 : Fin 128)) (range1243 z hz) (range2894 z hz)

theorem range2896 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2896 (u2896 z) :=
  Exact.Interval.mul (Block022.row_sound (80 : Fin 128)) (range1244 z hz) (range2893 z hz)

theorem range2897 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2897 (u2897 z) :=
  Exact.Interval.neg (Block022.row_sound (81 : Fin 128)) (range2896 z hz)

theorem range2898 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2898 (u2898 z) :=
  Exact.Interval.add (Block022.row_sound (82 : Fin 128)) (range2895 z hz) (range2897 z hz)

theorem range2899 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2899 (u2899 z) :=
  Exact.Interval.add (Block022.row_sound (83 : Fin 128)) (range185 z hz) (range370 z hz)

theorem range2900 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2900 (u2900 z) :=
  Exact.Interval.add (Block022.row_sound (84 : Fin 128)) (range235 z hz) (range368 z hz)

theorem range2901 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2901 (u2901 z) :=
  Exact.Interval.add (Block022.row_sound (85 : Fin 128)) (range238 z hz) (range370 z hz)

theorem range2902 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2902 (u2902 z) :=
  Exact.Interval.mul (Block022.row_sound (86 : Fin 128)) (range372 z hz) (range2901 z hz)

theorem range2903 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2903 (u2903 z) :=
  Exact.Interval.mul (Block022.row_sound (87 : Fin 128)) (range2899 z hz) (range2900 z hz)

theorem range2904 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2904 (u2904 z) :=
  Exact.Interval.neg (Block022.row_sound (88 : Fin 128)) (range2903 z hz)

theorem range2905 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2905 (u2905 z) :=
  Exact.Interval.add (Block022.row_sound (89 : Fin 128)) (range2902 z hz) (range2904 z hz)

theorem range2906 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2906 (u2906 z) :=
  Exact.Interval.add (Block022.row_sound (90 : Fin 128)) (range95 z hz) (range368 z hz)

theorem range2907 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2907 (u2907 z) :=
  Exact.Interval.add (Block022.row_sound (91 : Fin 128)) (range117 z hz) (range370 z hz)

theorem range2908 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2908 (u2908 z) :=
  Exact.Interval.mul (Block022.row_sound (92 : Fin 128)) (range372 z hz) (range2907 z hz)

theorem range2909 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2909 (u2909 z) :=
  Exact.Interval.mul (Block022.row_sound (93 : Fin 128)) (range2899 z hz) (range2906 z hz)

theorem range2910 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2910 (u2910 z) :=
  Exact.Interval.neg (Block022.row_sound (94 : Fin 128)) (range2909 z hz)

theorem range2911 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2911 (u2911 z) :=
  Exact.Interval.add (Block022.row_sound (95 : Fin 128)) (range2908 z hz) (range2910 z hz)

theorem range2912 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2912 (u2912 z) :=
  Exact.Interval.add (Block022.row_sound (96 : Fin 128)) (range95 z hz) (range1805 z hz)

theorem range2913 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2913 (u2913 z) :=
  Exact.Interval.add (Block022.row_sound (97 : Fin 128)) (range117 z hz) (range2109 z hz)

theorem range2914 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2914 (u2914 z) :=
  Exact.Interval.mul (Block022.row_sound (98 : Fin 128)) (range1809 z hz) (range2913 z hz)

theorem range2915 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2915 (u2915 z) :=
  Exact.Interval.mul (Block022.row_sound (99 : Fin 128)) (range2884 z hz) (range2912 z hz)

theorem range2916 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2916 (u2916 z) :=
  Exact.Interval.neg (Block022.row_sound (100 : Fin 128)) (range2915 z hz)

theorem range2917 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2917 (u2917 z) :=
  Exact.Interval.add (Block022.row_sound (101 : Fin 128)) (range2914 z hz) (range2916 z hz)

theorem range2918 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2918 (u2918 z) :=
  Exact.Interval.add (Block022.row_sound (102 : Fin 128)) (range95 z hz) (range1233 z hz)

theorem range2919 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2919 (u2919 z) :=
  Exact.Interval.add (Block022.row_sound (103 : Fin 128)) (range117 z hz) (range1235 z hz)

theorem range2920 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2920 (u2920 z) :=
  Exact.Interval.mul (Block022.row_sound (104 : Fin 128)) (range2893 z hz) (range2919 z hz)

theorem range2921 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2921 (u2921 z) :=
  Exact.Interval.mul (Block022.row_sound (105 : Fin 128)) (range2894 z hz) (range2918 z hz)

theorem range2922 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2922 (u2922 z) :=
  Exact.Interval.neg (Block022.row_sound (106 : Fin 128)) (range2921 z hz)

theorem range2923 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2923 (u2923 z) :=
  Exact.Interval.add (Block022.row_sound (107 : Fin 128)) (range2920 z hz) (range2922 z hz)

theorem range2924 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2924 (u2924 z) :=
  Exact.Interval.mul (Block022.row_sound (108 : Fin 128)) (range1243 z hz) (range2919 z hz)

theorem range2925 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2925 (u2925 z) :=
  Exact.Interval.mul (Block022.row_sound (109 : Fin 128)) (range1244 z hz) (range2918 z hz)

theorem range2926 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2926 (u2926 z) :=
  Exact.Interval.neg (Block022.row_sound (110 : Fin 128)) (range2925 z hz)

theorem range2927 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2927 (u2927 z) :=
  Exact.Interval.add (Block022.row_sound (111 : Fin 128)) (range2924 z hz) (range2926 z hz)

theorem range2928 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2928 (u2928 z) :=
  Exact.Interval.add (Block022.row_sound (112 : Fin 128)) (range95 z hz) (range1151 z hz)

theorem range2929 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2929 (u2929 z) :=
  Exact.Interval.add (Block022.row_sound (113 : Fin 128)) (range117 z hz) (range1253 z hz)

theorem range2930 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2930 (u2930 z) :=
  Exact.Interval.mul (Block022.row_sound (114 : Fin 128)) (range2135 z hz) (range2929 z hz)

theorem range2931 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2931 (u2931 z) :=
  Exact.Interval.mul (Block022.row_sound (115 : Fin 128)) (range2834 z hz) (range2928 z hz)

theorem range2932 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2932 (u2932 z) :=
  Exact.Interval.neg (Block022.row_sound (116 : Fin 128)) (range2931 z hz)

theorem range2933 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2933 (u2933 z) :=
  Exact.Interval.add (Block022.row_sound (117 : Fin 128)) (range2930 z hz) (range2932 z hz)

theorem range2934 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2934 (u2934 z) :=
  Exact.Interval.add (Block022.row_sound (118 : Fin 128)) (range204 z hz) (range368 z hz)

theorem range2935 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2935 (u2935 z) :=
  Exact.Interval.add (Block022.row_sound (119 : Fin 128)) (range207 z hz) (range370 z hz)

theorem range2936 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2936 (u2936 z) :=
  Exact.Interval.mul (Block022.row_sound (120 : Fin 128)) (range2934 z hz) (range2899 z hz)

theorem range2937 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2937 (u2937 z) :=
  Exact.Interval.mul (Block022.row_sound (121 : Fin 128)) (range2935 z hz) (range372 z hz)

theorem range2938 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2938 (u2938 z) :=
  Exact.Interval.neg (Block022.row_sound (122 : Fin 128)) (range2937 z hz)

theorem range2939 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2939 (u2939 z) :=
  Exact.Interval.add (Block022.row_sound (123 : Fin 128)) (range2936 z hz) (range2938 z hz)

theorem range2940 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2940 (u2940 z) :=
  Exact.Interval.mul (Block022.row_sound (124 : Fin 128)) (range2934 z hz) (range2907 z hz)

theorem range2941 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2941 (u2941 z) :=
  Exact.Interval.mul (Block022.row_sound (125 : Fin 128)) (range2935 z hz) (range2906 z hz)

theorem range2942 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2942 (u2942 z) :=
  Exact.Interval.neg (Block022.row_sound (126 : Fin 128)) (range2941 z hz)

theorem range2943 (z : Root.Vector) (hz : Root.InBox z) :
    Exact.Interval.Contains b2943 (u2943 z) :=
  Exact.Interval.add (Block022.row_sound (127 : Fin 128)) (range2940 z hz) (range2942 z hz)

end DiskCovering.N27.Upper.Ranges.Circuit
end
