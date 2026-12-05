module

public import DiskCovering.N27.Upper.Ranges.Block014
meta import DiskCovering.N27.Upper.Ranges.Block014
public import DiskCovering.N27.Upper.RangeData.Block015
meta import DiskCovering.N27.Upper.RangeData.Block015

@[expose] public section

namespace DiskCovering.N27.Upper.Circuit

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Block015

def rows : Array IntervalCheckRow.Row := #[
  .neg b1919 b1920,
  .add b1918 b1920 b1921,
  .add b196 b1782 b1922,
  .add b215 b1782 b1923,
  .mul b1566 b1923 b1924,
  .mul b1922 b1314 b1925,
  .neg b1925 b1926,
  .add b1924 b1926 b1927,
  .add b166 b1304 b1928,
  .add b169 b1782 b1929,
  .mul b1566 b1929 b1930,
  .mul b1922 b1928 b1931,
  .neg b1931 b1932,
  .add b1930 b1932 b1933,
  .add b166 b1517 b1934,
  .add b169 b1519 b1935,
  .mul b1518 b1935 b1936,
  .mul b1520 b1934 b1937,
  .neg b1937 b1938,
  .add b1936 b1938 b1939,
  .add b166 b1417 b1940,
  .add b169 b1419 b1941,
  .mul b1556 b1941 b1942,
  .mul b1715 b1940 b1943,
  .neg b1943 b1944,
  .add b1942 b1944 b1945,
  .mul b1557 b1940 b1946,
  .neg b1946 b1947,
  .add b1942 b1947 b1948,
  .add b169 b1306 b1949,
  .mul b1664 b1949 b1950,
  .mul b1665 b1928 b1951,
  .neg b1951 b1952,
  .add b1950 b1952 b1953,
  .add b213 b1782 b1954,
  .mul b1587 b1922 b1955,
  .mul b1954 b1566 b1956,
  .neg b1956 b1957,
  .add b1955 b1957 b1958,
  .mul b1587 b1929 b1959,
  .mul b1954 b1928 b1960,
  .neg b1960 b1961,
  .add b1959 b1961 b1962,
  .add b166 b1684 b1963,
  .add b169 b1686 b1964,
  .mul b1720 b1964 b1965,
  .mul b1721 b1963 b1966,
  .neg b1966 b1967,
  .add b1965 b1967 b1968,
  .add b200 b1686 b1969,
  .mul b1720 b1721 b1970,
  .mul b1969 b1720 b1971,
  .neg b1971 b1972,
  .add b1970 b1972 b1973,
  .mul b1969 b1963 b1974,
  .neg b1974 b1975,
  .add b1965 b1975 b1976,
  .add b169 b1573 b1977,
  .mul b1521 b1977 b1978,
  .mul b1614 b1934 b1979,
  .neg b1979 b1980,
  .add b1978 b1980 b1981,
  .mul b1821 b1665 b1982,
  .mul b1822 b1664 b1983,
  .neg b1983 b1984,
  .add b1982 b1984 b1985,
  .mul b1821 b1949 b1986,
  .mul b1822 b1928 b1987,
  .neg b1987 b1988,
  .add b1986 b1988 b1989,
  .add b193 b1882 b1990,
  .add b166 b1880 b1991,
  .add b169 b1882 b1992,
  .mul b1881 b1992 b1993,
  .mul b1990 b1991 b1994,
  .neg b1994 b1995,
  .add b1993 b1995 b1996,
  .add b204 b878 b1997,
  .add b207 b880 b1998,
  .add b189 b878 b1999,
  .add b193 b880 b2000,
  .mul b1997 b2000 b2001,
  .mul b1998 b1999 b2002,
  .neg b2002 b2003,
  .add b2001 b2003 b2004,
  .add b176 b878 b2005,
  .add b177 b880 b2006,
  .mul b1997 b2006 b2007,
  .mul b1998 b2005 b2008,
  .neg b2008 b2009,
  .add b2007 b2009 b2010,
  .add b176 b1880 b2011,
  .add b177 b1882 b2012,
  .mul b1881 b2012 b2013,
  .mul b1990 b2011 b2014,
  .neg b2014 b2015,
  .add b2013 b2015 b2016,
  .add b176 b1304 b2017,
  .add b177 b1782 b2018,
  .mul b1928 b2018 b2019,
  .mul b1929 b2017 b2020,
  .neg b2020 b2021,
  .add b2019 b2021 b2022,
  .mul b1587 b2018 b2023,
  .mul b1954 b2017 b2024,
  .neg b2024 b2025,
  .add b2023 b2025 b2026,
  .add b176 b1684 b2027,
  .add b177 b1686 b2028,
  .mul b1963 b2028 b2029,
  .mul b1964 b2027 b2030,
  .neg b2030 b2031,
  .add b2029 b2031 b2032,
  .add b198 b1882 b2033,
  .mul b1890 b1990 b2034,
  .mul b2033 b1881 b2035,
  .neg b2035 b2036,
  .add b2034 b2036 b2037,
  .mul b1890 b2012 b2038,
  .mul b2033 b2011 b2039,
  .neg b2039 b2040,
  .add b2038 b2040 b2041,
  .add b176 b1805 b2042,
  .add b177 b1807 b2043,
  .mul b1806 b2043 b2044,
  .mul b1833 b2042 b2045,
  .neg b2045 b2046,
  .add b2044 b2046 b2047]

theorem checked :
    IndexedBlocks.checkArrayBlock IntervalCheckRow.check 128 (some rows) = true := by
  native_decide

def checkedBlock : IndexedBlocks.CheckedArrayBlock IntervalCheckRow.check 128 :=
  IndexedBlocks.CheckedArrayBlock.ofDecoded (some rows) checked

theorem row_sound (i : Fin 128) :
    IntervalCheckRow.Condition (checkedBlock.get i) :=
  IntervalCheckRow.sound (checkedBlock.get_check i)

end Block015

theorem range1920 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1920 (u1920 z) :=
  Interval.neg (Block015.row_sound (0 : Fin 128)) (range1919 z hz)

theorem range1921 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1921 (u1921 z) :=
  Interval.add (Block015.row_sound (1 : Fin 128)) (range1918 z hz) (range1920 z hz)

theorem range1922 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1922 (u1922 z) :=
  Interval.add (Block015.row_sound (2 : Fin 128)) (range196 z hz) (range1782 z hz)

theorem range1923 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1923 (u1923 z) :=
  Interval.add (Block015.row_sound (3 : Fin 128)) (range215 z hz) (range1782 z hz)

theorem range1924 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1924 (u1924 z) :=
  Interval.mul (Block015.row_sound (4 : Fin 128)) (range1566 z hz) (range1923 z hz)

theorem range1925 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1925 (u1925 z) :=
  Interval.mul (Block015.row_sound (5 : Fin 128)) (range1922 z hz) (range1314 z hz)

theorem range1926 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1926 (u1926 z) :=
  Interval.neg (Block015.row_sound (6 : Fin 128)) (range1925 z hz)

theorem range1927 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1927 (u1927 z) :=
  Interval.add (Block015.row_sound (7 : Fin 128)) (range1924 z hz) (range1926 z hz)

theorem range1928 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1928 (u1928 z) :=
  Interval.add (Block015.row_sound (8 : Fin 128)) (range166 z hz) (range1304 z hz)

theorem range1929 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1929 (u1929 z) :=
  Interval.add (Block015.row_sound (9 : Fin 128)) (range169 z hz) (range1782 z hz)

theorem range1930 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1930 (u1930 z) :=
  Interval.mul (Block015.row_sound (10 : Fin 128)) (range1566 z hz) (range1929 z hz)

theorem range1931 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1931 (u1931 z) :=
  Interval.mul (Block015.row_sound (11 : Fin 128)) (range1922 z hz) (range1928 z hz)

theorem range1932 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1932 (u1932 z) :=
  Interval.neg (Block015.row_sound (12 : Fin 128)) (range1931 z hz)

theorem range1933 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1933 (u1933 z) :=
  Interval.add (Block015.row_sound (13 : Fin 128)) (range1930 z hz) (range1932 z hz)

theorem range1934 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1934 (u1934 z) :=
  Interval.add (Block015.row_sound (14 : Fin 128)) (range166 z hz) (range1517 z hz)

theorem range1935 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1935 (u1935 z) :=
  Interval.add (Block015.row_sound (15 : Fin 128)) (range169 z hz) (range1519 z hz)

theorem range1936 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1936 (u1936 z) :=
  Interval.mul (Block015.row_sound (16 : Fin 128)) (range1518 z hz) (range1935 z hz)

theorem range1937 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1937 (u1937 z) :=
  Interval.mul (Block015.row_sound (17 : Fin 128)) (range1520 z hz) (range1934 z hz)

theorem range1938 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1938 (u1938 z) :=
  Interval.neg (Block015.row_sound (18 : Fin 128)) (range1937 z hz)

theorem range1939 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1939 (u1939 z) :=
  Interval.add (Block015.row_sound (19 : Fin 128)) (range1936 z hz) (range1938 z hz)

theorem range1940 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1940 (u1940 z) :=
  Interval.add (Block015.row_sound (20 : Fin 128)) (range166 z hz) (range1417 z hz)

theorem range1941 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1941 (u1941 z) :=
  Interval.add (Block015.row_sound (21 : Fin 128)) (range169 z hz) (range1419 z hz)

theorem range1942 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1942 (u1942 z) :=
  Interval.mul (Block015.row_sound (22 : Fin 128)) (range1556 z hz) (range1941 z hz)

theorem range1943 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1943 (u1943 z) :=
  Interval.mul (Block015.row_sound (23 : Fin 128)) (range1715 z hz) (range1940 z hz)

theorem range1944 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1944 (u1944 z) :=
  Interval.neg (Block015.row_sound (24 : Fin 128)) (range1943 z hz)

theorem range1945 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1945 (u1945 z) :=
  Interval.add (Block015.row_sound (25 : Fin 128)) (range1942 z hz) (range1944 z hz)

theorem range1946 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1946 (u1946 z) :=
  Interval.mul (Block015.row_sound (26 : Fin 128)) (range1557 z hz) (range1940 z hz)

theorem range1947 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1947 (u1947 z) :=
  Interval.neg (Block015.row_sound (27 : Fin 128)) (range1946 z hz)

theorem range1948 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1948 (u1948 z) :=
  Interval.add (Block015.row_sound (28 : Fin 128)) (range1942 z hz) (range1947 z hz)

theorem range1949 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1949 (u1949 z) :=
  Interval.add (Block015.row_sound (29 : Fin 128)) (range169 z hz) (range1306 z hz)

theorem range1950 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1950 (u1950 z) :=
  Interval.mul (Block015.row_sound (30 : Fin 128)) (range1664 z hz) (range1949 z hz)

theorem range1951 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1951 (u1951 z) :=
  Interval.mul (Block015.row_sound (31 : Fin 128)) (range1665 z hz) (range1928 z hz)

theorem range1952 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1952 (u1952 z) :=
  Interval.neg (Block015.row_sound (32 : Fin 128)) (range1951 z hz)

theorem range1953 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1953 (u1953 z) :=
  Interval.add (Block015.row_sound (33 : Fin 128)) (range1950 z hz) (range1952 z hz)

theorem range1954 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1954 (u1954 z) :=
  Interval.add (Block015.row_sound (34 : Fin 128)) (range213 z hz) (range1782 z hz)

theorem range1955 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1955 (u1955 z) :=
  Interval.mul (Block015.row_sound (35 : Fin 128)) (range1587 z hz) (range1922 z hz)

theorem range1956 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1956 (u1956 z) :=
  Interval.mul (Block015.row_sound (36 : Fin 128)) (range1954 z hz) (range1566 z hz)

theorem range1957 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1957 (u1957 z) :=
  Interval.neg (Block015.row_sound (37 : Fin 128)) (range1956 z hz)

theorem range1958 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1958 (u1958 z) :=
  Interval.add (Block015.row_sound (38 : Fin 128)) (range1955 z hz) (range1957 z hz)

theorem range1959 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1959 (u1959 z) :=
  Interval.mul (Block015.row_sound (39 : Fin 128)) (range1587 z hz) (range1929 z hz)

theorem range1960 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1960 (u1960 z) :=
  Interval.mul (Block015.row_sound (40 : Fin 128)) (range1954 z hz) (range1928 z hz)

theorem range1961 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1961 (u1961 z) :=
  Interval.neg (Block015.row_sound (41 : Fin 128)) (range1960 z hz)

theorem range1962 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1962 (u1962 z) :=
  Interval.add (Block015.row_sound (42 : Fin 128)) (range1959 z hz) (range1961 z hz)

theorem range1963 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1963 (u1963 z) :=
  Interval.add (Block015.row_sound (43 : Fin 128)) (range166 z hz) (range1684 z hz)

theorem range1964 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1964 (u1964 z) :=
  Interval.add (Block015.row_sound (44 : Fin 128)) (range169 z hz) (range1686 z hz)

theorem range1965 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1965 (u1965 z) :=
  Interval.mul (Block015.row_sound (45 : Fin 128)) (range1720 z hz) (range1964 z hz)

theorem range1966 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1966 (u1966 z) :=
  Interval.mul (Block015.row_sound (46 : Fin 128)) (range1721 z hz) (range1963 z hz)

theorem range1967 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1967 (u1967 z) :=
  Interval.neg (Block015.row_sound (47 : Fin 128)) (range1966 z hz)

theorem range1968 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1968 (u1968 z) :=
  Interval.add (Block015.row_sound (48 : Fin 128)) (range1965 z hz) (range1967 z hz)

theorem range1969 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1969 (u1969 z) :=
  Interval.add (Block015.row_sound (49 : Fin 128)) (range200 z hz) (range1686 z hz)

theorem range1970 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1970 (u1970 z) :=
  Interval.mul (Block015.row_sound (50 : Fin 128)) (range1720 z hz) (range1721 z hz)

theorem range1971 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1971 (u1971 z) :=
  Interval.mul (Block015.row_sound (51 : Fin 128)) (range1969 z hz) (range1720 z hz)

theorem range1972 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1972 (u1972 z) :=
  Interval.neg (Block015.row_sound (52 : Fin 128)) (range1971 z hz)

theorem range1973 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1973 (u1973 z) :=
  Interval.add (Block015.row_sound (53 : Fin 128)) (range1970 z hz) (range1972 z hz)

theorem range1974 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1974 (u1974 z) :=
  Interval.mul (Block015.row_sound (54 : Fin 128)) (range1969 z hz) (range1963 z hz)

theorem range1975 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1975 (u1975 z) :=
  Interval.neg (Block015.row_sound (55 : Fin 128)) (range1974 z hz)

theorem range1976 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1976 (u1976 z) :=
  Interval.add (Block015.row_sound (56 : Fin 128)) (range1965 z hz) (range1975 z hz)

theorem range1977 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1977 (u1977 z) :=
  Interval.add (Block015.row_sound (57 : Fin 128)) (range169 z hz) (range1573 z hz)

theorem range1978 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1978 (u1978 z) :=
  Interval.mul (Block015.row_sound (58 : Fin 128)) (range1521 z hz) (range1977 z hz)

theorem range1979 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1979 (u1979 z) :=
  Interval.mul (Block015.row_sound (59 : Fin 128)) (range1614 z hz) (range1934 z hz)

theorem range1980 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1980 (u1980 z) :=
  Interval.neg (Block015.row_sound (60 : Fin 128)) (range1979 z hz)

theorem range1981 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1981 (u1981 z) :=
  Interval.add (Block015.row_sound (61 : Fin 128)) (range1978 z hz) (range1980 z hz)

theorem range1982 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1982 (u1982 z) :=
  Interval.mul (Block015.row_sound (62 : Fin 128)) (range1821 z hz) (range1665 z hz)

theorem range1983 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1983 (u1983 z) :=
  Interval.mul (Block015.row_sound (63 : Fin 128)) (range1822 z hz) (range1664 z hz)

theorem range1984 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1984 (u1984 z) :=
  Interval.neg (Block015.row_sound (64 : Fin 128)) (range1983 z hz)

theorem range1985 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1985 (u1985 z) :=
  Interval.add (Block015.row_sound (65 : Fin 128)) (range1982 z hz) (range1984 z hz)

theorem range1986 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1986 (u1986 z) :=
  Interval.mul (Block015.row_sound (66 : Fin 128)) (range1821 z hz) (range1949 z hz)

theorem range1987 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1987 (u1987 z) :=
  Interval.mul (Block015.row_sound (67 : Fin 128)) (range1822 z hz) (range1928 z hz)

theorem range1988 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1988 (u1988 z) :=
  Interval.neg (Block015.row_sound (68 : Fin 128)) (range1987 z hz)

theorem range1989 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1989 (u1989 z) :=
  Interval.add (Block015.row_sound (69 : Fin 128)) (range1986 z hz) (range1988 z hz)

theorem range1990 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1990 (u1990 z) :=
  Interval.add (Block015.row_sound (70 : Fin 128)) (range193 z hz) (range1882 z hz)

theorem range1991 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1991 (u1991 z) :=
  Interval.add (Block015.row_sound (71 : Fin 128)) (range166 z hz) (range1880 z hz)

theorem range1992 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1992 (u1992 z) :=
  Interval.add (Block015.row_sound (72 : Fin 128)) (range169 z hz) (range1882 z hz)

theorem range1993 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1993 (u1993 z) :=
  Interval.mul (Block015.row_sound (73 : Fin 128)) (range1881 z hz) (range1992 z hz)

theorem range1994 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1994 (u1994 z) :=
  Interval.mul (Block015.row_sound (74 : Fin 128)) (range1990 z hz) (range1991 z hz)

theorem range1995 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1995 (u1995 z) :=
  Interval.neg (Block015.row_sound (75 : Fin 128)) (range1994 z hz)

theorem range1996 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1996 (u1996 z) :=
  Interval.add (Block015.row_sound (76 : Fin 128)) (range1993 z hz) (range1995 z hz)

theorem range1997 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1997 (u1997 z) :=
  Interval.add (Block015.row_sound (77 : Fin 128)) (range204 z hz) (range878 z hz)

theorem range1998 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1998 (u1998 z) :=
  Interval.add (Block015.row_sound (78 : Fin 128)) (range207 z hz) (range880 z hz)

theorem range1999 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b1999 (u1999 z) :=
  Interval.add (Block015.row_sound (79 : Fin 128)) (range189 z hz) (range878 z hz)

theorem range2000 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2000 (u2000 z) :=
  Interval.add (Block015.row_sound (80 : Fin 128)) (range193 z hz) (range880 z hz)

theorem range2001 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2001 (u2001 z) :=
  Interval.mul (Block015.row_sound (81 : Fin 128)) (range1997 z hz) (range2000 z hz)

theorem range2002 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2002 (u2002 z) :=
  Interval.mul (Block015.row_sound (82 : Fin 128)) (range1998 z hz) (range1999 z hz)

theorem range2003 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2003 (u2003 z) :=
  Interval.neg (Block015.row_sound (83 : Fin 128)) (range2002 z hz)

theorem range2004 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2004 (u2004 z) :=
  Interval.add (Block015.row_sound (84 : Fin 128)) (range2001 z hz) (range2003 z hz)

theorem range2005 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2005 (u2005 z) :=
  Interval.add (Block015.row_sound (85 : Fin 128)) (range176 z hz) (range878 z hz)

theorem range2006 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2006 (u2006 z) :=
  Interval.add (Block015.row_sound (86 : Fin 128)) (range177 z hz) (range880 z hz)

theorem range2007 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2007 (u2007 z) :=
  Interval.mul (Block015.row_sound (87 : Fin 128)) (range1997 z hz) (range2006 z hz)

theorem range2008 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2008 (u2008 z) :=
  Interval.mul (Block015.row_sound (88 : Fin 128)) (range1998 z hz) (range2005 z hz)

theorem range2009 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2009 (u2009 z) :=
  Interval.neg (Block015.row_sound (89 : Fin 128)) (range2008 z hz)

theorem range2010 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2010 (u2010 z) :=
  Interval.add (Block015.row_sound (90 : Fin 128)) (range2007 z hz) (range2009 z hz)

theorem range2011 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2011 (u2011 z) :=
  Interval.add (Block015.row_sound (91 : Fin 128)) (range176 z hz) (range1880 z hz)

theorem range2012 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2012 (u2012 z) :=
  Interval.add (Block015.row_sound (92 : Fin 128)) (range177 z hz) (range1882 z hz)

theorem range2013 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2013 (u2013 z) :=
  Interval.mul (Block015.row_sound (93 : Fin 128)) (range1881 z hz) (range2012 z hz)

theorem range2014 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2014 (u2014 z) :=
  Interval.mul (Block015.row_sound (94 : Fin 128)) (range1990 z hz) (range2011 z hz)

theorem range2015 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2015 (u2015 z) :=
  Interval.neg (Block015.row_sound (95 : Fin 128)) (range2014 z hz)

theorem range2016 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2016 (u2016 z) :=
  Interval.add (Block015.row_sound (96 : Fin 128)) (range2013 z hz) (range2015 z hz)

theorem range2017 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2017 (u2017 z) :=
  Interval.add (Block015.row_sound (97 : Fin 128)) (range176 z hz) (range1304 z hz)

theorem range2018 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2018 (u2018 z) :=
  Interval.add (Block015.row_sound (98 : Fin 128)) (range177 z hz) (range1782 z hz)

theorem range2019 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2019 (u2019 z) :=
  Interval.mul (Block015.row_sound (99 : Fin 128)) (range1928 z hz) (range2018 z hz)

theorem range2020 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2020 (u2020 z) :=
  Interval.mul (Block015.row_sound (100 : Fin 128)) (range1929 z hz) (range2017 z hz)

theorem range2021 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2021 (u2021 z) :=
  Interval.neg (Block015.row_sound (101 : Fin 128)) (range2020 z hz)

theorem range2022 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2022 (u2022 z) :=
  Interval.add (Block015.row_sound (102 : Fin 128)) (range2019 z hz) (range2021 z hz)

theorem range2023 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2023 (u2023 z) :=
  Interval.mul (Block015.row_sound (103 : Fin 128)) (range1587 z hz) (range2018 z hz)

theorem range2024 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2024 (u2024 z) :=
  Interval.mul (Block015.row_sound (104 : Fin 128)) (range1954 z hz) (range2017 z hz)

theorem range2025 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2025 (u2025 z) :=
  Interval.neg (Block015.row_sound (105 : Fin 128)) (range2024 z hz)

theorem range2026 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2026 (u2026 z) :=
  Interval.add (Block015.row_sound (106 : Fin 128)) (range2023 z hz) (range2025 z hz)

theorem range2027 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2027 (u2027 z) :=
  Interval.add (Block015.row_sound (107 : Fin 128)) (range176 z hz) (range1684 z hz)

theorem range2028 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2028 (u2028 z) :=
  Interval.add (Block015.row_sound (108 : Fin 128)) (range177 z hz) (range1686 z hz)

theorem range2029 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2029 (u2029 z) :=
  Interval.mul (Block015.row_sound (109 : Fin 128)) (range1963 z hz) (range2028 z hz)

theorem range2030 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2030 (u2030 z) :=
  Interval.mul (Block015.row_sound (110 : Fin 128)) (range1964 z hz) (range2027 z hz)

theorem range2031 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2031 (u2031 z) :=
  Interval.neg (Block015.row_sound (111 : Fin 128)) (range2030 z hz)

theorem range2032 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2032 (u2032 z) :=
  Interval.add (Block015.row_sound (112 : Fin 128)) (range2029 z hz) (range2031 z hz)

theorem range2033 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2033 (u2033 z) :=
  Interval.add (Block015.row_sound (113 : Fin 128)) (range198 z hz) (range1882 z hz)

theorem range2034 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2034 (u2034 z) :=
  Interval.mul (Block015.row_sound (114 : Fin 128)) (range1890 z hz) (range1990 z hz)

theorem range2035 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2035 (u2035 z) :=
  Interval.mul (Block015.row_sound (115 : Fin 128)) (range2033 z hz) (range1881 z hz)

theorem range2036 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2036 (u2036 z) :=
  Interval.neg (Block015.row_sound (116 : Fin 128)) (range2035 z hz)

theorem range2037 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2037 (u2037 z) :=
  Interval.add (Block015.row_sound (117 : Fin 128)) (range2034 z hz) (range2036 z hz)

theorem range2038 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2038 (u2038 z) :=
  Interval.mul (Block015.row_sound (118 : Fin 128)) (range1890 z hz) (range2012 z hz)

theorem range2039 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2039 (u2039 z) :=
  Interval.mul (Block015.row_sound (119 : Fin 128)) (range2033 z hz) (range2011 z hz)

theorem range2040 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2040 (u2040 z) :=
  Interval.neg (Block015.row_sound (120 : Fin 128)) (range2039 z hz)

theorem range2041 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2041 (u2041 z) :=
  Interval.add (Block015.row_sound (121 : Fin 128)) (range2038 z hz) (range2040 z hz)

theorem range2042 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2042 (u2042 z) :=
  Interval.add (Block015.row_sound (122 : Fin 128)) (range176 z hz) (range1805 z hz)

theorem range2043 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2043 (u2043 z) :=
  Interval.add (Block015.row_sound (123 : Fin 128)) (range177 z hz) (range1807 z hz)

theorem range2044 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2044 (u2044 z) :=
  Interval.mul (Block015.row_sound (124 : Fin 128)) (range1806 z hz) (range2043 z hz)

theorem range2045 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2045 (u2045 z) :=
  Interval.mul (Block015.row_sound (125 : Fin 128)) (range1833 z hz) (range2042 z hz)

theorem range2046 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2046 (u2046 z) :=
  Interval.neg (Block015.row_sound (126 : Fin 128)) (range2045 z hz)

theorem range2047 (z : Root.Vector) (hz : Root.InBox z) :
    Interval.Contains b2047 (u2047 z) :=
  Interval.add (Block015.row_sound (127 : Fin 128)) (range2044 z hz) (range2046 z hz)

end DiskCovering.N27.Upper.Circuit
