#!/usr/bin/env python3
"""Section 4.8 of the paper: five de Bruijn sequences of order n with
discrepancy n.

  python3 witnesses.py
"""
from dbcheck import discrepancy, discrepancy_slow, is_de_bruijn

WITNESS = {
    (3, 3): "000221211010202100122201112",
    (3, 4): """
        00001202120102101122100211212200220121020011110222
        0201100101222211010002022121112""",
    (4, 3): """
        00021213323100113201220333120200311102322301013130
        22210303211233""",
    (3, 5): """
        00220102011122102212001211200020022111110202220110
        01001222221102101010001202202210111121002020212010
        02112122210000112220011011022220210011101221122000
        00222121210200101121110002122122020001021112020101
        2120211010220020120112012201210120021021211""",
    (5, 3): """
        20214042133301221041442331000431212324401304032114
        32300142220343411134020023141242430334201101022344
        4103024131322400311204433""",
}

if __name__ == "__main__":
    for (k, n), text in WITNESS.items():
        seq = [int(ch) for ch in "".join(text.split())]
        assert len(seq) == k ** n
        assert is_de_bruijn(seq, k, n)
        d = discrepancy(seq, k)
        assert d == discrepancy_slow(seq, k) == n
        print(f"k={k} n={n}: de Bruijn sequence of length {len(seq)},"
              f" discrepancy {d}")
