# Parts of an earlier recheck that are still used

An earlier version of this project proved SSTM ≤ 52, and that bound was rechecked with independent programs. This folder contains only those parts of
the recheck that the paper still uses for SSTM ≤ 51. In the comments "the author" is the writer of the first programs and "the reviewer" the writer
of these.

| File | Contents |
|---|---|
| `cube.h` | a model of the cube, built from integer coordinates |
| `pairing.h` | the complete search for bad pairings (Section 4.3 of the paper) |
| `columns.h`, `family.h`, `s1.h` | columns and their classes, stage 2 with all 36 single-layer turns, stage 1 as bit sets |
| `geocheck.cpp` | compares `cube.h` with `../up4.h`; `./geocheck MAP` writes the translation between the two numberings to the file MAP |
| `test_pairing.cpp` | tests of `pairing.h`: legal sets, planted pairings, and 400 small problems against brute force |

They are used by

- `../paper_combo/pilot/cert_t.cpp`, the older checker that confirmed the certificates of Computation 8.6 (it needs MAP);
- `../sstm51_review/cross.cpp`, which decides wing sets of the SSTM 51 recheck a second time with `pairing.h`;
- `checks/extra_certificates.py` in the main folder, which runs `geocheck` and `cert_t` on the certificates for the 56 classes of Remark 8.8.

To build and run the two tests (23 s, 0.02 GB; the logs are in `logs/`):

    for p in geocheck test_pairing; do clang++ -O3 -std=c++17 -mcpu=native -o $p $p.cpp; done
    ./geocheck MAP
    ./test_pairing
