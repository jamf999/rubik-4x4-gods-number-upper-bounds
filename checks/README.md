# Checks

These programs do not repeat the large searches.  They test that the parts of this repository fit together: that the Lean definitions
mean what the search programs mean, that Lean uses exactly the axioms that the paper lists, and that every number in the paper has
a source.

    ./run_all.sh

runs everything except `two_routes.py` and `lean_build.py` and writes the results to `output/`.  This takes about one minute on an Apple M4 and at most 1.5 GB of memory for one
program.  The files that are in `output/` now come from such a run and from one run of each of the other two.

Requirements: Python 3 with NumPy.  `lean_axioms.py` needs a finished `lake build` in `../lean`.  `extra_certificates.py`, `two_routes.py` and one part of
`published_counts.py` compile C++ programs that run only on a Mac with `clang++`; elsewhere `run_all.sh` leaves them out with a message.

| Program | What it checks | Result in `output/` |
|---|---|---|
| `lean_layers.py` | Breadth-first searches of a few layers from the goals of stages 1, 2 and 3, with the definitions and move sets read from the Lean files.  The numbers of states must equal those in the logs of the search programs.  The part `columns` does the same for the lists of good columns: it extends them by the symmetries and computes the first layer of stage 1 around them. | `lean_layers_*.txt` |
| `solutions.py` | 200 complete solutions in BTM and 516 in SSTM, written by the second programs, are played in the Lean model.  After every stage the Lean definition of its goal must hold. | `solutions.txt` |
| `small_facts.py` | The sizes in Sections 2 to 4 of the paper: states, move sets, the twelve patterns, 2,048 legal sets, and the numbers of classes under the symmetries (by Burnside's lemma). | `small_facts_facts.txt`, `small_facts_classes.txt` |
| `cube3_order.py` | The group in the axiom `cube3_diameter` has the order of the 3×3×3 cube group. | `cube3_order.txt` |
| `extra_certificates.py` | For 56 of the 16,021 classes in SSTM that need certificates there are two sets of certificates, one from each side.  `programs/upper/paper_combo/pilot/cert_t.cpp` checks both. | `extra_certificates.txt` |
| `published_counts.py` | Numbers in the paper against numbers that other people published in 2015 and 2026. | `published_counts.txt` |
| `lee_words.py` | The 56 words that C.-H. Lee published for stage 3 in BTM with compound moves, played on our 224 states at distance 15: each state is solved by exactly one word, which has as many moves as our solution. | `lee_words.txt` |
| `lean_axioms.py` | The Lean files declare exactly the 12 axioms of `../README.md`; each of 36 theorems uses exactly the axioms that it should; `sorry` and `native_decide` do not occur. | `lean_axioms.txt` |
| `paper_numbers.py` | Every row of `../NUMBERS.md` against the lines that it cites; every long number in the paper against `../NUMBERS.md`. | `paper_numbers.txt` |
| `paths.py` | Every file that the Lean comments, the README files and the paper name is in this repository, or is one of the large data files in `../DATA.md`. | `paths.txt` |
| four scripts in `../scripts` with `--check` | The files in `../programs` have the checksums in `../programs/MANIFEST.txt`, and those in `../programs/data` also the ones in `../DATA.md`; the generated Lean tables, the figure and the example in the paper are up to date. | `generated.txt` |
| `two_routes.py` | **Not part of `run_all.sh`.**  The scan for SSTM with exactly the two routes of the paper, made with the first program, leaves the same 16,021 classes as that of the second program.  Needs the data folders `stage1p_sstm51_p12`, `stage1p_sstm_zg9` and `pilot_s2z_sstm9` in `$CUBE_DATA`, which are not in this repository (see `../DATA.md`), 1.9 GB of memory and 5 to 7 minutes. | `two_routes.txt` |
| `lean_build.py` | **Not part of `run_all.sh`.**  Builds the Lean project from a fresh copy of its source files; measures time and memory.  Needs a Mac, 4 GB of memory and one to two minutes. | `lean_build.txt` |

`lean_model.py` reads the tables and move sets from the Lean files, for the other programs.  The predicates that Lean defines by formulas
(such as `InP12` and `chi`) are written out again there in Python.  This translation was made by hand.  `classes51.py` translates the classes and certificates
in SSTM from the numbering of the second program to that of the first, for `extra_certificates.py` and `two_routes.py`.
`lee_words.txt` is not ours: it is an unchanged copy of the file words.txt in the folder solver/bt49/tail
of the archive by Chi-Hsuan Lee, doi 10.5281/zenodo.25519972, licence CC BY 4.0.

**What the checks do not show.**  They compare the beginning of each search, samples of solutions, and totals.  They do not show that the large
searches are correct.  For that there are the second programs (see `../DATA.md` and Section 10 of the paper).
