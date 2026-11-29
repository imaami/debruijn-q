Programs for the draft "Three open questions on de Bruijn sequences"
(28 November 2026, fourth version (4.2))

Put the files into one directory. The Python programs need Python 3.8
or later and no other library. enumerate.c needs a C compiler.

  python3 dbcheck.py               tests the basic functions
  python3 max_discrepancy.py       Section 3; a few seconds
  python3 max_discrepancy.py 1100000
                                   the same with every pair (k, n) with
                                   k = 2, ..., 10 or k = 16 and
                                   k^n <= 1100000; several minutes
  python3 max_discrepancy.py 3 4   prints one sequence with the largest
                                   discrepancy for k = 3, n = 4
  python3 order2_chain.py          Section 4, k = 6..300; half a minute
  python3 order2_chain.py 600      Section 4, k = 6..600, and the count
                                   of the chains for k = 7; two minutes.
                                   Both also build the sequences and
                                   squares of [San60], [Til80] and
                                   [Etz91] up to the same k and test
                                   the sequences printed in [FO56] and
                                   [Sam57]
  python3 order2_chain.py print 11 prints the chain for k = 11
  python3 witnesses.py             Section 4.8
  python3 uniform_tree.py          Section 5; half a minute
  cc -O2 -o enumerate enumerate.c
  ./enumerate 3 3                  all sequences for k = 3, n = 3
  ./enumerate 2 6                  about a minute
  ./enumerate 5 2                  about five minutes

results.txt is the output of these programs on one machine.

The Python programs are written from the text of the proofs. They check
a statement with assert and stop with an error if it is false. So they
must not be run with python3 -O, which turns the assert statements off.
enumerate.c prints a histogram and compares it with nothing; the numbers
in the text are read from its output.
