# The first 65 records for the minimum spread of three squares

## Original statement

For a positive integer $k$ with a representation $k=x^2+y^2+z^2$ in integers $x\ge y\ge z\ge0$, let $s_3(k)$ be the least possible $x-z$. Skip integers with no representation. Call $k$ a record if $s_3(k)$ exceeds the minimum spread at every smaller positive representable integer. List the record positions in increasing order as $a(1),a(2),\ldots$.

The first $65$ positions, read in order, are

$1,4,10,16,37,58,64$

$130,148,232,256,445,520,592$

$928,1024,1780,2080,2368,3712,4096$

$7120,8320,9472,14848,16384,28480,33280$

$37888,59392,65536,113920,133120,151552,237568$

$262144,455680,532480,606208,950272,1048576,1822720$

$2129920,2424832,3801088,4194304,7290880,8519680,9699328$

$15204352,16777216,29163520,34078720,38797312,60817408,67108864$

$116654080,136314880,155189248,243269632,268435456,466616320,545259520$

$620756992,973078528$

Call a record primitive if it is not four times an earlier record. Through $445$ the primitive records are exactly $1,10,37,58,130,445$, with minimum spreads $1,3,6,7,9,17$ respectively.

At $445=20^2+6^2+3^2$ all three roots are positive and the spread is minimal. Every representation of any earlier record requires a zero root.

## Source or original work

Nenad Mićić supplies the table and triples. Eberhard R. Hilf's A051952 identifies the earlier primitive positions lacking a positive triple. Open Math Agents credits jaredwilder for the check through 445. The full table is a computational report.

## Definitions and assumptions

The table starts at index $1$. Only positive positions are listed. Zero is allowed among the three roots. The classification of primitive positions here stops at $445$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Record positions for the smallest spread in sums of three squares

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A395/A395008.seq

Paper 6b2bc826ca2843b0b3996bd6 / 6 / root

SHA-256: 240a22e34f46ed0f4da16741df720e8c5a48c2f34584e3791467c96882e1313f

Nenad Mićić, OEIS A395008, revision thirty three, lines two through nine, including the linked table through index sixty five, and examples on lines twelve through fifteen.

%S A395008 1,4,10,16,37,58,64,130,148,232,256,445,520,592,928,1024,1780,2080,
%T A395008 2368,3712,4096,7120,8320,9472,14848,16384,28480,33280,37888,59392,
%U A395008 65536,113920,133120,151552,237568,262144,455680,532480,606208,950272,1048576,1822720,2129920,2424832,3801088,4194304
%N A395008 Numbers k representable as a sum of three squares at which the minimal three-square spread s3(k) reaches a new record value, where s3(k) is the least value of x-z over all representations k = x^2 + y^2 + z^2 with x >= y >= z >= 0.
%C A395008 s3(k) is defined exactly when k is a sum of three squares; i.e., k is not of the form 4^a*(8b+7) (Legendre). It is the spread of the "most balanced" three-square representation. s3(k) = 0 iff k = 3*m^2, then x = y = z = m. This sequence lists the k where s3 reaches a new maximum.
%C A395008 The first six primitive record locations (terms not equal to 4 times an earlier record) are 1, 10, 37, 58, 130, 445, with respective spreads 1, 3, 6, 7, 9, 17. Since a sum of three squares is divisible by 4 only when all three squares are even, every representation of 4*k halves to one of k and conversely, giving s3(4*k) = 2*s3(k).
%C A395008 Five of these six primitive seeds (1, 10, 37, 58, 130) are among the initial terms of A051952; the sixth seed 445 = 20^2 + 6^2 + 3^2 is a sum of three positive squares and is not in A051952.
%H A395008 Nenad Micic, <a href="/A395008/b395008.txt">Table of n, a(n) for n = 1..65</a>
%H A395008 Nenad Micic, <a href="https://github.com/nmicic/three-square-balance">Author's repository (programs, b-file, scan artifacts)</a>
%F A395008 Conjecture: a(n) = 4*a(n-5) for n >= 13, with initial terms a(1)..a(12) = 1, 4, 10, 16, 37, 58, 64, 130, 148, 232, 256, 445.
%e A395008 k = 1: 1 = 1^2+0^2+0^2, spread 1-0 = 1 (first record).
%e A395008 k = 10: 10 = 3^2+1^2+0^2, spread 3-0 = 3 (new record).
%e A395008 k = 37: 37 = 6^2+1^2+0^2, spread 6-0 = 6 (new record).
%e A395008 k = 445: 445 = 20^2+6^2+3^2, spread 20-3 = 17 (new record; first record whose tightest triple has all three parts positive).
