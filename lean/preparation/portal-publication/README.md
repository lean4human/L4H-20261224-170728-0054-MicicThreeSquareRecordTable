# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The first 65 records for the minimum spread of three squares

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
