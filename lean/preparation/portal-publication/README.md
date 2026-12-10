# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Schulte’s OEIS A060693 conjecture on the alternating quadratic peak moment of Schröder paths

## Original statement

    For nonnegative integers $n$ and $k$, let $T(n,k)$ be the number of Schröder paths from $(0,0)$ to $(2n,0)$ with exactly $k$ peaks. The permitted steps are $U=(1,1)$, $D=(1,-1)$ and $H=(2,0)$. Every vertex must have nonnegative height. A peak is a pair of consecutive steps $UD$.
    
    Prove that for every $n\ge 0$,
    $$
    \sum_{k=0}^{n}(-1)^k T(n,k)(n+1-k)^2 = 1+n+n^2.
    $$

## Source or original work

    Werner Schulte, The On-Line Encyclopedia of Integer Sequences, A060693, FORMULA, conjecture of January 11, 2017. The path count is defined in NAME and COMMENTS.

## Definitions and assumptions

    The empty path is counted at $n=k=0$. Horizontal steps on the horizontal axis are allowed. The sum is evaluated over the integers. In Lean, $T$ is defined by the equivalent first-return recurrence, with $T(n,-1)=0$ by convention. For $n,k\ge 0$ the recurrence is
    $$
    T(0,k)=\begin{cases}1,&k=0,\\0,&k>0,\end{cases}
    $$
    $$
    T(n+1,k)=T(n,k)+T(n,k-1)+\sum_{i=1}^{n}\sum_{j=0}^{k}T(i,j)T(n-i,k-j).
    $$
    The three terms count paths beginning with $H$, paths beginning with $UD$, and paths beginning with $U$ whose first return follows a nonempty inner Schröder path of semilength $i$, respectively.
