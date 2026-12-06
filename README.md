# Thomassé’s directed path conjecture

If every vertex of an oriented graph has at least $d$ outgoing edges, how far can you follow the arrows without visiting a vertex twice? Stéphan Thomassé posed this question at Oberwolfach in 2005. [Original question (Problem 1)](https://www.sfu.ca/~mohar/Problems/P0501Oberwolfach1.html)

**Theorem.** For every integer $d \ge 1$, every finite nonempty oriented graph of minimum outdegree at least $d$ contains a directed path of length $2d$.

An *oriented graph* is obtained by giving each edge of a simple undirected graph a direction. The *outdegree* of a vertex is the number of arrows leaving it. A directed path of length $2d$ follows $2d$ arrows through $2d+1$ distinct vertices.

## Why the bound is sharp

Arrange $2d+1$ vertices in a circle. From each vertex, draw an arrow to each of the next $d$ vertices clockwise. Every vertex has outdegree $d$. Following consecutive vertices gives a path of length $2d$ that visits every vertex. One more step would have to revisit a vertex.

[Read the paper by Jake Brukhman (PDF)](thomasse-all-degrees.pdf) · [TeX source](main.tex) · [Lean verification](lean/README.md)
