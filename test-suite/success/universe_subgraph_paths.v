(* Computing the constraints between some universes of the graph, as
   Print Universes Subgraph does, explored every path through the
   other universes: here 2^40 paths from a0 to a40. *)

Universes a0 b1 c1 a1 b2 c2 a2 b3 c3 a3 b4 c4.
Universes a4 b5 c5 a5 b6 c6 a6 b7 c7 a7 b8 c8.
Universes a8 b9 c9 a9 b10 c10 a10 b11 c11 a11 b12 c12.
Universes a12 b13 c13 a13 b14 c14 a14 b15 c15 a15 b16 c16.
Universes a16 b17 c17 a17 b18 c18 a18 b19 c19 a19 b20 c20.
Universes a20 b21 c21 a21 b22 c22 a22 b23 c23 a23 b24 c24.
Universes a24 b25 c25 a25 b26 c26 a26 b27 c27 a27 b28 c28.
Universes a28 b29 c29 a29 b30 c30 a30 b31 c31 a31 b32 c32.
Universes a32 b33 c33 a33 b34 c34 a34 b35 c35 a35 b36 c36.
Universes a36 b37 c37 a37 b38 c38 a38 b39 c39 a39 b40 c40.
Universes a40.
Constraint a0 <= b1, a0 <= c1, b1 <= a1, c1 <= a1.
Constraint a1 <= b2, a1 <= c2, b2 <= a2, c2 <= a2.
Constraint a2 <= b3, a2 <= c3, b3 <= a3, c3 <= a3.
Constraint a3 <= b4, a3 <= c4, b4 <= a4, c4 <= a4.
Constraint a4 <= b5, a4 <= c5, b5 <= a5, c5 <= a5.
Constraint a5 <= b6, a5 <= c6, b6 <= a6, c6 <= a6.
Constraint a6 <= b7, a6 <= c7, b7 <= a7, c7 <= a7.
Constraint a7 <= b8, a7 <= c8, b8 <= a8, c8 <= a8.
Constraint a8 <= b9, a8 <= c9, b9 <= a9, c9 <= a9.
Constraint a9 <= b10, a9 <= c10, b10 <= a10, c10 <= a10.
Constraint a10 <= b11, a10 <= c11, b11 <= a11, c11 <= a11.
Constraint a11 <= b12, a11 <= c12, b12 <= a12, c12 <= a12.
Constraint a12 <= b13, a12 <= c13, b13 <= a13, c13 <= a13.
Constraint a13 <= b14, a13 <= c14, b14 <= a14, c14 <= a14.
Constraint a14 <= b15, a14 <= c15, b15 <= a15, c15 <= a15.
Constraint a15 <= b16, a15 <= c16, b16 <= a16, c16 <= a16.
Constraint a16 <= b17, a16 <= c17, b17 <= a17, c17 <= a17.
Constraint a17 <= b18, a17 <= c18, b18 <= a18, c18 <= a18.
Constraint a18 <= b19, a18 <= c19, b19 <= a19, c19 <= a19.
Constraint a19 <= b20, a19 <= c20, b20 <= a20, c20 <= a20.
Constraint a20 <= b21, a20 <= c21, b21 <= a21, c21 <= a21.
Constraint a21 <= b22, a21 <= c22, b22 <= a22, c22 <= a22.
Constraint a22 <= b23, a22 <= c23, b23 <= a23, c23 <= a23.
Constraint a23 <= b24, a23 <= c24, b24 <= a24, c24 <= a24.
Constraint a24 <= b25, a24 <= c25, b25 <= a25, c25 <= a25.
Constraint a25 <= b26, a25 <= c26, b26 <= a26, c26 <= a26.
Constraint a26 <= b27, a26 <= c27, b27 <= a27, c27 <= a27.
Constraint a27 <= b28, a27 <= c28, b28 <= a28, c28 <= a28.
Constraint a28 <= b29, a28 <= c29, b29 <= a29, c29 <= a29.
Constraint a29 <= b30, a29 <= c30, b30 <= a30, c30 <= a30.
Constraint a30 <= b31, a30 <= c31, b31 <= a31, c31 <= a31.
Constraint a31 <= b32, a31 <= c32, b32 <= a32, c32 <= a32.
Constraint a32 <= b33, a32 <= c33, b33 <= a33, c33 <= a33.
Constraint a33 <= b34, a33 <= c34, b34 <= a34, c34 <= a34.
Constraint a34 <= b35, a34 <= c35, b35 <= a35, c35 <= a35.
Constraint a35 <= b36, a35 <= c36, b36 <= a36, c36 <= a36.
Constraint a36 <= b37, a36 <= c37, b37 <= a37, c37 <= a37.
Constraint a37 <= b38, a37 <= c38, b38 <= a38, c38 <= a38.
Constraint a38 <= b39, a38 <= c39, b39 <= a39, c39 <= a39.
Constraint a39 <= b40, a39 <= c40, b40 <= a40, c40 <= a40.

Timeout 10 Print Universes Subgraph (a0 a40).
