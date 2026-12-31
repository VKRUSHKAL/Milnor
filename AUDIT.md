# How the formal statement corresponds to Theorem 1.1

The two assertions to compare with the paper are in [Theorem11.lean](Theorem11.lean). The geometric lower bound has its own short proof in [MarkedEnds.lean](MarkedEnds.lean). For a check of the formulation that does not require reading the proof, start with [Specification.lean](Correspondence/Specification.lean) and [Signed.lean](Correspondence/Signed.lean).

## Quantifiers

Fix a knot $K$ in the unit three-sphere and any oriented diagram $D$ of it. Write $r$ for the number of Seifert circles. The first conclusion of `MarkedEnds.theorem_1_1` is

$$
\forall F\subset\mathbb R^4,\ \forall g\in\mathbb N,\quad
F\text{ is a smooth slice surface of type }(g,1,0)\text{ for }K
\ \Longrightarrow\ w(D)-r+1\leq 2g.
$$

Here $(g,1,0)$ means genus $g$, one boundary component and zero punctures. All subtractions in the bound take place in $\mathbb Z$. The only input concerning the diagram is that it represents $K$. The hypotheses impose no positivity, braid, ribbon, prescribed handle presentation, movie, or resolution condition. Placing the universal quantifiers on $D$ and $F$ in the other order gives the statement in the paper.

The second conclusion assumes that every crossing of this diagram is positive. It asserts existence of a canonical surface, the type $(g_4(K),1,0)$ for every surface made by the specified construction, existence of a smooth filling of genus $g_4(K)$, and

$$
g_3(K)=g_4(K),\qquad 2g_4(K)=w(D)-r+1 .
$$

The positive clause is independent of the choice or even the supply of $F$ in the first clause. A separate statement, `genus_of_canonical`, takes a genus assigned to $S$ independently and proves $g(S)=g_4(K)$ by uniqueness of the surface type.

## Checks on the objects

**The surface.** [`Knot.IsSliceSurface`](Canon/Knot/Slice.lean) is a predicate on an actual subset of $\mathbb R^4$. Smooth local ambient charts simultaneously straighten the ball and the surface. Intersection with the unit sphere equals the given knot. [`Surface.IsOfType`](Canon/Surface/Basic.lean) specifies its homeomorphism type. With one boundary circle an orientation can be chosen to induce either knot orientation.

Three comparisons address possible differences in convention.

* [`SignedInputs.inputs_iff`](Correspondence/SignedInputs.lean) proves equivalence of the input descriptions for the **same** $F,g,w,r$. In the coordinate description, the surface is locally the zero set of two regular equations in the ball, transverse to the sphere at the boundary. Its topological model is the double of a planar disk with $g$ holes, with one open disk deleted. The equivalence quantifies over representatives of the boundary diagram. It does not infer the equivalence from the genus bound.
* [`SurfaceCheck.filling_iff_rank`](Correspondence/SurfaceRank.lean) tests the genus without requiring the input surface to be presented by a model. It uses compactness, connectedness, smooth local charts, the boundary, orientability and rank $2g$ of the group of continuous circle-valued functions modulo functions with a continuous real argument. Both directions are proved.
* The main statement uses the usual neat boundary convention. If properness allows tangency to the sphere, [`MarkedEnds.proper_signed_bound`](Correspondence/Application.lean) proves the same estimate. The [boundary perturbation](Correspondence/ProperInputs.lean) may change the interior of the surface. It fixes the boundary pointwise and preserves genus. The sets of attainable genera agree under the two conventions.

**The knot and diagram.** The coordinate version starts with a smooth $2\pi$-periodic embedded space curve (injective modulo the period). Its plane projection has nonzero velocity, transverse double points and no triple points. A smooth ambient isotopy of $S^3$ takes the boundary to the inverse stereographic image of this representative. The formal connection to the finite diagram is made in [SignedInputs.lean](Correspondence/SignedInputs.lean). Thus the drawn projection need not be the projection of the boundary in the original position of the filling.

**Writhe.** The upper tangent followed by the lower tangent determines the sign in oriented plane coordinates. Positive and negative crossings are counted as points of the plane. Finiteness is proved. [OrientationCheck.lean](Correspondence/OrientationCheck.lean) checks the sign of the inverse stereographic chart using the outward normal first. Its determinant is $8/(1+\|x\|^2)^3$. For the paper's half-space $x_1\geq 0$, positive boundary coordinates are $(x_2,-x_3,x_4)$. The normal into a double interval at the outer end points inward. The end determinant therefore contributes the negative of the writhe sign there. This accounts for the sign in the local convention.

**Seifert circles.** [`seifert_iff`](MarkedEnds.lean) characterizes the boundary smoothing by joining incoming to outgoing rays, independently of bit labels. The coordinate definition follows the curve to the next crossing and continues along the other branch in its forward direction. The crossingless knot contributes one circle. [`MarkedEnds.exact_iff`](Correspondence/Application.lean) identifies the code formulation of the inequality with this coordinate formulation. [`same_resolution`](Theorem11.lean) also identifies the boundary state with the resolution used to index the disks of Seifert's construction.

**Nonvacuity.** [Witness.lean](Witness.lean) constructs simultaneous inputs using $T_{3,2}$, with $w=3$ and $r=2$. This test is independent of the lower-bound argument. The general proof of attainment uses a separate construction for every positive diagram.

A direct sign check on this example is useful. For $a=1/\sqrt{2}$ the [curve](Canon/Knot/Torus.lean) has complex coordinates $(ae^{2it},ae^{3it})$. In the stereographic chart the plane angle is $2t$, the radius is $a/(1-a\sin 3t)$ and the height is $a\cos 3t/(1-a\sin 3t)$. The crossing pairs are $t,t+\pi$ with $\sin 3t=0$. In the positive radial and angular unit frame the upper and lower velocities are $(3a^2,2a)$ and $(-3a^2,2a)$. Their determinant is $12a^3>0$ at all three crossings. This is a hand check of the convention. The formal example uses the closed braid construction.

## Comparing the proof with the paper

A *movie* means one sequence of plane diagrams and elementary events. In particular the proof needs no theorem on moves relating two different movies of the same surface.

1. **From the surface to the movie.** [`Knot.IsSliceSurface.exists_planeMovie`](Canon/Lemmas/Knot/SliceMovie.lean) starts from the surface hypothesis. Removing a disk gives a connected cobordism of Euler characteristic $-2g$ from a crossingless circle to a diagram of the boundary knot. The proof cuts a Morse presentation into slabs. A [Reidemeister comparison](Canon/Lemmas/Diagram/PlaneReidemeister.lean) reaches the specified diagram. The [movie calculation](Positive/PlaneFilm.lean) puts the initial disk back into the count.
2. **Local resolutions.** A double curve is read through successive diagrams. A triple point appears as a type III event. The two three-crossing pictures give the six ends on its linking sphere. [TripleLink.lean](Positive/TripleLink.lean) relates the allowed choices to the local circuit count. The separate [table](Correspondence/Table.lean) and [tetrahedron](Correspondence/Tetrahedron.lean) checks compare the $4+4+2$ choices and the checkerboard formula $n+4=2k+|J|$ with the paper. The proof of the genus estimate uses the local circuit and completion rules directly.
3. **Selecting a resolution.** The proof of [`Chain.even_ordinary`](ParityComparison.lean) follows the short *Counting marked ends* revision of Lemma 4.7. At fixed arrows the two kinds of marked labelings contribute $N+2N_2$. After erasing the marked $1$, the local completion pairing gives even fibres over the entire erased assignment. This proves $N$ even in the free case. Some local lemmas retain the historical namespace `SaddlePath`. The genus proof never follows a global path. The identities for the mod-two chain in the longer draft are available for comparison and are absent from the dependency graph of the bound.
4. **Closed components.** With the boundary arrows fixed, count compatible pairs in both orders. For a resolution admitting compatible arrows, the number of choices is $2^q$, where $q$ is the number of closed components. Counting by arrows gives odd parity. Hence some compatible resolution has $q=0$. The [Euler estimate](MarkedEnds.lean) for these glued pieces is
   $$1-2g+w\ \leq\ \#\{\text{components}\}\ \leq\ r.$$
5. **Equality.** [`Canonical.BuiltFrom`](Canonical.lean) retains a straightened plane layout, disks bounded by the smoothed circles, the bands in the crossing windows and an ambient isotopy carrying the boundary back to $K$. Its definition has no genus or minimality hypothesis. The separate theorem `Canonical.type_and_count` shows the surface is a Seifert surface and proves $2g(S)+r=c+1$ for $c$ crossings. [`positive_at_projection`](Theorem11.lean) allows the original plane representative to be specified before constructing the surface. The straightening is by numbered plane isotopy. For $c=w$, [pushing the interior into the ball](Canon/Lemmas/Knot/SeifertSlice.lean) realizes equality. The proof provides witnesses for the minima, so the empty-set convention for natural-number infima plays no role.

## Scope of the evidence

The comparison with the paper has a precise limit. Its Theorem 1.2 asks for a smooth embedded resolution of a **given** projection supported in an **arbitrary** neighborhood of its singular set. The formal proof constructs movie data and proves the required numerical and component estimates. It does not establish that prescribed-neighborhood assertion. The immersed case, unknotting, four-manifold applications and the separate calculation for the whole family of torus knots are outside this check.

The kernel checks formal implications. The equivalences, witnesses and sign computations reduce the work of reviewing their interpretation. A human reviewer should still read the definitions of the surface, the projection and the disk-and-band construction against the conventions of the paper. In particular, the statement about canonical surfaces quantifies over the choices in the displayed construction. It makes no uniqueness claim about Seifert surfaces or their ambient isotopy classes.
