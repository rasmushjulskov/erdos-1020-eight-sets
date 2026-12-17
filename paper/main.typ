#set document(title: "Eight-sets with no four pairwise disjoint members",
  description: "The eight-uniform case of Erdős problem 1020 with matching number at most three. Preprint. External peer review pending.",
  author: "Rasmus Hjulskov", date: none)
#let ink = rgb("#15232b")
#let accent = rgb("#155364")
#let quiet = rgb("#465e69")
#let rule = .5pt + rgb("#9caeb3")
#let small(body) = text(size: 9.2pt, tracking: .48pt, fill: accent, smallcaps(body))
#set page(paper: "a4", margin: (x: 25.5mm, top: 24mm, bottom: 23mm),
  header: context {
    if counter(page).get().first() > 1 {
      [#small[Eight-sets with no four pairwise disjoint members] #h(1fr) #small[Erdős 1020]]
      v(2pt)
      line(length: 100%, stroke: rule)
    }
  },
  footer: context {
    set text(size: 9pt, fill: quiet)
    [Preprint · External peer review pending #h(1fr) #counter(page).display("1")]
  })
#set text(font: "Libertinus Serif", lang: "en", size: 12.25pt, fill: ink)
#set par(justify: true, leading: .665em, spacing: .95em)
#set math.equation(numbering: none)
#show math.equation.where(block: true): set block(above: 9pt, below: 9pt)
#show raw: set text(font: "DejaVu Sans Mono", size: .85em, fill: accent)
#show link: set text(fill: accent)
#show heading.where(level: 1): it => block(above: 0pt, below: 11pt)[
  #text(size: 17pt, weight: "bold", it.body)]
#show heading.where(level: 2): it => block(above: 14pt, below: 7pt)[
  #text(size: 12.6pt, weight: "bold", fill: accent, it.body)]
#let sec(num, name) = {
  pagebreak()
  heading(level: 1)[#text(fill: accent)[#num.] #h(3pt) #name]
}
#let thm(body) = text(weight: "bold", fill: accent, body)
#let endproof = box(width: .57em, height: .57em, stroke: .65pt + accent)
#let tab(cols, ..cells) = block(above: 10pt, below: 10pt, width: 100%)[
  #set text(size: 10.8pt, number-type: "lining")
  #set par(justify: false, leading: .33em)
  #table(columns: cols, stroke: none, inset: (x: 4.2pt, y: 5pt),
    align: (x, y) => if x == 0 {left + horizon} else {right + horizon},
    table.hline(stroke: .75pt + accent),
    ..cells.pos().enumerate().map(((i, v)) =>
      if i < cols.len() {text(fill: accent, weight: "bold", v)} else {v}),
    table.hline(y: 1, stroke: rule), table.hline(stroke: .75pt + accent))
]
#let bc = math.binom
#let max33 = $8 thin 031 thin 231$
#let cap33 = $8 thin 030 thin 757$
#let next33 = $8 thin 030 thin 758$
#let cl = $7 thin 888 thin 725$
#let total = $13 thin 884 thin 156$
#let ag = math.op("Var")
#let refs = "https://github.com/Javilop/erdos-1020-six-sets/"
#let lp = refs + "blob/cecc1105fd6f865d55176f30244e2793e35e76ed/"
#let fc = "https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/"
#let bm = "https://github.com/bence-muk/erdos-matching-k3/blob/ba22d9910ec26a587a12d1aea72563448c012127/"

#align(center)[
  #small[Extremal set theory #h(9pt) · #h(9pt) Erdős problem 1020]
  #v(8pt)
  #text(size: 24pt, weight: "bold")[Eight-sets with no four\ pairwise disjoint members]
  #v(4pt)
  #text(size: 12pt)[Rasmus Hjulskov #h(7pt) · #h(7pt) 17 December 2026]
  #v(2pt)
  #text(size: 9.8pt)[#link("https://github.com/rasmushjulskov/erdos-1020-eight-sets")[`https://github.com/rasmushjulskov/erdos-1020-eight-sets`]]
]
#v(6pt)
#block(inset: (x: 13pt))[
  #set text(size: 10.8pt)
  #thm[Abstract.] At 33 points the family of all eight-sets meeting a fixed triple has 8,031,231 members. We prove that any family with no four pairwise disjoint members and no covering triple has at most 8,030,757 members. The proof combines six finite certificates with theorems on six- and seven-sets. This determines the unrestricted maximum and all equality cases for every ground-set size. A second argument determines the maximum subject to the covering restriction, with equality cases, for $n >= 36$. We also count labelled families near the maximum. The accompanying Lean development includes the finite inequalities and the lower-rank inputs.
]
#v(10pt)
= 1. The maximum and the gap
Write $[n]=\{1,dots,n\}$ and $bc([n],r)$ for its $r$-element subsets. A family $F subset.eq bc([n],r)$ is _admissible_ if no four of its members are pairwise disjoint. A _cover_ meets every member. For a triple $T subset.eq [n]$ define
$ S_(r)(T) = \{A in bc([n],r) : A inter T != emptyset\}, quad
  B_(r)(n) = bc(n,r) - bc(n-3,r). $
This _triple star_ has size $B_(r)(n)$ and is admissible. Put $B(n)=B_(8)(n)$.

#thm[Theorem 1.] The maximum size $f(n)$ of an admissible family of eight-sets is
$ f(n) = cases(
 bc(n,8) & "if " n <= 31 ",",
 bc(31,8) & "if " n = 32 ",",
 B(n) & "if " n >= 33 ".") $
For $n<=31$ equality requires the full family. At $n=32$ the maximizers are the 32 families obtained by avoiding one specified point. For $n>=33$ they are precisely the triple stars $S_(8)(T)$.

#thm[Theorem 2.] On 33 points, every admissible family of eight-sets of size at least #next33 has a unique covering triple. In particular, if every triple misses some member, then $abs(F) <= cap33 = B(33)-474$.

For $n>=31$ Theorem 1 gives $f(n)=max\{bc(31,8),B(n)\}$. Indeed $B(32)=6 thin 226 thin 155$, whereas $B(33)=max33$ exceeds $bc(31,8)=cl$ by $142 thin 506$, and $B(n)$ increases thereafter. This is the case $(r,k)=(8,4)$ of the Erdős matching conjecture, with $k$ the forbidden matching size.

The strict inequality also gives an exact count. For example, on 33 labelled points there are $bc(33,3)=5456$ maximizers and $5456 dot max33=43 thin 818 thin 396 thin 336$ admissible families one member short of the maximum. Each of the latter comes from deleting a single member of a uniquely determined triple star.

#sec(2, [Families without a covering triple])
Call a family _uncovered_ if for every triple $T$ there is an $A in F$ disjoint from $T$. For $n>=33$ let $d(n)$ be $B(n)$ minus the largest size of an uncovered admissible family of eight-sets. Thus $d(n)$ measures the first deficit at which the covering conclusion can fail.

Take a pair $L$, a point $x in [n] without L$ and an eight-set $E$ disjoint from $L union \{x\}$. Define
$ H(L,x,E) = & \{A in bc([n],8) : A inter L != emptyset\} \
  & union \{A in bc([n],8) : x in A, A inter E != emptyset\} union \{E\}. $
In a matching at most two members meet $L$. The members avoiding $L$ intersect pairwise. Every three-point cover would have to contain both points of $L$, since each belongs to a full star. The remaining point would have to lie in $E$, yet one can choose an eight-set through $x$ meeting $E$ elsewhere and avoiding that point and $L$. Hence $H$ is admissible and uncovered. It loses $bc(n-11,7)$ members of $S_(8)(L union \{x\})$ and gains $E$.

#thm[Theorem 3.] For every $n>=36$ the largest uncovered admissible families have size
$ B(n) + 1 - bc(n-11,7). $
They are exactly the families $H(L,x,E)$. For the three preceding ground-set sizes the bounds in the table apply.
#tab((1fr, 1fr, 1fr, 1fr),
 [Ground-set size $n$], [33], [34], [35],
 [Lower bound on $d(n)$], [474], [112,101], [274,870],
 [Upper bound on $d(n)$], [142,506], [245,156], [346,103])
The first upper bound uses all eight-sets on 31 points, an uncovered family since any triple leaves at least 28 of those points. At 33 this improves on the loss $bc(22,7)-1=170 thin 543$ given by $H$. The other two upper bounds use $H$. The exact values of $d(33),d(34),d(35)$ are undetermined here.

== Relation to earlier work
Erdős~#link(<erd>)[\[1\]] used the smallest size forcing a matching, one more than the maximum here; his (9) gives the two candidates. Bollobás–Daykin–Erdős~#link(<bde>)[\[3\]] gave the first Hilton–Milner bound ($n > 2 r^3 s = 3072$). Frankl’s Theorem 1.1~#link(<fra>)[\[4\]] gives the star bound for $n >= 7 dot 8 - 3 = 53$. The family $H$ is from Frankl and Kupavskii~#link(<fk17>)[\[5\]], eq. (20) (and~#link(<fk19>)[\[6\]], eq. (9)): Theorem 5 of~#link(<fk17>)[\[5\]] gives a non-sharp uncovered gap from $n >= 60$, and Theorem 3 of~#link(<fk19>)[\[6\]] proves $|H|$ for $nu = 3$ when $n >= 28 dot 8 = 224$. Theorem 3 confirms Conjecture 3 of~#link(<fk17>)[\[5\]] for $r=8, s=3, n>=36$, and also covers $nu < 3$.

The proof builds on Javi Lopez~#link(<lop>)[\[7\]], using his cover-preserving shift (Lemma 7, after~#link(<fk19>)[\[6\]], §2.2), one-exterior characterization (Lemmas 8–9) and two-exterior rule (§26, Lemma 17). Sections 3–9 give the ordinary theorem (finite step in 4–8), 10–13 prove Theorem 3 and counts, 14–15 cover formal inputs, lower ranks~#link(<jung>)[\[10–12\]] and recent results~#link(<csw>)[\[13–16\]].

#sec(3, [Reduction to 33 points])
== Partitions at the boundary
For $n<32$ even the full family is admissible. At $n=32$ use the partition argument of Kleitman~#link(<kle>)[\[2\]]. A uniformly random ordered partition into four eight-sets contains at most three members. Each part is uniform, so $abs(F) <= 3 bc(32,8)/4=bc(31,8)$, attained by avoiding a point.

At equality every partition has exactly one missing part. The missing sets therefore intersect pairwise. A path of single exchanges from a missing set to a present set gives a missing $R union \{x\}$ and a present $R union \{y\}$, with $abs(R)=7$. Any eight-set through $x$ disjoint from $R union \{y\}$ is missing. Indeed, complete these two disjoint parts to a partition. Both remaining parts avoid $R union \{x\}$ and hence are present. Now every eight-set avoiding $x$ is disjoint from one of the missing sets just found, since there is room to choose seven more points avoiding it and $R union \{y\}$. Thus all sets avoiding $x$ are present, as claimed.

== Shifting and the prefix criterion
For $i<j$ replace $j$ by $i$ in every member containing $j$ but not $i$ if its replacement is absent. Make these decisions simultaneously. Size is preserved. A new matching could use just one changed member. Restore its old label $j$. If another member used $j$, its version with $i$ was already present, and exchanging the two labels gives an old matching. Each effective shift lowers the sum of all labels.

For sets of the same size write $A ≼ B$ if their increasing lists compare coordinatewise in that order. Equivalently, $abs(A inter [u])>=abs(B inter [u])$ for every $u$. After shifting to termination the family is closed downwards for $≼$, by successive single replacements.

#thm[Prefix criterion.] In a shifted admissible family, four members, even with repetitions, cannot satisfy
$ sum_(a=1)^4 abs(A_a inter [u]) <= u quad "for every " u. $
Indeed, sort the occurrences with arbitrary tie breaks. The $h$th label is at least $h$. Replacing it by $h$ produces four pairwise disjoint members. #endproof

== Deletion and link
On $n+1>=4r$ points split a shifted family into the deletion $D$ avoiding the last point and the link $J$ obtained by removing it from members containing it. Both are shifted and admissible. Four disjoint link sets with the last point restored would pass the prefix criterion. The same argument shows that any deletion member blocks three disjoint link sets avoiding it. Now
$ abs(F)=abs(D)+abs(J), quad B_(r)(n+1)=B_(r)(n)+B_(r-1)(n). $
Thus the rank-seven bound and the bound at 33 imply the rank-eight bound for all larger $n$. We return to equality after proving the strict estimate.


#sec(4, [Finite inputs and the six cases])
== The lower ranks
We use two finite results from Lopez~#link(<lop>)[\[7\]]. At rank six on 25 points, an uncovered admissible family has at most $bc(23,6)=100 thin 947$ members. A covered one has at most $B_(6)(25)=102 thin 487$. At rank seven on 29 points, every admissible family has at most $B_(7)(29)=902 thin 980$ members.

The seven-set proof shifts the family and tests a fixed seven-set. Its presence gives the bound $900 thin 928$. Its absence, together with a member avoiding $[3]$, gives $902 thin 979$. Otherwise $[3]$ is a cover. The same pivot occurs in both formal statements. For propagation one can use the rank-five bound $B_(5)(n)$ for $n>=21$ from the same development. Section 3 then gives successively the bounds $B_(6)(n)$ for $n>=25$ and $B_(7)(n)$ for $n>=29$.

== The finite lemma at rank eight
Call a member avoiding $[3]$ an _exterior_. In a shifted family any exterior forces $\{4,dots,11\}$ and hence every eight-set on $[11]$. In particular such a family is uncovered.

#thm[Lemma 4.] A shifted admissible family of eight-sets on $[33]$ with an exterior has at most #cap33 members.

_Proof._ Split $[33]$ into consecutive blocks of lengths $s=(1,1,1,4,4,4,4,4,4,4,2)$. A _profile_ $p$ records the occupancies. Of the $w_p=product_j bc(s_j,p_j)$ sets of that profile let a fraction $y_p$ be missing. There are 18,729 profiles, indexed in lexicographic order starting at zero. Thus $sum_p w_p=bc(33,8)=total$ and the number missing is $sum_p w_p y_p$. A profile may contain both present and missing sets.

First test membership of $P$, and only if $P$ is absent test $Q$, where
$ P = \{7,11,12,16,20,21,23,27\}, quad Q = \{7,9,10,13,16,19,23,30\}. $
Split again according as $y_p <= t$ (low) or $y_p >= t$ (high), using
$ p_2827=(0,0,0,1,1,1,1,2,1,1,0), quad p_3131=(0,0,0,1,2,1,1,1,1,1,0). $
Both profiles have weight $24 thin 576$. The last columns give the resulting bounds on $abs(F)$.
#tab((1.8fr, .8fr, .6fr, 1fr, 1fr),
 [Membership], [Index], [$t$], [Low], [High],
 [$P$ present (P1)], [2,827], [46%], [8,021,356], [8,019,394],
 [$P$ absent, $Q$ present (Q1)], [3,131], [49%], [*8,030,757*], [8,018,766],
 [Both absent (Q0)], [3,131], [67%], [8,028,320], [8,029,762])
The pivots index whole profiles. The tests on $P,Q$ concern individual sets. Equivalently, low means at most $11 thin 304$, $12 thin 042$ or $16 thin 465$ missing sets in the indicated profile for P1, Q1 or Q0 respectively. These thresholds are the integer parts of $24 thin 576 t$.

The bounds follow from the rows in Sections 5–7 and the integer sums in Section 8. This exhausts the possibilities. The largest entry proves the lemma. #endproof

#sec(5, [Inequalities from the prefix criterion])
== Bounds within a profile
For an eight-set $A$, let $I(A)$ and $U(A)$ be the sets weakly earlier and weakly later than $A$, respectively. Let $D(A)$ consist of sets $Z$ such that some list of $m$ copies of $A$ and $4-m$ copies of $Z$ passes the prefix criterion, for $1<=m<=3$. If $A$ is present, $I(A)$ is present and $D(A)$ is missing. If $A$ is absent, $U(A)$ is missing.

The following counts give $l_p <= w_p y_p <= u_p$. In the table $N$ counts within profile $p$. In both Q cases set $u_4809=0$ since this profile consists just of $\{4,dots,11\}$.
#tab((.85fr, 2.45fr, 1.65fr),
 [Case], [$l_p$], [$u_p$],
 [P1], [$N(D(P))$], [$w_p-N(I(P))$],
 [Q1], [$max\{N(U(P)),N(D(Q))\}$], [$w_p-N(I(Q))$],
 [Q0 high], [$N(U(P) union U(Q))$], [$w_p$],
 [Q0 low], [$N(U(P) union U(Q))$], [$w_p-N(I(X))$])
Here $X=\{5,8,9,12,16,20,24,28\}$. In profile 3131 exactly $18 thin 432$ sets are weakly later than $X$. Their first point can be 5, 6 or 7, and all later choices work. Since $0.67<3/4$, at least one is present in Q0 low, forcing $X$. The counts can be obtained by testing every eight-set.

If the cumulative counts of $p$ dominate those of $q$, then $y_p<=y_q$. In each block use initial segments of one uniform random permutation for the two local subsets. Within a block the difference of prefix counts stays between its endpoint values, since the local subsets are nested. The joint draw therefore compares the two sets in every outcome, and each marginal is uniform.

== Coupled draws
Draw one set in each slot $i$ of profile $p_i$, repeating it $m_i$ times, where $sum_i m_i=4$. Suppose every outcome passes the prefix criterion and each individual set in slot $i$ has probability at most $rho_i/w_(p_i)$. Since some slot must be missing, a union bound gives
$ sum_i rho_i y_(p_i) >= 1. $
A fixed present slot contributes zero. Each repeated slot counts once.

For each block check every local outcome with its incoming slack, the number of earlier points minus the number of earlier occurrences. Independent choices across blocks multiply the marginal factors. For example, with slack one a pair repeated twice in a block of four may be any pair except the first two points. Uniform choice among the other five costs $rho=6/5$. For two doubled singletons in the same example, use a uniform point and its cyclic opposite. Other draws use cyclic runs of a uniform permutation or supplied weighted lists. Check every prefix with multiplicities and each marginal by summing weights.

For rows with one fixed present set and two random slots, join their local choices in lists $A,B$ when the combined prefix test passes, with the indicated repetitions. The recount checks $abs(N(Z)) abs(A) >= abs(Z) abs(B)$ for every $Z subset.eq A$, where $N$ denotes neighbors. Cloning each side by the size of the opposite list gives Hall’s condition and hence a uniform coupling.

#sec(6, [Projections to six- and seven-sets])
== Adding reserved points
Reserve one or two groups of four distinct points, disjoint across groups. Within a group write $c_1,c_2,c_3,c_4$ for the points, with $c_4$ in a strictly later block than the others. If there are $g$ groups, let $W$ be the remaining $33-4g$ points. Each group has three distinct marks $d_1,d_2,d_3$ in $W$. Two groups use either the same ordered triple or disjoint triples.

Lift an $(8-g)$-set $A subset.eq W$ to an eight-set. In the first rule a group adds $c_i$ for the first mark $d_i in A$, or adds $c_4$ if there is none. For four disjoint inputs each early site is used at most once, since its mark occurs at most once. At and beyond $c_4$ the four reserved positions accommodate all four additions of the group. Summing over groups proves the prefix criterion for the lifts.

The second rule adds every $c_i$ triggered by a mark, again adding $c_4$ if none occurs. For $m>=1$ triggers schedule $m-1$ deletions strictly before the block of $c_4$. After all additions, process cutoffs in increasing order and delete the latest eligible points from the entire current set. The groups due by a cutoff supply at least as many eligible points as the deletions due by then. In a prefix reaching $c_4$, all deletions charged to this group have occurred within the prefix. Across four disjoint inputs its additions less these deletions total four. This accounting holds even when a deletion removes an input point or another group’s addition. Before $c_4$ count only the distinct early sites used and ignore deletions. The inputs use each nonreserved point at most once, proving the prefix bound.

== Averaging without a symmetry assumption on the family
For fixed reserves and marks the inputs with present deterministic lifts form an admissible family. Before averaging, randomize deletions within the latest eligible occupied block. This leaves the output profile unchanged and can only move the output later. Indeed, deleting the last $h$ points before label $l$ changes prefix counts $a(u)$ to $min\{a(u),a(l-1)-h\}$ for $u<l$ and to $a(u)-h$ thereafter. This map is monotone and gives the largest possible prefix counts. Induct over the cutoffs. A missing deterministic lift thus remains missing.

Assign the reserved points and marks uniformly within their prescribed blocks, respecting distinctness. For each profile $p$ the number $z_p$ of inputs lifting to $p$ is invariant under these assignments. Permuting labels within blocks preserves the randomized experiment, so each output of that profile has expected multiplicity $z_p/w_p$. Section 4 now gives
$ sum_p z_p y_p >= cases(
 bc(29,7)-902 thin 980=657 thin 800 & "for one group,",
 bc(25,6)-102 thin 487=74 thin 613 & "for two groups.") $
Indeed, the lower-rank bound gives a minimum number of missing lifts before randomization. That number cannot decrease under the randomized deletions. Its expectation is the left side, which counts inputs with multiplicity.

For a concrete one-group rule, reserve $1,2,4,8$ and mark $32,33,28$ in that order. These block choices occur in the first projection row of Q1 low. The set $\{3,5,6,7,9,28,33\}$ lifts by adjoining 2, since the second mark is the first one found.

#sec(7, [Two refinements of the profile inequalities])
== Forcing the restricted six-set bound
With two groups, a deterministic lift is weakly earlier than the input with both last sites appended. Indeed, in a triggered group one could delete all but one of its early additions at its own cutoff. The latest eligible deletions maximize every prefix count. For the six-sets on the first nine points of $W$, take points four through nine of $W$ and append both last sites. Form $T$ by maximizing each coordinate of this sorted list over all allocations of the reserved roles within blocks. This gives a common upper bound for the deterministic lifts in question.

If $T$ is present, the deterministic preimage contains all six-sets on nine points for every allocation. It is uncovered, since removing three points leaves at least six of the nine. Thus the right side increases by $102 thin 487-100 thin 947=1 thin 540$. In general we may use
$ sum_p z_p y_p + 1 thin 540 R >= 74 thin 613 + 1 thin 540 $
whenever $R>=0$ and $R>=1$ if $T$ is absent. Take $R=0$ if a fixed present set forces $T$, or $R=y_j$ if the earliest set of profile $j$ is weakly later than $T$. In Q0 let $N>0$ count sets of profile $j$ weakly later than $T$ outside $U(P) union U(Q)$. These would be additional missing sets if $T$ were absent, so $R=(w_j y_j-l_j)/N$ also works.

== Variation of a Boolean indicator
In profile $i$ realize the missing indicator $f$ by independent uniform choices in each block. Partition the varying blocks into groups $G$ of one or two. Between two independent realizations change the groups successively. Every path from one to zero contains a directed change from one to zero. Consequently
$ y_(i)(1-y_i) <= sum_G bb(E) [ag(f bar.v "choices outside " G)]. $
Each summand is the probability of such a change at that step, by conditional independence.

Charge each group to a move of one point from block $u$ to block $v$ with spare space, producing profile $j$. For $u<v$ the missing local choices force all their images to be missing. For $u>v$ use present choices instead. These forcing classes are respectively filters and ideals in the product of the two local orders. For a one-block group, first fix the other endpoint’s subset. At that endpoint remove a uniform selected point or add a uniform vacant point, as appropriate. After averaging, the resulting subset is uniform by symmetry.

Let $N,M$ be the numbers of local choices before and after the move. If $h$ choices force a shadow of size $m$ (the union of all their images), the finite test in Section 8 gives a coefficient $lambda$ with
$ h(N-h)/N^2 <= lambda (m/M-h/N). $
The mean of $h/N$ is $y_i$ for a right move and $1-y_i$ for a left move. The mean of $m/M$ is at most $y_j$ or $1-y_j$, respectively, by forcing. Hence the expected conditional variance is at most $lambda (y_j-y_i)$ or $lambda (y_i-y_j)$. Write $g_i$ for the sum of these bounds over $G$.

#pagebreak()
= A two-group projection in the limiting branch
Consider the first `D` row of Q1 low, line 185 of the decompressed list. It uses the second rule of Section 6. Blocks are numbered from zero. The first two numbers after `D` are the multiplier $a$ and the profile index for the extra term in Section 7. The remaining entries specify blocks for eight reserved sites and six marks.
#align(center)[`D 20486525025 1320 0 1 2 3 3 3 3 5 6 9 5 9 9 9`]

Take the largest still unused point of each indicated block, in order. This gives
#tab((1fr, 1.65fr, 1.5fr, 1.65fr),
  [Group], [Reserved sites], [Marks], [Delete strictly before],
  [First], [$(1,2,3,7)$], [$(19,31,14)$], [4],
  [Second], [$(6,5,4,15)$], [$(30,29,28)$], [12])
The input $\{8,10,19,29,30,31\}$ triggers sites $1,2$ and $6,5$. Delete 2 and then 10. The deterministic output is $\{1,5,6,8,19,29,30,31\}$. Deleting 1 and then 8 instead gives a later output of the same profile.

== Counting a coefficient by hand
The output profile is $p=p_14445=(1,0,0,2,1,0,1,0,0,3,0)$, of weight $384$. Since one point of $[8,11]$ survives, no deletion at the second cutoff can reach $[4,7]$. The first group must trigger to supply 1, so it cannot supply 7. Hence the two points in $[4,7]$ come from exactly two of the marks $28,29,30$. The third point in $[28,31]$ must be 31. None of these marks can be deleted. To supply 1 the input must contain 19. It cannot contain 14, which would survive in the empty block $[12,15]$.

Thus the input consists of 19, 31, two of $28,29,30$ and two of $8,9,10,11$. Conversely all such inputs work. This gives $z_p=bc(3,2)bc(4,2)=18$. Several inputs give the same deterministic output. After averaging, each set in the profile has expected multiplicity $18/384=3/64$.

== When the restricted bound applies
For any allocation, positions four through nine of $W$ are 11, the three unreserved points in $[12,15]$, and 16, 17. Appending the two last sites and taking coordinatewise maxima gives
$ T=(7,11,12,13,14,15,16,17) ≼ (8,12,13,14,15,16,17,18). $
The right side is the earliest set of profile 1320. If $T$ is absent, $y_1320=1$. If it is present, every deterministic preimage is uncovered. Either way the row reads
$ sum_i z_i y_i + 1540 y_1320 >= 76 thin 153. $
With $a=20 thin 486 thin 525 thin 025$ this row contributes the following terms to the sum in Section 8. Profile 1320 has no unadjusted lifts, since an output can use at most three points in $[12,15]$ unless the second group defaults to 15. In that case the first group still supplies a point in $[7]$.
#tab((2.3fr, 1fr, 2fr),
  [Quantity], [Change], [Signed value],
  [Integer total], [$76 thin 153a$], [$+1 thin 560 thin 110 thin 340 thin 228 thin 825$],
  [Column 14,445], [$-18a$], [$-368 thin 757 thin 450 thin 450$],
  [Column 1,320], [$-1540a$], [$-31 thin 549 thin 248 thin 538 thin 500$])
The script `paper/check_projection.py` checks all 177,100 lifts against map 78 in Lean.

#sec(8, [Checking and summing the rows])
== The small shadow calculation
For a single varying block of width $b$ with $r$ selected points use $lambda=r(b-r)/b$. For two varying blocks of widths $b,d$ use $lambda=1$ if either has two of four points selected, and $lambda=1-1/(b d)$ otherwise. There are eight one-block shapes, counting the two directions of changing the occupancy, and fifteen two-block shapes. The latter have widths $(4,4),(4,2),(2,4)$ and all strictly intermediate occupancies.

For each shape, list all local subsets in each block. Form the product order using sorted coordinates, and record the shadow of each choice by removing one source point and adjoining one destination point. For one varying block only its own operation is needed. Starting with the empty set, for each element adjoin its principal ideal to every family so far, retaining both the old and new families and discarding duplicates. Every ideal is a union of these generators. Repeat for filters. On the 3,800 ideals and 3,800 filters in these spaces check the inequality of Section 7 by cross multiplication. The largest space has 36 elements.

For example, suppose a right move removes a singleton from a block of four, with the other endpoint fixed as in Section 7. For $h>0$ the shadow consists of the empty subset. The test reduces to $(h/4)(1-h/4)<= (3/4)(1-h/4)$ for $1<=h<=4$, with equality at $h=3,4$. For $h=0$ both sides vanish.

For the low branch, let $a$ have cumulative counts the pointwise maximum of those of $i$ and of the pivot. For the high branch take the minimum, giving $b$. These are valid profiles since each increment lies within the corresponding block capacity. Section 5 gives $y_a<=min(y_i,t)$ or $y_b>=max(y_i,t)$, respectively. Splitting at $y_i=t$ in $g_i>=y_(i)(1-y_i)$ gives the linear rows
$ g_i >= y_a-t y_i quad "(low)," quad g_i >= t-y_b+(1-t)y_i quad "(high)." $

== Signed arithmetic
Start with $c=10^11 w$ and $T=0$. For each row $alpha dot y>=b$ with nonnegative integer multiplier $a$, add $floor(a b)$ to $T$ and subtract $ceil(a alpha_i)$ from $c_i$ for each signed term, rounding terms separately. This includes the branch row $-y_p>=-t$ or $y_p>=t$. Since $ceil(a alpha_i)>=a alpha_i$ even for negative coefficients, the rounded left side can only increase for $y>=0$. We obtain
$ 10^11 sum_i w_i y_i >= T+c dot y >= T+J, quad
 J=sum_i floor((c_i e_i)/w_i), $
where $e_i=l_i$ if $c_i>=0$ and $e_i=u_i$ otherwise. For example, Q0 low has $J=-9 thin 357 thin 087 thin 321 thin 712 thin 702 thin 335$. Discarding a negative remainder would invalidate the bound.
#tab((.93fr,.72fr,1.96fr,1.13fr,.8fr),
 [Branch], [Rows], [$T+J$], [Missing at least], [Gap],
 [P1 low], [82,527], [586,279,922,204,101,819], [5,862,800], [9,875],
 [P1 high], [81,766], [586,476,117,386,716,293], [5,864,762], [11,837],
 [Q1 low], [82,977], [585,339,891,693,235,757], [5,853,399], [*474*],
 [Q1 high], [84,804], [586,538,982,289,560,469], [5,865,390], [12,465],
 [Q0 low], [89,085], [585,583,593,318,100,887], [5,855,836], [2,911],
 [Q0 high], [91,667], [585,439,327,988,287,304], [5,854,394], [1,469])

#sec(9, [The strict gap before shifting])
== The limiting branch
For a bound $U$ on the number present, it suffices to check
$ 10^11 (total-U-1) < T+J. $
The row counts in Section 8 exclude the header, membership tests and branch row. Together the six lists have 512,826 further rows. In Q1 low, $P$ is absent, $Q$ is present and at most $12 thin 042$ of the $24 thin 576$ sets of profile 3131 are missing. The two signed totals are
$ T=559 thin 977 thin 775 thin 953 thin 315 thin 720, quad J=25 thin 362 thin 115 thin 739 thin 920 thin 037. $
Dividing their sum by $10^11$ gives $5 thin 853 thin 398.91693235757$. The number of missing sets is integral, hence at least $5 thin 853 thin 399$. Subtracting from #total leaves #cap33. The other five branches give smaller bounds on family size. This completes the calculation in Lemma 4.

== Preserving an exterior
A shift can create a triple cover. The following argument—Lemma 7 of Lopez~#link(<lop>)[\[7\]], adapted from Section 2.2 of Frankl and Kupavskii~#link(<fk19>)[\[6\]]—explains why Lemma 4 still suffices.

#thm[Lemma 5.] For $n>=33$, shifts, relabelling and addition of members suffice to transform any uncovered admissible family of eight-sets into a shifted admissible family with an exterior and at least as many members.

_Proof._ Shift to termination or until the next shift would give a triple cover. In the first case there is an exterior. In the second, stop just before that shift. A covering triple after the proposed shift, together with the point that would be replaced, covers the old family. This union has size four because no triple covered it. Rename it $[4]$.

For each $i in [4]$ some member meets $[4]$ just at $i$, since the other three points fail to cover. Shift only among points outside $[4]$. The four kinds of witnesses persist, so all four sets $\{i\} union \{5,dots,11\}$ are now present. Adjoin all eight-sets on $[11]$. Any genuinely added set meets $[4]$ at least twice, so it cannot occur in a matching of four sets each meeting $[4]$. Finish shifting. The full layer on $[11]$ persists under every shift and supplies an exterior. #endproof

== Proof of Theorems 1 and 2
Lemmas 4 and 5 bound every uncovered family at 33. At each subsequent step, if a shifted family has an exterior, so does its deletion, which contains $\{4,dots,11\}$. Section 3 and the rank-seven bound give
$ B(n+1)-abs(F) = B(n)-abs(D)+B_(7)(n)-abs(J) >= B(n)-abs(D). $
The deficit therefore stays at least 474 by induction. Lemma 5 transfers this bound to uncovered families. A covered family is contained in a triple star, and equality requires that whole star.

Distinct triples $T,U$ satisfy $abs(S_(8)(T) without S_(8)(U)) >= bc(n-4,7)$ by using one fixed point of $T without U$ and seven points outside it and $U$. At 33 this exceeds 473, so the cover in Theorem 2 is unique. The small cases were proved in Section 3. #endproof

#sec(10, [The cost of a second exterior])
We now prove Theorem 3. Work with shifted admissible $r$-sets. Let $e$ count exteriors and $h$ count _holes_, the missing sets of $S_(r)([3])$. We have
$ B_(r)(n)-abs(F)=h-e, quad
 A_(r)(n)=bc(n-r-3,r-1), quad P_(r)(n)=A_(r)(n)+bc(n-r-4,r-2). $

== One exterior
Following Lemmas 8 and 9 of Lopez~#link(<lop>)[\[7\]] (which hold for every $r$), fix an exterior $E$. Draw three disjoint $(r-1)$-sets uniformly outside $[3] union E$ and attach a different center to each. For $n>=4r$ these draws fit. At least one resulting set is missing by admissibility. Each tail is uniform, so $h>=A_(r)(n)$. This proves the required bound when $e=1$.

At equality for $n>=4r+1$, every draw has exactly one hole, and all holes arise in these lists. For any one center, two tails differing by one exchange can be tested against the same other two disjoint tails, since the pool has at least $3(r-1)+1$ points. Their missing indicators agree. The graph of single exchanges is connected, so just one center has its whole list missing. With $e=1$ this gives exactly the construction of Section 2 in rank eight.

== Two neighboring exteriors
The two-exterior bound below follows the counting method of Lopez~#link(<lop>)[\[7\]], Section 26 (Lemma 17). If $e>=2$, shiftedness gives the first $r$ points after $[3]$ and the set obtained by advancing their last point by one. Let $K$ be their union and $x,y$ its two noncommon points. Each of $K without \{x\},K without \{y\}$ blocks a disjoint triple avoiding it.

Here is a general counting rule for these obstructions. Suppose the sets being counted have size $l+1$, the pool outside $[3] union K$ has size $t>=3l$, and $K without \{x\}$ blocks triples. Put $A=bc(t,l)$, $B'=bc(t,l-1)$. Count holes consisting of a center and an $l$-set of the pool by $u$, and holes consisting of a center, $x$ and an $(l-1)$-set of the pool by $v_x$. Then
$ u >= A, quad u/A + v_x/B' >= 2. $
Indeed, draw three disjoint $l$-sets uniformly and attach the centers. Form three alternatives by replacing one uniform pool point in each set by $x$. There is at least one original hole. If there is exactly one, its alternative is also a hole because the other two original sets are present. Of the three originals and their three replacements at least two are holes. Averaging gives the claim, since each shortened tail is uniform.

Apply the rule with $l=r-1$, $t=n-r-4$ and $n>=4r+1$. Since $A>=2B'$, adding the inequalities for $x,y$ gives
$ h >= u + v_x + v_y >= A+2B' = P_(r)(n). $
This proves the claim on holes. To deduce a bound on size we must still subtract $e$. If $2<=e<=bc(n-r-4,r-2)$ the result is already strictly below the single-exterior example. For larger $e$ we exploit the effect of many exteriors on the last-point link.


#sec(11, [The induction for two or more exteriors])
Write $M(n,r,d)$ for the assertion that every shifted admissible $r$-uniform family with at least two exteriors satisfies
$ abs(F)+P_(r)(n) <= B_(r)(n)+d. $
Assume $n>=4r$, $M(n,r,d)$ and $M(n,r-1,b)$. Put $Delta=P_(r)(n+1)-P_(r)(n)$. Suppose more than $m$ exteriors in the deletion force at least $c$ holes in the link. Then $M(n+1,r,d')$ follows whenever
$ d' >= max\{m+1, Delta+d+b-P_(r-1)(n), Delta+d+1-c\}. $
Indeed, if $e<=m+1$, use the two neighboring exteriors in Section 10. Otherwise the deletion still contains both neighbors. Apply its bound and, if the link has two or more exteriors, apply the link bound as well. If it has at most one, the deletion has more than $m$ exteriors and $abs(J)<=B_(r-1)(n)+1-c$. Add using Section 3.

== Three choices of the link bound
Number exterior positions starting at 1 just after the three centers. A deletion member blocks any disjoint triple of link sets avoiding it. Use the notation $u,v_x,A,B'$ of Section 10 with $l=r-2$ and $t=n-3-abs(K)$.

#thm[Three points.] Take $m=n$. At most $n$ exteriors contain all first $r-1$ positions. If there are more than $n$ exteriors, one misses such a position, so shifting gives $K without \{x\}$ for each of the last three points $x$ of $K=[r+1]$ in exterior positions. The inequalities $u>=A$, $v_x>=B'(2-u/A)$ give $c=min(2A,A+3B')$, by minimizing over $A<=u<=2A$ and using $u$ alone thereafter.

#thm[Six points.] Put $k=r-3$ and $m=(k+1)bc(n-3-k,3)$. This counts with possible repetition the exteriors taking at least $k$ of the first $k+1$ positions. Beyond this limit, some exterior has its $k$th position at least $k+2$. Shifting forces all sets obtained from the first $k+5$ positions $K$ by omitting any two of their last six. For each such pair $x,y$ draw three disjoint tails from the pool of sizes $l,l-1,l-1$. Attach $x,y$ to the shorter tails and assign the three centers cyclically. Summing the three expected hole counts gives
$ u/A + (v_x+v_y)/B' >= 3. $
Also $u>=A$ by using no marks. Sum over the fifteen pairs to get $sum_x v_x >= 3B'(3-u/A)$. The minimum of the resulting bound on $u+sum_x v_x$ for $A<=u<=3A$ gives $c=min(3A,A+6B')$. In both choices $t>=3l$ in the applications below.

#thm[The exceptional step.] For $(n,r)=(33,7)$ the third choice is $(m,c)=(5475,60 thin 078)$. We give the count on the next page.

#sec(12, [Evaluation of the induction])
Exactly $sum_(i=5)^7 bc(7,i)bc(23,7-i)=5475$ seven-sets outside the centers take at least five of the first seven exterior positions. Beyond this limit shifting forces every set of the first four positions together with three of the next six. Indeed the fifth position of a witness is at least eight.

Let $z_i$ be the missing fraction of link six-sets taking one center, none of the first four positions, $i$ of the next six and $5-i$ of the remaining twenty. Pack a forced exterior and three disjoint link sets with respective indices $(0,1,2)$ or $(1,1,1)$. Both use the other three of the six marks and twelve of the twenty points. Permute uniformly within each block. This gives
$ z_0+z_1+z_2 >= 1, quad 3z_1 >= 1. $
Multiply by $46 thin 512$ and $13 thin 566$. The coefficients are at most the three class sizes $3bc(6,i)bc(20,5-i)$, namely $46 thin 512$, $87 thin 210$ and $51 thin 300$. Thus at least $60 thin 078$ link sets are missing.

== Starting values and iteration
Use the bounds of Lopez~#link(<lop>)[\[7\]] for shifted families with an exterior, namely a deficit of at least $A_(r)(n)-1$ at rank three for $n>=16$ and rank four for $n>=20$. At $(20,4)$ this gives $d=67$. At $(21,5)$, a case settled earlier by Jung~#link(<jung>)[\[10\]], and at $(29,7)$ use the ordinary bound, at $(25,6)$ the deficit 1,540, and at $(33,8)$ Lemma 4. The table gives successive $d$ values, starting at $n_0$. Use the three-point step except where specified below.
#tab((.5fr,.6fr,5.7fr),
 [Rank], [$n_0$], [Values of $d$ for consecutive $n$],
 [4], [20], [67],
 [5], [21], [935, 912, 875, 823, 755, 670, 567, 445, 303, 140, 31],
 [6], [25], [4193, 4283, 4153, 3768, 3091, 2123, 984, 32],
 [7], [29], [35700, 34099, 30408, 24267, 15654, 5476, 35],
 [8], [33], [224334, 207669, 172181, 120857, 57136, 4007, 39])
Use six points for steps _ending_ at 32 and 33 in rank seven and 34 through 37 in rank eight. Use the exceptional step ending at 34 in rank seven.

For example, the step to $(36,8)$ has $d=172 thin 181$, $b=35$, $Delta=168 thin 245$, $m=17 thin 550$ and $c=223 thin 839$. The three terms of the maximum in Section 11 are $17 thin 551$, $120 thin 857$ and $116 thin 588$. This is the first step at which the resulting allowance is small enough to separate the equality case.

The final entry of each row persists. Indeed, once a link with an exterior has deficit at least $A_(r-1)(n)-1$, this is at least $Delta$ by Pascal’s identity. If it has none, apply the two-neighbor count of Section 10 to the link with the two deletion witnesses. This gives $bc(n-r-4,r-2)+2bc(n-r-4,r-3)=Delta$ holes. Thus $d$ need not increase. The required link bound follows successively from the preceding row since $d<=bc(n-r-4,r-2)$ at the last entry of each rank $r>=5$ and thereafter.

#sec(13, [Rigidity and the labelled counts])
For two or more exteriors the guaranteed deficit at rank eight is $P_(8)(n)-d$. At $n=33,34,35$ this gives $474,112 thin 101,274 thin 870$, respectively, all below $A_(8)(n)-1$. At 36 the allowance $120 thin 857$ is below $bc(24,6)=134 thin 596$ and stays below $bc(n-12,6)$ thereafter. Thus two exteriors force deficit at least $A_(8)(n)$ there. Section 10 handles one exterior and gives the shifted equality case. Lemma 5 now gives all the upper bounds on size. At equality its enlargement adds nothing, since the final size cannot exceed the bound.

== Undoing a shift at equality
We give the rank-eight form of the inverse argument of Lopez~#link(<lop>)[\[7\]]. Suppose the result of shifting $j$ to $i$ is $H(L,x,E)$. A _variable tail_ is a seven-set $A$ avoiding $i,j$ for which $A union \{i\}$ belongs to $H$ and $A union \{j\}$ does not. Before the shift exactly one choice occurred. Join two disjoint variable tails if two disjoint members of $H$ avoid both tails and $i,j$. These members were unchanged. Adjacent tails must have chosen the same label, or there was a matching of four.

The graph is connected whenever nonempty. Call points outside $L union \{x\} union E union \{i,j\}$ ordinary. There are at least 23. Every tail avoids $L$ and $j$ lies outside $L$.

- If $i in L$, every ordinary seven-set is a variable tail. Each tail $A$ joins any disjoint ordinary tail. To complete the pair use the other point of $L$, and separately use $E$ if $x in A union \{j\}$, or $x$ with a point of $E$ outside $A union \{j\}$ otherwise. The absence of $A union \{j\}$ guarantees these choices. Fill to eight with unused points. Any two tails have a common disjoint ordinary tail.
- If $i=x$, tails meet $E$ and cannot use up $E without \{j\}$. Each joins a disjoint tail consisting of one available point of $E$ and six ordinary points. Two such tails have a common neighbor of the same form by choosing a third point of $E$ and fresh ordinary points.
- If $i in E$, then $j$ lies outside $L union \{x\} union E$. The tails are $E without \{i\}$ and $x$ with six ordinary points. The former joins each of the other tails. No other role for $i$ can change membership.

In the last two cases complete a disjoint pair using the two points of $L$ separately. In all cases at least $n-16>=20$ points remain after excluding the tails and labels. Thus reversing a shift preserves $H$ up to relabelling. This proves Theorem 3. #endproof


== Counting labelled families
Let $j$ be the deficit from $B(n)$ and let $q$ be the lower bound in Section 2 for $33<=n<=35$, or $bc(n-11,7)-1$ thereafter. For $0<=j<q$ the count is
$ bc(n,3)bc(B(n),j). $
Indeed, each family has a cover, unique by Section 9 since $q<bc(n-4,7)$. Choose the triple and delete any $j$ members. For $n>=36$ and $j=q$ add $bc(n,2)(n-2)bc(n-3,8)$ to this count. These are precisely the choices of $L,x,E$. The full point stars recover $L$. Among pairs outside $L$ the pairs whose every extension is present are exactly $\{x,z\}$ with $z in E$, recovering $x,E$. To see necessity, complete any other pair with ordinary points outside $L union \{x\} union E$.

#sec(14, [Formal dependencies and verification])
== Statements and proof inputs
In `proof/src/ExactStatement.lean`, namespace `EightFiniteSets`, the theorem `maximum` asserts `IsGreatest` for attainable sizes, including existence. The predicate excludes a subfamily of cardinality four with pairwise disjoint members. The theorem `equality` classifies the maximizers in both directions. Labels in `Fin n` start at zero. Adding one recovers our labels. In `EightSolution.lean` the theorem `Erdos1020.erdos_1020_8_4` uses the extremal-number definition of Formal Conjectures~#link(<fcdef>)[\[9\]] for $n>=31$. Only the three definitions in `FCDefinitions` enter from that source.

#tab((2.3fr,3.8fr),
 [Claim], [Declarations in `EightFiniteSets`],
 [Cover and deficit at 33], [`unique_triple_33`, `uncovered_boundary`],
 [Restricted maximum and equality], [`restricted`, `restricted_equality`],
 [Counts before and at the threshold], [`counts`, `first_exceptional_count`])
The lower-rank sources are those of Lopez~#link(<lop>)[\[7\]], including the compression code adapted there from Bence-Muk~#link(<bmref>)[\[8\]]. The 25-point input is the first component of `Four.result25`. The 29-point inputs are `Four.Grid.Present.solve` and `Four.Grid.Absent.solve`. The files `MatchingTransfer` and `RankTransfer` reconcile the matching and cover predicates. In particular a repeated nonempty set intersects itself. The proofs in `CertifiedSix` and `CertifiedSeven` yield `Erdos1020.Eight.ranks` in `CertifiedRanks`. Its two components, `Bound6` and `Bound7` in `Critical`, concern shifted families containing the earliest exterior. The six-set condition forces a complete layer on nine points. Theorem 1 has no remaining rank hypothesis.

== The rank-eight argument
The argument uses Lopez’s prefix tests, coupled inequalities, cover transfer and inverse shifts. The rank-eight part of this development supplies the six cases, the projections and variation inequalities, their certificates, and the quantitative induction and counts. The induction extends Lopez’s arguments with two and three witnesses.

The six inequalities are stated in `SixLeaves`. The proof uses `EMC.U.shifted_exterior` in `Six`, which performs the case split and applies six bounds to verified rows. In `Remainder`, `Dispatch.assemble` combines order, coupled, fixed, projection and variation rows. The files `Dual` and `BoxSound` justify summation and profile bounds. Lean checks the contribution of each row type to the columns. For projections, `ReuseEvidence` allows two entries to use the same verified histogram with the same rank and, for six-sets, the same bound on the lifted sets. This reduces 1,012 entries to 972 representatives. The theorem `complete_check` in `AllMapsChecked` finishes the list. `RankReduction` then supplies `gap33` and `all_sizes` given the two rank inputs. The restricted argument runs through `ExteriorStep`, `MarkedStep`, `PriceSteps`, `ExteriorTable` and `RestrictedEight`. The boundary count uses `HybridCount`.

For the tight branch see `Q1Low.bound` in `Six` and the integral cutoff in `LeafInterface`. The file `paper/CheckPaper.lean` supplies all inputs and derives the bound with this cutoff. The declarations `agree` and `exact_counts` in `VerifyQ1Low` compare the packed projection columns with the weighted rows. `Shadows` justifies the enumeration of ideals. `Shapes` contains the numerical tests.

#sec(15, [Reproduction and sources])
== Two checks with different scopes
The formal development uses Lean 4.34.1. The source inventory in `proof/MODULES.json` records Mathlib, upstream revisions, file hashes and imports. The axiom reports for the stated theorems list only `propext`, `Classical.choice` and `Quot.sound`. The accompanying record covers all 2,106 local modules, each replayed against its imported environment. It contains no completion receipt for a replay of the entire graph from an empty environment. See `proof/README.md` for the commands to check the record or rebuild and replay the proof. The Lean kernel checks formal terms. The correspondence with the prose requires separate review.

The separate recount in `proof/finite` starts with six compressed lists and a table of local draws. It uses the lower-rank bounds as inputs. `profiles.py` indexes the profiles and recipes. `recount.cpp` enumerates the eight-sets, the 1,428 partial-profile queries and the 515,459,440 inputs across all 1,012 lift recipes. `sums.py` checks the local distributions, shadows and signed sums in exact arithmetic. The lists encode first-mark lifts by `R`, `H`, `I` (one group, shared marks, separate marks), multiple triggers by `M`, `D` (one or two groups), and variation by `V`, `W`. This recount shares the certificate data. Its output is unnecessary for Lean.

== Lower ranks and recent general results
For lower uniformities with no four pairwise disjoint members (which the bundled Lean theorem `four_maximum` also covers for $3 <= r <= 8$): triple systems ($r=3$) were settled for all $n$ by Frankl~#link(<fr3>)[\[12\]] (building on Frankl–Rödl–Ruciński and Łuczak–Mieczkowska); four-sets ($r=4$) appear in Open Math Agents~#link(<oma>)[\[11\]] (PR 252876) and Lopez~#link(<lop>)[\[7\]] (an unrefereed September 2026 claim by Babanskyy also addresses $r=4$ for all $k$); and five-sets ($r=5$) were settled earlier by Jung~#link(<jung>)[\[10\]], who determined both the ordinary maximum with extremal classification and the uncovered maximum for $n >= 20$. Lopez also credits jaredsaintaubin’s two Open Math Agents contributions~#link(<oma>)[\[11\]] for the ordinary five-set bound. Section 12 uses that bound at 21 points, in the form proved again by Lopez.

Four recent preprints prove the conjecture in broad asymptotic ranges. Chi, Sun and Wang~#link(<csw>)[\[13\]] treat fixed uniformity and sufficiently large matching number $s$, and Wen and Lv~#link(<wl>)[\[15\]] treat all uniformities above a non-explicit threshold $s >= s_0$; neither reaches $s=3$. Iarovikova et al.~#link(<iar>)[\[14\]] prove the conjecture for all $n >= n_0$ (Theorem 1) and, for fixed $k=4$, for all $n >= 4r$ once $r >= k_0(4)$ (Theorem 70), with non-explicit constants. Ling~#link(<ling>)[\[16\]] proves the conjecture and its rainbow version for all $n >= k r$ whenever $r+k >= K$, with the explicit value $K = 2^(45)$ (Corollary 1.5), giving $r >= 2^(45) - 4$ at $k=4$. No explicit prior result reaches $r=8$ on $33 <= n <= 52$ or the uncovered problem below $n=224$.

== Draft status
OpenAI Codex assisted with the proof development, computations, formalization, tests and preparation of this manuscript. This preprint has not undergone external peer review. No claim of historical priority is made. The result concerns one uniformity and one forbidden matching size. The Lean proofs, finite certificates and verification scripts are available at #link("https://github.com/rasmushjulskov/erdos-1020-eight-sets")[`https://github.com/rasmushjulskov/erdos-1020-eight-sets`].

== References
#let entry(n, body) = block(above: 9pt, below: 0pt)[
  #set text(size: 11pt)
  #set par(justify: false, leading: .52em)
  #grid(columns: (24pt,1fr), [\[#n\]], body)
]
#entry(1)[P. Erdős. #link("https://www.renyi.hu/~p_erdos/1965-01.pdf")[_A problem on independent $r$-tuples._] Ann. Univ. Sci. Budapest. Eötvös Sect. Math. *8* (1965), 93–95. See (9) on p. 95.] <erd>
#entry(2)[D. J. Kleitman. #link("https://doi.org/10.1016/S0021-9800(68)80050-X")[_Maximal number of subsets of a finite set no $k$ of which are pairwise disjoint._] J. Combin. Theory *5* (1968), 157–163.] <kle>
#entry(3)[B. Bollobás, D. E. Daykin and P. Erdős. #link("https://doi.org/10.1093/qmath/27.1.25")[_Sets of independent edges of a hypergraph._] Q. J. Math. *27* (1976), 25–32.] <bde>
#entry(4)[P. Frankl. #link("https://www.renyi.hu/~pfrankl/j103.pdf")[_Improved bounds for Erdős’ Matching Conjecture._] J. Combin. Theory Ser. A *120* (2013), 1068–1072. Theorem 1.1.] <fra>
#entry(5)[P. Frankl and A. Kupavskii. #link("https://doi.org/10.1112/jlms.12041")[_Families with no $s$ pairwise disjoint sets._] J. Lond. Math. Soc. *95* (2017), 875–894; #link("https://arxiv.org/abs/1607.06122v2")[arXiv:1607.06122v2], equations (20) and (21), Conjecture 3 and Theorem 5.] <fk17>
#entry(6)[P. Frankl and A. Kupavskii. #link("https://doi.org/10.1016/j.jctb.2019.02.004")[_Two problems on matchings in set families—in the footsteps of Erdős and Kleitman._] J. Combin. Theory Ser. B *138* (2019), 286–313; #link("https://arxiv.org/abs/1607.06126")[arXiv:1607.06126], Section 2.2 and Theorem 3.] <fk19>
#entry(7)[J. Lopez. #link(lp + "paper.pdf")[_Six- and seven-sets with no four pairwise disjoint members._] Manuscript and #link(lp + "README.md")[Lean sources], version 1.0.0 (2026), revision `cecc1105fd6f`. See Lemmas 7–9, Section 26 (Lemma 17), #link(lp + "formal/Puntos25.lean")[the 25-point theorem], and the #link(lp + "additional/PresentResult.lean")[present] and #link(lp + "additional/AbsentResult.lean")[absent] cases at 29.] <lop>
#entry(8)[D.-A. Bence-Muk. #link("https://arxiv.org/abs/2612.17085v1")[_The Erdős Matching Conjecture for families with no three pairwise disjoint edges: the cases $r=4,5$ and $6$._] arXiv:2612.17085v1 (2026). #link(bm + "lean/LeanVerifier/Solved/Erdos1020R4K3.lean")[Compression code], revision `ba22d9910ec2`.] <bmref>
#entry(9)[The Formal Conjectures Authors. #link(fc + "FormalConjectures/ErdosProblems/1020.lean")[_Erdős Problem 1020_] and #link(fc + "FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean")[_finite hypergraph definitions_]. Google DeepMind, Formal Conjectures, revision `9097e2f90e66` (2026).] <fcdef>
#entry(10)[H. C. Jung. #link("https://doi.org/10.5281/zenodo.25082789")[_One point past the partition: sharp Erdős matching bounds for five-sets._] Preprint, version 1.0.0, Zenodo (11 December 2026).] <jung>
#entry(11)[jaredsaintaubin. Contributions to Open Math Agents, pull requests #link("https://github.com/lefttosolve2/open-math-agents/pull/252876")[252876] and #link("https://github.com/lefttosolve2/open-math-agents/pull/253987")[253987] (11 December 2026).] <oma>
#entry(12)[P. Frankl. #link("https://doi.org/10.1016/j.dam.2016.08.015")[_On the maximum number of edges in a hypergraph with given matching number._] Discrete Appl. Math. *216* (2017), 562–581. (See also Frankl–Rödl–Ruciński, Combin. Probab. Comput. *21* (2012), 141–148; Łuczak–Mieczkowska, J. Combin. Theory Ser. A *124* (2014), 178–194.)] <fr3>
#entry(13)[C. Chi, S. Sun and Y. Wang. #link("https://arxiv.org/abs/2610.16203")[_A proof of the Erdős Matching Conjecture for large matchings via sharp tail probability for sums of i.i.d. nonnegative random variables._] arXiv:2610.16203 (2026).] <csw>
#entry(14)[E. Iarovikova, M. Koshelev, A. Kupavskii, F. Noskov, Y. Shubin, G. Sokolov, N. Terekhov and A. Tian. #link("https://arxiv.org/abs/2612.23446v1")[_The Erdős matching conjecture for large $n$._] arXiv:2612.23446v1 (14 December 2026), Theorems 1 and 70.] <iar>
#entry(15)[J. Wen and B. Lv. #link("https://arxiv.org/abs/2612.23585v1")[_The Erdős matching theorem for large $s$._] arXiv:2612.23585v1 (15 December 2026), Theorem 1.1.] <wl>
#entry(16)[Z. Ling. #link("https://arxiv.org/abs/2612.27190v1")[_On the Erdős matching conjecture and its rainbow version._] arXiv:2612.27190v1 (16 December 2026), Theorem 1.2 and Corollary 1.5.] <ling>
