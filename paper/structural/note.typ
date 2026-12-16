#set document(title: "Two obstructions to a large uncovered family on 33 points",
  description: "Partial argument for the eight-set problem. Exploratory research note.",
  author: "Rasmus Hjulskov", date: none)
#let ink = rgb("#172632")
#let accent = rgb("#14586a")
#let small(body) = text(size: 9pt, tracking: .45pt, fill: accent, smallcaps(body))
#set page(paper: "a4", margin: (x: 25.5mm, top: 24mm, bottom: 23mm),
  header: context {
    if counter(page).get().first() > 1 {
      [#small[Eight-sets on 33 points] #h(1fr) #small[Partial argument]]
      v(2pt)
      line(length: 100%, stroke: .5pt + rgb("#9caeb3"))
    }
  },
  footer: context {
    set text(size: 9pt, fill: accent)
    [Exploratory note · Unreviewed #h(1fr) #counter(page).display("1")]
  })
#set text(font: "Libertinus Serif", lang: "en", size: 12.65pt, fill: ink)
#set par(justify: true, leading: .69em, spacing: 1.04em)
#show math.equation.where(block: true): set block(above: 9pt, below: 9pt)
#show raw: set text(font: "DejaVu Sans Mono", size: .82em, fill: accent)
#show link: set text(fill: accent)
#show heading.where(level: 1): it => block(above: 0pt, below: 11pt)[
  #text(size: 17pt, weight: "bold", it.body)]
#show heading.where(level: 2): it => block(above: 14pt, below: 7pt)[
  #text(size: 12.6pt, weight: "bold", fill: accent, it.body)]
#let bc = math.binom
#let EE = math.bb("E")
#let vrr = math.op("Var")
#let thm(body) = text(weight: "bold", fill: accent, body)
#let sec(num, name) = {
  pagebreak()
  heading(level: 1)[#text(fill: accent)[#num.] #h(3pt) #name]
}
#align(center)[
  #small[Extremal set theory #h(9pt) · #h(9pt) Partial argument]
  #v(8pt)
  #text(size: 23pt, weight: "bold")[Two obstructions to a large\ uncovered family on 33 points]
  #v(4pt)
  #text(size: 12pt)[Rasmus Hjulskov #h(7pt) · #h(7pt) 16 December 2026]
  #v(2pt)
  #text(size: 9.8pt)[#link("https://github.com/rasmushjulskov/erdos-1020-eight-sets")[`https://github.com/rasmushjulskov/erdos-1020-eight-sets`]]
]
#v(6pt)
A family $F subset.eq bc([33],8)$ is _admissible_ if no four members are pairwise disjoint. It is _uncovered_ if no three points meet all members. The family of all eight-sets meeting a given triple has size
$ B=bc(33,8)-bc(30,8)=8 thin 031 thin 231. $
Can one prove $abs(F)<=B-474$ in the uncovered case without the six certificates of the main manuscript? We obtain necessary conditions on any counterexample.

#block(inset: (x: 13pt, y: 7pt), stroke: (left: 1.4pt + accent))[
  #thm[Proposition.] Suppose $F$ is admissible and uncovered and has at least $B-473=8 thin 030 thin 758$ members. Then
  - every triple is avoided by at least *1,090,001* members,
  - every four-set is avoided by at least *135,837* members, and
  - every pair meets at least *1,600,001* members.
]
Members disjoint from a triple are its _exteriors_. The first two bounds exclude families close to having a small cover. The last excludes families close to the complete family on 31 points. The argument uses no lower-rank matching theorem.

#thm[Structural consequence.] Fix any triple. Among the members disjoint from it, two disjoint members remain even after any 100,000 deletions. This excludes the case of pairwise intersecting exteriors.

== 1. Why count in a circle?
Fix a triple $T$ and a member $A$ avoiding $T$. On the remaining 22 points, any three disjoint seven-sets could be extended by the three points of $T$. At least one extension must fail under each assignment. A random assignment gives a lower bound of $1/3$ for the average fraction of failed extensions.

A circle of 22 points gives overlapping tests. When some seven-point interval has no available extension, the other 21 intervals can be grouped into seven disjointness tests. When every interval has an extension, the local failure patterns are more constrained. Section 3 converts this dichotomy into a bound of $4/11$ for a slightly modified weight. Its extra cost disappears in a variance estimate.

Section 2 supplies the averaging inequality. Sections 3–5 prove the proposition. Section 6 tests the limits of these counts. Section 7 proves the structural consequence by comparing the seven-point tails of an intersecting family with a lower shadow.

#sec(2, [An averaging inequality on two levels])
On an $m$-point set take the uniform probability measures on the $k$-sets and the $l$-sets. Let $(K_r g)(A)$ be the mean of $g(D)$ over $l$-sets $D$ with $abs(A inter D)=r$, for $abs(A)=k$. Write $K=sum_r c_r K_r$ and $t=sum_r c_r$. For a class $X$ of $k$-sets of density $a>0$, we use
$ EE_(A in X) (K g)(A) <= t EE g + sqrt(v (1-a)/a vrr(g)). quad "(1)" $
The following constants suffice. All decimals in the note denote exact rationals.
#block(width: 100%, above: 10pt, below: 10pt)[
  #set text(size: 11pt)
  #table(columns: (1.1fr, 3.25fr, .68fr, .78fr), stroke: none, inset: (x: 4pt, y: 6pt),
    align: (left, left, right, right),
    table.hline(stroke: .7pt + accent),
    [$(m,k,l)$], [Operator], [$t$], [$v$],
    table.hline(stroke: .5pt + accent),
    [$(30,8,7)$], [$K_0+0.28K_5$], [$1.28$], [$0.0313$],
    [$(30,8,7)$], [$K_0+0.177K_5+0.554K_6-0.349K_7$], [$1.382$], [$0.02123$],
    [$(31,7,8)$], [$K_0+0.18K_6$], [$1.18$], [$0.0344$],
    [$(31,6,8)$], [$K_0+K_6/7$], [$8/7$], [$0.0291$],
    table.hline(stroke: .7pt + accent))
]
#thm[Proof of (1).] For a $j$-set $S$ with $j<=min(k,l)$ write $u_(S)(D)=1_(S subset.eq D)$. On either level the spans $V_j$ of these functions are nested. Indeed, summing over the one-point extensions of a fixed $(j-1)$-set gives a positive multiple of its indicator. The spans begin with the constants and end with all functions.

Write $(x)_(u)=x(x-1) dots (x-u+1)$ for a falling factorial, with $(x)_0=1$. If $i=abs(A inter S)$, then
$ K_r u_(S)(A) = ((r)_i (l-r)_(j-i))/((k)_i (m-k)_(j-i)). $
Expand this function of $i$ in the basis $bc(i,h)$, the sum of the indicators of all $h$-subsets of $S$. By binomial inversion the coefficient of $u_S$ in $K u_S$, modulo $V_(j-1)$, is
$ d_(j)(k,l) = sum_r c_r sum_(i=0)^j (-1)^(j-i) bc(j,i)
  ((r)_i (l-r)_(j-i))/((k)_i (m-k)_(j-i)). $
The adjoint exchanges $k,l$, by uniform sampling of pairs. Thus $K^* K$ acts on $V_j inter V_(j-1)^perp$ on the $l$-level by $d_(j)(k,l)d_(j)(l,k)$. Indeed its action modulo the lower span is scalar, and self-adjointness preserves the orthogonal complement. When $l>k$, $K$ kills the remaining spaces since the adjoint has image in $V_k$.

Substitution for $1<=j<=min(k,l)$ gives the four respective maxima
$ 85169/2722500, quad 103367889/4870250000, quad 26569/772800, quad 201601/6942320. $
Each is below the displayed $v$. Apply Cauchy–Schwarz to $1_X-a$ and $K(g-EE g)$ and divide by $a$. This proves (1).

#sec(3, [Holes through a triple])
Fix a triple $T$, and let $X$ consist of the $e$ members avoiding $T$. On the 30 points outside $T$, let $h(D)$ count the points of $T$ whose addition to a seven-set $D$ gives a set missing from $F$. Put
$ a=e/bc(30,8), quad b=EE h/3, quad 3bc(30,7)b<=e+473. quad "(2)" $
The last inequality holds because the entire triple star has at most $e+473$ missing members. Fix $A in X$. Three disjoint seven-sets outside $T union A$ admit no assignment of distinct centers giving three present extensions. In particular their $h$-values sum to at least three, by testing the three cyclic assignments. Averaging already gives at least $bc(22,7)$ missing extensions, so $e>=170 thin 071$.

== A stronger average
Give each $D$ weight $g(D)=phi(h(D))$ by the rule
$ phi(0)=0, quad phi(1)=4/11, quad phi(2)=2/3, quad phi(3)=1. $
We claim that $K_0 g(A)>=4/11$ for each $A in X$.

Arrange the 22 remaining points around a circle. List the 22 intervals of length seven in order of starting points advancing seven places at a time. This visits every interval, and any three successive intervals are disjoint.
- If an interval has three holes, remove it from this list. The remaining consecutive run splits into seven triples. Each triple has total weight at least one since $g>=h/3$. With the removed interval the total is at least eight.
- Otherwise each interval has an available center. In a triple containing an interval with zero holes, both other intervals have at least two holes. Indeed, if one has at least two choices, assign the other one first, then that one, then the unrestricted interval. This would give a matching. Thus zeros have cyclic distance at least three in the list. Group each zero with its two neighbors. Such groups are disjoint, and each has weight at least $4/3>=3 dot 4/11$. All ungrouped intervals have weight at least $4/11$.

A uniform circle makes each interval a uniform seven-set off $T union A$. Dividing the total weight by 22 and averaging proves the claim. In the first row of the table $K g>=K_0 g$. The second row works when the family is shifted and $T=[3]$. Every seven-subset of $A$ then extends through each center by a shift, so $K_7 g(A)=0$.

#sec(4, [From the average to the exterior count])
Set $d=EE g-b$. The four weights give $d>=0$ and $g^2<=h/3-6(g-h/3)$ pointwise. Hence $vrr(g)<=b(1-b)-6d$. In either of the first two rows, (1) gives
$ 4/11 <= t(b+d) + sqrt(v (1-a)/a (b(1-b)-6d)). $
For $a<=0.19$ the right side is largest at $d=0$. Indeed, $6 sqrt(v(1-a)/a)>t$ and $sqrt(b(1-b))<=1/2$, so the derivative in $d$ is negative wherever the square root is positive. Consequently
$ 4/11 <= t b+sqrt(v (1-a)/a b(1-b)). quad "(3)" $

== Two applications
For the first row consider $170 thin 071<=e<=1 thin 040 thin 000$. For the second, assuming shiftedness and $T=[3]$, consider $1 thin 040 thin 001<=e<=1 thin 090 thin 000$. By (2), $b<=c a$, with $c=0.962$ and $0.959$ respectively. This follows by checking $bc(30,8)(1+473/e)/(3bc(30,7))$ at the lower endpoints.

In both intervals $b<=c a<0.19$, so (3) implies
$ 4/11<= t c a + sqrt(v c (1-a)(1-c a)). $
The right side increases in $a$ on these intervals. The absolute derivative of $sqrt((1-a)(1-c a))$ is at most $1/(1-a)$, and $t c>sqrt(v c)/(1-a)$. At the upper endpoints, substituting $a=frac(e,5 thin 852 thin 925)$ gives upper bounds $0.3621$ and $0.3635$ respectively, both below $4/11$. These comparisons follow by squaring after moving the linear term.

== Why the second pass applies to every triple
Every triple in every putative counterexample now has at least 1,040,001 exteriors. A shift replacing $j$ by $i<j$ whenever the new member is absent preserves size and admissibility. In a new matching, restore the changed member. If another member uses $j$, its version using $i$ was already present, and the two labels can be exchanged.

A family fixed by all shifts is called _shifted_. A covering triple created by this shift must contain $i$ and omit $j$, since only sets gaining $i$ and losing $j$ have changed. Denote its other two points by $L$. Before the shift every member avoiding $L$ must use $i$ or $j$. The seven-point tails occurring with $i$ alone and $j$ alone outside $L$ must be disjoint as lists, since a common tail would survive with $j$. Each list has at least 1,040,001 entries by the first pass, exceeding $bc(29,7)=1 thin 560 thin 780$ in total.

Thus shifts preserve uncoveredness here. Label the chosen triple first and shift to termination, which follows since each change decreases the sum of all labels. Its exterior count can only decrease. The second pass proves the triple bound in the original family.

#sec(5, [Four-set avoidance and pair incidence])
== Four points
Label a specified four-set first and shift as in Section 4. Write $e_j$ for the number of members avoiding $[j]$. For a seven-set on the remaining 29 points let $h$ count its missing extensions through $[4]$. Set $N=bc(29,7)$ and let $p$ be the fraction of these tails with $h=0$. By shifting, $N p=e_3-e_4$. The star through $[3]$ misses at most $e_3+473$ members. Counting the failed fourth extensions as well gives
$ N EE h<=N+e_4+473. $
List the 29 seven-point intervals in steps of seven on a uniform circle. Every four consecutive intervals are disjoint. Each such window has total $h$ at least four by cyclic assignments. Let $Z$ be the number of zeros in the list. If some entry equals four, remove it and split the rest into seven windows. The total is at least 32. Since no window has four zeros, $4Z<=3 dot 29$, giving $Z<=21$.

If there is no four, a window with $z$ zeros has total at least $4+z$. For $z=1$ the other three must fail to admit distinct choices among four centers. Since all have a choice, two have the same sole choice or all three have at most two choices each, giving total at least six. For $z=2$ both remaining intervals have the same sole choice. Three zeros would allow distinct choices. Summing over windows gives total at least $29+Z$ in this case.

In either case the total is at least $29+Z/7$. Averaging over the circle gives
$ N EE h>=N+(e_3-e_4)/7, quad 8 e_4>=e_3-7 dot 473>=1 thin 086 thin 690. $
This proves the claimed bound, since shifting can only decrease $e_4$.

== Two points
Fix a pair and write $R$ for the number of members meeting it. On the other 31 points let $g$ indicate missing eight-sets and put $b=EE g$. Then
$ R>=142 thin 033+bc(31,8)b. $
For each of the two ways to use one point of the pair, take the class of seven-point tails of members. For a tail $A$ in either class, $K_0 g(A)>=1/3$ by partitioning the other 24 points into three eight-sets. For members using both points take the class of six-point tails. Now $K_0 g(A)>=9/25$. On the remaining 25 points take eight-point intervals in steps of eight. Each three consecutive intervals include a missing set, so at least nine of the 25 are missing.

#sec(6, [The pair bound and the remaining problem])
Suppose $R<=1 thin 600 thin 000$. Then $b<=b_*=frac(1 thin 600 thin 000-142 thin 033,7 thin 888 thin 725)<0.185$. Also $b>0$, as at least one class is nonempty and forces a missing set. For either tail size write $a$ for its class density and $z$ for the lower bound on $K_0 g$. For a nonempty class the corresponding row of (1) gives
$ z<=t b+sqrt(v (1-a)/a b(1-b)), quad
 a<=frac(v b(1-b),(z-t b)^2+v b(1-b))=:U(b). $
The density bound holds for empty classes too. Here $z-t b>0$ and $U(b)/b$ increases. Indeed its denominator after canceling $b$ and dividing by $1-b$ is $(z-t b)^2/(1-b)+v b$. Its derivative is negative since $(z-t b)(2t-z-t b)>v$ throughout, as is seen at $b_*$.

Denote the two bounds by $U_7,U_6$. At $b_*$ direct substitution gives
$ 2 bc(31,7)U_7(b_*)<1 thin 476 thin 102, quad
 bc(31,6)U_6(b_*)<121 thin 720. $
Hence $R/b<frac(1 thin 600 thin 000,b_*)$, whereas $R/b>=bc(31,8)+frac(142 thin 033,b)>=frac(1 thin 600 thin 000,b_*)$. This contradiction completes the proposition.

== Why the size tests alone cannot finish the proof
Take all eight-sets with at least four points in $[16]$. There are 8,598,278. Retain all sets taking at least five, then enough of the four-point layer to give exactly $B$ members. This can be done shifted while retaining a matching and excluding the balanced set $D={4,8,dots,32}$.

Indeed, group the first 16 and the next 16 points separately into four consecutive groups of four. Join group $i$ of the first half to group $5-i$ of the second. Under coordinatewise order on sorted lists these four disjoint members force at most
$ sum_(i=1)^4 bc(4i,4)bc(20-4i,4)=72 thin 940 $
predecessors in the four-point layer. None forces $D$, since each either begins before 4 or ends before 32. Sets weakly later than $D$ in the layer must use 16 and end at 32 or 33, so there are at most $bc(15,3)(bc(17,4)-bc(15,4))=461 thin 825$. The higher layers contain 4,266,678 sets. Fill the remaining places in any order respecting predecessors and avoiding this upper class.

Deleting 567,047 sets leaves at least 2,273,648 avoiding each triple and 1,289,236 avoiding each four-set. At most 5,497,050 avoid any pair. The worst choices before deletion are respectively the first three, the first four and the last two points, by shifting. Thus all three tests pass. Even testing four copies of one member fails to detect the matching here. Putting four copies of $A$ in the prefix test would require $4 abs(A inter [u])<=u$ for every $u$, equivalently $A$ weakly later than $D$.

#sec(7, [Two disjoint members outside each triple])
Let $T=[3]$. Suppose we can delete 100,000 exteriors so that the remaining exteriors form an intersecting family $J$. Then $abs(J)>=990 thin 001$. Shift $F$ and $J$ together, using only the 30 points outside $T$. A shift preserves inclusion of families. On each orbit of size two under the transposition it fills the earlier position first. It also preserves intersectingness by the matching argument of Section 4. Stop when both families are shifted on the 30 points. The exterior count of $F$ is unchanged, and Section 4 ensures that $F$ remains uncovered.

Split $J$ at point 4. Let $Y$ be the members avoiding 4 and $Z$ the seven-point tails of those using it. Put $q=abs(Y)$. The four-set bound applied to the shifted $F$ gives $q>=135 thin 837-100 thin 000=35 thin 837$.

== A reflection bound
Two members of $Y$ meet in at least two points. If they shared just one point, shifting it to 4 in one member would contradict intersectingness of $J$. Write a member of $Y$ as a word of length 29 with eight ones. In some prefix the ones must outnumber the zeros by two. Otherwise the first one together with the first seven zero positions gives a set weakly earlier than the member and meeting it only once. Indeed, up to each successive one there are at least as many zeros as preceding ones. Shiftedness gives a contradiction.

Switch zeros and ones through the first prefix reaching a lead of two. This yields a word with six ones. Its first prefix reaching a deficit of two recovers the switching point, so $q<=bc(29,6)=475 thin 020$.

== The opposing shadow bound
Complementing the members of $Y$ in the 29 points gives $q$ sets of size 21. Their seven-subsets form a shadow of size $s$ disjoint from $Z$, since $J$ intersects. Thus
$ q>=990 thin 001-bc(29,7)+s=s-570 thin 779. $
The Kruskal–Katona theorem minimizes the shadow on an initial colexicographic segment. For each strictly decreasing list below this gives
$ q>=sum_i bc(b_i,21-i) quad ==> quad s>=sum_i bc(b_i,7-i). $
Starting at $q>=35 thin 837$, use each row to justify the next one. Indices start at zero.
#block(width: 100%, above: 9pt, below: 8pt)[
  #set text(size: 11pt)
  #table(columns: (1.2fr, 1.35fr, 1fr, 1.1fr), stroke: none, inset: 3pt,
    align: (left, right, right, right),
    table.hline(stroke: .7pt + accent),
    [List], [Threshold for $q$], [Bound on $s$], [Bound on $q$],
    table.hline(stroke: .5pt + accent),
    [25, 24, 23], [32,131], [648,945], [78,166],
    [26, 24], [76,406], [792,396], [221,617],
    [26, 25, 24], [161,414], [877,404], [306,625],
    [27, 23], [297,781], [988,977], [418,198],
    [27, 25], [349,140], [1,065,130], [494,351],
    table.hline(stroke: .7pt + accent))
]
The last row contradicts the reflection bound, proving the consequence.

Choose a maximal list of disjoint pairs of exteriors in which no member is used twice. Removing all listed members leaves an intersecting family. There must therefore be at least 50,001 pairs. Different pairs may share ground points.

#pagebreak()
= Notes on scope and verification
== Logical scope
The argument proves the target upper bound $B-474$ for an uncovered admissible family as soon as one of the following holds.
- Some triple is avoided by at most 1,090,000 members.
- Some four-set is avoided by at most 135,836 members.
- Some pair meets at most 1,600,000 members.

The remaining task is to exclude an uncovered admissible family of size at least $B-473$ passing all three tests and the disjoint-pair test in Section 7. The example in Section 6 even passes that last test. After 100,000 deletions at least 2,173,648 members still avoid each triple, exceeding the Erdős–Ko–Rado bound $bc(29,7)$ for intersecting eight-sets on 30 points.

For a disjoint pair of exteriors the remaining 17 points must support an intersecting family. One difficulty is that testing only completions using one center apiece can miss a matching. In Section 6 take $T=[3]$. A disjoint exterior pair already uses at least eight of the first 16 points, leaving at most five of $[16]$ outside the pair and $T$. Two further members using one center apiece would need six.

== Checking the numerical comparisons
Run the rational checks from the repository root using the Python standard library.
```sh
python3 -B paper/structural/check.py
```
The script checks the multipliers in Section 2, the endpoint comparisons and the counts in Sections 6–7. It reads no certificate data. These checks cover arithmetic only.

Build from the same directory in the main paper’s Python environment.
```python
import typst
typst.compile("paper/structural/note.typ",
              output="paper/structural/note.pdf",
              ignore_system_fonts=True, timestamp=0)
```

== Background and status
The interval arguments use the circle method of G. O. H. Katona, #link("https://doi.org/10.1016/0095-8956(72)90054-8")[_A simple proof of the Erdös-Chao Ko-Rado theorem_], Journal of Combinatorial Theory, Series B *13* (1972), 183–184. For the iterated shadow inequality of Section 7 see the #link("https://encyclopediaofmath.org/wiki/Kruskal-Katona_theorem")[Kruskal–Katona theorem] and the references there, in particular J. B. Kruskal, _The number of simplices in a complex_, Mathematical Optimization Techniques (1963), 251–278.

The use of a signed intersection operator for exteriors and holes builds on the private project’s earlier slice estimates. Section 2 derives all multipliers used here directly. The manuscript’s shifting and one-exterior arguments supply the starting reductions.

OpenAI Codex developed and drafted this exploratory argument with access to the private project. It has no separate Lean formalization or independent mathematical review. No claim of historical priority is made. The main manuscript and its formal proof are unchanged.
