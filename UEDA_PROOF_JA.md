# Round79での保持

下記の上田評価の証明・距離比較は変更していない。
最新主定理の標準入力はC02・A01削除により5件。上田評価自体の入力はA04・C04のまま。

---

# 上田の一様評価：証明と距離比較 — Round78

Release61で証明し、Round78でも保持している解析的結論は、コンパクト連結Riemann面の非自明なunitary flat cocycleについて、被覆とEuclidean距離にのみ依存する正数 `L` が存在し、すべての正則0-cochainに

\[
\|a\|_\infty \leq \frac{L}{d_Q(1,[t])}\,\|\delta_t a\|_\infty
\]

が成立することです。実装は上限値そのものを入力せず、任意の非負の誤差上界 `B` に対する点ごとの評価で表現します。
`L` は `t, a, B` を導入する前に選ばれています。

## 局所解析から有限被覆へ

1. **局所振動** — `LocalOscillation.lean`。Borel–Carathéodoryから、単位円板上で絶対値が1以下の正則関数について、四分の一円板上で振動を `4(1-|f(w)|)`、絶対値不足を `5(1-|f(w)|)` で抑える。境界値 `|f(w)|=1`、誤差0も含む。これはRelease60の補助証明をライブラリに移したもの。
2. **有限細分** — `QuarterDiscCover.lean`。元の被覆に従属する外側の座標円板を選び、その内側の四分の一円板が面全体を覆うように有限個を取る。原稿の被覆自体に四分の一円板条件を課してはいない。
3. **重なりに沿った伝播** — `FiniteCoverPropagation.lean`。連結性から重なりの有限な道を得る。各道の評価定数を作り、有限個の組についてまとめて `K≥1` を取る。定数は正則関数にもflat束にも依存しない。
4. **有界性と正規化** — `CompactCochainNorm.lean`。コンパクト性、連続性、unitary重なりでの有界な誤差から全0-cochainの有界性を証明。実際の上限 `M` と近似最大点を取り、`M>0` なら `a/M` に正規化する。`M=0` は別に処理する。
5. **不足と位相** — `NormalizedCochainEstimate.lean`。正規化された関数の内側の円板での不足を `2KB`、振動を `8KB` で抑える。`2KB<1` なら各円板の基準値が非零なので、その位相をunitary gaugeに取る。五つの誤差の和から、すべての重なり上でゲージ後の遷移誤差を `(1+20K)B` で抑える。

ここで使う遷移関数は重なり上の局所定数関数であり、重なりの連結性は不要です。局所的に値を代入する段階でも、それぞれの点での実際の遷移値を使います。

## Euclidean距離への直接評価

`CocycleMetricControl.lean` の `transition_distance_bound` は、既存の `EuclideanClassMetric` に対し、ある `G>0` について

\[
\forall j,k,x\quad |t_{jk}(x)-1|\leq b
\quad\Longrightarrow\quad d_Q(1,[t])\leq Gb
\]

を証明します。この段階は、与えられた計量構造のほかに外部背景を引数として取りません。

商位相の定義と `natural_topology` により `classOf` は連続です。したがって十分小さい一様な遷移誤差は、単位元を含む局所Euclidean座標の領域に入り、単位元からの距離も1未満になります。
この「十分小さい」を線形の評価に変えるのが整数冪の議論です。
`|u^n-1|≤n|u-1|` を用い、`n=⌊e/b⌋` と取ると、中間の冪を含めて座標領域に留まります。
局所加法性により座標は `n` 倍になり、距離も `n` 倍になります。
これと距離1未満の評価から `d_Q≤const·b` を得ます。誤差が大きい場合はコンパクト性の直径上界を使い、誤差0は直接処理します。
この議論は単位元成分だけに範囲を狭めていません。

`GaugeMetricControl.lean` では、unitary gaugeでcocycleを変えても同じ商類であることを確認し、

\[
|t_{jk}(x)u_k-u_j|\leq b \Longrightarrow d_Q(1,[t])\leq Gb
\]

を得ます。また、同じ面上の開細分についてflat類の写像の単射性・連続性を使い、Round75で証明済みとなった元のC15を供給し、正数 `c` と

\[
c\,d_Q(1,[t])\leq d_R(1,[t|_W])
\]

を得ます。単射性や大域的な正の下界を新たに仮定してはいません。

## 元の被覆上の結論

`GlobalUedaEstimate.lean` で、`T` を元の商類空間の直径上界とし、例えば

\[
L=G(1+20K)/c+2KT+1
\]

を取ります。`2KB<1` では位相ゲージと距離比較を、`2KB≥1` では直径上界を使います。
正規化を戻すことで、最初の被覆のすべての係数について `L/d` 評価を得ます。
新しい一般的な入口 `uniform_for_metric` は、元の開被覆とその実際の `EuclideanClassMetric` が与えられていれば適用できます。
有限座標円板被覆についてその計量の存在を与える元のC14は、Round74で既存A04・C04から証明済みです。

## 使用した背景・文献との関係

最新の3入口は `Background/UedaFromDerivedExponentials.lean` の
`Ueda.UedaEstimate.uniform_for_metric_of_classical_geometry`、
`Ueda.referenceMetricUeda_of_classical_geometry`、
`Ueda.smoothUniformUeda_of_classical_geometry` です。
名前付き背景入力はA04（コンパクト曲線の三角形分割）とC04（正則関数の解析性）のみ。
以前は外部入力だったC14をRound74、C15をRound75で導出し、その証明を旧入口へ供給します。
定量的な解析評価は上記の証明で構成しています。

Round76では通常Picard群のunitary部分群P(C)への表示と距離移送C18も証明しました。
Round77では局所系の近傍延長C16をコンパクトHausdorffの位相論から証明しました。
Round78では通常直線束の分類・Picard群の構成C17も証明し、原稿主定理の標準入力は7件です。
C16・C17の削減はここでの上田評価の解析的証明を変更しません。
正確な範囲と出典は `ASSUMPTIONS7_STANDARD_JA.md` と `FOUNDATIONS_ROUND78_EN.md` を参照してください。

解析部分の方針は、著者提供版 Koike–Uehara, *A gluing construction of K3 surfaces*, §8、Lemma 8.1、Lemmas 8.7–8.9と位相による結論に対応します。
使用版の本文ページ38、43–45を照合済みです。PDFのSHA-256は
`b618b2b0eaf090c569b544b1732aaf79756b27653dd605ea6d598c469dd507d7`。
添付名は `[KUeh3]__T-Koike-T-Uehara__2025__A-gluing-construction-of-K3-surfaces__author-temporary__P0068.pdf` です。PDF自体は配布しません。

KUのinfimum距離そのもの、およびAppendix A.3全体を形式化したとは主張しません。
今回必要な向きの距離評価を実際のcocycle商上で直接証明したため、それらを追加前提として使う必要がありません。
Hashimoto–Koike–Matsumuraの一般複素多様体上のL²評価から、その入力である上田評価を逆に導く循環は用いていません。
一般複素多様体のL²理論への拡張は別の今後の課題です。


## Round78のC17導出

C17の元の通常Picard分類・テンソル積・unitary貼り合わせを全て構成した。
最新4入口は構成済みPicard群を用い、外部PicardTheoryを要求しない。
標準入力は7件、上田評価の独立入力は0件。詳細はCLASSICAL_FOUNDATIONS_REVIEW_JA.md。
