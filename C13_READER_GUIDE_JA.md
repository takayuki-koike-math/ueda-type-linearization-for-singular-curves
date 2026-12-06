# Round79での位置づけ

以下は保存したRound78時点のC13証明の読者案内。
本文の「標準入力7件」は履歴上の件数で、今回の最新入口はC02・A01を除いた5件。
最新一覧はASSUMPTIONS5_STANDARD_JA.md、今回の解析的証明はFOUNDATIONS_ROUND79_EN.md。

---

# C13の構成を読むための案内

Round73の証明を数学の言葉とLeanの宣言名で対応させる。Round78でもこの証明を保持している。
最新の主定理入口は `ManuscriptLineBundleFoundationsAssembly.lean` にあり、C14～C18も導出済みである。
元のC13は「この有限被覆で自明化できる平坦類の群に、自然な商位相と整合する
局所Euclideanな不変距離が存在する」という主張である。
その元の型を `Background.compactCurveFlatMetric_of_lojasiewicz` が返す。
外部入力はA04（コンパクト曲線の有限三角形分割）と既存C12（正規化）である。

```mermaid
flowchart TD
  A04["A04: 有限三角形分割"] --> H1["整数鎖・H₁の有限生成"]
  A04 --> Stars["開星とその収縮"]
  C12["既存C12: 正規化"] --> LPC["局所道連結性"]
  Stars --> Covers["経路持ち上げ・局所ゲージ・被覆の比較"]
  LPC --> Covers
  H1 --> Periods["周期指標の核 = ゲージの境界"]
  Stars --> Periods
  Periods --> Embed["元の商位相で有限トーラスに閉埋め込み"]
  Covers --> Embed
  Elementary["閉加法部分群の局所線形化を証明"] --> Metric["局所Euclideanな不変距離"]
  Embed --> Metric
  Metric --> C13["元のC13の全結論"]
```

## 二つの円周群の位相

モノドロミーを作るときは、局所定数の遷移関数から**離散ファイバー**の被覆空間を作る。
`Flat.DiscreteCircle` と `Cocycle.coveringCore` がこの役割を持つ。
経路を持ち上げた終点から `Cocycle.holonomy : FundamentalGroup →* Circle` を得る。

一方、平坦類をパラメータとして動かすときは、値域の円周群に**通常のコンパクトな位相**を使う。
コサイクルの各点での値に関する位相と、ゲージで割った商位相が `Flat.classTopology` である。
被覆の離散ファイバーの位相を、平坦類のパラメータ空間の位相には用いていない。

## 有限H₁とゲージ判定

有限単体複体Kに対し、整数係数で

`∂₁[i,j] = [j] − [i]`、`∂₂[i,j,k] = [j,k] − [i,k] + [i,j]`

と定義する。`Simplicial.H1 K` は `ker ∂₁ / im ∂₂` である。
実装は順序付きの辺・三角形を使い、重複頂点も許す。
`boundary_comp_boundary` と `h1_finitely_generated` が境界の整合性と有限生成性を証明する。

空でない単体に対応する開星の交わりは実際に収縮できる。局所定数コサイクルを辺の中心で評価すると
閉1コチェインになり、`flatPeriods` がH₁上の周期を与える。
周期が零なら円周群の可除性と指標の延長により頂点ポテンシャルが得られ、
`flatPeriods_zero_implies_gauge` がそれを実際の局所定数ゲージに戻す。
逆方向も証明されているため、周期指標の核はちょうどゲージの境界である。

H₁の有限個の生成元で周期を評価すると、開星被覆の平坦類群が有限個の円周群の積に埋め込まれる。
任意の開被覆から開星被覆への比較は、単連結な開星上で実際の被覆を自明化し、
局所ゲージを貼り合わせて構成する。`FiniteTriangulation.flatClass_finiteTorus_embedding` は
元の商位相についての閉埋め込みを返す。

`flatPeriods_zero_implies_pathHolonomy_trivial` は零周期から得たゲージを連続切断に変え、
実際の経路持ち上げモノドロミーが自明になることを示す。
全ての特異サイクルについて周期指標と経路モノドロミーを同一視する一般比較定理は、
今回の宣言には含めていない。C13の証明にもその比較定理を仮定していない。

## 構成した距離

距離の出発点は周期1の `UnitAddCircle = ℝ/ℤ` である。
代表元をr,sと書けば、その商距離は整数だけのずれを除いた最短距離であり、
有限積ではこれらの距離のL²和を取る。`FlatTorus.Torus m` はこのL²積である。
円周群の複素平面内の弦の長さを、そのまま局所Euclidean距離として使ってはいない。

`logChart` は各座標を `(-1/8, 1/8)` に持ち上げる。
`torusChart_distance` により、この小領域内で

`dist(a,b) = ‖log(a) − log(b)‖₂`

が**厳密に**成立する。`torusChart_add` は局所加法性を与える。
閉埋め込みの像Hを有限トーラスの閉部分群として考え、その指数写像の逆像をGとする。
`closed_subgroup_locally_vector` は、0の近傍でGが

`{v | 全ての実数tについて tv ∈ G}`

という実ベクトル部分空間と一致することを証明する。
小ベクトル列の正規化、単位球面のコンパクト性、整数倍による近似、直交射影が証明の材料であり、
閉部分群定理を新しい外部入力にはしていない。

この部分空間の正規直交座標を使う `subgroupEuclideanChart_distance` と
`subgroupEuclideanChart_add` を経て、`euclideanClassMetricOfCircleEmbedding` が
元の平坦類群へ距離と座標を移す。`natural_topology` を含む元の
`EuclideanClassMetric` の11フィールドを満たす。
距離は存在する一つの選択であり、H₁の生成元に依存しない標準的な一意の距離とは主張していない。

## 下流での使用と残る入力

`CompactCurveMetricFromTriangulation.lean` がこの一般的な構成にA04とC12を適用する。
`ManuscriptTriangulationFoundationsAssembly.lean` の主定理1.2入口は、ここで得たC13を
従来の定理へ渡す。主定理1.1には不要な三角形分割の前提を追加していない。

通常のPicard群の距離との比較には、今回までに導出した元のC15とC18、および証明済みの
`Ordinary.FullEuclideanCover.metric_independent` などを引き続き用いる。
C18の `FullEuclideanCover.sourceMetric` は、その通常Picard距離から移した被覆側の距離であり、
今回作った一つの距離との大域的な等距離性を追加仮定しているわけではない。
Round74でC14を既存A04・C04から導出し、Round75でC15を新規仮定なしに証明した。Round76ではC18も既存A04・C12から導出した。Round77でC16を背景入力なしで導出し、Round78ではC17も通常層の貼り合わせから導出した。標準入力は7件。
C18への接続は `Background/UnitaryPicardPresentationDerived.lean`、C14の経路は
`Background/CompactRiemannMetricFromTriangulation.lean` を参照。
C16のコードは `Background/FlatNeighborhoodExtensionDerived.lean`、今回のC17の構成は
`OrdinaryGluing/PicardConstruction.lean` と `CLASSICAL_FOUNDATIONS_REVIEW_JA.md` を参照。

宣言はすべて `LeanProjects/UedaTypeLinearization/UedaTypeLinearization/` 以下にある。
構成の主要ファイルは `Background/` 以下、通常Picard側の比較は `Ordinary/` 以下である。
入力の正式な一覧と出典は `ASSUMPTIONS7_STANDARD_JA.md`、監査結果は
`PUBLICATION_VERIFICATION_JA.md` と `verification/` 内の実行ログを参照する。

## Round77から保持した近傍延長

C16はコンパクトHausdorff空間での直接構成から証明した。
元の三角形分割入力は拡張していない。`neighborhoodExtension_on_stars` により、
実際の有限星状被覆に従属する近傍延長も構成できる。


## Round78のC17導出

C17の元の通常Picard分類・テンソル積・unitary貼り合わせを全て構成した。
最新4入口は構成済みPicard群を用い、外部PicardTheoryを要求しない。
標準入力は7件、上田評価の独立入力は0件。詳細はCLASSICAL_FOUNDATIONS_REVIEW_JA.md。
