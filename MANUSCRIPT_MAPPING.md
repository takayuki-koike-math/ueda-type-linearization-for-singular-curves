# Round79の入口と今回の差分

最新入口は `ManuscriptPreparationFoundationsAssembly.lean` の
`theorem_1_1_preparation_foundations` / `_arbitrary` と
`theorem_1_2_preparation_foundations` / `_arbitrary`。
入力recordは `ReducedAnalyticFoundations`（C04・A02・A03）。C12、定理1.2ではA04を追加する。
C02と実際の曲面芽環UFDをC04から証明し、旧C02・A01を主定理の入力から除いた。
結論と原稿の対応は以下のRound78記録を保持する。以下の旧「7入力」「最新」等の表記は履歴として読む。

---

# 原稿と最新宣言の対応 — Round78

原稿の定理1.1・1.2を、残る標準入力7件の下で正式化した最新版。
通常の法線束、Picard群、ねじれ／Diophantine条件、内在的な無限型条件、
任意に選んだ平坦延長の芽に関する結論を保持している。

| 原稿の内容 | 最新の宣言 |
|---|---|
| 定理1.1・内在的な無限型条件 | `Ueda.Manuscript.theorem_1_1_line_bundle_foundations` |
| 定理1.1・任意の平坦延長 | `Ueda.Manuscript.theorem_1_1_line_bundle_foundations_arbitrary` |
| 定理1.2・内在的な無限型条件 | `Ueda.Manuscript.theorem_1_2_line_bundle_foundations` |
| 定理1.2・任意の平坦延長 | `Ueda.Manuscript.theorem_1_2_line_bundle_foundations_arbitrary` |
| 平坦延長の近傍の芽の比較 | `Ueda.Ordinary.extension_germ_independent_proved` |
| 全重なりの遷移関数 | `Flat.Cocycle` / `Main.FlatDefiningSystem` のU(1)値局所定数関数 |

4主定理入口のファイルは
`LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ManuscriptLineBundleFoundationsAssembly.lean`。
Round77の各入口へ、今回構成した `OrdinaryGluing.ordinaryPicardTheory C` を供給する。
元のC17を他の仮定へ移すことなく削減し、外部Picardモデルも不要になった。残る入力は
Round78では7件。現在の入力の型と出典は [Round79の一覧](ASSUMPTIONS5_STANDARD_JA.md) に示す。

上田評価の最新入口は `Background/UedaFromDerivedExponentials.lean` の
`uniform_for_metric_of_classical_geometry`、`referenceMetricUeda_of_classical_geometry`、
`smoothUniformUeda_of_classical_geometry`。名前付き背景入力はA04・C04のみ。
以前は入力だったC13～C18は全て導出済み。

```mermaid
flowchart TD
  A[局所円板での振動評価] --> B[有限細分と重なりでの伝播]
  B --> C[正規化と位相ゲージ]
  D[有限トーラスと証明済み指数写像] --> E[商位相と距離比較]
  C --> F[元の被覆上の一様Čech評価]
  E --> F
  F --> G[正規化と特異曲線への降下]
  H[コンパクト集合上の局所定数関数の延長] --> I[有限縮小による近傍コサイクル構成]
  I --> J[C16の導出]
  G --> K[原稿の定理1.1・1.2の最新版]
  J --> K
  L[通常の層とコサイクルの貼り合わせ] --> M[C17と通常Picard群の構成]
  M --> K
```

旧ソース・旧入口は保存している。旧定理の型に以前の背景入力が表示されても、
最新版の入力として残ることを意味しない。最新の宣言型と構造を
現在の版では [Round79の監査](verification/round79/audits/) で確認する。
検証結果は [PUBLICATION_VERIFICATION_JA.md](PUBLICATION_VERIFICATION_JA.md)。


## Round78のC17導出

C17の元の通常Picard分類・テンソル積・unitary貼り合わせを全て構成した。
最新4入口は構成済みPicard群を用い、外部PicardTheoryを要求しない。
標準入力は7件、上田評価の独立入力は0件。詳細はCLASSICAL_FOUNDATIONS_REVIEW_JA.md。
