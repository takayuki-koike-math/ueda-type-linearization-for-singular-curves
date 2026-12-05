# Release61 時点の原稿と宣言の対応

現在の Round70 の入口と古典12入力については [README](README.md) と [ASSUMPTIONS12_JA.md](ASSUMPTIONS12_JA.md) をご覧ください。以下は上田評価を独立した入力から外した段階の記録です。

Release60の原稿との対応・意味監査を引き継ぎ、定理1.2の上田評価入力のみを証明で充足した追加版です。
定理の通常の法線束、Picard群、ねじれ／Diophantine条件、内在的な無限型条件は変更していません。

| 原稿の内容 | 現在の宣言 | 変更 |
|---|---|---|
| 定理1.1 | `Ueda.Manuscript.theorem_1_1_intrinsic` | ソース不変 |
| 定理1.2・延長の選択によらない | `Ueda.Manuscript.theorem_1_2_classical` | 上田入力を除去 |
| 定理1.2・任意の平坦延長 | `Ueda.Manuscript.theorem_1_2_classical_arbitrary` | 上田入力を除去 |
| 平坦延長の近傍の芽の比較 | `Ueda.Ordinary.extension_germ_independent_proved` | BG-019を除いたRelease60の証明を保持 |
| 全重なりの遷移関数 | `Flat.Cocycle` / `Main.FlatDefiningSystem` | `U(1)`値局所定数関数のまま |

`ManuscriptUedaAssembly.lean` の新しい最終定理には、`ReferenceMetricUeda`、`SmoothUniformUeda`、
`FunctionCechCoercive`、作成済み被覆・小分母制御・内部のEuclidean計量モデルを引数として要求しません。
`AuditUedaEstimate.lean` がこれらの不在を宣言型で検査します。

```mermaid
flowchart TD
  A[局所円板での振動評価] --> B[有限細分と重なりでの伝播]
  B --> C[正規化と位相ゲージ]
  D[商位相と局所Euclidean座標] --> E[遷移誤差から距離の直接評価]
  C --> F[元の被覆上の一様Čech評価]
  E --> F
  G[既存C14・C15の古典的背景] --> E
  G --> F
  F --> H[従来の正規化・特異曲線への降下]
  H --> I[原稿の定理1.2・古典18件のみ]
```

仮定付きの旧定理を削除・書換えせず、新しい定理から証明済みの引数を渡しています。
したがって、古い定理の型を表示すれば上田入力が残っていることがあります。最新の主張は上表の新しい宣言で確認してください。
