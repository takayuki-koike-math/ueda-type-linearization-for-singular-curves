# 上田型一様評価（Round 84 の入口）

[上田型評価の3つの入口](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/Analyticity/UedaFromTriangulation.lean) は次のとおり。

- `Ueda.UedaEstimate.uniform_for_metric_of_triangulation_only`
- `Ueda.referenceMetricUeda_of_triangulation_only`
- `Ueda.smoothUniformUeda_of_triangulation_only`

いずれも名前付き背景入力はA04（Łojasiewicz三角形分割のコンパクト曲線版）のみ。
従来必要だったC04にはRound 80 で証明した `planeHolomorphicAnalytic_proved` を渡す。
C14・C15・独立上田評価を再導入しない。既存の一般被覆への評価・Euclidean距離との比較を保持する。
被覆、連結性、コンパクト性等の通常の適用条件は元の定理文どおり明示されている。
