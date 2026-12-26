# 論文と Lean の対応

[プレプリント](https://arxiv.org/abs/2612.09133)の定理 1.1・1.2 について、通常版と任意の平坦延長を指定する版の計4つを公開しています。いずれも論文の幾何学的・算術的仮定を保ち、Cartan B や三角形分割などの外部定理を引数に取りません。[英語の対応表](MANUSCRIPT_MAPPING.md)に各定理の仮定と結論をまとめています。

## 入口

リポジトリ直下で `lake build UedaSupplement` を実行した後、次のように読み込めます。

```lean
import UedaSupplement

#check UedaSupplement.theorem_1_1
#check UedaSupplement.theorem_1_1_arbitrary
#check UedaSupplement.theorem_1_2
#check UedaSupplement.theorem_1_2_arbitrary
```

短い名前を入口にしていますが、従来の `Ueda.Manuscript.theorem_1_1_normalization_foundations_from_anns` など4つの名前も引き続き使えます。`_arbitrary` は、法束のユニタリ平坦な延長を任意に指定する版です。

## 証明の場所

ANNS v0.89.0（`113fc6c5c06e11cce6272a2432dfe3c3284423e9`）に、この論文の補助資料で作成した証明が `UedaTypeLinearization` として収録されています。論文側の4定理はその証明を読み込みます。

**依存関係の向き**　ANNS の滑らかな曲線への応用も同じ特異曲線の証明を使います。特異曲線の証明はその応用を使わず、ANNS の検索画面に載せた論文併用例にも依存しません。検証時には共有820モジュールの読み込み関係をたどり、循環がないことと外部の直接の読み込みが Lean の Init と Mathlib に限られることを調べます。

| 目的 | 参照先 |
| --- | --- |
| 定理 1.1 の両版、Cartan B の適用 | [UedaEndpoints.lean](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/UedaTypeLinearization/ANNS/UedaEndpoints.lean) |
| 定理 1.2 の両版、コンパクト Riemann 面の三角形分割の適用 | [UedaRiemann.lean](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/UedaTypeLinearization/ANNS/UedaRiemann.lean) |
| A03 の証明 | [UedaCartan.lean](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/UedaTypeLinearization/ANNS/UedaCartan.lean) |
| 正規化（C12）の証明 | [ProvedNormalization.lean](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/UedaTypeLinearization/Normalization/ProvedNormalization.lean) |
| 正規化の数学的な論証と実装との対応 | 保存版の[論証](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/93f9337745c16a3e8a3b735a3163d0e5160443fc/NORMALIZATION_ARGUMENT_JA.md)・[実装との対応](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/93f9337745c16a3e8a3b735a3163d0e5160443fc/NORMALIZATION_PROOF_JA.md) |
| 有限個の頂点への番号付け、正規化から曲線への移送 | [TriangulationBridge.lean](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/UedaTypeLinearization/ANNS/TriangulationBridge.lean)・[CurveBridge.lean](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/UedaTypeLinearization/ANNS/CurveBridge.lean) |
| 対象の曲線に特化した定理 1.2 の証明 | [LocalizedEndpoints.lean](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/UedaTypeLinearization/ANNS/LocalizedEndpoints.lean) |
| Siegel 優級数定理 | [SiegelMajorantTheorem.lean](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/ANNS/ChapterII/Siegel/SiegelMajorantTheorem.lean) |
| ソースの出典と依存関係 | [構成の説明](docs/ARCHITECTURE.md)・ANNS の[出典記録](https://github.com/takayuki-koike-math/anns-lean/blob/113fc6c5c06e11cce6272a2432dfe3c3284423e9/docs/UEDA_SOURCES.md) |
| 公開定理の型と公理を検査するコード | [Verification/Audit.lean](Verification/Audit.lean) |
| 再検証 | [現在の構成の手順](REVERIFY_JA.md)・[以前のソースと記録](history/README.md) |

## 三角形分割について

定理 1.2 では、局所既約性により正規化源が曲線に同相です。この事実を使った既存の証明によって、最終定理に三角形分割の外部入力を渡す必要がなくなっています。定理 1.1 は三角形分割を使いません。

局所可約な曲線も含む元の A04 全体を、この整理で新たに証明したり、ANNS の一般的な三角形分割定理へ接続したりしたわけではありません。旧版の定理や中間段階の補題には A04 を受け取るものがあります。

## 検証記録の読み方

[v0.89.0 の検証記録](Verification/ANNS_089.json)は、既存のコンパイル結果を再利用した検査です。共有820ファイルの内容が従来の固定版と一致することを確認し、論文側の入口を再コンパイルして、型、公理依存、共有モジュールの読み込み元を検査しました。[以前の CI の記録](Verification/RESULT.json) は ANNS v0.87.0 での結果です。

Lean による検査は形式化された命題とその証明に対するものです。論文の数学的な記述との対応については、別途吟味する必要があります。著者と ChatGPT/Codex の役割は [README](README.md) に記載しています。
