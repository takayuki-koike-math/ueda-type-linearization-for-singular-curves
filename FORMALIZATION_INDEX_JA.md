# 論文と Lean の対応（Round 85）

定理 1.1・1.2 の通常版と任意の平坦延長を指定する版は、論文の幾何学的・算術的仮定を保ち、Cartan B や三角形分割などの外部定理を引数に取りません。[論文対応表（英語）](MANUSCRIPT_MAPPING.md)に各定理の仮定と結論をまとめています。

[UedaTypeLinearization プロジェクト](LeanProjects/UedaTypeLinearization/)で次のように読み込めます。

```lean
import UedaTypeLinearization.ANNS.UedaRiemann

#check Ueda.Manuscript.theorem_1_1_normalization_foundations_from_anns
#check Ueda.Manuscript.theorem_1_1_normalization_foundations_arbitrary_from_anns
#check Ueda.Manuscript.theorem_1_2_riemann_from_anns
#check Ueda.Manuscript.theorem_1_2_riemann_arbitrary_from_anns
```

| 目的 | 参照先 |
| --- | --- |
| 定理 1.1 の両版、Cartan B の適用 | [UedaEndpoints.lean](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/UedaEndpoints.lean) |
| 定理 1.2 の両版、コンパクト Riemann 面の三角形分割の適用 | [UedaRiemann.lean](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/UedaRiemann.lean) |
| A03 の証明 | [UedaCartan.lean](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/UedaCartan.lean) |
| 正規化（C12）の証明 | [ProvedNormalization.lean](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/Normalization/ProvedNormalization.lean)・[論証](NORMALIZATION_ARGUMENT_JA.md)・[実装との対応](NORMALIZATION_PROOF_JA.md) |
| 有限個の頂点への番号付け、正規化から曲線への移送 | [TriangulationBridge.lean](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/TriangulationBridge.lean)・[CurveBridge.lean](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/CurveBridge.lean) |
| 対象の曲線に特化した定理 1.2 の証明 | [LocalizedEndpoints.lean](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/LocalizedEndpoints.lean) |
| 外部入力と証明範囲 | [解説](CLASSICAL_FOUNDATIONS_REVIEW_JA.md)・[一覧](ASSUMPTIONS2_STANDARD_JA.md)・[JSON](ASSUMPTIONS2_STANDARD.json) |
| 旧版との型の比較・公理検査 | [AuditANNSFinal.lean](LeanProjects/UedaTypeLinearization/AuditANNSFinal.lean) |
| 再検証とハッシュ | [手順](REVERIFY_JA.md)・[検証記録](PUBLICATION_VERIFICATION_JA.md)・[ソースの SHA-256](SOURCE_MANIFEST.json) |

定理 1.2 では局所既約性により正規化源が曲線に同相です。この事実を使って最終定理から三角形分割の外部入力を除きました。局所可約な曲線も含む元の A04 全体は未証明です。旧版の定理や中間段階の補題には A04 を受け取るものがあります。
