# 定理 1.1・1.2 の外部入力一覧（Round 85）

**論文の最終定理 4 件に、追加の標準定理や文献上の評価を与える引数はありません。** [ANNS v0.57.0](https://github.com/takayuki-koike-math/anns-lean/tree/edf3c31f61e1a49cb22970c746db82ac55ab1f6c) のコミット `edf3c31f61e1a49cb22970c746db82ac55ab1f6c` に固定し、Cartan B とコンパクト Riemann 面の三角形分割を証明付きで利用します。

以下の宣言はすべて `Ueda.Manuscript` 名前空間にあります。

| 論文 | 通常版 | 任意の平坦な延長を指定する版 | 外部入力 |
|---|---|---|---|
| [定理 1.1](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/UedaEndpoints.lean) | `theorem_1_1_normalization_foundations_from_anns` | `theorem_1_1_normalization_foundations_arbitrary_from_anns` | 両方ともなし |
| [定理 1.2](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/UedaRiemann.lean) | `theorem_1_2_riemann_from_anns` | `theorem_1_2_riemann_arbitrary_from_anns` | 両方ともなし |

複素曲面内のコンパクト連結な被約解析曲線、法束の表示とユニタリ平坦性を引き続き仮定します。定理 1.1 では法束の有限位数性、定理 1.2 では曲線の局所既約性と指定した Picard 計量に関する Diophantine 条件も保っています。任意の延長版では延長 `L` を明示します。

## A03　Cartan B の元の命題を証明

[元の A03](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/Background/CartanBAnalyticExtension.lean) は、ℂ² の任意の Stein 開集合上のすべての連接加群層について、正の全次数で層コホモロジーが消えるという命題です。[接続証明](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/UedaCartan.lean) は論文側の構造層と正則凸包を ANNS の定義と照合し、[Oka.Stein.IsStein.transportB](https://github.com/takayuki-koike-math/anns-lean/blob/edf3c31f61e1a49cb22970c746db82ac55ab1f6c/Oka/SteinTransport.lean#L24) を適用します。`Ueda.Background.cartanTheoremB_from_anns` が `Ueda.Background.CartanTheoremB` を元の型のまま証明し、4 件すべてに必要な `SurfaceCartanCore` を与えます。

## A04　定理 1.2 で必要な三角形分割を構成

[元の A04](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/Background/LojasiewiczTriangulation.lean) は、局所可約な点をもつ場合も含め、複素曲面内の任意のコンパクト被約解析曲線に有限三角形分割を与える命題です。**この一般形は未証明です。** 定理 1.1 はもともと A04 を使いません。

定理 1.2 では、[証明済みの正規化（C12）](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/Normalization/ProvedNormalization.lean) の源がコンパクト Riemann 面であり、局所既約性により対象の曲線と同相です。そこで [ANNS.Riemann.compact_riemann_triangulable](https://github.com/takayuki-koike-math/anns-lean/blob/edf3c31f61e1a49cb22970c746db82ac55ab1f6c/ANNS/Riemann/Triangulation.lean#L73) を源に適用し、[頂点を有限集合に振り直して](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/TriangulationBridge.lean)、[同相写像に沿って曲線に移します](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/CurveBridge.lean)。[定理 1.2 の組立て](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ANNS/LocalizedEndpoints.lean) では、この曲線の計量とユニタリ Picard 群の表示、および正規化源の計量を構成します。2 件の最終定理は三角形分割の存在も分割データも引数に取りません。

## 検査と旧版の区別

[旧版の定理](LeanProjects/UedaTypeLinearization/UedaTypeLinearization/ManuscriptNormalizationFoundationsAssembly.lean) と、途中の条件付き定理は再利用のために残しています。[型と公理の検査](LeanProjects/UedaTypeLinearization/AuditANNSFinal.lean) では、旧版の型に Cartan B の証明を代入し、定理 1.2 では A04 の引数を除いた型と、各最終定理の型を比較します。公理の検査だけでは定理の引数として残った仮定を検出できないためです。Lean による型の比較とは別に、論文との数学的な対応は吟味する必要があります。

[機械可読の一覧](ASSUMPTIONS2_STANDARD.json) に最終定理の完全名、ソースの SHA-256、証明と接続先、[Round 84 の記録](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/0409621b26163ebdd4a39d6f710a0d99fa247510/ASSUMPTIONS2_STANDARD.json) への参照を収録しています。
