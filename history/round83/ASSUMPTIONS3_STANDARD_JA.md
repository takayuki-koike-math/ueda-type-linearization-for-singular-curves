# 残る標準入力 — Round83

残る標準入力の定義3件はRound82と同一。定理1.1はA03だけ、定理1.2はC12・A03・A04。C10は入力なし、C13/C18はA04だけ。C12全体は未証明。新規入力0。最新有効依存はeffective_external_inputs_round83。

定理1.1からC12を削除しましたが、プロジェクト全体では引き続き3件です。

## C12 `Ueda.Background.CurveNormalizationOneDimensionalConsequences`

岡の第三連接性定理の有限正規化（ANNS III.2.167、印刷p.509）と、一次元正規空間がRiemann面であること・ファイバーと局所枝の対応という標準的帰結。有限なRiemann面からのproper全射正則写像と枝の条件に分けた。旧C12とLeanで同値。正規化層の連接性そのものの正式化ではない。

範囲：`NormalizedCurve` にコンパクト性・同相性・被覆・距離下界・解評価は入っていない

## A03 `Ueda.Background.CartanTheoremB`

Cartanの定理B（Oka–Cartan vanishing theorem）。ℂ²内の任意のStein開領域上で、全ての連接O_D加群層の全正次数層コホモロジーが消える。ANNS III.2.165(B)、印刷p.508/PDF p.526。領域版はIII.2.162(B)。

範囲：任意次元のStein空間全体を定義したとは主張せず、用途に十分なℂ²開領域版を入力とする。実際のmathlib Sheaf.Hを使用。特殊な正則延長結論・ノルム評価・上田評価は含まない。多重円板のStein性はLeanで証明済み。

## A04 `Ueda.Background.LojasiewiczCompactCurveTriangulation`

Łojasiewiczの三角形分割定理のコンパクト複素解析曲線への適用。有限単体複体と、その幾何学的実現への同相写像が存在する。Łojasiewicz (1964), §3 Theorem 2, 印刷p.464。ANNS III.2.55・Remark III.2.56。入力はこのコンパクト曲線版であり、半解析集合の任意の局所有限族に対する原論文の全定理をLeanで定義したものではない。

範囲：データは頂点数・有限単体複体・同相写像の3フィールドのみ。H₁有限生成性、指標群、ゲージの核、商位相、Lie構造、距離、上田評価は含まない。コンパクト曲線を含む有限個の座標近傍で原定理を適用する通常の帰結を入力とする。

## 有効依存

| 用途 | 標準入力 |
|---|---|
| 定理1.1の2入口 | A03 |
| 定理1.2の2入口 | C12・A03・A04 |
| 局所表示・位相・C10 | なし |
| C13・C18 | A04 |
| 既存の上田評価3入口 | A04 |

C12に相当する新しい仮定への置き換えはありません。未完の枝の分離・prime芽との対応・大域貼り合わせはNEXT_NORMALIZATION_JA.md参照。