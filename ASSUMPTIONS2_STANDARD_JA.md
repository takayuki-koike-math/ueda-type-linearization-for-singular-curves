# 残る標準入力 — Round84

残る独立標準入力はCartan Bと三角形分割の2件。元の定義・出典は不変。定理1.1はA03だけ、定理1.2はA03・A04。既存C12の全契約を証明済みで、別の入力へ移していない。旧仮定表はhistory/round83に保存。

## A03 `Ueda.Background.CartanTheoremB`

Cartanの定理B（Oka–Cartan vanishing theorem）。ℂ²内の任意のStein開領域上で、全ての連接O_D加群層の全正次数層コホモロジーが消える。ANNS III.2.165(B)、印刷p.508/PDF p.526。領域版はIII.2.162(B)。

範囲：任意次元のStein空間全体を定義したとは主張せず、用途に十分なℂ²開領域版を入力とする。実際のmathlib Sheaf.Hを使用。特殊な正則延長結論・ノルム評価・上田評価は含まない。多重円板のStein性はLeanで証明済み。

定義：`LeanProjects/UedaTypeLinearization/UedaTypeLinearization/Background/CartanBAnalyticExtension.lean`。元の定義のSHA256：`7e22c13534debc2f7eed511d9a77bf9b451f896560d6043a806def5969db640b`。

## A04 `Ueda.Background.LojasiewiczCompactCurveTriangulation`

Łojasiewiczの三角形分割定理のコンパクト複素解析曲線への適用。有限単体複体と、その幾何学的実現への同相写像が存在する。Łojasiewicz (1964), §3 Theorem 2, 印刷p.464。ANNS III.2.55・Remark III.2.56。入力はこのコンパクト曲線版であり、半解析集合の任意の局所有限族に対する原論文の全定理をLeanで定義したものではない。

範囲：データは頂点数・有限単体複体・同相写像の3フィールドのみ。H₁有限生成性、指標群、ゲージの核、商位相、Lie構造、距離、上田評価は含まない。コンパクト曲線を含む有限個の座標近傍で原定理を適用する通常の帰結を入力とする。

定義：`LeanProjects/UedaTypeLinearization/UedaTypeLinearization/Background/LojasiewiczTriangulation.lean`。元の定義のSHA256：`ca0040eadcbf7aba9e0ab4e414c46e79abfc57b44f75ac9f55b79ae16a1af953`。

## 有効依存

| 用途 | 標準入力 |
|---|---|
| 定理1.1の2入口 | A03 |
| 定理1.2の2入口 | A03・A04 |
| C12の全契約・局所枝・C10 | なし |
| C13・C18・既存上田評価3入口 | A04 |

C12は`reducedCurveNormalization_proved`で元の型をそのまま証明。新規標準入力0、独立上田評価入力0。幾何学的仮定（曲線のcompact性、局所既約性、Diophantine条件等）とは別の一覧です。

一般次元の正規化、整閉包の普遍性、全極小素イデアルの分類は今回の主張には含めません。既存C12が要求する実際の素な全消滅イデアル上の1点ファイバーは証明済みです。