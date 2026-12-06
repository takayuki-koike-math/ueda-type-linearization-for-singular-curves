# 残る標準入力5件

標準入力5件、上田評価の独立入力0件。元のC02全型をC04から収縮写像法で証明。実際の曲面正則関数芽環のUFD性もC04から証明し、一般の正則局所環UFD性A01を主定理の入力から除去した。一般環に対するA01の全型を証明したという主張ではない。残る5入力の型・出典はRound78と同一。

## C04 `Ueda.Background.PlaneHolomorphicAnalytic`

開集合上の複素正則関数の解析性。ANNS III.1.18, pp.353–354

範囲：複素 `ContDiffOn ℂ`。実C∞から解析性を仮定していない

## C12 `Ueda.Background.CurveNormalizationOneDimensionalConsequences`

岡の第三連接性定理の有限正規化（ANNS III.2.167、印刷p.509）と、一次元正規空間がRiemann面であること・ファイバーと局所枝の対応という標準的帰結。有限なRiemann面からのproper全射正則写像と枝の条件に分けた。旧C12とLeanで同値。正規化層の連接性そのものの正式化ではない。

範囲：`NormalizedCurve` にコンパクト性・同相性・被覆・距離下界・解評価は入っていない

## A02 `Ueda.Background.OkaSecondCoherence`

岡の第二連接性定理。複素曲面上の閉解析的部分集合の全消滅イデアル層は連接。ANNS III.2.163、印刷p.507/PDF p.525。連接性は局所有限生成と任意の有限関係層の局所有限生成で定義。旧A02の有限生成版はここからLeanで導出した。

範囲：実際の正則関数層と制限写像の核。任意のHausdorff複素曲面・開領域・閉解析的部分集合を量化。単項性、次元1、指定フレーム、延長、評価、上田結論は含まない。

## A03 `Ueda.Background.CartanTheoremB`

Cartanの定理B（Oka–Cartan vanishing theorem）。ℂ²内の任意のStein開領域上で、全ての連接O_D加群層の全正次数層コホモロジーが消える。ANNS III.2.165(B)、印刷p.508/PDF p.526。領域版はIII.2.162(B)。

範囲：任意次元のStein空間全体を定義したとは主張せず、用途に十分なℂ²開領域版を入力とする。実際のmathlib Sheaf.Hを使用。特殊な正則延長結論・ノルム評価・上田評価は含まない。多重円板のStein性はLeanで証明済み。

## A04 `Ueda.Background.LojasiewiczCompactCurveTriangulation`

Łojasiewiczの三角形分割定理のコンパクト複素解析曲線への適用。有限単体複体と、その幾何学的実現への同相写像が存在する。Łojasiewicz (1964), §3 Theorem 2, 印刷p.464。ANNS III.2.55・Remark III.2.56。入力はこのコンパクト曲線版であり、半解析集合の任意の局所有限族に対する原論文の全定理をLeanで定義したものではない。

範囲：データは頂点数・有限単体複体・同相写像の3フィールドのみ。H₁有限生成性、指標群、ゲージの核、商位相、Lie構造、距離、上田評価は含まない。コンパクト曲線を含む有限個の座標近傍で原定理を適用する通常の帰結を入力とする。
