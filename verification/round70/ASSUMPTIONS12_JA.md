# 残る外部入力12件と出典

C05を既存のC02・C04から導出。独立古典12件・上田評価0件。新しい外部入力なし。

## C01 `Ueda.Background.PolydiscSteinExtension`

多重円板内の解析的零集合上の正則関数は同じ開多重円板へ正則延長できる。Cartan Bの標準的帰結。既存照合はAgler–McCarthy, Theorem 1.1, p.289

範囲：有界性、線形な選択、作用素ノルム、次数独立Dは結論にない

## C02 `Ueda.Background.PlaneWeierstrassPreparation`

非零関数芽に線形座標変更後のWeierstrass準備。Demailly II.(2.1), pp.79–80

範囲：`PlanePreparation` 全フィールドを確認。単元・monic多項式・局所半径まで。最終根分離、collar、拡張作用素なし

## C04 `Ueda.Background.PlaneHolomorphicAnalytic`

開集合上の複素正則関数の解析性。ANNS III.1.18, pp.353–354

範囲：複素 `ContDiffOn ℂ`。実C∞から解析性を仮定していない

## C06 `Ueda.Background.ReducedCurveLocalEquations`

非特異曲面の被約曲線は局所Cartier。ANNS III.2.60、III.1.33、III.2.37、III.2.163

範囲：実際の全消滅イデアルの局所生成元。指定平坦フレーム、良い被覆、評価は返さない

## C12 `Ueda.Background.CurveNormalizationOneDimensionalConsequences`

岡の第三連接性定理の有限正規化（ANNS III.2.167、印刷p.509）と、一次元正規空間がRiemann面であること・ファイバーと局所枝の対応という標準的帰結。有限なRiemann面からのproper全射正則写像と枝の条件に分けた。旧C12とLeanで同値。正規化層の連接性そのものの正式化ではない。

範囲：`NormalizedCurve` にコンパクト性・同相性・被覆・距離下界・解評価は入っていない

## C13 `Ueda.Background.CompactCurveFlatMetric`

compact reduced curveのunitary指標群と、固定有限被覆で自明化可能な閉部分群のEuclidean幾何。ANNS II.3.81、III.2.55、p.549の記述

範囲：実cocycle商の自然位相を指定。正規化引戻しの単射性・大域距離下界・解析評価なし

## C14 `Ueda.Background.CompactRiemannFlatMetric`

compact Riemann面の有限円板被覆について同じ幾何。円板上の局所系は自明

範囲：任意の歪んだ不変距離を許す仮定ではない。束に対する解析評価なし

## C15 `Ueda.Background.FlatHomExponential`

compact abelian Lie群の連続準同型を局所指数座標で線形化。Lie群の通常の指数写像の自然性。Etingof Theorems 3.13, 7.5

範囲：`ExponentialPullbackData` に線形写像の単射性・正の最小特異値・大域距離下界を入れていない

## C16 `Ueda.Background.SurfaceFlatNeighborhoodExtension`

コンパクト中心上のunitary LC cocycleを、有限細分後に開近傍へ延長。ANNS II.3.115(i),(iii)、II.3.117

範囲：法線フレームへの適合、形式自明性、解析線形化なし。通常の局所系の近傍連続性

## C17 `Ueda.Background.OrdinaryLineBundleClassification`

実際の階数1層の同型類上のPicard群、実テンソル積、unitary cocycleの貼り合わせ。ANNS II.3.103–104、III.2.58、III.2.123

範囲：`PicardTheory` にflat類の単射性、ねじれ反映、位数一致、距離評価を入れていない。それらは下流で証明

## C18 `Ueda.Background.UnitaryPicardEuclideanPresentation`

全unitary局所系を表示する有限被覆と、通常P(C)の自然位相・Euclidean距離の被覆商への移送。ANNS II.3.81、III.2.55、III.2.123、p.549

範囲：入力として既に証明したflat単射性を要求する。`FullEuclideanCover` の全射・等長性はこの分類・距離移送の内容。Diophantine下界そのものは返さない

## D01 `Ueda.Background.SurfacePointKrullDimensionTwo`

複素曲面の正則関数芽環のKrull次元は2。ANNS v1.2、Definition III.2.40直後、印刷頁423/PDF頁441。局所座標による随伴次数環とHilbert–Poincareの計算。

範囲：曲線の生成元・被覆・正規化・距離・上田評価を含まない。実際のHolomorphicAlongの芽環に対するこの事実は未証明の外部入力。
