# 次のC12削除へ

## 変えない目標

`CoverConstruction/NormalizationGeometry.lean`の`Geometry.NormalizedCurve C`が必要。
Sourceの位相・複素1次元atlas・IsManifold・T2、Cへの正則proper全射、有限ファイバー、
そして写像先の全消滅イデアルの芽がprimeなら同じファイバーの2点が一致するone_branch。
`Background/CurveNormalizationStatement.lean`の整理された入力と元のC12は同値のまま。
このrecordを弱めてC12が消えたと扱わない。

## 利用できる完成物

`SurfaceModel`は任意の曲線点・指定された開近傍内で存在し、実際の局所曲線と
`PreparedModel`のRootSpaceの同相を持つ。有限個のprimitiveBranchについて、
正則円板写像、中心の一致、単射性、proper性、全体の被覆、有限ファイバーが証明済み。
`LogRoot.primitive`は同じ持ち上げを最小正周期で扱い、単射性を仮定しない。

## 未完の順序案

1. 正則ファイバーのmonodromy軌道で重複円板を除き、異なる枝の穿孔像が交わらないことを示す。
2. 各枝の解析的因子を構成する等により、primeな曲線芽では局所枝が1つであることを証明する。
3. 異なる点・座標で得た枝の芽の同一性を定義し、円板間の遷移が正則な局所同相になることを示す。
4. Hausdorffな大域空間へ貼り合わせ、複素1次元atlas、proper全射、有限ファイバー、one_branchを確認する。
5. 既存のC12型へ接続し、定理1.2の2入口からC12を削除して全体を再監査する。

これは今後の作業案であり、1–4が既に証明済みという意味ではない。
局所有限円板和の構成のみでは大域proper性やone_branchは得られない。
Cartan Bや三角形分割に正規化の結論を追加するような仮定移転もしない。

定理1.1は既にC12なし。C10は背景なし、C13/C18はA04だけ。
定理1.2でのみ残るC12の使用を対象に進めればよい。
