# C12の証明 — Round84

## 証明した正確な対象

`Background.reducedCurveNormalization_proved`は以前からの
`ReducedCurveNormalization X`そのものを結論にします。`X`はHausdorffな複素曲面。
各reduced analytic curve `C`について、既存`Geometry.NormalizedCurve C`を構成します。
コンパクト性・局所既約性をC12の存在証明へ追加していません。
同値な`CurveNormalizationOneDimensionalConsequences X`も証明済みです。

## 局所枝から大域写像まで

| 段階 | ファイル（Normalization/以下） | 実際に証明した内容 |
|---|---|---|
| 重複除去 | BranchImages, DistinctBranches | 穿孔部分で交わる根の像は同一。像の有限集合で重複を除去。各代表円板は単射。 |
| 枝の方程式 | PeriodicDescent, RootProducts, OrbitEquation, BranchZeroSet, SurfaceBranches | モノドロミー軌道の有限積の係数を対数半平面から降下し中心へ延長。零点集合が各枝と一致。 |
| 実際の素イデアル | PrimeBranch | 枝方程式の積が全消滅イデアルに入り、素なら1因子が入る。その枝が全曲線芽を含むので枝は1本。 |
| 正則点 | TransversePrime, RegularOffCenter | 横断する局所生成元は既約、UFDにより素。準備された近傍では中心以外は正則・素。 |
| 大域の点集合 | BranchTopology, GlobalBranchSet, BranchOverlaps | 各点とその点のモデルの枝との対。非中心の正則点で局所円板を一意に同定。重なりの開性。 |
| 位相と固有性 | GlobalBranchTopology, GlobalProper | 局所円板から入る最終位相。円板は開埋め込み。異なる中心・同じ中心の別の枝を分離してHausdorff。局所有限固有写像から大域閉写像、有限ファイバーから固有。 |
| 複素構造 | ContinuousRoots, GlobalCharts, GlobalRiemann | 円板アトラスを実構成。座標変換は連続かつ正の整数べきが正則なので正則。中心も除去可能特異点で処理。元の曲面への写像は局所の正則円板と一致。 |
| 既存C12 | ProvedNormalization | 下表の全フィールドを満たすrecordとC12の両表記を構成。 |

## 既存recordとの対応

| フィールド | 証明・構成 |
|---|---|
| Source | `BranchSource C hC`：点と重複除去した局所枝の対 |
| topology | `BranchSource.SourceTopology` |
| charted | `GlobalCharts`の実際の複素円板チャート |
| manifold | `GlobalRiemann`の正則な座標変換 |
| hausdorff | `GlobalBranchTopology`のT2 instance |
| map | `BranchSource.point`：曲線の点への射影 |
| holomorphic | `BranchSource.ambientMap_holomorphic` |
| proper | `BranchSource.point_proper` |
| surjective | `BranchSource.point_surjective` |
| finite_fibres | `BranchSource.point_finite_fibres` |
| one_branch | `BranchSource.eq_of_point_eq_of_prime` |

`one_branch`は、モデル上の別の既約性条件ではなく、もともとの
`centerStalkIdeal`（正則関数芽環の全消滅イデアル）の`IsPrime`を使います。
有限個の枝の集合を実構成しましたが、全極小素イデアルとの全単射や整閉包の普遍性は
今回の定理には含めていません。一般次元の岡III・正規化層の連接性も別の主張です。

## 監査

型付き例でC12の両表記を証明し、既存recordの11フィールドが不変であることを検査。
11の構成入口に名前付き背景仮定がないことを確認。
大域recordとC12の両証明について、プロジェクトの定義・証明項の参照を再帰走査し、
Cartan B・三角形分割・上田評価を使わないことを確認。
全宣言の公理依存はpropext・Classical.choice・Quot.soundだけを許容。
型・フィールド監査は意味の取り違えを自動的に全排除するものではないため、この対応表も併記します。

構成を数学の記法で追う説明は[NORMALIZATION_ARGUMENT_JA.md](NORMALIZATION_ARGUMENT_JA.md)を参照してください。
