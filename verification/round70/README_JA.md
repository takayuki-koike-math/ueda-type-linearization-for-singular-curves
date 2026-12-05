# Round70：C05を導出した12入力版

2026-12-06 JST。原稿の定理1.1・1.2への最新入口は、古典12件の明示的な入力の下で検証しています。
上田評価の独立入力は0件。今回C05を既存のC02・C04から証明し、新しい外部入力は追加していません。
Round69以前の配布物とソースは保存しています。

## 今回の証明

1. 実際の二変数解析関数芽の環を定義し、係数芽多項式からの環準同型と線形座標変更の引戻しを構成。
2. 任意の被除数の解析関数芽に対して半径・積分円周を選び、準備多項式の円周上非零性を証明。
   前回のCauchy除法を適用して、有限次数の余りを係数芽多項式として得る。
3. C02の線形座標変更と単元を元に戻し、非零・非単元の任意の二変数芽fについて、
   その主イデアル商への係数芽多項式環からの全射を構成。単元の場合の零環も処理。
4. 二変数芽環のNoetherian性を導出。曲面の中心化チャートで、実際のHolomorphicAlong点芽環への全射を構成。
   C04は、実際の正則代表を解析関数へ変換するために使う。
5. 元のC05そのものを、C02とC04だけから証明。
   さらに、実際の曲面点環の各非零主イデアル商への係数芽多項式環からの全射も明示的に構成。
6. 主定理4入口からC05の引数を削除。仮定13件から12件へ削減。

最終宣言：`Ueda.Background.surfacePointNoetherian_proved`。
実際の商の全射：`Ueda.surface_quotient_polynomial_presentation`。
Round69の「全射の存在は未証明」という箇所は今回解消しました。

## 最新の主定理入口

`UedaTypeLinearization/ManuscriptNoetherianFoundationsAssembly.lean`：

- `Ueda.Manuscript.theorem_1_1_noetherian_foundations`
- `Ueda.Manuscript.theorem_1_1_noetherian_foundations_arbitrary`
- `Ueda.Manuscript.theorem_1_2_noetherian_foundations`
- `Ueda.Manuscript.theorem_1_2_noetherian_foundations_arbitrary`

原稿の通常の法線束・Picard群・ねじれ/Diophantine条件、任意の平坦延長を選ぶ版を維持。
両定理の遷移関数はU(1)値局所定数関数です。
古典事実自体をすべて証明したという意味ではなく、残る12入力の下での形式検証です。

## 残る入力と検証

`ASSUMPTIONS12_JA.md` / `ASSUMPTIONS12.json` に12入力の正確な宣言と出典を収録。
C02 Weierstrass準備、C06 局所Cartierなどは引き続き独立入力です。
`VERIFICATION_JA.md` が今回の実際の検証結果と範囲、`REVERIFY_JA.md` が再実行手順です。
新規5モジュールの空キャッシュ検証と全宣言監査を行い、基盤・mathlibのキャッシュは再利用しています。
古いソースや履歴資料の入力件数・未完了コメントは当時の状態です。最新の件数・入口は本書を優先してください。
