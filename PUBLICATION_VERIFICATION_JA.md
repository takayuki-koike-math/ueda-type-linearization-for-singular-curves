# Round84一括配布スクリプトの実検証

新しいWSLコピーで`python3 verify_publication.py --require-clean`を実行し、成功。
実行ID：`20261207T125404_021539Z`。外側コマンド時間合計：約50.7分。

- 所有2プロジェクトの`.lake/build`は開始時に両方不存在。
- 全610ライブラリモジュールを自前空キャッシュからビルド。11ルート検査も実行。
- 外側15・内側6コマンドすべて終了コード0。全12,845宣言・新規220宣言を公理監査。
- C12の両表記を型付きで証明。元のNormalizedCurveの全11フィールドは不変。
- 枝・素イデアル・大域位相・固有性・正則性等の11構成入口に名前付き古典入力なし。
- 大域recordとC12の両証明の3入口は、定義・証明項の参照を再帰走査し、Cartan B・三角形分割・上田評価を使わないことを確認。
- 新しい4主定理入口を型付き監査。定理1.1はCartan B（A03）のみ、定理1.2はA03・A04。C12の仮定なし。
- 残る2入力の定義・返す構造を再帰監査。型・出典はRound83と同一。
- 既存の上田評価3入口はA04のみ。独立上田評価入力0、新規標準入力0。
- 旧Round83の4入口と追加宣言も履歴として再検証。
- 全宣言の許容公理はpropext・Classical.choice・Quot.soundのみ。独自公理・sorryAxなし。
- 固定外部依存9件のrevision・追跡ソースを実行前後で確認し、不変。
- ソース・設定628項目（Lean621ファイル）のhashを実行前後で確認。
- Round83以前のソースとZIPは保存版検査も含めhash不変。

コンパイラとMathlib等の固定外部依存キャッシュは使用。コンパイラ・Mathlibのbootstrapや
初回ネットワーク取得の検査ではない。スタイル・非推奨API等のlinter warningはある。
証明した範囲は既存C12の全契約。一般次元の正規化・整閉包の普遍性・全極小素イデアルの分類は含めない。

証跡：`verification/publication_driver/driver/RESULT.json`と各ログ。
内側6検査：`verification/publication_driver/round84/RESULT.json`。
先行する独立統合検証：`verification/round84/evidence/verification/RESULT.json`。
独立統合検証と全体空キャッシュ検証はいずれも1試行で成功。
検証後の追記は結果・ログ・説明文のみ。Leanソースと検証スクリプトは検査時と同一。
配布用に実行環境固有のパスを略記した。元の証跡のハッシュと対応は[検証記録の説明](verification/RECORDS.md)を参照。
