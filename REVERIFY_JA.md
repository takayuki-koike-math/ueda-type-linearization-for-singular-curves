# 配置済みRound70の再検証

Python 3.10以上、Git、Elanを使います。Linux / Ubuntu WSL向けです。
`LeanProjects/UedaTypeLinearization` と `LeanProjects/SiegelMajorant` は兄弟ディレクトリのまま利用します。
Elan の導入には、[Lean プロジェクトの公式手順](https://github.com/leanprover/elan#installation)を利用できます。初回のツールチェーンと依存の取得にはネットワーク接続が必要です。

リポジトリのルートで実行します。

```sh
elan toolchain install leanprover/lean4:v4.37.0-rc1
python3 verify_publication.py --integrity-only
python3 verify_publication.py --fetch-cache --require-clean
```

`--integrity-only` はLeanやネットワークを使いません。
`--fetch-cache` は同梱lockfileに固定した外部依存とそのキャッシュを取得します。`lake update` は使いません。
`--require-clean` は自作2プロジェクトの `.lake/build` がないことを要求し、既存ファイルを削除しません。
キャッシュがある場合は新しく展開したコピーを使うか、再実行なら次を使います。

```sh
python3 verify_publication.py
```

検証内容：全ソースhash、固定Lean版、外部依存9件の固定revisionと追跡ソースの未変更、
全378ライブラリモジュールの明示ビルド、11ルート検査、Round70のビルドと4監査。
最新の4入口でC05の引数が不要であること、全9,779宣言のグローバル公理、残る12入力を監査します。

成功は `publication_verification_runs/<UTC日時>/RESULT.json` の `state = PASSED`。
内側の5検証の結果は `verification/round70/verification_runs/<UTC日時>/RESULT.json` です。
どちらも全コマンドの終了コードは0である必要があります。
開始時キャッシュの有無は外側のJSONに記録します。
`--require-clean` による自作コードの再構築でも、Leanコンパイラやmathlib自体のbootstrapは行いません。

同梱の今回の実績は、新規5モジュールだけを空キャッシュから検証したものです。
公開用ドライバの試験もキャッシュ利用の有無を別記します。
第三者が上記の空キャッシュ手順を実行できることと、こちらが今回それを実行したことは区別してください。
