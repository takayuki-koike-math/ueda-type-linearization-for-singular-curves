# Round79一括配布版の再検証

Python 3.10以上・Git・Elanが必要。WindowsではWSL Ubuntuを推奨。
Leanは4.37.0-rc1、mathlibは31ce06eaadf4a200c0e1407c5f10953cf606b8f8に固定。

このリポジトリを新しくチェックアウトし、リポジトリのルートで実行する。

```sh
elan toolchain install leanprover/lean4:v4.37.0-rc1
python3 verify_publication.py --integrity-only
python3 verify_publication.py --fetch-cache --require-clean
```

`--integrity-only` は Lean とネットワークを使わずにソースと配布物を照合する。
固定した外部依存とキャッシュが準備済みなら、全体検証では `--fetch-cache` を省略できる。
自前 `.lake/build` が既にあれば `--require-clean` は拒否する。旧検証フォルダを消す必要はなく新しいコピーを使う。
所有2プロジェクト全499モジュール、11ルート検査、新旧入口と5標準入力の監査を実行する。
外部依存の固定revision・追跡ソースと配布source hashを実行前後で照合する。

追加物だけを既存のRelease61統合コピーへ入れる場合：

```sh
python3 verification/round79/verify_additions.py --project /path/to/LeanProjects/UedaTypeLinearization --install --require-new-clean
```

この追加物検査は旧ソース・旧キャッシュを利用する。全体空キャッシュ検証とは区別する。
ソース整合性だけなら各スクリプトに `--integrity-only` を指定する。
一括検証の結果は `publication_verification_runs/`、追加物の検査結果は
`verification/round79/verification_runs/` の時刻別ディレクトリに保存される。
JSONに実コマンド・終了コード・経過秒・ログSHA256を記録する。
