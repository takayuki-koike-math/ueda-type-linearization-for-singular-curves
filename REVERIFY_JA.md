# 再検証 — Round84

必要環境：Python 3.10以降、Git、Elan、Linux/WSL。固定Leanは
`leanprover/lean4:v4.37.0-rc1`、Mathlib commitは
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`です。
残る依存も同梱lake-manifestで固定し、verify.pyがrevisionと追跡ファイルを検査します。
既存の依存固定値を更新しないでください。

このリポジトリを新しくチェックアウトし、リポジトリのルートで実行します。

```bash
python3 verify_publication.py --integrity-only
elan toolchain install leanprover/lean4:v4.37.0-rc1
export LEAN_NUM_THREADS=8
python3 verify_publication.py --fetch-cache --require-clean
```

固定依存のキャッシュが既に揃っていれば`--fetch-cache`は不要です。
`--require-clean`はUedaTypeLinearizationとSiegelMajorantの`.lake/build`の不存在を確認。
既存キャッシュがある場合は新しくチェックアウトした別コピーを使ってください。
コマンドは所有全610ライブラリモジュール、11ルート検査、追加物6検査を実行します。
出力は`publication_verification_runs/<run>/RESULT.json`とログ。
成功時は`state: PASSED`、全コマンドの終了コード0です。

追加物のみ（旧基盤キャッシュを使用してよい検証）は次で実行できます。

```bash
python3 verification/round84/verify_additions.py --project LeanProjects/UedaTypeLinearization
```

新20モジュールのコンパイル済み成果物が存在しないことも要求する場合は、
新しい作業コピーで`--require-new-clean`を付けてください。
累積追加物は273モジュール。独立したRelease61基盤へ載せる場合は`--install`も指定。
異なる既存ファイルを上書きする動作はありません。

Windowsのアプリケーション制御がLeanを拒否する環境では、WSL内で検証します。
Linux側の作業コピーを使用した実検証ログを同梱しています。実行環境固有のパスは
証跡中で略記しています。コンパイラとMathlib等の依存キャッシュは
再利用しており、それら全体をソースからbootstrapしたという意味ではありません。
スタイル・非推奨API等の警告はありますが、sorryAxと独自公理は許容しません。

`verify.py`はRelease61由来の基盤検査として保存されたファイルです。旧入力数を出す場合があります。現行Round84全体の検証には上記の`verify_publication.py`を使ってください。
