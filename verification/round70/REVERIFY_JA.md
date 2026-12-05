# Round70 追加モジュールの再検証

公開リポジトリのルートから、[再検証手順](../../REVERIFY_JA.md)に沿って実行します。検証ドライバは、固定された2プロジェクトをビルドし、このディレクトリの4件の監査も実行します。

次のコマンドでは、追加ソースと基盤ソースのハッシュを照合できます。リポジトリのルートで実行してください。

```sh
python3 verification/round70/verify_additions.py --project LeanProjects/UedaTypeLinearization --integrity-only
```

追加5モジュールのキャッシュが空だったときの検証結果は、[Round70 の検証記録](VERIFICATION_JA.md)に収録しています。
